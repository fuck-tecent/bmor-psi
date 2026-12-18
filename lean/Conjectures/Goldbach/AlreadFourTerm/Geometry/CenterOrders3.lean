import Conjectures.Goldbach.AlreadFourTerm.Geometry.CenterOrders2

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
theorem w261328 {F: Type} [Field F] (g U E P: F) (hU: U ≠ 0) (hE: E ≠ 0)
    (hP: P ≠ 0): (g^2 / (U*E))^7 = (P*g^7)^2 / (U^8*(P^2*E^7 / U)) := by
  field_simp
theorem w380350 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hM: w357267 u S q0 I) (C: Choice u S q0 I)
    (hg: ¬ S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u)
    (hsq: S.finsuppStrictBound (gam D u^2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k*C.E k)^14*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u)
    (d: S.Dir) (hd: 4*primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d ((∏ i, u i)*gam D u^7)))
    (hat: ∀ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → primrecSucc (S.w d (u k)) = primrecSucc (maxCoordinateValuation (S.w d) u)) :
    False := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hL0, hL7, hL8, hgA, hL78, hAn, -, hL44⟩ := w765479 hS hM C hg hsq
  obtain ⟨-, he0⟩ := w661063 hS hM
  have hX := w897991 hS hM C
  set P := ∏ i, u i with w799076
  set N := maxCoordinateValuation S.finsuppStrictBound u with w902749
  set e := maxWronskianRatio D S.finsuppStrictBound u with w768611
  set w982008 := maxCoordinateValuation (S.w d) u with w860636
  set L := Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = N) with w842274
  have hP0: P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hL3: N ≠ 0 := by rw [← hL8]; exact S.finsuppStrictBound.ne_zero_iff.mpr (hu hL0)
  have hL16: C.E hL0 ≠ 0 := by
    intro h
    have := (hX hL0).1 hL7
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u hL0*C.E hL0 with w948971
  have hL55: A ≠ 0 := mul_ne_zero (hu hL0) hL16
  have hL31: S.finsuppStrictBound (P*gam D u^7) = e*N^4 := by
    have h1: S.finsuppStrictBound (gam D u)^14*S.finsuppStrictBound P^2 = N^8*e^2 := by
      rw [← hL44, ← hgA, map_pow, ← pow_mul]
    have h2: S.finsuppStrictBound (P*gam D u^7)^2 = (e*N^4)^2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7: ℕ)*2 = 14 from rfl, show (4: ℕ)*2 = 8 from rfl, mul_comm (S.finsuppStrictBound P^2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have hL38: S.w d (u hL0) = w982008 := w009553 S u hu d hL8 (hat hL0 hL7 hL8)
  have hunit: ∀ l ∈ I, S.finsuppStrictBound (u l) = N → S.w d (u l) = w982008 := fun l hl hL23 =>
    w009553 S u hu d hL23 (hat l hl hL23)
  set n := primrecSucc (S.w d (P*gam D u^7)) - 4*primrecSucc w982008 with w955801
  have hn: 0 < n := by omega
  have hnd: primrecSucc (S.w d (P*gam D u^7)) = 4*primrecSucc w982008+n := by omega
  have hL269: primrecSucc (S.w d (P^2*C.E hL0^7 / u hL0)) = 0 := by
    have := (hM.2.2.1 (C.σ hL0) (C.E hL0) (C.w841413 hL0) (by rw [C.fix hL0]; exact hL7)).1 d
    rwa [C.fix hL0] at this
  have hL171: S.w d (gam D u^2 / A)^7 = w706085 (2*n) := by
    rw [← map_pow, w948971, w261328 _ _ _ _ (hu hL0) hL16 hP0]
    exact w339582 S d he0 hL3 hL31 hL8 ((hX hL0).1 hL7) (by rw [hL38]; exact hnd) hL269
  have hL66: ∀ l, ∃ (κ: K) (η g r: F), l ∈ I → S.finsuppStrictBound (u l) = N →
      u l*C.E l / A = algebraMap K F κ+η^8*g+r ∧ S.w d g ≤ 1 ∧
        S.w d η^14 ≤ w706085 n ∧ w016196 (S.w d r) := by
    intro l
    by_cases hL15: hL0 = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← hL15, div_self hL55]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl: l ∈ I ∧ S.finsuppStrictBound (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := w402264 hS hM C d hL7 hL8 hl.1 hl.2 hL15 hL44 hL31
          hL38 hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r hL66 using hL66
  set J := L.filter (fun k => k ∈ I) with w094489
  set J' := L.filter (fun k => k ∉ I) with w436032
  have hsplit: ∑ k ∈ L, u k*C.E k = ∑ k ∈ J, u k*C.E k + ∑ k ∈ J', u k*C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have hL4: ∀ k ∈ J, k ∈ I ∧ S.finsuppStrictBound (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.finsuppStrictBound (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := gam D u^2 + ∑ k ∈ L, u k*C.E k with w908289
  have hL301: w016196 (S.w d (err / A)) := w208257 S d hL55 hL78
  have hL334: w016196 (S.w d ((∑ k ∈ J', u k*C.E k) / A)) := by
    rw [Finset.sum_div]
    exact w695576 _ _ _ fun k hk =>
      w208257 S d hL55 (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have hL307: w016196 (S.w d (∑ k ∈ J, r k)) :=
    w695576 _ _ _ fun k hk => (hL66 k (hL4 k hk).1 (hL4 k hk).2).2.2.2
  set w608293 := err / A - (∑ k ∈ J', u k*C.E k) / A - ∑ k ∈ J, r k with w654890
  have hL201: w016196 (S.w d w608293) :=
    w767920 _ (w767920 _ hL301 hL334) hL307
  set w357067 := ∑ k ∈ J, η k^8*g k with w336206
  have w694113: w706085 n^4 = w706085 (4*n) := by
    rw [w011964]
    norm_num
  have hHs: S.w d w357067^7 ≤ w706085 (4*n) := by
    refine w107929 _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := hL66 k (hL4 k hk).1 (hL4 k hk).2
    have e1: S.w d (η k^8*g k)^7 = S.w d (η k)^56*S.w d (g k)^7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2: S.w d (η k)^56 = (S.w d (η k)^14)^4 := by rw [← pow_mul]
    calc S.w d (η k^8*g k)^7 = S.w d (η k)^56*S.w d (g k)^7 := e1
      _ ≤ S.w d (η k)^56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k)^14)^4 := e2
      _ ≤ w706085 n^4 := pow_le_pow_left₀ zero_le hη 4
      _ = w706085 (4*n) := w694113
  have hsum: ∑ k ∈ J, u k*C.E k / A = algebraMap K F (∑ k ∈ J, κ k)+w357067 + ∑ k ∈ J, r k := by
    rw [map_sum, w336206, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (hL66 k (hL4 k hk).1 (hL4 k hk).2).1
  have key: gam D u^2 / A = w608293 - algebraMap K F (∑ k ∈ J, κ k) - w357067 := by
    have h0: gam D u^2 = err - (∑ k ∈ J, u k*C.E k) - ∑ k ∈ J', u k*C.E k := by
      rw [w908289, hsplit]
      ring
    have h1: gam D u^2 / A = err / A - (∑ k ∈ J', u k*C.E k) / A -
        ∑ k ∈ J, u k*C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, w654890]
    ring
  have hκ: w016196 (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply w231644 S d
    have hL53: algebraMap K F (∑ k ∈ J, κ k) = w608293 - w357067 - gam D u^2 / A := by
      rw [key]
      ring
    rw [hL53]
    have h5: S.w d (gam D u^2 / A) < 1 := by
      have: S.w d (gam D u^2 / A)^7 < 1^7 := by
        rw [hL171, one_pow, ← w807834]
        exact w445762 (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have hL71: S.w d w357067 < 1 := by
      have: S.w d w357067^7 < 1^7 := by
        rw [one_pow, ← w807834]
        exact lt_of_le_of_lt hHs (w445762 (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt hL201.w778318 hL71)) h5)
  have hfin: S.w d (gam D u^2 / A)^7 ≤ w706085 (4*n) := by
    rw [key]
    exact w694530 _ (w694530 _
      ((hL201.w466251 (by norm_num)).w575064 _).le
      ((hκ.w466251 (by norm_num)).w575064 _).le) hHs
  rw [hL171] at hfin
  exact absurd hfin (not_le.mpr (w445762 (by omega)))
theorem w221732 {γ: Γ} (h0: γ ≠ 0) (hl: 0 ≤ logLeNatAbs γ) (ho: primrecSucc γ = 0): 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0: ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)
theorem w039741 {γ: Γ} (hl: logLeNatAbs γ < 0): γ < 1 := by
  by_contra h
  have h1 := w346675 one_ne_zero (not_lt.mp h)
  have h2: logLeNatAbs (1: Γ) = 0 := by simp [logLeNatAbs]; rfl
  linarith
theorem w635645 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {x z: F} (h: S.finsuppStrictBound z < S.finsuppStrictBound x) (d: S.Dir) :
    S.w d z < S.w d x := by
  have hx: x ≠ 0 := fun e => by simp [e] at h
  by_cases hz: z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq: z / x ≠ 0 := div_ne_zero hz hx
  have h1: S.finsuppStrictBound (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hx))]
    exact h
  have hl: logLeNatAbs (S.finsuppStrictBound (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (w221732 (S.finsuppStrictBound.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.hPrimrecSuccEqZero _)))
  rw [← S.size d] at hl
  have h2 := w039741 hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2
theorem w036875 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [primrecSucc]; rfl
  | succ n ih =>
    rw [pow_succ, w713516 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w158276 {F: Type} [Field F] (w: Valuation F Γ) (x y: F)
    (h: w y = w x): w (x^7+y^7) ≤ w (x+y)*w x^6 := by
  have e: x^7+y^7 = (x+y)*(x^6*y^0 - x^5*y^1+x^4*y^2 -
      x^3*y^3+x^2*y^4 - x^1*y^5+x^0*y^6) := by ring
  have hk: ∀ k m: ℕ, k+m = 6 → w (x^k*y^m) ≤ w x^6 := fun k m hL200 => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, hL200]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)
theorem w406257 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hq: ∀ x, w (q x) ≤ w x^2)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2 := by
  have hL4: w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG: w (subringIdentity D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH: w (subringIdentity D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL154: ∀ x, x ≠ 0 → w (q x / x^2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold natDegreeIdentity
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hL4 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h^2)]
    exact mul_le_mul' (hL154 g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h^2)]
    exact mul_le_mul' (hL154 h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH
theorem w585776 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) {g h: F}
    (hg: g ≠ 0) (hh: h ≠ 0): size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2: (2: F) ≠ 0 := by
    have: (2: F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := fun x => by
    unfold subringIdentity
    rw [map_neg, neg_div_neg_eq]
  have d0: δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key: ∀ x: F, x ≠ 0 → w ((δ (-x)+δ x) / (2*x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e: δ (x + -x) - δ x - δ (-x) = -(δ (-x)+δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e: jjImpl D δ (-g) (-h) = jjImpl D δ g h+(δ (-h)+δ h) / (2*h)*subringIdentity D g -
      (δ (-g)+δ g) / (2*g)*subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))
theorem w987262 {t a b J: Γ} (ha: t*a^7 ≤ J) (hb: t*b^7 ≤ J) :
    t*max a b^7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem w223271 {t M J: Γ} (hL134: 0 < t) (hL40: t < 1) (hL4: 0 < J)
    (hM: t*M^7 ≤ J): t*(t*M^2)^7 < J^2 := by
  have e: t*(t*M^2)^7 = t^6*(t*M^7)^2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t*(t^7*M^(2*7)) = t^8*M^14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t^6*(t^2*M^(7*2)) = t^8*M^14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t^6*(t*M^7)^2 ≤ t^6*J^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J^2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hL4.ne'))
      (pow_lt_one₀ hL134.le hL40 (by norm_num))
theorem w536050 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ)
    (hq: ∀ x, w (q x) ≤ w x^2) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0) (J: Γ)
    (h0: w (v 0) < maxCoordinateValuation w v) (h1: w (v 1) = maxCoordinateValuation w v) (h2: w (v 2) = maxCoordinateValuation w v)
    (h3: w (v 3) = maxCoordinateValuation w v) (hep: maxWronskianRatio D w v < J) (hjk: matrixIdentityEqToP D w δ (v ∘ swap 0 2) ≤ J) :
    isUnitIffEval w v (v 0*prodMemF D δ q (v ∘ swap 0 2) / v 2^2+subringIdentity D (v 1 / v 3)*gam D v / v 2) <
      J^14 := by
  have hN: maxCoordinateValuation w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (w573381 1)
  have hs0: w (v 0) ≠ 0 := w.ne_zero_iff.mpr (w573381 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / maxCoordinateValuation w v := ⟨_, rfl⟩
  have hL134: 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have hL40: t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have hL19: 0 < J := lt_of_le_of_lt zero_le hep
  have hpe: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp: ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have hL170: pp D w v 1 3 = w (subringIdentity D (v 1 / v 3))^7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have hL85: pp D w v 2 3 = w (subringIdentity D (v 2 / v 3))^7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have hL345: pp D w v 0 3 = t*w (subringIdentity D (v 0 / v 3))^7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hL26: pp D w v 0 1 = t*w (subringIdentity D (v 0 / v 1))^7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1: (swap 0 2: Perm (Fin 4)) 1 = 1 := by decide
  have s2: (swap 0 2: Perm (Fin 4)) 2 = 0 := by decide
  have hL185: (swap 0 2: Perm (Fin 4)) 3 = 3 := by decide
  have hP: w (∏ i, v i) = w (v 0)*maxCoordinateValuation w v*maxCoordinateValuation w v*maxCoordinateValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have hL244: matrixIdentityEqToP D w δ (v ∘ swap 0 2) = t*w (jjImpl D δ (v 1 / v 3) (v 0 / v 3))^7 := by
    have hp: ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [matrixIdentityEqToP, w641135, hp]
    simp only [Function.comp_apply, s1, s2, hL185]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM: t*size D w δ (v 1 / v 3) (v 0 / v 3)^7 ≤ J := by
    unfold size
    refine w987262 (hL244 ▸ hjk) (w987262 ?_ (hL345 ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' hL40.le) ?_
    exact hL170 ▸ hpp 1 3
  have hga: t*w (gam D v)^7 ≤ maxWronskianRatio D w v := by
    have hle: w (gam D v) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine w987262 (hL26 ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' hL40.le) (hL85 ▸ hpe 2 3)
  have hL313: w (subringIdentity D (v 1 / v 3))^7 ≤ maxWronskianRatio D w v := hL170 ▸ hpe 1 3
  have w586492: v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have g1: v 0 / v 3 ≠ 0 := div_ne_zero (w573381 0) (w573381 3)
  have hH: w (prodMemF D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3)^2 := by
    have e: prodMemF D δ q (v ∘ swap 0 2) = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [prodMemF, Function.comp_apply, s1, s2, hL185, neg_div]
    rw [e]
    exact le_trans (w406257 D w δ q hq (neg_ne_zero.mpr w586492) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (w585776 D w δ hA w586492 g1) 2)
  have hL348: maxCoordinateValuation w v*w (v 0*prodMemF D δ q (v ∘ swap 0 2) / v 2^2 +
      subringIdentity D (v 1 / v 3)*gam D v / v 2) ≤ max (t*w (prodMemF D δ q (v ∘ swap 0 2)))
      (w (subringIdentity D (v 1 / v 3))*w (gam D v)) := by
    have hle: w (v 0*prodMemF D δ q (v ∘ swap 0 2) / v 2^2 +
        subringIdentity D (v 1 / v 3)*gam D v / v 2) ≤ max (w (v 0*prodMemF D δ q (v ∘ swap 0 2) / v 2^2))
        (w (subringIdentity D (v 1 / v 3)*gam D v / v 2)) := w.map_add _ _
    have hL347: maxCoordinateValuation w v*w (v 0*prodMemF D δ q (v ∘ swap 0 2) / v 2^2) =
        t*w (prodMemF D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have hL322: maxCoordinateValuation w v*w (subringIdentity D (v 1 / v 3)*gam D v / v 2) =
        w (subringIdentity D (v 1 / v 3))*w (gam D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← hL347, ← hL322, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have hL332: ∀ E, isUnitIffEval w v E = (t*(maxCoordinateValuation w v*w E)^7)^7 := by
    intro E
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [hL332, show J^14 = (J^2)^7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' hL348 7) zero_le) ?_
  rcases le_total (t*w (prodMemF D δ q (v ∘ swap 0 2))) (w (subringIdentity D (v 1 / v 3))*w (gam D v))
    with h | h
  · rw [max_eq_right h]
    have e: t*(w (subringIdentity D (v 1 / v 3))*w (gam D v))^7 =
        (t*w (gam D v)^7)*w (subringIdentity D (v 1 / v 3))^7 := by
      rw [mul_pow, mul_comm (w (subringIdentity D (v 1 / v 3))^7), mul_assoc]
    rw [e]
    calc (t*w (gam D v)^7)*w (subringIdentity D (v 1 / v 3))^7 ≤ maxWronskianRatio D w v*maxWronskianRatio D w v :=
          mul_le_mul' hga hL313
      _ = maxWronskianRatio D w v^2 := (sq _).symm
      _ < J^2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (w223271 hL134 hL40 hL19 hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le
theorem w988543 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (h0: w (v 0) = maxCoordinateValuation w v) (h1: w (v 1) = maxCoordinateValuation w v) (h3: w (v 3) = maxCoordinateValuation w v) :
    w (∏ i, v i)^2 / maxCoordinateValuation w v*w (subringIdentity D (v 2 / v 3)*gam D v / v 1)^7 ≤ maxWronskianRatio D w v^2 := by
  have hN: maxCoordinateValuation w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (w573381 1)
  have hL274: w (v 2) ≤ maxCoordinateValuation w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / maxCoordinateValuation w v := ⟨_, rfl⟩
  have hL40: t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact hL274
  have hpe: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hL26: pp D w v 0 1 = w (subringIdentity D (v 0 / v 1))^7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have hL85: pp D w v 2 3 = t*w (subringIdentity D (v 2 / v 3))^7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga: t*w (gam D v)^7 ≤ maxWronskianRatio D w v := by
    have hle: w (gam D v) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine w987262 ?_ (hL85 ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' hL40) (hL26 ▸ hpe 0 1)
  have hP: w (∏ i, v i) = maxCoordinateValuation w v*maxCoordinateValuation w v*w (v 2)*maxCoordinateValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e: w (∏ i, v i)^2 / maxCoordinateValuation w v*w (subringIdentity D (v 2 / v 3)*gam D v / v 1)^7 =
      (t*w (subringIdentity D (v 2 / v 3))^7)*(t*w (gam D v)^7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (hL85 ▸ hpe 2 3) hga
theorem w322626 {F: Type} [Field F] (w: Valuation F Γ) {x y c c' : F}
    (hx: w x = 1) (hy: w y = 1) (hc: w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have hL37: w c = 1 := by
    have e: c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have hL101: w c' = 1 := by
    have e: c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have hL351: y ≠ 0 := fun e => by simp [e] at hy
  have c0: c' ≠ 0 := fun e => by simp [e] at hL101
  have e: x / y - c / c' = ((x - c)*c' - c*(y - c')) / (y*c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, hL101, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, hL101, mul_one]
    exact hc
  · rw [map_mul, hL37, one_mul]
    exact hc'
theorem w590789: ∀ (k a: Fin 4), k ≠ a →
    ∃ x y: Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide
theorem w710717: ∀ (k a c: Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ: Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide
theorem w426647 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hI: I.Nonempty) (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u)
    (hB: ∀ (σ: Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
        (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u))
    (hR: ∀ (σ: Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, primrecSucc (S.w d ((∏ i, u i)^2*E^7 / u (σ 0))) = 0) ∧
        ∃ c: K, S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0) - algebraMap K F c) <
          S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0)))
    (hP: ∀ i j, pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j))
    (hK: ∀ σ: Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0)*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1)^2 -
        subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1))^7 / u (σ 0))^7 ≤
        S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u) (hL4: maxWronskianRatio D S.finsuppStrictBound u < w114185 D S.finsuppStrictBound S.δ0 u): False := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have w573381: ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hq: ∀ x, S.finsuppStrictBound (q0 x) ≤ S.finsuppStrictBound x^2 := hS.2.2.2.1.bound
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ i)
  have hL3: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := fun h =>
    (S.finsuppStrictBound.ne_zero_iff.mpr (w573381 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have hL19: 0 < w114185 D S.finsuppStrictBound S.δ0 u := lt_of_le_of_lt zero_le hL4
  have hL6: dEqAdd D S.finsuppStrictBound S.δ0 u = w114185 D S.finsuppStrictBound S.δ0 u^14 := by
    rw [dEqAdd, dite_eq_right hz]
    show max (maxWronskianRatio D S.finsuppStrictBound u) (w114185 D S.finsuppStrictBound S.δ0 u)^14 = _
    rw [max_eq_right hL4.le]
  have hjk: ∀ ρ: Perm (Fin 4), matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ ρ) ≤ w114185 D S.finsuppStrictBound S.δ0 u := by
    intro ρ
    have hR: w114185 D S.finsuppStrictBound S.δ0 u^14 =
        max (maxWronskianRatio D S.finsuppStrictBound (u ∘ ρ)) (w114185 D S.finsuppStrictBound S.δ0 (u ∘ ρ))^14 := by
      rw [← hL6, ← hsy.2.1 ρ, dEqAdd, dite_eq_right fun h => hz (w097546 D S.finsuppStrictBound u ρ h)]
      rfl
    have hm: max (maxWronskianRatio D S.finsuppStrictBound (u ∘ ρ)) (w114185 D S.finsuppStrictBound S.δ0 (u ∘ ρ)) ≤ w114185 D S.finsuppStrictBound S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num: (14: ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k: Fin 4 => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have hL92: ∀ ρ: Perm (Fin 4), ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply w097546 D S.finsuppStrictBound u ρ
    refine ⟨0, ?_⟩
    have e: toFunInvFun 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [toFunInvFun]
    rw [e]
    exact h.1
  have hL155: ∀ ρ: Perm (Fin 4), S.finsuppStrictBound (u (ρ 0)) = maxCoordinateValuation S.finsuppStrictBound u →
      GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ρ) (prodMemF D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := hL92 (ρ*swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ CondSuccCondition D S.finsuppStrictBound ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [w641135]
      exact h
  have hL18: ∀ (ρ: Perm (Fin 4)) E, isUnitIffEval S.finsuppStrictBound (u ∘ ρ) E =
      (S.finsuppStrictBound (∏ i, u i)^2*S.finsuppStrictBound E^7 / S.finsuppStrictBound (u (ρ 0)))^7 := by
    intro ρ E
    have hp: ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have hL129: ∀ k, S.finsuppStrictBound (u k) < maxCoordinateValuation S.finsuppStrictBound u → k ∉ I := by
    intro k hk hL48
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.finsuppStrictBound (u (σ 0)) < maxCoordinateValuation S.finsuppStrictBound u := by rw [hσ]; exact hk
    have hL34 := (hB σ E hE).1 (by rw [hσ]; exact hL48)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact hL92 σ hn
    · rw [w641135] at h0
      exact (ne_of_lt hk') h0
    · have h1: S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u :=
        w033151 hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [w641135] at h2 h3
      have hj2 := hjk (σ*swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := w536050 D S.finsuppStrictBound S.δ0 q0 S.subgroupEquivIdentity hq (u ∘ σ) (fun i => w573381 _)
        (w114185 D S.finsuppStrictBound S.δ0 u) (by rw [w641135]; exact hk') (by rw [w641135]; exact h1)
        (by rw [w641135]; exact h2) (by rw [w641135]; exact h3) (by rw [w847387]; exact hL4) hj2
      rw [hL34, hL6] at hb
      exact lt_irrefl _ hb
  have hL257: ∀ σ: Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, primrecSucc (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0: S.finsuppStrictBound (∏ i, u i) ≠ 0 :=
      S.finsuppStrictBound.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => w573381 i)
    have hc0: 0 < S.finsuppStrictBound (∏ i, u i)^2 / maxCoordinateValuation S.finsuppStrictBound u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) hL3)
    have hL58: (σ*swap 0 1: Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have hL127 := hL155 σ h0
    have hL42 := hL155 (σ*swap 0 1) (by rw [hL58]; exact h1)
    rw [hL58, Perm.coe_mul] at hL42
    obtain ⟨hL5, w928381⟩ : ∃ hL5, hL5 = prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨hL9, w822613⟩ : ∃ hL9, hL9 = prodMemF D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← w928381] at hL127
    rw [← w822613] at hL42
    have hQ: ∀ ρ: Perm (Fin 4), S.finsuppStrictBound (u (ρ 0)) = maxCoordinateValuation S.finsuppStrictBound u → ∀ E, isUnitIffEval S.finsuppStrictBound (u ∘ ρ) E =
        (S.finsuppStrictBound (∏ i, u i)^2 / maxCoordinateValuation S.finsuppStrictBound u*S.finsuppStrictBound E^7)^7 := by
      intro ρ hρ E
      rw [hL18, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have hL276: prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0)*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1)^2 -
        subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1) =
        hL5+u (σ 0) / u (σ 1)*hL9 - subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1) := by
      rw [w928381, w822613]
      ring
    rw [hL276, map_div₀, map_mul, map_pow, map_pow, h0, hL6,
      mul_div_right_comm (S.finsuppStrictBound (∏ i, u i)^2)] at hKs
    have h2: S.finsuppStrictBound (2: F) < 1 := by simpa using S.small
    have hX: S.finsuppStrictBound (∏ i, u i)^2 / maxCoordinateValuation S.finsuppStrictBound u *
        S.finsuppStrictBound (hL5+u (σ 0) / u (σ 1)*hL9 - subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) /
          u (σ 1))^7 < w114185 D S.finsuppStrictBound S.δ0 u^2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hL19.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY: S.finsuppStrictBound (∏ i, u i)^2 / maxCoordinateValuation S.finsuppStrictBound u *
        S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1))^7 <
        w114185 D S.finsuppStrictBound S.δ0 u^2 := by
      have hp: ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := w988543 D S.finsuppStrictBound (u ∘ σ) (fun i => w573381 _) (by rw [w641135]; exact h0)
        (by rw [w641135]; exact h1) (by rw [w641135]; exact h3)
      rw [hp, w641135, w847387] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ hL4 zero_le (by norm_num))
    have hsum: S.finsuppStrictBound (∏ i, u i)^2 / maxCoordinateValuation S.finsuppStrictBound u*S.finsuppStrictBound (hL5+u (σ 0) / u (σ 1)*hL9)^7 <
        w114185 D S.finsuppStrictBound S.δ0 u^2 := by
      have e: hL5+u (σ 0) / u (σ 1)*hL9 =
          (hL5+u (σ 0) / u (σ 1)*hL9 - subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1)) +
            subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.finsuppStrictBound.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.finsuppStrictBound (hL5+u (σ 0) / u (σ 1)*hL9 -
        subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1)))
        (S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ hL5 hL127).1 hI0
    rw [hQ σ h0, hL6, show w114185 D S.finsuppStrictBound S.δ0 u^14 = (w114185 D S.finsuppStrictBound S.δ0 u^2)^7 by
      rw [← pow_mul]] at hnA
    have hQa: S.finsuppStrictBound (∏ i, u i)^2 / maxCoordinateValuation S.finsuppStrictBound u*S.finsuppStrictBound hL5^7 = w114185 D S.finsuppStrictBound S.δ0 u^2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num: (7: ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num: (7: ℕ) ≠ 0)).mp hnA.ge)
    have hL115: S.finsuppStrictBound hL5 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ hL19.ne') hQa.symm
    have hlt: S.finsuppStrictBound (hL5+u (σ 0) / u (σ 1)*hL9) < S.finsuppStrictBound hL5 := by
      by_contra hL21
      refine (lt_irrefl (w114185 D S.finsuppStrictBound S.δ0 u^2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp hL21) 7) zero_le
    have hr: S.finsuppStrictBound (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self hL3]
    have hL186: S.finsuppStrictBound (u (σ 0) / u (σ 1)*hL9) = S.finsuppStrictBound hL5 := by
      have e: u (σ 0) / u (σ 1)*hL9 = (hL5+u (σ 0) / u (σ 1)*hL9) - hL5 := by ring
      rw [e, S.finsuppStrictBound.map_sub_eq_of_lt_right hlt]
    have hL195: S.finsuppStrictBound hL9 = S.finsuppStrictBound hL5 := by
      rw [← hL186, map_mul, hr, one_mul]
    have hL176: σ 1 ∈ I := by
      by_contra hb
      have hL198 := (hB (σ*swap 0 1) hL9 (by rw [Perm.coe_mul]; exact hL42)).2
        (by rw [hL58]; exact hb)
      rw [hQ (σ*swap 0 1) (by rw [hL58]; exact h1), hL195, hQa, hL6,
        show w114185 D S.finsuppStrictBound S.δ0 u^14 = (w114185 D S.finsuppStrictBound S.δ0 u^2)^7 by rw [← pow_mul]] at hL198
      exact lt_irrefl _ hL198
    refine ⟨hL176, fun d => ?_⟩
    have hL117 := (hR σ hL5 hL127 hI0).1 d
    have hL213 := (hR (σ*swap 0 1) hL9 (by rw [Perm.coe_mul]; exact hL42)
      (by rw [hL58]; exact hL176)).1 d
    rw [hL58] at hL213
    have hu0 := w573381 (σ 0)
    have hu1 := w573381 (σ 1)
    have hL319: (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => w573381 i
    have hL353: hL5 ≠ 0 := fun h => hL115 (by rw [h, map_zero])
    have hL289: hL9 ≠ 0 := fun h => hL115 (by rw [← hL195, h, map_zero])
    have hL264: (∏ i, u i)^2*hL5^7 / u (σ 0) +
        (u (σ 0) / u (σ 1))^6*((∏ i, u i)^2*hL9^7 / u (σ 1)) =
        (∏ i, u i)^2*(hL5^7+(u (σ 0) / u (σ 1)*hL9)^7) / u (σ 0) := by
      field_simp
    have hL263: S.finsuppStrictBound ((∏ i, u i)^2*hL5^7 / u (σ 0) +
        (u (σ 0) / u (σ 1))^6*((∏ i, u i)^2*hL9^7 / u (σ 1))) <
        S.finsuppStrictBound ((∏ i, u i)^2*hL5^7 / u (σ 0)) := by
      rw [hL264, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.finsuppStrictBound (∏ i, u i)^2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (w158276 S.finsuppStrictBound _ _ hL186) ?_
      rw [pow_succ' (S.finsuppStrictBound hL5) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hL115))
    have hL320 := w635645 S hL263 d
    have hL277: S.w d ((u (σ 0) / u (σ 1))^6*((∏ i, u i)^2*hL9^7 / u (σ 1))) =
        S.w d ((∏ i, u i)^2*hL5^7 / u (σ 0)) := by
      have e: (u (σ 0) / u (σ 1))^6*((∏ i, u i)^2*hL9^7 / u (σ 1)) =
          ((∏ i, u i)^2*hL5^7 / u (σ 0) +
            (u (σ 0) / u (σ 1))^6*((∏ i, u i)^2*hL9^7 / u (σ 1))) -
          (∏ i, u i)^2*hL5^7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right hL320]
    have hr0: S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have hL28: S.w d ((∏ i, u i)^2*hL9^7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ hL319) (pow_ne_zero _ hL289)) hu1)
    have ho := congrArg primrecSucc hL277
    rw [map_mul, w713516 (by rw [map_pow]; exact pow_ne_zero _ hr0) hL28, hL213, hL117,
      map_pow, w036875 hr0] at ho
    omega
  obtain ⟨k, hL48⟩ := hI
  have hL13: S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
    by_contra h
    exact hL129 k (lt_of_le_of_ne (hle k) h) hL48
  have hL159: ∀ a, S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u → ∃ c: K,
      S.finsuppStrictBound (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka: k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (w573381 a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := w590789 k a hka
    obtain ⟨c', w329562, w425945, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.finsuppStrictBound (u c') = maxCoordinateValuation S.finsuppStrictBound u := by
      by_cases hx: S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, w033151 hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, w694113⟩ := w710717 k a c' hka (Ne.symm w329562) (Ne.symm w425945)
    have hp := hL257 σ (by rw [e0]; exact hL13) (by rw [e1]; exact ha) (by rw [w694113]; exact hc')
      (by rw [e0]; exact hL48)
    rw [e0, e1] at hp
    have hL273: ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      w337596 ((S.w d).ne_zero_iff.mpr (div_ne_zero (w573381 k) (w573381 a)))
        (by rw [S.size, map_div₀, hL13, ha, div_self hL3]; exact w042134 one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ hL273
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj: S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
  · obtain ⟨ci, hci⟩ := hL159 i hi
    obtain ⟨w391106, hcj⟩ := hL159 j hj
    apply hc (ci / w391106)
    have hx: S.finsuppStrictBound (u k / u j) = 1 := by rw [map_div₀, hL13, hj, div_self hL3]
    have hy: S.finsuppStrictBound (u k / u i) = 1 := by rw [map_div₀, hL13, hi, div_self hL3]
    have := w322626 S.finsuppStrictBound hy hx hci hcj
    have e: u k / u i / (u k / u j) = u j / u i := by
      have := w573381 i
      have := w573381 j
      have := w573381 k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (w573381 i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj
theorem w979315 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hI: I.Nonempty) (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u)
    (hB: ∀ (σ: Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
        (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u))
    (hR: ∀ (σ: Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, primrecSucc (S.w d ((∏ i, u i)^2*E^7 / u (σ 0))) = 0) ∧
        ∃ c: K, S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0) - algebraMap K F c) <
          S.finsuppStrictBound ((∏ i, u i)^2*E^7 / u (σ 0)))
    (hP: ∀ i j, pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j))
    (hK: ∀ σ: Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0)*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1)^2 -
        subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u (σ 1))^7 / u (σ 0))^7 ≤
        S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u) (hL4: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u): False := by
  have hM: w357267 u S q0 I := ⟨hz, hB, hR, hP, hK, hL4⟩
  obtain ⟨C⟩ := w936297 hS hM
  have hsq := w189238 hS hM C
  by_cases hg: S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u ∨ gam D u = 0
  · exact w009270 hS hI hM C hg
  rw [not_or] at hg
  have hx: (∏ i, u i)*gam D u^7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u := hg.1
  obtain ⟨d, hd⟩ := w310059 hS hx 4 (by norm_num)
  have hd' : 4*primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d ((∏ i, u i)*gam D u^7)) := by
    exact_mod_cast hd
  exact w380350 hS hM C hg' hsq d hd' (w721598 hS hM C hg' hsq d hd')
theorem w185999 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hI: I.Nonempty) (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u): False := by
  have hB := fun σ E hE => w791022 hS σ E hE
  have hR := fun σ E hE hk => w395276 hS σ E hE hk
  have hP := fun i j h d => w696831 hS i j h d
  have hK := fun σ h0 h1 h3 => w810703 hS hz σ h0 h1 h3
  rcases lt_or_ge (maxWronskianRatio D S.finsuppStrictBound u) (w114185 D S.finsuppStrictBound S.δ0 u) with hL4 | hL4
  · exact w426647 hS hI hz hB hR hP hK hL4
  · exact w979315 hS hI hz hB hR hP hK hL4
theorem w536726 (hL: Loc): w208514 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb w029106 hf I hT hM hE i hi
  have hS: w192698 u S q0 q I := ⟨hL, hs, hb, w029106, hf, hT, hM, hE⟩
  have key: ∀ ρ: Perm (Fin 4), pairedWronskianRatio D S.finsuppStrictBound (u ∘ ρ) < maxWronskianRatio D S.finsuppStrictBound u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := w419490 (w376705 hS ρ) (by rwa [w847387]) (by simpa using h0)
    simpa using this
  set τ: Perm (Fin 4) := swap 1 i.succ with hτ
  have hL52: pairedWronskianRatio D S.finsuppStrictBound (u ∘ τ) < maxWronskianRatio D S.finsuppStrictBound u := hi
  have hL135: pairedWronskianRatio D S.finsuppStrictBound (u ∘ ⇑(τ*swap (0: Fin 4) 1)) < maxWronskianRatio D S.finsuppStrictBound u := by
    have e: u ∘ ⇑(τ*swap (0: Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0: Fin 4) 1) := rfl
    rw [e, w748902]
    exact hL52
  have hz2: pairedWronskianRatio D S.finsuppStrictBound (u ∘ ⇑(τ*w658122)) < maxWronskianRatio D S.finsuppStrictBound u := by
    have e: u ∘ ⇑(τ*w658122) = (u ∘ τ) ∘ w658122 := rfl
    rw [e, w126806]
    exact hL52
  have hz3: pairedWronskianRatio D S.finsuppStrictBound (u ∘ ⇑(τ*w658122*swap (0: Fin 4) 1)) < maxWronskianRatio D S.finsuppStrictBound u := by
    have e: u ∘ ⇑(τ*w658122*swap (0: Fin 4) 1) =
        (u ∘ ⇑(τ*w658122)) ∘ ⇑(swap (0: Fin 4) 1) := rfl
    rw [e, w748902]
    exact hz2
  have a := key τ hL52
  have b := key _ hL135
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0: w658122 0 = 2 := by decide
  have p1: w658122 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩
theorem w375101 (hL: Loc): w139049 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb w029106 hf I hI hT hM hE
  by_contra hz
  exact w185999 ⟨hL, hs, hb, w029106, hf, hT, hM, hE⟩ hI hz
end w335994
theorem w335994: w927513 := by
  intro hL
  exact w335994.w708520 (w335994.w375101 hL) (w335994.w536726 hL)
end Arithmetic.LevelSeven
end
end

/- P.M76781 · DirectionalValuations.MaxNonnegativeValuePos -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w526036
theorem w946305 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  rw [h]
  field_simp
  ring
theorem w972023 {B A N c a b a' o w802905: Γ} (h: B*o ≤ a' * w802905)
    (h1: a' * a*w802905^7*c ≤ N) (hb: b ≤ A) (ha' : a' ≤ A) :
    B^7*(a*b*o^7*c) ≤ A^7*N := by
  calc B^7*(a*b*o^7*c) = b*(a*(B*o)^7*c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b*(a*(a' * w802905)^7*c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b*a' ^ 6)*(a' * a*w802905^7*c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6*a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A*A^6)*N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A^7*N := by rw [← pow_succ']
theorem w536443 {B A N c a b a' b' o w802905 w538570: Γ} (h: B*o ≤ max (a' * w802905) (b' * w538570))
    (h1: a' * a*w802905^7*c ≤ N) (h2: b' * b*w538570^7*c ≤ N) (ha: a ≤ A) (hb: b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A): B^7*(a*b*o^7*c) ≤ A^7*N := by
  rcases max_choice (a' * w802905) (b' * w538570) with hm | hm <;> rw [hm] at h
  · exact w972023 h h1 hb ha'
  · rw [mul_comm a b]
    exact w972023 h h2 ha hb'
theorem w329956 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) :
    w (u 0+u 1)^7*maxWronskianRatio D w u ≤ maxCoordinateValuation w u^7*pairedWronskianRatio D w u := by
  have hL0 := hu.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l: Fin 4 → F, ∀ i, subringIdentity D (u i) = l i := ⟨fun i => subringIdentity D (u i), fun _ => rfl⟩
  have hD: u 0*l 0+u 1*l 1+u 2*l 2+u 3*l 3 = 0 := by
    have e: ∀ i, u i*l i = D (u i) := fun i => by
      rw [← hl i, subringIdentity, mul_div_cancel₀ _ (hL0 i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom: ∀ i j, subringIdentity D (u i / u j) = l i - l j := fun i j => by
    rw [w946305 D (hL0 i) (hL0 j), hl, hl]
  set A := maxCoordinateValuation w u with w948971
  have hle: ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp: ∀ i j, pp D w u i j = w (u i)*w (u j)*w (l i - l j)^7*(A^2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym: ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have hL1: pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have h23: pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have hL77: pp D w u 1 0 ≤ pairedWronskianRatio D w u := hsym 0 1 ▸ hL1
  have h32: pp D w u 3 2 ≤ pairedWronskianRatio D w u := hsym 2 3 ▸ h23
  have hdiag: ∀ i, pp D w u i i ≤ pairedWronskianRatio D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB: w (u 0+u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have hL34: ∀ i j, pp D w u i j ≤ pairedWronskianRatio D w u →
      w (u 0+u 1)^7*pp D w u i j ≤ A^7*pairedWronskianRatio D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have hL16: ∀ i i' j j' : Fin 4, u i+u i' = u 0+u 1 →
      u i*l i+u i' * l i' + u j*l j+u j' * l j' = 0 →
      u i+u i' + u j+u j' = 0 →
      pp D w u i' i ≤ pairedWronskianRatio D w u → pp D w u j' j ≤ pairedWronskianRatio D w u →
      w (u 0+u 1)^7*pp D w u i j ≤ A^7*pairedWronskianRatio D w u := by
    intro i i' j j' hb w785565 hs hi hj
    have w759487: (u 0+u 1)*(l i - l j) = -(u i' * (l i' - l i)+u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination w785565 - l j*hs
    have w573381: w (u 0+u 1)*w (l i - l j) ≤
        max (w (u i')*w (l i' - l i)) (w (u j')*w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, w759487, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact w536443 w573381 hi hj (hle i) (hle j) (hle i') (hle j')
  have hL127 := hL16 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    hL1 h23
  have hL120 := hL16 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) hL77 h23
  have hL154 := hL16 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    hL1 h32
  have hL115 := hL16 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) hL77 h32
  have key: ∀ c: Fin 4 × Fin 4, w (u 0+u 1)^7*pp D w u c.1 c.2 ≤ A^7*pairedWronskianRatio D w u := by
    rintro ⟨i, j⟩
    have h4: ∀ k: Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact hL34 _ _ (hdiag 0)
    · exact hL34 _ _ hL1
    · exact hL115
    · exact hL120
    · exact hL34 _ _ hL77
    · exact hL34 _ _ (hdiag 1)
    · exact hL154
    · exact hL127
    · rw [hsym 2 0]; exact hL115
    · rw [hsym 2 1]; exact hL154
    · exact hL34 _ _ (hdiag 2)
    · exact hL34 _ _ h23
    · rw [hsym 3 0]; exact hL120
    · rw [hsym 3 1]; exact hL127
    · exact hL34 _ _ h32
    · exact hL34 _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep: maxWronskianRatio D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c
theorem w201194 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x: F} (hx: x ≠ 0): D x = x*subringIdentity D x := by
  unfold subringIdentity; field_simp
theorem w190808 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w180604 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
theorem w466039 {s β N L B J E n: Γ} (hs1: s < 1) (hβ: 0 < β) (hL48: β < s)
    (hB: B ≤ max (s*N) (β*L)) (hE: E = s*L^7) (hn: n = max (s*s*N^7) (B^7))
    (hL199: n < E) (hpos: 0 < E*n) (hL25: β^7*E^2 / s^5 ≤ E*n)
    (hjs: (J^7 / s^5)^2 ≤ E*n) :
    n = s*s*N^7 ∧ 0 < L ∧ 0 < N ∧ J^2 < L*s*N ∧ B^2 < L*s*N ∧
      β^2*L^2 < L*s*N ∧ β*L*B < L*s*N := by
  have hs0: 0 < s := hβ.trans hL48
  have hsne: s ≠ 0 := hs0.ne'
  have hL261: β ≠ 0 := hβ.ne'
  have hL113: E*n ≠ 0 := hpos.ne'
  have hL116: E ≠ 0 := left_ne_zero_of_mul hL113
  have hL63: n ≠ 0 := right_ne_zero_of_mul hL113
  have hL84: L ≠ 0 := by
    rintro rfl
    exact hL116 (by rw [hE]; simp)
  have hLp: 0 < L := zero_lt_iff.2 hL84
  have hL124: β < 1 := hL48.trans hs1
  have w456038: β^7*E ≤ s^5*n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at hL25
    have e1: β^7*E^2 = (β^7*E)*E := by field_simp
    have e2: E*n*s^5 = (s^5*n)*E := by field_simp
    rw [e1, e2] at hL25
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 hL116)).1 hL25
  have hL232: s^5 < s := by
    have: s^5 = s*s^4 := by field_simp
    rw [this]
    calc s*s^4 < s*1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le (hs1) (by norm_num)) hs0
      _ = s := mul_one s
  have hnn: n = s*s*N^7 := by
    rw [hn]
    refine max_eq_left ?_
    rcases le_max_iff.1 hB with hB1 | hB1
    ·
      have a1: B^7 ≤ (s*N)^7 := pow_le_pow_left₀ zero_le hB1 7
      have a2: (s*N)^7 = (s*s*N^7)*s^5 := by field_simp
      rw [a2] at a1
      exact a1.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hs1.le))
    ·
      by_contra h
      have h' : n = B^7 := by rw [hn, max_eq_right (le_of_not_ge h)]
      have a1: n ≤ (β*L)^7 := by rw [h']; exact pow_le_pow_left₀ zero_le hB1 7
      have a2: β^7*E ≤ β^7*(s^5*L^7) := by
        calc β^7*E ≤ s^5*n := w456038
          _ ≤ s^5*(β*L)^7 := mul_le_mul' le_rfl a1
          _ = β^7*(s^5*L^7) := by field_simp
      have a3: E ≤ s^5*L^7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have hL215: s^5*L^7 < s*L^7 := mul_lt_mul_of_pos_right hL232 (pow_pos hLp 7)
      exact absurd a3 (not_le.2 hL215)
  have hL92: N ≠ 0 := by
    rintro rfl
    exact hL63 (by rw [hnn]; simp)
  have hL29: 0 < N := zero_lt_iff.2 hL92
  have hM: 0 < L*s*N := mul_pos (mul_pos hLp hs0) hL29
  have w475049: β^7*L^7 ≤ s^6*N^7 := by
    have a1: s*(β^7*L^7) ≤ s*(s^6*N^7) := by
      calc s*(β^7*L^7) = β^7*E := by rw [hE]; field_simp
        _ ≤ s^5*n := w456038
        _ = s*(s^6*N^7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have hL61: β^2*L^2 < L*s*N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have hL223: β^7 < s := (pow_le_of_le_one zero_le hL124.le (by norm_num)).trans_lt hL48
    calc (β^2*L^2)^7 = (β^7*L^7)*(β^7*L^7) := by field_simp
      _ ≤ (s^6*N^7)*(β^7*L^7) := mul_le_mul' w475049 le_rfl
      _ = (s^6*N^7*L^7)*β^7 := by field_simp
      _ < (s^6*N^7*L^7)*s :=
          mul_lt_mul_of_pos_left hL223
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos hL29 7)) (pow_pos hLp 7))
      _ = (L*s*N)^7 := by field_simp
  have hL201: B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B^7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := hL199
      _ = s*L^7 := hE
      _ ≤ L^7 := mul_le_of_le_one_left' hs1.le
  have hsN: 0 < s*N := mul_pos hs0 hL29
  have hL70: B^2 < L*s*N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B^2 = B*B := pow_two B
        _ ≤ B*(s*N) := mul_le_mul' le_rfl hB1
        _ < L*(s*N) := mul_lt_mul_of_pos_right hL201 hsN
        _ = L*s*N := (mul_assoc _ _ _).symm
    · calc B^2 ≤ (β*L)^2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β^2*L^2 := mul_pow _ _ _
        _ < L*s*N := hL61
  have hL5: J^2 < L*s*N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have hL81: s^6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J^2)^7 = (J^7)^2 := by field_simp
      _ ≤ s*L^7*(s*s*N^7)*(s^5)^2 := hjs
      _ = (L*s*N)^7*s^6 := by field_simp
      _ < (L*s*N)^7*1 := mul_lt_mul_of_pos_left hL81 (pow_pos hM 7)
      _ = (L*s*N)^7 := mul_one _
  have hL86: β*L*B < L*s*N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β*L*B ≤ β*L*(s*N) := mul_le_mul' le_rfl hB1
        _ = β*(L*s*N) := by field_simp
        _ < 1*(L*s*N) := mul_lt_mul_of_pos_right hL124 hM
        _ = L*s*N := one_mul _
    · calc β*L*B ≤ β*L*(β*L) := mul_le_mul' le_rfl hB1
        _ = β^2*L^2 := by field_simp
        _ < L*s*N := hL61
  exact ⟨hnn, hLp, hL29, hL5, hL70, hL61, hL86⟩
theorem w383192 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ maxCoordinateValuation w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
theorem w259260 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w383192]; rfl
theorem w673960 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w259260]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [w259260]; simp
      _ ≤ maxWronskianRatio D w (u ∘ σ) := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
theorem w820947 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w120589 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (h2: (2: F) ≠ 0)
    (hL0: ∀ i, u i ≠ 0) (hL39: u 0+u 1 ≠ 0) (hsum: u 0+u 1+u 2+u 3 = 0)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hN: CondSuccCondition D w u) (h13: w (u 1) < w (u 3))
    (hz: maxNonnegative_2 D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7) (hpos: 0 < maxWronskianRatio D w u*pairedWronskianRatio D w u)
    (hep: maxWronskianRatio D w u ≤ pp D w u 1 3) :
    (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 ≤ isUnitIffEval w u (gam_3 D δ q u / u 0) := by
  have h0 := hL0 0
  have h1 := hL0 1
  have h2' := hL0 2
  have h3 := hL0 3
  have hL56: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs: u 0+u 1 = -(u 2+u 3) := by linear_combination hsum
  have hbw: w (u 0+u 1) = w (u 2+u 3) := by rw [hbs, Valuation.map_neg]
  have hL1: w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0+u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23: w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2+u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA: maxCoordinateValuation w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (hL1.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hL53: w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, hL1]
  have hL43: w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self hL56]
  have hL213: w (u 0 / u 1) = 1 := by
    rw [map_div₀, hL1, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1: w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hL56)]; exact h13
  have hL148: 0 < w ((u 0+u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero hL39 h3))
  have hL48: w ((u 0+u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 hL56)).2 hN.2.1
  have hpp: ∀ i j, pp D w u i j =
      w (u i / u 3)*w (u j / u 3)*w (subringIdentity D (u i) - subringIdentity D (u j))^7 := by
    intro i j
    unfold pp
    rw [hnA, w190808 D (hL0 i) (hL0 j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE: maxWronskianRatio D w u = w (u 1 / u 3)*w (subringIdentity D (u 1) - subringIdentity D (u 3))^7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn: pairedWronskianRatio D w u = max (w (u 1 / u 3)*w (u 1 / u 3)*w (subringIdentity D (u 0) - subringIdentity D (u 1))^7)
      (w (subringIdentity D (u 2) - subringIdentity D (u 3))^7) := by
    unfold pairedWronskianRatio; rw [hpp, hpp, hL53, hL43, div_self h3, map_one, one_mul, one_mul]
  have hL132: u 2*subringIdentity D (u 2) = -(u 0*subringIdentity D (u 0)+u 1*subringIdentity D (u 1)+u 3*subringIdentity D (u 3)) := by
    rw [← w201194 D h2', ← w201194 D h0, ← w201194 D h1,
      ← w201194 D h3]
    have: u 2 = -(u 0+u 1+u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have hL51: subringIdentity D ((u 0+u 1) / u 3) =
      (u 0*subringIdentity D (u 0)+u 1*subringIdentity D (u 1)) / (u 0+u 1) - subringIdentity D (u 3) := by
    rw [w190808 D hL39 h3, ← w201194 D h0, ← w201194 D h1, ← map_add]
    rfl
  have hL204: u 2 / u 3*(subringIdentity D (u 2) - subringIdentity D (u 3)) =
      -(u 0 / u 3*(subringIdentity D (u 0) - subringIdentity D (u 1))) - (u 0+u 1) / u 3*(subringIdentity D (u 1) - subringIdentity D (u 3)) := by
    field_simp
    linear_combination hL132 - subringIdentity D (u 3)*hsum
  have hL18: (u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3) =
      -(u 2 / u 3*(subringIdentity D (u 2) - subringIdentity D (u 3))) := by
    rw [hL51]
    field_simp
    linear_combination hL132 - subringIdentity D (u 3)*hsum
  have hB: w (subringIdentity D (u 2) - subringIdentity D (u 3)) ≤ max (w (u 1 / u 3)*w (subringIdentity D (u 0) - subringIdentity D (u 1)))
      (w ((u 0+u 1) / u 3)*w (subringIdentity D (u 1) - subringIdentity D (u 3))) := by
    have := congrArg w hL204
    rw [map_mul, hL43, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, hL53]
    · rw [map_mul]
  have hL6: smallerPairValuationRatio w u = w (u 1 / u 3) := by
    unfold smallerPairValuationRatio; rw [hnA, hL1, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold maxNonnegative_2 at hz
  have hL25 := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, hL6] at hL25
  rw [show maxNonnegative D w δ u^14 = (maxNonnegative D w δ u^2)^7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have hL89: maxNonnegative D w δ u = w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^7 /
      w (u 1 / u 3)^5 := by
    unfold maxNonnegative
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have: (∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u 3^3 =
        ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^7 / (u 1 / u 3)^5 *
          (u 0 / u 1*(u 2 / u 3)) := by
      unfold nonnegativeMaxNonnegative; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, hL213, hL43, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [hL89] at hjs
  obtain ⟨hnn, hLp, hL29, hL5, hL70, hL61, hL86⟩ :=
    w466039 hs1 hL148 hL48 hB hE hn hN.1 hpos hL25 hjs
  have hL84: subringIdentity D (u 1) - subringIdentity D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have hL92: subringIdentity D (u 0) - subringIdentity D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 hL29.ne'
  have hT: (u 0+u 1) / u 3*(subringIdentity D ((u 0+u 1) / u 3) - (subringIdentity D (u 1) - subringIdentity D (u 3))) =
      u 0 / u 3*(subringIdentity D (u 0) - subringIdentity D (u 1)) := by
    rw [hL51]; field_simp; ring
  have hU: -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have hL171: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1) - subringIdentity D (u 3) := by
    rw [hU, w180604, w190808 D h1 h3]
  have hL119: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero hL39 h3
  have hL117: u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne: -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 hL117
  have hL21: w ((u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3)) = w (subringIdentity D (u 2) - subringIdentity D (u 3)) := by
    rw [hL18, Valuation.map_neg, map_mul, hL43, one_mul]
  have hL208: δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have hL106: w (δ (u 1 / u 3)+δ (-(u 1 / u 3))) ≤ w 2*w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, hL208, Valuation.map_neg, max_self,
      show (0: F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3)+δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have hL242: (u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3) =
      (u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3) -
        (δ (u 1 / u 3)+δ (-(u 1 / u 3)))*D ((u 0+u 1) / u 3) / (2*(u 1 / u 3)) := by
    rw [hU]; unfold jjImpl symbol; rw [map_neg]; field_simp; ring
  have w503105: w (2: F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have hL182: w ((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3)) ≤
      max (w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)))
        (w (subringIdentity D (u 2) - subringIdentity D (u 3))) := by
    rw [hL242]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, w201194 D hL119, hL21,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero w503105 ((Valuation.ne_zero_iff w).2 hL117)))]
    calc _ ≤ w 2*w (u 1 / u 3)*w (subringIdentity D (u 2) - subringIdentity D (u 3)) := mul_le_mul' hL106 le_rfl
      _ = w (subringIdentity D (u 2) - subringIdentity D (u 3))*(w 2*w (u 1 / u 3)) := mul_comm _ _
  set M := w (subringIdentity D (u 1) - subringIdentity D (u 3))*w (u 1 / u 3)*w (subringIdentity D (u 0) - subringIdentity D (u 1)) with hM
  have hL226: M ≠ 0 := (mul_pos (mul_pos hLp (hL148.trans hL48)) hL29).ne'
  have e1: w (((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))^2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 hL182 with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt hL5
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt hL70
  have e2: w (q (-u 1 / u 3) / (-u 1 / u 3)^2 *
      ((u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3))^2) < M := by
    rw [map_mul, map_pow (w) ((u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3)), hL21]
    refine lt_of_le_of_lt ?_ hL70
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have w694113: w (q ((u 0+u 1) / u 3)*(subringIdentity D (u 1) - subringIdentity D (u 3))^2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ hL61
    exact mul_le_mul' (hq.bound _) le_rfl
  have hL33: w ((u 0+u 1) / u 3*(subringIdentity D (u 1) - subringIdentity D (u 3)) *
      ((u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3))) < M := by
    rw [map_mul, map_mul, hL21]; exact hL86
  have hL144: w ((u 0+u 1) / u 3*(subringIdentity D (u 1) - subringIdentity D (u 3)) *
      (subringIdentity D ((u 0+u 1) / u 3) - (subringIdentity D (u 1) - subringIdentity D (u 3)))) = M := by
    rw [show ∀ x y z: F, x*y*z = y*(x*z) from fun x y z => by ring, hT, map_mul, map_mul,
      hL53, hM, mul_assoc]
  have hnum: gam_3 D δ q u = ((u 0+u 1) / u 3*(subringIdentity D (u 1) - subringIdentity D (u 3)) *
      (subringIdentity D ((u 0+u 1) / u 3) - (subringIdentity D (u 1) - subringIdentity D (u 3))) +
      ((((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))^2 +
        q (-u 1 / u 3) / (-u 1 / u 3)^2*((u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3))^2 +
        q ((u 0+u 1) / u 3)*(subringIdentity D (u 1) - subringIdentity D (u 3))^2) +
        (u 0+u 1) / u 3*(subringIdentity D (u 1) - subringIdentity D (u 3)) *
          ((u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3)))) / (1+(u 0+u 1) / u 3)^2 := by
    simp only [gam_3, natDegreeIdentity, hL171]
    congr 1
    field_simp
    ring
  have h1b: w (1+(u 0+u 1) / u 3) = 1 := by
    rw [show 1+(u 0+u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, hL43]
  have hL178: w (gam_3 D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, hL144]
    rw [hL144]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) w694113) hL33
  have hL198: w ((subringIdentity D (u 1) - subringIdentity D (u 3))*(u 0 / u 3*(subringIdentity D (u 0) - subringIdentity D (u 1)))) = M := by
    rw [map_mul, map_mul, hL53, hM, mul_assoc]
  have hL258: (subringIdentity D (u 1) - subringIdentity D (u 3))*(u 0 / u 3*(subringIdentity D (u 0) - subringIdentity D (u 1))) ≠ 0 :=
    mul_ne_zero hL84 (mul_ne_zero (div_ne_zero h0 h3) hL92)
  have hr: w (gam_3 D δ q u /
      ((subringIdentity D (u 1) - subringIdentity D (u 3))*(u 0 / u 3*(subringIdentity D (u 0) - subringIdentity D (u 1))))) = 1 := by
    rw [map_div₀, hL178, hL198, div_self hL226]
  have w759487: (∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0 =
      (u 1 / u 3*(subringIdentity D (u 1) - subringIdentity D (u 3))^7) *
        (u 0 / u 3*(u 1 / u 3)*(subringIdentity D (u 0) - subringIdentity D (u 1))^7)*(u 2 / u 3)^2 *
        (gam_3 D δ q u /
          ((subringIdentity D (u 1) - subringIdentity D (u 3))*(u 0 / u 3*(subringIdentity D (u 0) - subringIdentity D (u 1)))))^7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold isUnitIffEval
  rw [w759487, map_mul, map_pow w (gam_3 D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, hL43, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, hL53]
theorem w097956 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: CondSuccCondition D w u) (h13: w (u 1) < w (u 3)) (hR: dEqAdd D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7) :
    False := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL7: (2: F) ≠ 0 := two_ne_zero
  have hL20 := hS K F D u hu w δ q h2 hδ hq
  have hL12: dEqAdd D w δ u = maxNonnegative_2 D w δ u := hL20.2.2 hnn
  have hpos: 0 < maxWronskianRatio D w u*pairedWronskianRatio D w u := by
    refine zero_lt_iff.2 fun h0 => hL20.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have hL56: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw: w (u 0+u 1) = w (u 2+u 3) := by
    rw [show u 0+u 1 = -(u 2+u 3) by linear_combination hsum, Valuation.map_neg]
  have hL1: w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0+u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23: w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2+u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA: maxCoordinateValuation w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (hL1.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp: ∀ i j, pp D w u i j =
      w (u i / u 3)*w (u j / u 3)*w (subringIdentity D (u i) - subringIdentity D (u j))^7 := by
    intro i j
    unfold pp
    rw [hnA, w190808 D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle: ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hL56), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha: ∀ i j, pp D w u i j ≤
      max (w (u i / u 3)*w (subringIdentity D (u i) - subringIdentity D (u 3))^7)
        (w (u j / u 3)*w (subringIdentity D (u j) - subringIdentity D (u 3))^7) := by
    intro i j
    rw [hpp]
    have hm: w (subringIdentity D (u i) - subringIdentity D (u j)) ≤
        max (w (subringIdentity D (u i) - subringIdentity D (u 3))) (w (subringIdentity D (u j) - subringIdentity D (u 3))) := by
      have := Valuation.map_sub w (subringIdentity D (u i) - subringIdentity D (u 3)) (subringIdentity D (u j) - subringIdentity D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3)*w (u j / u 3)*w (subringIdentity D (u i) - subringIdentity D (u 3))^7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3)*(w (u i / u 3)*w (subringIdentity D (u i) - subringIdentity D (u 3))^7) := by ac_rfl
        _ ≤ 1*(w (u i / u 3)*w (subringIdentity D (u i) - subringIdentity D (u 3))^7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3)*w (u j / u 3)*w (subringIdentity D (u j) - subringIdentity D (u 3))^7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3)*(w (u j / u 3)*w (subringIdentity D (u j) - subringIdentity D (u 3))^7) := by ac_rfl
        _ ≤ 1*(w (u j / u 3)*w (subringIdentity D (u j) - subringIdentity D (u 3))^7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3: ∀ k, pp D w u k 3 = w (u k / u 3)*w (subringIdentity D (u k) - subringIdentity D (u 3))^7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak: ∀ k, w (u k / u 3)*w (subringIdentity D (u k) - subringIdentity D (u 3))^7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (pairedWronskianRatio D w u) := by
    intro k
    rw [← hp3]
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
    · refine le_of_eq_of_le ?_ zero_le
      show pp D w u 3 3 = 0
      rw [hpp, sub_self]; simp
    · omega
  have hL159: maxWronskianRatio D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h: maxWronskianRatio D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (pairedWronskianRatio D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz: maxNonnegative_2 D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 := hL12.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have hL165: maxWronskianRatio D w u ≤ pp D w u 1 3 := hL159.trans (max_le le_rfl hc)
    have key := w120589 D w δ q u hL7 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos hL165
    have hL2 := hL (Equiv.refl _) (gam_3 D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change isUnitIffEval w u (gam_3 D δ q u / u 0) < dEqAdd D w δ u at hL2
    rw [hR] at hL2
    exact absurd key (not_le.2 hL2)
  · have e0: swap (0: Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1: swap (0: Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2: swap (0: Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have w694113: swap (0: Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have hL4: (u ∘ swap (0: Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1: (u ∘ swap (0: Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have hL3: (u ∘ swap (0: Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, w694113]
    have hL42 := w820947 hu (swap (0: Fin 4) 1)
    have hL27: maxWronskianRatio D w (u ∘ swap (0: Fin 4) 1) = maxWronskianRatio D w u := w673960 D w u _
    have hL14: pairedWronskianRatio D w (u ∘ swap (0: Fin 4) 1) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio
      rw [w259260, w259260, e0, e1, e2, w694113, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (subringIdentity D (u 1))]
      congr 1
      ac_rfl
    have hL22: CondSuccCondition D w (u ∘ swap (0: Fin 4) 1) := by
      refine ⟨by rw [hL27, hL14]; exact hnn, ?_, ?_⟩
      · rw [hL4, hv1, add_comm, hL1]; exact hN.2.1
      · rw [hL4, hv1, hL3, add_comm]; exact hN.2.2
    have hL83: w ((u ∘ swap (0: Fin 4) 1) 1) < w ((u ∘ swap (0: Fin 4) 1) 3) := by
      rw [hv1, hL3, hL1]; exact h13
    have hL109 := hS K F D (u ∘ swap (0: Fin 4) 1) hL42 w δ q h2 hδ hq
    have hL210: maxNonnegative_2 D w δ (u ∘ swap (0: Fin 4) 1) =
        (maxWronskianRatio D w (u ∘ swap (0: Fin 4) 1)*pairedWronskianRatio D w (u ∘ swap (0: Fin 4) 1))^7 := by
      rw [← hL109.2.2 hL22.1, hL20.2.1 (swap (0: Fin 4) 1), hR, hL27, hL14]
    have hL252: 0 < maxWronskianRatio D w (u ∘ swap (0: Fin 4) 1)*pairedWronskianRatio D w (u ∘ swap (0: Fin 4) 1) := by
      rw [hL27, hL14]; exact hpos
    have hL95: maxWronskianRatio D w (u ∘ swap (0: Fin 4) 1) ≤ pp D w (u ∘ swap (0: Fin 4) 1) 1 3 := by
      rw [hL27, w259260, e1, w694113]; exact hL159.trans (max_le hc le_rfl)
    have hL203: (u ∘ swap (0: Fin 4) 1) 0+(u ∘ swap (0: Fin 4) 1) 1 +
        (u ∘ swap (0: Fin 4) 1) 2+(u ∘ swap (0: Fin 4) 1) 3 = 0 := by
      have := hL42.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := w120589 D w δ q (u ∘ swap (0: Fin 4) 1) hL7 hL42.ne
      (hL42.off 0 1 (by decide)) hL203 hδ hq hL22 hL83 hL210 hL252 hL95
    have hL2 := hL (swap (0: Fin 4) 1)
      (gam_3 D δ q (u ∘ swap (0: Fin 4) 1) / (u ∘ swap (0: Fin 4) 1) 0) (Or.inl ⟨hL22, rfl⟩)
    rw [hR, ← hL27, ← hL14] at hL2
    exact absurd key (not_le.2 hL2)
theorem w282283 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ maxCoordinateValuation w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)
theorem w035794 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w282283]
  rfl
theorem w445472 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ maxWronskianRatio D w u
    rw [w035794]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ maxWronskianRatio D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [w035794]; simp
      _ ≤ maxWronskianRatio D w (u ∘ σ) :=
          Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
theorem w098447 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (σ: Perm (Fin 4)) (hu: SubMatrixRelEqCases D u): SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w385032 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {w: Valuation F Γ} {δ q: F → F} {u: Fin 4 → F} (σ: Perm (Fin 4))
    (hL180: dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u) (hL: SubmoduleCondition D w δ q u) :
    SubmoduleCondition D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [hL180]
  exact hL (σ*τ) E hE
theorem w635691 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: CondSuccCondition D w u) (h31: w (u 3) < w (u 1)) (hR: dEqAdd D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key: ∀ σ: Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 hL59
    have hu' := w098447 σ hu
    have hep := w445472 D w u σ
    have hnn' : pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio
      rw [w035794, w035794, s0, s1, s2, hL59]
      exact max_comm _ _
    have h4: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum: w ((u ∘ σ) 0+(u ∘ σ) 1) = w (u 0+u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2+u 3 = -(u 0+u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : CondSuccCondition D w (u ∘ σ) := by
      unfold CondSuccCondition at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, hL59] using hN.2.1
    have hL174: w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, hL59] using h31
    have hR' : dEqAdd D w δ (u ∘ σ) = (maxWronskianRatio D w (u ∘ σ)*pairedWronskianRatio D w (u ∘ σ))^7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact w097956 hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (w385032 σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' hL174 hR'
  exact key (swap 0 2*swap 1 3) (by decide) (by decide) (by decide) (by decide)
theorem w800981 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g / h) = D g / g - D h / h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w694581 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
theorem w836946 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) {x b: F}
    (hx: x ≠ 0) (hb: b ≠ 0) :
    w (b*jjImpl D δ (-x) b - b*jjImpl D δ x b) ≤ w (D b) := by
  have hL7: (2: F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h0: δ 0 = 0 := by
    have := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at this
    simpa using this
  have hs: w (δ (-x)+δ x) ≤ w 2*w x := by
    have := hδ.add (-x) x
    rw [neg_add_cancel, h0, Valuation.map_neg, max_self,
      show (0: F) - δ (-x) - δ x = -(δ (-x)+δ x) by ring, Valuation.map_neg] at this
    exact this
  have key: b*jjImpl D δ (-x) b - b*jjImpl D δ x b = -(δ (-x)+δ x)*D b / (2*x) := by
    unfold jjImpl symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos: 0 < w 2*w x := by
    exact mul_pos ((Valuation.pos_iff w).2 hL7) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x)+δ x)*w (D b) ≤ (w 2*w x)*w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b)*(w 2*w x) := mul_comm _ _
theorem w699961 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) :
    D ((u 0+u 1) / u 3) = -(u 2 / u 3)*subringIdentity D (u 2 / u 3) ∧
    (u 0+u 1) / u 3*subringIdentity D (u 1 / u 3) =
      -(u 2 / u 3)*subringIdentity D (u 2 / u 3) - u 0 / u 3*subringIdentity D (u 0 / u 1) ∧
    gam_3 D δ q u*(1+(u 0+u 1) / u 3)^2 =
      ((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))^2 +
      q (-u 1 / u 3) / (-u 1 / u 3)^2*D ((u 0+u 1) / u 3)^2 +
      q ((u 0+u 1) / u 3)*subringIdentity D (u 1 / u 3)^2 +
      (u 0+u 1) / u 3*subringIdentity D (u 1 / u 3)*D ((u 0+u 1) / u 3) +
      subringIdentity D (u 1 / u 3)*(u 0 / u 3*subringIdentity D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb: (u 0+u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have hL18: D ((u 0+u 1) / u 3) = -(u 2 / u 3)*subringIdentity D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold subringIdentity; field_simp
  have hrel: (u 0+u 1) / u 3*subringIdentity D (u 1 / u 3) =
      -(u 2 / u 3)*subringIdentity D (u 2 / u 3) - u 0 / u 3*subringIdentity D (u 0 / u 1) := by
    rw [w800981 D h1 h3, w800981 D h2 h3, w800981 D h0 h1]
    field_simp
    linear_combination u 1*u 3*hD - u 1*D (u 3)*hsum
  refine ⟨hL18, hrel, ?_⟩
  have hL39: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b: 1+(u 0+u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by
    rw [neg_div, w694581]
  have hL51: subringIdentity D ((u 0+u 1) / u 3) = D ((u 0+u 1) / u 3) / ((u 0+u 1) / u 3) := rfl
  have hL160: D ((u 0+u 1) / u 3) - (u 0+u 1) / u 3*subringIdentity D (u 1 / u 3) =
      u 0 / u 3*subringIdentity D (u 0 / u 1) := by
    rw [hL18, hrel]; ring
  unfold gam_3 natDegreeIdentity
  simp only []
  rw [hU, hL51, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0+u 1) / u 3
  set o := subringIdentity D (u 1 / u 3)
  rw [← hL160]
  field_simp
theorem w576114 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hL10: ∀ i, w (u i) = w (u 3)) (hb: w (u 0+u 1) < w (u 3))
    (hrp: w (subringIdentity D (u 2 / u 3)) ≤ w (subringIdentity D (u 0 / u 1)))
    (hpe: w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 1 / u 3)))
    (hp0: 0 < w (subringIdentity D (u 0 / u 1)))
    (hx: w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^8 ≤
      w (subringIdentity D (u 1 / u 3))*w (subringIdentity D (u 0 / u 1))^7) :
    w (gam_3 D δ q u) = w (subringIdentity D (u 1 / u 3))*w (subringIdentity D (u 0 / u 1)) := by
  obtain ⟨hL18, hrel, w354342⟩ := w699961 D δ q u hu
  have h3 := hu.ne 3
  have hL185: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit: ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, hL10 i, div_self hL185]
  set p := w (subringIdentity D (u 0 / u 1)) with hp
  set r := w (subringIdentity D (u 2 / u 3)) with hr
  set e := w (subringIdentity D (u 1 / u 3)) with he
  set b := (u 0+u 1) / u 3 with w860044
  have hL39: b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb: w b < 1 := by
    rw [w860044, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have hL176: w (1+b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0: 0 < e := lt_trans hp0 hpe
  have hep: 0 < e*p := mul_pos he0 hp0
  have hL21: w (D b) = r := by
    rw [hL18, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe: w b*e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp: p*p < e*p := mul_lt_mul_of_pos_right hpe hp0
  have hL128: r*r < e*p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2: w (b*jjImpl D δ (u 1 / u 3) b)^2 < e*p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3: p^3 < e^3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos: 0 < e*p^4 := mul_pos he0 (pow_pos hp0 4)
    calc e*p^7 = (e*p^4)*p^3 := by rw [mul_assoc, ← pow_add]
      _ < (e*p^4)*e^3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e*p)^4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hL184: w (b*jjImpl D δ (-u 1 / u 3) b)^2 < e*p := by
    have hd := w836946 D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) hL39
    rw [hL21] at hd
    have hle: w (b*jjImpl D δ (-u 1 / u 3) b) ≤ max (w (b*jjImpl D δ (u 1 / u 3) b)) r := by
      have: b*jjImpl D δ (-u 1 / u 3) b =
          (b*jjImpl D δ (-(u 1 / u 3)) b - b*jjImpl D δ (u 1 / u 3) b)+b*jjImpl D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) hL128
  have hL40: w (q (-u 1 / u 3) / (-u 1 / u 3)^2) ≤ 1 := by
    have hU: w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have hL107: w (q (-u 1 / u 3) / (-u 1 / u 3)^2*D b^2) < e*p := by
    rw [map_mul, map_pow, hL21]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le hL40) ?_
    rw [pow_two]; exact hL128
  have hL243: w (q b*subringIdentity D (u 1 / u 3)^2) < e*p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b)*e^2 ≤ w b^2*e^2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b*e)*(w b*e) := by rw [← mul_pow, pow_two]
      _ ≤ p*p := mul_le_mul' hbe hbe
      _ < e*p := hpp
  have hL172: w (b*subringIdentity D (u 1 / u 3)*D b) < e*p := by
    rw [map_mul, map_mul, ← he, hL21]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have hL23: w ((b*jjImpl D δ (-u 1 / u 3) b)^2) < e*p := by rw [map_pow]; exact hL184
  have hL: w (subringIdentity D (u 1 / u 3)*(u 0 / u 3*subringIdentity D (u 0 / u 1))) = e*p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR: w ((b*jjImpl D δ (-u 1 / u 3) b)^2+q (-u 1 / u 3) / (-u 1 / u 3)^2*D b^2 +
      q b*subringIdentity D (u 1 / u 3)^2+b*subringIdentity D (u 1 / u 3)*D b) < e*p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt hL23 hL107)) hL243)) hL172)
  have hsum := congrArg w w354342
  rw [map_mul, map_pow, hL176, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum
theorem w673247 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (hN: CondSuccCondition D w u) (hL10: ∀ i, w (u i) = w (u 3)) (hnA: maxCoordinateValuation w u = w (u 3)) :
    maxNonnegative D w δ u = w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^7 := by
  have hL47: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 3)
  unfold maxNonnegative
  simp only [hN, ↓reduceIte]
  have hj: nonnegativeMaxNonnegative D δ u = (u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3) / u 1 := by
    unfold nonnegativeMaxNonnegative; field_simp [hL0 1, hL0 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    hL10 0, hL10 1, hL10 2, hnA, div_pow]
  generalize w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp
theorem w638050 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (E: F)
    (hL0: ∀ i, u i ≠ 0) (hL10: ∀ i, w (u i) = w (u 3)) :
    isUnitIffEval w u (E / u 0) = (w E^7)^7 := by
  have hL47: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 3)
  unfold isUnitIffEval
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, hL10 0, hL10 1, hL10 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp
theorem w598632 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hN: CondSuccCondition D w u) (h13: w (u 1) = w (u 3))
    (hrp: w (subringIdentity D (u 2 / u 3)) ≤ w (subringIdentity D (u 0 / u 1)))
    (hL12: dEqAdd D w δ u = maxNonnegative_2 D w δ u) (hR: dEqAdd D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7)
    (hL65: dEqAdd D w δ u ≠ 0) :
    dEqAdd D w δ u ≤ isUnitIffEval w u (gam_3 D δ q u / u 0) := by
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hL15: u 0+u 1 = -(u 2+u 3) := by
    have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw: w (u 0+u 1) = w (u 2+u 3) := by rw [hL15, Valuation.map_neg]
  have hL1: w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0+u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23: w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2+u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hL10: ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact hL1.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with w948971
  have hL47: A ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 3)
  have hnA: maxCoordinateValuation w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (hL10 i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp: ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j))^7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hL10 i, hL10 j, hnA, pow_two, mul_comm (A*A),
      mul_div_assoc, div_self (mul_ne_zero hL47 hL47), mul_one]
  set p := w (subringIdentity D (u 0 / u 1)) with hp
  set r := w (subringIdentity D (u 2 / u 3)) with hr
  set e := w (subringIdentity D (u 1 / u 3)) with he
  have hl: ∀ i j, subringIdentity D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => w800981 D (hL0 i) (hL0 j)
  have hc: ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have: D (u 0) / u 0 - D (u 3) / u 3 = subringIdentity D (u 0 / u 1)+subringIdentity D (u 1 / u 3) := by
        rw [hl, hl]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]
      exact le_trans (Valuation.map_add w _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← hl]; exact le_max_left _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [← hl]; exact le_max_of_le_right (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]
      exact zero_le
  have hL175: ∀ i j, w (subringIdentity D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM: max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn: pairedWronskianRatio D w u = p^7 := by
    unfold pairedWronskianRatio; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have hL31: maxWronskianRatio D w u ≤ (max e p)^7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (hL175 _ _) 7
  have hpe: p < e := by
    have h1: p^7 < (max e p)^7 := hnn ▸ lt_of_lt_of_le hN.1 hL31
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep: maxWronskianRatio D w u ≤ e^7 := by rw [← max_eq_left hpe.le]; exact hL31
  have hL190: e^7 ≤ maxWronskianRatio D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0: 0 < p := by
    refine zero_lt_iff.2 fun h => hL65 ?_
    rw [hR, hnn, h]; simp
  have hL6: smallerPairValuationRatio w u = 1 := by
    unfold smallerPairValuationRatio
    rw [hnA, hL10 0, hL10 1, hL10 2, ← w948971]
    simp only [max_self, min_self]
    exact div_self hL47
  set X := w ((u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)) with hX
  have hjs: maxNonnegative D w δ u = X^7 := w673247 D w δ u hL0 hN hL10 hnA
  have hL166: X^8 ≤ e*p^7 := by
    have hz: (smallerPairValuationRatio w u*maxWronskianRatio D w u)^6*maxNonnegative D w δ u^8 ≤ dEqAdd D w δ u := by
      rw [hL12]; unfold maxNonnegative_2; exact le_max_of_le_right (le_max_left _ _)
    rw [hL6, one_mul, hjs, hR, hnn] at hz
    have hpos: 0 < maxWronskianRatio D w u^6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) hL190) 6
    have h1: (X^8)^7 ≤ (e*p^7)^7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc maxWronskianRatio D w u^6*(X^8)^7 = maxWronskianRatio D w u^6*(X^7)^8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (maxWronskianRatio D w u*p^7)^7 := hz
        _ = maxWronskianRatio D w u^6*(maxWronskianRatio D w u*(p^7)^7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ maxWronskianRatio D w u^6*(e^7*(p^7)^7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = maxWronskianRatio D w u^6*(e*p^7)^7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have hL233: ∀ i, w (u i) = w (u 3) := hL10
  have hL191 := w576114 D w δ q u hu hδ hq hL233 hN.2.2 hrp hpe hp0 hL166
  have hL37: isUnitIffEval w u (gam_3 D δ q u / u 0) = ((e*p)^7)^7 := by
    rw [w638050 w u _ hL0 hL10, hL191]
  rw [hL37, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl
theorem w257846 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w119812 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w493130 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w119812]; rfl
theorem w996396 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [w493130]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w493130] using this
theorem w668948 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: CondSuccCondition D w u) (h13: w (u 1) = w (u 3)) (hR: dEqAdd D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7) :
    False := by
  have hL20 := hS K F D u hu w δ q h2 hδ hq
  have hL65: dEqAdd D w δ u ≠ 0 := hL20.1
  have hL12: dEqAdd D w δ u = maxNonnegative_2 D w δ u := hL20.2.2 hnn
  by_cases hrp: w (subringIdentity D (u 2 / u 3)) ≤ w (subringIdentity D (u 0 / u 1))
  · have hL78 := w598632 D w δ q u hu hδ hq hN h13 hrp hL12 hR hL65
    have hL2 := hL (Equiv.refl _) (gam_3 D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at hL2
    exact absurd hL78 (not_le.2 hL2)
  · set σ: Equiv.Perm (Fin 4) := Equiv.swap 0 2*Equiv.swap 1 3 with hσ
    have hL28: σ 0 = 2 := by decide
    have hσ1: σ 1 = 3 := by decide
    have hσ2: σ 2 = 0 := by decide
    have hL32: σ 3 = 1 := by decide
    have hL4: (u ∘ σ) 0 = u 2 := by simp [hL28]
    have hv1: (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have hL17: (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have hL3: (u ∘ σ) 3 = u 1 := by simp [hL32]
    have hvs: SubMatrixRelEqCases D (u ∘ σ) := w257846 hu σ
    have hL109 := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have hL38: dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := hL20.2.1 σ
    have hL27: maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := w996396 D w u σ
    have hL14: pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio; rw [w493130, w493130, hL28, hσ1, hσ2, hL32]
      exact max_comm _ _
    have hL15: u 0+u 1 = -(u 2+u 3) := by
      have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw: w (u 2+u 3) = w (u 0+u 1) := by rw [hL15, Valuation.map_neg]
    have hL22: CondSuccCondition D w (u ∘ σ) := by
      refine ⟨by rw [hL27, hL14]; exact hnn, ?_, ?_⟩
      · rw [hL4, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [hL4, hv1, hL3, hbw]; exact hN.2.1
    have hL83: w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, hL3]; exact h13.symm
    have hL231: w (subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [hL4, hv1, hL17, hL3]; exact (not_le.1 hrp).le
    have hL78 := w598632 D w δ q (u ∘ σ) hvs hδ hq hL22 hL83 hL231
      (hL109.2.2 (by rw [hL27, hL14]; exact hnn)) (by rw [hL38, hR, hL27, hL14]) (hL38 ▸ hL65)
    have hL2 := hL σ (gam_3 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨hL22, rfl⟩)
    rw [hL38] at hL78
    exact absurd hL78 (not_le.2 hL2)
theorem w678539 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w678307 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w875808 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) {g h: F} (hg: g ≠ 0) (hk: h ≠ 0) :
    jjImpl D δ g h = (δ g / g*subringIdentity D h - δ h / h*subringIdentity D g) / 2 := by
  unfold jjImpl symbol subringIdentity
  field_simp
theorem w724525 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
theorem w938217 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
theorem w744813 {F: Type} [Field F] {w: Valuation F Γ} (hL7: (2: F) ≠ 0)
    {e1 e2 w802905 w538570: F} (h1: w e1 ≤ w 2) (h2: w e2 ≤ w 2) :
    w ((e1*w802905+e2*w538570) / 2) ≤ max (w w802905) (w w538570) := by
  have w503105: 0 < w 2 := (Valuation.pos_iff w).2 hL7
  rw [map_div₀, div_le_iff₀ w503105]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2
theorem w663996 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hL7: (2: F) ≠ 0) {x y: F}
    (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ (-x) (-y) - jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
  have e: jjImpl D δ (-x) (-y) - jjImpl D δ x y =
      ((δ (-y)+δ y) / y*subringIdentity D x+(-(δ (-x)+δ x) / x)*subringIdentity D y) / 2 := by
    rw [w875808 D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), w875808 D δ hx hy,
      w678307, w678307]
    field_simp
    ring
  have hn: ∀ z: F, z ≠ 0 → w ((δ (-z)+δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, w724525 hδ, Valuation.map_neg, max_self] at h
    rw [show (0: F) - δ z - δ (-z) = -(δ (-z)+δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine w744813 hL7 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx
theorem w038090 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hL7: (2: F) ≠ 0) {A B: F}
    (hA: A ≠ 0) (hB: B ≠ 0) :
    w (jjImpl D δ (1 / A) (B / A)+jjImpl D δ A B) ≤ max (w (subringIdentity D (B / A))) (w (subringIdentity D A)) := by
  have hBA: B / A ≠ 0 := div_ne_zero hB hA
  have e: jjImpl D δ (1 / A) (B / A)+jjImpl D δ A B =
      ((A*δ (1 / A)+δ A / A)*subringIdentity D (B / A) +
        (δ (B / A) / (B / A)+δ A / A - δ B / B)*subringIdentity D A) / 2 := by
    rw [w875808 D δ (one_div_ne_zero hA) hBA, w875808 D δ hA hB,
      w678539 D one_ne_zero hA, w678539 D hB hA]
    have h1: subringIdentity D (1: F) = 0 := by unfold subringIdentity; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have hL114: 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB: 0 < w B := (Valuation.pos_iff w).2 hB
  refine w744813 hL7 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel hL114.ne', mul_one] at h
    have e2: A*δ (1 / A)+δ A / A = δ 1 - (δ 1 - A*δ (1 / A) - 1 / A*δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (w938217 hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ hL114.ne'] at h
    have e2: δ (B / A) / (B / A)+δ A / A - δ B / B =
        -((δ B - B / A*δ A - A*δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h
theorem w403219 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ q: F → F} (hq: BoundMaxOfFnData w δ q) {g h: F} (hg: g ≠ 0) (hk: h ≠ 0) :
    w (natDegreeIdentity D δ q g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))^2 := by
  set m := max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
  have hj: w (jjImpl D δ g h) ≤ m := le_max_left _ _
  have hg' : w (subringIdentity D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (subringIdentity D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL40: ∀ z: F, z ≠ 0 → w (q z / z^2) ≤ 1 := by
    intro z hz
    have hz2: 0 < w z^2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m^2)]
    exact mul_le_mul' (hL40 g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m^2)]
    exact mul_le_mul' (hL40 h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'
theorem w633866 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (hL0: ∀ i, v i ≠ 0) (hL7: (2: F) ≠ 0)
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (a s X: Γ) (ha: 0 < a) (hL9: w (v 2) = a)
    (h3a: w (v 3) = a) (h0: w (v 0) ≤ s*a) (h1: w (v 1) ≤ s*a) (hs: s < 1) (hX: 0 < X)
    (hK: (w (v 0)*w (v 1)*w (jjImpl D δ (v 1 / v 3) (v 0 / v 3))^7 / a^2)^2 ≤ X)
    (hL68: (s*(w (v 0)*a*w (subringIdentity D (v 0 / v 3))^7 / a^2))^2 ≤ X)
    (hL73: (s*(w (v 1)*a*w (subringIdentity D (v 1 / v 3))^7 / a^2))^2 ≤ X)
    (hP: X ≤ (w (v 1)*a*w (subringIdentity D (v 1 / v 3))^7 / a^2) *
      (w (v 0)*w (v 1)*w (subringIdentity D (v 0 / v 1))^7 / a^2))
    (h23: w (subringIdentity D (v 2 / v 3)) < w (subringIdentity D (v 0 / v 1))) :
    X^7 ≤ isUnitIffEval w v (v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2 +
      subringIdentity D (v 1 / v 3)*gam D v / v 2) := by
  have hx0: 0 < w (v 0) := (Valuation.pos_iff w).2 (hL0 0)
  have hx1: 0 < w (v 1) := (Valuation.pos_iff w).2 (hL0 1)
  have hL3: v 3 ≠ 0 := hL0 3
  set x0 := w (v 0) with w122803
  set x1 := w (v 1) with w442253
  set hL19 := w (subringIdentity D (v 1 / v 3)) with w397075
  set w191182 := w (subringIdentity D (v 0 / v 1)) with w887085
  set w515333 := w (subringIdentity D (v 0 / v 3)) with w500026
  set w721339 := w (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) with w419144
  set w034071 := x1*a*hL19^7 / a^2 with w678814
  set w214119 := x0*x1*w191182^7 / a^2 with w471746
  have hL118: 0 < w034071*w214119 := lt_of_lt_of_le hX hP
  have hL211: 0 < hL19 := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul hL118.ne') ?_
    rw [w678814, h]; simp
  have hL146: 0 < w191182 := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul hL118.ne') ?_
    rw [w471746, h]; simp
  set c := x0*x1^2*a^4 with hcd
  have hΦ: c*(hL19*w191182 / a)^7 = w034071*w214119 := by
    rw [hcd, w678814, w471746]
    field_simp
  have key: ∀ y: Γ, c*y^7 < X → y < hL19*w191182 / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa: x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have hL229: x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have hL81: s^6*X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set scaledMinorValuationRatio := subringIdentity D (v 1 / v 3)*subringIdentity D (v 0 / v 1) / v 2 with w758586
  have hmn: w scaledMinorValuationRatio = hL19*w191182 / a := by
    rw [w758586, map_div₀, map_mul, hL9]
  have hE: v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2+subringIdentity D (v 1 / v 3)*gam D v / v 2 =
      scaledMinorValuationRatio+(subringIdentity D (v 1 / v 3)*subringIdentity D (v 2 / v 3) / v 2 +
        v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2) := by
    rw [w758586]; unfold gam; ring
  have hr1: w (subringIdentity D (v 1 / v 3)*subringIdentity D (v 2 / v 3) / v 2) < w scaledMinorValuationRatio := by
    rw [hmn, map_div₀, map_mul, hL9]
    set w419661 := w (subringIdentity D (v 2 / v 3))
    show hL19*w419661 / a < hL19*w191182 / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 hL211) (inv_pos.2 ha)
  have hL90: prodMemF D δ q (v ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold prodMemF
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn: w (jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max w721339 (max hL19 w515333) := by
    have e := w663996 D hδ hL7 (div_ne_zero (hL0 1) hL3) (div_ne_zero (hL0 0) hL3)
    rw [show jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      jjImpl D δ (v 1 / v 3) (v 0 / v 3))+jjImpl D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have hL207: w (prodMemF D δ q (v ∘ Equiv.swap 0 2)) ≤ max w721339 (max hL19 w515333)^2 := by
    rw [hL90]
    refine le_trans (w403219 D hq (neg_ne_zero.2 (div_ne_zero (hL0 1) hL3))
      (neg_ne_zero.2 (div_ne_zero (hL0 0) hL3))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [w678307, w678307]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hL125: ∀ t: Γ, c*(x0*t^2 / a^2)^7 < X → x0*t^2 / a^2 < w scaledMinorValuationRatio := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax: x0*max w721339 (max hL19 w515333)^2 / a^2 < w scaledMinorValuationRatio := by
    rcases max_choice w721339 (max hL19 w515333) with hm | hm <;> rw [hm]
    · refine hL125 _ (lt_of_le_of_lt ?_ hL81)
      have e: c*(x0*w721339^2 / a^2)^7 = (x0 / a)^6*(x0*x1*w721339^7 / a^2)^2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice hL19 w515333 with hm' | hm' <;> rw [hm'] <;>
        refine hL125 _ (lt_of_le_of_lt ?_ hL81)
      · have e: c*(x0*hL19^2 / a^2)^7 = (x0 / a)^6*((x0 / a)*w034071)^2 := by
          rw [hcd, w678814]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ hL73)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e: c*(x0*w515333^2 / a^2)^7 =
            (x0 / a)^6*((x1 / a)*(x0*a*w515333^7 / a^2))^2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ hL68)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hL229 le_rfl) 2
  have hL192: w (v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2) < w scaledMinorValuationRatio := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, hL9, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl hL207
  have hw: w (v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2+subringIdentity D (v 1 / v 3)*gam D v / v 2) =
      w scaledMinorValuationRatio := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 hL192)
  unfold isUnitIffEval
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    hL9, h3a, ← hΦ, hcd]
  field_simp
  rfl
theorem w591319 {x y: Γ} (h: x^7 ≤ y^7): x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))
theorem w412530 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (a: Γ)
    (hle: ∀ i, w (v i) ≤ a) (k: Fin 4) (hk: w (v k) = a): maxCoordinateValuation w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))
theorem w997818 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring
theorem w458539 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) (hi: u i ≠ 0): pp D w u i i = 0 := by
  unfold pp subringIdentity
  rw [div_self hi]
  simp
theorem w420150 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) (hi: u i ≠ 0) (hj: u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e: subringIdentity D (u j / u i) = -subringIdentity D (u i / u j) := by
    rw [w678539 D hj hi, w678539 D hi hj]; ring
  rw [e, neg_pow, show ((-1: F)^7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]
theorem w239102 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (a: Γ) (hA: maxCoordinateValuation w u = a)
    (hL9: w (u 2) = a) (h3a: w (u 3) = a) (k: Fin 4) (hk: w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e: subringIdentity D (u k / u 2) = subringIdentity D (u k / u 3) - subringIdentity D (u 2 / u 3) := by
    rw [w678539 D (hL0 k) (hL0 2), w678539 D (hL0 k) (hL0 3),
      w678539 D (hL0 2) (hL0 3)]; ring
  have hb: w (subringIdentity D (u k / u 2)) ≤ max (w (subringIdentity D (u k / u 3))) (w (subringIdentity D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, hL9, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)
theorem w857912 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (hsum: u 0+u 1+u 2+u 3 = 0) :
    u 2*subringIdentity D (u 2 / u 3) = -((u 0+u 1)*subringIdentity D (u 1 / u 3)) - u 0*subringIdentity D (u 0 / u 1) ∧
    u 2*subringIdentity D (u 2 / u 3) = -((u 0+u 1)*subringIdentity D (u 0 / u 3))+u 1*subringIdentity D (u 0 / u 1) := by
  have hl: ∀ i, u i*subringIdentity D (u i) = D (u i) := fun i => by unfold subringIdentity; field_simp [hL0 i]
  have hD: u 0*subringIdentity D (u 0)+u 1*subringIdentity D (u 1)+u 2*subringIdentity D (u 2)+u 3*subringIdentity D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [w678539 D (hL0 2) (hL0 3), w678539 D (hL0 1) (hL0 3),
    w678539 D (hL0 0) (hL0 1), w678539 D (hL0 0) (hL0 3)]
  constructor <;> linear_combination hD - subringIdentity D (u 3)*hsum
theorem w225700 {a s E N w248954 w959590 hL26 xj w122661 w191182 w419661: Γ} (ha: 0 < a) (hs0: 0 < s)
    (hs: s < 1) (hE: 0 < E) (hxi: hL26 = s*a) (hxj: xj ≤ hL26)
    (h: a*w419661 ≤ max (hL26*w122661) (xj*w191182)) (hpi: hL26*a*w122661^7 / a^2 ≤ E)
    (hL181: w248954 = hL26*xj*w191182^7 / a^2) (hL36: w959590 = w419661^7) (hN: N = max w248954 w959590)
    (hsN: s^2*E ≤ N): w959590 ≤ w248954 := by
  have hL140: 0 < a^7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have hL29: N = w959590 := by rw [hN]; exact max_eq_right hc.le
    have e: (hL26*w122661)^7 = a^7*(s^6*(hL26*a*w122661^7 / a^2)) := by
      rw [hxi]; field_simp
    have h7: a^7*w959590 ≤ a^7*(s^6*E) := by
      rw [hL36, ← mul_pow]
      calc (a*w419661)^7 ≤ (hL26*w122661)^7 := pow_le_pow_left₀ zero_le h1 7
        _ = a^7*(s^6*(hL26*a*w122661^7 / a^2)) := e
        _ ≤ a^7*(s^6*E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have w376869 := (mul_le_mul_iff_of_pos_left hL140).1 h7
    have hlt: s^6*E < s^2*E := by
      rw [show s^6*E = s^4*(s^2*E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq hL29)).trans w376869) (not_le.2 hlt)
  · have hia: hL26 ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7: a^7*w959590 ≤ a^7*w248954 := by
      rw [hL36, ← mul_pow]
      calc (a*w419661)^7 ≤ (xj*w191182)^7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj^5*(xj*(xj    * w191182^7)) := by field_simp
        _ ≤ a^5*(hL26*(xj*w191182^7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a^7*w248954 := by rw [hL181]; field_simp
    exact (mul_le_mul_iff_of_pos_left hL140).1 h7
end w526036
end Arithmetic.LevelSeven
end
end
end
