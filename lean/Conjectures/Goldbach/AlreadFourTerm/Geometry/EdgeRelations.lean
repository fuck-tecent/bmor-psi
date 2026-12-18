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
/- P.M51504 · DirectionalValuations.ValuationIdentityEqToFinset -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
theorem multiplicativeIff {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff
theorem w089301 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a = logLeNatAbs b) (h' : primrecSucc a = primrecSucc b): a = b :=
  le_antisymm ((multiplicativeIff ha hb).2 (.inr ⟨h, h'.ge⟩)) ((multiplicativeIff hb ha).2 (.inr ⟨h.symm, h'.le⟩))
theorem w589295 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, multiplicativeIff hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega
theorem w309752 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl
theorem w295601 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _
theorem valueEqZero_15: logLeNatAbs 1 = 0 := by have := w309752 one_ne_zero one_ne_zero; simp at this; exact this
theorem normRightCongrRight: primrecSucc 1 = 0 := by have := w295601 one_ne_zero one_ne_zero; simp at this; exact this
theorem w814998 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n h => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w650837 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n h => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w259413 (r: ℝ): ∃ Y: Γ, Y ≠ 0 ∧ logLeNatAbs Y = r ∧ primrecSucc Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)): Multiplicative (ℝ ×ₗ ℤ)): Γ), WithZero.coe_ne_zero, by simp [logLeNatAbs], by simp [primrecSucc]⟩
variable {K F: Type} [Field K] [Field F] [Algebra K F]
theorem w749994 (N: ℕ) (L: List F): (univImage N L).Finite := by
  have h: {e: Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N: ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i^e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩
theorem w439672 {N: ℕ} (hN: 0 < N) {L: List F} {a: F} (ha: a ∈ L): a ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual
theorem w467370 {N: ℕ} (hN: 0 < N) {L: List F} {a b: F} (ha: a ∈ L) (hb: b ∈ L) (h0: b ≠ 0) :
    a / b ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h: i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]
theorem w411942 (u: Fin 4 → F): (algebraMapIdentity u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c: Fin 4 × Fin 4 => u c.1+u c.2)).subset <| by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]
theorem w009693 (D: Derivation K F F) (δ: F → F) (u: Fin 4 → F) (i: Fin 4): u i ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
theorem v323729 {D: Derivation K F F} {δ: F → F} {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) {w v: Valuation F Γ}
    (h: ∀ g ∈ algebraMapIff D δ u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i: Fin 4): valuationIdentity w u i = valuationIdentity v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have w573381: maxCoordinateValuation v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j))
    have h1 := (h _ (w467370 (by norm_num) (w009693 D δ u k) (w009693 D δ u j) (hu j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2 (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (w439672 (by norm_num) (w009693 D δ u k))).1
  unfold valuationIdentity
  rw [w573381, show maxCoordinateValuation w u = w (u j) from hj, e, e]
end Arithmetic.LevelSeven
end

/- P.M78077 · DirectionalValuations.EdgeDir -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem DualNumberInProof.w101069 {p: ℕ} (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F} (H: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  have hh: h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w589295 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)
theorem w091661 {ι: Type} {f: ι → ℤ} (hf: f.support.Finite) (h0: ∀ i, 0 ≤ f i) (hs: ∑ᶠ i, f i ≤ 0)
    (i: ι): f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)
variable {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
theorem ValuationEvalCondition.w946033 (P: C.V → Prop) (h: ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x: C.V} (hx: P x) (y: C.V) :
    P y := by
  have key: ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)
theorem ValuationEvalCondition.max (val: (Σ x, (C.S x).Dir) → Γ) (b: ℝ → Prop) (hb: ∀ r s, b r → r ≤ s → b s)
    (h1: ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d'⟩) = logLeNatAbs (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨x, d'⟩)) → ∀ d', primrecSucc (val ⟨x, d'⟩) = 0))
    (h2: ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧ logLeNatAbs (val e') = logLeNatAbs (val e) - l*primrecSucc (val e))
    (h3: ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e)) {e0} (n0: val e0 ≠ 0) (hL2: b (logLeNatAbs (val e0))) :
    ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A: Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (logLeNatAbs (val ⟨x, d⟩))}
  let m: C.V → ℝ := fun x => if h: x ∈ A then logLeNatAbs (val ⟨x, h.choose⟩) else 0
  have hm: ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → m x = logLeNatAbs (val ⟨x, d⟩) := fun x d n c => by
    have h: x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, w747348⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, hL2⟩
  rw [hm x0 d0 n1 w747348] at hx
  set M := logLeNatAbs (val ⟨x0, d0⟩)
  have top: ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M ∧ primrecSucc (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ w747348)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have: (primrecSucc (val ⟨x, d'⟩): ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt: M < logLeNatAbs (val e') := by rw [el, (p d').2, c]; nlinarith
      have hL1 := hb _ _ w747348 lt.le
      exact absurd (hm e'.1 e'.2 n' hL1 ▸ hx e'.1 ⟨e'.2, n', hL1⟩) (not_le.2 lt)
    · exact h
  have all := C.w946033 (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show primrecSucc (val e) = 0 from o, show logLeNatAbs (val e) = M from c]; simp⟩) ⟨d0, n1, rfl⟩
  have hL0 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, hL0, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; w089301 n n1 c (o.trans hL0.symm)⟩
theorem ValuationEvalCondition.w266572 {e e'} (he: C.Edge e e') {g: F} (hg: g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n: (C.S e.1).w e.2 g ≠ 0): (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧
      logLeNatAbs ((C.S e'.1).w e'.2 g) = logLeNatAbs ((C.S e.1).w e.2 g) - l*primrecSucc ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩
theorem SubMatrixRelEqCases.v639631 {u: Fin 4 → F} (s: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem ValuationEvalCondition.v680926 {u: Fin 4 → F} (s: SubMatrixRelEqCases D u) (hB: algebraMapIdentity u ⊆ B) (x: C.V): Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  C.w946033 (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x
theorem w971804 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (E: F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i)^2 / u (σ 0))*w E^7)^7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end Arithmetic.LevelSeven
end

/- P.M50056 · DirectionalValuations.MulIdentity -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem DualNumberInProof.w758913 {p: ℕ} (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F} (H: S.w d g ≤ S.w d h): S.finsuppStrictBound g ≤ S.finsuppStrictBound h :=
  not_lt.1 fun c => absurd H (not_le.2 (DualNumberInProof.w101069 S d c))
theorem w312799 {w: Valuation F Γ} {u: Fin 4 → F} {i: Fin 4}: w (u i) = maxCoordinateValuation w u ↔ ∀ j, w (u j) ≤ w (u i) :=
  ⟨fun h j => h ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j), fun h =>
    le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => h j)⟩
theorem w571666 (w: Valuation F Γ) (u: Fin 4 → F): ∃ i, w (u i) = maxCoordinateValuation w u :=
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  ⟨j, hj.symm⟩
theorem w612662 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (S: DualNumberInProof 2 K F D) (hm: ¬ MatrixAlgCondition u S) {i: Fin 4}
    (hi: S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (d: S.Dir): S.w d (u i) = maxCoordinateValuation (S.w d) u := by
  refine w312799.2 fun j => ?_
  obtain ⟨c, hc⟩ : ∃ c: K, S.finsuppStrictBound (u j / u i - algebraMap K F c) < 1 := by
    by_contra h; exact hm ⟨i, j, hi, fun c hc => h ⟨c, hc⟩⟩
  have pos: ∀ w: Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [hu i])
  have h0: S.finsuppStrictBound (u j / u i) ≤ 1 := by rw [map_div₀, div_le_one₀ (pos _)]; exact w312799.1 hi j
  have h1: S.finsuppStrictBound (algebraMap K F c) ≤ 1 := by
    simpa using S.finsuppStrictBound.map_sub_le h0 hc.le
  have h2: S.w d (algebraMap K F c) ≤ 1 := by
    rcases eq_or_ne (algebraMap K F c) 0 with z | n
    · simp [z]
    rw [multiplicativeIff (by simpa using n) one_ne_zero] at h1 ⊢
    rw [S.size, S.const]; rwa [S.hPrimrecSuccEqZero] at h1
  have h3: S.w d (u j / u i - algebraMap K F c) < 1 := by
    simpa using DualNumberInProof.w101069 S d (h := 1) (by simpa using hc)
  have h4: S.w d (u j / u i) ≤ 1 := by simpa using (S.w d).map_add_le h3.le h2
  rwa [map_div₀, div_le_one₀ (pos _)] at h4
theorem ValuationEvalCondition.atTopAlgebraMap {u: Fin 4 → F} {B: Set F} (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (s: SubMatrixRelEqCases D u)
    (hB: algebraMapIdentity u ⊆ B): ∃ x, MatrixAlgCondition u (C.S x) := by
  by_contra h
  push_neg at h
  obtain ⟨i, hi⟩ := w571666 (C.S C.root).finsuppStrictBound u
  have pos: ∀ w: Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [s.ne i])
  have all := C.w946033 (fun x => (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) (fun e e' he hx => w312799.2 fun j => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have := (t _ (w467370 (by norm_num) (List.mem_append_left _ (w009693 D _ u j))
      (List.mem_append_left _ (w009693 D _ u i)) (s.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (pos _), div_le_one₀ (pos _)] at this
    exact DualNumberInProof.w758913 _ _ (this.1 (w312799.1 (w612662 s.ne _ (h _) hx e.2) j))) hi
  have z: ∀ j, D (u i / u j) = 0 := fun j => by
    by_contra n
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) n
    exact absurd (w312799.1 (w612662 s.ne _ (h x) (all x) d) j) (not_le.2 lt)
  obtain ⟨a, b, n⟩ := s.atTopAlgebraMap
  have e: u a / u b = u i / u b / (u i / u a) := by field_simp [s.ne a, s.ne b, s.ne i]
  exact n (by rw [e, D.leibniz_div, z, z]; simp)
theorem ValuationEvalCondition.v375454 {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (g: F) (hg: ∀ δ q, g ∈ T δ q)
    (k: ℤ) (P: (Σ x, (C.S x).Dir) → Prop)
    (keep: ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (w076362: ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ primrecSucc ((C.S e.1).w e.2 g)) (x: C.V) :
    ∀ d, d ∉ C.evalInProof_2 x → P ⟨x, d⟩ → k ∣ primrecSucc ((C.S x).w d g) := by
  induction' hn: C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (w076362 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o: primrecSucc ((C.S y).w d' g) = -primrecSucc ((C.S x).w d g) := (t g (hg _ _)).1
  have fin: (Function.support fun a => primrecSucc ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c: a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.evalInProof_2 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1
end Arithmetic.LevelSeven
end

/- P.M74973 · DirectionalValuations.InlPrimrecSucc2 -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
theorem w093844 {a b c: Γ} (h: (c*a^7)^7 < (c*b^7)^7): a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))
theorem w846919: PlaceMaxPermConditionCondition := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, hL9, w890221, hL5, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have w570428: (2: F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0: ∀ x, (C.S x).finsuppStrictBound 2 < 1 := fun x => by simpa using (C.S x).small
  have s2: ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using DualNumberInProof.w101069 (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs: ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq: ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.v680926 s hB C.root
  have w538570: ∀ x d, primrecSucc ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, w752523, w065667, hL8⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using w570428, by simp only [(C.S x).size]⟩, fun _ => w538570 x⟩)
    (fun e e' he n => C.w266572 he (sub _ _ (w439672 (by norm_num) (by simp [rangeEqTop]))) n)
    (fun e => .inr (w538570 _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using w570428) trivial
  have w575353 := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, w214124, w531197, hX⟩ := C.max (fun e => dEqAdd D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨w575353 x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, w731638⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (w091661 g1 (fun i => (h i).trans (g2 i)) w731638 d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.w266572 he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, w165243, normedFieldEqNorm, h1, h2, h3⟩)
      · exact (hL9 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using w890221 K F D u s _ _ v 0 1 7 w165243 (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v w165243 normedFieldEqNorm) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (w575353 _ _) trivial
  have hL7 := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).subgroupEquivIdentity (hq x)
  have hL0: ∀ x, dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.v680926 s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).finsuppStrictBound _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact w089301 (hL7 x).1 w214124 ((rc x d).symm.trans (congrArg logLeNatAbs (hX ⟨x, d⟩))) (by rw [g1, (C.S x).hPrimrecSuccEqZero, w531197])
  have hL3: ∀ x, (C.S x).finsuppStrictBound 2 = Z := fun x => by
    obtain ⟨d⟩ := C.v680926 s hB x
    exact w089301 (by simpa using w570428) w752523 (((C.S x).size d 2).symm.trans (congrArg logLeNatAbs (hL8 ⟨x, d⟩)))
      (by rw [(C.S x).hPrimrecSuccEqZero, w065667])
  set τ := Z^49*X with hτ
  have hL1: τ ≠ 0 := mul_ne_zero (pow_ne_zero _ w752523) w214124
  have hL10: primrecSucc τ = 0 := by rw [w295601 (pow_ne_zero _ w752523) w214124, w650837 w752523, w065667, w531197]; simp
  have hL11: logLeNatAbs τ < logLeNatAbs X := by
    have := s0 C.root
    rw [hL3, w589295 w752523 one_ne_zero, w065667, normRightCongrRight, valueEqZero_15] at this
    rw [w309752 (pow_ne_zero _ w752523) w214124, w814998 w752523]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e: Σ x, (C.S x).Dir) => normedFieldEqNorm D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form: ∀ k x d, ∃ (σ: Equiv.Perm (Fin 4)) (E: F), σ 0 = k ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = isUnitIffEval ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c: Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle: ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.v639631 σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2: ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧ logLeNatAbs (val k e') = logLeNatAbs (val k e) - l*primrecSucc (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.w266572 he hg (g1 ▸ n)
  have v3: ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (hL9 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [primrecSucc]
      · exact (hL5 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have w641148: ∀ k e, val k e ≠ 0 → logLeNatAbs τ < logLeNatAbs (val k e) → ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (logLeNatAbs τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨hL4, hL2, w450000, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).subgroupEquivIdentity (hq x)).1 k
    set a := (∏ i, u i)^2 / u k
    have hL6: ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a*E^7)^7) ∧
        ((C.S x).finsuppStrictBound a*(C.S x).finsuppStrictBound (hL2 - E)^7)^7 ≤ τ := fun d => by
      obtain ⟨σ, E, w456038, h, e⟩ := form k x d
      have := hA K F D _ (s.v639631 hL4) _ _ _ (bs x) (hq x) (C.frob x) d (hL4⁻¹*σ) hL2 E (by simp [w456038, ← w450000]) h0
        (by convert h using 1; ext; simp)
      rw [w971804, w450000, (hL7 x).2.1, hL3, hL0] at this
      exact ⟨E, by rw [e, w971804, w456038]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := hL6 d
    have lt: τ < ((C.S x).finsuppStrictBound a*(C.S x).finsuppStrictBound E^7)^7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, w589295 hL1 (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).finsuppStrictBound.map_eq_of_sub_lt (w093844 (le.trans_lt lt))] at lt
    have all: ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a*hL2^7)^7) := fun d' => by
      obtain ⟨E', e', le'⟩ := hL6 d'
      have := DualNumberInProof.w101069 (C.S x) d' (w093844 (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => w091661 ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low: ∀ k, (∀ e, val k e ≠ 0 → logLeNatAbs (val k e) ≤ logLeNatAbs τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [multiplicativeIff n hL1, hL10]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have: (0: ℝ) ≤ primrecSucc (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, hL0⟩, fun x => ⟨fun d => (congrArg primrecSucc (hX ⟨x, d⟩)).trans w531197, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (hL0 x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [hL0]
    by_cases c: ∀ e, val k e ≠ 0 → logLeNatAbs (val k e) ≤ logLeNatAbs τ
    · exact ⟨τ, hL10, low k c ⟨x, d⟩, (w589295 hL1 w214124).2 (.inl hL11)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, w448801, hY⟩ := w641148 k e n c
      exact ⟨Y, w448801, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c: ∀ k e, val k e ≠ 0 → logLeNatAbs (val k e) ≤ logLeNatAbs τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from hL8 ⟨x, d⟩, show dEqAdd D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, w279962, w448801, hY⟩ := w641148 k e n c
      exact .inl fun x d h => (hL5 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => w279962 ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg primrecSucc (hY ⟨x, d⟩)).trans w448801)
end Arithmetic.LevelSeven
end

/- P.M99343 · DirectionalValuations.AnalyticAtIdentity -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w026877 {N M: ℕ} (h: N ≤ M) {L: List F} {g: F}: g ∈ univImage N L → g ∈ univImage M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem w624235 {N: ℕ} {L: List F} {g: F}: g ∈ univImage N L → g⁻¹ ∈ univImage N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem w783520 {N: ℕ} {L: List F} {g: F} (n: ℕ): g ∈ univImage N L → g^n ∈ univImage (N*n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i*n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem w169389 {N M: ℕ} {L: List F} {g h: F} (w586492: g ≠ 0) :
    g ∈ univImage N L → h ∈ univImage M L → g*h ∈ univImage (N+M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e+f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have: e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 w586492 i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm
theorem w999583 (δ: F → F) (u: Fin 4 → F) (i j: Fin 4): subringIdentity D (u i / u j) ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))
noncomputable def v602622 (D: Derivation K F F) (u: Fin 4 → F) (i j n: Fin 4): F :=
  (u n)⁻¹^2*(u i*(u j*subringIdentity D (u i / u j)^7))
theorem w535065 {w: Valuation F Γ} {u: Fin 4 → F} {n: Fin 4} (h: w (u n) = maxCoordinateValuation w u) (i j: Fin 4) :
    pp D w u i j = w (v602622 D u i j n) := by
  unfold pp v602622
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem w635760 (δ: F → F) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (i j n: Fin 4) :
    v602622 D u i j n ∈ univImage 11 (rangeEqTop D δ u) :=
  have m := fun i => w439672 one_pos (w009693 D δ u i)
  w169389 (N := 1*2) (M := 1+(1+1*7)) (by simp [hu]) (w783520 2 (w624235 (m n)))
    (w169389 (hu i) (m i) (w169389 (hu j) (m j) (w783520 7 (w439672 one_pos (w999583 δ u i j)))))
theorem w848307 (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4): pp D w u i j ≤ maxWronskianRatio D w u :=
  Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem w664948 {u: Fin 4 → F} (s: SubMatrixRelEqCases D u) (w: Valuation F Γ): ∃ i j n, w (u n) = maxCoordinateValuation w u ∧
    maxWronskianRatio D w u = w (v602622 D u i j n) ∧ v602622 D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := w571666 w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e: maxWronskianRatio D w u = w (v602622 D u c.1 c.2 n) := hc.trans (w535065 hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.atTopAlgebraMap
  have := w848307 (D := D) w u i j
  rw [e, z, w535065 hn] at this
  simp [v602622, subringIdentity, s.ne, h] at this
theorem w001056 {u: Fin 4 → F} {w: Valuation F Γ} {i j n} (hn: w (u n) = maxCoordinateValuation w u)
    (h: ∀ k l, w (v602622 D u k l n) ≤ w (v602622 D u i j n)): maxWronskianRatio D w u = w (v602622 D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (w535065 hn c.1 c.2).trans_le (h _ _)) ((w535065 hn i j).symm.trans_le (w848307 w u i j))
theorem w047021 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) {v: Valuation F Γ} {i j n} (hn: primrecSucc (v (u n)) = primrecSucc (maxCoordinateValuation v u))
    (h1: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (f: ∀ i, valuationIdentity v u i = 0 ∨ 7 ≤ valuationIdentity v u i) (n0: v602622 D u i j n ≠ 0): 0 ≤ primrecSucc (v (v602622 D u i j n)) := by
  have hL0: subringIdentity D (u i / u j) ≠ 0 := fun z => n0 (by simp [v602622, z])
  have d0: D (u i / u j) ≠ 0 := fun z => hL0 (by simp [subringIdentity, z])
  have w575353 := div_ne_zero (hu i) (hu j)
  have M: ∀ a b: F, a ≠ 0 → b ≠ 0 → primrecSucc (v (a*b)) = primrecSucc (v a)+primrecSucc (v b) := fun a b ha hb => by
    rw [map_mul, w295601 (by simpa) (by simpa)]
  have P: ∀ (a: F) (k: ℕ), a ≠ 0 → primrecSucc (v (a^k)) = k*primrecSucc (v a) := fun a k ha => by
    rw [map_pow, w650837 (by simpa)]
  have a1 := M _ _ w575353 (hu j)
  have a2 := M _ _ hL0 w575353
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show subringIdentity D (u i / u j)*(u i / u j) = D (u i / u j) from div_mul_cancel₀ _ w575353] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, normRightCongrRight] at a3
  have := h1 _ d0; have hL1 := f i; have fj := f j
  unfold valuationIdentity at hL1 fj
  rw [v602622, M _ _ (by simp [hu]) (by simp [hu, hL0]), M _ _ (hu i) (by simp [hu, hL0]), M _ _ (hu j) (by simp [hL0]),
    P _ _ (inv_ne_zero (hu n)), P _ _ hL0]
  push_cast; omega
theorem w938968: w271748 := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont: ∀ x d, maxWronskianRatio D ((C.S x).w d) u ≠ 0 ∧ logLeNatAbs (maxWronskianRatio D ((C.S x).w d) u) = logLeNatAbs (maxWronskianRatio D (C.S x).finsuppStrictBound u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := w664948 s ((C.S x).w d)
    rw [e, w001056 (w312799.2 fun k => DualNumberInProof.w758913 _ d (w312799.1 hn k)) fun k l =>
      DualNumberInProof.w758913 _ d ((w535065 hn k l).symm.trans_le ((w848307 _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop: ∀ x, (∀ d, 0 ≤ primrecSucc (maxWronskianRatio D ((C.S x).w d) u)) → ¬ MatrixAlgCondition u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.levelSeven x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).subgroupEquivIdentity b.1
    obtain ⟨i, j, n, -, e, n0⟩ := w664948 s (C.S x).finsuppStrictBound
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (multiplicativeIff (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).hPrimrecSuccEqZero]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.atTopAlgebraMap s hB
  obtain ⟨d0⟩ := C.v680926 s hB x
  obtain ⟨Y, -, w448801, hY⟩ := C.max (fun e => maxWronskianRatio D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := w664948 s (C.S x).finsuppStrictBound
      have le: ∀ a, primrecSucc (maxWronskianRatio D ((C.S x).w a) u) ≤ primrecSucc ((C.S x).w a (v602622 D u i j n)) := fun a => by
        have := (w535065 (w612662 s.ne _ (stop x h) hn a) i j).symm.trans_le (w848307 (D := D) _ u i j)
        rw [multiplicativeIff (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (w091661 ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := w664948 s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr: ∀ a b: F, b ≠ 0 → b⁻¹*a ∈ algebraMapIff D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b w277002 hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := w001056 (w312799.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ w467370 (by norm_num)
        (w009693 D _ u k) (w009693 D _ u n) (s.ne n)) (w312799.1 hn k)) fun k l => tr _ _ n0
          (w026877 (by norm_num) (w169389 (inv_ne_zero n0) (w624235 (w635760 _ s.ne i j n)) (w635760 _ s.ne k l n)))
          ((w535065 hn k l).symm.trans_le ((w848307 _ u k l).trans h.le))
      rw [h, h']
      exact C.w266572 he (sub _ _ (w026877 (by norm_num) (w635760 _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := w664948 s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, w165243, normedFieldEqNorm, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q: ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [subringIdentity, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := v323729 s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (w026877 (by norm_num) (w635760 _ s.ne i j n)))).1]
        refine w047021 s.ne ?_ h1 (f v w165243 normedFieldEqNorm) n0
        unfold valuationIdentity at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg primrecSucc (hY ⟨x, d⟩)).trans w448801).ge) m
end Arithmetic.LevelSeven
end

/- P.M14349 · DirectionalValuations.PrimrecSuccEqZero -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w752792 {w: Valuation F Γ} {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (w (a / b)) = primrecSucc (w a) - primrecSucc (w b) := by
  have := w295601 (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega
theorem w877134 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  obtain ⟨n, hn⟩ := w571666 w u
  rw [← hn, ← (w312799 (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using w312799.1 hn (σ j)]; simp
theorem w796070 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (w: Valuation F Γ) (σ: Equiv.Perm (Fin 4)) :
    pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u ↔ ∃ k l, w (v602622 D u (σ 0) (σ 1) 0) < w (v602622 D u k l 0) ∧
      w (v602622 D u (σ 2) (σ 3) 0) < w (v602622 D u k l 0) := by
  obtain ⟨n, hn⟩ := w571666 w u
  have c0: 0 < w ((u 0 / u n)^2) := zero_lt_iff.2 (by simp [hu])
  have e: ∀ i j, pp D w u i j = w (v602622 D u i j 0)*w ((u 0 / u n)^2) := fun i j => by
    rw [w535065 hn, ← map_mul]; congr 1; unfold v602622; field_simp [hu 0, hu n]
  have p: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [w877134]; rfl
  unfold pairedWronskianRatio maxWronskianRatio
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]
theorem w593884 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (S: DualNumberInProof 2 K F D) (d: S.Dir) (σ: Equiv.Perm (Fin 4))
    (h: pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < maxWronskianRatio D S.finsuppStrictBound u): pairedWronskianRatio D (S.w d) (u ∘ σ) < maxWronskianRatio D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (w796070 hu _ σ).1 h
  (w796070 hu _ σ).2 ⟨k, l, DualNumberInProof.w101069 S d a, DualNumberInProof.w101069 S d b⟩
theorem w479188 {L: List F} {w w' : Valuation F Γ} (t: ∀ g ∈ univImage 400 L, (w g ≤ 1 ↔ w' g ≤ 1)) {a b: F}
    (ha: a ∈ univImage 200 L) (hb: b ∈ univImage 200 L): w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | w277002
  · simp
  have := t _ (w169389 (inv_ne_zero w277002) (w624235 hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
theorem w811939 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ: F → F}
    (t: ∀ g ∈ algebraMapIff D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ: Equiv.Perm (Fin 4)) :
    pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u ↔ pairedWronskianRatio D w' (u ∘ σ) < maxWronskianRatio D w' u := by
  have m := fun i j => w026877 (M := 200) (by norm_num) (w635760 (D := D) δ hu i j 0)
  simp only [w796070 hu, ← not_le, w479188 t (m _ _) (m _ _)]
theorem maxBound_6 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (E E' : F) :
    isUnitIffEval w (u ∘ σ) E ≤ max (isUnitIffEval w (u ∘ σ) (E - E')) (isUnitIffEval w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [w971804]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)
theorem w957148 [CharZero K] (S: DualNumberInProof 2 K F D): S.finsuppStrictBound 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using DualNumberInProof.w101069 S d (g := 2) (h := 1) (by simpa using s0)⟩
theorem w361507 [IsAlgClosed K] [CharZero K] (hL: Loc) (hE: SubmonoidEndCondition_2) {u: Fin 4 → F} (s: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {q0 q}
    (b: ∃ t, FieldCharZeroCharZeroQuotData S t) (h0: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (h: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (ty: w830753 u S q ∅)
    (d: S.Dir): SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u ∧ SubmoduleCondition D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := w957148 S
  have hL0 := hS K F D u s _ _ _ s0 S.subgroupEquivIdentity h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have hL1: ∀ {a X: Γ}, a < 1 → X ≠ 0 → a^49*X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form: ∀ σ: Equiv.Perm (Fin 4), ∃ (τ: Equiv.Perm (Fin 4)) (E: F), τ 0 = 0 ∧
      GamEquivCondition D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, primrecSucc Y = 0 ∧ isUnitIffEval (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < dEqAdd D S.finsuppStrictBound S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c: Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [normedFieldEqNorm, dif_pos h', w971804, h'.choose_spec.1, ← w971804] at y
    exact ⟨σ⁻¹*h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have hL3: dEqAdd D (S.w d) (S.δ d) u = dEqAdd D S.finsuppStrictBound S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.finsuppStrictBound _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact w089301 sd.1 hL0.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.hPrimrecSuccEqZero]))
  constructor <;> intro σ E w745764 <;> obtain ⟨τ, E', t0, i', Y, w448801, w223984, y2⟩ := form σ <;>
    refine (maxBound_6 _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.v639631 σ) S _ _ b h0 h d τ E E' t0 w745764 i').trans_lt (by rw [hL0.2.1]; exact hL1 s0 hL0.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold isUnitIffEval at w223984 ⊢
    rw [← map_pow] at w223984 ⊢
    generalize (_: F)^7 = G at w223984 ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have hL2: Y ≠ 0 := fun z => n (by simpa [z] using w223984)
    rw [multiplicativeIff (by simpa) hL2] at w223984 ⊢
    rw [S.size] at w223984
    exact w223984.imp_right fun c => ⟨c.1, by rw [w448801, S.hPrimrecSuccEqZero]⟩
  · exact (((hN K F D _ (s.v639631 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E w745764).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact hL1 (s2 d) sd.1)
  · exact w223984.trans_lt (hL3 ▸ y2)
theorem w415002 {S: DualNumberInProof 2 K F D} {q: F → F} {B: Set F} {d: S.Dir} (h: SubalgebraBaseCondition S q B d) {a: F} (ha: a ∈ B) :
    primrecSucc (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [primrecSucc]
  have := w752792 (w := S.w d) one_ne_zero n
  rw [map_one, normRightCongrRight, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega
end Arithmetic.LevelSeven
end

/- P.M82716 · DirectionalValuations.FiniteLevelSeven -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
theorem w339646: w943127 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs: ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq: ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have low := fun x => (w361507 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.v680926 s hB x).some).1
  have out := C.w946033 (fun x => ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z: NonnegativeMaxNonnegativeCondition D ((C.S e.1).w e.2) u :=
      ⟨i, (w811939 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (w593884 s.ne _ e'.2 _ hi)⟩
    by_cases o: ArithmeticLevelSevenCondition (C.S e.1).finsuppStrictBound u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | MatrixAlgCondition u (C.S x)} C.height (Set.toFinite _) (C.atTopAlgebraMap s hB)
  obtain ⟨n, w271445, hn, mv⟩ := id m
  set S := C.S x
  have pos: ∀ (w: Valuation F Γ) {a: F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no: ¬ ArithmeticLevelSevenCondition S.finsuppStrictBound u := fun o => mv (-1) <| by
    rw [show u w271445 / u n - algebraMap K F (-1) = (u w271445+u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.v680926 s hB x
  set b := u 0+u 3
  have hL0: b ≠ 0 := s.off 0 3 (by decide)
  have hL5: ∀ i j, i ≠ j → S.finsuppStrictBound (u i+u j) = S.finsuppStrictBound b := fun i j h =>
    le_antisymm (DualNumberInProof.w758913 S d0 (eq d0 i j 0 3 h (by decide)).le) (DualNumberInProof.w758913 S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have hL3: ∀ i, S.finsuppStrictBound (u i+u i) < S.finsuppStrictBound (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (w957148 S).1).trans_le (w312799.1 hn i)
  have nb: S.finsuppStrictBound (u n) = S.finsuppStrictBound b := by
    refine le_antisymm ?_ (S.finsuppStrictBound.map_add_le (w312799.1 hn 0) (w312799.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [hL3 i, hL5 i j h ▸ not_le.1 c]
  have hL6: ∀ a, S.finsuppStrictBound (a / b) < 1 ↔ S.finsuppStrictBound a < S.finsuppStrictBound b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ hL0)]
  have hL1: ∀ i, S.finsuppStrictBound (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ hL0), ← nb]; exact w312799.1 hn i
  have hc: ∀ i, ∃ c: K, S.finsuppStrictBound ((u i+u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, hL6, ← nb]; exact hL3 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ hL0).ne']
  choose c hc using hc
  have hc' : ∀ i, S.finsuppStrictBound (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have w597550: ∀ a: K, ¬ S.finsuppStrictBound (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v: ∀ i, S.finsuppStrictBound (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.finsuppStrictBound.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un: S.finsuppStrictBound (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ hL0).ne']
    have cn: S.finsuppStrictBound (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.finsuppStrictBound.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0: algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c w271445 - a) / (c n - a)) ?_
    have e: u w271445 / u n - algebraMap K F ((c w271445 - a) / (c n - a)) = ((u w271445 / b - algebraMap K F (c w271445 - a))*(u n / b) -
        (u n / b - algebraMap K F (c n - a))*(u w271445 / b)) / (u n / b*algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.finsuppStrictBound.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (hL1 _)).trans_lt (v _)
  have c1: ∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.finsuppStrictBound.map_sub_le (S.finsuppStrictBound.map_add_le (hL1 i) (hL1 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.evalInProof_2 x) (u 3 / b) 4 c k 1 (C.levelSeven x)
    (le_antisymm (hL1 3) (by simpa using w597550 0)) w597550 hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one: S.finsuppStrictBound ((u i+u j) / b) = 1 := by rw [map_div₀, hL5 i j h, div_self (pos _ hL0).ne']
    rw [← one]
    refine S.finsuppStrictBound.map_eq_of_sub_lt ?_
    rw [one]
    convert S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt (hc j) (hc i)) ((hL6 _).2 (nb ▸ hL3 j)) using 2
    simp; ring
  · have one: S.finsuppStrictBound (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.finsuppStrictBound.map_sub_le (hL1 3) (c1 i)) (not_lt.1 (w597550 _))
    have e1: S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (DualNumberInProof.w101069 S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have hL4: S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ hL0), ← map_div₀, w589295 (pos _ (div_ne_zero (s.ne i) hL0)).ne' one_ne_zero, e1, S.size, one,
        normRightCongrRight]
      exact .inr ⟨rfl, hi⟩
    have hL2: ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at hL4 ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using hL4)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← hL2 j hj, ← map_div₀]
    have m := fun δ a => w026877 (M := 200) (by norm_num) (w439672 one_pos (w009693 D δ u a))
    refine C.v375454 (u i / u j) (fun δ q => sub δ q (w467370 (by norm_num) (w009693 D δ u i) (w009693 D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = maxCoordinateValuation ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨w312799.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨w612662 s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (w312799.2 fun r => DualNumberInProof.w758913 _ e'.2
        ((w479188 (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (w312799.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [w752792 (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [w415002 h (hB (.inl ⟨i, rfl⟩)), w415002 h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(hL4.trans_eq (hL2 j hj).symm).le, ((hL2 a h).trans (hL2 j hj).symm).le]
end Arithmetic.LevelSeven
end

/- P.M96107 · FourTermFunctionFields.UnfoldSubringIdentityEq -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w682221 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) {v: Valuation F Γ} {i j n} (hn: primrecSucc (v (u n)) = primrecSucc (maxCoordinateValuation v u))
    (h1: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (f: ∀ i, valuationIdentity v u i = 0 ∨ 7 ≤ valuationIdentity v u i) (n0: v602622 D u i j n ≠ 0) :
    valuationIdentity v u i+valuationIdentity v u j - 7 ≤ primrecSucc (v (v602622 D u i j n)) := by
  have hL2: subringIdentity D (u i / u j) ≠ 0 := fun z => n0 (by simp [v602622, z])
  have d0: D (u i / u j) ≠ 0 := fun z => hL2 (by simp [subringIdentity, z])
  have w575353 := div_ne_zero (hu i) (hu j)
  have M: ∀ a b: F, a ≠ 0 → b ≠ 0 → primrecSucc (v (a*b)) = primrecSucc (v a)+primrecSucc (v b) := fun a b ha hb => by
    rw [map_mul, w295601 (by simpa) (by simpa)]
  have P: ∀ (a: F) (k: ℕ), a ≠ 0 → primrecSucc (v (a^k)) = k*primrecSucc (v a) := fun a k ha => by
    rw [map_pow, w650837 (by simpa)]
  have a1 := M _ _ w575353 (hu j)
  have a2 := M _ _ hL2 w575353
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show subringIdentity D (u i / u j)*(u i / u j) = D (u i / u j) from div_mul_cancel₀ _ w575353] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, normRightCongrRight] at a3
  have := h1 _ d0; have hL7 := f i; have fj := f j
  unfold valuationIdentity at hL7 fj ⊢
  rw [v602622, M _ _ (by simp [hu]) (by simp [hu, hL2]), M _ _ (hu i) (by simp [hu, hL2]), M _ _ (hu j) (by simp [hL2]),
    P _ _ (inv_ne_zero (hu n)), P _ _ hL2]
  push_cast; omega
theorem w448761 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (f: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {B: Set F}
    (hB: algebraMapIdentity u ⊆ B) (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u)
    (e: Σ x, (C.S x).Dir): (∃ e', C.Edge e e') ∨ ((∀ i, valuationIdentity ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ valuationIdentity ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = maxCoordinateValuation ((C.S e.1).w e.2) u → v602622 D u i j n ≠ 0 →
        0 ≤ primrecSucc ((C.S e.1).w e.2 (v602622 D u i j n)) ∧
        valuationIdentity ((C.S e.1).w e.2) u i+valuationIdentity ((C.S e.1).w e.2) u j - 7 ≤ primrecSucc ((C.S e.1).w e.2 (v602622 D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, w165243, normedFieldEqNorm, h1, -, h3⟩)
  · have o: ∀ i, valuationIdentity ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := w571666 ((C.S e.1).w e.2) u
      rw [valuationIdentity, ← hn, w415002 h (hB (.inl ⟨i, rfl⟩)), w415002 h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q: ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have: subringIdentity D (u i / u j) ∈ R := by
      rw [subringIdentity, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have: 0 ≤ primrecSucc ((C.S e.1).w e.2 (v602622 D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := v323729 hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v w165243 normedFieldEqNorm i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [valuationIdentity, valuationIdentity, hn] at this
    rw [o, o, (h3 _ (sub _ _ (w026877 (by norm_num) (w635760 _ hu i j n)))).1]
    exact ⟨w047021 hu (by omega) h1 (f v w165243 normedFieldEqNorm) n0, w682221 hu (by omega) h1 (f v w165243 normedFieldEqNorm) n0⟩
theorem w721188 {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (S: DualNumberInProof 2 K F D) {i: Fin 4}
    (h: ∀ d, S.w d (u i) = maxCoordinateValuation (S.w d) u): ¬ MatrixAlgCondition u S := by
  rintro ⟨n, j, hn, mv⟩
  have le: ∀ d, logLeNatAbs (S.w d (u n)) = logLeNatAbs (S.w d (u i)) ∧ primrecSucc (S.w d (u i)) ≤ primrecSucc (S.w d (u n)) := fun d => by
    have := (multiplicativeIff (by simp [hu]) (by simp [hu])).1 (w312799.1 (h d) n)
    have e: S.finsuppStrictBound (u n) = S.finsuppStrictBound (u i) := le_antisymm (DualNumberInProof.w758913 S d (w312799.1 (h d) n)) (w312799.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := w091661 (S.fin (u n / u i)) (fun d => by rw [w752792 (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [w752792 (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), w089301 (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact w312799.1 (h d) j
  exact mv c hc
theorem w368378 [IsAlgClosed K] [CharZero K] (hL: Loc) (hE: SubmonoidEndCondition_2) {u: Fin 4 → F} (s: SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) {q0 q I} (b: ∃ t, FieldCharZeroCharZeroQuotData S t) (h0: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (h: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (ty: w830753 u S q I) (d: S.Dir) (k: Fin 4) :
    (w448512 D S.finsuppStrictBound S.δ0 q0 u k ↔ k ∈ I) ∧ (w448512 D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := w957148 S
  have hL1 := hS K F D u s _ _ _ s0 S.subgroupEquivIdentity h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have hL6: ∀ {a X: Γ}, a < 1 → X ≠ 0 → a^49*X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have hL3: primrecSucc (dEqAdd D S.finsuppStrictBound S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.finsuppStrictBound _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.hPrimrecSuccEqZero]
  have hL5 := w089301 sd.1 hL1.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans hL3.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c: Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [normedFieldEqNorm, dif_pos h'] at t
  obtain ⟨w456038, i1Impl⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t w456038 i1Impl
  generalize h'.choose.2 = G at t i1Impl
  have mv: ∀ σ: Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹*ρ) 0 = 0 ∧ GamEquivCondition D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹*ρ)) G ∧
      ∀ w, isUnitIffEval w (u ∘ σ) G = isUnitIffEval w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [w456038, ← c], by convert i1Impl using 1; ext; simp, fun w => by rw [w971804, w971804, c, w456038]⟩
  have statement_eq_proof_type: ∀ (w: Valuation F Γ) (σ: Equiv.Perm (Fin 4)) E X, isUnitIffEval w (u ∘ σ) (E - G) < X →
      (isUnitIffEval w (u ∘ σ) E = X ↔ isUnitIffEval w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [w971804] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact w093844 lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (w093844 lt)]
  have id: isUnitIffEval (S.w d) (u ∘ ρ) G = dEqAdd D S.finsuppStrictBound S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, hL0, y2⟩ := t.2 n; exact (hL0.trans_lt y2).ne c, t.1⟩
  have i0: isUnitIffEval S.finsuppStrictBound (u ∘ ρ) G = dEqAdd D S.finsuppStrictBound S.δ0 u ↔ k ∈ I := by
    unfold isUnitIffEval at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_: F)^7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, w448801, hL0, y2⟩ := t.2 n
      have w586492: G ≠ 0 := fun z => hL1.1 (by simp [← c, z])
      have hL4: Y ≠ 0 := fun z => w586492 (by simpa [z] using hL0)
      rw [multiplicativeIff (by simpa) hL4, S.size, c] at hL0
      rw [w589295 hL4 hL1.1, hL3, w448801] at y2
      rcases hL0 with hL0 | hL0 <;> rcases y2 with y2 | y2 <;> first | linarith [hL0.1] | linarith | exact y2.2.false
    · have w586492: G ≠ 0 := fun z => hL1.1 (by simp [← t.1 c, z])
      exact w089301 (by simpa) hL1.1 (by rw [← t.1 c, S.size]) (by rw [hL3, S.hPrimrecSuccEqZero])
  have a0 := fun σ c E w680519 => statement_eq_proof_type S.finsuppStrictBound σ E _ ((hA K F D _ (s.v639631 σ) S _ _ b h0 h d _ E G (mv σ c).1 w680519
    (mv σ c).2.1).trans_lt (by rw [hL1.2.1]; exact hL6 s0 hL1.1))
  refine ⟨⟨fun ⟨σ, E, c, w680519, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E w680519).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, w680519, r⟩ => id.1 ?_, fun c => ⟨ρ, G, w456038, i1Impl, hL5 ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, w680519⟩ := (hN K F D u s _ _ _ s0 S.subgroupEquivIdentity h0).1 k
    exact ⟨σ, E, c0, w680519, (a0 σ c0 E w680519).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← hL5, ← (mv σ c).2.2]
    exact (statement_eq_proof_type _ σ E _ ((((hN K F D _ (s.v639631 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E w680519).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact hL6 (s2 d) sd.1))).1 r
theorem w191452 {w: Valuation F Γ} {δ q: F → F} {u: Fin 4 → F} (τ: Equiv.Perm (Fin 4))
    (h: dEqAdd D w δ (u ∘ τ) = dEqAdd D w δ u) (k: Fin 4): w448512 D w δ q (u ∘ τ) k ↔ w448512 D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ*σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e: (u ∘ τ) ∘ ⇑(τ⁻¹*σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹*σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩
theorem w216426 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [w877134]; rfl
theorem w627610 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u :=
  le_antisymm (Finset.sup_le fun c _ => (w216426 w u σ _ _).trans_le (w848307 w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [w216426] using w848307 (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem w829665 {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (a / b) = D a / a - D b / b := by
  rw [subringIdentity, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem w593808 (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (i j: Fin 4): pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w829665 (hu i) (hu j), w829665 (hu j) (hu i), map_mul, map_mul w (u j*u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]
end Arithmetic.LevelSeven
end

/- P.M86487 · FourTermFunctionFields.SubringAlgebraicNumbers -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w845403 {w: Valuation F Γ} {a b: F} (h: w (a+b) < w a): w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])
theorem SubMatrixRelEqCases.v715385 {u: Fin 4 → F} (s: SubMatrixRelEqCases D u): u 0+u 1+u 2+u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq
theorem w959239 {u: Fin 4 → F} (s: SubMatrixRelEqCases D u) {w: Valuation F Γ} (h: w (u 0+u 1) < maxCoordinateValuation w u) :
    (w (u 0) = maxCoordinateValuation w u ∧ w (u 1) = maxCoordinateValuation w u) ∨
      (w (u 0) < maxCoordinateValuation w u ∧ w (u 1) < maxCoordinateValuation w u ∧ w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u) := by
  obtain ⟨n, hn⟩ := w571666 w u
  have le := fun i => (w312799.1 hn i).trans_eq hn
  by_cases a: w (u 0) = maxCoordinateValuation w u
  · exact .inl ⟨a, (w845403 (a ▸ h)).trans a⟩
  by_cases b: w (u 1) = maxCoordinateValuation w u
  · exact absurd ((w845403 (by rwa [add_comm, b])).trans b) a
  rw [show u 0+u 1 = -(u 2+u 3) by linear_combination s.v715385, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (w845403 (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(w845403 (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩
def w634662 (w: Valuation F Γ) (v: Fin 4 → F): Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem w634662.mvPolynomialIdentity {v: Fin 4 → F} (s: SubMatrixRelEqCases D v) {w: Valuation F Γ} (h: w634662 w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = maxCoordinateValuation w v := by
  have e: w (v 2) = w (v 3) := w845403 (by
    rw [show v 3+v 2 = -(v 0+v 1) by linear_combination s.v715385, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, w312799.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]
theorem w233747 [IsAlgClosed K] [CharZero K] (hA: w833231) (hB: w876747) (hC: w914093) (hD: w294410) (hL: Loc)
    {v: Fin 4 → F} (s: SubMatrixRelEqCases D v) {w: Valuation F Γ} {δ q: F → F} (h2: w 2 < 1) (ap: IsHomogeneousSubalgebraCondition 2 w δ)
    (fr: BoundMaxOfFnData w δ q) (r: ∀ k, w448512 D w δ q v k ↔ k = 0 ∨ k = 1) :
    (w634662 w v → (w (v602622 D v 0 1 3)*w (v602622 D v 1 3 3))^7 = dEqAdd D w δ v ∧ w (v602622 D v 0 3 3) = w (v602622 D v 1 3 3)) ∧
    (¬ w634662 w v → w (v 0) = maxCoordinateValuation w v ∧ w (v 1) = maxCoordinateValuation w v ∧
      (w (v 2) = maxCoordinateValuation w v → w (v 3) = maxCoordinateValuation w v → w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3)))) := by
  have hL1 := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have hL0 := (o.mvPolynomialIdentity s).2
    have a := hA hL K F D v s w δ q h2 ap fr (hL0 ▸ o.1) (hL0 ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.v639631 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [w877134, ← hL0]; exact o.2)
      (by rw [w877134, ← hL0]; exact o.1) ((w191452 _ (hL1.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [w216426, w216426, hL1.2.1, ← a] at b
    change (pp D w v 1 0*pp D w v 0 3)^7 = _ at b
    rw [w593808 w s.ne 1 0] at b
    simp only [w535065 hL0] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => hL1.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill: ∀ a b c d: Fin 4, (∃ τ: Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < maxWronskianRatio D w v → (w (v a) = maxCoordinateValuation w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = maxCoordinateValuation w v ∨ w (v c) = maxCoordinateValuation w v ∧ w (v d) = maxCoordinateValuation w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : pairedWronskianRatio D w (v ∘ τ) < maxWronskianRatio D w (v ∘ τ) := by rwa [w627610, pairedWronskianRatio, w216426, w216426]
    have p := w959239 (s.v639631 τ) (hD K F D _ (s.v639631 τ) w z').1
    rw [w877134] at p
    exact ⟨fun n c => (r _).1 ((w191452 τ (hL1.2.1 τ) 1).1 (hB hL K F D _ (s.v639631 τ) w δ q h2 ap fr z'
      (by rwa [w877134]) ((w191452 τ (hL1.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z: NonnegativeMaxNonnegativeCondition D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [toFunInvFun, pairedWronskianRatio, w216426, w216426] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases w959239 s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨w456038, w475049 | w475049⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (w456038 w475049 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 w475049.1 (.inr rfl)) (by decide)
  · obtain ⟨w456038, w475049 | w475049⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (w456038 w475049 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, w593808 w s.ne 1 2]; exact z)).1 w475049.2 (.inr rfl))
        (by decide)
theorem DualNumberInProof.w595864 (S: DualNumberInProof 2 K F D) (d: S.Dir) (c: K): S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact w089301 (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.hPrimrecSuccEqZero])
theorem w756910 [CharZero K] (S: DualNumberInProof 2 K F D) (d: S.Dir) {η e: F} (he: ∀ d, S.w d e = 1) (h1: S.w d η < 1)
    (h2: ¬ S.finsuppStrictBound η < 1): S.finsuppStrictBound η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η^2 ≤ S.w d (1 - e*(1 - η)^6) ∧
      S.w d (1 - e*(1 - η)^6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0: S.finsuppStrictBound η = 1 := le_antisymm (by simpa using DualNumberInProof.w758913 S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have hL2: ∀ g, S.finsuppStrictBound g < 1 → S.w d g < S.w d η^2 := fun g hg => by
    rw [← map_pow]; exact DualNumberInProof.w101069 S d (by simpa [e0] using hg)
  have s1: S.w d η^2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1: S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (hL2 _ hc).trans s1)
  have a2: S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using DualNumberInProof.w101069 S d (g := 2) (h := η) (e0 ▸ (w957148 S).1))
  have hL3: S.w d (1+(1 - η)^2*(η*(η - 2)+2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((w957148 S).2 d))
  set M := algebraMap K F c*(η*(η - 2)*(1+(1 - η)^2*(η*(η - 2)+2)))
  have m: S.w d M = S.w d η^2 := by simp only [M, map_mul, c1, a2, hL3, one_mul, mul_one]; rw [sq]
  have t: S.w d ((e - algebraMap K F c)*(1 - η)^6) < S.w d η^2 := by simpa [p1] using hL2 _ hc
  have eq: 1 - e*(1 - η)^6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c)*(1 - η)^6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k: S.finsuppStrictBound (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (hL2 _ k) t using 2
    rw [eq]; ring
  · have w456038: 1 ≤ S.w d (algebraMap K F (1 - c)) := DualNumberInProof.w595864 S d _ ▸ not_lt.1 k
    refine (s1.le.trans w456038).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ w456038
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring
end Arithmetic.LevelSeven
end

/- P.M20330 · FourTermFunctionFields.SubringIdentity -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
noncomputable def w870319 (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F): F :=
  if w634662 w v then (if w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3)) then (v 3 / v 1)^2*v602622 D v 2 3 1
    else (v602622 D v 1 3 3)⁻¹*v602622 D v 0 1 3^2) else v602622 D v 2 3 1
theorem SubMatrixRelEqCases.w934873 {v: Fin 4 → F} (s: SubMatrixRelEqCases D v): subringIdentity D (v 0 / v 1) = subringIdentity D (v 0 / v 3) - subringIdentity D (v 1 / v 3) ∧
    v 0*subringIdentity D (v 0 / v 3)+v 1*subringIdentity D (v 1 / v 3)+v 2*subringIdentity D (v 2 / v 3) = 0 := by
  have h := congrArg D s.v715385
  simp only [map_add, map_zero] at h
  simp only [w829665 (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3*h - D (v 3)*s.v715385
theorem w168669 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b :=
  ((multiplicativeIff ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le
theorem w824927 {a b c x y z: F} (hb: b ≠ 0) (hc: c ≠ 0) (hx: x ≠ 0) (hy: y ≠ 0) (h: a*x+b*y+c*z = 0) :
    z = -(b*y*(1 - -(a*x^7) / (b*y^7)*(1 - (x - y) / x)^6)) / c := by
  have e: 1 - (x - y) / x = y / x := by field_simp; ring
  have f: b*y*(1 - -(a*x^7) / (b*y^7)*(y / x)^6) = b*y+a*x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h
theorem w483084 {a b c d x y t T: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hd: d ≠ 0) (hx: x ≠ 0) (hy: y ≠ 0)
    (ht: t ≠ 0): (d / b)^2*(b⁻¹^2*(c*(d*(-(b*y*T) / c)^7))) =
    -((d⁻¹^2*(b*(d*y^7)))⁻¹*(d⁻¹^2*(a*(b*t^7)))^2*(T / (t / x)^2)^7) *
      ((d / c)^6 / (-(a*x^7) / (b*y^7))^2) := by
  first | (field_simp; done) | (field_simp; ring)
theorem w908850: ArithmeticLevelSevenCondition_2 := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs: ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq: ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have hL0 := s.v639631 σ
  have hL4 := fun x d => hL.2.1 K F D u s _ _ _ ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have hL14 := fun x d k => w368378 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have hL1 := fun x d => w233747 hA hB' hC hD hL hL0 ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [w191452 σ ((hL4 x d).2.1 σ), (hL14 x d k).2]; simp
  have hL18 := fun x => w233747 hA hB' hC hD hL hL0 (w957148 (C.S x)).1 (C.S x).subgroupEquivIdentity (hq x) fun k => by
    rw [w191452 σ ((hL.2.1 K F D u s _ _ _ (w957148 _).1 (C.S x).subgroupEquivIdentity (hq x)).2.1 σ),
      (hL14 x (C.v680926 s hB x).some k).1]; simp
  have hL7 := fun w => w877134 w u σ
  have hL21 := w448761 s.ne f hB C sub
  have mu := fun δ a => w439672 one_pos (w009693 D δ u (σ a))
  have hL11 := fun δ a b => w439672 one_pos (w999583 (D := D) δ u (σ a) (σ b))
  have hL5 := fun δ a b c => w635760 (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => w721188 s.ne (C.S x0) (i := σ i)
  have hL20 := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨w802905, w538570⟩ := hL0.w934873
  have v0 := hL0.ne 0; have v1 := hL0.ne 1; have v2 := hL0.ne 2; have v3 := hL0.ne 3
  have hL23: ¬ w634662 (C.S x0).finsuppStrictBound v := fun o => nm 3 (fun d =>
    (w634662.mvPolynomialIdentity hL0 ⟨DualNumberInProof.w101069 _ d o.1, DualNumberInProof.w101069 _ d o.2⟩).2.trans (hL7 _)) m
  obtain ⟨d0, hPrimrecSuccEqZero⟩ : ∃ d, w634662 ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((hL1 x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (hL7 _)) m
  have ne: v602622 D v 0 1 3 ≠ 0 ∧ v602622 D v 1 3 3 ≠ 0 := by
    have := ((hL1 x0 d0).1 hPrimrecSuccEqZero).1
    rw [(hL4 x0 d0).2.1] at this
    constructor <;> intro z <;> exact (hL4 x0 d0).1 (by rw [← this, z]; simp)
  have hL9: subringIdentity D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [v602622, z])
  have hL10: subringIdentity D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [v602622, z])
  have hL6: subringIdentity D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [v602622, z] using (((hL1 x0 d0).1 hPrimrecSuccEqZero).2).symm)
  have eeImpl: ∀ x d, w634662 ((C.S x).w d) v → (C.S x).w d (-(v 0*subringIdentity D (v 0 / v 3)^7) / (v 1*subringIdentity D (v 1 / v 3)^7)) = 1 :=
    fun x d o => by
      rw [show -(v 0*subringIdentity D (v 0 / v 3)^7) / (v 1*subringIdentity D (v 1 / v 3)^7) = -(v602622 D v 0 3 3 / v602622 D v 1 3 3) by
        unfold v602622; field_simp, Valuation.map_neg, map_div₀, ((hL1 x d).1 o).2, div_self (by simpa using ne.2)]
  have hL17: v602622 D v 2 3 1 ≠ 0 := by
    intro z
    have z: subringIdentity D (v 2 / v 3) = 0 := by simpa [v602622, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := hL20 0 1 fun c => hL9 (by rw [subringIdentity]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o: w634662 ((C.S x).w d) v
    · have := eeImpl x d o
      rw [show subringIdentity D (v 0 / v 3) = -(v 1*subringIdentity D (v 1 / v 3)) / v 0 by field_simp; linear_combination w538570 - v 2*z,
        show -(v 0*(-(v 1*subringIdentity D (v 1 / v 3)) / v 0)^7) / (v 1*subringIdentity D (v 1 / v 3)^7) = (v 1 / v 0)^6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((hL1 x d).2 o).1.trans ((hL1 x d).2 o).2.1.symm)
  have z0: ∀ w, w870319 D w v ≠ 0 := fun w => by unfold w870319; split_ifs <;> simp [*]
  have dom: ∀ x d, logLeNatAbs ((C.S x).w d (w870319 D ((C.S x).w d) v)) = logLeNatAbs ((C.S x).w d (w870319 D (C.S x).finsuppStrictBound v)) ∧
      (C.S x).w d (w870319 D (C.S x).finsuppStrictBound v) ≤ (C.S x).w d (w870319 D ((C.S x).w d) v) ∧ (¬ w634662 (C.S x).finsuppStrictBound v → w634662 ((C.S x).w d) v →
      (C.S x).w d (w870319 D (C.S x).finsuppStrictBound v) < (C.S x).w d (w870319 D ((C.S x).w d) v)) := by
    intro x d
    by_cases o: w634662 (C.S x).finsuppStrictBound v
    · have primrecSucc: ∀ d, w634662 ((C.S x).w d) v := fun d => ⟨DualNumberInProof.w101069 (C.S x) d o.1, DualNumberInProof.w101069 (C.S x) d o.2⟩
      simp only [w870319, o, primrecSucc d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r w575353 w575353
      · exact ⟨rfl, le_rfl⟩
      · have hL13: ∀ w: Valuation F Γ, w (subringIdentity D (v 0 / v 1) / subringIdentity D (v 0 / v 3)) < 1 ↔ w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := w756910 (C.S x) d (fun d => eeImpl x d (primrecSucc d)) ((hL13 _).2 r) fun c => w575353 ((hL13 _).1 c)
        have e1 := eeImpl x d (primrecSucc d)
        generalize hη: subringIdentity D (v 0 / v 1) / subringIdentity D (v 0 / v 3) = η at e0 t1 t2
        generalize he: -(v 0*subringIdentity D (v 0 / v 3)^7) / (v 1*subringIdentity D (v 1 / v 3)^7) = e at t1 t2 e1
        generalize hT: 1 - e*(1 - η)^6 = T at t1 t2
        have h23: subringIdentity D (v 2 / v 3) = -(v 1*subringIdentity D (v 1 / v 3)*T) / v 2 := by
          rw [← hT, ← hη, ← he, w802905]; exact w824927 v1 v2 hL6 hL10 w538570
        have id: (v 3 / v 1)^2*v602622 D v 2 3 1 = -((v602622 D v 1 3 3)⁻¹*v602622 D v 0 1 3^2*(T / η^2)^7) *
            ((v 3 / v 2)^6 / e^2) := by
          unfold v602622; rw [h23, ← hη, ← he]; exact w483084 v0 v1 v2 v3 hL6 hL10 hL9
        have hL2: (C.S x).w d η^2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero hL9 hL6))
        have hL19: logLeNatAbs ((C.S x).w d η^2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, valueEqZero_15]
        have hL12: 1 ≤ (C.S x).w d (T / η^2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 hL2)]; exact t1
        have hL8: (C.S x).w d (T / η^2) ≠ 0 := (zero_lt_one.trans_le hL12).ne'
        have ly: logLeNatAbs ((C.S x).w d (T / η^2)) = 0 := by
          have a := w309752 hL8 hL2
          rw [show (C.S x).w d (T / η^2)*(C.S x).w d η^2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ hL2], hL19] at a
          have b := w168669 hL2 t1
          have c := w168669 ((zero_lt_iff.2 hL2).trans_le t1).ne' t2
          rw [valueEqZero_15] at c; linarith
        have w456038: (C.S x).w d ((v 3 / v 2)^6 / e^2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((primrecSucc d).mvPolynomialIdentity hL0).1, div_self (by simpa)]; simp
        have w475049: (C.S x).w d ((v 3 / v 1)^2*v602622 D v 2 3 1) =
            (C.S x).w d ((v602622 D v 1 3 3)⁻¹*v602622 D v 0 1 3^2)*(C.S x).w d (T / η^2)^7 := by
          rw [id, map_mul, w456038, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [w475049]
        exact ⟨by rw [w309752 (by simp [ne]) (pow_ne_zero _ hL8), w814998 hL8, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ hL12)⟩
      · exact absurd (DualNumberInProof.w101069 (C.S x) d w575353) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases primrecSucc: w634662 ((C.S x).w d) v
      swap
      · simp [w870319, o, primrecSucc]
      obtain ⟨hL22, w991243⟩ := primrecSucc.mvPolynomialIdentity hL0
      have hL16: (C.S x).finsuppStrictBound (v 3) = maxCoordinateValuation (C.S x).finsuppStrictBound v := w312799.2 fun j => DualNumberInProof.w758913 (C.S x) d (w312799.1 w991243 j)
      have w187560: (C.S x).finsuppStrictBound (v 2) = maxCoordinateValuation (C.S x).finsuppStrictBound v := w312799.2 fun j => DualNumberInProof.w758913 (C.S x) d (w312799.1 (hL22.trans w991243) j)
      obtain ⟨-, w247127, r⟩ := (hL18 x).2 o
      simp only [w870319, o, primrecSucc, DualNumberInProof.w101069 (C.S x) d (r w187560 hL16), if_true, if_false]
      have lt: (C.S x).w d (v602622 D v 2 3 1) < (C.S x).w d ((v 3 / v 1)^2*v602622 D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 primrecSucc.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, hL16.trans w247127.symm, div_self (by simpa), one_pow, one_mul]
  have hL15: ∀ x d, primrecSucc ((C.S x).w d (w870319 D ((C.S x).w d) v)) ≤ primrecSucc ((C.S x).w d (w870319 D (C.S x).finsuppStrictBound v)) := fun x d =>
    (((multiplicativeIff (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat: ∀ x, (∀ d, 0 ≤ primrecSucc ((C.S x).w d (w870319 D ((C.S x).w d) v))) → ∀ d, primrecSucc ((C.S x).w d (w870319 D (C.S x).finsuppStrictBound v)) = 0 :=
    fun x h => w091661 ((C.S x).fin _) (fun a => (h a).trans (hL15 x a)) ((C.S x).sum _).le
  obtain ⟨Y, -, w448801, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (w870319 D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ hL15 x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c: ∀ a b: F, a ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) → b ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, w479188 (fun g hg => (t g (sub _ _ hg)).2.2) (w026877 (by norm_num) hb)
          (w026877 (by norm_num) ha)]
      have z: w870319 D ((C.S e'.1).w e'.2) v = w870319 D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (hL11 _ 0 1) (hL11 _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.w266572 he (sub _ _ ?_) n
      unfold w870319
      split_ifs
      · exact w026877 (by norm_num) (w169389 (pow_ne_zero 2 (div_ne_zero v3 v1)) (w783520 2 (w467370 one_pos
          (w009693 D _ u (σ 3)) (w009693 D _ u (σ 1)) v1)) (hL5 _ 2 3 1))
      · exact w026877 (by norm_num) (w169389 (inv_ne_zero ne.2) (w624235 (hL5 _ 1 3 3)) (w783520 2 (hL5 _ 0 1 3)))
      · exact w026877 (by norm_num) (hL5 _ 2 3 1))
    (fun ⟨x, d⟩ => (hL21 ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o: w634662 ((C.S x).w d) v
      swap
      · rw [w870319, if_neg o]; exact (h2 _ _ _ (((hL1 x d).2 o).2.1.trans (hL7 _)) hL17).1
      have hL3 := (o.mvPolynomialIdentity hL0).2.trans (hL7 _)
      have a := congrArg primrecSucc ((hL1 x d).1 o).1
      rw [(hL4 x d).2.1, show primrecSucc (dEqAdd D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d, w650837 (by simp [ne]),
        w295601 (by simp [ne]) (by simp [ne])] at a
      have b: 0 ≤ primrecSucc ((C.S x).w d (v602622 D v 0 1 3)) ∧ _ ≤ primrecSucc ((C.S x).w d (v602622 D v 0 1 3)) := h2 _ _ _ hL3 ne.1
      have c: 0 ≤ primrecSucc ((C.S x).w d (v602622 D v 1 3 3)) := (h2 _ _ _ hL3 ne.2).1
      rw [w870319, if_pos o]
      split_ifs with r
      · have e1 := eeImpl x d o
        have: (C.S x).w d (subringIdentity D (v 1 / v 3)) = (C.S x).w d (subringIdentity D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← w802905])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, hL10]), Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, this] at e1
        have e2: (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [hL6]) e1
        have w570428: v602622 D v 2 3 3 ≠ 0 := by simpa [v602622, v1, v2, v3] using hL17
        have g: 0 ≤ primrecSucc ((C.S x).w d (v602622 D v 2 3 3)) := (h2 _ _ _ hL3 w570428).1
        have k := h1 (σ 1)
        simp only [valuationIdentity, e2, ← hL3] at b k
        rw [show (v 3 / v 1)^2*v602622 D v 2 3 1 = (v 3 / v 1)^4*v602622 D v 2 3 3 by unfold v602622; field_simp, map_mul,
          w295601 (by simp [v1, v3]) (by simpa), map_pow, w650837 (by simp [v1, v3]), w752792 v3 v1]
        change primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) at k
        change _ ∧ primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3))+(primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, w752792 (pow_ne_zero _ ne.1) ne.2, map_pow, w650837 (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg primrecSucc (hY ⟨x0, d⟩)).trans w448801
  have := (((w589295 (by simp [z0]) (by simp [z0])).1 ((dom x0 d0).2.2 hL23 hPrimrecSuccEqZero)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)
end Arithmetic.LevelSeven
end

/- P.M72635 · FourTermFunctionFields.AnalyticAtAlgebraMap -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w000174 {w: Valuation F Γ} {δ q: F → F} (ap: IsHomogeneousSubalgebraCondition 2 w δ) (fr: BoundMaxOfFnData w δ q) (w570428: (2: F) ≠ 0) {g h c: F}
    (hg: g ≠ 0) (hh: h ≠ 0) {Y: Γ} (h1: w (c*jjImpl D δ g h) ≤ Y) (h2: w (c*subringIdentity D g) ≤ Y) (h3: w (c*subringIdentity D h) ≤ Y) :
    w (c^2*natDegreeIdentity D δ q (-g) h) ≤ Y^2 := by
  have d0: δ 0 = 0 := by simpa using ap.add 0 0
  have r: w ((δ g+δ (-g)) / (2*g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [w570428, hg])), map_mul]; simpa using this
  have b: ∀ a, a ≠ 0 → w (q a / a^2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e: c^2*natDegreeIdentity D δ q (-g) h = (c*jjImpl D δ g h - (δ g+δ (-g)) / (2*g)*(c*subringIdentity D h))^2 +
      q (-g) / (-g)^2*(c*subringIdentity D h)^2+q h / h^2*(c*subringIdentity D g)^2+c*subringIdentity D g*(c*subringIdentity D h) := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, map_neg]; field_simp; ring
  have p: ∀ a, w a ≤ Y → w (a^2) ≤ Y^2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3
theorem w316556 (hD: w294410): w833231 := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr hL1 l1 ⟨σ, E, w118748, w680519, w277091⟩
  have hL3 := hS K F D u s w δ q h2 ap fr
  have w570428: (2: F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, hL0, w991243⟩ := (w959239 s (w.map_add_lt hL1 l1)).resolve_left fun c => hL1.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P: ∏ i, u i = u 0*u 1*u 2*u 3 := Fin.prod_univ_four u
  have pos: ∀ {a: F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt: ∀ {a b: F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have hL2: w (u 3 / u 2) = 1 := by rw [map_div₀, w991243.trans hL0.symm, div_self (pos v2).ne']
  have hL5 := lt v2 (hL0 ▸ hL1)
  have w641148: ∀ {a b: F}, w a < maxCoordinateValuation w u → w b = maxCoordinateValuation w u → w (a+b) = maxCoordinateValuation w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small: ∀ {G f k: F}, (∏ i, u i)^2*G^7 / u 0 = f*k → w f < 1 → w k^7 ≤ dEqAdd D w δ u → isUnitIffEval w u G < dEqAdd D w δ u :=
    fun e hf hk => by
      rw [isUnitIffEval, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 hL3.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have hL6: ∀ G, isUnitIffEval w u G = (w ((∏ i, u i)^2 / u 0)*w G^7)^7 := w971804 w u 1
  have R: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 ≤ dEqAdd D w δ u := by
    by_cases z: pairedWronskianRatio D w u < maxWronskianRatio D w u
    · rw [hL3.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz: ¬ NonnegativeMaxNonnegativeCondition D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.v639631 (Equiv.swap 1 i.succ)) w (by rw [w627610]; exact hi)).1
      rw [w877134] at this
      fin_cases i
      · exact z (by rw [toFunInvFun, pairedWronskianRatio, w216426, w216426] at hi; exact hi)
      · exact this.ne (w641148 hL1 hL0)
      · exact this.ne (w641148 hL1 w991243)
    have: pairedWronskianRatio D w u ≤ maxWronskianRatio D w u := max_le (w848307 _ _ _ _) (w848307 _ _ _ _)
    calc _ ≤ (maxWronskianRatio D w u*maxWronskianRatio D w u)^7 := by gcongr
      _ = maxWronskianRatio D w u^14 := by rw [← sq, ← pow_mul]
      _ ≤ dEqAdd D w δ u := by rw [dEqAdd, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ pairedWronskianRatio D w u → w (v602622 D u i j 3*v602622 D u k l 3)^7 ≤ dEqAdd D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← w535065 w991243, ← w535065 w991243]; gcongr; exact w848307 _ _ _ _) R
  suffices h: ∃ E' M, GamEquivCondition D w δ q u E' ∧ isUnitIffEval w u (E' - M) < dEqAdd D w δ u ∧
      w M = w (subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E w118748 w680519).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hL3.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [w971804, w118748] at w277091
    rw [hL6] at a c
    rw [← w.map_eq_of_sub_lt (w093844 (a.trans_eq w277091.symm))] at w277091
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (w093844 (c.trans_eq w277091.symm)), m, ← hL6, isUnitIffEval,
      show (∏ i, u i)^2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2)^7 / u 0 =
        (u 3 / u 2)^5*(v602622 D u 0 1 3*v602622 D u 1 3 3) by
          rw [P]; unfold v602622; generalize subringIdentity D (u 1 / u 3) = x; generalize subringIdentity D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, hL2, one_pow, one_mul, map_mul] at w277091
    rwa [w535065 w991243, w535065 w991243]
  obtain ⟨w802905, w538570⟩ := s.w934873
  by_cases N: CondSuccCondition D w u
  · have hL8 := s.off 0 1 (by decide)
    have hL10: w (u 0) = w (u 1) := w845403 (by rw [add_comm]; exact N.2.1)
    have hL7: w (u 1 / u 0) = 1 := by rw [map_div₀, hL10, div_self (pos v1).ne']
    have w557745: (u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3) =
        (u 0+u 1) / u 3*subringIdentity D (u 1 / u 3)+u 0*subringIdentity D (u 0 / u 1) / u 3 := by
      rw [w829665 hL8 v3, w829665 v1 v3, w829665 v0 v1, map_add]; field_simp; ring
    have w747348: 1+(u 0+u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.v715385
    have on: subringIdentity D (-(u 1 / u 3)) = subringIdentity D (u 1 / u 3) := by simp [subringIdentity, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, hL2, one_mul]⟩
    have e: gam_3 D δ q u / u 0 - u 3 / u 2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2) =
        ((u 0+u 1) / u 3)^2*natDegreeIdentity D δ q (-(u 1 / u 3)) ((u 0+u 1) / u 3)*(u 3^2 / (u 0*u 2^2)) := by
      simp only [gam_3, neg_div, w747348, on]
      rw [show ∀ b x y: F, b*x*(y - x) = x*(b*y - b*x) from fun _ _ _ => by ring, w557745]
      generalize natDegreeIdentity D δ q _ _ = f; generalize subringIdentity D (u 1 / u 3) = x; generalize subringIdentity D (u 0 / u 1) = y
      field_simp; ring
    have Z := hL3.2.2 N.1
    have key: ∀ y: F, isUnitIffEval w u (y^2*(u 3^2 / (u 0*u 2^2))) < dEqAdd D w δ u → w (u 1*nonnegativeMaxNonnegative D δ u) ≤ w y →
        w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3)) ≤ w y → w (u 0*subringIdentity D (u 0 / u 1) / u 3) ≤ w y →
        isUnitIffEval w u (gam_3 D δ q u / u 0 - u 3 / u 2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2)) < dEqAdd D w δ u := fun y h a b c => by
      have := w000174 (D := D) ap fr w570428 (div_ne_zero v1 v3) (div_ne_zero hL8 v3) (c := (u 0+u 1) / u 3)
        (by convert a using 2; unfold nonnegativeMaxNonnegative; generalize jjImpl D δ _ _ = j; field_simp) b (w557745 ▸ w.map_add_le b c)
      refine lt_of_le_of_lt ?_ h
      rw [e, hL6, hL6, map_mul, map_mul w (y^2), map_pow w y]; gcongr
    have w456038 := key (u 1*nonnegativeMaxNonnegative D δ u) (small (f := (u 0 / u 2)^6*((u 1 / u 0)^14*(u 3 / u 2)^8))
      (k := ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u 3^3)^2) (by generalize nonnegativeMaxNonnegative D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, hL7, hL2, one_pow, mul_one]; exact pow_lt_one₀ zero_le' hL5 (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), w991243]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [maxNonnegative, if_pos N])) le_rfl
    have w475049 := key ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))
      (small (f := (u 0+u 1) / u 1*((u 0+u 1) / u 3)^6*((u 1 / u 0)^6*(u 3 / u 2)^12))
      (k := ((u 0+u 1) / u 3)^7*v602622 D u 1 3 3^2 / (u 1 / u 3)^5)
      (by rw [P]; unfold v602622; generalize subringIdentity D (u 1 / u 3) = x; generalize u 0+u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, hL7, hL2, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [smallerPairValuationRatio, hL10, hL0, w991243, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, w991243, ← w535065 w991243]
          have := w848307 (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_*maxWronskianRatio D w u^2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have w303567 := key (u 0*subringIdentity D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2)^6*(u 3 / u 2)^6)
      (k := v602622 D u 0 1 3*v602622 D u 0 1 3) (by rw [P]; unfold v602622; generalize subringIdentity D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, hL2, one_pow, mul_one]; exact pow_lt_one₀ zero_le' hL5 (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (w456038 a b); have c2 := fun a b => c (w475049 a le_rfl b); have hL4 := fun a b => c (w303567 a b le_rfl)
    generalize w (u 1*nonnegativeMaxNonnegative D δ u) = x at c1 c2 hL4
    generalize w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3)) = y at c1 c2 hL4
    generalize w (u 0*subringIdentity D (u 0 / u 1) / u 3) = z at c1 c2 hL4
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => hL4 (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => hL4 b (a.trans b)
  · have t0: toFunInvFun 0 u = u := by ext i; simp [toFunInvFun]
    have hL11: GamEquivCondition D w δ q (u ∘ Equiv.swap 0 2) (prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [w877134]; exact hL0, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, w641148 l1 hL0]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, w641148 hL1 hL0]; exact hL1.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e: w (u 0+u 1) = w   (u 2+u 3) := by
          rw [show u 0+u 1 = -(u   2+u 3) by linear_combination s.v715385, w.map_neg]
        rw [toFunInvFun, w627610, w627610, pairedWronskianRatio, w216426, w216426, w216426, w216426, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have hL9 := ((hN K F D _ (s.v639631 _) w δ q h2 ap fr).2 _ hL11).1
    rw [hL3.2.1, isUnitIffEval, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at hL9
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨hL1, hL0, w991243, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0+u 2)    < w (u 2) from c.2.1).ne ((w641148 hL1 hL0).trans hL0.symm)
      · exact (show w (u 0+u 3)    < w (u 3) from c.2.1).ne ((w641148 hL1 w991243).trans w991243.symm)
    refine (maxBound_6 w u 1 _ (subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2)^6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' hL5 (by norm_num)) hL9
      rw [gam, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize prodMemF D δ q _ = H
      rw [show ∀ x y z: F, u 0 *    H / u 2^2+x*(y+z) / u 2 - x*y / u 2 - x*z / u 2 = u 0*H / u 2^2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2)*(u 3 / u 2)^4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold v602622; generalize subringIdentity D (u 1 / u 3) = x; generalize subringIdentity D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, hL2, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (hL0 ▸ l1)).le).trans_lt hL5
end Arithmetic.LevelSeven
end

/- P.M91117 · DirectionalValuations.EdgeLePrimrecSucc -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w393661 (δ: F → F) (u: Fin 4 → F) (i j: Fin 4): u i+u j ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))
theorem w401672 [IsAlgClosed K] [CharZero K] (hS: v652425) {u: Fin 4 → F} (s: SubMatrixRelEqCases D u) {w: Valuation F Γ}
    {δ q: F → F} (h2: w 2 < 1) (ap: IsHomogeneousSubalgebraCondition 2 w δ) (fr: BoundMaxOfFnData w δ q) (N: CondSuccCondition D w u) (un: ∀ i, w (u i) = maxCoordinateValuation w u)
    (hX: dEqAdd D w δ u < maxWronskianRatio D w u^14) :
    isUnitIffEval w u (gam_3 D δ q u / u 0 - u 3 / u 2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2)) < dEqAdd D w δ u := by
  have hL4 := hS K F D u s w δ q h2 ap fr
  have w570428: (2: F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have hL2 := un 2; have hL0 := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P: ∏ i, u i = u 0*u 1*u 2*u 3 := Fin.prod_univ_four u
  have pos: ∀ {a: F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt: ∀ {a b: F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have hL3: w (u 3 / u 2) = 1 := by rw [map_div₀, hL0.trans hL2.symm, div_self (pos v2).ne']
  have small: ∀ {G f k: F}, (∏ i, u i)^2*G^7 / u 0 = f*k → w f < 1 → w k^7 ≤ dEqAdd D w δ u → isUnitIffEval w u G < dEqAdd D w δ u :=
    fun e hf hk => by
      rw [isUnitIffEval, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 hL4.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have hL9: ∀ G, isUnitIffEval w u G = (w ((∏ i, u i)^2 / u 0)*w G^7)^7 := w971804 w u 1
  have hL7 := s.off 0 1 (by decide)
  have hL10: w (u 0) = w (u 1) := w845403 (by rw [add_comm]; exact N.2.1)
  have hL5: w (u 1 / u 0) = 1 := by rw [map_div₀, hL10, div_self (pos v1).ne']
  have w557745: (u 0+u 1) / u 3*subringIdentity D ((u 0+u 1) / u 3) =
      (u 0+u 1) / u 3*subringIdentity D (u 1 / u 3)+u 0*subringIdentity D (u 0 / u 1) / u 3 := by
    rw [w829665 hL7 v3, w829665 v1 v3, w829665 v0 v1, map_add]; field_simp; ring
  have w747348: 1+(u 0+u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.v715385
  have on: subringIdentity D (-(u 1 / u 3)) = subringIdentity D (u 1 / u 3) := by simp [subringIdentity, neg_div_neg_eq]
  have e: gam_3 D δ q u / u 0 - u 3 / u 2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2) =
      ((u 0+u 1) / u 3)^2*natDegreeIdentity D δ q (-(u 1 / u 3)) ((u 0+u 1) / u 3)*(u 3^2 / (u 0*u 2^2)) := by
    simp only [gam_3, neg_div, w747348, on]
    rw [show ∀ b x y: F, b*x*(y - x) = x*(b*y - b*x) from fun _ _ _ => by ring, w557745]
    generalize natDegreeIdentity D δ q _ _ = f; generalize subringIdentity D (u 1 / u 3) = x; generalize subringIdentity D (u 0 / u 1) = y
    field_simp; ring
  have Z := hL4.2.2 N.1
  have key: ∀ y: F, isUnitIffEval w u (y^2*(u 3^2 / (u 0*u 2^2))) < dEqAdd D w δ u → w (u 1*nonnegativeMaxNonnegative D δ u) ≤ w y →
      w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3)) ≤ w y → w (u 0*subringIdentity D (u 0 / u 1) / u 3) ≤ w y →
      isUnitIffEval w u (gam_3 D δ q u / u 0 - u 3 / u 2*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 2)) < dEqAdd D w δ u := fun y h a b c => by
    have := w000174 (D := D) ap fr w570428 (div_ne_zero v1 v3) (div_ne_zero hL7 v3) (c := (u 0+u 1) / u 3)
      (by convert a using 2; unfold nonnegativeMaxNonnegative; generalize jjImpl D δ _ _ = j; field_simp) b (w557745 ▸ w.map_add_le b c)
    refine lt_of_le_of_lt ?_ h
    rw [e, hL9, hL9, map_mul, map_mul w (y^2), map_pow w y]; gcongr
  have hL6: w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans hL2.symm, div_self (pos v2).ne']
  have one: ∀ {G f k: F}, (∏ i, u i)^2*G^7 / u 0 = f*k → w f = 1 → w k^7 < dEqAdd D w δ u →
      isUnitIffEval w u G < dEqAdd D w δ u := fun e hf hk => by rwa [isUnitIffEval, e, map_mul, hf, one_mul]
  have hL8: ∀ {a e: Γ} (i j: ℕ), a < e → e^(i+1)*a^(j+1) ≤ dEqAdd D w δ u →
      a^(i+1)*a^(j+1) < dEqAdd D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using hL4.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have w456038 := key (u 1*nonnegativeMaxNonnegative D δ u) (one (f := (u 0 / u 2)^6*((u 1 / u 0)^14*(u 3 / u 2)^8))
    (k := ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u 3^3)^2) (by generalize nonnegativeMaxNonnegative D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, hL5, hL3, hL6, one_pow, mul_one])
    (by have j: w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u 3^3) = maxNonnegative D w δ u := by
          rw [maxNonnegative, if_pos N, map_mul, map_pow w (u 3), hL0]
        have a: maxNonnegative D w δ u^14 ≤ dEqAdd D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b: (smallerPairValuationRatio w u*maxWronskianRatio D w u)^6*maxNonnegative D w δ u^8 ≤ dEqAdd D w δ u := Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [smallerPairValuationRatio, un 0, un 1, hL2, hL0, max_self, min_self, div_self (hL0 ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2*7 = 6+8 from rfl, pow_add]
        exact hL8 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have w475049 := key ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3))
    (small (f := (u 0+u 1) / u 1*((u 0+u 1) / u 3)^6*((u 1 / u 0)^6*(u 3 / u 2)^12))
    (k := ((u 0+u 1) / u 3)^7*v602622 D u 1 3 3^2 / (u 1 / u 3)^5)
    (by rw [P]; unfold v602622; generalize subringIdentity D (u 1 / u 3) = x; generalize u 0+u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, hL5, hL3, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [smallerPairValuationRatio, un 0, un 1, hL2, hL0, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, hL0, un 1, ← w535065 hL0]
        have := w848307 (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_*maxWronskianRatio D w u^2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have w303567 := key (u 0*subringIdentity D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2)^6*(u 3 / u 2)^6)
    (k := v602622 D u 0 1 3*v602622 D u 0 1 3) (by rw [P]; unfold v602622; generalize subringIdentity D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, hL3, hL6, one_pow, mul_one])
    (by have a: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 ≤ dEqAdd D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b: pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← w535065 hL0, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (hL8 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (w456038 a b); have c2 := fun a b => c (w475049 a le_rfl b); have hL1 := fun a b => c (w303567 a b le_rfl)
  generalize w (u 1*nonnegativeMaxNonnegative D δ u) = x at c1 c2 hL1
  generalize w ((u 0+u 1) / u 3*subringIdentity D (u 1 / u 3)) = y at c1 c2 hL1
  generalize w (u 0*subringIdentity D (u 0 / u 1) / u 3) = z at c1 c2 hL1
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => hL1 (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => hL1 b (a.trans b)
theorem w143373 {u: Fin 4 → F} (s: SubMatrixRelEqCases D u) {B: Set F} (hB: algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u) (e: Σ x, (C.S x).Dir)
    {i j: Fin 4} (h: i ≠ j): (∃ e', C.Edge e e') ∨
      min (primrecSucc ((C.S e.1).w e.2 (u i))) (primrecSucc ((C.S e.1).w e.2 (u j))) ≤ primrecSucc ((C.S e.1).w e.2 (u i+u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, w165243, -, -, -, h3⟩)
  · simp [w415002 f (hB (.inl ⟨i, rfl⟩)), w415002 f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (w439672 (by norm_num) ha))).1
    rw [m _ (w009693 D _ u i), m _ (w009693 D _ u j), m _ (w393661 _ u i j)]
    have o: ∀ k, v (u i+u j) ≤ v (u k) → primrecSucc (v (u k)) ≤ primrecSucc (v (u i+u j)) := fun k c =>
      (((multiplicativeIff (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [w165243.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))
end Arithmetic.LevelSeven
end

/- P.M33287 · DirectionalValuations.MaxNonnegativeLevelSeven -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w424583 [IsAlgClosed K] [CharZero K] (hA: w833231) (hL: Loc) {v: Fin 4 → F} (s: SubMatrixRelEqCases D v) {w: Valuation F Γ}
    {δ q: F → F} (h2: w 2 < 1) (ap: IsHomogeneousSubalgebraCondition 2 w δ) (fr: BoundMaxOfFnData w δ q) (w575353: w448512 D w δ q v 0)
    (r1: w448512 D w δ q v 1) (o: w634662 w v) :
    (w (v602622 D v 0 1 3)*w (v602622 D v 1 3 3))^7 = dEqAdd D w δ v ∧ w (v602622 D v 0 3 3) = w (v602622 D v 1 3 3) := by
  have hL3 := hL.2.1 K F D v s w δ q h2 ap fr
  have hL1 := (o.mvPolynomialIdentity s).2
  have a := hA hL K F D v s w δ q h2 ap fr (hL1 ▸ o.1) (hL1 ▸ o.2) w575353
  have b := hA hL K F D _ (s.v639631 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [w877134, ← hL1]; exact o.2)
    (by rw [w877134, ← hL1]; exact o.1) ((w191452 _ (hL3.2.1 _) 0).2 r1)
  rw [w216426, w216426, hL3.2.1, ← a] at b
  change (pp D w v 1 0*pp D w v 0 3)^7 = _ at b
  rw [w593808 w s.ne 1 0] at b
  simp only [w535065 hL1] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => hL3.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
end Arithmetic.LevelSeven
end
end
