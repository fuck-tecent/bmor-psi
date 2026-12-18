import Conjectures.Goldbach.AlreadFourTerm.Geometry.EdgeRelations
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBridge

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M90298 · FourTermFunctionFields.EdgeEdge -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w802239: primrecSucc (0: Γ) = 0 := by simp [primrecSucc]
section
variable (S: DualNumberInProof 2 K F D) (d: S.Dir) {g: F} {Y: Γ}
theorem w692547 (hY: primrecSucc Y = 0) (h: S.w d g ≤ Y): S.finsuppStrictBound g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have hL1: Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [multiplicativeIff (by simpa) hL1] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.hPrimrecSuccEqZero]⟩
theorem w016844 (hY: primrecSucc Y = 0) (h: Y ≤ S.w d g): Y ≤ S.finsuppStrictBound g := by
  rcases eq_or_ne Y 0 with rfl | hL1
  · exact zero_le'
  have n: g ≠ 0 := fun z => hL1 (by simpa [z] using h)
  rw [multiplicativeIff hL1 (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.hPrimrecSuccEqZero]⟩
theorem w871275 (hY: primrecSucc Y = 0) (h: S.finsuppStrictBound g < Y): S.w d g < Y := lt_of_not_ge fun z => h.not_ge (w016844 S d hY z)
theorem w032726 (hY: primrecSucc Y = 0) (h: S.finsuppStrictBound g ≤ Y) (h' : 0 ≤ primrecSucc (S.w d g)): S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (w871275 S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (multiplicativeIff (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.hPrimrecSuccEqZero]⟩)
theorem v387518 (h: primrecSucc (S.w d g) = 0): S.w d g = S.finsuppStrictBound g := le_antisymm (w016844 S d h le_rfl) (w692547 S d h le_rfl)
theorem w044847 (c: K): S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := v387518 S d (S.const d c)
theorem w305471 {h: F} (a: S.finsuppStrictBound (h - g) < S.finsuppStrictBound g): S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (DualNumberInProof.w101069 S d a)
theorem w937391 (h: ∀ d, 0 ≤ primrecSucc (S.w d g)): primrecSucc (S.w d g) = 0 := w091661 (S.fin g) h (S.sum g).le d
theorem flat (f: S.Dir → F) (hY: primrecSucc Y = 0) (h1: ∀ d', S.finsuppStrictBound (f d' - f d) < S.finsuppStrictBound (f d)) (h2: ∀ d', S.w d' (f d') ≤ Y)
    (h3: S.w d (f d) = Y) (d' : S.Dir): S.w d' (f d') = Y := by
  have e: S.finsuppStrictBound (f d) = Y := (v387518 S d (h3 ▸ hY)).symm.trans h3
  have n: f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [w305471 S d' (h1 d'), v387518 S d' (w937391 S d' fun c => ?_), e]
  have := h2 c
  rw [w305471 S c (h1 c), ← e, multiplicativeIff (by simpa) (by simpa), S.size, S.hPrimrecSuccEqZero] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem w963354: IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (DualNumberInProof.w758913 S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using DualNumberInProof.w758913 S d (h := (2: ℕ)*(g*h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using DualNumberInProof.w758913 S d (h := (2: ℕ)*(2: ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem w401177 {q: F → F} (h: BoundMaxOfFnData (S.w d) (S.δ d) q): BoundMaxOfFnData S.finsuppStrictBound (S.δ d) q where
  bound g := (DualNumberInProof.w758913 S d ((h.bound g).trans_eq (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (DualNumberInProof.w758913 S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact DualNumberInProof.w758913 S d this
theorem w046581 (d' : S.Dir): ∃ φ, ∀ g, S.finsuppStrictBound (S.δ d' g - S.δ d g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.finsuppStrictBound.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.finsuppStrictBound (by ring)).trans_le this
end
theorem w748425 (w: Valuation F Γ) {a x y: F} {n: ℕ} (h: w (a*(y - x)^n) < w (a*x^n)) :
    w (a*y^n - a*x^n) < w (a*x^n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0: 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0: 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y^(n+1) - x^(n+1) = y*(y^n - x^n)+x^n*(y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)
variable {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
abbrev w927134: Type := Σ x, (C.S x).Dir
abbrev W (e: w927134 C): Valuation F Γ := (C.S e.1).w e.2
abbrev v231836 (e: w927134 C): F → F := (C.S e.1).δ e.2
abbrev w193074 (e: w927134 C): Set F := T (v231836 C e) (C.q e.1 e.2)
theorem w809294 {e e' : w927134 C} (he: C.Edge e e') {g: F} (hg: g ∈ w193074 C e) (h: primrecSucc (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact w089301 (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem w541793 {e e' : w927134 C} (he: C.Edge e e') {x y: F} (hy: y ≠ 0) (h: x / y ∈ w193074 C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem w595864 (c: K) (h: ∀ e, algebraMap K F c ∈ w193074 C e) (x y: C.V) :
    (C.S y).finsuppStrictBound (algebraMap K F c) = (C.S x).finsuppStrictBound (algebraMap K F c) :=
  C.w946033 (fun y => (C.S y).finsuppStrictBound (algebraMap K F c) = (C.S x).finsuppStrictBound (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← w044847 _ e.2, ← w044847 _ e'.2]; exact w809294 C he (h e) ((C.S e.1).const _ _)) rfl y
theorem w416507 (f: w927134 C → F) {Y: Γ} (hL1: Y ≠ 0) (hY: primrecSucc Y = 0) (hT: ∀ e, f e = 0 ∨ f e ∈ w193074 C e)
    (hE: ∀ e e', C.Edge e e' → f e' = f e)
    (hC: ∀ x d d', Y < (C.S x).finsuppStrictBound (f ⟨x, d⟩) → (C.S x).finsuppStrictBound (f ⟨x, d'⟩ - f ⟨x, d⟩) < (C.S x).finsuppStrictBound (f ⟨x, d⟩))
    (hN: ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ primrecSucc (W C e (f e)) = 0 := by
  have key: ∀ e: w927134 C, f e ≠ 0 → (Y < (C.S e.1).finsuppStrictBound (f e) ↔ logLeNatAbs Y < logLeNatAbs (W C e (f e))) := fun e n => by
    rw [w589295 hL1 (by simpa), (C.S e.1).size, hY, (C.S e.1).hPrimrecSuccEqZero]; simp
  have ev: ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧
      logLeNatAbs (W C e' (f e')) = logLeNatAbs (W C e (f e)) - l*primrecSucc (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.w266572 he ((hT e).resolve_left (by simpa using n)) n
  by_cases h: ∃ e: w927134 C, Y < (C.S e.1).finsuppStrictBound (f e)
  · obtain ⟨e0, h⟩ := h
    have n0: f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, w970999, hL2⟩ := C.max (fun e => W C e (f e)) (fun r => logLeNatAbs Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => w305471 (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg logLeNatAbs (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg primrecSucc (c d')).trans (w937391 _ _ fun d'' => (z d'').trans_eq (congrArg primrecSucc (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg primrecSucc (hL2 e)).trans w970999⟩
    exact (lt_of_not_ge fun z => h.not_ge (w692547 _ _ hY z)).trans_eq ((hL2 e0).trans (hL2 e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n: W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b: ¬ 0 ≤ primrecSucc (W C e (f e)) := fun c => z.not_ge (w032726 _ _ hY (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, w702372, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have w747348: logLeNatAbs Y ≤ logLeNatAbs (W C e (f e)) := ((w589295 hL1 n).1 z).elim le_of_lt fun c => c.1.le
    have hL3: ((primrecSucc (W C e (f e)): ℤ): ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure w166840 (hL0: C.V → Prop) (A: w927134 C → Prop): Prop where
  edge: ∀ e e', C.Edge e e' → A e → A e'
  inner: ∀ x, ¬ hL0 x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex: ∃ e: w927134 C, hL0 e.1
variable {C} {hL0: C.V → Prop} {A: w927134 C → Prop} (R: w166840 C hL0 A) (f: (F → F) → F) {Y: Γ} (hL1: Y ≠ 0)
  (hY: primrecSucc Y = 0) (hT: ∀ e, f (v231836 C e) ∈ w193074 C e)
include R hY hT
include hL1 in
theorem w166840.le (hC: ∀ x, ¬ hL0 x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).finsuppStrictBound (f ((C.S x).δ d)) →
      (C.S x).finsuppStrictBound (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).finsuppStrictBound (f ((C.S x).δ d)))
    (hB: ∀ e: w927134 C, hL0 e.1 → A e → (C.S e.1).finsuppStrictBound (f (v231836 C e)) ≤ Y)
    (hN: ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f (v231836 C e)))) (e: w927134 C) (h: A e) :
    W C e (f (v231836 C e)) ≤ Y := by
  have b: ∀ e: w927134 C, hL0 e.1 → (C.S e.1).finsuppStrictBound (if A e then f (v231836 C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases w416507 C (fun e => if A e then f (v231836 C e) else 0) hL1 hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb: ¬ hL0 x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a: A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z => Or.inr (by simp [z, w802239]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((v387518 _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem w166840.top (hC: ∀ x, ¬ hL0 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).finsuppStrictBound (f ((C.S x).δ d)) →
      (C.S x).finsuppStrictBound (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).finsuppStrictBound (f ((C.S x).δ d)))
    (h: ∀ e, A e → W C e (f (v231836 C e)) ≤ Y): w166840 C hL0 fun e => A e ∧ W C e (f (v231836 C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((w809294 C he (hT e) ((congrArg primrecSucc a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (w016844 _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem w166840.w756910 {e: w927134 C} (h: A e): ∃ e', hL0 e'.1 ∧ A e' := by
  by_contra c
  have nb: ∀ e', A e' → ¬ hL0 e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.w946033 (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0
end Arithmetic.FourTermFunctionFields
end
end

/- P.M91299 · FourTermFunctionFields.TacticVr -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D E: Derivation K F F} {v: Valuation F Γ}
theorem w377413 {x y: F} (h: v x ≤ v y): ∃ r ∈ v.valuationSubring, x = y*r := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simpa using h⟩
  · refine ⟨x / y, ?_, (mul_div_cancel₀ _ n).symm⟩
    show v _ ≤ 1
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 n))]
theorem w741303 {x y r: F} (hr: r ∈ v.valuationSubring) (h: x = y*r): v x ≤ v y := by
  rw [h, map_mul]; exact mul_le_of_le_one_right' hr
theorem w786551 {x: F} (h: v x = 1): x⁻¹ ∈ v.valuationSubring := by
  show v _ ≤ 1
  rw [map_inv₀, h, inv_one]
variable (w573381: PlaceImpl K v)
include w573381
theorem w931963 {g h: F} (w586492: g ≠ 0) (h0: h ≠ 0): v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g) := by
  rw [multiplicativeIff (by simpa) (by simpa), w573381.1, w573381.1]; simp
theorem w714754 {g: F}: v g ≤ 1 ↔ 0 ≤ primrecSucc (v g) := by
  rcases eq_or_ne g 0 with rfl | n
  · simp [w802239]
  · simpa [normRightCongrRight] using w931963 w573381 n one_ne_zero
theorem w827733 {g: F} (w586492: g ≠ 0) (h: primrecSucc (v g) = 0): v g = 1 :=
  w089301 (by simpa) one_ne_zero (by rw [w573381.1, valueEqZero_15]) (by rw [h, normRightCongrRight])
theorem w558340 (c: K): algebraMap K F c ∈ v.valuationSubring := (w714754 w573381).2 (w573381.2 c).ge
theorem w522294 (n: ℕ): (n: F)⁻¹ ∈ v.valuationSubring := by simpa using w558340 w573381 (n: K)⁻¹
theorem w846310 (h: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g)) (c: K) (g: F)
    (hg: g ∈ v.valuationSubring): (c • D) g ∈ v.valuationSubring := by
  rw [Derivation.smul_apply, Algebra.smul_def]
  refine mul_mem (w558340 w573381 c) ?_
  rcases eq_or_ne (D g) 0 with z | z
  · rw [z]; exact zero_mem _
  · exact (w714754 w573381).2 ((h g z).1 ((w714754 w573381).1 hg))
variable [CharZero F] {t g: F} (ht: primrecSucc (v t) = 1) (hE: ∀ g ∈ v.valuationSubring, E g ∈ v.valuationSubring) (w586492: g ≠ 0)
  {m: ℕ} (hm: primrecSucc (v g) = m)
include ht hE w586492 hm
omit [CharZero F] in
theorem v798554: v t < 1 ∧ v g = v t^m ∧ (m = 0 → subringIdentity E g ∈ v.valuationSubring) ∧ t*subringIdentity E g ∈ v.valuationSubring ∧
    t*(m*E (subringIdentity E g)+subringIdentity E g^2) ∈ v.valuationSubring := by
  have t0: t ≠ 0 := fun z => by simp [z, w802239] at ht
  have t1: v t < 1 := lt_of_not_ge fun z => by
    have := (w931963 w573381 one_ne_zero t0).1 (by rwa [map_one])
    rw [ht, map_one, normRightCongrRight] at this; omega
  have hL0: t ∈ v.valuationSubring := t1.le
  have e: v g = v t^m := w089301 (by simpa) (by simp [t0]) (by rw [← map_pow, w573381.1, w573381.1])
    (by rw [w650837 (by simpa), hm, ht, mul_one])
  obtain ⟨f, hf⟩ : ∃ f, g = t^m*f := ⟨g / t^m, (mul_div_cancel₀ _ (pow_ne_zero m t0)).symm⟩
  have hL4: f ≠ 0 := right_ne_zero_of_mul (hf ▸ w586492)
  have f1: v f = 1 := by
    rw [hf, map_mul, map_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero m (v.ne_zero_iff.2 t0)) (e.trans (mul_one _).symm)
  have r1: subringIdentity E f ∈ v.valuationSubring := by rw [subringIdentity, div_eq_mul_inv]; exact mul_mem (hE f f1.le) (w786551 f1)
  have e1: t*subringIdentity E g = m*E t+t*subringIdentity E f := by
    rw [hf, subringIdentity, subringIdentity, Derivation.leibniz, Derivation.leibniz_pow]
    rcases m with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have e2 := congrArg E e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero] at e2
  have r2 := hE _ r1
  have hL2 := hE _ hL0
  have hL5 := hE _ hL2
  refine ⟨t1, e, fun z => ?_, by rw [e1]; ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)), ?_⟩
  · rw [hf, z, pow_zero, one_mul]; exact r1
  · rw [show t*(m*E (subringIdentity E g)+subringIdentity E g^2) = m*(m*E (E t)+t*E (subringIdentity E f)+2*subringIdentity E f*E t)+t*subringIdentity E f^2 by
      linear_combination m*e2+(subringIdentity E g+subringIdentity E f)*e1]
    ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
omit [CharZero F] in
theorem w055674 {β β' : F} (h1: β ∈ v.valuationSubring) (h2: β' ∈ v.valuationSubring) {n: ℕ} (hn: m = 0 ∨ n ≤ m) :
    v (g*(β*subringIdentity E g+β')^n) ≤ 1 := by
  obtain ⟨t1, e, a0, a1, -⟩ := v798554 w573381 ht hE w586492 hm
  have hL0: t ∈ v.valuationSubring := t1.le
  rw [map_mul, e]
  rcases hn with rfl | hn
  · have := a0 rfl
    rw [pow_zero, one_mul]; exact (show _ ∈ v.valuationSubring by ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← map_pow, ← map_mul, show t^(n+k)*(β*subringIdentity E g+β')^n = t^k*(β*(t*subringIdentity E g)+t*β')^n by
      rw [show β*(t*subringIdentity E g)+t*β' = t*(β*subringIdentity E g+β') by ring, mul_pow]; ring]
    exact (show _ ∈ v.valuationSubring by ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)))
theorem lead {X α β β' : F} (h0: α ∈ v.valuationSubring) (h1: β ∈ v.valuationSubring) (h2: β' ∈ v.valuationSubring)
    (hX: X = α*(E (subringIdentity E g)+subringIdentity E g^2 / 7)+β*subringIdentity E g+β') (hn: m = 0 ∨ 7 ≤ m) :
    v (g*X^4) ≤ 1 ∧ (m ≠ 0 → v (g*X^4) = 1 → m = 8) ∧ (m = 8 → v (g*(α*subringIdentity E g^2 / 56)^4) = 1 ∨
      v (g*X^4) = 1 → v (X - α*subringIdentity E g^2 / 56) < v (α*subringIdentity E g^2 / 56) ∧ v α = 1 ∧ 1 < v (subringIdentity E g)) := by
  obtain ⟨t1, e, a0, a1, a2⟩ := v798554 w573381 ht hE w586492 hm
  have hL0: t ∈ v.valuationSubring := t1.le
  have w550863: (7: F)⁻¹ ∈ v.valuationSubring := by simpa using w522294 w573381 7
  rcases hn with rfl | hn
  · have w747348 := a0 rfl
    have hL1 := hE _ w747348
    refine ⟨?_, fun z => (z rfl).elim, fun z => by omega⟩
    rw [map_mul, e, pow_zero, one_mul, hX, div_eq_mul_inv]; exact (show _ ∈ v.valuationSubring by ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)))
  have hL3 := w522294 w573381 m
  have m0: (m: F) ≠ 0 := by exact_mod_cast (by omega: m ≠ 0)
  have w747348: t*(X - α*subringIdentity E g^2*(7⁻¹ - (m: F)⁻¹)) ∈ v.valuationSubring := by
    rw [show t*(X - α*subringIdentity E g^2*(7⁻¹ - (m: F)⁻¹)) = α*(m: F)⁻¹*(t*(m*E (subringIdentity E g)+subringIdentity E g^2)) +
      β*(t*subringIdentity E g)+t*β' by rw [hX]; field_simp; ring]
    ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
  have sh: ∀ {k: ℕ} {Y: F}, Y ∈ v.valuationSubring → v (g*X^4) = v (t^k*Y^4) →
      v (g*X^4) ≤ 1 ∧ (v (g*X^4) = 1 → k = 0) := fun {k Y} hY z => by
    rw [z]
    refine ⟨show _ ∈ v.valuationSubring by ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)), fun z' => by_contra fun w450000 => ?_⟩
    rw [map_mul, map_pow] at z'
    exact (mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le' t1 w450000) (pow_mem hY 4)).ne z'
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at w747348
    obtain ⟨c1, c2⟩ := sh (k := 3) w747348 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; ring)
    exact ⟨c1, fun _ z => by have := c2 z; omega, fun z => by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hL1: t^2*X ∈ v.valuationSubring := by
    have := add_mem (mul_mem hL0 w747348) (mul_mem (mul_mem h0 (pow_mem a1 2)) (sub_mem w550863 hL3))
    convert this using 1; ring
  obtain ⟨c1, c2⟩ := sh (k := k) hL1 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; rw [pow_add]; ring)
  refine ⟨c1, fun _ z => by rw [c2 z], fun z h => ?_⟩
  rw [z] at e w747348
  rw [show α*subringIdentity E g^2*(7⁻¹ - ((8: ℕ): F)⁻¹) = α*subringIdentity E g^2 / 56 by push_cast; ring] at w747348
  have t0: 0 < v (t^2) := zero_lt_iff.2 fun z => by
    rw [map_pow] at z
    rw [pow_eq_zero_iff two_ne_zero |>.1 z, w802239] at ht; omega
  have un: ∀ Y, v (g*Y^4) = 1 → v (t^2*Y) = 1 := fun Y z =>
    (pow_eq_one_iff_of_nonneg zero_le' four_ne_zero).1 (by
      rw [← z, map_mul v g, e, ← map_pow, ← map_pow, ← map_mul]; congr 1; ring)
  have d1: v (t^2*X - t^2*(α*subringIdentity E g^2 / 56)) < 1 := by
    have := mul_lt_one_of_lt_of_le t1 w747348
    rw [← map_mul] at this
    exact (congrArg v (by ring)).trans_lt this
  have d2: v (t^2*(α*subringIdentity E g^2 / 56)) = 1 := h.elim (un _) fun z =>
    (v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, un _ z]; exact d1)).trans (un _ z)
  have hL6: (56: F)⁻¹ ∈ v.valuationSubring := by simpa using w522294 w573381 56
  refine ⟨?_, le_antisymm h0 (d2.ge.trans (w741303 (r := (t*subringIdentity E g)^2*56⁻¹) (by ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))) (by ring))),
    lt_of_not_ge fun z => ?_⟩
  · rw [← d2, ← mul_sub, map_mul, map_mul v (t^2)] at d1
    exact lt_of_mul_lt_mul_left d1 zero_le'
  · have z' : subringIdentity E g ∈ v.valuationSubring := z
    exact t1.not_ge (d2.ge.trans (w741303 (r := t*α*subringIdentity E g^2*56⁻¹) (by ((repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))) (by ring)))
end Arithmetic.FourTermFunctionFields
end
end

/- P.M26926 · TwoAdicResidueFields.ConsValValuationSubring -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
variable {K F: Type} [Field K] [Field F] [Algebra K F] (E: Derivation K F F) (u θ η: Fin 4 → F) (δ: F → F)
def w215611 (i j: Fin 4): F := subringIdentity E (u i) - subringIdentity E (u j)
def w603763 (i j: Fin 4): F := w215611 E u i j - (θ i - θ j)
def v387176 (i: Fin 4): F := -u i / u 3
def v413562: F := w215611 E u 0 3 - w215611 E u 1 3+w215611 E u 2 3
def w059037 (x y: F): F := x*E y - y*E x
def w398810 (i j: Fin 4): F := η i - η j+δ (w603763 E u θ i j)
def w902096: F := w059037 E (w215611 E u 1 3) (w215611 E u 2 3)
def w829584: F := δ (v413562 E u)*w902096 E u - w398810 E u θ η δ 1 3*w059037 E (v413562 E u) (w215611 E u 2 3) +
  w398810 E u θ η δ 2 3*w059037 E (v413562 E u) (w215611 E u 1 3)
def w866551: F := w215611 E u 1 3*w398810 E u θ η δ 2 3 - w215611 E u 2 3*w398810 E u θ η δ 1 3
def w617383 (i: Fin 4): F := δ (v387176 u i) / v387176 u i - w866551 E u θ η δ / w902096 E u*w215611 E u i 3
def w459300: F := w829584 E u θ η δ+w902096 E u*v413562 E u*w617383 E u θ η δ 0 / 7
def w153466: F := δ (v387176 u 0) / v387176 u 0*w215611 E u 1 3 - δ (v387176 u 1) / v387176 u 1*w215611 E u 0 3
def w101007: F := w059037 E (w215611 E u 1 3) (w215611 E u 0 3)+w215611 E u 0 3*w215611 E u 1 3*(w215611 E u 0 3 - w215611 E u 1 3)
def w065886: F := w101007 E u - 6 / 7*w215611 E u 1 3*w603763 E u θ 0 3^2
def w174216: F := v387176 u 0*v387176 u 1 / v387176 u 2^3
def v324100 {α: Type} (m: Fin 4) (x: Fin 4 → α): Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure w063846: Prop where
  sum: u 0+u 1+u 2+u 3 = 0
  ne: ∀ i, u i ≠ 0
  w456816: θ 0+θ 2 = θ 1+θ 3
  w368920: η 0+η 2 = η 1+η 3
  coeffEqSupport: ∀ i, E (θ i) = 0
variable {E u θ η δ} {w: Valuation F Γ}
theorem v715385 {P: Fin 4 → Prop} (a: P 0) (b: P 1) (c: P 2) (d: P 3) (i: Fin 4): P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem w267851 {α: Type} {P: α → Prop} {x: Fin 4 → α} (h: ∀ i, P (x i)): ∀ m i, P (v324100 m x i) :=
  v715385 h (v715385 (h 1) (h 0) (h 3) (h 2)) (v715385 (h 2) (h 3) (h 0) (h 1)) (v715385 (h 3) (h 2) (h 1) (h 0))
theorem w875444 {α: Type} (x: Fin 4 → α) (m i: Fin 4): v324100 m x i = x (v324100 m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem w950455: ∀ m i j: Fin 4, i ≠ j → v324100 m id i ≠ v324100 m id j := by decide
theorem w262950: ∀ m: Fin 4, v324100 m id 0 = m := by decide
namespace w063846
variable (h: w063846 E u θ η)
include h
theorem v324100 (m: Fin 4): w063846 E (v324100 m u) (v324100 m θ) (v324100 m η) := by
  refine ⟨?_, w267851 (P := (· ≠ 0)) h.ne m, ?_, ?_, w267851 (P := fun x => E x = 0) h.coeffEqSupport m⟩ <;> fin_cases m <;>
    simp [FourTermFunctionFields.v324100] <;>
    first | linear_combination h.sum | linear_combination h.w456816 | linear_combination -h.w456816 | linear_combination h.w368920 | linear_combination -h.w368920
theorem w586492 (i: Fin 4): v387176 u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem w330596 (i: Fin 4): subringIdentity E (v387176 u i) = w215611 E u i 3 := by
  rw [v387176, w829665 (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem w349106 (i: Fin 4): E (v387176 u i) = v387176 u i*w215611 E u i 3 := by rw [← h.w330596, subringIdentity, mul_div_cancel₀ _ (h.w586492 i)]
theorem w774165 (i: Fin 4): E (u i) = u i*subringIdentity E (u i) := by rw [subringIdentity, mul_div_cancel₀ _ (h.ne i)]
theorem w575353: v387176 u 0+v387176 u 1+v387176 u 2 = 1 := by
  have := h.ne 3
  simp only [v387176]; field_simp; linear_combination -h.sum
theorem v385814: v387176 u 0*w215611 E u 0 3+v387176 u 1*w215611 E u 1 3+v387176 u 2*w215611 E u 2 3 = 0 := by
  simpa only [map_add, h.w349106, Derivation.map_one_eq_zero] using congrArg E h.w575353
theorem v073874: v387176 u 0*(E (w215611 E u 0 3)+w215611 E u 0 3^2)+v387176 u 1*(E (w215611 E u 1 3)+w215611 E u 1 3^2) +
    v387176 u 2*(E (w215611 E u 2 3)+w215611 E u 2 3^2) = 0 := by
  have := congrArg E h.v385814
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.w349106, map_zero] at this
  linear_combination this
theorem w639696 (i j: Fin 4): E (w603763 E u θ i j) = E (w215611 E u i j) := by
  rw [w603763, map_sub, map_sub E (θ i), h.coeffEqSupport, h.coeffEqSupport, sub_zero, sub_zero]
theorem w061671: w603763 E u θ 0 3 = v413562 E u+w603763 E u θ 1 3 - w603763 E u θ 2 3 := by
  simp only [w603763, v413562]; linear_combination -h.w456816
theorem w161139 (m: Fin 4): w174216 (FourTermFunctionFields.v324100 m u)*w101007 E (FourTermFunctionFields.v324100 m u)^4 = w174216 u*w101007 E u^4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.w774165, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.w774165, map_zero] at a2
  have key: ∀ i j: Fin 4, ∑ k, u k*((subringIdentity E (u i)*(subringIdentity E (u j)^2+E (subringIdentity E (u j))) -
      subringIdentity E (u j)*(subringIdentity E (u i)^2+E (subringIdentity E (u i))))+(subringIdentity E (u i)^2+E (subringIdentity E (u i)) -
      (subringIdentity E (u j)^2+E (subringIdentity E (u j))))*subringIdentity E (u k)+(subringIdentity E (u j) - subringIdentity E (u i))*(subringIdentity E (u k)^2+E (subringIdentity E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (subringIdentity E (u i)*(subringIdentity E (u j)^2+E (subringIdentity E (u j))) -
        subringIdentity E (u j)*(subringIdentity E (u i)^2+E (subringIdentity E (u i))))*h.sum+(subringIdentity E (u i)^2+E (subringIdentity E (u i)) -
        (subringIdentity E (u j)^2+E (subringIdentity E (u j))))*a1+(subringIdentity E (u j) - subringIdentity E (u i))*a2
  simp only [Fin.sum_univ_four] at key
  have e: w101007 E (FourTermFunctionFields.v324100 m u) = FourTermFunctionFields.v324100 m u 2*w101007 E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine v715385 ?_ ?_ ?_ ?_ <;> simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w101007, w059037, w215611, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => w174216 (FourTermFunctionFields.v324100 m u)*z^4) e).trans ?_
  clear e
  revert m
  refine v715385 ?_ ?_ ?_ ?_ <;> simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w174216, v387176] <;> field_simp
end w063846
theorem w833574 (h: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by simpa using h.add 0 0
theorem w664444 (h: IsHomogeneousSubalgebraCondition 2 w δ) {x y z: F} (a: w x ≤ w z) (b: w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x+y) = δ x+δ y+2*z*r := by
  obtain ⟨r, hr, e⟩ := w377413 (x := δ (x+y) - δ x - δ y) (y := 2*z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem w208890 (h: IsHomogeneousSubalgebraCondition 2 w δ) {x y z: F} (a: w x ≤ w z) (b: w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y+2*z*r := by
  obtain ⟨r, hr, e⟩ := w664444 h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem w648616 (h: IsHomogeneousSubalgebraCondition 2 w δ) {y z: F} (b: w y ≤ w z): ∃ r ∈ w.valuationSubring, δ (-y) = -δ y+2*z*r := by
  simpa [w833574 h] using w208890 h (x := 0) (by simp) b
theorem w683508 (h: IsHomogeneousSubalgebraCondition 2 w δ) (x y: F): ∃ r ∈ w.valuationSubring, δ (x*y) = x*δ y+y*δ x+2*(x*y)*r := by
  obtain ⟨r, hr, e⟩ := w377413 (x := δ (x*y) - x*δ y - y*δ x) (y := 2*(x*y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem w481035 (h2: w 2 < 1) {x y: F} (a: w y = 1) (b: w (x - y) ≤ w 2): w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a
variable (E u θ η w) in
structure w300491 (x: F): Prop extends w063846 E u θ η where
  two: w 2 < 1
  w726451: x ∈ w.valuationSubring
  w507285: w (v387176 u 0) = w (x^28)
  g1: w (v387176 u 1) = 1
  g2: w (v387176 u 2) = 1
  un: ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1: w (w603763 E u θ 1 3) ≤ w 2
  p2: w (w603763 E u θ 2 3) ≤ w 2
  w605533: w (x^4*v413562 E u) ≤ w 2
namespace w300491
variable [CharZero F] {x: F} (h: w300491 E u θ η w x)
include h
omit [CharZero F] in
theorem w550863: (7: F)⁻¹ ∈ w.valuationSubring :=
  w786551 (w481035 h.two w.map_one (w741303 (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem v799560: w (w215611 E u 1 3) = 1 := w481035 h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem w747348: w (w215611 E u 2 3) = 1 := w481035 h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem v918797: w (x^4*w603763 E u θ 0 3) ≤ w 2 := by
  rw [h.tow063846.w061671, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.w605533 ((w741303 (pow_mem h.w726451 4) (mul_comm _ _)).trans h.p1))
    ((w741303 (pow_mem h.w726451 4) (mul_comm _ _)).trans h.p2)
variable (hz: w (x^7*w065886 E u θ) ≤ w 8)
include hz
theorem w229605: w (w902096 E u - -(w215611 E u 1 3*w215611 E u 2 3*(w215611 E u 2 3 - w215611 E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := w377413 h.w507285.le
  obtain ⟨s, hs, e2⟩ := w377413 h.v918797
  obtain ⟨t, ht, w694113⟩ := w377413 hz
  have := h.w726451; have := h.w550863
  have hL2: w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine w741303 (r := -(r*(4*x^21*t+12*7⁻¹*w215611 E u 1 3*x^20*s^2))) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) ?_
    simp only [w065886, w101007, w902096, w059037] at w694113 ⊢
    linear_combination w215611 E u 1 3*h.tow063846.v073874 - (E (w215611 E u 1 3)+w215611 E u 1 3^2)*h.tow063846.v385814 -
      (w215611 E u 1 3*E (w215611 E u 0 3) - w215611 E u 0 3*E (w215611 E u 1 3)+w215611 E u 0 3*w215611 E u 1 3*(w215611 E u 0 3 - w215611 E u 1 3))*e1 -
      r*x^21*w694113 - r*x^20*(6 / 7*w215611 E u 1 3)*(x^4*w603763 E u θ 0 3+2*s)*e2
theorem w064955: w (w902096 E u) = 1 := w481035 h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.v799560, h.w747348, w481035 h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [w603763]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.w229605 hz)
theorem colIdentityMemValuationSubring: x^7*(w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3*v413562 E u*w215611 E u 0 3 / 7) ∈ w.valuationSubring ∧
    x^7*(w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3*v413562 E u*w215611 E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.w726451; have := h.w550863; have := w786551 h.v799560
  have hL2: w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  have hL4: w215611 E u 2 3 ∈ w.valuationSubring := h.w747348.le
  have hL5: w902096 E u ∈ w.valuationSubring := (h.w064955 hz).le
  have hL16: x^7*w065886 E u θ ∈ w.valuationSubring := hz.trans (show (8: F) ∈ w.valuationSubring by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
  have hL11: x^4*v413562 E u ∈ w.valuationSubring := h.w605533.trans h.two.le
  have hL15: θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0: w215611 E u 1 3 ≠ 0 := fun z => by simpa [z] using h.v799560
  have c1: x^7*(w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3*v413562 E u*w215611 E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x^7*(w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3*v413562 E u*w215611 E u 0 3 / 7) = -(x^7*w065886 E u θ) -
      x^7*w902096 E u - w215611 E u 1 3*7⁻¹*x^3*((6*w215611 E u 1 3+w215611 E u 2 3 - 12*(θ 0 - θ 3)) *
        (x^4*v413562 E u+x^4*(w215611 E u 1 3 - w215611 E u 2 3))+6*x^4*(θ 0 - θ 3)^2) by
      simp only [w065886, w101007, w902096, w059037, v413562, w603763, map_add, map_sub]; ring]
    (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
  refine ⟨c1, ?_⟩
  rw [show x^7*(w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3*v413562 E u*w215611 E u 0 3 / 7) = (w215611 E u 1 3)⁻¹ *
    (w215611 E u 2 3*(x^7*(w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3*v413562 E u*w215611 E u 0 3 / 7)) +
      x^3*(x^4*v413562 E u)*w902096 E u) by simp only [w902096, w059037]; field_simp; ring]
  (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
theorem shift {δ' : F → F} {φ: F} (hc: ∀ g, w (δ' g - δ g - φ*E g) ≤ w 2*w g) :
    w (w617383 E u θ η δ' 1 - w617383 E u θ η δ 1) ≤ w 2 ∧ w (x^7*(w459300 E u θ η δ' - w459300 E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (w829584 E u θ η δ' - w829584 E u θ η δ) ≤ w 4) ∧ w (w153466 E u δ' - w153466 E u δ) ≤ w 2*max 1 (w (w215611 E u 0 3)) := by
  have f: ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g+φ*E g+2*g*r := fun g => by
    obtain ⟨r, hr, e⟩ := w377413 ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨w575353, _, e0⟩ := f (v413562 E u)
  obtain ⟨r1, _, e1⟩ := f (w603763 E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (w603763 E u θ 2 3)
  obtain ⟨hL0, _, w694113⟩ := f (v387176 u 0)
  obtain ⟨hL1, _, w033666⟩ := f (v387176 u 1)
  obtain ⟨s1, _, f1⟩ := w377413 h.p1
  obtain ⟨s2, _, f2⟩ := w377413 h.p2
  obtain ⟨s0, _, w085608⟩ := w377413 h.w605533
  obtain ⟨n1, w570428⟩ := h.colIdentityMemValuationSubring hz
  have := h.w726451; have := h.w550863; have := w786551 (h.w064955 hz)
  have hL2: w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  have hL4: w215611 E u 2 3 ∈ w.valuationSubring := h.w747348.le
  have hL5: w902096 E u ∈ w.valuationSubring := (h.w064955 hz).le
  have M0: w902096 E u ≠ 0 := fun z => by simpa [z] using h.w064955 hz
  rw [h.tow063846.w639696] at e1 e2
  have d1: w398810 E u θ η δ' 1 3 = w398810 E u θ η δ 1 3+φ*E (w215611 E u 1 3)+4*s1*r1 := by
    simp only [w398810]; linear_combination e1+2*r1*f1
  have d2: w398810 E u θ η δ' 2 3 = w398810 E u θ η δ 2 3+φ*E (w215611 E u 2 3)+4*s2*r2 := by
    simp only [w398810]; linear_combination e2+2*r2*f2
  have d3: ∀ {i r}, δ' (v387176 u i) = δ (v387176 u i)+φ*E (v387176 u i)+2*v387176 u i*r →
      δ' (v387176 u i) / v387176 u i = δ (v387176 u i) / v387176 u i+φ*w215611 E u i 3+2*r := fun {i r} e => by
    have := h.tow063846.w586492 i
    rw [e, h.tow063846.w349106]; field_simp
  have hL7: w866551 E u θ η δ' / w902096 E u = w866551 E u θ η δ / w902096 E u+φ +
      4*(w215611 E u 1 3*s2*r2 - w215611 E u 2 3*s1*r1)*(w902096 E u)⁻¹ := by
    field_simp
    simp only [w866551, d1, d2, w902096, w059037]; ring
  have hL8: w829584 E u θ η δ' = w829584 E u θ η δ+2*v413562 E u*w575353*w902096 E u - 4*s1*r1*w059037 E (v413562 E u) (w215611 E u 2 3) +
      4*s2*r2*w059037 E (v413562 E u) (w215611 E u 1 3) := by simp only [w829584, e0, d1, d2, w902096, w059037]; ring
  refine ⟨w741303 (r := hL1 - 2*(w215611 E u 1 3*s2*r2 - w215611 E u 2 3*s1*r1)*(w902096 E u)⁻¹*w215611 E u 1 3) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
    (by simp only [w617383, d3 w033666, hL7]; ring), w741303 (r := x^3*s0*w902096 E u*(w575353+hL0*7⁻¹) - s1*r1 *
      (x^7*(w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3*v413562 E u*w215611 E u 0 3 / 7))+s2*r2 *
      (x^7*(w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3*v413562 E u*w215611 E u 0 3 / 7))) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) ?_, ?_, ?_⟩
  · simp only [w459300, w617383, d3 w694113, hL7, hL8]
    linear_combination 2*x^3*w902096 E u*(w575353+hL0*7⁻¹)*w085608 - 4 / 7*x^7*v413562 E u*w215611 E u 0 3 *
      (w215611 E u 1 3*s2*r2 - w215611 E u 2 3*s1*r1)*mul_inv_cancel₀ M0
  · rintro rfl
    refine w741303 (r := s0*w575353*w902096 E u - s1*r1 *
      (1^7*(w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3*v413562 E u*w215611 E u 0 3 / 7))+s2*r2 *
      (1^7*(w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3*v413562 E u*w215611 E u 0 3 / 7))+7⁻¹*(2*s0) *
      (2*s0+w215611 E u 1 3 - w215611 E u 2 3)*(w215611 E u 1 3*s2*r2 - w215611 E u 2 3*s1*r1)) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) ?_
    rw [hL8, ← w085608]
    have: w215611 E u 0 3 = v413562 E u+w215611 E u 1 3 - w215611 E u 2 3 := by rw [v413562]; ring
    linear_combination 2*w575353*w902096 E u*w085608+4 / 7*v413562 E u*(w215611 E u 1 3*s2*r2 - w215611 E u 2 3*s1*r1)*this
  · rw [show w153466 E u δ' - w153466 E u δ = 2*(hL0*w215611 E u 1 3 - w215611 E u 0 3*hL1) by simp only [w153466, d3 w694113, d3 w033666]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)))
      (le_max_of_le_right (w741303 (by assumption) rfl)))
end w300491
theorem w300491.w665164 [CharZero F] (h: w300491 E u θ η w 1) (hz: w (1^7*w065886 E u θ) ≤ w 8) (ap: IsHomogeneousSubalgebraCondition 2 w δ) (m: Fin 4) :
    w (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) δ - w829584 E u θ η δ) ≤ w 4 := by
  have w605533: w (v413562 E u) ≤ w 2 := by simpa using h.w605533
  have := h.w550863
  have hL2: w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  have hL4: w215611 E u 2 3 ∈ w.valuationSubring := h.w747348.le
  have hL5: w902096 E u ∈ w.valuationSubring := (h.w064955 hz).le
  have hL11: v413562 E u ∈ w.valuationSubring := w605533.trans h.two.le
  have n: ∀ {y}, y ∈ w.valuationSubring → 1^7*(w059037 E (v413562 E u) y - y*v413562 E u*w215611 E u 0 3 / 7) ∈ w.valuationSubring →
      w059037 E (v413562 E u) y ∈ w.valuationSubring := fun {y} a b => by
    have: y*v413562 E u*(v413562 E u+w215611 E u 1 3 - w215611 E u 2 3)*7⁻¹ ∈ w.valuationSubring := by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
    convert add_mem b this using 1
    simp only [v413562]; ring
  have n1 := n hL2 (h.colIdentityMemValuationSubring hz).1
  have w570428 := n hL4 (h.colIdentityMemValuationSubring hz).2
  have hL3 := w.map_sub_le w605533 h.p2
  have hL6 := w.map_add_le hL3 h.p1
  have hL10 := w.map_sub_le hL6 h.p2
  obtain ⟨r1, _, e1⟩ := w208890 ap w605533 h.p2
  obtain ⟨r2, _, e2⟩ := w664444 ap hL3 h.p1
  obtain ⟨hL0, _, w694113⟩ := w208890 ap hL6 h.p2
  obtain ⟨hL1, _, w033666⟩ := w648616 ap w605533
  obtain ⟨hL9, _, w574061⟩ := w648616 ap h.p1
  obtain ⟨hL13, _, w727708⟩ := w648616 ap h.p2
  obtain ⟨hL12, _, w586233⟩ := w648616 ap hL3
  obtain ⟨hL14, _, w734877⟩ := w648616 ap hL10
  have w456816 := h.w456816
  have w368920: η 0 = η 1+η 3 - η 2 := by linear_combination h.w368920
  have key: ∀ (m: Fin 4) (g p q r: F), r ∈ w.valuationSubring → v413562 E (v324100 m u) = g → w603763 E (v324100 m u) (v324100 m θ) 1 3 = p →
      w603763 E (v324100 m u) (v324100 m θ) 2 3 = q → δ g*w902096 E (v324100 m u) - (v324100 m η 1 - v324100 m η 3+δ p)*w059037 E g (w215611 E (v324100 m u) 2 3) +
        (v324100 m η 2 - v324100 m η 3+δ q)*w059037 E g (w215611 E (v324100 m u) 1 3) - w829584 E u θ η δ = 4*r →
      w (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) δ - w829584 E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact w741303 hr e
  revert m
  refine v715385 (by simp [v324100]) ?_ ?_ ?_
  · refine key 1 (-v413562 E u) (v413562 E u - w603763 E u θ 2 3+w603763 E u θ 1 3 - w603763 E u θ 2 3) (-w603763 E u θ 2 3)
      (-(hL1*(w902096 E u+w059037 E (v413562 E u) (w215611 E u 2 3))) - (r1+r2+hL0)*w059037 E (v413562 E u) (w215611 E u 2 3) -
        hL13*(w059037 E (v413562 E u) (w215611 E u 1 3) - 2*w059037 E (v413562 E u) (w215611 E u 2 3))) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
      (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w215611]; ring) (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination -w456816) (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w603763, w215611]; ring) ?_
    rw [w033666, w694113, e2, e1, w727708, w829584, w398810, w398810]
    generalize δ (v413562 E u) = d0, δ (w603763 E u θ 1 3) = d1, δ (w603763 E u θ 2 3) = d2
    simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w902096, w059037, v413562, w215611, w368920, map_sub, map_add, map_neg]; ring
  · refine key 2 (v413562 E u) (-w603763 E u θ 1 3) (v413562 E u - w603763 E u θ 2 3)
      (hL9*w059037 E (v413562 E u) (w215611 E u 2 3) - r1*w059037 E (v413562 E u) (w215611 E u 1 3)) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
      (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w215611]; ring) (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w603763, w215611]; ring) (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination -w456816) ?_
    rw [w574061, e1, w829584, w398810, w398810]
    generalize δ (v413562 E u) = d0, δ (w603763 E u θ 1 3) = d1, δ (w603763 E u θ 2 3) = d2
    simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w902096, w059037, v413562, w215611, w368920, map_sub, map_add, map_neg]; ring
  · refine key 3 (-v413562 E u) (-(v413562 E u - w603763 E u θ 2 3+w603763 E u θ 1 3 - w603763 E u θ 2 3)) (-(v413562 E u - w603763 E u θ 2 3))
      (hL1*(w059037 E (v413562 E u) (w215611 E u 2 3) - w059037 E (v413562 E u) (w215611 E u 1 3) - w902096 E u) +
        (hL14 - r1 - r2 - hL0)*w059037 E (v413562 E u) (w215611 E u 2 3) +
        (hL12 - r1)*(w059037 E (v413562 E u) (w215611 E u 1 3) - 2*w059037 E (v413562 E u) (w215611 E u 2 3))) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
      (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w215611]; ring) (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination w456816)
      (by simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination w456816) ?_
    rw [w033666, w734877, w586233, w694113, e2, e1, w829584, w398810, w398810]
    generalize δ (v413562 E u) = d0, δ (w603763 E u θ 1 3) = d1, δ (w603763 E u θ 2 3) = d2
    simp only [FourTermFunctionFields.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w902096, w059037, v413562, w215611, w368920, map_sub, map_add, map_neg]; ring
end Arithmetic.FourTermFunctionFields
end
end

/- P.M42535 · TwoAdicResidueFields.InjectiveEqAlgebraMap -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven TwoAdicEighthPowers
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D E: Derivation K F F} {S: DualNumberInProof 2 K F D} {f g: F}
theorem w609534 (a: f ∈ S.finsuppStrictBound.valuationSubring) (b: g ∈ S.finsuppStrictBound.valuationSubring): submoduleInProof_2 S (f+g) = submoduleInProof_2 S f+submoduleInProof_2 S g := submoduleIdentity_15 a b
theorem w016643 (a: f ∈ S.finsuppStrictBound.valuationSubring) (b: g ∈ S.finsuppStrictBound.valuationSubring): submoduleInProof_2 S (f - g) = submoduleInProof_2 S f - submoduleInProof_2 S g := submoduleIdentity_22 a b
theorem w960845 (a: f ∈ S.finsuppStrictBound.valuationSubring) (b: g ∈ S.finsuppStrictBound.valuationSubring): submoduleInProof_2 S (f*g) = submoduleInProof_2 S f*submoduleInProof_2 S g := submoduleIdentity_6 a b
theorem w000152 (a: f ∈ S.finsuppStrictBound.valuationSubring) (n: ℕ): submoduleInProof_2 S (f^n) = submoduleInProof_2 S f^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, submoduleEqW]
  | succ n ih => rw [pow_succ, pow_succ, w960845 (pow_mem a n) a, ih]
theorem w139402: submoduleInProof_2 S 2 = 0 := submoduleEqZero_8 normBoundInProof_5
theorem w832098: submoduleInProof_2 S 0 = 0 := submoduleEqZero_8 (by simp)
theorem w399479: (2: ZetaCarrier S) = 0 := by
  rw [← one_add_one_eq_two, ← submoduleEqW, ← w609534 (one_mem _) (one_mem _), one_add_one_eq_two, w139402]
theorem w681868 {w: Valuation F Γ} (a: w (f^2) ≤ 1): f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q: F → F} (ap: IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound δ) (fr: BoundMaxOfFnData S.finsuppStrictBound δ q)
omit [CharZero F] in
include fr in
theorem w199858 (a: f ∈ S.finsuppStrictBound.valuationSubring): q f ∈ S.finsuppStrictBound.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem w280487 (a: f ∈ S.finsuppStrictBound.valuationSubring) (b: g ∈ S.finsuppStrictBound.valuationSubring): ∃ r ∈ S.finsuppStrictBound.valuationSubring,
    δ (f+g) = δ f+δ g+2*r ∧ submoduleInProof_2 S r^2 = submoduleInProof_2 S (q (f+g))+submoduleInProof_2 S (q f)+submoduleInProof_2 S (q g)+submoduleInProof_2 S f*submoduleInProof_2 S g := by
  obtain ⟨r, hr, e⟩ := w664444 ap (z := 1) (a.trans_eq S.finsuppStrictBound.map_one.symm) (b.trans_eq S.finsuppStrictBound.map_one.symm)
  have h := submoduleEqZero_8 ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le normBoundInProof_5 (pow_le_one' (max_le a b) 2)))
  have := w199858 fr a; have := w199858 fr b; have := w199858 fr (add_mem a b)
  rw [show (δ (f+g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW] at h
  exact ⟨r, hr, by linear_combination e, by linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev (w399479 (S := S)), mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) h⟩
theorem w318516 (a: f ∈ S.finsuppStrictBound.valuationSubring) (b: g ∈ S.finsuppStrictBound.valuationSubring): ∃ r ∈ S.finsuppStrictBound.valuationSubring,
    δ (f*g) = f*δ g+g*δ f+2*r ∧
      submoduleInProof_2 S r^2 = submoduleInProof_2 S (q (f*g))+submoduleInProof_2 S f^2*submoduleInProof_2 S (q g)+submoduleInProof_2 S g^2*submoduleInProof_2 S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.finsuppStrictBound.valuationSubring, δ (f*g) = f*δ g+g*δ f+2*r := by
    obtain ⟨r, hr, e⟩ := w683508 ap f g
    exact ⟨f*g*r, by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), by linear_combination e⟩
  have h := submoduleEqZero_8 ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le normBoundInProof_5 (pow_le_one' (mul_le_one' a b) 2)))
  have := w199858 fr a; have := w199858 fr b; have := w199858 fr (mul_mem a b)
  rw [show (δ (f*g) - f*δ g - g*δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW] at h
  exact ⟨r, hr, e, by linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev (w399479 (S := S)), mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) h⟩
theorem w476739 {s t n k: F} (a: g ∈ S.finsuppStrictBound.valuationSubring) (b: t ∈ S.finsuppStrictBound.valuationSubring)
    (c: k ∈ S.finsuppStrictBound.valuationSubring) (hs: s*s = t) (hk: 2*s*δ s = n+2*k): ∃ r ∈ S.finsuppStrictBound.valuationSubring,
    δ (g*t) = g*n+t*δ g+2*r ∧
      submoduleInProof_2 S r^2 = submoduleInProof_2 S (q (g*t))+submoduleInProof_2 S t^2*submoduleInProof_2 S (q g)+submoduleInProof_2 S g^2*submoduleInProof_2 S k^2 := by
  have hL8: s ∈ S.finsuppStrictBound.valuationSubring := w681868 (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := w318516 ap fr a b
  obtain ⟨r', hr', w694113, w033666⟩ := w318516 ap fr hL8 hL8
  rw [hs] at w694113 w033666
  refine ⟨r+g*(k+r'), by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), by linear_combination e1+g*w694113+g*hk, ?_⟩
  simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW]
  linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev (w399479 (S := S)), mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) e2+submoduleInProof_2 S g^2*w033666
variable {u θ η s k: Fin 4 → F} (h: w300491 E u θ η S.finsuppStrictBound 1) (hz: S.finsuppStrictBound (1^7*w065886 E u θ) ≤ S.finsuppStrictBound 8)
  (hs: ∀ i, s i*s i = θ i - θ 3 ∧ 2*s i*δ (s i) = η i - η 3+2*k i ∧ k i ∈ S.finsuppStrictBound.valuationSubring)
  (hH: S.finsuppStrictBound (natDegreeIdentity E δ q (v387176 u 0) (v387176 u 1)) < 1 ∧ S.finsuppStrictBound (natDegreeIdentity E δ q (v387176 u 1) (v387176 u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem v241572: (∀ i, S.finsuppStrictBound (v387176 u i) = 1) ∧ ∀ i, i ≠ 3 → S.finsuppStrictBound (w603763 E u θ i 3) ≤ S.finsuppStrictBound 2 ∧ S.finsuppStrictBound (w215611 E u i 3) = 1 ∧
    submoduleInProof_2 S (w215611 E u i 3) = submoduleInProof_2 S (θ i - θ 3) := by
  refine ⟨v715385 (by simpa using h.w507285) h.g1 h.g2 (by simp [v387176, h.ne]), fun i hi => ?_⟩
  have a: S.finsuppStrictBound (w603763 E u θ i 3) ≤ S.finsuppStrictBound 2 := v715385 (P := fun i => S.finsuppStrictBound (w603763 E u θ i 3) ≤ S.finsuppStrictBound 2) (by simpa using h.v918797)
    h.p1 h.p2 (by simp [w603763, w215611]) i
  have b := w481035 h.two (h.un i 3 hi) a
  exact ⟨a, b, (submoduleIffToR b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem w765576 {i j: Fin 4} (hi: i ≠ 3) (hj: j ≠ 3) (H: S.finsuppStrictBound (natDegreeIdentity E δ q (v387176 u i) (v387176 u j)) < 1) :
    ∃ r ∈ S.finsuppStrictBound.valuationSubring, w617383 E u θ η δ i*w215611 E u j 3 - w617383 E u θ η δ j*w215611 E u i 3 = 2*r ∧
      submoduleInProof_2 S r^2 = submoduleInProof_2 S (q (v387176 u i)*(v387176 u i)⁻¹^2)*submoduleInProof_2 S (θ j - θ 3)^2 +
        submoduleInProof_2 S (q (v387176 u j)*(v387176 u j)⁻¹^2)*submoduleInProof_2 S (θ i - θ 3)^2+submoduleInProof_2 S (θ i - θ 3)*submoduleInProof_2 S (θ j - θ 3) := by
  obtain ⟨u1, hL0⟩ := v241572 h
  have a: ∀ i, q (v387176 u i)*(v387176 u i)⁻¹^2 ∈ S.finsuppStrictBound.valuationSubring := fun i =>
    mul_mem (w199858 fr (u1 i).le) (pow_mem (w786551 (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have w747348: w215611 E u i 3 ∈ S.finsuppStrictBound.valuationSubring := (hL0 i hi).2.1.le
  have hL1: w215611 E u j 3 ∈ S.finsuppStrictBound.valuationSubring := (hL0 j hj).2.1.le
  rw [natDegreeIdentity, h.tow063846.w330596, h.tow063846.w330596, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (hL0 i hi).2.2, ← (hL0 j hj).2.2]
  generalize q (v387176 u i)*(v387176 u i)⁻¹^2 = x at *
  generalize q (v387176 u j)*(v387176 u j)⁻¹^2 = y at *
  have hL15: jjImpl E δ (v387176 u i) (v387176 u j) ∈ S.finsuppStrictBound.valuationSubring := w681868 (by
    exact (congrArg S.finsuppStrictBound (by ring)).trans_le (S.finsuppStrictBound.map_sub_le H.le
      (show x*w215611 E u j 3^2+y*w215611 E u i 3^2+w215611 E u i 3*w215611 E u j 3 ∈ S.finsuppStrictBound.valuationSubring by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))))
  have H' := submoduleEqZero_8 H
  simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW] at H'
  refine ⟨_, hL15, ?_, by linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev (w399479 (S := S)), mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) H'⟩
  have := h.tow063846.w586492 i; have := h.tow063846.w586492 j
  simp only [jjImpl, symbol, w617383, h.tow063846.w349106]
  generalize w866551 E u θ η δ / w902096 E u = ρ
  field_simp; ring
include h hz hs
theorem v867707: ∃ r ∈ S.finsuppStrictBound.valuationSubring, v387176 u 0*w829584 E u θ η δ*(w902096 E u)⁻¹ +
    w215611 E u 0 3*v387176 u 0*w617383 E u θ η δ 0+w215611 E u 1 3*v387176 u 1*w617383 E u θ η δ 1+w215611 E u 2 3*v387176 u 2*w617383 E u θ η δ 2 = 2*r ∧
    submoduleInProof_2 S r^2 = submoduleInProof_2 S (v387176 u 0)*submoduleInProof_2 S (θ 0 - θ 3)*(submoduleInProof_2 S (v387176 u 1)*submoduleInProof_2 S (θ 1 - θ 3)) +
      (submoduleInProof_2 S (v387176 u 0)*submoduleInProof_2 S (θ 0 - θ 3)+submoduleInProof_2 S (v387176 u 1)*submoduleInProof_2 S (θ 1 - θ 3))*(submoduleInProof_2 S (v387176 u 2)*submoduleInProof_2 S (θ 2 - θ 3)) +
      submoduleInProof_2 S (θ 0 - θ 3)^2*submoduleInProof_2 S (q (v387176 u 0))+submoduleInProof_2 S (θ 1 - θ 3)^2*submoduleInProof_2 S (q (v387176 u 1)) +
      submoduleInProof_2 S (θ 2 - θ 3)^2*submoduleInProof_2 S (q (v387176 u 2))+submoduleInProof_2 S (v387176 u 0)^2*submoduleInProof_2 S (k 0)^2+submoduleInProof_2 S (v387176 u 1)^2*submoduleInProof_2 S (k 1)^2 +
      submoduleInProof_2 S (v387176 u 2)^2*submoduleInProof_2 S (k 2)^2 := by
  obtain ⟨u1, hL0⟩ := v241572 h
  have w586492: v387176 u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1: v387176 u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2: v387176 u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have t0: θ 0 - θ 3 ∈ S.finsuppStrictBound.valuationSubring := (h.un 0 3 (by decide)).le
  have t1: θ 1 - θ 3 ∈ S.finsuppStrictBound.valuationSubring := (h.un 1 3 (by decide)).le
  have t2: θ 2 - θ 3 ∈ S.finsuppStrictBound.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨w575353, _, a0, w277002⟩ := w476739 ap fr w586492 t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, w747348⟩ := w476739 ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, hL1⟩ := w476739 ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨hL6, _, a3, w462446⟩ := w280487 ap fr (mul_mem w586492 t0) (mul_mem g1 t1)
  obtain ⟨hL12, _, w560602, w810668⟩ := w280487 ap fr (add_mem (mul_mem w586492 t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p: ∀ i, i ≠ 3 → S.finsuppStrictBound (v387176 u i*w603763 E u θ i 3) ≤ S.finsuppStrictBound 2 ∧ ∃ r ∈ S.finsuppStrictBound.valuationSubring, δ (v387176 u i*w603763 E u θ i 3) =
      v387176 u i*δ (w603763 E u θ i 3)+w603763 E u θ i 3*δ (v387176 u i)+4*r := fun i hi => by
    have c: S.finsuppStrictBound (v387176 u i*w603763 E u θ i 3) ≤ S.finsuppStrictBound 2 := by rw [map_mul, u1, one_mul]; exact (hL0 i hi).1
    obtain ⟨r, hr, e⟩ := w683508 ap (v387176 u i) (w603763 E u θ i 3)
    obtain ⟨r', hr', e'⟩ := w377413 c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e+2*r*e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, w895170⟩ := p 2 (by decide)
  have hL5 := S.finsuppStrictBound.map_add_le p0 p1
  have hL2 := S.finsuppStrictBound.map_add_le hL5 p2
  have w605533: S.finsuppStrictBound (v413562 E u) ≤ S.finsuppStrictBound 2 := by simpa using h.w605533
  obtain ⟨hL10, _, w915672⟩ := w664444 ap p0 p1
  obtain ⟨hL13, _, w905775⟩ := w664444 ap hL5 p2
  obtain ⟨hL9, _, w383179⟩ := w648616 ap hL2
  obtain ⟨hL7, _, hL16⟩ := w664444 ap w605533 h.p1
  obtain ⟨w550863, _, w548892⟩ := w208890 ap (S.finsuppStrictBound.map_add_le w605533 h.p1) h.p2
  rw [← h.tow063846.w061671] at w548892
  have hL11: -(v387176 u 0*w603763 E u θ 0 3+v387176 u 1*w603763 E u θ 1 3+v387176 u 2*w603763 E u θ 2 3) =
      v387176 u 0*(θ 0 - θ 3)+v387176 u 1*(θ 1 - θ 3)+v387176 u 2*(θ 2 - θ 3) := by
    simp only [w603763]; linear_combination -h.tow063846.v385814
  rw [← Valuation.map_neg, hL11] at hL2
  rw [hL11] at w383179
  rw [submoduleEqZero_8 ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (hL2.trans_lt h.two) two_ne_zero))] at w810668
  have M0: w902096 E u ≠ 0 := fun z => by simpa [z] using h.w064955 hz
  refine ⟨2*(hL9 - hL13 - hL10 - s0 - s1 - s2 - v387176 u 0*(hL7+w550863)) - (w575353+r1+r2+hL6+hL12), by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), ?_, ?_⟩
  · have e: v387176 u 0*(δ (v413562 E u)+w398810 E u θ η δ 1 3 - w398810 E u θ η δ 2 3)+v387176 u 1*w398810 E u θ η δ 1 3 +
        v387176 u 2*w398810 E u θ η δ 2 3+w215611 E u 0 3*δ (v387176 u 0)+w215611 E u 1 3*δ (v387176 u 1)+w215611 E u 2 3*δ (v387176 u 2) =
        2*(2*(hL9 - hL13 - hL10 - s0 - s1 - s2 - v387176 u 0*(hL7+w550863)) - (w575353+r1+r2+hL6+hL12)) := by
      have o: ∀ i, w215611 E u i 3 = w603763 E u θ i 3+(θ i - θ 3) := fun i => by rw [w603763]; ring
      simp only [w398810, o]
      linear_combination w383179 - w905775 - w915672 - c0 - c1 - w895170 - v387176 u 0*(hL16+w548892+h.w368920) - (a0+a1+a2+a3+w560602)
    have hL4: ∀ i, v387176 u i*w617383 E u θ η δ i = δ (v387176 u i) - w866551 E u θ η δ*(w902096 E u)⁻¹*w215611 E u i 3*v387176 u i := fun i => by
      have := h.tow063846.w586492 i
      rw [w617383]; field_simp
    have eL: w902096 E u*(v387176 u 0*(δ (v413562 E u)+w398810 E u θ η δ 1 3 - w398810 E u θ η δ 2 3)+v387176 u 1*w398810 E u θ η δ 1 3 +
        v387176 u 2*w398810 E u θ η δ 2 3) = v387176 u 0*w829584 E u θ η δ - w866551 E u θ η δ *
        (v387176 u 0*w215611 E u 0 3^2+v387176 u 1*w215611 E u 1 3^2+v387176 u 2*w215611 E u 2 3^2) := by
      rw [w829584]
      generalize δ (v413562 E u) = dg
      simp only [w866551, w902096, w059037, v413562, map_add, map_sub]
      linear_combination (w215611 E u 1 3*w398810 E u θ η δ 2 3 - w215611 E u 2 3*w398810 E u θ η δ 1 3)*h.tow063846.v073874 +
        (w398810 E u θ η δ 1 3*E (w215611 E u 2 3) - w398810 E u θ η δ 2 3*E (w215611 E u 1 3))*h.tow063846.v385814
    linear_combination e+w215611 E u 0 3*hL4 0+w215611 E u 1 3*hL4 1+w215611 E u 2 3*hL4 2 - (w902096 E u)⁻¹*eL +
      (v387176 u 0*(δ (v413562 E u)+w398810 E u θ η δ 1 3 - w398810 E u θ η δ 2 3)+v387176 u 1*w398810 E u θ η δ 1 3 +
        v387176 u 2*w398810 E u θ η δ 2 3)*mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = w838305 at *
    simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW] at w462446 w810668 ⊢
    linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev (w399479 (S := S)), mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) w277002+w747348+hL1+w462446+w810668
omit ap fr hz hs [CharZero F] in
theorem v532100: ∃ z, submoduleInProof_2 S (θ 0 - θ 3) = submoduleInProof_2 S (θ 1 - θ 3)+submoduleInProof_2 S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 ∧ submoduleInProof_2 S (v387176 u i) = 1+submoduleInProof_2 S (θ i - θ 3)*z := by
  obtain ⟨u1, hL0⟩ := v241572 h
  have two := w399479 (S := S)
  have n: ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 := fun i hi z => ((submoduleEqZero (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have w586492: v387176 u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1: v387176 u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2: v387176 u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have hL14: w215611 E u 0 3 ∈ S.finsuppStrictBound.valuationSubring := (hL0 0 (by decide)).2.1.le
  have w802905: w215611 E u 1 3 ∈ S.finsuppStrictBound.valuationSubring := h.v799560.le
  have w538570: w215611 E u 2 3 ∈ S.finsuppStrictBound.valuationSubring := h.w747348.le
  have a0 := congrArg (submoduleInProof_2 S) h.tow063846.w575353
  have a1 := congrArg (submoduleInProof_2 S) h.tow063846.v385814
  have a2 := submoduleIdentity_22 (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.w456816] at a2
  simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW] at a0 a1
  rw [(hL0 0 (by decide)).2.2, (hL0 1 (by decide)).2.2, (hL0 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, submoduleInProof_2 S (v387176 u 1) = 1+submoduleInProof_2 S (θ 1 - θ 3)*z :=
    ⟨(submoduleInProof_2 S (v387176 u 1) - 1) / submoduleInProof_2 S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2: submoduleInProof_2 S (v387176 u 2) = 1+submoduleInProof_2 S (θ 2 - θ 3)*z := mul_left_cancel₀ (n 1 (by decide)) (by
    linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) a1+submoduleInProof_2 S (v387176 u 0)*a2+(submoduleInProof_2 S (θ 1 - θ 3)+submoduleInProof_2 S (θ 2 - θ 3))*a0+submoduleInProof_2 S (θ 2 - θ 3)*hz)
  exact ⟨z, by linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) a2, fun i hi => ⟨n i hi, v715385 (P := fun i => i ≠ 3 → submoduleInProof_2 S (v387176 u i) = 1+submoduleInProof_2 S (θ i - θ 3)*z)
    (fun _ => by linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) a0+hz+e2+z*a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem w836529 {y: F} {z: ZetaCarrier S} (e0: submoduleInProof_2 S (θ 0 - θ 3) = submoduleInProof_2 S (θ 1 - θ 3)+submoduleInProof_2 S (θ 2 - θ 3))
    (hL3: ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 ∧ submoduleInProof_2 S (v387176 u i) = 1+submoduleInProof_2 S (θ i - θ 3)*z)
    (h2: 2*y ∈ S.finsuppStrictBound.valuationSubring) (hL: w829584 E u θ η δ*y ∈ S.finsuppStrictBound.valuationSubring)
    (hA: w617383 E u θ η δ 1*y ∈ S.finsuppStrictBound.valuationSubring) :
    (submoduleInProof_2 S (θ 1 - θ 3)*submoduleInProof_2 S (v387176 u 0)*submoduleInProof_2 S (w829584 E u θ η δ*y)*submoduleInProof_2 S (w902096 E u)⁻¹)^2 =
      z^2*((submoduleInProof_2 S (θ 0 - θ 3)*submoduleInProof_2 S (θ 1 - θ 3)*submoduleInProof_2 S (θ 2 - θ 3))^2 *
        (submoduleInProof_2 S (w617383 E u θ η δ 1*y)^2+submoduleInProof_2 S (2*y)^2*submoduleInProof_2 S (q (v387176 u 1)*(v387176 u 1)⁻¹^2))) +
      (submoduleInProof_2 S (2*y)*submoduleInProof_2 S (θ 1 - θ 3))^2*(submoduleInProof_2 S (θ 0 - θ 3)*submoduleInProof_2 S (θ 1 - θ 3)*submoduleInProof_2 S (θ 2 - θ 3) *
        (z+submoduleInProof_2 S (θ 1 - θ 3)*z^2)+(submoduleInProof_2 S (k 0)*submoduleInProof_2 S (v387176 u 0)+submoduleInProof_2 S (k 1)*submoduleInProof_2 S (v387176 u 1) +
          submoduleInProof_2 S (k 2)*submoduleInProof_2 S (v387176 u 2))^2) := by
  obtain ⟨u1, hL0⟩ := v241572 h
  obtain ⟨r, _, a, b⟩ := v867707 ap fr h hz hs
  obtain ⟨r1, _, a1, w747348⟩ := w765576 (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, hL1⟩ := w765576 (η := η) fr h (by decide) (by decide) hH.2
  have eq: ∀ i, submoduleInProof_2 S (q (v387176 u i)) = submoduleInProof_2 S (v387176 u i)^2*submoduleInProof_2 S (q (v387176 u i)*(v387176 u i)⁻¹^2) := fun i => by
    have := h.tow063846.w586492 i
    rw [← w000152 (u1 i).le, ← w960845 (pow_mem (u1 i).le 2) (mul_mem (w199858 fr (u1 i).le) (pow_mem (w786551 (u1 i)) 2))]
    congr 1; field_simp
  have w586492: v387176 u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1: v387176 u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2: v387176 u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have hL14: w215611 E u 0 3 ∈ S.finsuppStrictBound.valuationSubring := (hL0 0 (by decide)).2.1.le
  have w802905: w215611 E u 1 3 ∈ S.finsuppStrictBound.valuationSubring := h.v799560.le
  have w538570: w215611 E u 2 3 ∈ S.finsuppStrictBound.valuationSubring := h.w747348.le
  have hL17 := w786551 (h.w064955 hz)
  have c := congrArg (submoduleInProof_2 S) (show w215611 E u 1 3*v387176 u 0*(w829584 E u θ η δ*y)*(w902096 E u)⁻¹ =
    2*y*(w215611 E u 1 3*r - w215611 E u 0 3*v387176 u 0*r1+w215611 E u 2 3*v387176 u 2*r2) - w617383 E u θ η δ 1*y *
      (w215611 E u 0 3^2*v387176 u 0+w215611 E u 1 3^2*v387176 u 1+w215611 E u 2 3^2*v387176 u 2) by
    linear_combination y*(w215611 E u 1 3*a - w215611 E u 0 3*v387176 u 0*a1+w215611 E u 2 3*v387176 u 2*a2))
  generalize 2*y = x1, w829584 E u θ η δ*y = w838305, w617383 E u θ η δ 1*y = w862646 at *
  simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW] at c
  rw [(hL0 0 (by decide)).2.2, (hL0 1 (by decide)).2.2, (hL0 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(hL3 0 (by decide)).2, (hL3 1 (by decide)).2, (hL3 2 (by decide)).2, e0] at *
  generalize submoduleInProof_2 S (θ 1 - θ 3) = t1, submoduleInProof_2 S (θ 2 - θ 3) = t2 at *
  linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev (w399479 (S := S)), mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) submoduleInProof_2 S x1^2*(t1^2*b+((t1+t2)*(1+(t1+t2)*z))^2*w747348+(t2*(1+t2*z))^2*hL1)
end Arithmetic.FourTermFunctionFields
end
end

/- P.M43224 · TwoAdicResidueFields.MapEqOfSubLtAll -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven TwoAdicEighthPowers
variable {K F: Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E: Derivation K F F} {u θ η: Fin 4 → F} {δ: F → F}
variable (E u θ η δ) in
def w344057: List F := [1, v387176 u 0, v387176 u 1, v387176 u 2, w902096 E u, v387176 u 0*v413562 E u^7, w174216 u*w101007 E u^4, w174216 u*w065886 E u θ^4,
  w829584 E u θ η δ, w617383 E u θ η δ 1, v387176 u 0*w459300 E u θ η δ^4, v387176 u 0*w215611 E u 0 3^8, v387176 u 0*w153466 E u δ^8,
  w215611 E u 1 3*w215611 E u 0 3^2 / 56, w065886 E u θ - w215611 E u 1 3*w215611 E u 0 3^2 / 56,
  -w866551 E u θ η δ*w215611 E u 0 3^2 / 56, w459300 E u θ η δ - -w866551 E u θ η δ*w215611 E u 0 3^2 / 56,
  δ (v387176 u 0) / v387176 u 0*w215611 E u 1 3, δ (v387176 u 1) / v387176 u 1*w215611 E u 0 3, δ (v387176 u 1) / v387176 u 1,
  w866551 E u θ η δ / w902096 E u*w215611 E u 1 3, w215611 E u 1 3]
section
variable {σ: Type} [SetLike σ F] [SubringClass σ F] {O: σ}
variable (E u θ η δ O) in
structure w799124: Prop extends w063846 E u θ η where
  w544493: ∀ g ∈ O, E g ∈ O
  w396367: ∀ g ∈ O, δ g ∈ O
  g: ∀ i, i ≠ 0 → v387176 u i ∈ O ∧ (v387176 u i)⁻¹ ∈ O
  c: ∀ i, θ i ∈ O ∧ η i ∈ O
  w550863: (7: F)⁻¹ ∈ O
variable (h: w799124 E u θ η δ O)
include h
omit [CharZero F] in
theorem w799124.all: ∀ i, i ≠ 0 → w215611 E u i 3 ∈ O ∧ E (w215611 E u i 3) ∈ O ∧ w398810 E u θ η δ i 3 ∈ O ∧ δ (v387176 u i) / v387176 u i ∈ O :=
  fun i hi => by
    have a: w215611 E u i 3 ∈ O := by
      rw [← h.tow063846.w330596, subringIdentity, div_eq_mul_inv]; exact mul_mem (h.w544493 _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.w544493 _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.w396367 _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.w396367 _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem w799124.w174216: ∃ r ∈ O, w174216 u = v387176 u 0*r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [FourTermFunctionFields.w174216]; ring⟩
theorem w799124.v930430: ∃ β ∈ O, ∃ β' ∈ O, w065886 E u θ = w215611 E u 1 3*(E (w215611 E u 0 3)+w215611 E u 0 3^2 / 7)+β*w215611 E u 0 3+β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.w550863
  exact ⟨12*7⁻¹*w215611 E u 1 3*(θ 0 - θ 3) - E (w215611 E u 1 3) - w215611 E u 1 3^2, by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _),
    -(6*7⁻¹*w215611 E u 1 3*(θ 0 - θ 3)^2), by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), by simp only [w065886, w101007, w059037, w603763]; ring⟩
omit [CharZero F] in
theorem w799124.v153280: w902096 E u ∈ O ∧ w866551 E u θ η δ ∈ O ∧ ((w902096 E u)⁻¹ ∈ O → w617383 E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have: w866551 E u θ η δ ∈ O := by rw [w866551]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
  exact ⟨by rw [w902096, w059037]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), this, fun _ => by rw [w617383, div_eq_mul_inv (w866551 E u θ η δ)]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)⟩
theorem w799124.w281531 (M0: w902096 E u ≠ 0) {r r' : F} (hr: r ∈ O) (hr' : r' ∈ O) (e: δ (v413562 E u) = v413562 E u*r+r')
    (h0: δ (v387176 u 0) / v387176 u 0 ∈ O): ∃ β ∈ O, ∃ β' ∈ O,
      w459300 E u θ η δ = -w866551 E u θ η δ*(E (w215611 E u 0 3)+w215611 E u 0 3^2 / 7)+β*w215611 E u 0 3+β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.v153280
  have := h.w550863
  obtain ⟨n, hn⟩ : ∃ n, n = r*w902096 E u - (w398810 E u θ η δ 1 3*E (w215611 E u 2 3) - w398810 E u θ η δ 2 3*E (w215611 E u 1 3)) +
    w902096 E u*(δ (v387176 u 0) / v387176 u 0)*7⁻¹ := ⟨_, rfl⟩
  have: n ∈ O := by rw [hn]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
  refine ⟨n - w866551 E u θ η δ*(w215611 E u 2 3 - w215611 E u 1 3)*7⁻¹, by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), (w215611 E u 2 3 - w215611 E u 1 3)*n +
    w866551 E u θ η δ*(E (w215611 E u 1 3) - E (w215611 E u 2 3))+r' * w902096 E u, by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), ?_⟩
  have e1 := mul_div_cancel₀ (w866551 E u θ η δ) M0
  rw [w459300, w617383, w829584, e, hn]
  generalize w866551 E u θ η δ / w902096 E u = ρ at e1
  simp only [w866551, w059037, v413562, map_add, map_sub] at e1 ⊢
  linear_combination -(w215611 E u 0 3 - w215611 E u 1 3+w215611 E u 2 3)*w215611 E u 0 3 / 7*e1
theorem w799124.v456095 (h0: v387176 u 0 ∈ O ∧ (v387176 u 0)⁻¹ ∈ O): v387176 u 0*v413562 E u^7 ∈ O ∧ FourTermFunctionFields.w174216 u*w101007 E u^4 ∈ O ∧
    FourTermFunctionFields.w174216 u*w065886 E u θ^4 ∈ O ∧ w829584 E u θ η δ ∈ O ∧ (w902096 E u ≠ 0 → v387176 u 0*w459300 E u θ η δ^4 ∈ O) ∧
    v387176 u 0*w215611 E u 0 3^8 ∈ O ∧ v387176 u 0*w153466 E u δ^8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.v153280
  obtain ⟨r, _, e⟩ := h.w174216
  obtain ⟨b, _, b', _, e'⟩ := h.v930430
  have := h.w550863; have := h0.1
  have c: w215611 E u 0 3 ∈ O := by rw [← h.tow063846.w330596, subringIdentity, div_eq_mul_inv]; exact mul_mem (h.w544493 _ h0.1) h0.2
  have x: δ (v387176 u 0) / v387176 u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.w396367 _ h0.1) h0.2
  have g: v413562 E u ∈ O := by rw [v413562]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
  have := h.w544493 _ c; have := h.w544493 _ g; have dg := h.w396367 _ g
  refine ⟨by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), by rw [e, w101007, w059037]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), by rw [e, e', div_eq_mul_inv]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), by rw [w829584, w059037, w059037]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), fun M0 => ?_, by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _),
    by rw [w153466]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)⟩
  obtain ⟨b, _, b', _, e⟩ := h.w281531 M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
end
theorem v761359 {w v: Valuation F Γ} {t: F} {Y: Γ} (w573381: PlaceImpl K v) (ht: primrecSucc (v t) = 1)
    (h: w799124 E u θ η δ v.valuationSubring) (hd: ∀ g, v (δ g) ≤ v g) (hm: primrecSucc (v (v387176 u 0)) = (8: ℕ))
    (hL0: ∀ x ∈ w344057 E u θ η δ, ∀ y ∈ w344057 E u θ η δ, v y < v x → w y < w x) (hL7: v (w902096 E u) = 1) (va: v (w215611 E u 1 3) = 1)
    (hL2: v (v387176 u 0*w459300 E u θ η δ^4) = 1) (h2: w 2 < 1) (w488140: w (w902096 E u) = 1) (hL4: w (w215611 E u 1 3) = 1)
    (hY: w 2 ≤ Y) (hz: w (v387176 u 0*w065886 E u θ^4) ≤ w 2^12) (hA: w (w617383 E u θ η δ 1) ≤ Y)
    (hL5: w (v387176 u 0*w153466 E u δ^8) < w 2^8): w (v387176 u 0*w459300 E u θ η δ^4) < Y^4 := by
  have w586492 := h.tow063846.w586492 0
  have M0: w902096 E u ≠ 0 := fun z => by simpa [z] using hL7
  have x0: δ (v387176 u 0) / v387176 u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 w586492))]; exact hd _
  obtain ⟨r, hr, e⟩ := w377413 (hd (v413562 E u))
  obtain ⟨b, w747348, b', w583709, e1⟩ := h.w281531 M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', hL8, e2⟩ := h.v930430
  have l1 := (lead w573381 ht h.w544493 w586492 hm (neg_mem h.v153280.2.1) w747348 w583709 (by rwa [h.tow063846.w330596]) (by omega)).2.2 rfl (Or.inr hL2)
  have l2Impl := (lead (X := w065886 E u θ) w573381 ht h.w544493 w586492 hm va.le c1 hL8 (by rwa [h.tow063846.w330596]) (by omega)).2.2 rfl
  rw [h.tow063846.w330596] at l1 l2Impl
  replace l2Impl := l2Impl (Or.inl (by
    rw [← hL2, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have hL9 := w.map_eq_of_sub_lt (hL0 _ (by simp [w344057]) _ (by simp [w344057]) l1.1)
  have w187560 := w.map_eq_of_sub_lt (hL0 _ (by simp [w344057]) _ (by simp [w344057]) l2Impl.1)
  have p2: 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have hL11: w 56 = w 2^3 := by
    rw [show (56: F) = 2^3*7 by norm_num, map_mul, map_pow,
      w481035 (x := 7) h2 w.map_one (w741303 (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz: ∀ α X, w X = w (α*w215611 E u 0 3^2 / 56) → w (v387176 u 0*X^4)*w 2^12 =
      w (v387176 u 0*w215611 E u 0 3^8)*w α^4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3*4 from rfl, pow_mul, ← hL11]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ hL9
  have s2 := (sz _ _ w187560).ge.trans (mul_le_mul' hz le_rfl)
  rw [hL4, one_pow, mul_one] at s2
  have hL3: w (-w866551 E u θ η δ) = w (w866551 E u θ η δ / w902096 E u*w215611 E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, w488140, hL4, div_one, mul_one]
  have hL10: 0 < Y^4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2^12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-w866551 E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hL10 (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have w456038: w (δ (v387176 u 1) / v387176 u 1) = w (w866551 E u θ η δ / w902096 E u*w215611 E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq hL3))
    have w475049: v (δ (v387176 u 1) / v387176 u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (hL0 _ (by simp [w344057]) _ (by simp [w344057]) (by
        rwa [map_mul, map_div₀ v (w866551 E u θ η δ), hL7, va, ← Valuation.map_neg v (w866551 E u θ η δ), l1.2.1, div_one, mul_one])).ne w456038)
    have w303567: w (w153466 E u δ) = w (δ (v387176 u 1) / v387176 u 1*w215611 E u 0 3) :=
      w.map_sub_eq_of_lt_right (hL0 _ (by simp [w344057]) _ (by simp [w344057]) (by
        rw [map_mul, map_mul, va, w475049, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, w303567, map_mul, w456038, ← hL3, mul_pow, mul_left_comm, ← map_pow w (w215611 E u 0 3), ← map_mul] at hL5
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _^(4*2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left hL5 (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]
theorem w656587 {κ: Type} [Field κ] {G: submoduleCompletion κ} {z P a b: κ} {t: Fin 3 → κ} (hz: z ∉ G.C) (ht: ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e: t 0 = t 1+t 2) (ha: a ∈ G.C) (hb: b ∈ G.C) (hP: G.H z 4 P) (h0: b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h: ∀ d, G.v d z < 1 → G.v d (P+a*((1+t 0*z)*(1+t 1*z)*(1+t 2*z))+b^2*z^2) ≤ G.v d z^4) :
    ∃ d i, G.v d (1+t i*z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have hL8 := (ht 2).1
  have z0 := submoduleCompletion.detLogNeZero hz
  have hN: G.H z 4 (P+a*((1+t 0*z)*(1+t 1*z)*(1+t 2*z))+b^2*z^2) := by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  obtain ⟨k, hk, w568829⟩ : ∃ k ∈ G.C, P+a*((1+t 0*z)*(1+t 1*z)*(1+t 2*z))+b^2*z^2 = k*z^4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key: ∀ i, k+b^2*t i^2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1+t i*z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1+t i*z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have hL6: G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1+(1+t i*z) = t i*z by linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) two, map_mul, submoduleCompletion.mvPolynomialIdentity (ht i).1 (ht i).2, one_mul] at this
    have r: ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [hL6] using c d
    obtain ⟨y, hy, w445233⟩ : ∃ y, G.H z 2 y ∧ (1+t 0*z)*(1+t 1*z)*(1+t 2*z) = (1+t i*z)*y := by
      fin_cases i
      exacts [⟨(1+t 1*z)*(1+t 2*z), by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide), mul_assoc _ _ _⟩, ⟨(1+t 0*z)*(1+t 2*z), by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide),
        show _ = (1+t 1*z)*_ by ring⟩, ⟨(1+t 0*z)*(1+t 1*z), by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide), mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a*y+b^2*z^2*(1+t i*z)) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P+(1+t i*z)*(a*y+b^2*z^2*(1+t i*z)) = (k+b^2*t i^2)*z^4 by
      linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) w568829+a*w445233, map_mul, map_pow, hL6, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (submoduleCompletion.mvPolynomialIdentity (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have hL1: b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b*t 0)^2 = 0 by
    rw [e]; linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) key 1+key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c hL1
  have := key 0
  rw [hL1] at this w568829
  rw [a0] at w568829
  exact P0 (by linear_combination w568829+z^4*this)
end Arithmetic.FourTermFunctionFields
end
end

/- P.M34988 · TwoAdicResidueFields.ValuationSubringK -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven TwoAdicEighthPowers
variable {K F: Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E: Derivation K F F} {S: DualNumberInProof 2 K F D}
  {u θ η: Fin 4 → F} {q: S.Dir → F → F}
variable (E S u θ η q) in
structure w613122: Prop where
  pt: w300491 E u θ η S.finsuppStrictBound 1
  hz: S.finsuppStrictBound (1^7*w065886 E u θ) ≤ S.finsuppStrictBound 8
  fr: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)
  hs: ∃ (s: Fin 4 → F) (k: Fin 4 → K), ∀ d i, s i*s i = θ i - θ 3 ∧
    2*s i*S.δ d (s i) = η i - η 3+2*(algebraMap K F) (k i) ∧ (algebraMap K F) (k i) ∈ S.finsuppStrictBound.valuationSubring
  hH: ∀ d, S.finsuppStrictBound (natDegreeIdentity E (S.δ d) (q d) (v387176 u 0) (v387176 u 1)) < 1 ∧ S.finsuppStrictBound (natDegreeIdentity E (S.δ d) (q d) (v387176 u 1) (v387176 u 2)) < 1
  w130284: ∀ i, ∃ c, θ i - θ 3 = (algebraMap K F) c
  mv: ∃ i j, ∀ c, ¬ S.finsuppStrictBound (u j / u i - (algebraMap K F) c) < 1
omit [CharZero F] in
theorem w772333 {x: F} (h: S.finsuppStrictBound x = 1): submoduleInProof_2 S x⁻¹*submoduleInProof_2 S x = 1 := by
  rw [← submoduleIdentity_6 (w786551 h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, submoduleEqW]
omit [CharZero F] in
theorem w486191 (hu: ∀ i, u i ≠ 0): ∀ m, v387176 u 0*v387176 u 1*v387176 u 2 =
    v387176 (v324100 m u) 0*v387176 (v324100 m u) 1*v387176 (v324100 m u) 2*v387176 u (v324100 m id 3)^4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine v715385 ?_ ?_ ?_ ?_ <;> simp only [v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v387176, id] <;> field_simp
namespace w613122
variable (h: w613122 E S u θ η q)
include h
omit [CharZero F] in
theorem w225942 (i: Fin 4) (hi: i ≠ 3): submoduleInProof_2 S (θ i - θ 3) ∈ coeffEqSupport S := by
  obtain ⟨c, e⟩ := h.w130284 i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem w731638: submoduleInProof_2 S (v387176 u 3) = 1 := by
  rw [v387176, neg_div, div_self (h.pt.ne 3), ← zero_sub, w016643 (zero_mem _) (one_mem _), w832098, submoduleEqW]
  linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev (w399479 (S := S)), mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) (w399479 (S := S))
omit [CharZero F] in
theorem w977481 {z: ZetaCarrier S} (hL0: ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 ∧ submoduleInProof_2 S (v387176 u i) = 1+submoduleInProof_2 S (θ i - θ 3)*z) :
    z ∉ coeffEqSupport S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (v241572 h.pt).1
  have c: ∀ i, submoduleInProof_2 S (v387176 u i) ∈ coeffEqSupport S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.w731638]; exact one_mem _
    · rw [(hL0 i hi).2]; exact add_mem (one_mem _) (mul_mem (h.w225942 i hi) hz)
  obtain ⟨k, w456038, w475049⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (w772333 (u1 i)), ← submoduleIdentity_6 (u1 j).le (w786551 (u1 i))] at w475049
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = v387176 u j*(v387176 u i)⁻¹ by simp only [v387176]; field_simp]
  exact (submoduleIffToR (eNNRealBound_2 (u1 j).le (w786551 (u1 i))) w456038).1 w475049.symm
theorem w141433 {Y: Γ} (d: S.Dir) (h2: S.finsuppStrictBound 2 ≤ Y) (hL: S.finsuppStrictBound (w829584 E u θ η (S.δ d)) ≤ Y) :
    S.finsuppStrictBound (w617383 E u θ η (S.δ d) 1) ≤ Y ∧ S.finsuppStrictBound (w459300 E u θ η (S.δ d) - w829584 E u θ η (S.δ d)) < Y := by
  have a: S.finsuppStrictBound (w617383 E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n: w617383 E u θ η (S.δ d) 1 ≠ 0 := S.finsuppStrictBound.ne_zero_iff.1 p.ne'
    have hL3: ∀ {x}, S.finsuppStrictBound x ≤ Y → S.finsuppStrictBound (x*(w617383 E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, hL0⟩ := v532100 h.pt
    have := w836529 (k := fun i => (algebraMap K F) (k i)) (w963354 S d) (w401177 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 hL0 (hL3 h2).le
      (hL3 hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [submoduleEqZero_8 (hL3 h2), submoduleEqZero_8 (hL3 hL), mul_inv_cancel₀ n, submoduleEqW] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c: z = 0 => h.w977481 hL0 (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (hL0 0 (by decide)).1
      (hL0 1 (by decide)).1) (hL0 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := w765576 (η := η) (w401177 S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.finsuppStrictBound.map_add_le ((w741303 hr e).trans h2) ((w741303 ((v241572 h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.v799560, mul_one] at b
  obtain ⟨g, hg, eg⟩ := w377413 h.pt.w605533
  refine ⟨a, (w741303 (y := 2*w617383 E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.w064955 h.hz).le hg) h.pt.w550863)
    (by rw [w459300]; linear_combination w902096 E u*w617383 E u θ η (S.δ d) 0 / 7*eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.finsuppStrictBound.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem jjImpl (d: S.Dir): S.w d (w153466 E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, hL1⟩ := v241572 h.pt
  have a: ∀ i, i ≠ 3 → S.w d (q d (v387176 u i) / v387176 u i^2) ≤ 1 ∧ w215611 E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.w130284 i
    refine ⟨?_, (w305471 S d (((hL1 i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.tow063846.w586492 i))) 2)]
      exact (h.fr d).bound _
    · rw [e, w044847, ← e]; exact (h.pt.un i 3 hi).le
  have H := w871275 S d normRightCongrRight (h.hH d).1
  rw [natDegreeIdentity, h.pt.tow063846.w330596, h.pt.tow063846.w330596] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, w560602⟩ := a 1 (by decide)
  have := h.pt.tow063846.w586492 0; have := h.pt.tow063846.w586492 1
  refine w741303 (r := LevelSeven.jjImpl E (S.δ d) (v387176 u 0) (v387176 u 1)) (w681868 ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem w560602 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 w560602))))) ?_
  simp only [w153466, LevelSeven.jjImpl, symbol, h.pt.tow063846.w349106]
  field_simp
theorem exit (cm: PrimrecSuccBaseCondition S ∅) {y: K} {L: F} (h2: 2*(algebraMap K F) y ∈ S.finsuppStrictBound.valuationSubring) (hL: L ∈ S.finsuppStrictBound.valuationSubring)
    (h0: S.finsuppStrictBound (2*(algebraMap K F) y) = 1 ∨ S.finsuppStrictBound L = 1) (hl: ∀ d, S.finsuppStrictBound (w829584 E u θ η (S.δ d)*(algebraMap K F) y - L) < 1)
    (hA: ∀ d, (∀ i, S.w d (v387176 u i) = 1) → S.w d L ≤ 1 ∧ S.w d (w617383 E u θ η (S.δ d) 1*(algebraMap K F) y) ≤ 1)
    (hP: ∀ d, ∃ j, S.w d (v387176 u 0*v387176 u 1*v387176 u 2*L^4) ≤ S.w d (v387176 u j)^4) :
    ∃ d i, S.w d (v387176 u i) < 1 ∧ (∀ j, S.w d (v387176 u j) ≤ 1) ∧ 1 ≤ S.w d (v387176 u 0*v387176 u 1*v387176 u 2*L^4) := by
  obtain ⟨u1, hL1⟩ := v241572 h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, hL0⟩ := v532100 h.pt
  have two := w399479 (S := S)
  have w586492: v387176 u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1: v387176 u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2: v387176 u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have hL6: v387176 u 0*v387176 u 1*v387176 u 2*L^4 ∈ S.finsuppStrictBound.valuationSubring := by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
  have hL8: ∀ d i, val d (submoduleInProof_2 S (v387176 u i)) = S.w d (v387176 u i) := fun d i => morGtIdentity_2 d (u1 i)
  have c0: submoduleInProof_2 S (θ 0 - θ 3) ∈ (tosubmoduleCompletion cm).C := h.w225942 0 (by decide)
  have c1: submoduleInProof_2 S (θ 1 - θ 3) ∈ (tosubmoduleCompletion cm).C := h.w225942 1 (by decide)
  have hL2: submoduleInProof_2 S (θ 2 - θ 3) ∈ (tosubmoduleCompletion cm).C := h.w225942 2 (by decide)
  have hL4: submoduleInProof_2 S (2*(algebraMap K F) y) ∈ (tosubmoduleCompletion cm).C := ⟨2*y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have w292559: ∀ i, submoduleInProof_2 S ((algebraMap K F) (k i)) ∈ (tosubmoduleCompletion cm).C := fun i => by
    by_cases c: S.finsuppStrictBound ((algebraMap K F) (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [submoduleInProof_2, dif_neg c]; exact zero_mem _]
  have hL10: ∀ d j, S.w d (v387176 u j) ≤ max 1 (val d z) := fun d j => by
    rw [← hL8]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.w731638, map_one]; exact le_max_left _ _
    · have c: submoduleInProof_2 S (θ j - θ 3) ∈ (tosubmoduleCompletion cm).C := h.w225942 j hj
      rw [(hL0 j hj).2, ← pow_one (max _ _)]
      exact (show (tosubmoduleCompletion cm).H z 1 (1+submoduleInProof_2 S (θ j - θ 3)*z) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) d
  have w717726: submoduleInProof_2 S (w902096 E u)⁻¹*(submoduleInProof_2 S (θ 0 - θ 3)*submoduleInProof_2 S (θ 1 - θ 3)*submoduleInProof_2 S (θ 2 - θ 3)) = 1 := by
    have w802905: w215611 E u 1 3 ∈ S.finsuppStrictBound.valuationSubring := h.pt.v799560.le
    have w538570: w215611 E u 2 3 ∈ S.finsuppStrictBound.valuationSubring := h.pt.w747348.le
    have hL20: w902096 E u ∈ S.finsuppStrictBound.valuationSubring := (h.pt.w064955 h.hz).le
    have a := submoduleEqZero_8 ((h.pt.w229605 h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) only [w609534, w016643, w960845, w000152, w139402, w832098, submoduleEqW] at a
    rw [(hL1 1 (by decide)).2.2, (hL1 2 (by decide)).2.2] at a
    rw [e0]
    linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) w772333 (h.pt.w064955 h.hz)+submoduleInProof_2 S (w902096 E u)⁻¹*a
  have hL11 := right_ne_zero_of_mul (w717726.trans_ne one_ne_zero)
  have three: ∀ {P: Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, w747348, w583709⟩ := w656587 (G := tosubmoduleCompletion cm) (P := submoduleInProof_2 S (v387176 u 0*v387176 u 1*v387176 u 2*L^4))
    (t := ![submoduleInProof_2 S (θ 0 - θ 3), submoduleInProof_2 S (θ 1 - θ 3), submoduleInProof_2 S (θ 2 - θ 3)]) (h.w977481 hL0)
    (three ⟨c0, (hL0 0 (by decide)).1⟩ ⟨c1, (hL0 1 (by decide)).1⟩ ⟨hL2, (hL0 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem hL4 (mul_mem (mul_mem c0 c1) hL2)) (add_mem (add_mem (w292559 0) (w292559 1)) (w292559 2))) 4)
    (mul_mem (pow_mem hL4 2) (pow_mem (mul_mem (mul_mem c0 c1) hL2) 3))
    (fun (d: S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((morGtBound_2 d hL6).trans hj).trans (pow_le_pow_left' (hL10 d j) 4))
    (by
      by_cases c: submoduleInProof_2 S (2*(algebraMap K F) y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((submoduleEqZero hL6).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((submoduleEqZero h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 hL11)))
    (fun (d: S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have w456038: ∀ {x}, x ∈ (tosubmoduleCompletion cm).C → x ∈ (val d).valuationSubring := fun c => (tosubmoduleCompletion cm).const d _ c
      have un: ∀ i, S.w d (v387176 u i) = 1 := fun i => by
        rw [← hL8]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.w731638, map_one]
        · rw [(hL0 i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (w456038 (h.w225942 i hi))
      have w475049: ∀ {x}, S.w d x ≤ 1 → submoduleInProof_2 S x ∈ (val d).valuationSubring := fun c => (morGtBound_2 d (w692547 S d normRightCongrRight c)).trans c
      have hL5 := S.finsuppStrictBound.map_add_le (hl d).le hL
      rw [sub_add_cancel] at hL5
      have sc := w836529 (k := fun i => (algebraMap K F) (k i)) (w963354 S d) (w401177 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 hL0 h2 hL5
        (w692547 S d normRightCongrRight (hA d un).2)
      rw [(submoduleIffToR hL5 hL).2 (hl d)] at sc
      have m1 := w475049 (hA d un).1
      have w066881 := w475049 (hA d un).2
      have hL19 := w475049 (x := q d (v387176 u 1)*(v387176 u 1)⁻¹^2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (w786551 (un 1)) 2))
      have hL12 := w456038 c1; have hL17 := w456038 hL2; have hL13 := w456038 hL4
      have hL15 := w456038 (w292559 0); have hL18 := w456038 (w292559 1); have hL14 := w456038 (w292559 2)
      have hL22: z ∈ (val d).valuationSubring := hd'.le
      have n1 := (hL0 1 (by decide)).1
      show val d _ ≤ val d z^4
      rw [← map_pow, w960845 (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)), w960845 (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) g2, w960845 w586492 g1, w000152 hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(hL0 0 (by decide)).2, (hL0 1 (by decide)).2, (hL0 2 (by decide)).2] at sc ⊢
      rw [e0] at sc w717726 ⊢
      generalize submoduleInProof_2 S (θ 1 - θ 3) = t1, submoduleInProof_2 S (θ 2 - θ 3) = t2, submoduleInProof_2 S L = l, submoduleInProof_2 S (2*(algebraMap K F) y) = e, submoduleInProof_2 S ((algebraMap K F) (k 0)) = hL7,
        submoduleInProof_2 S ((algebraMap K F) (k 1)) = k1', submoduleInProof_2 S ((algebraMap K F) (k 2)) = w119288, submoduleInProof_2 S (w617383 E u θ η (S.δ d) 1*(algebraMap K F) y) = x,
        submoduleInProof_2 S (q d (v387176 u 1)*(v387176 u 1)⁻¹^2) = n, submoduleInProof_2 S (w902096 E u)⁻¹ = m at sc w717726 m1 w066881 hL19 hL12 hL17 hL13 hL15 hL18 hL14 n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1+t2)*t1*t2)^2*(((t1+t2)*t2)^2*(x^2+e^2*n) +
        e^2*((t1+t2)*t1*t2*t1+(hL7*(t1+t2)+k1' * t1+w119288*t2)^2)) := ⟨_, rfl⟩
      have hL21: X ∈ (val d).valuationSubring := by rw [hX]; (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
      have s1: ((1+(t1+t2)*z)*l)^2 = z^2*X+e^2*((t1+t2)*t1*t2)^3*z +
          (e*((t1+t2)*t1*t2)*(hL7+k1' + w119288))^2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) ((t1+t2)*t1*t2)^2*sc+(t1*z)^2*hX +
          (t1*(1+(t1+t2)*z)*l)^2*(m*((t1+t2)*t1*t2)+1)*w717726)
      have hL16: e^2*((t1+t2)*t1*t2)^3 ∈ (val d).valuationSubring := by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
      generalize e^2*((t1+t2)*t1*t2)^3 = b, e*((t1+t2)*t1*t2)*(hL7+k1' + w119288) = a at s1 hL16 ⊢
      exact w741303 (r := (1+(t1+t2)*z)*(1+t1*z)*(1+t2*z)*(X^2+(t1+t2)^4*l^4) +
        b^2*(t1^2+t1*t2+t2^2+(t1+t2)*t1*t2*z)) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) (by
        linear_combination (norm := (ring_nf <;> simp (disch := decide) only [Arithmetic.TwoAdicEighthPowers.ev two, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) (1+(t1+t2)*z)*(1+t1*z)*(1+t2*z) *
          (((1+(t1+t2)*z)*l)^2+z^2*X+b*z+a^2)*s1))
  change S.Dir at d
  obtain ⟨j, hj, w462446⟩ : ∃ j, j ≠ 3 ∧ val d (1+submoduleInProof_2 S (θ j - θ 3)*z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, w747348⟩, ⟨1, by decide, w747348⟩, ⟨2, by decide, w747348⟩]
  have hL9 := (val d).map_sub_le w462446.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (submoduleInProof_2 S (θ j - θ 3)) = 1 from
    submoduleCompletion.mvPolynomialIdentity (G := tosubmoduleCompletion cm) (h.w225942 j hj) (hL0 j hj).1 d, one_mul] at hL9
  rw [← (hL0 j hj).2, hL8] at w462446
  exact ⟨d, j, w462446, fun j => (hL10 d j).trans (max_le le_rfl hL9), w583709.ge.trans (morGtBound_2 d hL6)⟩
end w613122
end Arithmetic.FourTermFunctionFields
end
end

/- P.M40208 · TwoAdicResidueFields.StatementEqProofType -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D E: Derivation K F F} {u θ η: Fin 4 → F}
  {B: Set F} {T: (F → F) → (F → F) → Set F} {C: ValuationEvalCondition D B T} {m: Fin 4} {w v: Valuation F Γ}
def v364617 (u: Fin 4 → F) (m: Fin 4) (w: Valuation F Γ): Prop := ∀ i, i ≠ m → w (u i) = maxCoordinateValuation w u
def w943200 (u: Fin 4 → F) (m: Fin 4) (w: Valuation F Γ): Prop := w (u m) < maxCoordinateValuation w u
def w265173 (u: Fin 4 → F) (w: Valuation F Γ): Prop := ∀ i, w (u i) = maxCoordinateValuation w u
theorem w046069 (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4): w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w806379 (w: Valuation F Γ) (u: Fin 4 → F): w265173 u w ∨ ∃ m, w943200 u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (w046069 w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem w265173.v014755 (h: w265173 u w) (m: Fin 4): v364617 u m w := fun i _ => h i
theorem w893465 (w: Valuation F Γ) {x: F} (h: x ≠ 0): 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem w216423 {i: Fin 4} (h: i ≠ 0): v324100 m id i ≠ m := fun z => w950455 m i 0 h (z.trans (w262950 m).symm)
theorem v364617.v387176 (h: v364617 u m w) (i: Fin 4): w (v387176 (v324100 m u) i) = w (u (v324100 m id i)) / maxCoordinateValuation w u := by
  rw [FourTermFunctionFields.v387176, map_div₀, Valuation.map_neg, w875444 u m i, w875444 u m 3, h _ (w216423 (i := 3) (by decide))]
theorem w678566 (hu: ∀ i, u i ≠ 0) (w: Valuation F Γ): 0 < maxCoordinateValuation w u := (w893465 w (hu 0)).trans_le (w046069 w u 0)
theorem v364617.v321794 (h: v364617 u m w) (hu: ∀ i, u i ≠ 0) {i: Fin 4} (hi: i ≠ 0): w (FourTermFunctionFields.v387176 (v324100 m u) i) = 1 := by
  rw [h.v387176, h _ (w216423 hi), div_self (w678566 hu w).ne']
theorem v364617.w586492 (h: v364617 u m w) (hu: ∀ i, u i ≠ 0) :
    w (FourTermFunctionFields.v387176 (v324100 m u) 0) ≤ 1 ∧ (w (FourTermFunctionFields.v387176 (v324100 m u) 0) < 1 ↔ w943200 u m w) := by
  rw [h.v387176, w262950, div_le_one₀ (w678566 hu w), div_lt_one₀ (w678566 hu w)]
  exact ⟨w046069 _ _ _, Iff.rfl⟩
theorem w265173.w586492 (h: w265173 u w) (hu: ∀ i, u i ≠ 0) (m: Fin 4): w (v387176 (v324100 m u) 0) = 1 :=
  le_antisymm ((h.v014755 m).w586492 hu).1 (le_of_not_gt fun z => (((h.v014755 m).w586492 hu).2.1 z).ne (h m))
theorem w729922 (m i j: Fin 4): w603763 E (v324100 m u) (v324100 m θ) i j = w603763 E u θ (v324100 m id i) (v324100 m id j) := by
  rw [w603763, w603763, w215611, w215611, w875444 u m i, w875444 u m j, w875444 θ m i, w875444 θ m j]
theorem w836759 (S: DualNumberInProof 2 K F D) (d: S.Dir) {i: Fin 4} (h: S.w d (u i) = maxCoordinateValuation (S.w d) u): S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u :=
  w312799.2 fun j => DualNumberInProof.w758913 S d (w312799.1 h j)
theorem v364617.up {S: DualNumberInProof 2 K F D} {d: S.Dir} (h: v364617 u m (S.w d)): v364617 u m S.finsuppStrictBound := fun i hi => w836759 S d (h i hi)
theorem w943200.w807418 {S: DualNumberInProof 2 K F D} (h: w943200 u m S.finsuppStrictBound) (d: S.Dir): w943200 u m (S.w d) :=
  (w046069 _ _ _).lt_of_ne fun z => h.ne (w836759 S d z)
theorem w978236 (S: DualNumberInProof 2 K F D) (d: S.Dir) {g: F} {Y: Γ} (hY: primrecSucc Y = 0) (h: ∀ d, S.w d g < Y): S.finsuppStrictBound g < Y :=
  (w692547 S d hY (h d).le).lt_of_ne fun z => by
    have n: g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((v387518 S d (w937391 S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, multiplicativeIff (by simpa) (by simpa), S.size, S.hPrimrecSuccEqZero] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem statement_eq_proof_type {f: F} {Y: Γ} (h: Y < w f): w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem w008118 (hu: ∀ i, u i ≠ 0) (h: ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j: Fin 4}
    (hj: w (u j) = maxCoordinateValuation w u): v (u j) = maxCoordinateValuation v u := w312799.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (w893465 w (hu j))]; exact w312799.1 hj i)
  rwa [map_div₀, div_le_one₀ (w893465 v (hu j))] at this
variable (C u) in
structure w102596: Prop where
  ne: ∀ i, u i ≠ 0
  w022064: ∀ e i j, u i / u j ∈ w193074 C e
  w597550: ∀ e m, w943200 u m (W C e) → v364617 u m (W C e)
  mv: ∃ e: w927134 C, MatrixAlgCondition u (C.S e.1)
namespace w102596
variable (h: w102596 u C)
include h
theorem v680926 (x: C.V): Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.w946033 (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem v482476 {x: C.V} (a: MatrixAlgCondition u (C.S x)): w265173 u (C.S x).finsuppStrictBound := (w806379 _ _).resolve_right fun ⟨m, b⟩ =>
  w721188 h.ne _ (fun d => h.w597550 ⟨x, d⟩ m (b.w807418 d) _ (w216423 (i := 1) (by decide))) a
theorem top {e e' : w927134 C} (he: C.Edge e e') {i: Fin 4} (a: W C e (u i) = maxCoordinateValuation (W C e) u) :
    W C e' (u i) = maxCoordinateValuation (W C e') u := w312799.2 fun j => (w541793 C he (h.ne i) (h.w022064 e j i)).1 (w312799.1 a j)
theorem w310522 {x: C.V} (nb: ¬ MatrixAlgCondition u (C.S x)) {d: (C.S x).Dir} (a: w943200 u m ((C.S x).w d)): w943200 u m (C.S x).finsuppStrictBound :=
  (w046069 _ _ _).lt_of_ne fun z => a.ne (w612662 h.ne _ nb z d)
theorem w258930 (m: Fin 4): w166840 C (fun x => MatrixAlgCondition u (C.S x)) fun e => w943200 u m (W C e) :=
  ⟨fun _ _ he a => (w046069 _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.w310522 nb a).w807418 d', h.mv⟩
theorem w015892: w166840 C (fun x => MatrixAlgCondition u (C.S x)) fun e => w265173 u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => w612662 h.ne _ nb (w836759 _ d (a i)) d', h.mv⟩
theorem w145165 {e: w927134 C} {m' : Fin 4} (a: w943200 u m (W C e)) (b: w943200 u m' (W C e)): m' = m :=
  by_contra fun z => b.ne (h.w597550 e m a m' z)
omit h in
theorem w055606 {x: C.V} (a: v364617 u m (C.S x).finsuppStrictBound): w265173 u (C.S x).finsuppStrictBound ∨ w943200 u m (C.S x).finsuppStrictBound :=
  (w806379 _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z): k = m) ▸ b
theorem w189907 (f: Fin 4 → F) (g: F) {Y: Γ} (hL1: Y ≠ 0) (hY: primrecSucc Y = 0) (hT: ∀ e m, f m ∈ w193074 C e ∧ g ∈ w193074 C e)
    (hC: ∀ x m, w265173 u (C.S x).finsuppStrictBound → Y < (C.S x).finsuppStrictBound (f m) ∨ Y < (C.S x).finsuppStrictBound g → (C.S x).finsuppStrictBound (f m - g) < (C.S x).finsuppStrictBound g)
    (hS: ∀ e m, w943200 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f m)))
    (hU: ∀ e, w265173 u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e g)) :
    ((∀ e m, w943200 u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, v364617 u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (f m) ≤ Y) ∨
      ∀ e m, w943200 u m (W C e) → f m ≠ 0 ∧ primrecSucc (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p: w927134 C → F, (∀ e m, w943200 u m (W C e) → p e = f m) ∧ ∀ e, w265173 u (W C e) → p e = g :=
    ⟨fun e => if a: ∃ m, w943200 u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.w145165 a (Exists.choose_spec (⟨m, a⟩ : ∃ m, w943200 u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key: ∀ e: w927134 C, w265173 u (C.S e.1).finsuppStrictBound → Y < (C.S e.1).finsuppStrictBound (p e) ∨ Y < (C.S e.1).finsuppStrictBound g →
      (C.S e.1).finsuppStrictBound (p e - g) < (C.S e.1).finsuppStrictBound g := fun e a b => by
    rcases w806379 (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact statement_eq_proof_type (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (w416507 C p hL1 hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases w806379 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases w806379 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.w015892.edge _ _ he c)).trans (p2 e c).symm, (p1 e' m ((h.w258930 m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases w806379 (C.S x).finsuppStrictBound u with c | ⟨m, c⟩
    · have w456038 := key ⟨x, d⟩ c (Or.inl a)
      have w475049 := (C.S x).finsuppStrictBound.map_eq_of_sub_lt w456038
      have := (C.S x).finsuppStrictBound.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq w475049))) w456038
      rwa [sub_sub_sub_cancel_right, ← w475049] at this
    · rw [p1 ⟨x, d'⟩ m (c.w807418 d'), ← p1 ⟨x, d⟩ m (c.w807418 d)]; exact statement_eq_proof_type a
  · rcases w806379 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.v680926 x
    have hL0 := w692547 _ d hY (a ⟨x, d⟩)
    rcases w055606 b with c | c
    · refine le_of_not_gt fun z => ?_
      have w456038 := z.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact hL0.not_gt (w456038.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr w456038))).symm)
    · exact p1 ⟨x, d⟩ m (c.w807418 d) ▸ hL0
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end w102596
end Arithmetic.FourTermFunctionFields
end
end
