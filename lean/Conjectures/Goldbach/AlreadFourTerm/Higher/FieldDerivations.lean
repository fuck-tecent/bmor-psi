import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M77983 -/
section
namespace Arithmetic.V.w850248

section Defs
variable {K : Type} [Field K] [CharZero K]

def v901424 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def w186033 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def w965591 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def w101243 (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K) (T : ι → K) : Prop :=
  (∀ i, w186033 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
end Defs

def w248227 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) [DecidableEq ι]
  (T : ι → K), IsTranscendenceBasis κ T → ∃ D : ι → Derivation ℚ K K, w101243 κ D T

def w469660 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (L : Type) [Field L] [CharZero L]
  [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T → ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) →
  (∀ i, d (T i) = 0) → d = 0

def w761527 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → d q = 0 → ∀ x : K, v (d x / x) ≤ 1

def w068381 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T ∧ (∀ a ∈ A, IsIntegral (Algebra.adjoin κ (Set.range T)) a) ∧
    ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ

def w657585 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T → ∀ ρ : K,
  ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧ (∀ b ∈ B, v b ≤ 1) ∧
    ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

def w791401 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) ∧ ρ ∉ O ∧
    ∀ δ, v901424 κ δ → ∃ E, w186033 κ E ∧ ∀ x : K, (δ - E) x / x ∈ O

def w044463 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K),
  (∀ a, v901424 κ (δ a)) → (∀ E, w186033 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), w965591 D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      w965591 D (ξ ∘ B) / w965591 D (ξ ∘ B₀)))
    (w965591 (Sum.elim δ D) ξ / w965591 D (ξ ∘ B₀))

def w608567 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K), w965591 (Sum.elim δ D) ξ ≠ 0 →
  ∃ B₀ : Fin s → Fin c ⊕ Fin s, w965591 D (ξ ∘ B₀) ≠ 0

def v910554 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (evalEqPoly : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → w101243 κ D (ι ∘ T) →
  ∃ (c : ℕ) (e : Fin c ⊕ Fin s ≃ Fin n) (δ : Fin c → Derivation ℚ K K) (ψ : K), ψ ≠ 0 ∧ (∀ a, v901424 κ (δ a)) ∧
    ∀ u : Fin n → K₀, w965591 (Sum.elim δ D) (ι ∘ u ∘ e) = ψ * ι (w965591 evalEqPoly u)

def w644346 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) (y : ι → K) (ρ : K),
  IsIntegral (Algebra.adjoin κ (Set.range y)) ρ →
  ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A) (hρ : ρ ∈ A)
    (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
    (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) →
    w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m)

def w877112 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → (⊤ : IntermediateField κ K).FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (evalEqPoly : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → w101243 κ D (ι ∘ T) → ∀ (β : Type) [Finite β] (u : β → Fin n → K₀),
  ∃ (ψ : K) (S G : Finset K) (N : ℕ), ψ ≠ 0 ∧ (∀ c ∈ S, c ∈ κ) ∧ S ⊆ G ∧
    ∀ A : Subring K, (∀ g ∈ G, g ∈ A) → ∀ (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → ∀ a, w965591 evalEqPoly (u a) ≠ 0 → ∃ (B : Fin s → Fin n) (x y : A),
        (x : K) = ψ * ι (w965591 evalEqPoly (u a)) ∧ (y : K) = w965591 D (ι ∘ u a ∘ B) ∧ φ y ≠ 0 ∧
        w (φ x) ≤ N * m * w (φ y) ∧ (IsNonarchimedean w → w (φ x) ≤ m * w (φ y))

def w736405 : Prop := w248227 → w761527 → w068381 → w657585 → w791401

def w546616 : Prop := w791401 → w044463

def w703455 : Prop := w248227 → w469660 → v910554

def w713589 : Prop := w469660 → w044463 → w608567 → v910554 → w644346 → w877112

theorem w786089 (dual : w248227) (ext : w469660) (loc : w761527) (norm : w068381)
    (pole : w657585) (minor : w608567) (root : w644346) (place : w736405) (w314268 : w546616)
    (contraction : w703455) (frames : w713589) : w877112 :=
  frames ext (w314268 (place dual loc norm pole)) minor (contraction dual ext) root

end Arithmetic.V.w850248
end

/- P.M09180 -/
section
namespace Arithmetic.V.w850248

namespace v791290

section Field

variable {A : Type} [Field A] [CharZero A]

theorem w440215 {β : Type} (y : β → A) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ A) y ↔ AlgebraicIndependent ℚ y :=
  ⟨fun h => h.restrictScalars (K := (⊥ : IntermediateField ℚ A)) (algebraMap ℚ _).injective,
    fun h => h.extendScalars _⟩

theorem w831726 {β : Type} (y : β → A) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ A) y ↔ IsTranscendenceBasis ℚ y := by
  unfold IsTranscendenceBasis
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(w440215 y).1 h1, fun s hs hsub =>
      h2 s ((w440215 (fun x : s => (x : A))).2 hs) hsub⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(w440215 y).2 h1, fun s hs hsub =>
      h2 s ((w440215 (fun x : s => (x : A))).1 hs) hsub⟩

def w021680 (x : A) : Derivation ℚ A A →ₗ[A] A where
  toFun D := D x
  map_add' _ _ := Derivation.add_apply x
  map_smul' _ _ := rfl

theorem w268920 {β : Type} (S : Finset β) (g : β → A) (D : β → Derivation ℚ A A) (x : A) :
    (∑ i ∈ S, g i • D i) x = ∑ i ∈ S, g i * D i x := by
  change w021680 x _ = _
  rw [map_sum]
  simp [w021680]

end Field

theorem w524116 (ext : w469660) {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (ι : K₀ →+* K) {β : Type} [Fintype β] [DecidableEq β] (t : β → K₀)
    (ht : IsTranscendenceBasis (⊥ : IntermediateField ℚ K₀) t) (d : β → Derivation ℚ K₀ K₀)
    (hd : w101243 ⊥ d t) (E : Derivation ℚ K K) (x : K₀) :
    E (ι x) = ∑ l, E (ι (t l)) * ι (d l x) := by
  letI : Algebra K₀ K := ι.toAlgebra
  let f : K₀ →ₗ[ℚ] K := E.toLinearMap.comp ι.toRatAlgHom.toLinearMap -
    ∑ l, E (ι (t l)) • ι.toRatAlgHom.toLinearMap.comp (d l).toLinearMap
  have hf : ∀ y, f y = E (ι y) - ∑ l, E (ι (t l)) * ι (d l y) := fun y => by simp [f]
  let F : Derivation ℚ K₀ K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul, Derivation.leibniz]
    have hs : ∑ l, E (ι (t l)) * ι (d l (a * b)) =
        ι a * ∑ l, E (ι (t l)) * ι (d l b) + ι b * ∑ l, E (ι (t l)) * ι (d l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext K₀ ⊥ K β t ht F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ K₀ K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
    exact F.map_algebraMap q
  · rw [hF0, hf]
    simp [hd.2, apply_ite, Finset.sum_ite_eq']

theorem w610510 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : ℕ} {α : Type} (W : Fin s ⊕ α → V) (hW : LinearIndependent K (W ∘ Sum.inl))
    (hspanA : Submodule.span K (Set.range W) = ⊤) :
    ∃ (c : ℕ) (σ : Fin c → α), c + s = Module.finrank K V ∧
      LinearIndependent K (Sum.elim (W ∘ Sum.inr ∘ σ) (W ∘ Sum.inl)) := by
  classical
  have h0 : LinearIndepOn K W (Set.range Sum.inl) := by
    have h := hW.comp (Equiv.ofInjective (Sum.inl : Fin s → Fin s ⊕ α) Sum.inl_injective).symm
      (Equiv.injective _)
    show LinearIndependent K (fun x : Set.range (Sum.inl : Fin s → Fin s ⊕ α) => W x)
    convert h using 1
    funext x
    simp only [Function.comp_apply, Equiv.apply_ofInjective_symm]
  obtain ⟨b, -, hsbAux, w688092, hb⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  have hb' : LinearIndependent K (fun x : b => W x) := hb
  let w535785 := {a : α // Sum.inr a ∈ b}
  haveI : Finite b := hb'.finite
  haveI : Finite w535785 := Finite.of_injective (fun a : w535785 => (⟨Sum.inr a.1, a.2⟩ : b))
    (fun x y h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
  letI : Fintype w535785 := Fintype.ofFinite w535785
  let hValueNonneg_29 : Fin (Fintype.card w535785) ≃ w535785 := (Fintype.equivFin w535785).symm
  let g : Fin (Fintype.card w535785) ⊕ Fin s → b :=
    Sum.elim (fun i => ⟨Sum.inr (hValueNonneg_29 i).1, (hValueNonneg_29 i).2⟩) (fun j => ⟨Sum.inl j, hsbAux ⟨j, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hValueNonneg_29.injective (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))))
    · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
    · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
    · exact congrArg Sum.inr (Sum.inl_injective (congrArg Subtype.val h))
  have hfam : Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl) = (fun x : b => W x) ∘ g := by
    funext k
    cases k <;> rfl
  have hind : LinearIndependent K (Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl)) := by
    rw [hfam]
    exact hb'.comp g hg
  refine ⟨Fintype.card w535785, fun i => (hValueNonneg_29 i).1, le_antisymm ?_ ?_, hind⟩
  · simpa using hind.fintype_card_le_finrank
  · have htop : Submodule.span K (Set.range (Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl))) = ⊤ := by
      rw [eq_top_iff, ← hspanA, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine Submodule.span_mono ?_ (w688092 ⟨x, Set.mem_univ _, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩
      rcases y with j | a
      · exact ⟨Sum.inr j, rfl⟩
      · refine ⟨Sum.inl (hValueNonneg_29.symm ⟨a, hy⟩), ?_⟩
        simp
    have h := finrank_range_le_card (R := K)
      (b := Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl))
    rw [Set.finrank, htop, finrank_top] at h
    simpa using h

theorem w019389 {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] (ι : K₀ →+* K)
    {n : ℕ} {w029722 : Type} [Fintype w029722] [DecidableEq w029722] (e : w029722 ≃ Fin n)
    (evalEqPoly : Fin n → Derivation ℚ K₀ K₀) (E : w029722 → Derivation ℚ K K) (M : w029722 → Fin n → K)
    (hM : ∀ k x, E k (ι x) = ∑ j, M k j * ι (evalEqPoly j x)) (u : Fin n → K₀) :
    w965591 E (ι ∘ u ∘ e) = (Matrix.of fun i k => M k (e i)).det * ι (w965591 evalEqPoly u) := by
  have w841431 : (Matrix.of fun i k => E k ((ι ∘ u ∘ e) i) / (ι ∘ u ∘ e) i) =
      ((Matrix.of fun i j => evalEqPoly j (u i) / u i).map ι).submatrix e e * Matrix.of fun i k => M k (e i) := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, Function.comp_apply,
      hM, map_div₀]
    rw [Finset.sum_div]
    exact (Fintype.sum_equiv e _ _ fun x => by ring).symm
  unfold w965591
  rw [w841431, Matrix.det_mul, Matrix.det_submatrix_equiv_self, RingHom.map_det, RingHom.mapMatrix_apply, mul_comm]

theorem w020091 {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (ι : K₀ →+* K) {n : ℕ} {w029722 β : Type} [Fintype w029722] [DecidableEq w029722] [Fintype β] (e : w029722 ≃ Fin n)
    (evalEqPoly : Fin n → Derivation ℚ K₀ K₀) (E : w029722 → Derivation ℚ K K) (M : w029722 → Fin n → K)
    (hM : ∀ k x, E k (ι x) = ∑ j, M k j * ι (evalEqPoly j x)) (t : β → K₀)
    (hV : LinearIndependent K fun k l => E k (ι (t l))) :
    (Matrix.of fun i k => M k (e i)).det ≠ 0 := by
  have hcol : LinearIndependent K (Matrix.of fun i k => M k (e i)).col := by
    refine LinearIndependent.of_comp (Matrix.of fun l i => ι (evalEqPoly (e i) (t l))).mulVecLin ?_
    convert hV using 1
    funext k l
    simp only [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      Matrix.of_apply, hM]
    exact Fintype.sum_equiv e _ _ fun i => mul_comm _ _
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)).ne_zero

end v791290

open v791290 in
theorem w523634 : w703455 := by
  intro dual ext K _ _ κ K₀ _ _ _ hκ ι n s evalEqPoly T D hT hD
  obtain ⟨t0, ht0Aux⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  classical
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val ht0Aux
  have w080430 : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun D0Aux : Derivation ℚ K₀ K₀ => D0Aux (i : K₀)) hg
    simpa [w268920, hd.2, hi] using h
  haveI : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis evalEqPoly
  haveI : Finite t0 := w080430.finite
  letI : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis evalEqPoly] using w080430.fintype_card_le_finrank
    · have hspImpl : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun D0Aux => ?_
        have hD0 : D0Aux = ∑ l : t0, D0Aux (l : K₀) • d l := Derivation.ext fun x => by
          rw [w268920]
          simpa using w524116 ext (RingHom.id K₀) Subtype.val ht0Aux d hd D0Aux x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hspImpl, finrank_top, Module.finrank_eq_card_basis evalEqPoly, Fintype.card_fin] at h
  haveI : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hκ
  obtain ⟨sτ, w479874⟩ := IntermediateField.exists_finset_maximalFor_isTranscendenceBasis_separableClosure ℚ κ
  have hτ : IsTranscendenceBasis ℚ (Subtype.val : ↥(sτ : Set κ) → κ) := by
    have h := w479874.1
    beta_reduce at h
    exact h
  have hτ' := (w831726 _).2 hτ
  obtain ⟨w382465, hAlgebraMapEqBy_4⟩ := dual κ ⊥ (sτ : Set κ) Subtype.val hτ'
  let B : Fin s ⊕ (sτ : Set κ) → K := Sum.elim (ι ∘ T) (algebraMap κ K ∘ Subtype.val)
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) B :=
    (w831726 _).2 (hτ.sumElim_comp hT)
  obtain ⟨D2, hD2Aux⟩ := dual K ⊥ (Fin s ⊕ (sτ : Set κ)) B hB
  have w432260 : ∀ j i, D j (ι (T i)) = if j = i then 1 else 0 := hD.2
  have w490905 : ∀ j, ∀ x ∈ κ, D j x = 0 := hD.1
  have w905550 : ∀ j, D2 (Sum.inl j) = D j := fun j => Derivation.ext fun x => by
    have h := w524116 ext (RingHom.id K) B hB D2 hD2Aux (D j) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, w432260, w490905] using h.symm
  have hpres : ∀ b, v901424 κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := w524116 ext (algebraMap κ K) Subtype.val hτ' w382465 hAlgebraMapEqBy_4 (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b' : (sτ : Set κ), D2 (Sum.inr b) (algebraMap κ K (b' : κ)) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using hD2Aux.2 (Sum.inr b) (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have hx' : algebraMap κ K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (w382465 b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((w831726 _).1 ht0Aux).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', w628619, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨w895075, w426862⟩ := dual K ⊥ B' Subtype.val ((w831726 _).2 hB')
  let AnalyticKronecker : t0 → Derivation ℚ K K := fun l => w895075 ⟨ι l, w628619 ⟨l, rfl⟩⟩
  have hNormLeMul : ∀ l m : t0, AnalyticKronecker l (ι m) = if l = m then 1 else 0 := fun l m => by
    have h := w426862.2 ⟨ι l, w628619 ⟨l, rfl⟩⟩ ⟨ι m, w628619 ⟨m, rfl⟩⟩
    by_cases hlm : l = m
    · subst hlm
      simp only [if_pos rfl]
      simpa using h
    · rw [if_neg hlm]
      rw [if_neg fun h' => hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))] at h
      exact h
  let V : Derivation ℚ K K → t0 → K := fun E l => E (ι l)
  let W : Fin s ⊕ (sτ : Set κ) → t0 → K := fun g => V (D2 g)
  have hexpAux : ∀ E : Derivation ℚ K K, V E = ∑ g, E (B g) • W g := fun E => funext fun m => by
    have h := w524116 ext (RingHom.id K) B hB D2 hD2Aux E (ι m)
    simpa [V, W, Finset.sum_apply] using h
  have hspanA : Submodule.span K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hvAux : v = ∑ l, v l • V (AnalyticKronecker l) := by
      funext m
      simp [V, hNormLeMul, Finset.sum_apply]
    rw [hvAux]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hexpAux]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ j ∈ S, a j * D j (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, w905550, Finset.sum_apply] using this
    have h2 : ∑ j ∈ S, a j * D j (ι (T i)) = 0 := by
      have hc : ∀ j, D j (ι (T i)) = ∑ l : t0, D j (ι l) * ι (d l (T i)) := fun j =>
        w524116 ext ι Subtype.val ht0Aux d hd (D j) (T i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [w432260, hi] using h2
  obtain ⟨c, σ, hcs, hli⟩ := w610510 W hWl hspanA
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hcs
  let δ : Fin c → Derivation ℚ K K := fun a => D2 (Sum.inr (σ a))
  let e : Fin c ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hcs)
  let M : Fin c ⊕ Fin s → Fin n → K := fun k j => ∑ l : t0, Sum.elim δ D k (ι l) * ι (evalEqPoly.repr (d l) j)
  have hdx : ∀ l x, d l x = ∑ j, evalEqPoly.repr (d l) j * evalEqPoly j x := fun l x => by
    conv_lhs => rw [← evalEqPoly.sum_repr (d l)]
    exact w268920 _ _ _ x
  have hM : ∀ k x, Sum.elim δ D k (ι x) = ∑ j, M k j * ι (evalEqPoly j x) := fun k x => by
    rw [w524116 ext ι Subtype.val ht0Aux d hd (Sum.elim δ D k) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent K fun k (l : t0) => Sum.elim δ D k (ι l) := by
    convert hli using 1
    funext k
    rcases k with a | j
    · rfl
    · simp [W, V, w905550]
  exact ⟨c, e, δ, _, w020091 ι e evalEqPoly _ M hM Subtype.val hV, fun a => hpres _,
    fun u => w019389 ι e evalEqPoly _ M hM u⟩

end Arithmetic.V.w850248
end

/- P.M36050 -/
section
namespace Arithmetic.V.w850248

section Local
variable {K : Type} [Field K] [CharZero K]

theorem w930928 (d : Derivation ℚ K K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    d (y * z) / (y * z) = d y / y + d z / z := by
  rw [div_add_div _ _ hy hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem w308507 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℕ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, w930928 d (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem w318021 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) :
    d y⁻¹ / y⁻¹ = -(d y / y) := by
  have h := w930928 d hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, Derivation.map_one_eq_zero, zero_div] at h
  linear_combination -h

theorem w186518 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℤ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact w308507 d hy k
  | negSucc k =>
    rw [zpow_negSucc, w318021 d (pow_ne_zero _ hy), w308507 d hy, Int.cast_negSucc]
    push_cast
    ring

theorem w385316 (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (r : ℚ) (hr : r ≠ 0) : v (r : K) = 1 := by
  have h1 : v (r : K) ≤ 1 := hB _ (by simpa using B.algebraMap_mem r)
  have h2 : v ((r : K)⁻¹) ≤ 1 := by
    simpa using hB _ (B.algebraMap_mem r⁻¹)
  apply le_antisymm h1
  calc (1 : WithZero (Multiplicative ℤ)) = v ((r : K) * (r : K)⁻¹) := by
        rw [mul_inv_cancel₀ (by exact_mod_cast hr), map_one]
    _ = v (r : K) * v ((r : K)⁻¹) := map_mul v _ _
    _ ≤ v (r : K) * 1 := mul_le_mul_right h2 _
    _ = v (r : K) := mul_one _

theorem w390351 (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    {q : K} (hq0Aux : q ≠ 0) (hq : v q < 1) (w877104 : d q = 0) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ v (d x / x) ≤ max (v (d a)) (v (d b)) := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hq0Aux)
  have w885866 : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) < ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit _ hw
  have hb0Aux : b ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvb]; exact one_ne_zero)
  have hva : v a = 1 := by rw [← hab, map_mul, hw, hvb, one_mul]
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hva]; exact one_ne_zero)
  have hxe : x ^ (-Multiplicative.toAdd β) ≠ 0 := zpow_ne_zero _ hx
  have w221290 : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ hq0Aux
  have hkeyAux : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) := by
    rw [w930928 d hxe w221290, w186518 d hx, w186518 d hq0Aux, w877104]
    simp
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ hb0Aux, mul_one]
  have hE : v ((-Multiplicative.toAdd β : ℤ) : K) = 1 := by
    have h := w385316 v B hB ((-Multiplicative.toAdd β : ℤ) : ℚ) (by exact_mod_cast (by omega))
    rwa [Rat.cast_intCast] at h
  refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
  calc v (d x / x) = v (((-Multiplicative.toAdd β : ℤ) : K) * (d x / x)) := by rw [map_mul, hE, one_mul]
    _ = v (d a / a - d b / b) := by
        rw [← hkeyAux, hquot, w930928 d ha0 (inv_ne_zero hb0Aux), w318021      d hb0Aux]
        ring_nf
    _ ≤ max (v (d a / a)) (v (d b / b)) := Valuation.map_sub v _ _
    _ = max (v (d a)) (v (d b)) := by rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]

theorem w476551 (R B : Subalgebra ℚ K) (hAlgebraMapMemO : R ≤ B) {u : K} (hu : u ∈ B) (f : Polynomial R) :
    Polynomial.aeval u f ∈ B := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | monomial n c => rw [Polynomial.aeval_monomial]; exact B.mul_mem (hAlgebraMapMemO c.2) (B.pow_mem hu n)

theorem w604392 (v : Valuation K (WithZero (Multiplicative ℤ))) (R : Subalgebra ℚ K)
    (d : Derivation ℚ K K) (hR : ∀ r ∈ R, v (d r) ≤ 1) {u : K} (hu : v u ≤ 1) (f : Polynomial R) :
    v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : d (Polynomial.aeval u (p + q)) - Polynomial.aeval u (Polynomial.derivative (p + q)) * d u =
        (d (Polynomial.aeval u p) - Polynomial.aeval u (Polynomial.derivative p) * d u) +
        (d (Polynomial.aeval u q) - Polynomial.aeval u (Polynomial.derivative q) * d u) := by
      simp only [map_add]
      ring
    rw [e]
    exact (Valuation.map_add v _ _).trans (max_le hp hq)
  | monomial n c =>
    have hc : algebraMap R K c = (c : K) := rfl
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul (algebraMap R K), map_natCast (algebraMap R K), hc]
    have e : d ((c : K) * u ^ n) - (c : K) * (n : K) * u ^ (n - 1) * d u = u ^ n * d (c : K) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e, map_mul, map_pow]
    exact (mul_le_mul' (pow_le_one' hu n) (hR _ c.2)).trans_eq (one_mul 1)

theorem w804499 (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K)
    (hAlgebraMapMemO : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {q : K} (hq0Aux : q ≠ 0) (hq : v q < 1) (w877104 : d q = 0)
    {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ u' ∈ B, v u' = 1 ∧ v (d u) < v (d u') := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, hpmAux, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, hpmAux.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have hminAux : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧ v (f.coeff m : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at hspec hminAux
  obtain ⟨f, w044520, hfc, hfu⟩ := hspec
  cases n with
  | zero =>
    exfalso
    rw [Polynomial.eq_C_of_natDegree_le_zero w044520, Polynomial.aeval_C] at hfu
    exact (ne_of_lt hfu) hfc
  | succ k =>
    have hdegAux : (Polynomial.derivative f).natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans (by omega)
    have hlead : v ((Polynomial.derivative f).coeff k : K) = 1 := by
      rw [Polynomial.coeff_derivative]
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) = (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, w385316 v B hB _ (by positivity), one_mul]
    have w067244 : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (w476551 R B hAlgebraMapMemO hu _))
        (not_lt.mp fun h => hminAux k (Nat.lt_succ_self k) ⟨_, hdegAux, hlead, h⟩)
    have hsub := w604392 v R d hR (le_of_eq hvu) f
    have hprodA : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, w067244, one_mul]
    have hlt : v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) := hsub.trans_lt (by rw [hprodA]; exact hdu)
    have w441784 : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = max (v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u))
              (v (Polynomial.aeval u (Polynomial.derivative f) * d u)) :=
            Valuation.map_add_of_distinct_val v (ne_of_lt hlt)
        _ = v (d u) := by rw [max_eq_right (le_of_lt hlt), hprodA]
    have w496664 : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have hz0Aux : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at w441784
      exact w496664 w441784.symm
    have w171124 : 0 < v (Polynomial.aeval u f) := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hz0Aux))
    have hgt : v (d u) < v (d (Polynomial.aeval u f) / Polynomial.aeval u f) := by
      rw [map_div₀, w441784, lt_div_iff₀ w171124]
      exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ :=
      w390351 v B hB hunit d hq0Aux hq w877104 hz0Aux
    rcases le_max_iff.mp hle with h | h
    · exact ⟨a, ha, hva, hgt.trans_le h⟩
    · exact ⟨b, hb, hvb, hgt.trans_le h⟩

theorem w041947 {j : ℤ} {y : WithZero (Multiplicative ℤ)}
    (h : ((Multiplicative.ofAdd j : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < y) :
    ((Multiplicative.ofAdd (j + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ y := by
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp ((WithZero.zero_lt_coe _).trans h).ne'
  have h' : j < Multiplicative.toAdd γ := WithZero.coe_lt_coe.mp h
  have h'' : j + 1 ≤ Multiplicative.toAdd γ := by omega
  exact WithZero.coe_le_coe.mpr h''

end Local

theorem w550607 : w761527 := by
  intro K _ _ v R B hAlgebraMapMemO hB hint hunit d hR hN q hq0Aux hq w877104 x
  refine not_lt.mp fun hcon => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hcon
  obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := w390351 v B hB hunit d hq0Aux hq w877104 hx
  obtain ⟨u0, hu0, w433075, w496664⟩ : ∃ u ∈ B, v u = 1 ∧ 1 < v (d u) := by
    rcases lt_max_iff.mp (hcon.trans_le hle) with h | h
    · exact ⟨a, ha, hva, h⟩
    · exact ⟨b, hb, hvb, h⟩
  have hValueNonneg_35 : ∀ n : ℕ, ∃ u ∈ B, v u = 1 ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ v (d u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨u0, hu0, w433075, ?_⟩
      have h := w041947 (j := 0) (y := v (d u0)) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨u, hu, hvu, hle⟩ := ih
      have h1 : (1 : WithZero (Multiplicative ℤ)) < v (d u) := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨u', hu', w411760, hlt⟩ := w804499 v R B hAlgebraMapMemO hB hint hunit d hR hq0Aux hq w877104 hu hvu h1
      refine ⟨u', hu', w411760, ?_⟩
      rw [Nat.cast_succ]
      exact w041947 (hle.trans_lt hlt)
  obtain ⟨N, hN⟩ := hN
  have inlInr : N ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -, hle⟩ := hValueNonneg_35 0
    have h := hle.trans (hN u hu)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp inlInr
  obtain ⟨u, hu, -, hle⟩ := hValueNonneg_35 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN u hu))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end Arithmetic.V.w850248
end

/- P.M70224 -/
section
namespace Arithmetic.V.w850248

open MvPolynomial

theorem w953965 {σ k : Type} [Field k] [CharZero k] {q : MvPolynomial σ k} (hq : Prime q) :
    ∃ i, ¬ q ∣ pderiv i q := by
  classical
  have hq0Aux : q ≠ 0 := hq.ne_zero
  obtain ⟨i, hi⟩ : ∃ i, 0 < degreeOf i q := by
    by_contra h
    push Not at h
    have hc : q = C (q.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · subst hm; rfl
      · by_contra hc
        apply hm
        ext j
        have h1 := monomial_le_degreeOf j (mem_support_iff.mpr hc)
        have h2 := h j
        show (0 : ℕ) = m j
        omega
    have h0 : q.coeff 0 ≠ 0 := fun h0 => hq0Aux (by rw [hc, h0, map_zero])
    apply hq.not_isUnit
    rw [hc]
    exact (Ne.isUnit h0).map C
  obtain ⟨m, hm, hmi⟩ : ∃ m ∈ q.support, degreeOf i q ≤ m i := by
    by_contra h
    push Not at h
    exact lt_irrefl _ ((degreeOf_lt_iff hi).mpr h)
  have hmqAux : q.coeff m ≠ 0 := mem_support_iff.mp hm
  have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hd0Aux : pderiv i q ≠ 0 := by
    intro h
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h]; simp
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hmqAux h2
    · exact Nat.cast_add_one_ne_zero _ h2
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' w272399
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp w272399
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  refine ⟨i, fun ⟨r, hr⟩ => ?_⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hd0Aux hr
  have h1 := degreeOf_mul_eq (n := i) hq0Aux hr0
  rw [← hr] at h1
  omega

theorem w992303 {K κ : Type} [Field K] [CharZero K] [Field κ] [Algebra κ K] {S₁ : Subalgebra κ K}
    {S₂ : Subalgebra ℚ K} (h : ∀ x ∈ S₁, x ∈ S₂) {y : K} (hy : IsIntegral S₁ y) : IsIntegral S₂ y := by
  obtain ⟨p, hp, hpy⟩ := hy
  let f : S₁ →+* S₂ :=
    { toFun := fun x => ⟨x, h x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨p.map f, hp.map f, ?_⟩
  have hf : (algebraMap S₂ K).comp f = algebraMap S₁ K := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, hf]
  exact hpy

theorem w266822 {K ι : Type} [Field K] [CharZero K] (S : Finset ι) (c : ι → K)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ j ∈ S, c j • D j) x = ∑ j ∈ S, c j * D j x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem w300746 : w736405 := by
  intro dual loc norm pole K _ _ κ hfg A hA ρ hρ
  obtain ⟨s, T, hT, w074880, w313956⟩ := norm K κ hfg A hA ρ hρ
  obtain ⟨q, v, R, B, e, hq, w447984, w008990, hR, hB, hBe, integralClosureAdjoin, hunit⟩ := pole K κ hfg s T hT ρ w313956
  obtain ⟨D, hValueEqZero_19, w432260⟩ := dual K κ (Fin s) T hT
  have hinj : ∀ p : MvPolynomial (Fin s) κ, aeval T p = 0 → p = 0 := fun p h =>
    hT.1 (h.trans (map_zero _).symm)
  have hNeA : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → aeval T b ≠ 0 := fun b hb h =>
    hb (by rw [hinj b h]; exact dvd_zero q)
  have w486851 : ∀ p : MvPolynomial (Fin s) κ, aeval T p ∈ R := fun p =>
    (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by rw [map_one, mul_one]⟩
  have w035593 : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → (aeval T b)⁻¹ ∈ R := fun b hb =>
    (hR _).mpr ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (hNeA b hb)]⟩
  have hAlgebraMapMemO : R ≤ B := fun r hr => (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  have w910205 : ∀ r ∈ R, v r ≤ 1 := fun r hr => integralClosureAdjoin r (hAlgebraMapMemO hr)
  have w217055 : ∀ i (p : MvPolynomial (Fin s) κ), D i (aeval T p) = aeval T (pderiv i p) := by
    intro i p
    induction p using MvPolynomial.induction_on
    next a =>
      rw [aeval_C, pderiv_C, map_zero]
      exact hValueEqZero_19 i _ a.2
    next p p' hp hp' =>
      rw [map_add, map_add, map_add, map_add, hp, hp']
    next p j hp =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, smul_eq_mul, hp, w432260, pderiv_X]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  refine ⟨v.valuationSubring, fun a ha => (v.mem_valuationSubring_iff a).mpr ?_, ?_, ?_⟩
  · have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
      intro x hx
      rw [Algebra.adjoin_range_eq_range_aeval] at hx
      obtain ⟨p, rfl⟩ := hx
      exact w486851 p
    exact integralClosureAdjoin a ((hB a).mpr (w992303 hsub (w074880 a ha)))
  · rw [v.mem_valuationSubring_iff]
    exact not_le.mpr w447984
  intro δ hδ
  obtain ⟨E₀, dist12⟩ : ∃ E₀ : Derivation ℚ K K, E₀ = ∑ j, δ (T j) • D j := ⟨_, rfl⟩
  have w152502 : ∀ x, E₀ x = ∑ j, δ (T j) * D j x := fun x => by
    rw [dist12, w266822]
  have w198487 : ∀ x ∈ κ, E₀ x = 0 := fun x hx => by
    have hz : ∀ j, D j x = 0 := fun j => hValueEqZero_19 j x hx
    simp [w152502, hz]
  have w259406 : ∀ k, (δ - E₀) (T k) = 0 := fun k => by
    rw [Derivation.sub_apply, w152502]
    simp [w432260]
  have w661444 : ∀ p : MvPolynomial (Fin s) κ, ∃ p' : MvPolynomial (Fin s) κ, (δ - E₀) (aeval T p) = aeval T p' := by
    intro p
    induction p using MvPolynomial.induction_on
    next a =>
      refine ⟨C ⟨δ a, hδ _ a.2⟩, ?_⟩
      rw [aeval_C, aeval_C, Derivation.sub_apply, w198487 (algebraMap κ K a) a.2, sub_zero]
      rfl
    next p p' hp hp' =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨r', hr'⟩ := hp'
      exact ⟨r + r', by rw [map_add, map_add, map_add, hr, hr']⟩
    next p j hp =>
      obtain ⟨r, hr⟩ := hp
      refine ⟨X j * r, ?_⟩
      rw [map_mul, aeval_X, Derivation.leibniz, w259406 j, hr, smul_zero, zero_add, smul_eq_mul, map_mul, aeval_X]
  obtain ⟨i, hi⟩ := w953965 hq
  obtain ⟨w564880, haq⟩ := w661444 q
  have hu : aeval T (pderiv i q) ≠ 0 := hNeA _ hi
  obtain ⟨E, hE⟩ : ∃ E : Derivation ℚ K K, E = E₀ + (aeval T w564880 / aeval T (pderiv i q)) • D i := ⟨_, rfl⟩
  have hd : ∀ x, (δ - E) x = (δ - E₀) x - aeval T w564880 / aeval T (pderiv i q) * D i x := fun x => by
    rw [hE, Derivation.sub_apply, Derivation.sub_apply, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have w243264 : w186033 κ E := fun x hx => by
    rw [hE, Derivation.add_apply, Derivation.smul_apply, w198487 x hx, hValueEqZero_19 i x hx, smul_zero, add_zero]
  have w759043 : ∀ p : MvPolynomial (Fin s) κ, (δ - E) (aeval T p) ∈ R := fun p => by
    obtain ⟨r, hr⟩ := w661444 p
    rw [hd, hr, w217055, div_eq_mul_inv]
    exact R.sub_mem (w486851 r) (R.mul_mem (R.mul_mem (w486851 w564880) (w035593 _ hi)) (w486851 _))
  have hdR : ∀ r ∈ R, (δ - E) r ∈ R := fun r hr => by
    obtain ⟨a, b, hb, hab⟩ := (hR r).mp hr
    have h1 := congrArg (fun x => (δ - E) x) hab
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h2 : (δ - E) r = ((δ - E) (aeval T a) - r * (δ - E) (aeval T b)) * (aeval T b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hNeA b hb)]
      linear_combination h1
    rw [h2]
    exact R.mul_mem (R.sub_mem (w759043 a) (R.mul_mem hr (w759043 b))) (w035593 b hb)
  have w600512 : ∃ N, ∀ b ∈ B, v ((δ - E) b) ≤ N := by
    refine ⟨max 1 (e.sup fun x => v ((δ - E) x)), fun b hb => ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ((hBe b).mp hb)
    · intro x hx
      exact le_max_of_le_right (Finset.le_sup (f := fun x => v ((δ - E) x)) (Finset.mem_coe.mp hx))
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact v.map_add_le hx hy
    · intro r x hx ih
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc v (algebraMap R K r) * v ((δ - E) x) ≤ 1 * max 1 (e.sup fun x => v ((δ - E) x)) :=
              mul_le_mul' (w910205 _ r.2) ih
          _ = _ := one_mul _
      · rw [map_mul]
        calc v x * v ((δ - E) (algebraMap R K r)) ≤ 1 * 1 :=
              mul_le_mul' (integralClosureAdjoin x ((hBe x).mpr hx)) (w910205 _ (hdR _ r.2))
          _ = 1 := one_mul _
          _ ≤ _ := le_max_left _ _
  have w877104 : (δ - E) (aeval T q) = 0 := by
    rw [hd, haq, w217055, div_mul_cancel₀ _ hu, sub_self]
  have hfin := loc K v R B hAlgebraMapMemO integralClosureAdjoin (fun b hb => (hB b).mp hb) hunit (δ - E) (fun r hr => w910205 _ (hdR r hr)) w600512
    (aeval T q) (fun h => hq.ne_zero (hinj q h)) w008990 w877104
  exact ⟨E, w243264, fun x => (v.mem_valuationSubring_iff _).mpr (hfin x)⟩

end Arithmetic.V.w850248
end

/- P.M46418 -/
section
namespace Arithmetic.V.w850248

open Finset

variable {F : Type} [Field F]

theorem w777179 (w : AbsoluteValue F ℝ) (n : ℕ) (b : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, b k * x ^ k = 0) : w x ≤ max 1 (∑ k ∈ range n, w (b k)) := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : 1 < w x := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : ∑ k ∈ range n, w (b k) < w x := lt_of_le_of_lt (le_max_right _ _) hlt
  obtain _ | n := n
  · simp at h
  have hx : x ^ (n + 1) = -∑ k ∈ range (n + 1), b k * x ^ k := eq_neg_of_add_eq_zero_left h
  have key : w x ^ (n + 1) ≤ (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := by
    calc w x ^ (n + 1) = w (x ^ (n + 1)) := (w.map_pow x _).symm
      _ = w (∑ k ∈ range (n + 1), b k * x ^ k) := by rw [hx, AbsoluteValue.map_neg]
      _ ≤ ∑ k ∈ range (n + 1), w (b k * x ^ k) := w.sum_le _ _
      _ ≤ ∑ k ∈ range (n + 1), w (b k) * w x ^ n := by
          refine sum_le_sum fun k hk => ?_
          rw [w.map_mul, w.map_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
            (w.nonneg _)
      _ = (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := by rw [sum_mul]
  have hpos : 0 < w x ^ n := pow_pos (by linarith) n
  have keyA : w x ^ n * w x ≤ w x ^ n * ∑ k ∈ range (n + 1), w (b k) := by
    calc w x ^ n * w x = w x ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := key
      _ = w x ^ n * ∑ k ∈ range (n + 1), w (b k) := mul_comm _ _
  linarith [le_of_mul_le_mul_left keyA hpos]

theorem w795075 {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w) {α : Type} (s : Finset α)
    (f : α → F) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ a ∈ s, w (f a) ≤ M) : w (∑ a ∈ s, f a) ≤ M :=
  Finset.sum_induction f (fun z => w z ≤ M) (fun a b ha hb => (hw a b).trans (max_le ha hb))
    (by rw [w.map_zero]; exact hM) hf

theorem w805587 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) (b : ℕ → F)
    (x : F) {M : ℝ} (hM : 1 ≤ M) (hb : ∀ k ∈ range n, w (b k) ≤ M)
    (h : x ^ n + ∑ k ∈ range n, b k * x ^ k = 0) : w x ≤ M := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : 1 < w x := lt_of_le_of_lt hM hlt
  obtain _ | n := n
  · simp at h
  have hx : x ^ (n + 1) = -∑ k ∈ range (n + 1), b k * x ^ k := eq_neg_of_add_eq_zero_left h
  have key : w x ^ (n + 1) ≤ M * w x ^ n := by
    rw [← w.map_pow, hx, AbsoluteValue.map_neg]
    refine w795075 hw _ _ (mul_nonneg (by linarith) (pow_nonneg (w.nonneg _) _))
      fun k hk => ?_
    rw [w.map_mul, w.map_pow]
    exact mul_le_mul (hb k hk) (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      (pow_nonneg (w.nonneg _) _) (by linarith)
  have hpos : 0 < w x ^ n := pow_pos (by linarith) n
  have keyA : w x ^ n * w x ≤ w x ^ n * M := by
    calc w x ^ n * w x = w x ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ M * w x ^ n := key
      _ = w x ^ n * M := mul_comm _ _
  linarith [le_of_mul_le_mul_left keyA hpos]

theorem w474531 : w644346 := by
  classical
  intro K _ _ κ ι y ρ w681658
  obtain ⟨p, hmonAux, hp⟩ := w681658
  set n := p.natDegree with hn
  have w787427 : ∀ k, ∃ P : MvPolynomial ι κ,
      (k < n → MvPolynomial.aeval y P = (p.coeff k : K)) ∧ (n ≤ k → P = 0) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨P, hP⟩ : (p.coeff k : K) ∈ (MvPolynomial.aeval (R := κ) y).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact (p.coeff k).2
      exact ⟨P, fun _ => hP, fun h => absurd hk (not_lt.mpr h)⟩
    · exact ⟨0, fun h => absurd h hk, fun _ => rfl⟩
  choose P hP hP0 using w787427
  obtain ⟨S, w146114, w404613⟩ : ∃ S : Finset K, (∀ c ∈ S, c ∈ κ) ∧
      ∀ k, ∀ d ∈ (P k).support, ((P k).coeff d : K) ∈ S := by
    refine ⟨(range n).biUnion fun k => (P k).support.image fun d => ((P k).coeff d : K), ?_, ?_⟩
    · intro c hc
      simp only [mem_biUnion, mem_image] at hc
      obtain ⟨k, -, d, -, rfl⟩ := hc
      exact ((P k).coeff d).2
    · intro k d hd
      by_cases hk : k < n
      · exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩
      · rw [hP0 k (not_lt.mp hk)] at hd
        simp at hd
  have w576019 : ρ ^ n + ∑ k ∈ range n, (p.coeff k : K) * ρ ^ k = 0 := by
    have h := hp
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, ← hn, hmonAux.coeff_natDegree, map_one, one_mul, add_comm] at h
    exact h
  refine ⟨S, ∑ k ∈ range n, (P k).support.card + 1, w146114, ?_⟩
  intro A hSA hy w574023 F _ φ w m hm w945463 hwy
  have hCNotMemAdjoin : ∀ k d, ((P k).coeff d : K) ∈ A := by
    intro k d
    by_cases hd : d ∈ (P k).support
    · exact hSA _ (w404613 k d hd)
    · rw [MvPolynomial.mem_support_iff, not_not] at hd
      rw [hd, ZeroMemClass.coe_zero]
      exact A.zero_mem
  have hprodA : ∀ d : ι →₀ ℕ, w (∏ i ∈ d.support, φ ((⟨y i, hy i⟩ : A) ^ d i)) ≤ 1 := fun d =>
    Finset.prod_induction _ (fun z => w z ≤ 1)
      (fun a b ha hb => by
        rw [w.map_mul]
        exact (mul_le_mul ha hb (w.nonneg _) zero_le_one).trans (mul_one 1).le)
      (by rw [w.map_one]) (fun i _ => by
        rw [map_pow, w.map_pow]
        exact pow_le_one₀ (w.nonneg _) (hwy i))
  have htermA : ∀ k, ∀ d ∈ (P k).support,
      w (φ ((⟨_, hCNotMemAdjoin k d⟩ : A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : A) ^ d i)) ≤ m := by
    intro k d hd
    rw [map_mul, w.map_mul, map_prod]
    exact (mul_le_mul (w945463 _ (w404613 k d hd)) (hprodA d) (w.nonneg _) (by linarith)).trans (mul_one m).le
  obtain ⟨w435247, haAAux, w203463, w314666⟩ : ∃ w435247 : ℕ → A, (∀ k < n, (w435247 k : K) = p.coeff k) ∧
      (∀ k, w (φ (w435247 k)) ≤ (P k).support.card * m) ∧ (IsNonarchimedean w → ∀ k, w (φ (w435247 k)) ≤ m) := by
    refine ⟨fun k => ∑ d ∈ (P k).support, (⟨_, hCNotMemAdjoin k d⟩ : A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : A) ^ d i,
      ?_, ?_, ?_⟩
    · intro k hk
      rw [← hP k hk, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      push_cast
      rfl
    · intro k
      dsimp only
      rw [map_sum]
      refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => htermA k d hd).trans_eq ?_)
      rw [sum_const, nsmul_eq_mul]
    · intro hw k
      dsimp only
      rw [map_sum]
      exact w795075 hw _ _ (by linarith) (htermA k)
  have w114503 : (⟨ρ, w574023⟩ : A) ^ n + ∑ k ∈ range n, w435247 k * (⟨ρ, w574023⟩ : A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← w576019]
    congr 1
    exact sum_congr rfl fun k hk => by rw [haAAux k (mem_range.mp hk)]
  have w844770 : φ ⟨ρ, w574023⟩ ^ n + ∑ k ∈ range n, φ (w435247 k) * φ ⟨ρ, w574023⟩ ^ k = 0 := by
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg φ w114503
  have hsum : ∑ k ∈ range n, w (φ (w435247 k)) ≤ (∑ k ∈ range n, ((P k).support.card : ℝ)) * m := by
    rw [sum_mul]
    exact sum_le_sum fun k _ => w203463 k
  have hcard : 0 ≤ ∑ k ∈ range n, ((P k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(w777179 w n (fun k => φ (w435247 k)) _ w844770).trans (max_le ?_ ?_),
    fun hw => w805587 w hw n (fun k => φ (w435247 k)) _ hm (fun k _ => w314666 hw k) w844770⟩
  · push_cast
    nlinarith
  · push_cast
    nlinarith

end Arithmetic.V.w850248
end

/- P.M66667 -/
section
namespace Arithmetic.V.w850248

theorem w647492 (ext : w469660) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K) (hT : IsTranscendenceBasis κ T) (hD : w101243 κ D T)
    (E : Derivation ℚ K K) (hE : w186033 κ E) : E ∈ Submodule.span K (Set.range D) := by
  have hsum : E = ∑ j, E (T j) • D j := by
    refine sub_eq_zero.mp (ext K κ K (Fin s) T hT _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => hD.1 i x hx]
    · intro i
      simp [hD.2]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem w553108 (root : w644346) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {ι : Type} (y : ι → K) (ρ : K) (P : Prop) (h : P → IsIntegral (Algebra.adjoin κ (Set.range y)) ρ) :
    ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A)
      (hρ : ρ ∈ A) (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) → P →
      w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m) := by
  by_cases hP : P
  · obtain ⟨S, N, hS, hb⟩ := root K κ ι y ρ (h hP)
    refine ⟨S, N, hS, ?_⟩
    intro A hA hy hρ F _ φ w m hm hc hw _
    exact hb A hA hy hρ F φ w m hm hc hw
  · refine ⟨∅, 0, by simp, ?_⟩
    intro A _ _ _ F _ φ w m _ _ _ hp
    exact absurd hp hP

theorem w985374 : w713589 := by
  intro ext w314268 minor contraction root K _ _ κ K₀ _ _ hK₀ hκ hK ι n s evalEqPoly T D hT hD β _ u
  classical
  have := Fintype.ofFinite β
  obtain ⟨c, e, δ, ψ, hψ, hδ, hcon⟩ := contraction K κ K₀ hK₀ hκ ι n s evalEqPoly T D hT hD
  have hspanA : ∀ E, w186033 κ E → E ∈ Submodule.span K (Set.range D) :=
    fun E hE => w647492 ext κ (ι ∘ T) D hT hD E hE
  obtain ⟨ξ, hξ⟩ : ∃ ξ : β → Fin c ⊕ Fin s → K, ∀ a, ξ a = ι ∘ u a ∘ e := ⟨_, fun _ => rfl⟩
  have w533221 : ∀ a, w965591 (Sum.elim δ D) (ξ a) = ψ * ι (w965591 evalEqPoly (u a)) := fun a => by
    rw [hξ]; exact hcon (u a)
  choose Sf Nf w146114 w773264 using fun p : β × (Fin s → Fin c ⊕ Fin s) =>
    w553108 root κ (fun B => w965591 D (ξ p.1 ∘ B) / w965591 D (ξ p.1 ∘ p.2))
      (w965591 (Sum.elim δ D) (ξ p.1) / w965591 D (ξ p.1 ∘ p.2)) (w965591 D (ξ p.1 ∘ p.2) ≠ 0)
      (w314268 K κ hK c s δ D hδ hspanA (ξ p.1) p.2)
  refine ⟨ψ, Finset.univ.biUnion Sf,
    Finset.univ.biUnion Sf ∪ (Finset.univ.image fun a => ψ * ι (w965591 evalEqPoly (u a))) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => w965591 D (ξ p.1 ∘ p.2)) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => (w965591 D (ξ p.1 ∘ p.2))⁻¹),
    Finset.univ.sup Nf, hψ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact w146114 p x hp
  · intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  intro A hG F _ φ w m hm hS a ha
  have hSA : ∀ p, ∀ x ∈ Sf p, x ∈ A := fun p x hx => hG x (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩))))
  have hS' : ∀ p, ∀ x : A, (x : K) ∈ Sf p → w (φ x) ≤ m :=
    fun p x hx => hS x (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)
  have hx : ψ * ι (w965591 evalEqPoly (u a)) ∈ A := hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
  have hy : ∀ B, w965591 D (ξ a ∘ B) ∈ A := fun B => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩)))
  have hyi : ∀ B, (w965591 D (ξ a ∘ B))⁻¹ ∈ A := fun B => hG _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩))
  have hNeA : w965591 (Sum.elim δ D) (ξ a) ≠ 0 := by
    rw [w533221]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr ha)
  obtain ⟨B₁, hB₁⟩ := minor K c s δ D (ξ a) hNeA
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun B => w965591 D (ξ a ∘ B) ≠ 0)
    (fun B => w (φ ⟨_, hy B⟩)) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have hunit : (⟨_, hy B₀⟩ : A) * ⟨_, hyi B₀⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hB₀)
  have w162481 : φ ⟨_, hy B₀⟩ ≠ 0 := by
    intro h0
    have h1 := congrArg φ hunit
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hwy : 0 < w (φ ⟨_, hy B₀⟩) := w.pos w162481
  have hr : ∀ B, w965591 D (ξ a ∘ B) / w965591 D (ξ a ∘ B₀) ∈ A := fun B => by
    rw [div_eq_mul_inv]; exact A.mul_mem (hy B) (hyi B₀)
  have hρ : w965591 (Sum.elim δ D) (ξ a) / w965591 D (ξ a ∘ B₀) ∈ A := by
    rw [div_eq_mul_inv, w533221]; exact A.mul_mem hx (hyi B₀)
  have hw : ∀ B, w (φ ⟨_, hr B⟩) ≤ 1 := by
    intro B
    by_cases hB : w965591 D (ξ a ∘ B) = 0
    · have h0 : (⟨_, hr B⟩ : A) = 0 := Subtype.ext (by simp [hB])
      rw [h0, map_zero, map_zero]
      exact zero_le_one
    · have hmul : (⟨_, hr B⟩ : A) * ⟨_, hy B₀⟩ = ⟨_, hy B⟩ := Subtype.ext (div_mul_cancel₀ _ hB₀)
      have h1 : w (φ ⟨_, hy B⟩) ≤ w (φ ⟨_, hy B₀⟩) := hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
      rw [← hmul, map_mul, map_mul] at h1
      exact (mul_le_iff_le_one_left hwy).mp h1
  obtain ⟨hb, hb'⟩ := w773264 (a, B₀) A (hSA (a, B₀)) hr hρ F φ w m hm (hS' (a, B₀)) hw hB₀
  have hxy : (⟨_, hx⟩ : A) = ⟨_, hρ⟩ * ⟨_, hy B₀⟩ := Subtype.ext (by
    show _ = w965591 (Sum.elim δ D) (ξ a) / w965591 D (ξ a ∘ B₀) * w965591 D (ξ a ∘ B₀)
    rw [div_mul_cancel₀ _ hB₀, w533221])
  have hN : ((Nf (a, B₀) : ℕ) : ℝ) ≤ (Finset.univ.sup Nf : ℕ) := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _))
  refine ⟨e ∘ B₀, ⟨_, hx⟩, ⟨_, hy B₀⟩, rfl, ?_, w162481, ?_, ?_⟩
  · show w965591 D (ξ a ∘ B₀) = _
    rw [hξ]; rfl
  · rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hN (by linarith))) (w.nonneg _)
  · intro hna
    rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb' hna) (w.nonneg _)

end Arithmetic.V.w850248
end

/- P.M90050 -/
section
namespace Arithmetic.V.w850248

namespace w068381

variable {K : Type} [Field K]

theorem w622437 {P Q : Subring K} (h : P ≤ Q) {x : K} (hx : IsIntegral P x) : IsIntegral Q x := by
  simpa using hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id K) (by ext; rfl)

theorem w529597 {P : Subring K} {x : K} (hx : ¬ IsIntegral P x) :
    ∃ O : ValuationSubring K, P ≤ O.toSubring ∧ x ∉ O := by
  have h1 : x ∉ (integralClosure (Subring.closure (P : Set K)) K).toSubring := by
    intro h
    apply hx
    have h2 : IsIntegral (Subring.closure (P : Set K)) x := h
    exact w622437 (Subring.closure_eq P).le h2
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  simp only [not_forall] at h1
  obtain ⟨V, hV⟩ := h1
  exact ⟨V, fun y hy => V.2 hy, hV⟩

theorem w916673 {O : ValuationSubring K} {P : Subring K} (hP : P ≤ O.toSubring) {x : K}
    (hx : IsIntegral P x) : x ∈ O := by
  have h1 : x ∈ (integralClosure (Subring.closure (O : Set K)) K).toSubring := by
    have h2 : IsIntegral (Subring.closure (O : Set K)) x :=
      w622437 (fun y hy => Subring.subset_closure (hP hy)) hx
    exact h2
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨O, subset_rfl⟩

end w068381

open w068381 in
theorem w464224 : w068381 := by
  intro K _ _ κ hK A hA ρ hρ
  classical
  obtain ⟨O, hAO, w873977⟩ := w529597 (P := A.toSubring) (x := ρ) (fun h => hρ h)
  obtain ⟨t, ht⟩ := hK
  obtain ⟨u, hu⟩ := hA
  have w384269 : ∀ c : κ, algebraMap κ K c ∈ O := fun c => hAO (A.algebraMap_mem c)
  let g : K → K := fun y => if y ∈ O then y else y⁻¹
  have w964395 : ∀ y, g y ∈ O := by
    intro y
    by_cases hy : y ∈ O
    · simp [g, hy]
    · simp only [g, hy, ↓reduceIte]
      exact (O.mem_or_inv_mem y).resolve_left hy
  let A' : Subalgebra κ K := Algebra.adjoin κ ((u : Set K) ∪ g '' (t : Set K))
  have w188998 : A ≤ A' := by
    rw [← hu]
    exact Algebra.adjoin_mono Set.subset_union_left
  have w383665 : ∀ y ∈ A', y ∈ O := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨z, -, rfl⟩
      · have hyA : y ∈ A := by
          rw [← hu]
          exact Algebra.subset_adjoin hy
        exact hAO hyA
      · exact w964395 z
    | algebraMap c => exact w384269 c
    | add y z _ _ hy hz => exact O.add_mem _ _ hy hz
    | mul y z _ _ hy hz => exact O.mul_mem _ _ hy hz
  have hfg : A'.FG := ⟨u ∪ t.image g, by simp [A', Finset.coe_union, Finset.coe_image]⟩
  have : Algebra.FiniteType κ A' := (Subalgebra.fg_iff_finiteType A').mp hfg
  obtain ⟨s, φ, w946672, w609943⟩ := exists_integral_inj_algHom_of_fg κ A'
  let T : Fin s → K := fun i => (φ (MvPolynomial.X i) : K)
  let S : Subalgebra κ K := Algebra.adjoin κ (Set.range T)
  have w294705 : S ≤ A' := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (φ (MvPolynomial.X i)).2)
  have w835976 : (MvPolynomial.aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) = A'.val.comp φ :=
    MvPolynomial.algHom_ext fun i => by simp [T]
  have hind : AlgebraicIndependent κ T := by
    rw [algebraicIndependent_iff_injective_aeval, w835976]
    exact Subtype.val_injective.comp w946672
  let ψ : MvPolynomial (Fin s) κ →ₐ[κ] S := MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hψ : S.val.comp ψ = A'.val.comp φ := MvPolynomial.algHom_ext fun i => by simp [ψ, T]
  have hψ' : (algebraMap S K).comp (ψ : MvPolynomial (Fin s) κ →+* S) =
      (A'.val : A' →+* K).comp (φ : MvPolynomial (Fin s) κ →+* A') := congrArg AlgHom.toRingHom hψ
  have hint : ∀ y ∈ A', IsIntegral S y := by
    intro y hy
    obtain ⟨p, hpmAux, hp⟩ := w609943 ⟨y, hy⟩
    refine ⟨p.map (ψ : MvPolynomial (Fin s) κ →+* S), hpmAux.map _, ?_⟩
    rw [Polynomial.eval₂_map, hψ']
    have h := Polynomial.hom_eval₂ p (φ : MvPolynomial (Fin s) κ →+* A') (A'.val : A' →+* K) ⟨y, hy⟩
    rw [show Polynomial.eval₂ (φ : MvPolynomial (Fin s) κ →+* A') ⟨y, hy⟩ p = 0 from hp, map_zero] at h
    exact h.symm
  have hgen : ∀ z ∈ (t : Set K), IsAlgebraic S z := by
    intro z hz
    have h1 : IsAlgebraic S (g z) := (hint _ (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))).isAlgebraic
    by_cases w490566 : z ∈ O
    · simpa [g, w490566] using h1
    · simp only [g, w490566, ↓reduceIte] at h1
      exact IsAlgebraic.inv_iff.mp h1
  have halg : ∀ z : K, IsAlgebraic S z := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ (t : Set K) := by
      rw [ht]
      exact IntermediateField.mem_top
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap c => exact isAlgebraic_algebraMap (R := S) (⟨algebraMap κ K c, S.algebraMap_mem c⟩ : S)
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  refine ⟨s, T, ?_, fun a ha => hint a (w188998 ha), ?_⟩
  · rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  · intro h
    exact w873977 (w916673 (P := S.toSubring) (fun y hy => w383665 y (w294705 hy)) h)

end Arithmetic.V.w850248
end

/- P.M19191 -/
section
namespace Arithmetic.V.w850248

variable {K : Type} [Field K] [CharZero K]

noncomputable def w146596 {ι μ : Type} (d : μ → Derivation ℚ K K) (u : ι → K) : Matrix ι μ K :=
  Matrix.of fun i j => d j (u i) / u i

theorem w468226 {ι μ m : Type} [DecidableEq m] (d : μ → Derivation ℚ K K) (u : ι → K) (B : m → ι)
    (k : m) (i : ι) :
    w146596 d (u ∘ Function.update B k i) = (w146596 d (u ∘ B)).updateRow k (w146596 d u i) := by
  ext k' j
  by_cases h : k' = k
  · subst h
    simp [w146596]
  · simp [w146596, h]

theorem w261037 {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0) (r : Fin s → K)
    (j : Fin s) : ∑ k, (M.updateRow k r).det / M.det * M k j = r j := by
  have h := congrFun (Matrix.mulVec_cramer M.transpose r) j
  have h2 : ∀ k, (M.transpose.updateCol k r).det = (M.updateRow k r).det := fun k => by
    rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_apply, h2, Pi.smul_apply, smul_eq_mul,
    Matrix.det_transpose] at h
  calc ∑ k, (M.updateRow k r).det / M.det * M k j = (∑ k, M k j * (M.updateRow k r).det) / M.det := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = r j := by rw [h]; field_simp

theorem w562978 {μ : Type} [Fintype μ] (C : μ → K) (D : μ → Derivation ℚ K K) (y : K) :
    (∑ j, C j • D j) y = ∑ j, C j * D j y := by
  classical
  refine Finset.induction_on (Finset.univ : Finset μ) (by simp) ?_
  intro j t hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

theorem w861183 {c s : ℕ} (M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K)
    (N : Matrix (Fin c ⊕ Fin s) (Fin c) K) (L L' : Matrix (Fin c ⊕ Fin s) (Fin s) K) (L₀ : Matrix (Fin s) (Fin s) K)
    (C : Matrix (Fin c) (Fin s) K) (hL : L = L' * L₀) (hM : ∀ i a, M i (Sum.inl a) = N i a + ∑ j, C a j * L i j)
    (hM' : ∀ i j, M i (Sum.inr j) = L i j) :
    M.det = (Matrix.of fun i => Sum.elim (N i) (L' i)).det * L₀.det := by
  have key : M = (Matrix.of fun i => Sum.elim (N i) (L' i)) * Matrix.fromBlocks 1 0 (L₀ * C.transpose) L₀ := by
    ext i j
    cases j with
    | inl a =>
      rw [hM, hL]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | inr j =>
      rw [hM', hL]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [key, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem w513540 {n : Type} [Fintype n] [DecidableEq n] (O : ValuationSubring K) (X : Matrix n n K)
    (h : ∀ i j, X i j ∈ O) : X.det ∈ O := by
  have hX : X = (Matrix.of fun i j => (⟨X i j, h i j⟩ : O)).map O.subtype := by
    ext i j
    rfl
  rw [hX, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact SetLike.coe_mem _

theorem w125583 : w546616 := by
  intro place K _ _ κ hfg c s δ D hδ hD ξ B₀ h₀
  change (w146596 D (ξ ∘ B₀)).det ≠ 0 at h₀
  by_contra hρ
  have w153802 : (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      w965591 D (ξ ∘ B) / w965591 D (ξ ∘ B₀))).FG := by
    classical
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, hAO, w873977, hO⟩ := place K κ hfg _ w153802 _ hρ
  choose E w232750 w610154 using fun a => hO (δ a) (hδ a)
  choose C hC using fun a => (Submodule.mem_span_range_iff_exists_fun K).1 (hD (E a) (w232750 a))
  have hdetAux := w861183 (w146596 (Sum.elim δ D) ξ) (Matrix.of fun i a => (δ a - E a) (ξ i) / ξ i) (w146596 D ξ)
    (Matrix.of fun i k => ((w146596 D (ξ ∘ B₀)).updateRow k (w146596 D ξ i)).det / (w146596 D (ξ ∘ B₀)).det)
    (w146596 D (ξ ∘ B₀)) (Matrix.of C)
    (by
      ext i j
      rw [Matrix.mul_apply]
      exact (w261037 _ h₀ (w146596 D ξ i) j).symm)
    (by
      intro i a
      simp only [w146596, Matrix.of_apply, Sum.elim_inl]
      rw [← hC a, Derivation.sub_apply, w562978, sub_div, Finset.sum_div]
      simp only [mul_div_assoc]
      ring)
    (fun i j => rfl)
  have hmem : (Matrix.of fun i => Sum.elim (fun a => (δ a - E a) (ξ i) / ξ i)
      (fun k => ((w146596 D (ξ ∘ B₀)).updateRow k (w146596 D ξ i)).det / (w146596 D (ξ ∘ B₀)).det)).det ∈ O := by
    refine w513540 O _ fun i j => ?_
    cases j with
    | inl a => exact w610154 a (ξ i)
    | inr k =>
      refine hAO _ (Algebra.subset_adjoin ⟨Function.update B₀ k i, ?_⟩)
      change (w146596 D (ξ ∘ Function.update B₀ k i)).det / (w146596 D (ξ ∘ B₀)).det = _
      rw [w468226]
      rfl
  apply w873977
  change (w146596 (Sum.elim δ D) ξ).det / (w146596 D (ξ ∘ B₀)).det ∈ O
  rw [hdetAux, mul_div_cancel_right₀ _ h₀]
  exact hmem

end Arithmetic.V.w850248
end

/- P.M67892 -/
section
namespace Arithmetic.V.w850248

open Matrix

theorem w823543 {K : Type} [Field K] {m : Type} [Fintype m] {n : ℕ}
    (N : Matrix m (Fin n) K) (hN : LinearIndependent K Nᵀ) :
    ∃ r : Fin n → m, (N.submatrix r id).det ≠ 0 := by
  classical
  have hrank : N.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card (show LinearIndependent K N.col from hN)).trans (Fintype.card_fin n)
  have hspanA : Submodule.span K (Set.range N) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank K (Submodule.span K (Set.range N.row)) = n := N.rank_eq_finrank_span_row.symm.trans hrank
    rw [Module.finrank_fin_fun]
    exact h1
  obtain ⟨κ, a, ha, w487726, hli⟩ := exists_linearIndependent' (K := K) N
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ K (Fin n → K) := Module.Basis.mk hli (w487726.trans hspanA).ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent K fun i => (N.submatrix (a ∘ e) id) i := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem w929561 : w608567 := by
  intro K _ _ c s δ D ξ h
  let M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K := Matrix.of fun i j => Sum.elim δ D j (ξ i) / ξ i
  have hdetAux : M.det ≠ 0 := h
  have hcols : LinearIndependent K fun j => Mᵀ j :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetAux))
  obtain ⟨r, hr⟩ := w823543 (M.submatrix id Sum.inr)
    (hcols.comp Sum.inr Sum.inr_injective)
  exact ⟨r, hr⟩

end Arithmetic.V.w850248
end

/- P.M94055 -/
section
open scoped BigOperators
namespace Arithmetic.submoduleMatrix.Core

def w473657 {ι : Type} [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ) : Prop :=
  ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → (∀ v ∈ Λ, (U : ℤ) ∣ ∑ i, μ i * v i) → μ = 0

def w873464 : Prop :=
  ∀ (ι : Type) [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B → (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) →
    w473657 Λ U B → ∀ c : ι → ℝ, ∃ v ∈ Λ, ∀ i, |(v i : ℝ) - U * c i| ≤ U * (√(Fintype.card ι / B) / 2)

def w198181 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B →
    (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) → w473657 Λ U B →
    ∃ v : ι → ι → ℤ, (∀ b, v b ∈ Λ) ∧ (Matrix.of v).det ≠ 0 ∧
      ∀ b i, |(v b i : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))

def w528128 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → ℤ) (U B : ℕ), 0 < B → B * ∑ i, |y i| < U →
    (∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) →
    ∃ (t : ι → ℕ) (w : ι → ι → ℤ), (∀ b, t b < U) ∧ (Matrix.of fun b i => t b * y i + U * w b i).det ≠ 0 ∧
      (∀ b i, |((t b * y i + U * w b i : ℤ) : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))) ∧
      ∀ b i, |w b i| ≤ |y i| + (Fintype.card ι + 1) ^ 2

def w799791 : Prop := w873464 → w198181
def w807609 : Prop := w198181 → w528128

end Arithmetic.submoduleMatrix.Core
end

/- P.M99496 -/
section
open Complex Finset
open scoped Real
open Arithmetic.submoduleMatrix.Core

namespace Arithmetic.submoduleMatrix.v973028

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
noncomputable def w488119 (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) U).filter (· ∈ Λ)

theorem w094646 {v : ι → ℤ} :
    v ∈ w488119 Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [w488119, Fintype.mem_piFinset]

def w698263 (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i)  %  U

omit [Fintype ι] in
theorem w295094 (U : ℕ) (w v : ι → ℤ) :
    w698263 U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [w698263, Int.emod_def]

theorem w259996 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ} (hw : w ∈ Λ)
    (hvAux : v ∈ w488119 Λ U) : w698263 U w v ∈ w488119 Λ U := by
  rw [w094646] at hvAux ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [w295094]
  exact Λ.sub_mem (Λ.add_mem hvAux.2 hw) (hΛ _)

theorem w783823 {w v : ι → ℤ} (hvAux : v ∈ w488119 Λ U) :
    w698263 U (-w) (w698263 U w v) = v := by
  rw [w094646] at hvAux
  funext i
  simp only [w698263, Pi.neg_apply]
  rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (hvAux.1 i).1 (hvAux.1 i).2]

theorem w416750 {w v : ι → ℤ} (hvAux : v ∈ w488119 Λ U) :
    w698263 U w (w698263 U (-w) v) = v := by
  rw [w094646] at hvAux
  funext i
  simp only [w698263, Pi.neg_apply]
  rw [Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt (hvAux.1 i).1 (hvAux.1 i).2]

noncomputable def w774099 (U : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * n / U)

theorem w724955 (U : ℕ) (a b : ℤ) : w774099 U (a + b) = w774099 U a * w774099 U b := by
  simp only [w774099, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem w026906 (hU : U ≠ 0) (a q : ℤ) : w774099 U (a - U * q) = w774099 U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [w774099, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, w774099]

theorem w854303 (hU : U ≠ 0) {m : ℤ} (h : w774099 U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    have := (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : m = n * U := by exact_mod_cast h3
  exact ⟨n, by rw [h4, mul_comm]⟩

theorem w614546 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (μ w : ι → ℤ)
    (hw : w ∈ Λ) (w953384 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * w698263 U w v i) = S :=
    Finset.sum_nbij' (w698263 U w) (w698263 U (-w)) (fun v hvAux => w259996 hU hΛ hw hvAux)
      (fun v hvAux => w259996 hU hΛ (neg_mem hw) hvAux) (fun v hvAux => w783823 hvAux)
      (fun v hvAux => w416750 hvAux) (fun v _ => rfl)
  have hshift : S = w774099 U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * w698263 U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [w295094, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, w026906 hU.ne', w724955, mul_comm]
  have hNeA : w774099 U (∑ i, μ i * w i) ≠ 1 := fun h => w953384 (w854303 hU.ne' h)
  have h0 : (1 - w774099 U (∑ i, μ i * w i)) * S = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hNeA))

noncomputable def w977007 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  Complex.exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

theorem w236794 (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, w977007 U c v i ^ μ i
      = w774099 U (∑ i, μ i * v i) * Complex.exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [w977007, ← Complex.exp_int_mul, ← Complex.exp_sum, w774099, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w980201 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : w473657 Λ U B) (c : ι → ℝ) (μ : ι → ℤ) (hμ : ∀ i, |μ i| ≤ B) :
    ∑ v ∈ w488119 Λ U, ∏ i, w977007 U c v i ^ μ i
      = if μ = 0 then ((w488119 Λ U).card : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, μ i * w i := by
      by_contra hcon
      push Not at hcon
      exact h (hSpanGtWithLp μ hμ hcon)
    simp only [w236794, ← Finset.sum_mul, w614546 hU hΛ μ w hw hnd, zero_mul]

theorem w762069 {α : Type} (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : w473657 Λ U B) (c : ι → ℝ) (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ)
    (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ w488119 Λ U, ∏ i, ∑ p ∈ T i, a i p * w977007 U c v i ^ d p
      = (w488119 Λ U).card * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  have h := w980201 hU hΛ hSpanGtWithLp c (fun i => d (x i)) hx'
  rw [h, Finset.prod_ite_zero]
  have hiff : ((fun i => d (x i)) = 0) ↔ ∀ i ∈ Finset.univ, d (x i) = 0 := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

omit [Fintype ι] in
theorem w986202 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (w977007 U c v i) = (w977007 U c v i)⁻¹ := by
  rw [w977007, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

omit [Fintype ι] in
theorem w687218 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : w977007 U c v i ≠ 0 :=
  Complex.exp_ne_zero _

def w687682 (p : ℕ × ℕ) : ℤ := p.1 - p.2

theorem w937260 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B) : |w687682 p| ≤ B := by
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [w687682]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem w499837 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ w687682 p := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, w687682, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem w592660 (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if w687682 p = 0 then (1 : ℂ) else 0) = B := by
  rw [Finset.sum_product, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
  · simp
  · intro k hk
    simp [w687682, sub_eq_zero, Finset.sum_ite_eq, hk]

def w754792 (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

def w789032 (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

theorem w441704 {p : ℕ × ℕ} (hp : p ∈ w754792 B) :
    |w687682 p| ≤ B := by
  simp only [w754792, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [w687682]

theorem w607432 (hB : 0 < B) (w : ℂ) :
    ∑ p ∈ w754792 B, w789032 p * w ^ w687682 p = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [w754792, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [w789032, w687682, hB.ne', zpow_neg, zpow_natCast, inv_pow]
  ring

theorem w036313 (hB : 0 < B) :
    (∑ p ∈ w754792 B, if w687682 p = 0 then w789032 p else 0) = 2 := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [w754792, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [w789032, w687682, hB.ne']

theorem w073116 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ) = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    have := geom_sum_mul w B
    linear_combination -this
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← Complex.normSq_mul, h1, ← Complex.mul_conj, map_sub, map_one, map_pow, hw]
  linear_combination h2

theorem w176852 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (hSpanGtWithLp : w473657 Λ U B)
    (c : ι → ℝ) :
    ∑ v ∈ w488119 Λ U, ∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)
      = (w488119 Λ U).card * (B : ℝ) ^ Fintype.card ι := by
  have h := w762069 hU hΛ hSpanGtWithLp c (fun _ => range B ×ˢ range B) (fun _ _ => (1 : ℂ))
    w687682 (fun _ _ hp => w937260 hp)
  simp only [one_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod,
    w499837 (w986202 U c _ _) (w687218 U c _ _)]
  rw [h, w592660, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

theorem w553114 (hU : 0 < U) (hB : 0 < B) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : w473657 Λ U B) (c : ι → ℝ) (j : ι) [DecidableEq ι] :
    ∑ v ∈ w488119 Λ U,
        (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) * normSq (1 - w977007 U c v j)
      = (w488119 Λ U).card * ∏ i, (if i = j then (2 : ℝ) else B) := by
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then w754792 B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then w789032 p else 1
  have hd : ∀ i, ∀ p ∈ T i, |w687682 p| ≤ B := by
    intro i p hp
    by_cases hij : i = j
    · simp only [T, hij, ↓reduceIte] at hp
      exact w441704 hp
    · simp only [T, hij, ↓reduceIte] at hp
      exact w937260 hp
  have h := w762069 hU hΛ hSpanGtWithLp c T a w687682 hd
  have split : ∀ v, (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) * normSq (1 - w977007 U c v j)
      = ∏ i, (if i = j then normSq (∑ k ∈ range B, w977007 U c v i ^ k) * normSq (1 - w977007 U c v i)
          else normSq (∑ k ∈ range B, w977007 U c v i ^ k)) := by
    intro v
    have e : ∏ i, (if i = j then normSq (1 - w977007 U c v i) else 1) = normSq (1 - w977007 U c v j) := by
      simp
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have factor : ∀ v i, (((if i = j then normSq (∑ k ∈ range B, w977007 U c v i ^ k) * normSq (1 - w977007 U c v i)
          else normSq (∑ k ∈ range B, w977007 U c v i ^ k)) : ℝ) : ℂ)
        = ∑ p ∈ T i, a i p * w977007 U c v i ^ w687682 p := by
    intro v i
    by_cases hij : i = j
    · simp only [T, a, hij, ↓reduceIte]
      rw [w073116 (w986202 U c _ _) (w687218 U c _ _),
        w607432 hB]
    · simp only [T, a, hij, ↓reduceIte, one_mul]
      exact w499837 (w986202 U c _ _) (w687218 U c _ _) B
  apply Complex.ofReal_injective
  simp_rw [split]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, factor]
  rw [h, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · simp only [T, a, hij, ↓reduceIte]
    rw [w036313 hB]
    norm_num
  · simp only [T, a, hij, ↓reduceIte]
    rw [w592660]
    norm_num

theorem w626526 (t : ℝ) :
    16 * (t - round t) ^ 2 ≤ normSq (1 - Complex.exp (↑(2 * π * t) * I)) := by
  have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hnorm : normSq (1 - Complex.exp (↑(2 * π * t) * I)) = 2 - 2 * Real.cos (2 * π * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + ((round t : ℤ) : ℝ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  have w309689 : Real.cos (2 * π * (t - round t)) = 1 - 2 * Real.sin (π * (t - round t)) ^ 2 := by
    rw [show 2 * π * (t - round t) = 2 * (π * (t - round t)) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (t - round t))
  have hsq : Real.sin (π * (t - round t)) ^ 2 = Real.sin (π * |t - round t|) ^ 2 := by
    rcases abs_choice (t - round t) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have w168821 : 2 * |t - round t| ≤ Real.sin (π * |t - round t|) := by
    have h1 := Real.mul_le_sin (x := π * |t - round t|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg (t - round t)])
    have h2 : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by
      field_simp
    linarith
  have h0 : 0 ≤ 2 * |t - round t| := by positivity
  rw [hnorm, hcos, w309689, hsq]
  nlinarith [mul_le_mul w168821 w168821 h0 (h0.trans w168821), sq_abs (t - round t)]

theorem w702772 {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v) (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) :
    ∃ v ∈ s, f v ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, w178193⟩ : ∃ v ∈ s, 0 < P v := by
    by_contra h'
    push Not at h'
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos h'))
  have hlt : 0 < ∑ v ∈ s, P v * (f v - t) :=
    Finset.sum_pos' (fun v hvAux => mul_nonneg (hP v hvAux) (sub_pos.mpr (hcon v hvAux)).le)
      ⟨v₀, hv₀, mul_pos w178193 (sub_pos.mpr (hcon v₀ hv₀))⟩
  have e : ∑ v ∈ s, P v * (f v - t) = ∑ v ∈ s, P v * f v - t * ∑ v ∈ s, P v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith

theorem w416007 [DecidableEq ι] (B : ℝ) (j : ι) :
    B * ∏ i, (if i = j then (2 : ℝ) else B) = 2 * B ^ Fintype.card ι := by
  have e1 : ∏ i, (if i = j then (2 : ℝ) else B) = 2 * ∏ i ∈ Finset.univ.erase j, B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then (2 : ℝ) else B) (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have e2 : B ^ Fintype.card ι = B * ∏ i ∈ Finset.univ.erase j, B := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ => B) (Finset.mem_univ j), Finset.prod_const,
      Finset.card_univ]
  rw [e1, e2]
  ring

end Arithmetic.submoduleMatrix.v973028

theorem Arithmetic.submoduleMatrix.v973028.w334263 : Arithmetic.submoduleMatrix.Core.w873464 := by
  intro ι _ Λ U B hU hB hΛ hSpanGtWithLp c
  classical
  have hIdealEqPosOfNeZero : 0 < (w488119 Λ U).card :=
    Finset.card_pos.mpr ⟨0, w094646.mpr ⟨fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hU⟩, Λ.zero_mem⟩⟩
  have w633376 : (0 : ℝ) < B := by exact_mod_cast hB
  have hInfinitePlaceEq_2 : (0 : ℝ) < U := by exact_mod_cast hU
  have hA := w176852 (ι := ι) (B := B) hU hΛ hSpanGtWithLp c
  have w883164 : ∑ v ∈ w488119 Λ U, (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) *
        ∑ j, normSq (1 - w977007 U c v j)
      = ∑ j : ι, ((w488119 Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => w553114 hU hB hΛ hSpanGtWithLp c j
  have hsum : ∑ v ∈ w488119 Λ U, (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) *
        ∑ j, normSq (1 - w977007 U c v j)
      ≤ (2 * Fintype.card ι / B) *
        ∑ v ∈ w488119 Λ U, ∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k) := by
    rw [w883164, hA]
    have hmul : (B : ℝ) * ∑ j : ι, ((w488119 Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B)
        = 2 * Fintype.card ι * ((w488119 Λ U).card * (B : ℝ) ^ Fintype.card ι) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl
        (g := fun _ => 2 * ((w488119 Λ U).card : ℝ) * (B : ℝ) ^ Fintype.card ι)
        (fun j _ => by linear_combination ((w488119 Λ U).card : ℝ) * w416007 (B : ℝ) j)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff w633376.ne']
    linarith [hmul]
  obtain ⟨v, w910205, hvAux⟩ := w702772 (w488119 Λ U)
    (fun v => ∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k))
    (fun v => ∑ j, normSq (1 - w977007 U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => Finset.prod_nonneg fun i _ => normSq_nonneg _)
    (by rw [hA]; exact mul_pos (by exact_mod_cast hIdealEqPosOfNeZero) (pow_pos w633376 _)) hsum
  rw [w094646] at w910205
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem w910205.2 (hΛ _), fun i => ?_⟩
  have hle : normSq (1 - w977007 U c v i) ≤ ∑ j, normSq (1 - w977007 U c v j) :=
    Finset.single_le_sum (f := fun j => normSq (1 - w977007 U c v j)) (fun j _ => normSq_nonneg _)
      (Finset.mem_univ i)
  have exp148 : 16 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)) ^ 2 ≤ 2 * Fintype.card ι / B :=
    le_trans (w626526 ((v i : ℝ) / U - c i)) (hle.trans hvAux)
  have ext2 : (0 : ℝ) ≤ Fintype.card ι / B := by positivity
  have habs : |2 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    have e : 2 * (Fintype.card ι : ℝ) / B = 2 * (Fintype.card ι / B) := by ring
    nlinarith
  rw [abs_mul, abs_two] at habs
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = |(U : ℝ) * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| := by
        congr 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ = U * |(v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)| := by
        rw [abs_mul, abs_of_pos hInfinitePlaceEq_2]
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        gcongr
        linarith
end

/- P.M85327 -/
section
namespace Arithmetic.submoduleMatrix.v973028

open Arithmetic.submoduleMatrix.Core

theorem w495598 : w799791 := by
  intro hD ι _ _ Λ U B hU hB w432405 hN
  set M := Fintype.card ι
  set r : ℝ := √((M : ℝ) / B)
  have key := fun b : ι => hD ι Λ U B hU hB w432405 hN (fun i => if i = b then (M : ℝ) * r else 0)
  choose v w973153 hv0Aux using key
  have hvAux : ∀ b i, |(v b i : ℝ) - U * (if i = b then (M : ℝ) * r else 0)| ≤ U * (r / 2) := hv0Aux
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hoff : ∀ b i, i ≠ b → |(v b i : ℝ)| ≤ U * (r / 2) := by
    intro b i hib
    simpa only [hib, ite_false, mul_zero, sub_zero] using hvAux b i
  have hdiag : ∀ b, U * (M * r) - |(v b b : ℝ)| ≤ U * (r / 2) := by
    intro b
    have hd : |(v b b : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using hvAux b b
    have h2 := abs_sub_abs_le_abs_sub (U * (M * r) : ℝ) (v b b)
    rw [abs_sub_comm] at h2
    rw [abs_of_nonneg (by positivity)] at h2
    linarith
  refine ⟨v, w973153, ?_, ?_⟩
  · have hA : ((Matrix.of v).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro k
      simp only [Matrix.map_apply, Matrix.of_apply, Real.norm_eq_abs]
      have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨k⟩
      have hMr : (0 : ℝ) < r := Real.sqrt_pos.mpr (by positivity)
      have hsum : ∑ j ∈ Finset.univ.erase k, |(v k j : ℝ)|
          ≤ ((Finset.univ.erase k).card : ℝ) * (U * (r / 2)) := by
        rw [← nsmul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro j hj
        exact hoff k j (Finset.ne_of_mem_erase hj)
      have hcard : ((Finset.univ.erase k).card : ℝ) + 1 = M := by
        exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ k)
      have hcardA : ((Finset.univ.erase k).card : ℝ) = M - 1 := by linarith
      rw [hcardA] at hsum
      have w931902 : (0 : ℝ) < M := by exact_mod_cast hM
      have w141756 : 0 < (U : ℝ) * M * r := by positivity
      have := hdiag k
      nlinarith
    intro h0
    apply hA
    rw [← Int.cast_det, h0, Int.cast_zero]
  · intro b i
    have w126757 : 0 ≤ (U : ℝ) * r := by positivity
    by_cases hib : i = b
    · subst hib
      have hd : |(v i i : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using hvAux i i
      have h2 := abs_sub_abs_le_abs_sub (v i i : ℝ) (U * (M * r))
      rw [abs_of_nonneg (show (0 : ℝ) ≤ U * (M * r) by positivity)] at h2
      nlinarith
    · have := hoff b i hib
      have w141756 : 0 ≤ (U : ℝ) * M * r := by positivity
      nlinarith

end Arithmetic.submoduleMatrix.v973028
end

/- P.M35996 -/
section
namespace Arithmetic.V.w618655
variable {G G' : ℕ → ℕ}

namespace ValH

theorem w188650 (h : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem valStrictBd2 (h : ValH G) (b : ℕ) : b < G b := by have := h.w188650 b; omega

theorem w877084 (h : ValH G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.valStrictBd2 (G^[i] b); omega

theorem w016201 (h : ValH G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.w877084 i b)

theorem w324033 (h : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.w016201 k b'))

theorem up (h : ValH G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.w324033 hij le_rfl)

theorem w738684 (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem derivle (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.w738684 (by omega) (by omega)

theorem w089393 (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.w738684 (by omega) (by omega)

theorem mulLeMax (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.w738684 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem addmem (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.w738684 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem v435866 (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.derivle hx hx)

theorem v073861 (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem w907279 (h : ValH G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.w324033 le_rfl hx

theorem w397981 (h : ValH G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.w738684 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.w738684 (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem w001703 (h : ValH G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.derivle (le_trans (by norm_num) (h.w397981 b)) (le_trans (by norm_num) (h.w397981 b))

theorem iterate (h : ValH G) {i : ℕ} (hi : 0 < i) : ValH G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.w324033 (i := 1) hi le_rfl)⟩

theorem w519721 (h : ValH G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b := h.w324033 hn le_rfl

theorem w111181 (h : ValH G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.w519721 (h.up (h.derivle (le_trans (by norm_num) (h.w397981 b))
    (le_trans (by omega) (h.w397981 b))) (by norm_num))

theorem w464388 (h : ValH G) (b : ℕ) : G b ≤ jump G b := h.w111181 (i := 0) (by norm_num) b

theorem jump (h : ValH G) : ValH (jump G) :=
  ⟨fun _ _ hb => h.w324033 (h.w324033 le_rfl hb) hb, fun b => (h.2 b).trans (h.w464388 b)⟩

theorem w812168 (h : ValH G) (i : ℕ) : ValH (w618655.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump

theorem w375972 (h : ValH G) (i j b : ℕ) : w618655.jump^[i] G b ≤ w618655.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.w812168 _).w464388 b)

theorem w598163 (h : ValH G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.w907279 k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem w230601 (h : ValH G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ w618655.jump G b := by
  refine (h.w907279 99 (h.w598163 99 h₀ hx)).trans (h.w519721 ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.addmem hn (h.up (le_trans (by norm_num) (h.w397981 b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mulLeMax (h.up (le_trans (by norm_num) (h.w397981 b)) (by norm_num)) h₁
  omega

theorem w059522 (h : ValH G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem facBd2 (h : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.w324033 (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end ValH

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem v383889.lift {i : ℕ} (h : v383889 (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.w111181 (i := 1) (by norm_num) b).trans
    ((h.1.w375972 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem w174552 : w648276 := fun _ h =>
  ⟨h.valStrictBd2, fun i => h.iterate i.succ_pos, h.jump, fun _ _ _ _ => h.w324033, fun _ _ _ _ hx hy =>
    ⟨h.addmem hx hy, h.mulLeMax hx hy, h.derivle hx hy, h.w089393 hx, h.v435866 hx, h.v073861 hx⟩, h.w001703,
    fun _ _ _ => h.w230601, fun i _ hij => h.w059522 i (h.facBd2 hij), fun _ hi => h.w111181 hi,
    fun i j => ⟨h, h.w375972 i j⟩, fun _ _ hj => ⟨hj.lift, h.jump, hj.2⟩⟩

end Arithmetic.V.w618655
end

/- P.M05745 -/
section
namespace Arithmetic.V.w618655.MatFld

private theorem w758337 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem cardBd9 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 2 * b ≤ G b := by
  nlinarith [w758337 hG b]

private theorem w496146 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have w547274 : ∀ l c, c ≤ G^[l] c := by
    intro l
    induction l with
    | zero => exact fun c => le_rfl
    | succ l ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans (by linarith [cardBd9 hG (G^[l] c)])
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (w547274 l b)

private theorem w206277 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : (b + 2) ^ 8 ≤ G^[2] b := by
  have h1 := w758337 hG b
  have h4 : 4 ≤ G b + 2 := by
    have : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  calc (b + 2) ^ 8 = ((b + 2) ^ 2) ^ 4 := by ring
    _ ≤ (G b + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) h4
    _ ≤ G^[2] b := hG.2 (G b)

private theorem w545739 (b : ℕ) : 16 * (b + 2) ^ 4 ≤ (b + 2) ^ 8 := by
  have h : 2 ^ 4 ≤ (b + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 16 * (b + 2) ^ 4 ≤ (b + 2) ^ 4 * (b + 2) ^ 4 := Nat.mul_le_mul_right _ h
    _ = (b + 2) ^ 8 := by ring

private theorem w140807 {B : ℕ} (hB : 2 ≤ B) (c : ℕ)
    (hc : c ≤ 12 * B ^ 3 + 4 * B ^ 2 + 8 * B + 1) : c ≤ 16 * B ^ 4 := by
  have h3 : 2 * B ^ 3 ≤ B ^ 4 := by
    rw [pow_succ B 3]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hB)
  have h2 : 2 * B ^ 2 ≤ B ^ 3 := by
    rw [pow_succ B 2]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hB)
  have h1 : 2 * B ≤ B ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hB
  omega

private theorem w353570 {G : ℕ → ℕ} (hG : ValH G) (b c : ℕ)
    (hc : c ≤ 12 * (b + 2) ^ 3 + 4 * (b + 2) ^ 2 + 8 * (b + 2) + 1) : c ≤ G^[2] b :=
  (w140807 (by omega) c hc).trans ((w545739 b).trans (w206277 hG b))

theorem w409695 {G G' : ℕ → ℕ} (hGG' : Lift G G') (d N n k a a' κ E : ℕ) :
    d * (E + E * N + κ * a') ≤ G' (d + N + n + k + a + a' + κ + E) := by
  set S := d + N + n + k + a + a' + κ + E
  refine (w353570 hGG'.1 S _ ?_).trans
    ((w496146 hGG'.1 (by norm_num : 2 ≤ 99) S).trans (hGG'.2 S))
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  calc d * (E + E * N + κ * a')
      ≤ (S + 2) * ((S + 2) + (S + 2) * (S + 2) + (S + 2) * (S + 2)) := by gcongr
    _ ≤ 12 * (S + 2) ^ 3 + 4 * (S + 2) ^ 2 + 8 * (S + 2) + 1 := by ring_nf; omega

theorem w289940 {G G' : ℕ → ℕ} (hGG' : Lift G G') (d N n k a a' κ E s w040448 : ℕ)
    (hAddBound_22 : w040448 ≤ G (d + a' + (d * (E + E * N) + κ + 1) + s)) :
    1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) + w040448 ≤ G' (d + N + n + k + a + a' + κ + E + s) := by
  obtain ⟨hG, hlift⟩ := hGG'
  set S := d + N + n + k + a + a' + κ + E
  set T := S + s
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hk : k ≤ S + 2 := by omega
  have ha : a ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  have hx : d + a' + (d * (E + E * N) + κ + 1) + s ≤ G^[2] T := by
    refine w353570 hG T _ ?_
    have hd' : d ≤ T + 2 := by omega
    have hN' : N ≤ T + 2 := by omega
    have hEImpl : E ≤ T + 2 := by omega
    calc d + a' + (d * (E + E * N) + κ + 1) + s
        ≤ (T + 2) + (T + 2) + ((T + 2) * ((T + 2) + (T + 2) * (T + 2)) + (T + 2) + 1) +
          (T + 2) := by gcongr <;> omega
      _ ≤ 12 * (T + 2) ^ 3 + 4 * (T + 2) ^ 2 + 8 * (T + 2) + 1 := by ring_nf; omega
  have w026999 : w040448 ≤ G^[3] T := by
    rw [Function.iterate_succ_apply']
    exact hAddBound_22.trans (hG.1 hx)
  have hrestA : 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) ≤ G^[3] T := by
    refine (w353570 hG S _ ?_).trans (((hG.1.iterate 2) (by omega : S ≤ T)).trans
      (w496146 hG (by norm_num) T))
    calc 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
          d * (k + (E * N + κ * a' + k) + E)
        ≤ 1 + (S + 2) * ((S + 2) + (S + 2)) + (2 * (S + 2) * ((S + 2) + 1) + (S + 2) + (S + 2) +
          (S + 2) + (S + 2) * ((S + 2) + (S + 2) + 1)) + (S + 2) * ((S + 2) +
          ((S + 2) * (S + 2) + (S + 2) * (S + 2) + (S + 2)) + (S + 2)) := by gcongr
      _ ≤ 12 * (S + 2) ^ 3 + 4 * (S + 2) ^ 2 + 8 * (S + 2) + 1 := by ring_nf; omega
  have h4 : G^[3] T + G^[3] T ≤ G^[4] T := by
    rw [Function.iterate_succ_apply' G 3]
    linarith [cardBd9 hG (G^[3] T)]
  exact (by omega : _ ≤ G^[4] T).trans ((w496146 hG (by norm_num : 4 ≤ 99) T).trans
    (hlift T))

end Arithmetic.V.w618655.MatFld
end

/- P.M74125 -/
section
namespace Arithmetic.V.w850248

open MvPolynomial

theorem w207820 : w248227 := by
  intro K _ _ κ ι _ T hT
  let _ : Algebra (MvPolynomial ι κ) K := (aeval T : MvPolynomial ι κ →ₐ[κ] K).toRingHom.toAlgebra
  have hmapAux : ∀ p, algebraMap (MvPolynomial ι κ) K p = aeval T p := fun _ => rfl
  have _ : IsScalarTower κ (MvPolynomial ι κ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hmapAux, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial ι κ) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have halg : ∀ x : K, IsAlgebraic (MvPolynomial ι κ) x := by
    intro x
    have hS := hT.isAlgebraic
    rw [Algebra.adjoin_range_eq_range_aeval] at hS
    obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
    have hsurj : Function.Surjective (aeval T : MvPolynomial ι κ →ₐ[κ] K).rangeRestrict :=
      AlgHom.rangeRestrict_surjective _
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => hsurj (p.coeff n))
    refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
    have hcomp : (algebraMap (aeval T : MvPolynomial ι κ →ₐ[κ] K).range K).comp
        ((aeval T : MvPolynomial ι κ →ₐ[κ] K).rangeRestrict : MvPolynomial ι κ →+* _) =
        algebraMap (MvPolynomial ι κ) K := rfl
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
    erw [hq]
    rw [← Polynomial.aeval_def, hpx]
  have _ : Algebra.IsAlgebraic (MvPolynomial ι κ) K := ⟨halg⟩
  let _ : Algebra (FractionRing (MvPolynomial ι κ)) K := FractionRing.liftAlgebra (MvPolynomial ι κ) K
  have _ : IsScalarTower (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial ι κ) K
  have _ : CharZero (FractionRing (MvPolynomial ι κ)) := (algebraMap (FractionRing (MvPolynomial ι κ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι κ)) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)))
  have _ : Algebra.FormallyEtale (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial ι κ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial ι κ)) K := Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial ι κ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) K
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale κ (MvPolynomial ι κ) K
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis κ ι)
  have w108647 : ∀ j, b j = KaehlerDifferential.D κ K (T j) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, hmapAux, aeval_X]
  refine ⟨fun i => Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D κ K)),
    fun i x hx => ?_, fun i j => ?_⟩
  · change (b.coord i).compDer (KaehlerDifferential.D κ K) (algebraMap κ K ⟨x, hx⟩) = 0
    exact Derivation.map_algebraMap _ _
  · change b.coord i (KaehlerDifferential.D κ K (T j)) = _
    rw [← w108647, b.coord_apply, b.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

end Arithmetic.V.w850248
end
