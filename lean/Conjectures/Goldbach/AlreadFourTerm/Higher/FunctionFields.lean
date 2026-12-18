import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M37211 -/
section
noncomputable section
namespace Arithmetic.V.w972680
open MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)

theorem w739345 {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
    ∃ F : Finset K, E ⊆ F ∧ (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
  refine ⟨E ∪ E.image (·⁻¹), Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hE y h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact inv_ne_zero (hE z hz)
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hz

theorem w015394 {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have hL1Aux : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have w507358 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * w507358 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * hL1Aux - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem w276559 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem w210538 : w029952 := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, oneLeExpExp, hT, hη, hrk, hstepA, w546134⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, w939007, hW, hW', hminAux, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      w693344 X.D (η (par β)) * η (par β) (pos β) * n = -(w693344 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (hstepA β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du w069959 w496664 w561340 hP using hex
  obtain ⟨a₀, w519931, ha₀, ha₀', hsub⟩ : ∃ a₀ w519931 : X.K, a₀ ≠ 0 ∧ w519931 ≠ 0 ∧ a₀ - w519931 = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, w986815, w114290⟩ := w739345
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => w693344 X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image w069959 ∪ {w930919 c X.T ϑ (Polynomial.derivative W), a₀, w519931}) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · rcases Finset.mem_union.1 hy with hy | hy
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη p.1).2.1 p.2
            · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη β).1
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
            exact w496664 β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact w561340 β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have w533116 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have w807409 : ∀ β, (w693344 X.D (η β))⁻¹ ∈ F₀ := fun β => w114290 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have w222514 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => w114290 _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have w381798 : ∀ β, (w069959 β)⁻¹ ∈ F₀ := fun β => w114290 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have w044787 : (w930919 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    w114290 _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have w714634 : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have w251055 : w519931 ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have w730356 : ∀ p r, w930919 c X.T ϑ (p * Polynomial.C r) = w930919 c X.T ϑ p * w021680 c X.T r := fun p r => by
    simp only [w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, w487927, w065205⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, w021680 c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), w730356, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = w021680 c X.T dl ∨ y = (w021680 c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, w584841, w250628, w103686, hF0, w515877⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (w021680 c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = w021680 c X.T dl ∨ y = (w021680 c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact w986815 y h
      · exact w487927
      · exact inv_ne_zero w487927
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (w114290 y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have w298783 : ∀ f : {y // y ∈ F}, ∃ p, w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    intro f
    rcases w103686 f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := w065205 ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (w021680 c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ w487927]
      simp only [w930919, Polynomial.eval₂_one]
  choose el w298783 using w298783
  let 𝓜 : BinGauss γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, w515877 f.1 f.2⟩
      fr := fun β i => ⟨η β i, w584841 _ (w533116 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, w584841 _ (w222514 β)⟩
      u' := fun β => ⟨(w069959 β)⁻¹, w584841 _ (w381798 β)⟩
      primrecGtUnpair2 := fun β => ⟨(w693344 X.D (η β))⁻¹, w584841 _ (w807409 β)⟩
      monic := ⟨w939007, fun _ => Polynomial.monic_X⟩
      w768924 := fun β => (hη β).2.2
      w947049 := hrk
      step := fun β h => ⟨(hstepA β h).1, fun i hi => Subtype.ext ((hstepA β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, w584841 _ w044787⟩
  have hidAux : v359278 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun oneLeExpExp i, ?_, ?_⟩
    · show (w693344 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [oneLeExpExp]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, w015394 (hη β).1 (hη (par β)).1 (w496664 β) (w561340 β) h3⟩
      · show (du β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (w496664 β)
      · show (w069959 β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (w561340 β)
  have w275217 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      w094771 (v064536 c) c' → IsUnit (w021680 c' T' 𝓜.dl) → w930919 c' T' Θ 𝓜.W = 0 →
      (∀ f, w021680 c' T' 𝓜.dl * v' f = w930919 c' T' Θ (𝓜.el f)) →
      w094771 (v064536 (w159130 c X.T ϑ Subtype.val)) (w159130 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' w939007 hminAux hW w298783 (free X.K X.κ γ (Fin X.s) c X.T w275217 X.basis.1 S c' T' hc') hunit hΘ hv'
  let mulBd : {y // y ∈ F} := ⟨a₀, w584841 _ w714634⟩
  let sa' : {y // y ∈ F} := ⟨w519931, w584841 _ w251055⟩
  let constantCoeffEqAdd : {y // y ∈ F} := ⟨(w021680 c X.T dl)⁻¹, w250628⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, w487927, hW, w298783, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') hidAux
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨mulBd, sa', constantCoeffEqAdd, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hsatAux := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hsatAux (MvPolynomial.X (Sum.inr (some mulBd)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [v064536, RingHom.mem_ker, map_sub, aeval_X, w159130, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := hsatAux (MvPolynomial.X (Sum.inr (some constantCoeffEqAdd)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [v064536, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← w276559]
      exact sub_eq_zero.2 (inv_mul_cancel₀ w487927))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← w276559] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hsatAux hidAux).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := w546134 β
    exact ⟨β', π, h⟩

end Arithmetic.V.w972680
end
end

/- P.M50913 -/
section
noncomputable section
namespace Arithmetic.V.w972680
open MvPolynomial

theorem w075381 {K : Type} [Field K] [CharZero K] {E : IntermediateField ℚ K} {τ : Type} [Fintype τ]
    (D : Derivation ℚ K K) (hD : ∀ y ∈ E, D y = 0) (x : τ → K) (P : MvPolynomial τ E) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hD _ a.2]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have aux : ∑ j, D (x j) * aeval x (pderiv j (X i : MvPolynomial τ E)) = D (x i) := by
      classical
      rw [Finset.sum_eq_single i]
      · simp [pderiv_X]
      · intro j _ hj
        simp [pderiv_X, Pi.single_apply, Ne.symm hj]
      · simp
    have e : ∀ j, D (x j) * ((aeval x) p * (aeval x) ((pderiv j) (X i)) + x i * (aeval x) ((pderiv j) p)) =
        aeval x p * (D (x j) * aeval x (pderiv j (X i : MvPolynomial τ E))) + x i * (D (x j) * aeval x (pderiv j p)) := fun j => by
      ring
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, aux]
    ring

private theorem w110889Aux50913 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : w693344 D u ≠ 0) (i : Fin s) : u i ≠ 0 := by
  intro h0
  apply hu
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem w887317 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (η η' : Fin s → K) (i₀ : Fin s) (hη : w693344 D η ≠ 0) (existsCongr : w693344 D η' ≠ 0) (heq : ∀ i ≠ i₀, η' i = η i)
    (g : Option (Fin s) → K) (hg : ∀ a, ∑ j, g j * D a ((fun o : Option (Fin s) => o.elim (η' i₀) η) j) = 0) :
    w693344 D η' * η' i₀ * g none = -(w693344 D η * η i₀ * g (some i₀)) ∧ (g none = 0 → ∀ j, g j = 0) := by
  have hValueNonneg_21 := w110889Aux50913 D hη
  have hLtMin2 := w110889Aux50913 D existsCongr i₀
  set N : Matrix (Fin s) (Fin s) K := Matrix.of fun a i => D a (η i) / η i with hN
  set v : Fin s → K := fun a => D a (η' i₀) / η' i₀ with hvAux
  set h : Fin s → K := fun i => g (some i) * η i with hh
  have hmul : N.mulVec h = (-(g none * η' i₀)) • v := by
    funext a
    have := hg a
    rw [Fintype.sum_option] at this
    simp only [Option.elim] at this
    simp only [Matrix.mulVec, dotProduct, hN, hh, hvAux, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ∀ i, D a (η i) / η i * (g (some i) * η i) = g (some i) * D a (η i) := fun i => by
      field_simp [hValueNonneg_21 i]
    have e2 : g none * D a (η' i₀) = g none * η' i₀ * (D a (η' i₀) / η' i₀) := by
      field_simp [hLtMin2]
    simp only [e1]
    linear_combination this - e2
  have hcol : (Matrix.of fun a i => D a (η' i) / η' i) = N.updateCol i₀ v := by
    ext a i
    by_cases hi : i = i₀
    · subst hi; simp [hN, hvAux]
    · simp [hN, Matrix.updateCol_apply, hi, heq i hi]
  have w342205 : N.det = w693344 D η := rfl
  have hdet' : (N.updateCol i₀ v).det = w693344 D η' := by rw [← hcol]; rfl
  have hcrAux : (N.updateCol i₀ (N.mulVec h)).det = N.det * h i₀ := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  rw [hmul, Matrix.det_updateCol_smul, hdet', w342205] at hcrAux
  have hhi : h i₀ = g (some i₀) * η i₀ := rfl
  rw [hhi] at hcrAux
  refine ⟨by linear_combination -hcrAux, fun h0 j => ?_⟩
  have hz : N.mulVec h = 0 := by rw [hmul, h0]; simp
  have hz' := Matrix.eq_zero_of_mulVec_eq_zero (by rw [w342205]; exact hη) hz
  cases j with
  | none => exact h0
  | some i =>
    have := congrFun hz' i
    simp only [hh, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right (hValueNonneg_21 i)

theorem w355211 : w660794 := by
  intro hsep hint X γ c hκ η η' i₀ hη existsCongr heq
  have hDepPos_3 : ¬ AlgebraicIndependent X.κ (fun o : Option (Fin X.s) => o.elim (η' i₀) η) := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hκ] at hDepPos_3
  obtain ⟨P, hP0, j, hj⟩ := hsep _ X.K (Option (Fin X.s)) _ hDepPos_3
  obtain ⟨q, P', hq, hP'⟩ := hint X.K γ (Option (Fin X.s)) c P
  have hD : ∀ a, ∀ y ∈ IntermediateField.adjoin ℚ (Set.range c), X.D a y = 0 := fun a y hy =>
    X.vertical a y (hκ ▸ hy)
  have chain : ∀ a, ∑ j, aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv j P) *
      X.D a ((fun o : Option (Fin X.s) => o.elim (η' i₀) η) j) = 0 := fun a => by
    rw [← w075381 (X.D a) (hD a), hP0, map_zero]
  obtain ⟨hidAux, hzeroA⟩ := w887317 X.D η η' i₀ hη existsCongr heq _ chain
  have hx := hP' (fun o : Option (Fin X.s) => o.elim (η' i₀) η)
  have hnone : aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv none P) ≠ 0 :=
    fun h0 => hj (hzeroA h0 j)
  have hsome : aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv (some i₀) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hidAux
    exact hnone ((mul_eq_zero.mp hidAux).resolve_left
      (mul_ne_zero existsCongr (w110889Aux50913 X.D existsCongr i₀)))
  refine ⟨P', ?_, ?_, ?_, ?_⟩
  · rw [hx.1, hP0, mul_zero]
  · rw [hx.2]; exact mul_ne_zero hq hnone
  · rw [hx.2]; exact mul_ne_zero hq hsome
  · rw [hx.2, hx.2]; linear_combination q * hidAux

end Arithmetic.V.w972680
end
end

/- P.M27337 -/
section
noncomputable section
namespace Arithmetic.V.w972680

theorem w110889 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : w693344 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro hi
  apply h
  unfold w693344
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro a
  simp [hi]

theorem w287410 (X : v386368) (i : Fin X.s) : X.T i ≠ 0 := by
  intro h
  have hd := X.dual i i
  rw [h, map_zero] at hd
  simp at hd

theorem w858267 (X : v386368) : w693344 X.D X.T * ∏ i, X.T i = 1 := by
  have hdiag : (Matrix.of fun a i => X.D a (X.T i) / X.T i) = Matrix.diagonal fun i => (X.T i)⁻¹ := by
    ext a i
    by_cases h : a = i
    · subst h
      simp [X.dual]
    · simp [X.dual, h]
  unfold w693344
  rw [hdiag, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (w287410 X i)

def w522685 (X : v386368) (u : Fin X.s → X.K) (k : ℕ) : Fin X.s → X.K :=
  fun i => if (i : ℕ) < k then u i else X.T i

theorem w041782 (X : v386368) (u : Fin X.s → X.K) (π : Equiv.Perm (Fin X.s)) (k : ℕ) :
    w693344 X.D (w522685 X (u ∘ π) k) = (Matrix.of fun a i : Fin X.s => if (i : ℕ) < k then
      (Matrix.of fun a j => X.D a (u j) / u j) a (π i) else (Matrix.of fun a j => X.D a (X.T j) / X.T j) a i).det := by
  unfold w693344
  congr 1
  ext a i
  simp only [Matrix.of_apply, w522685, Function.comp_apply]
  split_ifs <;> rfl

def w572544 (X : v386368) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) :
    Option (B × Fin X.s) → Fin X.s → X.K
  | none => X.T
  | some (b, k) => w522685 X (ξ b ∘ π b) ((k : ℕ) + 1)

def w272374 {B : Type} {s : ℕ} : Option (B × Fin s) → Option (B × Fin s)
  | none => none
  | some (b, k) => if (k : ℕ) = 0 then none else some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)

def w881430 {B : Type} {s : ℕ} : Option (B × Fin s) → ℕ
  | none => 0
  | some (_, k) => (k : ℕ) + 1

def w748560 {B : Type} {s : ℕ} (hs : 0 < s) : Option (B × Fin s) → Fin s
  | none => ⟨0, hs⟩
  | some (_, k) => k

theorem w951475 : w027675 := by
  intro w046266 X hs B _ ξ hξ
  have hT : w693344 X.D X.T ≠ 0 := by
    intro h
    have h1 := w858267 X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => w046266 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, w693344 X.D (w572544 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show w693344 X.D (w522685 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [w041782]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, w572544 X ξ π, none, w272374, w881430, w748560 hs, rfl,
    w858267 X, fun o => ⟨hη o, w110889 (hη o), ?_⟩, rfl, ?_, ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · rintro (_ | ⟨b, k⟩) hNeA
    · exact absurd rfl hNeA
    · by_cases hk : (k : ℕ) = 0
      · have hp : w272374 (some (b, k)) = none := ite_eq_left hk
        rw [hp]
        refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
        have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
        show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        rw [ite_eq_right hlt]
      · have hp : w272374 (some (b, k)) =
            some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
        rw [hp]
        refine ⟨?_, fun i hi => ?_⟩
        · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
          omega
        · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
          show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
            if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
          by_cases h : (i : ℕ) < (k : ℕ) + 1
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  · intro b
    refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end Arithmetic.V.w972680
end
end

/- P.M80213 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.w972680

private theorem w914967 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b + 2 ≤ G b := by
  have := w914967 hG b; nlinarith

private theorem w220548 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (w424165 hG _))

private theorem w968506Aux80213 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem w587752Aux80213 {g g' : ℕ} (hg : g ≤ g') {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized g X y c w) : Sized g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => w968506Aux80213 hg (hS.size.1 j),
    fun l => w968506Aux80213 hg (hS.size.2.1 l), fun i => w968506Aux80213 hg (hS.size.2.2 i)⟩

private theorem w557432Aux80213 {K F : Type} [Field K] [Field F] (z : PtA K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [PtA.val, hx]

private theorem algMap2 {K F : Type} [Field K] [Field F] (z : PtA K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [w557432Aux80213 z hx, w557432Aux80213 z hx', w557432Aux80213 z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem v511997Aux80213 {K F : Type} [Field K] [Field F] (z : PtA K F) : z.val 1 = 1 := by
  rw [w557432Aux80213 z z.A.one_mem]; exact map_one z.φ

private theorem v767216Aux80213 {K F : Type} [Field K] [Field F] (z : PtA K F) : z.val 0 = 0 := by
  rw [w557432Aux80213 z z.A.zero_mem]; exact map_zero z.φ

private theorem v422543Aux80213 {K F : Type} [Field K] [Field F] (z : PtA K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := algMap2 z hx hx'
  rw [mul_inv_cancel₀ h0, v511997Aux80213, h, zero_mul] at this
  exact one_ne_zero this

private theorem w564911 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : w693344 d u = w850248.w965591 d u := by
  unfold w693344 w850248.w965591
  rw [← Matrix.det_transpose]; rfl


private theorem w258120 {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem w412850 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (hvAux : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := hvAux ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem w687410 (ext : w850248.w469660) (X : v386368) (E : Derivation ℚ X.K X.K)
    (hE : w850248.w186033 X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem w643046 {G : ℕ → ℕ} (hD : w617428 G) {g h : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, w854558 h y (d (c (j b)))) (hdT : ∀ i, w854558 h y (d (X.T i))) (x : X.K)
    (hx : w854558 h y x) : w854558 (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : v386368 :=
    { K := X.K, κ := gen (c ∘ j),
      w775708 := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := w412850 _ _ hS.top, s := X.s, T := X.T, basis := w258120 _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : Sized h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => w968506Aux80213 (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [w968506Aux80213 (by omega) (hS.size.1 l), w968506Aux80213 (by omega) (hS.size.2.1 l)],
        fun i => w968506Aux80213 (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc hdT x hx

set_option maxHeartbeats 1000000 in
theorem w144541 : w003817 := by
  intro choice w314268 minor ext G G' hL bGt hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n evalEqPoly T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have w912953 : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (w424165 hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (w424165 hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (w220548 hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [v511997Aux80213]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact w968506Aux80213 h1 (w354289 y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n evalEqPoly T₀ hT
  obtain ⟨w571516, w890316, -⟩ := bGt
  let E : w198150 := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, w854558 h y a → w854558 h y b → w854558 (G h) y (a * b) :=
    fun ha hb => (w571516 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, w854558 h y a → w854558 (G h) y a⁻¹ :=
    fun ha => (w571516 E _ _ _ ha ha).2.2.2.1
  have hdetAux : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, w854558 h y (M a b)) → w854558 (G h) y M.det :=
    fun M hc hM => (w890316 E _ _).2 M hc hM
  have hupAux : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → w854558 h y a → w854558 h' y a :=
    fun hh ha => w968506Aux80213 hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → w854558 h y (0 : X.K) := fun hh => w968506Aux80213 hh (w568469 y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → w854558 h y (1 : X.K) := fun hh => w968506Aux80213 hh (w354289 y)
  have c1 := w912953 (g + 2)
  have c2 := w912953 (G (g + 2))
  have c3A := w912953 (G (G (g + 2)))
  have ofNatH := w912953 (G (G (G (g + 2))))
  have ofNat2 := w912953 (G (G (G (G (g + 2)))))
  have dvdRflAlg := w912953 (G (G (G (G (G (g + 2))))))
  have dvdRflMk := w912953 (G (G (G (G (G (G (g + 2)))))))
  have htRkBd := w912953 (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : Sized (g + 2) X y c w := w587752Aux80213 (by omega) hS
  have hDx : ∀ i x, w854558 (g + 2) y x → w854558 (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := w914967 hG (g + 2); nlinarith
  have w223827 : ∀ a x, w854558 (G (g + 2)) y x → w854558 (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine w643046 hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have hderAux : ∀ (q : Fin k ⊕ Fin X.s) x, w854558 (g + 2) y x →
      w854558 (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact w223827 q x (hupAux (by omega) hx)
    · exact hupAux (by omega) (hDx q x hx)
  have hvAux : ∀ a i, w854558 (g + 2) y (ι (u a i)) := fun a i => hupAux (by omega) (hu a i)
  have hNormLeX : ∀ q a i, w854558 (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (hupAux (by omega) (hderAux q _ (hvAux a i))) (hinv (hupAux (by omega) (hvAux a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have w346771 : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      w854558 (G (G (G (G (G (g + 2)))))) y (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => hdetAux _ (by simp; omega) fun i i' => hNormLeX (.inr i') a (e (B' i))
  have hfull : ∀ a, w854558 (G (G (G (G (G (g + 2)))))) y (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => hdetAux _ (by simp; omega) fun i i' => hNormLeX i' a (e i)
  have w533221 : ∀ a, w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (w693344 evalEqPoly (u a)) :=
    fun a => by rw [w564911]; exact hcon (u a)
  have infPlace41 : ∀ a B' B₀, w854558 (G (G (G (G (G (G (G (g + 2)))))))) y
      (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (hupAux (by omega) (w346771 a B')) (hinv (w346771 a B₀))
  have hρ : ∀ a B₀, w854558 (G (G (G (G (G (G (G (g + 2)))))))) y
      (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (hupAux (by omega) (hfull a)) (hinv (w346771 a B₀))
  have hψs : w854558 (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have w977716 : ψ = w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (w693344 evalEqPoly (u a₀)))⁻¹ := by
      rw [w533221, mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [w977716]; exact hmul (hupAux (by omega) (hfull a₀)) (hinv (hupAux (by omega) (hlj a₀).2))
  have hpowA : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have hAlgebraMapMemO : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, w133511 (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : PtA X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        w850248.w965591 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ B') /
          w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := w314268 X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' hEImpl => w687410 ext X E' hEImpl)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, w430589, w146114, w773264⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))
      (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => hupAux (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => infPlace41 a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, w430589, fun x hx => hS.base ▸ w146114 x hx, ?_⟩
    intro _ F _ z hSA hyA w574023 v r hr w970961 hyv
    exact w773264 F z hSA hyA w574023 v r hr w970961 hyv
  choose Sf w430589 w146114 w773264 using hAlgebraMapMemO
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := w914967 hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) hpowA
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (w693344 evalEqPoly (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have w279961 : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (w430589 p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have e3A := Finset.card_union_le S I₀
    have hsq := w914967 hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have hPowBound_76 : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have w332441 : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) hPowBound_76
    nlinarith
  have mkHu := w912953 (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, w854558 (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact hupAux (by omega) ((w430589 p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hupAux (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact hupAux (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact hupAux (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact hupAux (by omega) (w346771 p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact hupAux (by omega) (hinv (w346771 p.1 p.2))
  have w495959 : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans w495959, fun x hx => hupAux w495959 (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact w146114 p x hp
  have w920820 : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have w763252 : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have w076482 : ∀ a, ι (w693344 evalEqPoly (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have w934791 : ∀ a B', w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have w612860 : ∀ a B', (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨v422543Aux80213 z w920820 w763252 hψ, fun v r hr w970961 a => ?_⟩
  have hfne : w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [w533221]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have hz0Aux : z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := v422543Aux80213 z (w934791 a B₀) (w612860 a B₀) hB₀
  have hpos : 0 < v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos hz0Aux
  have w207605 : ∀ B', w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (w934791 a B') (w612860 a B₀)
  have hfA : w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [w533221]; exact z.A.mul_mem w920820 (w076482 a)
  have w574023 : w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (w612860 a B₀)
  have hrv : ∀ B', v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') /
      w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, v767216Aux80213, map_zero]; exact zero_le_one
    · have hmul' : w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) *
          w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) = w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', algMap2 z (w207605 B') (w934791 a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := w773264 (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) w207605 w574023 v r hr
    (fun x hx => w970961 x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have hkeyAux : z.val ψ * z.val (ι (w693344 evalEqPoly (u a))) =
      z.val (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← algMap2 z w920820 (w076482 a), ← algMap2 z w574023 (w934791 a B₀), div_mul_cancel₀ _ hB₀, w533221]
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [w564911]; exact hz0Aux
  · rw [hkeyAux, map_mul, w564911]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [hkeyAux, map_mul, w564911]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end Arithmetic.V.w618655.Field
end
end

/- P.M24772 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma w188650 (hG : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma w714727 (hG : ValH G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w188650 hG (G^[i] b)
  omega

private lemma w324033 (hG : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => w714727 hG k b') hij)

private lemma w744741 (hG : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have hpowA : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), hpowA, hG.1 hx⟩

private lemma xLePow3 (hG : ValH G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (w324033 hG hij le_rfl)

end Bounds

section PairComm

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma w968506Aux24772 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, w586498 hb hg, hH⟩

private lemma w247473 {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : w133511 g y S) (hg : g ≤ g') :
    w133511 g' y S :=
  ⟨h.1.trans hg, fun x hx => w968506Aux24772 (h.2 x hx) hg⟩

private lemma w011160 {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : w133511 g y S) (hT : T ⊆ S) :
    w133511 g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma w288584 {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : w133511 g y S) (hT : w133511 g' y T) : w133511 (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [w968506Aux24772 (hS.2 x h) (Nat.le_add_right _ _), w968506Aux24772 (hT.2 x h) (Nat.le_add_left _ _)]

private lemma w587752Aux24772 {g g' : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : Sized g X y c w) (hg : g ≤ g') : Sized g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w968506Aux24772 (h.size.1 j) hg,
    fun l => w968506Aux24772 (h.size.2.1 l) hg, fun i => w968506Aux24772 (h.size.2.2 i) hg⟩

private lemma w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : w739731 e r t) (he : e ≤ e') : w739731 e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end PairComm

section Values
variable {K F : Type} [Field K] [Field F]

private lemma w557432Aux24772 (z : PtA K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold PtA.val; simp [h]

private lemma v767216Aux24772 (z : PtA K F) : z.val 0 = 0 := by
  rw [w557432Aux24772 z (zero_mem _)]; exact map_zero z.φ

private lemma v511997Aux24772 (z : PtA K F) : z.val 1 = 1 := by
  rw [w557432Aux24772 z (one_mem _)]; exact map_one z.φ

private lemma v422543Aux24772 (z : PtA K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [w557432Aux24772 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma w437731 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : w693344 d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold w693344
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private lemma w562100 {G : ℕ → ℕ} (hG : ValH G) (gate : w284779 G) {g : ℕ} {X : v386368} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : Sized g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, w854558 g y (ξ β i))
    (hNeA : ∀ β, w693344 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : PtA X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          w739731 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ hJA _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (w693344 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [w693344, Matrix.det_isEmpty, v511997Aux24772]
    have h0 : w449595 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [w449595]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have hValueNonneg : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hG2Aux : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (w188650 hG g₂)
    have hJ0Aux : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [w564298 F])) hJA
    have := mul_pos (mul_pos hValueNonneg hd) hJ0Aux
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ hNeA

private lemma sgIffMat {G : ℕ → ℕ} (hG : ValH G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have analyticAtA : ∀ k, g ≤ G^[k] g := fun k => xLePow3 hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := w188650 hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have hPowLeG : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => xLePow3 hG (i := 1) (le_refl (G g)) hk
  have l2A : G (G g) ≤ G^[2] g := le_rfl
  have expLeNorm : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (w744741 hG (analyticAtA 3) (w744741 hG (analyticAtA 2) (w744741 hG l1 (analyticAtA 1)).2.2.1).2.1).1
  have logLeMul : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (w744741 hG (w744741 hG expLeNorm expLeNorm).2.2.2 (w744741 hG expLeNorm expLeNorm).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (w744741 hG (w744741 hG (hPowLeG 2 (by omega)) l2A).2.1 (xLePow3 hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (w744741 hG (hPowLeG 4 (by omega)) a2).1
    have a4A := (w744741 hG (xLePow3 hG l1 (by omega : 1 ≤ 4)) (xLePow3 hG l1 (by omega : 1 ≤ 4))).1
    have ackBd2 := (w744741 hG a3 a4A).2.1
    convert ackBd2 using 2; ring
  · have a1 := (w744741 hG (hPowLeG 2 (by omega)) l2A).1
    have a3 := (w744741 hG (xLePow3 hG a1 (by omega : 3 ≤ 5)) (w744741 hG expLeNorm expLeNorm).2.2.2).1
    have a4A := (w744741 hG a3 logLeMul).1
    have b2A := (w744741 hG (w744741 hG (analyticAtA 1) (analyticAtA 1)).2.1 (analyticAtA 2)).1
    have b4A := (w744741 hG (w744741 hG b2A b2A).1 (hPowLeG 4 (by omega))).1
    have c1 := (w744741 hG a4A (xLePow3 hG b4A (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (w744741 hG (xLePow3 hG expLeNorm (by omega : 4 ≤ 6)) (xLePow3 hG (w744741 hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (w744741 hG logLeMul (xLePow3 hG l1 (by omega : 1 ≤ 6))).2.1
    have a4A := (w744741 hG a2 a3).1
    convert a4A using 2; ring

theorem w694943 : w572251 := by
  intro compare G G' hL w080602 w129731 contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n evalEqPoly T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have w839725 : g + 2 ≤ G^[1] g := w188650 hG g
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, w765223, hFc, w146114, w580810, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n evalEqPoly T₀ hT B u hnB hu hj
  have w875129 : w133511 (G g) y S := w011160 hFc w580810
  obtain ⟨w619187, hF1Aux, hR1⟩ := w129731 E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => w968506Aux24772 (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ w875129
    (fun f hf => hS.base ▸ w146114 f hf)
  let B' := {p : B × (Fin X.s → Fin n) // w693344 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have hlev := sgIffMat hG g
  set g0A := g + g * (g + 1) ^ g
  have w998055 : g ≤ g0A := Nat.le_add_right _ _
  have hB' : card B' ≤ g0A := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ g0A := Nat.le_add_left _ _
  obtain ⟨w811655, hFg, hgate⟩ := w562100 hG gate (w587752Aux24772 hS w998055) B' ξ hB'
    (fun β i => w968506Aux24772 (hu _ _) w998055) (fun β => β.2)
  have w560175 : g0A ≤ G g0A := by have := w188650 hG g0A; omega
  obtain ⟨w568107, hMap_2, hR2Impl⟩ := w129731 E (G g0A) (γ ⊕ μ) (Sum.elim c w) w811655
    ⟨by change card τ ≤ G g0A; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [w968506Aux24772 (hS.size.1 j) (by omega), w968506Aux24772 (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (w693344 evalEqPoly (u a)))
  have w406998 : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have w026434 : ∀ a, ι (w693344 evalEqPoly (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (w693344 evalEqPoly (u a))) (Finset.mem_univ a))
  have hVa : ∀ x ∈ V, w854558 g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have w963781 : w133511 (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact w968506Aux24772 (hVa x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact w968506Aux24772 (w080602.1 E g x x (hVa x hxV) (hVa x hxV)).2.2.2.1 (by omega)
  set g₁ := g0A + 2 * (g + 1) + G (G g0A) * (g + 1)
  have w614938 : G g + G (G g) + G g0A + G (G g0A) + (2 * (g * g + g) + G g) ≤ G' g :=
    hlev.2.1.trans ((w324033 hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have addBd3 : g₁ ≤ G^[8] g := hlev.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((w744741 hG addBd3 addBd3).2.2.2).trans ((w324033 hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨w765223 ∪ w619187 ∪ w811655 ∪ w568107 ∪ (V ∪ V.image (·⁻¹)),
    w247473 (w288584 (w288584 (w288584 (w288584 hFc hF1Aux) hFg) hMap_2) w963781) w614938, ?_⟩
  intro F _ _ g' r hg' hr z J hz hJA hcJ hwJ a b hab
  have w100591 : ∀ f ∈ w765223, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz1Aux : ∀ f ∈ w619187, f ∈ z.A := fun f h => hz f (by simp [h])
  have w931373 : ∀ f ∈ w811655, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ w568107, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := by omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have diffExp := w564298 F
  have hM2 : 2 ≤ G' g' := by
    have := w188650 hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((w324033 hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have hMJ : M ≤ J := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ J := hJA
  have hJ1 : 1 ≤ J := hM1.trans hMJ
  have w060380 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (valNonneg2 _) hM1).trans (hcJ j)
  have w687996 : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hcJ j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have exp149 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z hz1Aux f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) exp149
      _ = G (G g) * (g + 1) * J := by ring
  have w209319 : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast w875129.1) (by positivity)
  have w184215 : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast hlev.1.trans ((w324033 hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have finsuppSingle_53 : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hMJ hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 w209319) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right w184215 (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (w693344 evalEqPoly (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z w100591).1
    (fun β => v422543Aux24772 z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (w026434 β)).1 (hzV _ (w026434 β)).2)
    (fun β i => v422543Aux24772 z ((map_ne_zero ι).mpr (w437731 (hj β).1 i)) (hzV _ (w406998 β i)).1
      (hzV _ (w406998 β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, hNeA, h1, h2⟩ := (hcon F z w100591).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => hNeA (by rw [show w693344 X.D (ι ∘ u β ∘ e) = 0 from h0, v767216Aux24772])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set w961463 := w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have w596599 : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ w961463 := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left finsuppSingle_53 hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * w961463 := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (w744741 hG (addBd3.trans (w324033 hG le_rfl hgg')) (xLePow3 hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (w744741 hG a1 a1).2.2.2.trans ((w324033 hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have w800429 : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G g0A) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G g0A) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J w931373
    (le_trans (mul_le_mul_of_nonneg_right w800429 (by linarith)) hJA)
    (fun j => le_trans (mul_le_mul_of_nonneg_right w800429 (valNonneg2 _)) (hcJ j))
    (fun f hf => by
      have h := hR2Impl F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have hscAux : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => w060380 j
          _ = card γ * J := by simp
      have hMulMemAdjoin : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => hwJ l
          _ = card μ * J := by simp
      have w500086 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G g0A) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G g0A) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G g0A) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right w500086 (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G g0A) * (g + 1) * J := by ring)
    a' b' w596599
  exact w652693 hrel hG₁

end Arithmetic.V.w618655.Field
end
end

/- P.M13241 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial
open Fintype (card)

namespace w966245

section PairComm

variable {σ τ : Type}

theorem w586498 {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ} (h : BddDegA g P) : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w903527 {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem w968506 {K : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K} {x : K}
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, w586498 hg hb, hx⟩

theorem w446235 {K : Type} [CommRing K] {g : ℕ} {y : τ → K} {x : K} (e : σ ≃ τ)
    (h : w854558 g y x) : w854558 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  refine ⟨rename (Option.map e.symm) H, ?_, w903527 (Option.map_injective e.symm.injective) hb, ?_⟩
  · exact (rename_injective _ (Option.map_injective e.symm.injective)).ne_iff' (map_zero _) |>.mpr hH
  · have hcomp : (fun o : Option σ => o.elim x (y ∘ e)) ∘ Option.map e.symm = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hcomp]
    exact hx

theorem w592472 {K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (h : w854558 g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  obtain ⟨H, hH, -, hzeroA⟩ := h
  have hind := (hy.option_iff_transcendental x).mpr hx
  apply hH
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  apply hind
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hzeroA

end PairComm

section w639649

variable {σ τ R : Type} [CommRing R]

theorem w041111 {f : σ → τ} (hf : Function.Injective f) (k : σ) (p : MvPolynomial σ R) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply, hf.eq_iff]
    split_ifs <;> simp

theorem w828257 {f : σ → τ} {l : τ} (hl : ∀ k, f k ≠ l) (p : MvPolynomial σ R) :
    pderiv l (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, (hl i).symm]

theorem w859042 {F : Type} [Field F] [Fintype σ] [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (u z : τ → F) (P : MvPolynomial σ ℤ) :
    ∑ l, u l * aeval z (pderiv l (rename f P)) = ∑ k, u (f k) * aeval (z ∘ f) (pderiv k P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun l _ hl => ?_,
    Finset.sum_image fun a _ b _ hab => hf hab]
  · simp [w041111 hf, aeval_rename]
  · rw [w828257 fun k hk => hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩), map_zero, mul_zero]

variable {γ F : Type} [Field F]

theorem w420331 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) = aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, aeval_X, hp, Sum.elim_inl, Sum.elim_inr, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem w492357 (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl j => simp [Derivation.leibniz, hp]
    | inr s =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply,
        Sum.inr.injEq, map_add]
      split_ifs <;> simp

end w639649

section MesProd

variable {σ : Type} (S : MvPIsLeft σ) (ν : Type)

def w739980 : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

theorem w848600 : Function.Injective (w739980 S ν) := by
  rintro (a | a) (b | b) h <;> simp_all [w739980]

theorem w196026 {K : Type} (c : S.γ → K) (x : σ ⊕ ν → K) :
    Sum.elim c x ∘ w739980 S ν = Sum.elim c (x ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

def w686932 : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

variable {ν}

def w270959 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ
  | .inl j => rename Sum.inl (S.H j)
  | .inr (.inl s) => rename (w739980 S ν) (S.R s)
  | .inr (.inr n) => rename Sum.inr (ρ n)

variable {S}

theorem w010552 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, BddDegA g (ρ i)) (hS : S.CardAbs g) :
    ∀ i, BddDegA g (w270959 S ρ i)
  | .inl j => w903527 Sum.inl_injective (hS.2.1 j)
  | .inr (.inl s) => w903527 (w848600 S ν) (hS.2.2 s)
  | .inr (.inr n) => w903527 Sum.inr_injective (hρ n)

theorem w845185 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F : Type} [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {c : S.γ → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hx : v732650 ρ x v) (hS : S.RelativeAt c (x ∘ Sum.inl)) :
    w991101 (w686932 S ν) (w270959 S ρ) (Sum.elim c x) := by
  refine ⟨?_, fun u hu hlinAux => ?_⟩
  · rintro (j | s | n) hi
    · simpa [w270959, aeval_rename] using hS.1.1 j (by simpa [w686932] using hi)
    · rw [w270959, aeval_rename, w196026, ← w420331]
      exact hS.2.1 s (by simpa [w686932] using hi)
    · simpa [w270959, aeval_rename] using hx.1 n
  have h1 : ∀ j, u (.inl j) = 0 := by
    have := hS.1.2 (u ∘ Sum.inl) (fun j hj => hu _ (by simp [w686932, hj])) fun j hj => by
      have h := hlinAux (.inl j) (by simp [w686932, hj])
      rw [w270959, w859042 Sum.inl_injective] at h
      simpa using h
    exact fun j => congrFun this j
  have h2 : ∀ s, u (.inr (.inl s)) = 0 := by
    have := hS.2.2 (fun s => u (.inr (.inl s))) (fun s hs => hu _ (by simp [w686932, hs])) fun s hs => by
      have h := hlinAux (.inr (.inl s)) (by simp [w686932, hs])
      rw [w270959, w859042 (w848600 S ν), w196026, Fintype.sum_sum_type] at h
      simpa [w739980, h1, w492357, w420331] using h
    exact fun s => congrFun this s
  have h3 : ∀ n, u (.inr (.inr n)) = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (v := fun n => u (.inr (.inr n))) (funext fun n => by
      have h := hlinAux (.inr (.inr n)) (by simp [w686932])
      rw [w270959, w859042 Sum.inr_injective, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec, dotProduct, h2, mul_comm] using h)
    exact fun n => congrFun this n
  funext i
  rcases i with j | s | n
  exacts [h1 j, h2 s, h3 n]

end MesProd

section Bounds

variable {G G' : ℕ → ℕ}

theorem w566054 (hG : ValH G) (b : ℕ) : 5 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 5 * b ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w496146 (hG : ValH G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun b => (by omega : b ≤ 5 * b).trans (w566054 hG b)) k _

theorem w058211 (h : Lift G G') (g : ℕ) : 5 * g ≤ G' g :=
  (w566054 h.1 g).trans ((w496146 h.1 (by norm_num : 1 ≤ 99) g).trans (h.2 g))

theorem w821093 (h : Lift G G') (g : ℕ) : G (2 * g) ≤ G' g := by
  have h2 : G (2 * g) ≤ G^[2] g :=
    h.1.1 ((by omega : 2 * g ≤ 5 * g).trans (w566054 h.1 g))
  exact h2.trans ((w496146 h.1 (by norm_num : 2 ≤ 99) g).trans (h.2 g))

end Bounds

section FilterH

variable {σ : Type} (S : MvPIsLeft σ) (ν : Type)

def w768681 : S.U ⊕ S.T ≃ w686932 S ν :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨.inl j.1, by simp [w686932]⟩) fun s => ⟨.inr (.inl s.1), by simp [w686932]⟩)
    ⟨by rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> simp_all [Subtype.ext_iff], by
      rintro ⟨j | s | n, h⟩
      · exact ⟨.inl ⟨j, by simpa [w686932] using h⟩, rfl⟩
      · exact ⟨.inr ⟨s, by simpa [w686932] using h⟩, rfl⟩
      · simp [w686932] at h⟩

theorem w374576 {K : Type} (w : S.γ ⊕ (σ ⊕ ν) → K) :
    (fun t : w686932 S ν => w t) ∘ w768681 S ν = S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

end FilterH

section Basis

variable {K α β γ ι : Type} [Field K] [CharZero K]

theorem w258120 [Finite ι] (a : α → K) (b : β → K) (c : γ → K) (w : ι → K)
    (hind : AlgebraicIndependent ℚ (Sum.elim a b)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j)) (hw : gen w = ⊤)
    (hK : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))) (w l)) :
    IsTranscendenceBasis (gen c) b := by
  set infPlace := IntermediateField.adjoin ℚ (Set.range a)
  have hswap : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by
    funext z
    cases z <;> rfl
  have hb₀ : AlgebraicIndependent infPlace b := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hswap ▸ hind.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap))).2
  have hle : infPlace ≤ gen c := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  let _ : Algebra infPlace (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower infPlace (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic infPlace (gen c) := ⟨fun z => by
    have hclAux : gen c ≤ (algebraicClosure infPlace K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact mem_algebraicClosure_iff.mpr (hc j))
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom infPlace (gen c) K) Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp (hclAux z.2))⟩
  have hb : AlgebraicIndependent (gen c) b := hb₀.extendScalars (gen c)
  refine hb.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp ?_)
  set L := IntermediateField.adjoin (gen c) (Set.range b)
  set κ₁ := IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))
  have hle₁ : κ₁ ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i | i, rfl⟩
    · show a i ∈ L
      exact L.algebraMap_mem ⟨a i, ha i⟩
    · show b i ∈ L
      exact IntermediateField.subset_adjoin (gen c) (Set.range b) (Set.mem_range_self i))
  let φ : κ₁ →+* L :=
    { toFun := fun z => ⟨z, hle₁ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra κ₁ L := φ.toAlgebra
  have : IsScalarTower κ₁ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hclAux : gen w ≤ (algebraicClosure κ₁ K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact mem_algebraicClosure_iff.mpr (hK l))
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic κ₁ z := mem_algebraicClosure_iff.mp (hclAux (by rw [hw]; trivial))
  have hinj : Function.Injective (algebraMap κ₁ L) := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  exact hz.extendScalars hinj

end Basis

end w966245

open w966245 in
theorem w390934 : w966245 := by
  intro dual lift etale G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ w712974 htan hat
  classical
  have w553300 : CardAbs.v961944 G := hL.2.2.2.2.2.2.2.2.2.1
  have w035851 := w845185 htan hat
  obtain ⟨K, _, _, w, hgen, hspec, hzeroA, hind⟩ :=
    lift (S.γ ⊕ (σ ⊕ ν)) F (w686932 S ν) (w270959 S ρ) (Sum.elim c x) w035851
  have w010195 : w991101 (w686932 S ν) (w270959 S ρ) w :=
    etale _ K F (w686932 S ν) (w270959 S ρ) w (Sum.elim c x) hspec hzeroA w035851
  have w559697 : AlgebraicIndependent ℚ (S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) := by
    rw [← w374576]
    exact hind.comp _ (w768681 S ν).injective
  have w332771 : card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
    rw [Fintype.card_sum]
    have := w712974.1
    omega
  have hsize : ∀ l, w854558 (G' g) (S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) (w l) := fun l => by
    have h := w553300 (2 * g) _ K (w686932 S ν) (w270959 S ρ) w w332771
      (fun i _ => w966245.w586498 (by omega) (w010552 hρ w712974 i)) w010195 l
    have h' := w446235 (w768681 S ν) h
    rw [w374576] at h'
    exact w968506 (w821093 hGG' g) h'
  have w745414 : w440010 (w ∘ Sum.inl) c := fun f hf => by
    have := hspec (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have w243353 : ∀ j ∉ S.U, aeval (w ∘ Sum.inl) (S.H j) = 0 := fun j hj => by
    have := hzeroA (.inl j) (by simpa [w686932] using hj)
    rwa [w270959, aeval_rename] at this
  have w839265 : w991101 S.U S.H (w ∘ Sum.inl) := etale S.γ K F S.U S.H (w ∘ Sum.inl) c w745414 w243353 hat.1
  let eT : Fin (card S.T) ≃ S.T := (Fintype.equivFin S.T).symm
  let a : S.U → K := fun j => w (.inl j)
  let b : Fin (card S.T) → K := fun i => w (.inr (.inl (eT i)))
  have hab : Sum.elim a b = S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) ∘ Equiv.sumCongr (Equiv.refl _) eT := by
    funext z
    cases z <;> rfl
  have w917918 : AlgebraicIndependent ℚ (Sum.elim a b) := by
    rw [hab]
    exact w559697.comp _ (Equiv.injective _)
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl)) b := by
    refine w966245.w258120 a b (w ∘ Sum.inl) w w917918
      (fun j => IntermediateField.subset_adjoin ℚ _ ⟨j.1, rfl⟩) (fun j => ?_) hgen fun l => ?_
    · exact w592472 (w917918.comp Sum.inl Sum.inl_injective)
        (w553300 g S.γ K S.U S.H (w ∘ Sum.inl) w712974.1 (fun i _ => w712974.2.1 i) w839265 j)
    · rw [hab] at w917918 ⊢
      exact w592472 w917918 (w446235 _ (hsize l))
  obtain ⟨D, isLeft7, hSpanGtWithLp⟩ := dual K (gen (w ∘ Sum.inl)) _ b hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    have htop : IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (by rw [hgen]; trivial)
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range w)
  let X : v386368 :=
    { K := K, κ := gen (w ∘ Sum.inl), w775708 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
      fg := hfg, s := card S.T, T := b, basis := hbasis, D := D, vertical := isLeft7, dual := hSpanGtWithLp }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, eT, fun i => rfl, ⟨w559697, rfl, ?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hgen
  · have hU : card S.U ≤ card S.γ := by
      rw [Fintype.card_coe]
      exact S.U.card_le_univ
    have hT : card S.T ≤ card σ := by
      rw [Fintype.card_coe]
      exact S.T.card_le_univ
    have h5 := w058211 hGG' g
    have := w712974.1
    simp only [Fintype.card_sum] at hcard ⊢
    show card S.U + card S.T + card S.γ + (card σ + card ν) + card S.T ≤ G' g
    omega
  · exact ⟨fun j => hsize _, fun l => hsize _, fun i => hsize _⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hspec
  · have := hzeroA (.inr (.inr i)) (by simp [w686932])
    rwa [w270959, aeval_rename] at this

end Arithmetic.V.w618655.Field
end
end

/- P.M11320 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial

namespace w728494

theorem w841136 {A : Type*} [CommRing A] {I q : Ideal A} (hq : q ∈ I.minimalPrimes) {a : A}
    (ha : a ∈ q) : ∃ s ∉ q, ∃ n : ℕ, s * a ^ n ∈ I := by
  by_contra h
  push Not at h
  have hq1Aux : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).mp hq.1.1.ne_top
  let M : Submonoid A :=
    { carrier := {y | ∃ s ∉ q, ∃ n : ℕ, y = s * a ^ n}
      one_mem' := ⟨1, hq1Aux, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s, hs, n, rfl⟩ ⟨s', hs', n', rfl⟩
        exact ⟨s * s', fun h' => (hq.1.1.mem_or_mem h').elim hs hs', n + n', by ring⟩ }
  have hdisj : Disjoint (I : Set A) M := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨s, hs, n, rfl⟩
    exact h s hs n hy
  obtain ⟨p, hp, hIp, hPDvdM⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  have hpq : p ≤ q := fun y hy => by
    by_contra w415551
    exact Set.disjoint_left.mp hPDvdM hy ⟨y, w415551, 0, by simp⟩
  have hqp : q ≤ p := hq.2 ⟨hp, hIp⟩ hpq
  exact Set.disjoint_left.mp hPDvdM (hqp ha) ⟨1, hq1Aux, 1, by simp⟩

theorem w158985 {A : Type*} [CommRing A] [Algebra ℚ A] {I q : Ideal A} [q.IsPrime]
    (hIq : I ≤ q) (D : Derivation ℚ A A) (hD : ∀ b ∈ I, D b ∈ I) (a : A) :
    ∀ (n : ℕ) (s : A), s ∉ q → s * a ^ n ∈ I → D a ∈ q := by
  intro n
  induction n with
  | zero =>
    intro s hs h
    exact absurd (hIq (by simpa using h)) hs
  | succ n ih =>
    intro s hs h
    by_contra w838079
    have hs' : s ^ 2 * D a ∉ q := fun h' =>
      (Ideal.IsPrime.mem_or_mem inferInstance h').elim (fun h'' => hs (Ideal.IsPrime.mem_of_pow_mem
        inferInstance 2 h'')) w838079
    refine w838079 (ih _ hs' ?_)
    have key : ((n + 1 : ℕ) : A) * (s ^ 2 * D a * a ^ n) ∈ I := by
      have h1 : s * D (s * a ^ (n + 1)) - D s * (s * a ^ (n + 1)) ∈ I :=
        sub_mem (I.mul_mem_left _ (hD _ h)) (I.mul_mem_left _ h)
      convert h1 using 1
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hn : (algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 : ℕ) : A) = 1 := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    have := I.mul_mem_left (algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹) key
    rwa [← mul_assoc, hn, one_mul] at this

theorem w971415 {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A) (S : Set A)
    (hS : ∀ b ∈ S, D b = 0) (b : A) (hb : b ∈ Ideal.span S) : D b ∈ Ideal.span S := by
  induction hb using Submodule.span_induction with
  | mem y hy => simp [hS y hy]
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul r y hy h =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hy)

theorem w861601 {σ R : Type*} [CommRing R] {i : σ} {p : MvPolynomial σ R}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hm : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]; intro h0; simp [h0] at hm
    refine le_trans (le_of_eq ?_) (le_totalDegree this)
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl]
  obtain ⟨m, hm0⟩ := ne_zero_iff.mp h
  have hpos : 0 < p.totalDegree := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (Nat.le_add_left _ _) (hm m (mem_support_iff.mpr hm0)))
  rw [totalDegree, Finset.sup_lt_iff hpos]
  exact fun m hm' => Nat.lt_of_succ_le (hm m hm')

theorem w559362 {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : MvPolynomial σ R}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h'; push Not at h'; exact hm (Finsupp.ext h')
  have hc : p.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : R) + 1) = 0 := by
    have := congrArg (fun q => q.coeff (m - Finsupp.single i 1)) (h i)
    simp only [coeff_pderiv] at this
    rw [this]; rfl
  have hmi : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  rw [hmi] at hc
  rw [coeff_C]
  simp only [Ne.symm hm, ↓reduceIte]
  exact (mul_eq_zero.mp hc).resolve_right (by norm_cast)

theorem w014352 {σ K : Type*} [CommRing K] [Algebra ℚ K] (x : σ → K) (f : MvPolynomial σ ℤ) :
    aeval x (map (Int.castRingHom ℚ) f) = aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add f f' h h' => simp [h, h']
  | mul_X f i h => simp [h]

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

def equations : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => map (Int.castRingHom ℚ) (ρ i.1))

def v882934 : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i l => pderiv l.1 (map (Int.castRingHom ℚ) (ρ i.1))

def v479796 (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (v882934 T ρ).det • pderiv t -
    ∑ l, Matrix.mulVec (v882934 T ρ).adjugate (fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))) l • pderiv l.1

theorem v884430 (t : ι) (p : MvPolynomial ι ℚ) : v479796 T ρ t p = (v882934 T ρ).det * pderiv t p -
    ∑ l, Matrix.mulVec (v882934 T ρ).adjugate (fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))) l * pderiv l.1 p := by
  have hs : ∀ (f : {i // i ∉ T} → Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)),
      (∑ l, f l) p = ∑ l, f l p := fun f => by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap]
    simp
  rw [v479796, Derivation.sub_apply, Derivation.smul_apply, hs]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem w499887 (t : ι) (i : {i // i ∉ T}) : v479796 T ρ t (map (Int.castRingHom ℚ) (ρ i.1)) = 0 := by
  set c : {i // i ∉ T} → MvPolynomial ι ℚ := fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))
  have h : Matrix.mulVec (v882934 T ρ) (Matrix.mulVec (v882934 T ρ).adjugate c) = (v882934 T ρ).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun h i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [v884430, sub_eq_zero]
  simp only [Matrix.mulVec, dotProduct] at hi ⊢
  rw [← hi]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [v882934, c, mul_comm]

theorem w675086 (t : ι) (b : MvPolynomial ι ℚ) (hb : b ∈ equations T ρ) : v479796 T ρ t b ∈ equations T ρ :=
  w971415 _ _ (by rintro _ ⟨i, rfl⟩; exact w499887 T ρ t i) b hb

theorem w809521 (t : T) (q : MvPolynomial T ℚ) :
    v479796 T ρ t (rename Subtype.val q) = (v882934 T ρ).det * rename Subtype.val (pderiv t q) := by
  have h0 : ∀ l : {i // i ∉ T}, pderiv l.1 (rename Subtype.val q) = 0 := fun l => by
    apply pderiv_eq_zero_of_notMem_vars
    intro hl
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (vars_rename _ _ hl)
    exact l.2 (hs ▸ s.2)
  rw [v884430, pderiv_rename Subtype.val_injective]
  simp [h0]

theorem w958433 {q : Ideal (MvPolynomial ι ℚ)} (hq : q ∈ (equations T ρ).minimalPrimes)
    (hΔ : (v882934 T ρ).det ∉ q) (p : MvPolynomial T ℚ) (hp : rename Subtype.val p ∈ q) : p = 0 := by
  have := hq.1.1
  have hD : ∀ t a, a ∈ q → v479796 T ρ t a ∈ q := fun t a ha => by
    obtain ⟨s, hs, n, h⟩ := w841136 hq ha
    exact w158985 hq.1.2 _ (w675086 T ρ t) a n s hs h
  have hpd : ∀ p : MvPolynomial T ℚ, rename Subtype.val p ∈ q → ∀ t, rename Subtype.val (pderiv t p) ∈ q :=
    fun p hp t => by
      have := hD t _ hp
      rw [w809521] at this
      exact (Ideal.IsPrime.mem_or_mem inferInstance this).resolve_left hΔ
  have hind : ∀ n (p : MvPolynomial T ℚ), p.totalDegree < n → rename Subtype.val p ∈ q → p = 0 := by
    intro n
    induction n with
    | zero => intro p h; omega
    | succ n ih =>
      intro p hdegAux hp
      have h0 : ∀ t, pderiv t p = 0 := fun t => by
        by_contra hNeA
        exact hNeA (ih _ (by have := w861601 hNeA; omega) (hpd p hp t))
      have hc := w559362 h0
      have e : rename Subtype.val p = C (p.coeff 0) := by
        nth_rewrite 1 [hc]
        simp
      rw [e] at hp
      have hc0 : p.coeff 0 = 0 := by
        by_contra hNeA
        exact Ideal.IsPrime.ne_top inferInstance
          (Ideal.eq_top_of_isUnit_mem _ hp ((isUnit_iff_ne_zero.mpr hNeA).map C))
      rw [hc, hc0, C_0]
  exact hind _ p (Nat.lt_succ_self _) hp


theorem w137339 {F : Type} [Field F] [CharZero F] {x : ι → F} (hx : w991101 T ρ x) : aeval x (v882934 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, hvAux, hZAux⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' := hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    have h1 : ∑ l : {l // l ∈ T}, v' l * aeval x (pderiv l.1 (ρ i)) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [v', l.2]
    have h2 : ∑ l : {l // l ∉ T}, v' l * aeval x (pderiv l.1 (ρ i)) = 0 := by
      have := congrFun hZAux ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, v882934, Matrix.of_apply,
        pderiv_map, w014352, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v', l.2, mul_comm]
    have h3 := congrArg₂ (fun a b : F => a + b) h1 h2
    simp only [add_zero] at h3
    convert h3
  apply hvAux
  ext l
  simpa [v', l.2] using congrFun hv' l.1

end Main

theorem w017311 {σ K : Type*} [CommRing K] [Algebra ℚ K] (ψ : MvPolynomial σ ℚ →+* K)
    (p : MvPolynomial σ ℚ) : aeval (ψ ∘ X) p = ψ p := by
  have : (aeval (ψ ∘ X)).toRingHom = ψ := ringHom_ext (fun r =>
    RingHom.congr_fun (RingHom.ext_rat ((aeval (ψ ∘ X)).toRingHom.comp C) (ψ.comp C)) r) fun i => by simp
  exact RingHom.congr_fun this p

theorem w312148 {σ K : Type*} [CommRing K] [Algebra ℚ K] (ψ : MvPolynomial σ ℚ →+* K)
    (f : MvPolynomial σ ℤ) : aeval (ψ ∘ X) f = ψ (map (Int.castRingHom ℚ) f) := by
  rw [← w014352, w017311]

end w728494

open w728494 in
theorem w013826 : w728494 := by
  intro ι F _ _ _ T ρ x hx
  classical
  let P : Ideal (MvPolynomial ι ℚ) := RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hIP : equations T ρ ≤ P := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    simp [P, RingHom.mem_ker, w014352, hx.1 i.1 i.2])
  obtain ⟨q, hq, w681560⟩ := Ideal.exists_minimalPrimes_le hIP
  have := hq.1.1
  have hΔ : (v882934 T ρ).det ∉ q := fun h => w137339 T ρ hx (w681560 h)
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let ψ : MvPolynomial ι ℚ →+* K := (algebraMap (MvPolynomial ι ℚ ⧸ q) K).comp (Ideal.Quotient.mk q)
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ q := fun p => by
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have hK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  refine ⟨K, inferInstance, hK, ψ ∘ X, ?_, ?_, ?_, ?_⟩
  · have hmem : ∀ p, ψ p ∈ gen (ψ ∘ X) := fun p => by
      rw [← w017311]
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p p' h h' => simpa using add_mem h h'
      | mul_X p i h => simpa using mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ ⧸ q) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)
  · intro f hf
    rw [w312148, hψ] at hf
    have := w681560 hf
    rwa [RingHom.mem_ker, w014352] at this
  · intro i hi
    rw [w312148, hψ]
    exact hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · rw [algebraicIndependent_iff]
    intro p hp
    refine w958433 T ρ hq hΔ p ?_
    rw [← hψ, ← w017311, aeval_rename]
    exact hp

end Arithmetic.V.w618655.Field
end
end

/- P.M53661 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial Finset

namespace w734786

theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hNeA, ⟨hdegAux, hsum⟩, htRank⟩ := h
  exact ⟨H, hNeA, ⟨hdegAux.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, htRank⟩

theorem w797177 {ι R : Type} [Fintype ι] [CommSemiring R] (P : MvPolynomial ι R) (D : ℕ)
    (hP : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ d ∈ P.support, ∀ i, d i ≤ D := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP
  calc P.support.card ≤ (univ : Finset (ι → Fin (D + 1))).card := by
        refine card_le_card_of_injOn (fun d i => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
          (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro d hd d' hd' heq
        ext i
        have h := congrFun heq i
        simp only [Fin.mk.injEq] at h
        have h1 := hle d hd i
        have h2 := hle d' hd' i
        omega
    _ = (D + 1) ^ Fintype.card ι := by simp

variable {K F : Type} [Field K] [Field F] (z : PtA K F)

theorem w557432 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp only [PtA.val, h, ↓reduceDIte]

theorem addNeRat {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x + x') = z.val x + z.val x' := by
  rw [w557432 z h, w557432 z h', w557432 z (add_mem h h'), ← map_add]; rfl

theorem algMap2 {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [w557432 z h, w557432 z h', w557432 z (mul_mem h h'), ← map_mul]; rfl

theorem valEqZero2 : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _), ← map_zero z.φ]; rfl

theorem valEqOne : z.val 1 = 1 := by
  rw [w557432 z (one_mem _), ← map_one z.φ]; rfl

theorem v855644 {x : K} (h : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  rw [w557432 z h, w557432 z (pow_mem h n), ← map_pow]; rfl

theorem v082918 {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valEqZero2]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, addNeRat z (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem w427006 {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valEqOne]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, algMap2 z (h a (mem_insert_self a s))
      (prod_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem w778580 {α : Type} (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {M : ℝ} (hM : 0 ≤ M)
    (s : Finset α) (f : α → F) (h : ∀ i ∈ s, w (f i) ≤ M) : w (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hw _ _).trans (max_le (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem v900073 {x M : ℝ} (m : ℕ) (hM : 1 ≤ M) (h : 1 < x → x ^ (m + 1) ≤ M * x ^ m) : x ≤ M := by
  by_contra hx
  replace hx := not_le.1 hx
  have h1 : 1 < x := hM.trans_lt hx
  have hp : 0 < x ^ m := pow_pos (zero_lt_one.trans h1) m
  have := h h1
  rw [pow_succ'] at this
  nlinarith [mul_lt_mul_of_pos_right hx hp]

theorem w448928 (w : AbsoluteValue F ℝ) (m : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ (m + 1) + ∑ k ∈ range (m + 1), c k * x ^ k = 0) :
    w x ^ (m + 1) = w (∑ k ∈ range (m + 1), c k * x ^ k) := by
  rw [← map_pow, eq_neg_of_add_eq_zero_left h, w.map_neg]

theorem w547447 (w : AbsoluteValue F ℝ) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) : w x ≤ max 1 (∑ k ∈ range n, w (c k)) := by
  obtain _ | m := n
  · simp at h
  refine v900073 m (le_max_left _ _) fun h1 => ?_
  rw [w448928 w m c x h]
  calc w (∑ k ∈ range (m + 1), c k * x ^ k) ≤ ∑ k ∈ range (m + 1), w (c k) * w x ^ m := by
        refine (w.sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
          (w.nonneg _)
    _ = (∑ k ∈ range (m + 1), w (c k)) * w x ^ m := by rw [sum_mul]
    _ ≤ max 1 (∑ k ∈ range (m + 1), w (c k)) * w x ^ m :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (w.nonneg _) _)

theorem w179457 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) {M : ℝ} (hM : 1 ≤ M) (hc : ∀ k ∈ range n, w (c k) ≤ M) :
    w x ≤ M := by
  obtain _ | m := n
  · simp at h
  refine v900073 m hM fun h1 => ?_
  rw [w448928 w m c x h]
  refine w778580 w hw (by positivity) _ _ fun k hk => ?_
  rw [map_mul, map_pow]
  exact mul_le_mul (hc k hk) (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    (pow_nonneg (w.nonneg _) _) (zero_le_one.trans hM)

theorem w499395 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : (G g + 1) ^ (g + 1) ≤ G' g ∧ G g ≤ G' g := by
  obtain ⟨⟨-, hpowA⟩, hitAux⟩ := hL
  have hidAux : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hpowA b)
  have h2 : G (G g) ≤ G' g := by
    have w832365 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
    have hle : id ≤ G^[97] := Function.id_le_iterate_of_id_le (fun b => (Nat.le_add_right b 2).trans (hidAux b)) 97
    exact (hle (G^[2] g)).trans (w832365 ▸ hitAux g)
  refine ⟨le_trans ?_ ((hpowA (G g)).trans h2), le_trans ?_ h2⟩
  · calc (G g + 1) ^ (g + 1) ≤ (G g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by have := hidAux g; omega)
  · have := hidAux (G g); omega

end w734786

open w734786 in
theorem w946423 : w734786 := by
  classical
  intro G G' hL hS E g γ ι _ _ c y ρ hc hy hρ hint
  obtain ⟨W, hmonAux, hdegAux, hcoefA, htRank⟩ := hS.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y ρ hc hy hρ hint
  obtain ⟨hpowA, liftAux_38⟩ := w499395 hL g
  set n := W.natDegree with hn
  set b : ℕ → (ι →₀ ℕ) → E.K := fun k a => ((W.coeff k).coeff a : E.K) with hb
  set S : Finset E.K := (range n).biUnion fun k => (W.coeff k).support.image (b k) with w677583
  set N : ℕ := ∑ k ∈ range n, (W.coeff k).support.card with hXEq_2
  have hN : N + 1 ≤ (G g + 1) ^ (g + 1) := by
    have hX : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
    have hNle : N ≤ n * (G g + 1) ^ g := by
      refine (sum_le_sum fun k _ => (w797177 _ _ (hcoefA k).1).trans
        (Nat.pow_le_pow_right (by omega) hy.2.1)).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
    calc N + 1 ≤ n * (G g + 1) ^ g + (G g + 1) ^ g := add_le_add hNle hX
      _ ≤ G g * (G g + 1) ^ g + (G g + 1) ^ g := by gcongr
      _ = (G g + 1) ^ (g + 1) := by rw [pow_succ]; ring
  have w903681 : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ S := fun k hk a ha =>
    mem_biUnion.2 ⟨k, hk, mem_image_of_mem _ ha⟩
  refine ⟨S, ⟨(card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)).trans (by omega), fun x hx => ?_⟩,
    fun x hx => ?_, ?_⟩
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact w968506 ((hcoefA k).2 a) liftAux_38
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact SetLike.coe_mem _
  intro F _ z hSA hyA w574023 w μ hμ w514332 w346099
  have hrel : ρ ^ n + ∑ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) * ρ ^ k = 0 := by
    have h := htRank
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, ← hn, hmonAux.coeff_natDegree, map_one, one_mul, add_comm] at h
    rw [← h]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq', hb]
    rfl
  have w745861 : ∀ a : ι →₀ ℕ, ∏ i, y i ^ a i ∈ z.A := fun a => prod_mem fun i _ => pow_mem (hyA i) _
  have w203463 : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ z.A := fun k hk a ha => hSA _ (w903681 k hk a ha)
  have hCNotMemAdjoin : ∀ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) ∈ z.A := fun k hk =>
    sum_mem fun a ha => mul_mem (w203463 k hk a ha) (w745861 a)
  set cF : ℕ → F := fun k => ∑ a ∈ (W.coeff k).support, z.val (b k a) * ∏ i, z.val (y i) ^ a i with hcF
  have w844770 : z.val ρ ^ n + ∑ k ∈ range n, cF k * z.val ρ ^ k = 0 := by
    rw [← valEqZero2 z, ← hrel, addNeRat z (pow_mem w574023 n) (sum_mem fun k hk => mul_mem (hCNotMemAdjoin k hk) (pow_mem w574023 k)),
      v855644 z w574023, v082918 z _ _ fun k hk => mul_mem (hCNotMemAdjoin k hk) (pow_mem w574023 k)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [algMap2 z (hCNotMemAdjoin k hk) (pow_mem w574023 k), v855644 z w574023,
      v082918 z _ _ fun a ha => mul_mem (w203463 k hk a ha) (w745861 a)]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [algMap2 z (w203463 k hk a ha) (w745861 a), w427006 z _ _ fun i _ => pow_mem (hyA i) _]
    congr 1
    exact prod_congr rfl fun i _ => (v855644 z (hyA i) _).symm
  have htermA : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support,
      w (z.val (b k a) * ∏ i, z.val (y i) ^ a i) ≤ μ := by
    intro k hk a ha
    rw [map_mul, map_prod]
    calc w (z.val (b k a)) * ∏ i, w (z.val (y i) ^ a i) ≤ μ * 1 := by
          refine mul_le_mul (w514332 _ (w903681 k hk a ha)) (prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => ?_)
            (prod_nonneg fun i _ => w.nonneg _) (zero_le_one.trans hμ)
          rw [map_pow]
          exact pow_le_one₀ (w.nonneg _) (w346099 i)
      _ = μ := mul_one μ
  refine ⟨?_, fun hw => w179457 w hw n cF _ w844770 hμ fun k hk =>
    w778580 w hw (zero_le_one.trans hμ) _ _ (htermA k hk)⟩
  have hsum : ∑ k ∈ range n, w (cF k) ≤ N * μ := by
    calc ∑ k ∈ range n, w (cF k) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) * μ := by
          refine sum_le_sum fun k hk => (w.sum_le _ _).trans ((sum_le_sum (htermA k hk)).trans ?_)
          rw [sum_const, nsmul_eq_mul]
      _ = N * μ := by rw [← sum_mul, hXEq_2]; push_cast; rfl
  have w729139 : ((N : ℝ) + 1) ≤ G' g := by exact_mod_cast hN.trans hpowA
  calc w (z.val ρ) ≤ max 1 (∑ k ∈ range n, w (cF k)) := w547447 w n cF _ w844770
    _ ≤ (N + 1) * μ := max_le (by nlinarith [N.cast_nonneg (α := ℝ)]) (by nlinarith)
    _ ≤ G' g * μ := mul_le_mul_of_nonneg_right w729139 (zero_le_one.trans hμ)

end Arithmetic.V.w618655.Field
end
end

/- P.M57636 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open w850248 w850248.v791290

namespace w095271

theorem w005999 {K γ : Type} [Field K] [CharZero K] [Fintype γ]
    (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (x : Fin m → κ), (∀ b, (x b : K) = c (j b)) ∧ IsTranscendenceBasis ℚ x := by
  classical
  subst hκ
  let w380176 : γ → gen c := fun g => ⟨c g, IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩⟩
  have hmapAux : (IntermediateField.adjoin ℚ (Set.range w380176)).map (gen c).val = gen c := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin ℚ (Set.range w380176) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : K) ∈ (IntermediateField.adjoin ℚ (Set.range w380176)).map (gen c).val := by
      rw [hmapAux]
      exact y.2
    obtain ⟨y', hy', he⟩ := hy
    have hyyAux : y' = y := Subtype.ext he
    exact hyyAux ▸ hy'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w380176)) (gen c) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htsAux, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range w380176)
  have := ((Set.finite_range w380176).subset htsAux).fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun b => (htsAux (e b).2).choose, fun b => (e b : gen c), fun b => ?_,
    (isTranscendenceBasis_equiv e).2 ht⟩
  exact (congrArg Subtype.val (htsAux (e b).2).choose_spec).symm

end w095271

open w095271 in
theorem w121153 : w095271 := by
  intro dual ext X γ _ c hκ K₀ _ _ _ ι n evalEqPoly T₀ hT
  classical
  obtain ⟨m, j, x, hx, hτ⟩ := w005999 X.κ c hκ
  have hτ' := (w831726 _).2 hτ
  obtain ⟨w382465, hAlgebraMapEqBy_4⟩ := dual X.κ ⊥ (Fin m) x hτ'
  let B : Fin m ⊕ Fin X.s → X.K := Sum.elim (c ∘ j) X.T
  have hB : IsTranscendenceBasis ℚ B := by
    have hsum := hτ.sumElim_comp X.basis
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm (Fin m) (Fin X.s)) ?_).2 hsum
    funext g
    rcases g with b | i
    · simp [B, hx]
    · rfl
  have hB' := (w831726 _).2 hB
  obtain ⟨D2, hD2Aux⟩ := dual X.K ⊥ (Fin m ⊕ Fin X.s) B hB'
  have w275217 : ∀ g, c g ∈ X.κ := fun g => hκ ▸ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have isLeft7 : ∀ i g, X.D i (c g) = 0 := fun i g => X.vertical i _ (w275217 g)
  have w259202 : ∀ i, D2 (Sum.inr i) = X.D i := fun i => Derivation.ext fun y => by
    have h := w524116 ext (RingHom.id X.K) B hB' D2 hD2Aux (X.D i) y
    rw [Fintype.sum_sum_type] at h
    simpa [B, isLeft7, X.dual] using h.symm
  have hpres : ∀ b, v901424 X.κ (D2 (Sum.inl b)) := fun b y hy => by
    have h := w524116 ext (algebraMap X.κ X.K) x hτ' w382465 hAlgebraMapEqBy_4 (D2 (Sum.inl b)) ⟨y, hy⟩
    have hb : ∀ b', D2 (Sum.inl b) (algebraMap X.κ X.K (x b')) = if b = b' then 1 else 0 := fun b' => by
      have h' := hD2Aux.2 (Sum.inl b) (Sum.inl b')
      simpa [B, hx] using h'
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hy' : algebraMap X.κ X.K ⟨y, hy⟩ = y := rfl
    rw [hy'] at h
    rw [h]
    exact (w382465 b ⟨y, hy⟩).2
  have w836756 : ∀ b i, D2 (Sum.inl b) (X.T i) = 0 := fun b i => by
    simpa [B] using hD2Aux.2 (Sum.inl b) (Sum.inr i)
  have w012739 : ∀ b b', D2 (Sum.inl b) (c (j b')) = 0 ∨ D2 (Sum.inl b) (c (j b')) = 1 := fun b b' => by
    have h := hD2Aux.2 (Sum.inl b) (Sum.inl b')
    simp only [B, Sum.elim_inl, Function.comp_apply] at h
    rw [h]
    split_ifs <;> simp
  obtain ⟨t0, ht0Aux⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val ht0Aux
  have w080430 : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun D0Aux : Derivation ℚ K₀ K₀ => D0Aux (i : K₀)) hg
    simpa [w268920, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis evalEqPoly
  have : Finite t0 := w080430.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis evalEqPoly] using w080430.fintype_card_le_finrank
    · have hspImpl : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun D0Aux => ?_
        have hD0 : D0Aux = ∑ l : t0, D0Aux (l : K₀) • d l := Derivation.ext fun y => by
          rw [w268920]
          simpa using w524116 ext (RingHom.id K₀) Subtype.val ht0Aux d hd D0Aux y
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hspImpl, finrank_top, Module.finrank_eq_card_basis evalEqPoly, Fintype.card_fin] at h
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((w831726 _).1 ht0Aux).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨w040327, hsub, hsup⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨w895075, w426862⟩ := dual X.K ⊥ w040327 Subtype.val ((w831726 _).2 hsup)
  let AnalyticKronecker : t0 → Derivation ℚ X.K X.K := fun l => w895075 ⟨ι l, hsub ⟨l, rfl⟩⟩
  have hNormLeMul : ∀ l l' : t0, AnalyticKronecker l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := w426862.2 ⟨ι l, hsub ⟨l, rfl⟩⟩ ⟨ι l', hsub ⟨l', rfl⟩⟩
    by_cases hll : l = l'
    · subst hll
      simpa using h
    · have hNeA : (⟨ι l, hsub ⟨l, rfl⟩⟩ : w040327) ≠ ⟨ι l', hsub ⟨l', rfl⟩⟩ :=
        fun h' => hll (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hll, hNeA, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := Sum.elim (fun i => V (X.D i)) fun b => V (D2 (Sum.inl b))
  have hexpAux : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • V (D2 g) := fun E => funext fun l => by
    have h := w524116 ext (RingHom.id X.K) B hB' D2 hD2Aux E (ι l)
    simpa [V, Finset.sum_apply] using h
  have hmem : ∀ g, V (D2 g) ∈ Submodule.span X.K (Set.range W) := fun g => by
    rcases g with b | i
    · exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
    · rw [w259202]
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hspanA : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hvAux : v = ∑ l, v l • V (AnalyticKronecker l) := by
      funext l'
      simp [V, hNormLeMul, Finset.sum_apply]
    rw [hvAux]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hexpAux]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)
  have w432260 : ∀ i i', X.D i (ι (T₀ i')) = if i = i' then 1 else 0 := fun i i' => by
    simpa [hT] using X.dual i i'
  have w490905 : ∀ i y, y ∈ X.κ → X.D i y = 0 := fun i y hy => X.vertical i y hy
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        w524116 ext ι Subtype.val ht0Aux d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [w432260, hi] using h2
  obtain ⟨k, σ, mul8, hli⟩ := w610510 W hWl hspanA
  rw [Module.finrank_fintype_fun_eq_card, hcard] at mul8
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inl (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr mul8)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i => ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (evalEqPoly.repr (d l) i)
  have hdx : ∀ l y, d l y = ∑ i, evalEqPoly.repr (d l) i * evalEqPoly i y := fun l y => by
    conv_lhs => rw [← evalEqPoly.sum_repr (d l)]
    exact w268920 _ _ _ y
  have hM : ∀ r y, Sum.elim δ X.D r (ι y) = ∑ i, M r i * ι (evalEqPoly i y) := fun r y => by
    rw [w524116 ext ι Subtype.val ht0Aux d hd (Sum.elim δ X.D r) y]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i <;> rfl
  exact ⟨k, m, e, δ, _, j, w020091 ι e evalEqPoly _ M hM Subtype.val hV, hB,
    fun a => ⟨hpres _, w836756 _, w012739 _⟩, fun u => w019389 ι e evalEqPoly _ M hM u⟩

end Arithmetic.V.w618655.Field
end
end

/- P.M64379 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.w972680
open Fintype (card)

namespace w387619

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

theorem w592472 {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem w950963 {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, w854558 g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => w592472 hy (hbs i)

theorem w394141 {G : ℕ → ℕ} (hD : CardAbs.v834387 G) (E : w198150) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : w854558 g E.y t) (hbs : ∀ i, w854558 g E.y (b i)) : w854558 (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem smEqMap (X : v386368) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have hallAux : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have hmapAux : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [hmapAux, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, hallAux z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, htsAux, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ hMulLeAdd using fun z : t => htsAux z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← hMulLeAdd a, ← hMulLeAdd a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← hMulLeAdd (e.symm k)]

end w387619

open w387619 in
theorem w253166 : w387619 := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS w058356 w432260 x hx
  obtain ⟨w571516, -, w531083, -, -, -, -, w188932, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have hValueNonneg_35 : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := smEqMap X c hS.base
  have hcard := hS.card_le
  let E₀ : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : w198150 := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := hValueNonneg_35 g
  have h₂ := hValueNonneg_35 (G g)
  have h₃ := hValueNonneg_35 (G (G g))
  have hbs : ∀ i, w854558 g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, w854558 (G g) y (y i) := fun i => (w571516 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, w854558 (G g) y t → w854558 (G (G g)) E₁.y t := fun t ht =>
    w394141 w531083 E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => w968506 (by omega) (hbs i)
  have hDx : w854558 (G (G (G g))) E₁.y (D x) := by
    refine w188932 E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (w968506 (by omega) hx))
    rintro (i | k)
    exacts [up _ (w968506 (by omega) (w432260 i)), up _ (w968506 (by omega) (w058356 (j k)))]
  have hyBAux : IsTranscendenceBasis ℚ y := w950963 hS.indep hb hbs
  have hback : w854558 (G (G (G (G g)))) y (D x) :=
    w394141 w531083 E₁ hyBAux (by omega) (by omega) hDx fun i => w968506 (by omega) (up _ (hy i))
  refine w968506 ?_ hback
  have hidAux : id ≤ G := fun n => by have := hValueNonneg_35 n; simp only [id]; omega
  have w343410 := Function.id_le_iterate_of_id_le hidAux 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at w343410
  exact w343410.trans (hG' g)

end Arithmetic.V.w618655.Field
end
end

/- P.M73860 -/
section

end

/- P.M35492 -/
section

end

/- P.M65860 -/
section

end

/- P.M80056 -/
section

end

/- P.M92582 -/
section

end

/- P.M52072 -/
section

end

/- P.M30754 -/
section

end
