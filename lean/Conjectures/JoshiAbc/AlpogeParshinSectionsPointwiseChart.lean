import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart.Base

namespace ParshinPointwiseHelper

noncomputable section

open CategoryTheory AlgebraicGeometry Module MvPolynomial KaehlerDifferential
open scoped TensorProduct

/-! ### Block 2: Localized presentations and Jacobian derivations -/

section LocalizedPresentation

lemma map_mul_unit_of_isLocalization_away
    {A₀ A : Type} [CommRing A₀] [CommRing A] [Algebra A₀ A]
    (r : A₀) [IsLocalization.Away r A] {σ : Type}
    (p : MvPolynomial σ A) :
    ∃ (N : ℕ) (p₀ : MvPolynomial σ A₀),
      MvPolynomial.map (algebraMap A₀ A) p₀ = C (algebraMap A₀ A r ^ N) * p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, ⟨_, N, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers r) a
    refine ⟨N, C x, ?_⟩
    rw [map_C, ← map_pow, ← hx, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨N₁, p₀, hp₀⟩ := hp
    obtain ⟨N₂, q₀, hq₀⟩ := hq
    refine ⟨N₁ + N₂, C (r ^ N₂) * p₀ + C (r ^ N₁) * q₀, ?_⟩
    simp only [map_add, map_mul, map_C, map_pow, hp₀, hq₀, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨N, p₀, hp₀⟩ := hp
    refine ⟨N, p₀ * X i, ?_⟩
    rw [map_mul, map_X, hp₀]
    ring

lemma eliminate_last_var
    {A₀ : Type} [CommRing A₀] {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) A₀)
    (p₀ : MvPolynomial (Fin (n + 2)) A₀) :
    let Q : MvPolynomial (Fin (n + 2)) A₀ := MvPolynomial.rename Fin.castSucc q
    let relLast : MvPolynomial (Fin (n + 2)) A₀ := Q * X (Fin.last (n + 1)) - 1
    ∃ (N : ℕ) (p₁ : MvPolynomial (Fin (n + 1)) A₀),
      Q ^ N * p₀ - MvPolynomial.rename Fin.castSucc p₁ ∈ Ideal.span {relLast} := by
  intro Q relLast
  induction p₀ using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_⟩
    simp
  | add p r hp hr =>
    obtain ⟨N₁, p₁, h₁⟩ := hp
    obtain ⟨N₂, r₁, h₂⟩ := hr
    refine ⟨N₁ + N₂, q ^ N₂ * p₁ + q ^ N₁ * r₁, ?_⟩
    have hsplit : Q ^ (N₁ + N₂) * (p + r) - MvPolynomial.rename Fin.castSucc (q ^ N₂ * p₁ + q ^ N₁ * r₁) =
        Q ^ N₂ * (Q ^ N₁ * p - MvPolynomial.rename Fin.castSucc p₁) +
        Q ^ N₁ * (Q ^ N₂ * r - MvPolynomial.rename Fin.castSucc r₁) := by
      simp only [Q, map_add, map_mul, map_pow]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ h₂)
  | mul_X p i hp =>
    obtain ⟨N, p₁, h₁⟩ := hp
    refine Fin.lastCases ?_ ?_ i
    · refine ⟨N + 1, p₁, ?_⟩
      have hsplit : Q ^ (N + 1) * (p * X (Fin.last (n + 1))) - MvPolynomial.rename Fin.castSucc p₁ =
          Q ^ N * p * relLast + (Q ^ N * p - MvPolynomial.rename Fin.castSucc p₁) := by
        dsimp only [relLast]
        ring
      rw [hsplit]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) h₁
    · intro j
      refine ⟨N, p₁ * X j, ?_⟩
      have hsplit : Q ^ N * (p * X (Fin.castSucc j)) - MvPolynomial.rename Fin.castSucc (p₁ * X j) =
          (Q ^ N * p - MvPolynomial.rename Fin.castSucc p₁) * X (Fin.castSucc j) := by
        simp only [map_mul, rename_X]
        ring
      rw [hsplit]
      exact Ideal.mul_mem_right _ _ h₁

lemma pderiv_rename_castSucc_last
    {A : Type} [CommRing A] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) A) :
    pderiv (Fin.last (n + 1)) (MvPolynomial.rename Fin.castSucc p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X]

lemma pderiv_rename_castSucc_castSucc
    {A : Type} [CommRing A] {n : ℕ}
    (j : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) A) :
    pderiv (Fin.castSucc j) (MvPolynomial.rename Fin.castSucc p) =
      MvPolynomial.rename Fin.castSucc (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : Fin.castSucc k ≠ Fin.castSucc j := fun h => hjk (Fin.castSucc_injective _ h).symm
      simp [pderiv_X_of_ne hne, pderiv_X_of_ne (Ne.symm hjk)]

lemma pderiv_map_comm
    {A₀ A : Type} [CommRing A₀] [CommRing A] (φ : A₀ →+* A) {σ : Type}
    (j : σ) (p : MvPolynomial σ A₀) :
    pderiv j (MvPolynomial.map φ p) = MvPolynomial.map φ (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, map_X, Derivation.leibniz, hp, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [pderiv_X_of_ne (Ne.symm hjk)]

/-- `p ↦ jacPoly rel p` as a derivation `MvPolynomial (Fin (n + 1)) A → MvPolynomial (Fin (n + 1)) A`. -/
def jacPolyDeriv {A : Type} [CommRing A] {n : ℕ}
    (rel : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) where
  toFun p := jacPoly rel p
  map_add' p q := by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
      Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) (p + q) rel i)
    have h1 : M = M.updateRow 0 ((fun j => pderiv j p) + (fun j => pderiv j q)) := by
      ext i j
      refine Fin.cases ?_ ?_ i
      · simp [M, map_add]
      · intro k; simp [M]
    have h2 : M.updateRow 0 (fun j => pderiv j p) =
        Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p rel i) := by
      ext i j; refine Fin.cases ?_ ?_ i <;> simp [M]
    have h3 : M.updateRow 0 (fun j => pderiv j q) =
        Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q rel i) := by
      ext i j; refine Fin.cases ?_ ?_ i <;> simp [M]
    change M.det = jacPoly rel p + jacPoly rel q
    rw [h1, Matrix.det_updateRow_add, h2, h3]
  map_smul' a p := by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
      Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) (a • p) rel i)
    have h1 : M = M.updateRow 0 ((C a : MvPolynomial (Fin (n + 1)) A) • fun j => pderiv j p) := by
      ext i j
      refine Fin.cases ?_ ?_ i
      · simp [M, smul_eq_C_mul]
      · intro k; simp [M]
    have h2 : M.updateRow 0 (fun j => pderiv j p) =
        Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p rel i) := by
      ext i j; refine Fin.cases ?_ ?_ i <;> simp [M]
    simp only [RingHom.id_apply]
    change M.det = a • jacPoly rel p
    rw [h1, Matrix.det_updateRow_smul, h2]
    change C a * jacPoly rel p = a • jacPoly rel p
    rw [smul_eq_C_mul]
  map_one_eq_zero' := by
    exact Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => by simp)
  leibniz' p q := by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
      Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) (p * q) rel i)
    have h1 : M = M.updateRow 0 ((p • fun j => pderiv j q) + (q • fun j => pderiv j p)) := by
      ext i j
      refine Fin.cases ?_ ?_ i
      · simp [M, Derivation.leibniz]
      · intro k; simp [M]
    have h2 : M.updateRow 0 (fun j => pderiv j q) =
        Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q rel i) := by
      ext i j; refine Fin.cases ?_ ?_ i <;> simp [M]
    have h3 : M.updateRow 0 (fun j => pderiv j p) =
        Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p rel i) := by
      ext i j; refine Fin.cases ?_ ?_ i <;> simp [M]
    change M.det = p • _ + q • _
    rw [h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, h2, h3]
    rfl

lemma jacPoly_eq_zero_of_mem_span
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (val : Fin (n + 1) → B) (rel : Fin n → MvPolynomial (Fin (n + 1)) A)
    (hrel : ∀ k, aeval val (rel k) = 0)
    (r : MvPolynomial (Fin (n + 1)) A) (hr : r ∈ Ideal.span (Set.range rel)) :
    aeval val (jacPoly rel r) = 0 := by
  have hmem : ∀ x ∈ Ideal.span (Set.range rel), aeval val x = 0 ∧ aeval val (jacPoly rel x) = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => aeval val y = 0 ∧ aeval val (jacPoly rel y) = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      refine ⟨hrel k, ?_⟩
      have hdet0 : jacPoly rel (rel k) = 0 := by
        apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
        ext j; simp
      rw [hdet0, map_zero]
    · exact ⟨map_zero _, by
        have h0 : jacPoly rel (0 : MvPolynomial (Fin (n + 1)) A) = 0 := (jacPolyDeriv rel).map_zero
        rw [h0, map_zero]⟩
    · rintro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      refine ⟨by rw [map_add, hx1, hy1, add_zero], ?_⟩
      change aeval val (jacPolyDeriv rel (x + y)) = 0
      rw [map_add, map_add]
      change aeval val (jacPoly rel x) + aeval val (jacPoly rel y) = 0
      rw [hx2, hy2, add_zero]
    · rintro c x _ ⟨hx1, hx2⟩
      refine ⟨by rw [smul_eq_mul, map_mul, hx1, mul_zero], ?_⟩
      rw [smul_eq_mul]
      change aeval val (jacPolyDeriv rel (c * x)) = 0
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
      change aeval val c * aeval val (jacPoly rel x) + aeval val x * aeval val (jacPoly rel c) = 0
      rw [hx1, hx2, mul_zero, zero_mul, add_zero]
  exact (hmem r hr).2

lemma jacPoly_localized_castSucc
    {A₀ A : Type} [CommRing A₀] [CommRing A] (ιA : A₀ →+* A) {n : ℕ}
    (rel : Fin n → MvPolynomial (Fin (n + 1)) A₀)
    (q : MvPolynomial (Fin (n + 1)) A₀)
    (p₀ : MvPolynomial (Fin (n + 1)) A₀) :
    let Q : MvPolynomial (Fin (n + 2)) A := MvPolynomial.rename Fin.castSucc (MvPolynomial.map ιA q)
    let rel' : Fin (n + 1) → MvPolynomial (Fin (n + 2)) A :=
      Fin.lastCases (Q * X (Fin.last (n + 1)) - 1)
        (fun k => MvPolynomial.rename Fin.castSucc (MvPolynomial.map ιA (rel k)))
    jacPoly rel' (MvPolynomial.rename Fin.castSucc (MvPolynomial.map ιA p₀)) =
      Q * MvPolynomial.rename Fin.castSucc (MvPolynomial.map ιA (jacPoly rel p₀)) := by
  intro Q rel'
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) (MvPolynomial (Fin (n + 2)) A) :=
    Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) (MvPolynomial.rename Fin.castSucc (MvPolynomial.map ιA p₀)) rel' i)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last (n + 1))]
  rw [Finset.sum_eq_single (Fin.last (n + 1))]
  · have hsign : (-1 : MvPolynomial (Fin (n + 2)) A) ^ ((Fin.last (n + 1) : Fin (n + 2)).val + (Fin.last (n + 1) : Fin (n + 2)).val) = 1 := by
      simp [← two_mul, pow_mul]
    have hdiag : M (Fin.last (n + 1)) (Fin.last (n + 1)) = Q := by
      have hcell : M (Fin.last (n + 1)) (Fin.last (n + 1)) =
          pderiv (Fin.last (n + 1)) (rel' (Fin.last n)) := rfl
      rw [hcell]
      simp only [rel', Fin.lastCases_last, map_sub, Derivation.map_one_eq_zero, sub_zero,
        Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one]
      have hQ0 : pderiv (Fin.last (n + 1)) Q = 0 := pderiv_rename_castSucc_last _
      rw [hQ0, mul_zero, add_zero]
    let ψ : MvPolynomial (Fin (n + 1)) A₀ →+* MvPolynomial (Fin (n + 2)) A :=
      (MvPolynomial.rename Fin.castSucc).toRingHom.comp (MvPolynomial.map ιA)
    have hsub : M.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove =
        ψ.mapMatrix (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p₀ rel i)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, Matrix.of_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.castSucc_zero, Fin.cons_zero]
        rw [pderiv_rename_castSucc_castSucc, pderiv_map_comm]
      · intro k
        have hcs : Fin.castSucc k.succ = (Fin.castSucc k).succ := rfl
        rw [hcs, Fin.cons_succ, Fin.cons_succ]
        simp only [rel', Fin.lastCases_castSucc]
        rw [pderiv_rename_castSucc_castSucc, pderiv_map_comm]
    rw [hsign, one_mul, hdiag, hsub, ← RingHom.map_det]
    rfl
  · intro i _ hi
    have hzero : M i (Fin.last (n + 1)) = 0 := by
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro _
        simp only [M, Matrix.of_apply, Fin.cons_zero]
        exact pderiv_rename_castSucc_last _
      · intro k hi
        have hk : k ≠ Fin.last n := fun h => hi (by subst h; rfl)
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
        simp only [M, Matrix.of_apply, Fin.cons_succ, rel', Fin.lastCases_castSucc]
        exact pderiv_rename_castSucc_last _
    rw [hzero, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Localize a presentation `P` of `B₀` over `A₀` to `B = (B₀)_g` over `A = (A₀)_r`,
producing a presentation `(val', rel')` of `B` over `A` and its Jacobian derivation `d'`. -/
lemma localized_presentation_data
    {A₀ A B₀ B : Type} [CommRing A₀] [CommRing A] [CommRing B₀] [CommRing B]
    [Algebra A₀ A] [Algebra A₀ B₀] [Algebra B₀ B] [Algebra A B]
    [Algebra A₀ B] [IsScalarTower A₀ A B] [IsScalarTower A₀ B₀ B]
    (r : A₀) [IsLocalization.Away r A]
    (g : B₀) [IsLocalization.Away g B]
    {n : ℕ} (P : Algebra.Presentation A₀ B₀ (Fin (n + 1)) (Fin n))
    (d : Derivation A₀ B₀ B₀)
    (hd_jac : ∀ p, d (aeval P.val p) = aeval P.val (jacPoly P.relation p)) :
    ∃ (val' : Fin (n + 2) → B)
      (rel' : Fin (n + 1) → MvPolynomial (Fin (n + 2)) A)
      (d' : Derivation A B B),
      Function.Surjective (aeval val' : MvPolynomial (Fin (n + 2)) A →ₐ[A] B) ∧
      Ideal.span (Set.range rel') = RingHom.ker (aeval val' : MvPolynomial (Fin (n + 2)) A →ₐ[A] B) ∧
      (∀ p, d' (aeval val' p) = aeval val' (jacPoly rel' p)) ∧
      (∀ b₀ : B₀, d' (algebraMap B₀ B b₀) = algebraMap B₀ B g * algebraMap B₀ B (d b₀)) := by
  obtain ⟨q, hq⟩ := P.algebraMap_surjective g
  rw [P.algebraMap_apply] at hq
  obtain ⟨ug, hug⟩ := IsLocalization.Away.algebraMap_isUnit (S := B) g
  let gInv : B := ug.inv
  have hg_inv : algebraMap B₀ B g * gInv = 1 := by
    rw [← hug]; exact ug.val_inv
  let val' : Fin (n + 2) → B :=
    Fin.lastCases gInv (fun i => algebraMap B₀ B (P.val i))
  let Q₀ : MvPolynomial (Fin (n + 2)) A₀ := MvPolynomial.rename Fin.castSucc q
  let Q : MvPolynomial (Fin (n + 2)) A := MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) q)
  let rel' : Fin (n + 1) → MvPolynomial (Fin (n + 2)) A :=
    Fin.lastCases (Q * X (Fin.last (n + 1)) - 1)
      (fun k => MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) (P.relation k)))
  have haeval_cast : ∀ p₀ : MvPolynomial (Fin (n + 1)) A₀,
      aeval val' (MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) p₀)) =
        algebraMap B₀ B (aeval P.val p₀) := by
    intro p₀
    induction p₀ using MvPolynomial.induction_on with
    | C a =>
      simp only [map_C, rename_C, aeval_C]
      rw [← IsScalarTower.algebraMap_apply A₀ A B, IsScalarTower.algebraMap_apply A₀ B₀ B]
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p₁ j h₁ =>
      simp only [map_mul, map_X, rename_X, aeval_X, h₁, val', Fin.lastCases_castSucc]
  have hQ_val : aeval val' Q = algebraMap B₀ B g := by
    rw [haeval_cast q, hq]
  have hrel'_zero : ∀ k : Fin (n + 1), aeval val' (rel' k) = 0 := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simp only [rel', Fin.lastCases_last, map_sub, map_mul, map_one, hQ_val, aeval_X,
        val', hg_inv, sub_self]
    · intro k'
      simp only [rel', Fin.lastCases_castSucc, haeval_cast, P.aeval_val_relation, map_zero]
  have hsurj : Function.Surjective (aeval val' : MvPolynomial (Fin (n + 2)) A →ₐ[A] B) := by
    intro b
    obtain ⟨⟨b₀, ⟨_, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) b
    obtain ⟨p₀, hp₀⟩ := P.algebraMap_surjective b₀
    rw [P.algebraMap_apply] at hp₀
    refine ⟨MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) p₀) * X (Fin.last (n + 1)) ^ k, ?_⟩
    rw [map_mul, map_pow, haeval_cast, hp₀, aeval_X]
    simp only [val', Fin.lastCases_last]
    have hmul : b * (algebraMap B₀ B g ^ k * gInv ^ k) = algebraMap B₀ B b₀ * gInv ^ k := by
      rw [← mul_assoc, ← map_pow, hb]
    have hone : algebraMap B₀ B g ^ k * gInv ^ k = 1 := by
      rw [← mul_pow, hg_inv, one_pow]
    rw [hone, mul_one] at hmul
    exact hmul.symm
  have hker : Ideal.span (Set.range rel') = RingHom.ker (aeval val' : MvPolynomial (Fin (n + 2)) A →ₐ[A] B) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hrel'_zero k
    · intro p hp
      change aeval val' p = 0 at hp
      obtain ⟨M, p₀, hp₀⟩ := map_mul_unit_of_isLocalization_away (A₀ := A₀) (A := A) r p
      have hr_unit : IsUnit (C (algebraMap A₀ A r ^ M) : MvPolynomial (Fin (n + 2)) A) :=
        ((IsLocalization.Away.algebraMap_isUnit (S := A) r).pow M).map C
      suffices hmem₀ : MvPolynomial.map (algebraMap A₀ A) p₀ ∈ Ideal.span (Set.range rel') by
        rw [hp₀] at hmem₀
        obtain ⟨u, hu⟩ := hr_unit
        have hp_eq : p = u.inv * (u.val * p) := by rw [← mul_assoc, u.inv_val, one_mul]
        rw [hp_eq, hu]
        exact Ideal.mul_mem_left _ _ hmem₀
      obtain ⟨N, p₁, hN⟩ := eliminate_last_var q p₀
      have hQ_map : MvPolynomial.map (algebraMap A₀ A) Q₀ = Q :=
        MvPolynomial.map_rename (algebraMap A₀ A) Fin.castSucc q
      have hrelLast_mem : MvPolynomial.map (algebraMap A₀ A) (Q₀ * X (Fin.last (n + 1)) - 1) ∈
          Ideal.span (Set.range rel') := by
        rw [map_sub, map_mul, map_X, map_one, hQ_map]
        exact Ideal.subset_span ⟨Fin.last n, by simp [rel']⟩
      have hN_mem : Q ^ N * MvPolynomial.map (algebraMap A₀ A) p₀ -
          MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) p₁) ∈
          Ideal.span (Set.range rel') := by
        have hmap_mem : MvPolynomial.map (algebraMap A₀ A) (Q₀ ^ N * p₀ - MvPolynomial.rename Fin.castSucc p₁) ∈
            Ideal.span (Set.range rel') := by
          have := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap A₀ A)) hN
          rw [Ideal.map_span] at this
          refine Ideal.span_le.mpr ?_ this
          rintro _ ⟨_, rfl, rfl⟩
          exact hrelLast_mem
        have hren_comm : MvPolynomial.map (algebraMap A₀ A) (MvPolynomial.rename Fin.castSucc p₁) =
            MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) p₁) :=
          MvPolynomial.map_rename (algebraMap A₀ A) Fin.castSucc p₁
        simpa [map_sub, map_mul, map_pow, hQ_map, hren_comm] using hmap_mem
      have hp₁_zero : algebraMap B₀ B (aeval P.val p₁) = 0 := by
        have hsub0 : aeval val' (Q ^ N * MvPolynomial.map (algebraMap A₀ A) p₀ -
            MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) p₁)) = 0 := by
          have hle : Ideal.span (Set.range rel') ≤ RingHom.ker (aeval val' : MvPolynomial (Fin (n + 2)) A →ₐ[A] B) := by
            rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩; exact hrel'_zero k
          exact hle hN_mem
        rw [map_sub, map_mul, hp₀, map_mul, hp, mul_zero, mul_zero, zero_sub, neg_eq_zero,
          haeval_cast] at hsub0
        exact hsub0
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B _).mp hp₁_zero
      have hkerP : q ^ k * p₁ ∈ Ideal.span (Set.range P.relation) := by
        rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
        change (aeval P.val) (q ^ k * p₁) = 0
        rw [map_mul, map_pow, hq, hk]
      have hqk_mem : MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) (q ^ k * p₁)) ∈
          Ideal.span (Set.range rel') := by
        let ψ : MvPolynomial (Fin (n + 1)) A₀ →+* MvPolynomial (Fin (n + 2)) A :=
          (MvPolynomial.rename Fin.castSucc).toRingHom.comp (MvPolynomial.map (algebraMap A₀ A))
        have hmap := Ideal.mem_map_of_mem ψ hkerP
        rw [Ideal.map_span] at hmap
        refine Ideal.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact Ideal.subset_span ⟨Fin.castSucc j, by simp [rel', ψ]⟩
      have hQNk_mem : Q ^ (N + k) * MvPolynomial.map (algebraMap A₀ A) p₀ ∈ Ideal.span (Set.range rel') := by
        have hsplit : Q ^ (N + k) * MvPolynomial.map (algebraMap A₀ A) p₀ =
            Q ^ k * (Q ^ N * MvPolynomial.map (algebraMap A₀ A) p₀ -
              MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) p₁)) +
            MvPolynomial.rename Fin.castSucc (MvPolynomial.map (algebraMap A₀ A) (q ^ k * p₁)) := by
          rw [map_mul, map_mul, map_pow, map_pow, pow_add]
          dsimp only [Q]
          ring
        rw [hsplit]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hN_mem) hqk_mem
      have hone_sub : (1 : MvPolynomial (Fin (n + 2)) A) - (Q * X (Fin.last (n + 1))) ^ (N + k) ∈
          Ideal.span (Set.range rel') := by
        have hgeom : (1 : MvPolynomial (Fin (n + 2)) A) - (Q * X (Fin.last (n + 1))) ^ (N + k) =
            -(∑ j ∈ Finset.range (N + k), (Q * X (Fin.last (n + 1))) ^ j) *
              (Q * X (Fin.last (n + 1)) - 1) := by
          rw [neg_mul, geom_sum_mul]; ring
        rw [hgeom]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Fin.last n, by simp [rel']⟩)
      have hdecomp : MvPolynomial.map (algebraMap A₀ A) p₀ =
          X (Fin.last (n + 1)) ^ (N + k) * (Q ^ (N + k) * MvPolynomial.map (algebraMap A₀ A) p₀) +
          MvPolynomial.map (algebraMap A₀ A) p₀ * (1 - (Q * X (Fin.last (n + 1))) ^ (N + k)) := by
        rw [mul_pow]; ring
      rw [hdecomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hQNk_mem) (Ideal.mul_mem_left _ _ hone_sub)
  have hwell : ∀ p₁ p₂ : MvPolynomial (Fin (n + 2)) A,
      aeval val' p₁ = aeval val' p₂ → aeval val' (jacPoly rel' p₁) = aeval val' (jacPoly rel' p₂) := by
    intro p₁ p₂ h12
    have hsub : p₁ - p₂ ∈ Ideal.span (Set.range rel') := by
      rw [hker]
      change aeval val' (p₁ - p₂) = 0
      rw [map_sub, h12, sub_self]
    have hz := jacPoly_eq_zero_of_mem_span val' rel' hrel'_zero (p₁ - p₂) hsub
    change aeval val' (jacPolyDeriv rel' (p₁ - p₂)) = 0 at hz
    rw [map_sub, map_sub, sub_eq_zero] at hz
    exact hz
  let d' : Derivation A B B :=
    { toFun := fun b => aeval val' (jacPoly rel' (Classical.choose (hsurj b)))
      map_add' := fun x y => by
        let px := Classical.choose (hsurj x)
        let py := Classical.choose (hsurj y)
        let pxy := Classical.choose (hsurj (x + y))
        have hx : aeval val' px = x := Classical.choose_spec (hsurj x)
        have hy : aeval val' py = y := Classical.choose_spec (hsurj y)
        have hxy : aeval val' pxy = aeval val' (px + py) := by
          rw [map_add, hx, hy]; exact Classical.choose_spec (hsurj (x + y))
        change aeval val' (jacPoly rel' pxy) = aeval val' (jacPoly rel' px) + aeval val' (jacPoly rel' py)
        rw [hwell pxy (px + py) hxy]
        change aeval val' (jacPolyDeriv rel' (px + py)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun a x => by
        let px := Classical.choose (hsurj x)
        let pax := Classical.choose (hsurj (a • x))
        have hx : aeval val' px = x := Classical.choose_spec (hsurj x)
        have hax : aeval val' pax = aeval val' (a • px) := by
          rw [map_smul, hx]; exact Classical.choose_spec (hsurj (a • x))
        simp only [RingHom.id_apply]
        change aeval val' (jacPoly rel' pax) = a • aeval val' (jacPoly rel' px)
        rw [hwell pax (a • px) hax]
        change (aeval val' : MvPolynomial (Fin (n + 2)) A →ₐ[A] B) (jacPolyDeriv rel' (a • px)) =
          a • (aeval val' : MvPolynomial (Fin (n + 2)) A →ₐ[A] B) (jacPoly rel' px)
        rw [(jacPolyDeriv rel').map_smul a px, Algebra.smul_def, Algebra.smul_def, map_mul,
          AlgHom.commutes]
        rfl
      map_one_eq_zero' := by
        let p1 := Classical.choose (hsurj 1)
        have h1 : aeval val' p1 = aeval val' (1 : MvPolynomial (Fin (n + 2)) A) := by
          rw [map_one]; exact Classical.choose_spec (hsurj 1)
        change aeval val' (jacPoly rel' p1) = 0
        rw [hwell p1 1 h1]
        change aeval val' (jacPolyDeriv rel' 1) = 0
        rw [Derivation.map_one_eq_zero, map_zero]
      leibniz' := fun x y => by
        let px := Classical.choose (hsurj x)
        let py := Classical.choose (hsurj y)
        let pxy := Classical.choose (hsurj (x * y))
        have hx : aeval val' px = x := Classical.choose_spec (hsurj x)
        have hy : aeval val' py = y := Classical.choose_spec (hsurj y)
        have hxy : aeval val' pxy = aeval val' (px * py) := by
          rw [map_mul, hx, hy]; exact Classical.choose_spec (hsurj (x * y))
        change aeval val' (jacPoly rel' pxy) = x • aeval val' (jacPoly rel' py) + y • aeval val' (jacPoly rel' px)
        rw [hwell pxy (px * py) hxy]
        change aeval val' (jacPolyDeriv rel' (px * py)) = _
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hx, hy]
        simp only [smul_eq_mul]
        rfl }
  have hd'_jac : ∀ p, d' (aeval val' p) = aeval val' (jacPoly rel' p) := by
    intro p
    exact hwell _ p (Classical.choose_spec (hsurj (aeval val' p)))
  refine ⟨val', rel', d', hsurj, hker, hd'_jac, ?_⟩
  intro b₀
  obtain ⟨p₀, hp₀⟩ := P.algebraMap_surjective b₀
  rw [P.algebraMap_apply] at hp₀
  rw [← hp₀, ← haeval_cast p₀, hd'_jac, jacPoly_localized_castSucc, map_mul, hQ_val,
    haeval_cast, hd_jac]

end LocalizedPresentation

/-! ### Block 3: Comparing two presentations on the same algebra via common polynomial ring -/

section ComparePresentations

def optionSumEquiv (α β : Type) : Option (α ⊕ β) ≃ Option α ⊕ β where
  toFun
    | none => Sum.inl none
    | some (Sum.inl a) => Sum.inl (some a)
    | some (Sum.inr b) => Sum.inr b
  invFun
    | Sum.inl none => none
    | Sum.inl (some a) => some (Sum.inl a)
    | Sum.inr b => some (Sum.inr b)
  left_inv x := by rcases x with _ | (a | b) <;> rfl
  right_inv x := by rcases x with (_ | a) | b <;> rfl

lemma pderiv_rename_inl_inr
    {A : Type} [CommRing A] {α β : Type}
    (j : β) (p : MvPolynomial α A) :
    pderiv (Sum.inr j) (MvPolynomial.rename (Sum.inl : α → α ⊕ β) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X_of_ne]

lemma pderiv_rename_inr_inl
    {A : Type} [CommRing A] {α β : Type}
    (i : α) (p : MvPolynomial β A) :
    pderiv (Sum.inl i) (MvPolynomial.rename (Sum.inr : β → α ⊕ β) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X_of_ne]

lemma pderiv_rename_inl_inl
    {A : Type} [CommRing A] {α β : Type}
    (i : α) (p : MvPolynomial α A) :
    pderiv (Sum.inl i) (MvPolynomial.rename (Sum.inl : α → α ⊕ β) p) =
      MvPolynomial.rename Sum.inl (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : (Sum.inl k : α ⊕ β) ≠ Sum.inl i := fun h => hik (Sum.inl.inj h).symm
      simp [pderiv_X_of_ne hne, pderiv_X_of_ne (Ne.symm hik)]

lemma pderiv_rename_inr_inr
    {A : Type} [CommRing A] {α β : Type}
    (j : β) (p : MvPolynomial β A) :
    pderiv (Sum.inr j) (MvPolynomial.rename (Sum.inr : β → α ⊕ β) p) =
      MvPolynomial.rename Sum.inr (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (Sum.inr k : α ⊕ β) ≠ Sum.inr j := fun h => hjk (Sum.inr.inj h).symm
      simp [pderiv_X_of_ne hne, pderiv_X_of_ne (Ne.symm hjk)]

lemma sub_subst_mem_span
    {A : Type} [CommRing A] {α β : Type}
    (h : β → MvPolynomial α A) (p : MvPolynomial (α ⊕ β) A) :
    p - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) p) ∈
      Ideal.span (Set.range fun j : β => X (Sum.inr j) - MvPolynomial.rename Sum.inl (h j)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hsplit : (p + q) - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) (p + q)) =
        (p - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) p)) +
        (q - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) q)) := by
      simp only [map_add]; ring
    rw [hsplit]
    exact Ideal.add_mem _ hp hq
  | mul_X p s hp =>
    cases s with
    | inl i =>
      have hsplit : p * X (Sum.inl i) - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) (p * X (Sum.inl i))) =
          (p - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) p)) * X (Sum.inl i) := by
        simp only [map_mul, aeval_X, Sum.elim_inl, rename_X]; ring
      rw [hsplit]
      exact Ideal.mul_mem_right _ _ hp
    | inr j =>
      have hsplit : p * X (Sum.inr j) - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) (p * X (Sum.inr j))) =
          p * (X (Sum.inr j) - MvPolynomial.rename Sum.inl (h j)) +
          (p - MvPolynomial.rename Sum.inl (aeval (Sum.elim X h) p)) * MvPolynomial.rename Sum.inl (h j) := by
        simp only [map_mul, aeval_X, Sum.elim_inr]; ring
      rw [hsplit]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
        (Ideal.mul_mem_right _ _ hp)

lemma common_poly_ker_inl
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {n₁ n₂ N : ℕ}
    (val₁ : Fin (n₁ + 1) → B) (rel₁ : Fin n₁ → MvPolynomial (Fin (n₁ + 1)) A)
    (hker₁ : Ideal.span (Set.range rel₁) = RingHom.ker (aeval val₁ : MvPolynomial (Fin (n₁ + 1)) A →ₐ[A] B))
    (val₂ : Fin (n₂ + 1) → B)
    (h : Fin (n₂ + 1) → MvPolynomial (Fin (n₁ + 1)) A)
    (hh : ∀ j, aeval val₁ (h j) = val₂ j)
    (eF : Fin N ≃ Fin n₁ ⊕ Fin (n₂ + 1)) :
    let F : Fin N → MvPolynomial (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) A := fun a =>
      Sum.elim (fun r => MvPolynomial.rename Sum.inl (rel₁ r))
        (fun j => X (Sum.inr j) - MvPolynomial.rename Sum.inl (h j)) (eF a)
    Ideal.span (Set.range F) =
      RingHom.ker (aeval (Sum.elim val₁ val₂) : MvPolynomial (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) A →ₐ[A] B) := by
  intro F
  let φ : MvPolynomial (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) A →ₐ[A] B := aeval (Sum.elim val₁ val₂)
  have hφ_inl : ∀ p : MvPolynomial (Fin (n₁ + 1)) A, φ (MvPolynomial.rename Sum.inl p) = aeval val₁ p := by
    intro p; simp [φ, aeval_rename, Function.comp_def]
  have hF_le : Ideal.span (Set.range F) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    dsimp only [F]
    cases eF a with
    | inl r =>
      change φ (MvPolynomial.rename Sum.inl (rel₁ r)) = 0
      rw [hφ_inl]
      have hr : rel₁ r ∈ RingHom.ker (aeval val₁ : MvPolynomial (Fin (n₁ + 1)) A →ₐ[A] B) := by
        rw [← hker₁]; exact Ideal.subset_span ⟨r, rfl⟩
      exact hr
    | inr j =>
      change φ (X (Sum.inr j) - MvPolynomial.rename Sum.inl (h j)) = 0
      rw [map_sub, hφ_inl, hh j]; simp [φ]
  apply le_antisymm hF_le
  intro p hp
  change φ p = 0 at hp
  let p₁ : MvPolynomial (Fin (n₁ + 1)) A := aeval (Sum.elim X h) p
  have hsub := sub_subst_mem_span h p
  have hsub_F : p - MvPolynomial.rename Sum.inl p₁ ∈ Ideal.span (Set.range F) := by
    refine Ideal.span_le.mpr ?_ hsub
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨eF.symm (Sum.inr j), by simp [F]⟩
  have hp₁_ker : p₁ ∈ Ideal.span (Set.range rel₁) := by
    rw [hker₁]
    change aeval val₁ p₁ = 0
    have hφ_sub : φ (p - MvPolynomial.rename Sum.inl p₁) = 0 := hF_le hsub_F
    rw [map_sub, hp, zero_sub, neg_eq_zero, hφ_inl] at hφ_sub
    exact hφ_sub
  have hp₁_F : MvPolynomial.rename Sum.inl p₁ ∈ Ideal.span (Set.range F) := by
    have hmap := Ideal.mem_map_of_mem
      (MvPolynomial.rename (Sum.inl : Fin (n₁ + 1) → Fin (n₁ + 1) ⊕ Fin (n₂ + 1))).toRingHom hp₁_ker
    rw [Ideal.map_span] at hmap
    refine Ideal.span_le.mpr ?_ hmap
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨eF.symm (Sum.inl r), by simp [F]⟩
  have : p = (p - MvPolynomial.rename Sum.inl p₁) + MvPolynomial.rename Sum.inl p₁ := by ring
  rw [this]
  exact Ideal.add_mem _ hsub_F hp₁_F

lemma common_poly_det_inl
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {n₁ n₂ N : ℕ}
    (val₁ : Fin (n₁ + 1) → B) (rel₁ : Fin n₁ → MvPolynomial (Fin (n₁ + 1)) A)
    (d₁ : Derivation A B B) (hd₁ : ∀ p, d₁ (aeval val₁ p) = aeval val₁ (jacPoly rel₁ p))
    (val₂ : Fin (n₂ + 1) → B)
    (h : Fin (n₂ + 1) → MvPolynomial (Fin (n₁ + 1)) A)
    (eF : Fin N ≃ Fin n₁ ⊕ Fin (n₂ + 1))
    (p₁ : MvPolynomial (Fin (n₁ + 1)) A) :
    let ι := Fin (n₁ + 1) ⊕ Fin (n₂ + 1)
    let φ : MvPolynomial ι A →ₐ[A] B := aeval (Sum.elim val₁ val₂)
    let F : Fin N → MvPolynomial ι A := fun a =>
      Sum.elim (fun r => MvPolynomial.rename Sum.inl (rel₁ r))
        (fun j => X (Sum.inr j) - MvPolynomial.rename Sum.inl (h j)) (eF a)
    let eOpt : Option (Fin N) ≃ ι :=
      (Equiv.optionCongr eF).trans
        ((optionSumEquiv (Fin n₁) (Fin (n₂ + 1))).trans
          (Equiv.sumCongr (finSuccEquiv n₁).symm (Equiv.refl _)))
    (Matrix.of fun row col : Option (Fin N) =>
      φ (pderiv (eOpt col) (Option.elim' (MvPolynomial.rename Sum.inl p₁) F row))).det =
      d₁ (aeval val₁ p₁) := by
  intro ι φ F eOpt
  let JF : Matrix (Option (Fin N)) (Option (Fin N)) B :=
    Matrix.of fun row col =>
      φ (pderiv (eOpt col) (Option.elim' (MvPolynomial.rename Sum.inl p₁) F row))
  have hφ_inl : ∀ p : MvPolynomial (Fin (n₁ + 1)) A, φ (MvPolynomial.rename Sum.inl p) = aeval val₁ p := by
    intro p; simp [φ, aeval_rename, Function.comp_def]
  have he0 : eOpt.symm (Sum.inl 0) = none :=
    eOpt.symm_apply_eq.mpr (by simp [eOpt, optionSumEquiv]; rfl)
  have heS : ∀ r : Fin n₁, eOpt.symm (Sum.inl r.succ) = some (eF.symm (Sum.inl r)) := fun r =>
    eOpt.symm_apply_eq.mpr (by simp [eOpt, optionSumEquiv]; rfl)
  have heR : ∀ k : Fin (n₂ + 1), eOpt.symm (Sum.inr k) = some (eF.symm (Sum.inr k)) := fun k =>
    eOpt.symm_apply_eq.mpr (by simp [eOpt, optionSumEquiv]; rfl)
  change JF.det = _
  rw [← Matrix.det_submatrix_equiv_self eOpt.symm JF]
  have hblk : JF.submatrix eOpt.symm eOpt.symm =
      Matrix.fromBlocks
        ((aeval val₁).toRingHom.mapMatrix (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p₁ rel₁ i)))
        (0 : Matrix (Fin (n₁ + 1)) (Fin (n₂ + 1)) B)
        (Matrix.of fun k j => φ (pderiv (Sum.inl j) (X (Sum.inr k) - MvPolynomial.rename Sum.inl (h k))))
        (1 : Matrix (Fin (n₂ + 1)) (Fin (n₂ + 1)) B) := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, RingHom.mapMatrix_apply,
          Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.of_apply, JF,
          Equiv.apply_symm_apply]
        refine Fin.cases ?_ ?_ i
        · rw [he0, Option.elim'_none, Fin.cons_zero, pderiv_rename_inl_inl, hφ_inl]
        · intro r
          rw [heS r, Option.elim'_some, Fin.cons_succ]
          simp only [F, Equiv.apply_symm_apply, Sum.elim_inl]
          rw [pderiv_rename_inl_inl, hφ_inl]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          JF, Matrix.of_apply, Equiv.apply_symm_apply]
        refine Fin.cases ?_ ?_ i
        · rw [he0, Option.elim'_none, pderiv_rename_inl_inr, map_zero]
        · intro r
          rw [heS r, Option.elim'_some]
          simp only [F, Equiv.apply_symm_apply, Sum.elim_inl]
          rw [pderiv_rename_inl_inr, map_zero]
    | inr k =>
      cases col with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
          JF, Equiv.apply_symm_apply, heR k, Option.elim'_some, F, Sum.elim_inr]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          JF, Matrix.of_apply, Equiv.apply_symm_apply, heR k, Option.elim'_some, F, Sum.elim_inr,
          map_sub]
        rw [pderiv_rename_inl_inr, map_zero, sub_zero]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : (Sum.inr k : ι) ≠ Sum.inr j := fun h => hkj (Sum.inr.inj h)
          rw [pderiv_X_of_ne hne, map_zero, ite_eq_right hkj]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, ← RingHom.map_det]
  exact (hd₁ p₁).symm

lemma jacMat_det_zero_of_mem_ker
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type} {N : ℕ} (e : Option (Fin N) ≃ ι)
    (φ : MvPolynomial ι A →ₐ[A] B)
    (F : Fin N → MvPolynomial ι A)
    (hF_ker : Ideal.span (Set.range F) = RingHom.ker φ)
    (r : MvPolynomial ι A) (hr : r ∈ RingHom.ker φ) :
    (Matrix.of fun row col : Option (Fin N) =>
      φ (pderiv (e col) (Option.elim' r F row))).det = 0 := by
  let J : Matrix (Option (Fin N)) (Option (Fin N)) B :=
    Matrix.of fun row col => φ (pderiv (e col) (Option.elim' r F row))
  have hF_zero : ∀ a : Fin N, φ (F a) = 0 := fun a => by
    have : F a ∈ RingHom.ker φ := by rw [← hF_ker]; exact Ideal.subset_span ⟨a, rfl⟩
    exact this
  rw [← hF_ker, Ideal.mem_span_range_iff_exists_fun] at hr
  obtain ⟨c, hc⟩ := hr
  have hrow0 : J none = ∑ a : Fin N, φ (c a) • J (some a) := by
    have hr_eq : r = ∑ a : Fin N, c a * F a := by
      simpa [smul_eq_mul] using hc.symm
    ext col
    simp only [J, Matrix.of_apply, Option.elim'_none, Option.elim'_some, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hr_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      hF_zero a, zero_mul, add_zero]
  let c' : Option (Fin N) → B := Option.elim' 0 (fun a => φ (c a))
  have hupd : J = J.updateRow none (∑ k : Option (Fin N), c' k • J k) := by
    ext row col
    cases row with
    | none =>
      simp only [Matrix.updateRow_self, Finset.sum_apply, Fintype.sum_option, Pi.smul_apply,
        c', Option.elim'_none, Option.elim'_some, zero_smul, zero_add]
      simpa using congrFun hrow0 col
    | some a => simp
  change J.det = 0
  rw [hupd, Matrix.det_updateRow_sum]
  simp [c']

lemma jacMat_det_sub
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type} {N : ℕ} (e : Option (Fin N) ≃ ι)
    (φ : MvPolynomial ι A →ₐ[A] B)
    (F : Fin N → MvPolynomial ι A)
    (r₁ r₂ : MvPolynomial ι A) :
    let J (r : MvPolynomial ι A) : Matrix (Option (Fin N)) (Option (Fin N)) B :=
      Matrix.of fun row col => φ (pderiv (e col) (Option.elim' r F row))
    (J (r₁ - r₂)).det = (J r₁).det - (J r₂).det := by
  intro J
  have hrow : J (r₁ - r₂) = (J r₁).updateRow none ((J r₁) none + (-1 : B) • (J r₂) none) := by
    ext row col
    cases row with
    | none => simp [J, sub_eq_add_neg]
    | some a => simp [J]
  have hupd1 : (J r₁).updateRow none ((J r₁) none) = J r₁ := by
    ext row col; cases row <;> simp
  have hupd2 : (J r₁).updateRow none ((J r₂) none) = J r₂ := by
    ext row col; cases row <;> simp [J]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hupd1, hupd2]
  ring

/-- Given two finite presentations of the same `A`-algebra `B` (injecting into a field `K`)
and their Jacobian derivations `d₁, d₂` with `d₁ ≠ 0`, there is a unit `u : Bˣ` with `d₁ = u • d₂`. -/
lemma exists_unit_of_two_presentations
    {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B]
    (ρ : B →+* K) (hρ : Function.Injective ρ)
    {n₁ n₂ : ℕ}
    (val₁ : Fin (n₁ + 1) → B) (rel₁ : Fin n₁ → MvPolynomial (Fin (n₁ + 1)) A)
    (hsurj₁ : Function.Surjective (aeval val₁ : MvPolynomial (Fin (n₁ + 1)) A →ₐ[A] B))
    (hker₁ : Ideal.span (Set.range rel₁) = RingHom.ker (aeval val₁ : MvPolynomial (Fin (n₁ + 1)) A →ₐ[A] B))
    (d₁ : Derivation A B B) (hd₁ : ∀ p, d₁ (aeval val₁ p) = aeval val₁ (jacPoly rel₁ p))
    (val₂ : Fin (n₂ + 1) → B) (rel₂ : Fin n₂ → MvPolynomial (Fin (n₂ + 1)) A)
    (hsurj₂ : Function.Surjective (aeval val₂ : MvPolynomial (Fin (n₂ + 1)) A →ₐ[A] B))
    (hker₂ : Ideal.span (Set.range rel₂) = RingHom.ker (aeval val₂ : MvPolynomial (Fin (n₂ + 1)) A →ₐ[A] B))
    (d₂ : Derivation A B B) (hd₂ : ∀ p, d₂ (aeval val₂ p) = aeval val₂ (jacPoly rel₂ p))
    (hb₀ : ∃ b₀ : B, d₁ b₀ ≠ 0) :
    ∃ u : Bˣ, ∀ b : B, d₁ b = u.1 * d₂ b := by
  let ι := Fin (n₁ + 1) ⊕ Fin (n₂ + 1)
  let ι' := Fin (n₂ + 1) ⊕ Fin (n₁ + 1)
  let φ : MvPolynomial ι A →ₐ[A] B := aeval (Sum.elim val₁ val₂)
  let φ' : MvPolynomial ι' A →ₐ[A] B := aeval (Sum.elim val₂ val₁)
  choose h hh using fun j : Fin (n₂ + 1) => hsurj₁ (val₂ j)
  choose k hk using fun i : Fin (n₁ + 1) => hsurj₂ (val₁ i)
  let N := n₁ + (n₂ + 1)
  have hN_eq : n₂ + (n₁ + 1) = N := by omega
  let eF : Fin N ≃ Fin n₁ ⊕ Fin (n₂ + 1) := finSumFinEquiv.symm
  let eG : Fin N ≃ Fin n₂ ⊕ Fin (n₁ + 1) := (finCongr hN_eq.symm).trans finSumFinEquiv.symm
  let F : Fin N → MvPolynomial ι A := fun a =>
    Sum.elim (fun r => MvPolynomial.rename Sum.inl (rel₁ r))
      (fun j => X (Sum.inr j) - MvPolynomial.rename Sum.inl (h j)) (eF a)
  let G' : Fin N → MvPolynomial ι' A := fun a =>
    Sum.elim (fun r => MvPolynomial.rename Sum.inl (rel₂ r))
      (fun i => X (Sum.inr i) - MvPolynomial.rename Sum.inl (k i)) (eG a)
  let swapE : ι' ≃ ι := Equiv.sumComm (Fin (n₂ + 1)) (Fin (n₁ + 1))
  let G : Fin N → MvPolynomial ι A := fun a => MvPolynomial.rename swapE (G' a)
  have hF_ker : Ideal.span (Set.range F) = RingHom.ker φ :=
    common_poly_ker_inl val₁ rel₁ hker₁ val₂ h hh eF
  have hG'_ker : Ideal.span (Set.range G') = RingHom.ker φ' :=
    common_poly_ker_inl val₂ rel₂ hker₂ val₁ k hk eG
  have hφ_swap : ∀ q : MvPolynomial ι' A, φ (MvPolynomial.rename swapE q) = φ' q := by
    intro q
    have heq : Sum.elim val₁ val₂ ∘ swapE = Sum.elim val₂ val₁ := by
      funext x; cases x <;> rfl
    simp only [φ, φ', aeval_rename, heq]
  have hG_ker : Ideal.span (Set.range G) = RingHom.ker φ := by
    have hmap : Ideal.map (MvPolynomial.rename swapE).toRingHom (Ideal.span (Set.range G')) =
        Ideal.span (Set.range G) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← hmap, hG'_ker]
    ext p
    constructor
    · intro hp
      have hle : Ideal.map (MvPolynomial.rename swapE).toRingHom (RingHom.ker φ') ≤ RingHom.ker φ := by
        rw [Ideal.map_le_iff_le_comap]
        intro q hq
        change φ (MvPolynomial.rename swapE q) = 0
        rw [hφ_swap]; exact hq
      exact hle hp
    · intro hp
      let q := MvPolynomial.rename swapE.symm p
      have hqp : MvPolynomial.rename swapE q = p := by
        dsimp only [q]
        rw [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id]
        rfl
      have hqker : q ∈ RingHom.ker φ' := by
        change φ' q = 0
        rw [← hφ_swap, hqp]; exact hp
      rw [← hqp]
      exact Ideal.mem_map_of_mem (MvPolynomial.rename swapE).toRingHom hqker
  have hex_mat : ∀ (P Q : Fin N → MvPolynomial ι A),
      (∀ a, P a ∈ Ideal.span (Set.range Q)) →
      ∃ M : Matrix (Fin N) (Fin N) (MvPolynomial ι A), ∀ a, P a = ∑ b, M a b * Q b := by
    intro P Q hPQ
    have hrow : ∀ a, ∃ row : Fin N → MvPolynomial ι A, P a = ∑ b, row b * Q b := by
      intro a
      have hpa := hPQ a
      rw [Ideal.mem_span_range_iff_exists_fun] at hpa
      obtain ⟨c, hc⟩ := hpa
      exact ⟨c, hc.symm⟩
    choose M hM using hrow
    exact ⟨M, hM⟩
  obtain ⟨M, hM⟩ := hex_mat F G (fun a => by rw [hG_ker, ← hF_ker]; exact Ideal.subset_span ⟨a, rfl⟩)
  obtain ⟨L, hL⟩ := hex_mat G F (fun a => by rw [hF_ker, ← hG_ker]; exact Ideal.subset_span ⟨a, rfl⟩)
  let eOpt₁ : Option (Fin N) ≃ ι :=
    (Equiv.optionCongr eF).trans
      ((optionSumEquiv (Fin n₁) (Fin (n₂ + 1))).trans
        (Equiv.sumCongr (finSuccEquiv n₁).symm (Equiv.refl _)))
  let eOpt₂ : Option (Fin N) ≃ ι' :=
    (Equiv.optionCongr eG).trans
      ((optionSumEquiv (Fin n₂) (Fin (n₁ + 1))).trans
        (Equiv.sumCongr (finSuccEquiv n₂).symm (Equiv.refl _)))
  let JF (r : MvPolynomial ι A) : Matrix (Option (Fin N)) (Option (Fin N)) B :=
    Matrix.of fun row col => φ (pderiv (eOpt₁ col) (Option.elim' r F row))
  let JG (r : MvPolynomial ι A) : Matrix (Option (Fin N)) (Option (Fin N)) B :=
    Matrix.of fun row col => φ (pderiv (eOpt₁ col) (Option.elim' r G row))
  let liftMat (T : Matrix (Fin N) (Fin N) B) : Matrix (Option (Fin N)) (Option (Fin N)) B :=
    Matrix.of fun row col =>
      match row, col with
      | none, none => 1
      | none, some _ => 0
      | some _, none => 0
      | some a, some b => T a b
  have hdet_liftMat : ∀ T : Matrix (Fin N) (Fin N) B, (liftMat T).det = T.det := by
    intro T
    let e : Option (Fin N) ≃ Fin N ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (Fin N)
    rw [← Matrix.det_submatrix_equiv_self e.symm (liftMat T)]
    have hblk : (liftMat T).submatrix e.symm e.symm =
        Matrix.fromBlocks T (0 : Matrix (Fin N) PUnit.{1} B) (0 : Matrix PUnit.{1} (Fin N) B) (1 : Matrix PUnit.{1} PUnit.{1} B) := by
      ext row col
      cases row <;> cases col <;> simp [e, liftMat, Matrix.fromBlocks]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hG_zero : ∀ b : Fin N, φ (G b) = 0 := fun b => by
    have : G b ∈ RingHom.ker φ := by rw [← hG_ker]; exact Ideal.subset_span ⟨b, rfl⟩
    exact this
  have hF_zero : ∀ b : Fin N, φ (F b) = 0 := fun b => by
    have : F b ∈ RingHom.ker φ := by rw [← hF_ker]; exact Ideal.subset_span ⟨b, rfl⟩
    exact this
  have hJF_eq : ∀ r, JF r = liftMat (M.map φ) * JG r := by
    intro r
    ext row col
    cases row with
    | none =>
      simp only [JF, JG, liftMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_option,
        one_mul, zero_mul, Finset.sum_const_zero, add_zero, Option.elim'_none]
    | some a =>
      simp only [JF, JG, liftMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_option,
        zero_mul, zero_add, Matrix.map_apply, Option.elim'_some]
      rw [hM a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hG_zero b,
        zero_mul, add_zero]
  have hJG_eq : ∀ r, JG r = liftMat (L.map φ) * JF r := by
    intro r
    ext row col
    cases row with
    | none =>
      simp only [JF, JG, liftMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_option,
        one_mul, zero_mul, Finset.sum_const_zero, add_zero, Option.elim'_none]
    | some a =>
      simp only [JF, JG, liftMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_option,
        zero_mul, zero_add, Matrix.map_apply, Option.elim'_some]
      rw [hL a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hF_zero b,
        zero_mul, add_zero]
  have hφ_inl : ∀ p : MvPolynomial (Fin (n₁ + 1)) A, φ (MvPolynomial.rename Sum.inl p) = aeval val₁ p := by
    intro p; simp [φ, aeval_rename, Function.comp_def]
  have hJF_eq_d₁ : ∀ r : MvPolynomial ι A, (JF r).det = d₁ (φ r) := by
    intro r
    obtain ⟨p₁, hp₁⟩ := hsurj₁ (φ r)
    have hdiff : r - MvPolynomial.rename Sum.inl p₁ ∈ RingHom.ker φ := by
      change φ (r - MvPolynomial.rename Sum.inl p₁) = 0
      rw [map_sub, hφ_inl, hp₁, sub_self]
    have hzero := jacMat_det_zero_of_mem_ker eOpt₁ φ F hF_ker _ hdiff
    rw [jacMat_det_sub eOpt₁ φ F r (MvPolynomial.rename Sum.inl p₁), sub_eq_zero] at hzero
    rw [hzero, common_poly_det_inl val₁ rel₁ d₁ hd₁ val₂ h eF p₁, hp₁]
  let τ : Equiv.Perm (Option (Fin N)) := eOpt₁.trans (swapE.symm.trans eOpt₂.symm)
  let ε : B := (Equiv.Perm.sign τ : ℤ)
  have hε_sq : ε * ε = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
    · simp [ε, h1]
    · simp [ε, h1]
  have hJG_eq_d₂ : ∀ r : MvPolynomial ι A, (JG r).det = ε * d₂ (φ r) := by
    intro r
    let q := MvPolynomial.rename swapE.symm r
    have hqr : MvPolynomial.rename swapE q = r := by
      dsimp only [q]
      rw [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id]
      rfl
    obtain ⟨p₂, hp₂⟩ := hsurj₂ (φ' q)
    let JG' (s : MvPolynomial ι' A) : Matrix (Option (Fin N)) (Option (Fin N)) B :=
      Matrix.of fun row col => φ' (pderiv (eOpt₂ col) (Option.elim' s G' row))
    have hpderiv_swap : ∀ (x : ι') (s : MvPolynomial ι' A),
        pderiv (swapE x) (MvPolynomial.rename swapE s) = MvPolynomial.rename swapE (pderiv x s) := by
      intro x s
      induction s using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a y ha =>
        simp only [map_mul, rename_X, Derivation.leibniz, ha, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hne : swapE y ≠ swapE x := fun h => hxy (swapE.injective h).symm
          simp [pderiv_X_of_ne hne, pderiv_X_of_ne (Ne.symm hxy)]
    have hperm : JG r = (JG' q).submatrix id τ := by
      ext row col
      simp only [JG, JG', Matrix.submatrix_apply, id_eq, Matrix.of_apply, τ, Equiv.trans_apply,
        Equiv.apply_symm_apply]
      have hcol : eOpt₁ col = swapE (swapE.symm (eOpt₁ col)) := (swapE.apply_symm_apply _).symm
      cases row with
      | none =>
        simp only [Option.elim'_none]
        conv_lhs => rw [hcol, ← hqr]
        rw [hpderiv_swap, hφ_swap]
      | some a =>
        simp only [Option.elim'_some, G]
        conv_lhs => rw [hcol]
        rw [hpderiv_swap, hφ_swap]
    have hdet_perm : (JG r).det = ε * (JG' q).det := by
      rw [hperm, Matrix.det_permute']
    rw [hdet_perm, ← hqr, hφ_swap]
    congr 1
    have hdiff : q - MvPolynomial.rename Sum.inl p₂ ∈ RingHom.ker φ' := by
      change φ' (q - MvPolynomial.rename Sum.inl p₂) = 0
      rw [map_sub]
      have hφ'_inl : φ' (MvPolynomial.rename Sum.inl p₂) = aeval val₂ p₂ := by
        simp [φ', aeval_rename, Function.comp_def]
      rw [hφ'_inl, hp₂, sub_self]
    have hzero := jacMat_det_zero_of_mem_ker eOpt₂ φ' G' hG'_ker _ hdiff
    rw [jacMat_det_sub eOpt₂ φ' G' q (MvPolynomial.rename Sum.inl p₂), sub_eq_zero] at hzero
    rw [hzero, common_poly_det_inl val₂ rel₂ d₂ hd₂ val₁ k eG p₂, hp₂]
  let uVal : B := (M.map φ).det * ε
  let vVal : B := (L.map φ).det * ε
  have hd₁_eq : ∀ b : B, d₁ b = uVal * d₂ b := by
    intro b
    obtain ⟨p₁, hp₁⟩ := hsurj₁ b
    have hr : φ (MvPolynomial.rename Sum.inl p₁) = b := by rw [hφ_inl, hp₁]
    have hdet := congrArg Matrix.det (hJF_eq (MvPolynomial.rename Sum.inl p₁))
    rw [Matrix.det_mul, hdet_liftMat, hJF_eq_d₁, hJG_eq_d₂, hr] at hdet
    dsimp only [uVal]
    rw [hdet]; ring
  have hd₂_eq : ∀ b : B, d₂ b = vVal * d₁ b := by
    intro b
    obtain ⟨p₁, hp₁⟩ := hsurj₁ b
    have hr : φ (MvPolynomial.rename Sum.inl p₁) = b := by rw [hφ_inl, hp₁]
    have hdet := congrArg Matrix.det (hJG_eq (MvPolynomial.rename Sum.inl p₁))
    rw [Matrix.det_mul, hdet_liftMat, hJF_eq_d₁, hJG_eq_d₂, hr] at hdet
    have hmulε := congrArg (fun x => ε * x) hdet
    dsimp only [vVal]
    calc d₂ b = (ε * ε) * d₂ b := by rw [hε_sq, one_mul]
      _ = ε * (ε * d₂ b) := by ring
      _ = ε * ((L.map φ).det * d₁ b) := hmulε
      _ = ((L.map φ).det * ε) * d₁ b := by ring
  obtain ⟨b₀, hb₀⟩ := hb₀
  have huv : uVal * vVal = 1 := by
    have h1 : d₁ b₀ = (uVal * vVal) * d₁ b₀ := by
      calc d₁ b₀ = uVal * d₂ b₀ := hd₁_eq b₀
        _ = uVal * (vVal * d₁ b₀) := by rw [hd₂_eq b₀]
        _ = (uVal * vVal) * d₁ b₀ := by ring
    have hρ1 : ρ (d₁ b₀) = ρ (uVal * vVal) * ρ (d₁ b₀) := by
      have := congrArg ρ h1; simpa [map_mul] using this
    have hρne : ρ (d₁ b₀) ≠ 0 := fun h => hb₀ (hρ (h.trans (map_zero ρ).symm))
    have hρuv : ρ (uVal * vVal) = 1 := mul_right_cancel₀ hρne (by simpa using hρ1.symm)
    exact hρ (hρuv.trans (map_one ρ).symm)
  exact ⟨⟨uVal, vVal, huv, by rw [mul_comm]; exact huv⟩, hd₁_eq⟩

end ComparePresentations

/-! ### Block 4: Transition unit on intersections, `pw m ϑ ≠ 0`, and sheaf gluing -/

section TransitionAndGluing

lemma res_comp_map_eq
    {C X : Scheme.{0}} [IsIntegral C] (i : C ⟶ X)
    {W U : X.Opens} (hWU : W ≤ U)
    (hW : genericPoint C ∈ i ⁻¹ᵁ W) (hU : genericPoint C ∈ i ⁻¹ᵁ U)
    (a : Γ(X, U)) :
    (i.app W ≫ C.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hW).hom
      (X.presheaf.map (homOfLE hWU).op a) =
      (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hU).hom a := by
  have hnat : X.presheaf.map (homOfLE hWU).op ≫ i.app W =
      i.app U ≫ C.presheaf.map (homOfLE (show i ⁻¹ᵁ W ≤ i ⁻¹ᵁ U from fun _ hx => hWU hx)).op :=
    i.c.naturality (homOfLE hWU).op
  have hgerm : C.presheaf.map (homOfLE (show i ⁻¹ᵁ W ≤ i ⁻¹ᵁ U from fun _ hx => hWU hx)).op ≫
      C.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hW =
      C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hU :=
    C.presheaf.germ_res (homOfLE _) (genericPoint C) hW
  have hchain : X.presheaf.map (homOfLE hWU).op ≫
      (i.app W ≫ C.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hW) =
      i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hU := by
    rw [← Category.assoc, hnat, Category.assoc, hgerm]
  exact congrArg (fun φ => φ.hom a) hchain

lemma tprod_smul_pow
    {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (m : ℕ) (c : K) (ϑ : M) :
    PiTensorProduct.tprod K (fun _ : Fin m => c • ϑ) =
      c ^ m • PiTensorProduct.tprod K (fun _ : Fin m => ϑ) := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => M)).map_smul_univ
    (fun _ : Fin m => c) (fun _ : Fin m => ϑ)
  simpa [Finset.prod_const] using h

lemma tprod_ne_zero
    {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (m : ℕ) {ϑ : M} (hϑ : ϑ ≠ 0) :
    PiTensorProduct.tprod K (fun _ : Fin m => ϑ) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hϑ
  let ml := (MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap (fun _ => φ)
  let Ψ : (⨂[K]^m M) →ₗ[K] K := PiTensorProduct.lift ml
  intro hzero
  have hval : Ψ (PiTensorProduct.tprod K (fun _ : Fin m => ϑ)) = (φ ϑ) ^ m := by
    simp [Ψ, ml]
  rw [hzero, map_zero] at hval
  exact pow_ne_zero m hφ hval.symm

lemma generator_ne_zero
    {E : Type} [Field E] [NumberField E]
    (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    [Flat f]
    (U : X.Opens)
    (hU_gen : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
              genericPoint C ∈ i ⁻¹ᵁ U)
    (V : (Spec (.of (NumberField.RingOfIntegers E))).Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (δ : Γ(X, U) → Γ(X, U))
    (ϑ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
         letI : Algebra E C.functionField :=
           (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
         Ω[C.functionField⁄E])
    (hϑ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          letI : Algebra E C.functionField :=
            (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
          ∀ a : Γ(X, U),
            D E C.functionField ((i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hU_gen).hom a) =
              (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hU_gen).hom (δ a) • ϑ) :
    ϑ ≠ 0 := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  intro hzero
  have hUne : U ≠ ⊥ := by
    intro hbot
    have : i (genericPoint C) ∈ (⊥ : X.Opens) := hbot ▸ hU_gen
    exact this
  let R := NumberField.RingOfIntegers E
  obtain ⟨hVtop, hAff_iU, _, _, eAlg, heAlg_inr⟩ :=
    pullback_affine_pushout_data (E := E) (R := R) t f i sq U V hUV hU hV hUne
  let A := Γ(Spec (.of R), V)
  let B := Γ(X, U)
  let : Algebra A B := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra A E :=
    (((baseMap R E).appLE V ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
  let : Algebra E Γ(C, i ⁻¹ᵁ U) :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom).toAlgebra
  let gU : Γ(C, i ⁻¹ᵁ U) →+* C.functionField :=
    (C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hU_gen).hom
  have hD_B : ∀ b : B, D E C.functionField (gU (i.app U b)) = 0 := by
    intro b
    have := hϑ b
    rw [hzero, smul_zero] at this
    exact this
  have hD_CU : ∀ s : Γ(C, i ⁻¹ᵁ U), D E C.functionField (gU s) = 0 := by
    intro s
    have hs : s = eAlg (eAlg.symm s) := (eAlg.apply_symm_apply s).symm
    rw [hs]
    refine TensorProduct.inductionOn (motive := fun x => D E C.functionField (gU (eAlg x)) = 0)
      (eAlg.symm s) ?_ ?_
    · intro e b
      have htmul : e ⊗ₜ[A] b = e • (1 ⊗ₜ[A] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [htmul, map_smul, Algebra.smul_def, map_mul, Derivation.leibniz, heAlg_inr b, hD_B b,
        smul_zero, zero_add]
      have hgE : gU (algebraMap E Γ(C, i ⁻¹ᵁ U) e) = algebraMap E C.functionField e :=
        germ_comp_tAppLE_eq t i U hU_gen e
      rw [hgE, Derivation.map_algebraMap, smul_zero]
    · intro x y hx hy
      rw [map_add, map_add, map_add, hx, hy, add_zero]
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨genericPoint C, hU_gen⟩⟩
  have hfrac : IsFractionRing Γ(C, i ⁻¹ᵁ U) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen (X := C) (i ⁻¹ᵁ U) hAff_iU
  have hD_all : ∀ z : C.functionField, D E C.functionField z = 0 := by
    intro z
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors Γ(C, i ⁻¹ᵁ U)) z
    have hmul : z * gU s = gU a := hz
    have hleib := congrArg (D E C.functionField) hmul
    rw [Derivation.leibniz, hD_CU a, hD_CU s, smul_zero, zero_add] at hleib
    have hs_ne : gU s ≠ 0 := by
      have hinj : Function.Injective gU := germ_injective_of_isIntegral C (genericPoint C) hU_gen
      intro h0
      exact nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero gU).symm))
    exact (smul_eq_zero.mp hleib).resolve_left hs_ne
  have hsub_dual : Subsingleton (Module.Dual C.functionField Ω[C.functionField⁄E]) := by
    refine ⟨fun φ₁ φ₂ => ?_⟩
    apply (KaehlerDifferential.linearMapEquivDerivation E C.functionField).injective
    ext z
    change φ₁ (D E C.functionField z) = φ₂ (D E C.functionField z)
    rw [hD_all z, map_zero, map_zero]
  have : Subsingleton Ω[C.functionField⁄E] :=
    (Module.subsingleton_dual_iff C.functionField).mp hsub_dual
  have : Nontrivial Ω[C.functionField⁄E] :=
    nontrivial_kaehlerDifferential_of_smoothOfRelativeDimension_one t
  exact false_of_nontrivial_of_subsingleton Ω[C.functionField⁄E]

lemma deriv_localize_formula
    {E K B₀ B : Type} [Field E] [Field K] [Algebra E K]
    [CommRing B₀] [CommRing B] [Algebra B₀ B]
    (g : B₀) [IsLocalization.Away g B]
    (ρ₀ : B₀ →+* K) (ρ : B →+* K)
    (hcompat : ∀ b₀ : B₀, ρ (algebraMap B₀ B b₀) = ρ₀ b₀)
    (d₀ : B₀ → B₀) (d : Derivation ℤ B B)
    (hd_compat : ∀ b₀ : B₀, d (algebraMap B₀ B b₀) = algebraMap B₀ B g * algebraMap B₀ B (d₀ b₀))
    (ϑ : Ω[K⁄E])
    (hϑ : ∀ b₀ : B₀, D E K (ρ₀ b₀) = ρ₀ (d₀ b₀) • ϑ) :
    ∀ b : B, D E K (ρ b) = ρ (d b) • ((ρ (algebraMap B₀ B g))⁻¹ • ϑ) := by
  have hg_ne : ρ (algebraMap B₀ B g) ≠ 0 := by
    obtain ⟨ug, hug⟩ := IsLocalization.Away.algebraMap_isUnit (S := B) g
    intro h0
    have : ρ 1 = 0 := by
      calc ρ 1 = ρ (ug.val * ug.inv) := by rw [ug.val_inv]
        _ = ρ (algebraMap B₀ B g) * ρ ug.inv := by rw [map_mul, hug]
        _ = 0 := by rw [h0, zero_mul]
    rw [map_one] at this
    exact one_ne_zero this
  have hg₀_ne : ρ₀ g ≠ 0 := by rwa [← hcompat g]
  have hB₀ : ∀ b₀ : B₀,
      D E K (ρ (algebraMap B₀ B b₀)) =
        ρ (d (algebraMap B₀ B b₀)) • ((ρ (algebraMap B₀ B g))⁻¹ • ϑ) := by
    intro b₀
    rw [hcompat b₀, hϑ b₀, hd_compat b₀, map_mul, hcompat, hcompat, smul_smul,
      mul_comm (ρ₀ g), mul_assoc, mul_inv_cancel₀ hg₀_ne, mul_one]
  intro b
  obtain ⟨⟨b₀, ⟨_, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) b
  have hmul : b * algebraMap B₀ B (g ^ k) = algebraMap B₀ B b₀ := hb
  have h1 := congrArg (fun x => D E K (ρ x)) hmul
  rw [map_mul, Derivation.leibniz, hB₀ b₀, ← hmul, Derivation.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_smul] at h1
  have hgk_ne : ρ (algebraMap B₀ B (g ^ k)) ≠ 0 := by
    rw [map_pow, map_pow]; exact pow_ne_zero k hg_ne
  have hterm : (ρ b * ρ (d (algebraMap B₀ B (g ^ k)))) • ((ρ (algebraMap B₀ B g))⁻¹ • ϑ) =
      ρ b • D E K (ρ (algebraMap B₀ B (g ^ k))) := by
    rw [hB₀ (g ^ k), mul_smul]
  rw [hterm] at h1
  have h2 : ρ (algebraMap B₀ B (g ^ k)) • D E K (ρ b) =
      ρ (algebraMap B₀ B (g ^ k)) • (ρ (d b) • ((ρ (algebraMap B₀ B g))⁻¹ • ϑ)) := by
    have h1' : ρ b • D E K (ρ (algebraMap B₀ B (g ^ k))) +
        ρ (algebraMap B₀ B (g ^ k)) • D E K (ρ b) =
        ρ b • D E K (ρ (algebraMap B₀ B (g ^ k))) +
        ρ (algebraMap B₀ B (g ^ k)) • (ρ (d b) • ((ρ (algebraMap B₀ B g))⁻¹ • ϑ)) := by
      simpa [mul_smul] using h1
    exact add_left_cancel h1'
  exact smul_right_injective (Ω[K⁄E]) hgk_ne h2

/-- On the intersection of two charts containing `y`, there exists an open neighborhood
`W ≤ U₁ ⊓ U₂` of `y` and a unit `w ∈ Γ(X, W)ˣ` relating the two local generators `ϑ₂ = res_W(w) • ϑ₁`. -/
lemma exists_transition_unit
    {E : Type} [Field E] [NumberField E]
    (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    [Flat f]
    (U₁ U₂ : X.Opens) (y : X) (hy : y ∈ U₁ ⊓ U₂)
    (h₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ U₁)
    (h₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ U₂)
    (V₁ V₂ : (Spec (.of (NumberField.RingOfIntegers E))).Opens)
    (hUV₁ : U₁ ≤ f ⁻¹ᵁ V₁) (hUV₂ : U₂ ≤ f ⁻¹ᵁ V₂)
    (hU₁ : IsAffineOpen U₁) (hV₁ : IsAffineOpen V₁)
    (hU₂ : IsAffineOpen U₂) (hV₂ : IsAffineOpen V₂)
    (d₁ : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
          Derivation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₁) Γ(X, U₁) Γ(X, U₁))
    (n₁ : ℕ)
    (P₁ : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
          Algebra.Presentation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₁) Γ(X, U₁) (Fin (n₁ + 1)) (Fin n₁))
    (hd₁_jac : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
               ∀ p, d₁ (aeval P₁.val p) = aeval P₁.val (jacPoly P₁.relation p))
    (hnodal₁ : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
               Algebra.FormallyUnramified Γ(Spec (.of (NumberField.RingOfIntegers E)), V₁)
                 (Γ(X, U₁) ⧸ Ideal.span (Set.range d₁)))
    (d₂ : letI := (f.appLE V₂ U₂ hUV₂).hom.toAlgebra
          Derivation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₂) Γ(X, U₂) Γ(X, U₂))
    (n₂ : ℕ)
    (P₂ : letI := (f.appLE V₂ U₂ hUV₂).hom.toAlgebra
          Algebra.Presentation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₂) Γ(X, U₂) (Fin (n₂ + 1)) (Fin n₂))
    (hd₂_jac : letI := (f.appLE V₂ U₂ hUV₂).hom.toAlgebra
               ∀ p, d₂ (aeval P₂.val p) = aeval P₂.val (jacPoly P₂.relation p))
    (ϑ₁ ϑ₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
             letI : Algebra E C.functionField :=
               (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
             Ω[C.functionField⁄E])
    (hϑ₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∀ a : Γ(X, U₁),
             D E C.functionField ((i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom a) =
               (i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom (d₁ a) • ϑ₁)
    (hϑ₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∀ a : Γ(X, U₂),
             D E C.functionField ((i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom a) =
               (i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom (d₂ a) • ϑ₂) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    ∃ (W : X.Opens) (_ : y ∈ W) (_ : W ≤ U₁ ⊓ U₂) (hW : genericPoint C ∈ i ⁻¹ᵁ W) (w : Γ(X, W)ˣ),
      ϑ₂ = (i.app W ≫ C.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hW).hom w.1 • ϑ₁ := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  let R := NumberField.RingOfIntegers E
  let T := Spec (.of R)
  -- Step 1: Common basic open V' ≤ V₁ ⊓ V₂ and W ≤ U₁ ⊓ U₂ ⊓ f ⁻¹ᵁ V'
  obtain ⟨r₁, r₂, hr_eq, hfy_V'⟩ :=
    exists_basicOpen_le_affine_inter hV₁ hV₂ (f y) ⟨hUV₁ hy.1, hUV₂ hy.2⟩
  let V' : T.Opens := T.basicOpen r₁
  have hV'_eq₁ : V' = T.basicOpen r₁ := rfl
  have hV'_eq₂ : V' = T.basicOpen r₂ := hr_eq
  have hV'_le₁ : V' ≤ V₁ := T.basicOpen_le r₁
  have hV'_le₂ : V' ≤ V₂ := hV'_eq₂ ▸ T.basicOpen_le r₂
  have hV'_aff : IsAffineOpen V' := hV₁.basicOpen r₁
  obtain ⟨g₁, g₂, hg_eq, hy_W₀⟩ := exists_basicOpen_le_affine_inter hU₁ hU₂ y hy
  let g₁' : Γ(X, U₁) := g₁ * (f.appLE V₁ U₁ hUV₁).hom r₁
  let g₂' : Γ(X, U₂) := g₂ * (f.appLE V₂ U₂ hUV₂).hom r₂
  have hW_eq₁ : X.basicOpen g₁' = X.basicOpen g₁ ⊓ f ⁻¹ᵁ V' := by
    rw [Scheme.basicOpen_mul]
    have h1 : X.basicOpen ((f.appLE V₁ U₁ hUV₁).hom r₁) = U₁ ⊓ f ⁻¹ᵁ V' := by
      rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res]
      dsimp only [V']
      rw [← Scheme.Hom.preimage_basicOpen, inf_comm]
    rw [h1, ← inf_assoc, inf_eq_left.mpr (X.basicOpen_le g₁)]
  have hW_eq₂ : X.basicOpen g₂' = X.basicOpen g₂ ⊓ f ⁻¹ᵁ V' := by
    rw [Scheme.basicOpen_mul]
    have h2 : X.basicOpen ((f.appLE V₂ U₂ hUV₂).hom r₂) = U₂ ⊓ f ⁻¹ᵁ V' := by
      rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res]
      rw [hV'_eq₂, ← Scheme.Hom.preimage_basicOpen, inf_comm]
    rw [h2, ← inf_assoc, inf_eq_left.mpr (X.basicOpen_le g₂)]
  let W : X.Opens := X.basicOpen g₁'
  have hW_eq_g₂ : W = X.basicOpen g₂' := by
    dsimp only [W]; rw [hW_eq₁, hg_eq, ← hW_eq₂]
  have hyW : y ∈ W := by
    change y ∈ X.basicOpen g₁'
    rw [hW_eq₁]
    exact ⟨hy_W₀, hfy_V'⟩
  have hW_le₁ : W ≤ U₁ := X.basicOpen_le g₁'
  have hW_le₂ : W ≤ U₂ := hW_eq_g₂ ▸ X.basicOpen_le g₂'
  have hW_le_inter : W ≤ U₁ ⊓ U₂ := le_inf hW_le₁ hW_le₂
  have hW_le_V' : W ≤ f ⁻¹ᵁ V' := by
    change X.basicOpen g₁' ≤ f ⁻¹ᵁ V'
    rw [hW_eq₁]; exact inf_le_right
  have hW_aff : IsAffineOpen W := hU₁.basicOpen g₁'
  have hWne : W ≠ ⊥ := fun hbot => by
    have : y ∈ (⊥ : X.Opens) := hbot ▸ hyW
    exact this
  -- Pullback injectivity on W
  obtain ⟨_, _, hinj_iW, hW_gen, _, _⟩ :=
    pullback_affine_pushout_data (E := E) (R := R) t f i sq W V' hW_le_V' hW_aff hV'_aff hWne
  let ρW : Γ(X, W) →+* C.functionField :=
    (i.app W ≫ C.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hW_gen).hom
  have hinj_ρW : Function.Injective ρW :=
    (germ_injective_of_isIntegral C (genericPoint C) hW_gen).comp hinj_iW
  -- Step 2: Localize presentations P₁, P₂ to A = Γ(T, V'), B = Γ(X, W)
  let A := Γ(T, V')
  let B := Γ(X, W)
  let : Algebra A B := (f.appLE V' W hW_le_V').hom.toAlgebra
  -- Chart 1 localization
  have hloc₁ : ∃ (val₁' : Fin (n₁ + 2) → B) (rel₁' : Fin (n₁ + 1) → MvPolynomial (Fin (n₁ + 2)) A)
      (d₁' : Derivation A B B),
      Function.Surjective (aeval val₁' : MvPolynomial (Fin (n₁ + 2)) A →ₐ[A] B) ∧
      Ideal.span (Set.range rel₁') = RingHom.ker (aeval val₁' : MvPolynomial (Fin (n₁ + 2)) A →ₐ[A] B) ∧
      (∀ p, d₁' (aeval val₁' p) = aeval val₁' (jacPoly rel₁' p)) ∧
      (∀ b₀ : Γ(X, U₁), d₁' (X.presheaf.map (homOfLE hW_le₁).op b₀) =
        X.presheaf.map (homOfLE hW_le₁).op g₁' * X.presheaf.map (homOfLE hW_le₁).op (d₁ b₀)) := by
    let : Algebra Γ(T, V₁) A := (T.presheaf.map (homOfLE hV'_le₁).op).hom.toAlgebra
    let : Algebra Γ(T, V₁) Γ(X, U₁) := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
    let : Algebra Γ(X, U₁) B := (X.presheaf.map (homOfLE hW_le₁).op).hom.toAlgebra
    let : Algebra Γ(T, V₁) B := (f.appLE V₁ W (hW_le₁.trans hUV₁)).hom.toAlgebra
    have : IsScalarTower Γ(T, V₁) A B := IsScalarTower.of_algebraMap_eq fun x => by
      change (f.appLE V₁ W (hW_le₁.trans hUV₁)).hom x =
        (T.presheaf.map (homOfLE hV'_le₁).op ≫ f.appLE V' W hW_le_V').hom x
      rw [Scheme.Hom.map_appLE]
    have : IsScalarTower Γ(T, V₁) Γ(X, U₁) B := IsScalarTower.of_algebraMap_eq fun x => by
      change (f.appLE V₁ W (hW_le₁.trans hUV₁)).hom x =
        (f.appLE V₁ U₁ hUV₁ ≫ X.presheaf.map (homOfLE hW_le₁).op).hom x
      rw [Scheme.Hom.appLE_map]
    have : IsLocalization.Away r₁ A := hV₁.isLocalization_of_eq_basicOpen r₁ (homOfLE hV'_le₁) hV'_eq₁
    have : IsLocalization.Away g₁' B := hU₁.isLocalization_of_eq_basicOpen g₁' (homOfLE hW_le₁) rfl
    exact localized_presentation_data r₁ g₁' P₁ d₁ hd₁_jac
  -- Chart 2 localization
  have hloc₂ : ∃ (val₂' : Fin (n₂ + 2) → B) (rel₂' : Fin (n₂ + 1) → MvPolynomial (Fin (n₂ + 2)) A)
      (d₂' : Derivation A B B),
      Function.Surjective (aeval val₂' : MvPolynomial (Fin (n₂ + 2)) A →ₐ[A] B) ∧
      Ideal.span (Set.range rel₂') = RingHom.ker (aeval val₂' : MvPolynomial (Fin (n₂ + 2)) A →ₐ[A] B) ∧
      (∀ p, d₂' (aeval val₂' p) = aeval val₂' (jacPoly rel₂' p)) ∧
      (∀ b₀ : Γ(X, U₂), d₂' (X.presheaf.map (homOfLE hW_le₂).op b₀) =
        X.presheaf.map (homOfLE hW_le₂).op g₂' * X.presheaf.map (homOfLE hW_le₂).op (d₂ b₀)) := by
    let : Algebra Γ(T, V₂) A := (T.presheaf.map (homOfLE hV'_le₂).op).hom.toAlgebra
    let : Algebra Γ(T, V₂) Γ(X, U₂) := (f.appLE V₂ U₂ hUV₂).hom.toAlgebra
    let : Algebra Γ(X, U₂) B := (X.presheaf.map (homOfLE hW_le₂).op).hom.toAlgebra
    let : Algebra Γ(T, V₂) B := (f.appLE V₂ W (hW_le₂.trans hUV₂)).hom.toAlgebra
    have : IsScalarTower Γ(T, V₂) A B := IsScalarTower.of_algebraMap_eq fun x => by
      change (f.appLE V₂ W (hW_le₂.trans hUV₂)).hom x =
        (T.presheaf.map (homOfLE hV'_le₂).op ≫ f.appLE V' W hW_le_V').hom x
      rw [Scheme.Hom.map_appLE]
    have : IsScalarTower Γ(T, V₂) Γ(X, U₂) B := IsScalarTower.of_algebraMap_eq fun x => by
      change (f.appLE V₂ W (hW_le₂.trans hUV₂)).hom x =
        (f.appLE V₂ U₂ hUV₂ ≫ X.presheaf.map (homOfLE hW_le₂).op).hom x
      rw [Scheme.Hom.appLE_map]
    have : IsLocalization.Away r₂ A := hV₂.isLocalization_of_eq_basicOpen r₂ (homOfLE hV'_le₂) hV'_eq₂
    have : IsLocalization.Away g₂' B := hU₂.isLocalization_of_eq_basicOpen g₂' (homOfLE hW_le₂) hW_eq_g₂
    exact localized_presentation_data r₂ g₂' P₂ d₂ hd₂_jac
  obtain ⟨val₁', rel₁', d₁', hsurj₁', hker₁', hd₁'_jac, hd₁'_compat⟩ := hloc₁
  obtain ⟨val₂', rel₂', d₂', hsurj₂', hker₂', hd₂'_jac, hd₂'_compat⟩ := hloc₂
  -- Units for g₁'|_W and g₂'|_W in B = Γ(X, W)
  have hg₁_unit : IsUnit (X.presheaf.map (homOfLE hW_le₁).op g₁') := by
    let : Algebra Γ(X, U₁) B := (X.presheaf.map (homOfLE hW_le₁).op).hom.toAlgebra
    have : IsLocalization.Away g₁' B := hU₁.isLocalization_of_eq_basicOpen g₁' (homOfLE hW_le₁) rfl
    exact IsLocalization.Away.algebraMap_isUnit (S := B) g₁'
  have hg₂_unit : IsUnit (X.presheaf.map (homOfLE hW_le₂).op g₂') := by
    let : Algebra Γ(X, U₂) B := (X.presheaf.map (homOfLE hW_le₂).op).hom.toAlgebra
    have : IsLocalization.Away g₂' B := hU₂.isLocalization_of_eq_basicOpen g₂' (homOfLE hW_le₂) hW_eq_g₂
    exact IsLocalization.Away.algebraMap_isUnit (S := B) g₂'
  obtain ⟨ug₁, hug₁⟩ := hg₁_unit
  obtain ⟨ug₂, hug₂⟩ := hg₂_unit
  -- Formula for D(ρW b) using d₁', d₂'
  have hD₁' : ∀ b : B, D E C.functionField (ρW b) = ρW (d₁' b) • ((ρW ug₁.1)⁻¹ • ϑ₁) := by
    let : Algebra Γ(X, U₁) B := (X.presheaf.map (homOfLE hW_le₁).op).hom.toAlgebra
    have : IsLocalization.Away g₁' B := hU₁.isLocalization_of_eq_basicOpen g₁' (homOfLE hW_le₁) rfl
    rw [hug₁]
    exact deriv_localize_formula g₁'
      (i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom ρW
      (fun b₀ => res_comp_map_eq i hW_le₁ hW_gen h₁ b₀)
      (fun a => d₁ a) (d₁'.restrictScalars ℤ) hd₁'_compat ϑ₁ hϑ₁
  have hD₂' : ∀ b : B, D E C.functionField (ρW b) = ρW (d₂' b) • ((ρW ug₂.1)⁻¹ • ϑ₂) := by
    let : Algebra Γ(X, U₂) B := (X.presheaf.map (homOfLE hW_le₂).op).hom.toAlgebra
    have : IsLocalization.Away g₂' B := hU₂.isLocalization_of_eq_basicOpen g₂' (homOfLE hW_le₂) hW_eq_g₂
    rw [hug₂]
    exact deriv_localize_formula g₂'
      (i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom ρW
      (fun b₀ => res_comp_map_eq i hW_le₂ hW_gen h₂ b₀)
      (fun a => d₂ a) (d₂'.restrictScalars ℤ) hd₂'_compat ϑ₂ hϑ₂
  -- Show `∃ b₀ : B, d₁' b₀ ≠ 0`
  have hb₀ : ∃ b₀ : B, d₁' b₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hD_zero : ∀ b : B, D E C.functionField (ρW b) = 0 := fun b => by
      rw [hD₁' b, hall b, map_zero, zero_smul]
    have hϑ₁_ne : ϑ₁ ≠ 0 :=
      generator_ne_zero C t X f i sq U₁ h₁ V₁ hUV₁ hU₁ hV₁ (fun a => d₁ a) ϑ₁ hϑ₁
    have hD_zero₁ : ∀ a : Γ(X, U₁),
        D E C.functionField ((i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom a) = 0 := by
      intro a
      rw [← res_comp_map_eq i hW_le₁ hW_gen h₁ a]
      exact hD_zero _
    have hd₁_zero : ∀ a : Γ(X, U₁),
        (i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom (d₁ a) = 0 := by
      intro a
      have h0 := hD_zero₁ a
      rw [hϑ₁ a] at h0
      exact (smul_eq_zero.mp h0).resolve_right hϑ₁_ne
    -- Contradiction with `exists_unique_local_generator` / `hnodal₁`
    have hU₁ne : U₁ ≠ ⊥ := fun hbot => by
      have : y ∈ (⊥ : X.Opens) := hbot ▸ hy.1
      exact this
    obtain ⟨h₁', hinj₁', _⟩ :=
      exists_unique_local_generator C t X f i sq U₁ (fun a => d₁ a) V₁ hUV₁ hU₁ hV₁ hU₁ne
        d₁ (fun _ => rfl) n₁ P₁ hd₁_jac hnodal₁
    have h1eq : h₁' = h₁ := rfl
    have hd₁_0 : ∀ a : Γ(X, U₁), d₁ a = 0 := fun a =>
      hinj₁' ((hd₁_zero a).trans (map_zero _).symm)
    have hspan : Ideal.span (Set.range d₁) = ⊥ := by
      rw [Ideal.span_eq_bot]; rintro _ ⟨a, rfl⟩; exact hd₁_0 a
    let : Algebra Γ(T, V₁) Γ(X, U₁) := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
    have hquot : Γ(X, U₁) ≃ₐ[Γ(T, V₁)] (Γ(X, U₁) ⧸ Ideal.span (Set.range d₁)) := by
      refine AlgEquiv.ofBijective (Ideal.Quotient.mkₐ Γ(T, V₁) (Ideal.span (Set.range d₁)))
        ⟨?_, Ideal.Quotient.mk_surjective⟩
      intro x y hxy
      have hsub : x - y ∈ Ideal.span (Set.range d₁) := Ideal.Quotient.eq.mp hxy
      rw [hspan, Ideal.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    have : Algebra.FormallyUnramified Γ(T, V₁) Γ(X, U₁) :=
      Algebra.FormallyUnramified.of_equiv hquot.symm
    obtain ⟨hV₁top, hAff_iU₁, _, _, eAlg₁, _⟩ :=
      pullback_affine_pushout_data (E := E) (R := R) t f i sq U₁ V₁ hUV₁ hU₁ hV₁ hU₁ne
    let : Algebra Γ(T, V₁) E :=
      (((baseMap R E).appLE V₁ ⊤ hV₁top ≫ (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
    let : Algebra E Γ(C, i ⁻¹ᵁ U₁) :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U₁) (by simp)).hom).toAlgebra
    have : Algebra.FormallyUnramified E (E ⊗[Γ(T, V₁)] Γ(X, U₁)) :=
      Algebra.FormallyUnramified.base_change E
    have : Algebra.FormallyUnramified E Γ(C, i ⁻¹ᵁ U₁) :=
      Algebra.FormallyUnramified.of_equiv eAlg₁
    have : Nonempty (i ⁻¹ᵁ U₁) := ⟨⟨genericPoint C, h₁⟩⟩
    have : IsFractionRing Γ(C, i ⁻¹ᵁ U₁) C.functionField :=
      functionField_isFractionRing_of_isAffineOpen (X := C) (i ⁻¹ᵁ U₁) hAff_iU₁
    have : IsScalarTower E Γ(C, i ⁻¹ᵁ U₁) C.functionField :=
      IsScalarTower.of_algebraMap_eq fun e => (germ_comp_tAppLE_eq t i U₁ h₁ e).symm
    have : Algebra.FormallyUnramified Γ(C, i ⁻¹ᵁ U₁) C.functionField :=
      Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors Γ(C, i ⁻¹ᵁ U₁))
    have : Algebra.FormallyUnramified E C.functionField :=
      Algebra.FormallyUnramified.comp E Γ(C, i ⁻¹ᵁ U₁) C.functionField
    have : Subsingleton Ω[C.functionField⁄E] := inferInstance
    have : Nontrivial Ω[C.functionField⁄E] :=
      nontrivial_kaehlerDifferential_of_smoothOfRelativeDimension_one t
    exact false_of_nontrivial_of_subsingleton Ω[C.functionField⁄E]
  -- Step 3: Compare the two presentations on B over A to get unit u ∈ Bˣ with d₁' = u * d₂'
  obtain ⟨u, hu⟩ :=
    exists_unit_of_two_presentations ρW hinj_ρW val₁' rel₁' hsurj₁' hker₁' d₁' hd₁'_jac
      val₂' rel₂' hsurj₂' hker₂' d₂' hd₂'_jac hb₀
  let w : Bˣ := ug₂ * ug₁⁻¹ * u
  refine ⟨W, hyW, hW_le_inter, hW_gen, w, ?_⟩
  obtain ⟨b₀, hb₀_ne⟩ := hb₀
  have h12 : ρW (d₁' b₀) • ((ρW ug₁.1)⁻¹ • ϑ₁) = ρW (d₂' b₀) • ((ρW ug₂.1)⁻¹ • ϑ₂) := by
    rw [← hD₁' b₀, ← hD₂' b₀]
  have hd₂_ne : ρW (d₂' b₀) ≠ 0 := by
    intro h0
    have h1 : ρW (d₁' b₀) = 0 := by rw [hu b₀, map_mul, h0, mul_zero]
    exact hb₀_ne (hinj_ρW (h1.trans (map_zero ρW).symm))
  rw [hu b₀, map_mul, mul_comm (ρW u.1), mul_smul] at h12
  have hcancel : ρW u.1 • ((ρW ug₁.1)⁻¹ • ϑ₁) = (ρW ug₂.1)⁻¹ • ϑ₂ :=
    smul_right_injective (Ω[C.functionField⁄E]) hd₂_ne h12
  have hug₁_inv : ρW (ug₁⁻¹ : Bˣ).1 = (ρW ug₁.1)⁻¹ :=
    (inv_eq_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm
  have hug₂_ne : ρW ug₂.1 ≠ 0 := by
    intro h0
    have : ρW 1 = 0 := by rw [← ug₂.val_inv, map_mul, h0, zero_mul]
    rw [map_one] at this; exact one_ne_zero this
  have hmul₂ := congrArg (fun v => ρW ug₂.1 • v) hcancel.symm
  rw [smul_inv_smul₀ hug₂_ne] at hmul₂
  rw [hmul₂]
  change (ρW ug₂.1 • ρW u.1 • (ρW ug₁.1)⁻¹ • ϑ₁) = ρW w.1 • ϑ₁
  simp only [w, Units.val_mul, map_mul, hug₁_inv, smul_smul]
  congr 1
  ring

end TransitionAndGluing

end

end ParshinPointwiseHelper

theorem Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart : (let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let ints := (fun (E : Type) [Field E] => NumberField.RingOfIntegers E);
let alg := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (t : C ⟶ AlgebraicGeometry.Spec (.of E)) => ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra);
let res := (fun {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) => (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom);
let pw := (fun {E K : Type} [Field E] [Field K] [Algebra E K] (m : ℕ) (ω : KaehlerDifferential E K) => PiTensorProduct.tprod K (fun _ : Fin m => ω));
let gen := (fun {E : Type} [Field E] {C X T : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ T) (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) => ∃ δ, chart f U δ ∧ ∀ a, KaehlerDifferential.D E C.functionField (res i U h a) = res i U h (δ a) • ϑ);
let gs := (fun {E : Type} [Field E] [NumberField E] {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ) => (⨅ (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) (_ : gen f i U h ϑ), Submodule.span (ints E) (Set.range fun a => res i U h a • pw m ϑ) : Submodule (ints E) (TensorPower C.functionField m (KaehlerDifferential E C.functionField))));
(∀ (E : Type) [Field E] [NumberField E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t; letI : Algebra E C.functionField := alg t; model t f i → 0 < m → (∀ ω, ω ∈ gs f i m ↔ ∀ y : X, ∃ (U : X.Opens), y ∈ U ∧ ∃ (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField), gen f i U h ϑ ∧ ∃ (a : sec X U), ω = res i U h a • pw m ϑ))) := by
  dsimp only
  intro E _ _ C t _ _ _ X f i m hmodel _ ω
  let : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra E C.functionField :=
    ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra
  rcases hmodel with ⟨sq, _, hflat, _, hnodes⟩
  let : AlgebraicGeometry.Flat f := hflat
  have hcomm : CategoryTheory.CategoryStruct.comp i f =
      CategoryTheory.CategoryStruct.comp t (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))) :=
    sq.w
  -- Equivalence of `Submodule.span (𝓞 E) (range ...)` with `∃ a, ...` (from AllCharts)
  have hspan_eq : ∀ (U : X.Opens) (h : genericPoint C ∈ (TopologicalSpace.Opens.map i.base).obj U)
      (ϑ : KaehlerDifferential E C.functionField) (v : TensorPower C.functionField m (KaehlerDifferential E C.functionField)),
      v ∈ Submodule.span (NumberField.RingOfIntegers E)
        (Set.range fun a => ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom a) •
          PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ)) ↔
        ∃ a, v = ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom a) •
          PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ) := by
    intro U h ϑ v
    set resU := (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom
    set p := PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ)
    have hsmul_mem : ∀ (r : NumberField.RingOfIntegers E) (a : X.presheaf.obj (Opposite.op U)),
        ∃ b : X.presheaf.obj (Opposite.op U), r • (resU a • p) = resU b • p := by
      intro r a
      let cr : X.presheaf.obj (Opposite.op U) :=
        (CategoryTheory.CategoryStruct.comp
          (CategoryTheory.CategoryStruct.comp
            (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
            f.appTop)
          (X.presheaf.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op)).hom r
      refine ⟨cr * a, ?_⟩
      have hcr : resU cr = algebraMap E C.functionField (algebraMap (NumberField.RingOfIntegers E) E r) := by
        have hnat : CategoryTheory.CategoryStruct.comp
            (X.presheaf.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op) (i.app U) =
            CategoryTheory.CategoryStruct.comp i.appTop
              (C.presheaf.map (CategoryTheory.homOfLE (le_top : (TopologicalSpace.Opens.map i.base).obj U ≤ ⊤)).op) :=
          i.c.naturality (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op
        have hgerm : CategoryTheory.CategoryStruct.comp
            (C.presheaf.map (CategoryTheory.homOfLE (le_top : (TopologicalSpace.Opens.map i.base).obj U ≤ ⊤)).op)
            (C.presheaf.germ _ (genericPoint C) h) =
            C.presheaf.germ ⊤ (genericPoint C) trivial :=
          C.presheaf.germ_res (CategoryTheory.homOfLE le_top) (genericPoint C) h
        have hcomp_if : CategoryTheory.CategoryStruct.comp f.appTop i.appTop =
            CategoryTheory.CategoryStruct.comp
              (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).appTop
              t.appTop := by
          have := congrArg (fun g : C ⟶ AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E)) => g.appTop) hcomm
          simpa [AlgebraicGeometry.Scheme.Hom.comp_appTop] using this
        have hspec_nat : CategoryTheory.CategoryStruct.comp
            (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
            (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).appTop =
            CategoryTheory.CategoryStruct.comp
              (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))
              (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv :=
          (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).symm
        have hchain : CategoryTheory.CategoryStruct.comp
            (CategoryTheory.CategoryStruct.comp
              (CategoryTheory.CategoryStruct.comp
                (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
                f.appTop)
              (X.presheaf.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op))
            (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ (genericPoint C) h)) =
            CategoryTheory.CategoryStruct.comp
              (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))
              (CategoryTheory.CategoryStruct.comp
                (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop)
                (C.presheaf.germ ⊤ (genericPoint C) trivial)) := by
          calc _ = CategoryTheory.CategoryStruct.comp
                (CategoryTheory.CategoryStruct.comp
                  (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
                  (CategoryTheory.CategoryStruct.comp f.appTop i.appTop))
                (CategoryTheory.CategoryStruct.comp
                  (C.presheaf.map (CategoryTheory.homOfLE (le_top : (TopologicalSpace.Opens.map i.base).obj U ≤ ⊤)).op)
                  (C.presheaf.germ _ (genericPoint C) h)) := by
                simp only [CategoryTheory.Category.assoc]
                rw [← CategoryTheory.Category.assoc (X.presheaf.map _), hnat]
                simp only [CategoryTheory.Category.assoc]
            _ = CategoryTheory.CategoryStruct.comp
                (CategoryTheory.CategoryStruct.comp
                  (CategoryTheory.CategoryStruct.comp
                    (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
                    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).appTop)
                  t.appTop)
                (C.presheaf.germ ⊤ (genericPoint C) trivial) := by
                rw [hgerm, hcomp_if]
                simp only [CategoryTheory.Category.assoc]
            _ = _ := by
                rw [hspec_nat]
                simp only [CategoryTheory.Category.assoc]
        exact congrArg (fun φ => φ.hom r) hchain
      rw [map_mul, hcr, mul_smul]
      have hsm : r • (resU a • p) = (algebraMap (NumberField.RingOfIntegers E) C.functionField r) • (resU a • p) := by
        rw [algebraMap_smul]
      rw [hsm, IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers E) E C.functionField]
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun w _ => ∃ a, w = resU a • p) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by rw [ha, hb, map_add, add_smul]⟩
      · rintro r _ _ ⟨a, ha⟩
        rcases hsmul_mem r a with ⟨b, hb⟩
        exact ⟨b, by rw [ha, hb]⟩
    · rintro ⟨a, rfl⟩; exact Submodule.subset_span ⟨a, rfl⟩
  simp only [Submodule.mem_iInf]
  constructor
  · -- (→) direction: given ω ∈ gs, for each y pick a chart containing y and apply Target 1
    intro hω y
    obtain ⟨U, δ, hyU, hchart⟩ := hnodes y
    have hUne : U ≠ ⊥ := fun hbot => by
      have : y ∈ (⊥ : X.Opens) := hbot ▸ hyU
      exact this
    rcases hchart with ⟨V, hUV, hU, hV, d, hd_eq, ⟨n, P, hd_jac⟩, hnodal⟩
    obtain ⟨h, _, ϑ, hϑ, _⟩ :=
      ParshinPointwiseHelper.exists_unique_local_generator C t X f i sq U δ V hUV hU hV hUne
        d hd_eq n P hd_jac hnodal
    have hgen : ∃ (δ' : X.presheaf.obj (Opposite.op U) → X.presheaf.obj (Opposite.op U)),
        (∃ (V : (AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E))).Opens)
          (hUV : U ≤ (TopologicalSpace.Opens.map f.base).obj V),
          AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧
          letI := (f.appLE V U hUV).hom.toAlgebra
          ∃ d : Derivation ((AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E))).presheaf.obj (Opposite.op V))
            (X.presheaf.obj (Opposite.op U)) (X.presheaf.obj (Opposite.op U)),
            (∀ a, d a = δ' a) ∧
            (∃ (n : ℕ) (P : Algebra.Presentation
              ((AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E))).presheaf.obj (Opposite.op V))
              (X.presheaf.obj (Opposite.op U)) (Fin (n + 1)) (Fin n)),
              ∀ p, d (MvPolynomial.aeval P.val p) =
                MvPolynomial.aeval P.val ((Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p P.relation i)).det)) ∧
            Algebra.FormallyUnramified
              ((AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E))).presheaf.obj (Opposite.op V))
              (X.presheaf.obj (Opposite.op U) ⧸ Ideal.span (Set.range d))) ∧
        ∀ a, KaehlerDifferential.D E C.functionField
            ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom a) =
          ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom (δ' a)) • ϑ :=
      ⟨δ, ⟨V, hUV, hU, hV, d, hd_eq, ⟨n, P, hd_jac⟩, hnodal⟩, hϑ⟩
    obtain ⟨a, ha⟩ := (hspan_eq U h ϑ ω).mp (hω U h ϑ hgen)
    exact ⟨U, hyU, h, ϑ, hgen, a, ha⟩
  · -- (←) direction: glue local sections over any chart U
    intro hpt U h ϑ hgen
    rw [hspan_eq U h ϑ ω]
    rcases hgen with ⟨δ, ⟨V, hUV, hU, hV, d, hd_eq, ⟨n, P, hd_jac⟩, hnodal⟩, hϑ⟩
    have hϑ_d : ∀ a : X.presheaf.obj (Opposite.op U),
        KaehlerDifferential.D E C.functionField ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom a) =
          ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom (d a)) • ϑ := fun a => by
      rw [hd_eq a]; exact hϑ a
    have hϑ_ne : ϑ ≠ 0 :=
      ParshinPointwiseHelper.generator_ne_zero C t X f i sq U h V hUV hU hV δ ϑ hϑ
    have hpw_ne : PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ) ≠ 0 :=
      ParshinPointwiseHelper.tprod_ne_zero m hϑ_ne
    -- For each y : U, find an open W_y ≤ U with y ∈ W_y and s_y ∈ Γ(X, W_y) representing ω
    have hloc : ∀ y : U, ∃ (W : X.Opens) (_ : y.1 ∈ W) (_ : W ≤ U)
        (hW : genericPoint C ∈ (TopologicalSpace.Opens.map i.base).obj W)
        (s : X.presheaf.obj (Opposite.op W)),
        ω = ((CategoryTheory.CategoryStruct.comp (i.app W) (C.presheaf.germ _ (genericPoint C) hW)).hom s) •
          PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ) := by
      intro y
      obtain ⟨Uy, hyUy, hy_gen, ϑy, hgeny, ay, hωy⟩ := hpt y.1
      rcases hgeny with ⟨δy, ⟨Vy, hUVy, hUy, hVy, dy, hdy_eq, ⟨ny, Py, hdy_jac⟩, _⟩, hϑy⟩
      have hϑy_d : ∀ a : X.presheaf.obj (Opposite.op Uy),
          KaehlerDifferential.D E C.functionField ((CategoryTheory.CategoryStruct.comp (i.app Uy) (C.presheaf.germ _ _ hy_gen)).hom a) =
            ((CategoryTheory.CategoryStruct.comp (i.app Uy) (C.presheaf.germ _ _ hy_gen)).hom (dy a)) • ϑy := fun a => by
        rw [hdy_eq a]; exact hϑy a
      obtain ⟨W, hyW, hW_le, hW_gen, w, hw⟩ :=
        ParshinPointwiseHelper.exists_transition_unit C t X f i sq U Uy y.1 ⟨y.2, hyUy⟩ h hy_gen
          V Vy hUV hUVy hU hV hUy hVy d n P hd_jac hnodal dy ny Py hdy_jac ϑ ϑy hϑ_d hϑy_d
      have hW_leU : W ≤ U := hW_le.trans inf_le_left
      have hW_leUy : W ≤ Uy := hW_le.trans inf_le_right
      let s : X.presheaf.obj (Opposite.op W) :=
        X.presheaf.map (CategoryTheory.homOfLE hW_leUy).op ay * w.1 ^ m
      refine ⟨W, hyW, hW_leU, hW_gen, s, ?_⟩
      rw [hωy, ← ParshinPointwiseHelper.res_comp_map_eq i hW_leUy hW_gen hy_gen ay, hw,
        ParshinPointwiseHelper.tprod_smul_pow, smul_smul]
      simp only [s, map_mul, map_pow]
    choose W hyW hW_leU hW_gen s hs using hloc
    -- Verify compatibility on overlaps W y ⊓ W z using basic opens of U
    have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W s := by
      intro y z
      let W' := W y ⊓ W z
      have hW'_leU : W' ≤ U := inf_le_left.trans (hW_leU y)
      have hcov_W' : ∀ x : W', ∃ g : X.presheaf.obj (Opposite.op U),
          X.basicOpen g ≤ W' ∧ x.1 ∈ X.basicOpen g := by
        intro x
        exact hU.exists_basicOpen_le ⟨x.1, x.2⟩ (hW'_leU x.2)
      choose g hg_le hx_mem using hcov_W'
      refine X.sheaf.eq_of_locally_eq' (fun x : W' => X.basicOpen (g x)) W'
        (fun x => CategoryTheory.homOfLE (hg_le x))
        (fun p hp => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hx_mem ⟨p, hp⟩⟩)
        _ _ ?_
      intro x
      let Dx := X.basicOpen (g x)
      have hDx_ne : Dx ≠ ⊥ := fun hbot => by
        have : x.1 ∈ (⊥ : X.Opens) := hbot ▸ hx_mem x
        exact this
      have hDx_aff : AlgebraicGeometry.IsAffineOpen Dx := hU.basicOpen (g x)
      have hDx_leW' : Dx ≤ W' := hg_le x
      have hDx_leWy : Dx ≤ W y := hDx_leW'.trans inf_le_left
      have hDx_leWz : Dx ≤ W z := hDx_leW'.trans inf_le_right
      have hDx_leV : Dx ≤ (TopologicalSpace.Opens.map f.base).obj V := (hDx_leW'.trans hW'_leU).trans hUV
      obtain ⟨_, _, hinj_iDx, hDx_gen, _, _⟩ :=
        ParshinPointwiseHelper.pullback_affine_pushout_data
          (E := E) (R := NumberField.RingOfIntegers E) t f i sq Dx V hDx_leV hDx_aff hV hDx_ne
      let ρDx := (CategoryTheory.CategoryStruct.comp (i.app Dx) (C.presheaf.germ _ (genericPoint C) hDx_gen)).hom
      have hinj_ρDx : Function.Injective ρDx :=
        (AlgebraicGeometry.germ_injective_of_isIntegral C (genericPoint C) hDx_gen).comp hinj_iDx
      have hmap_y : X.sheaf.obj.map (CategoryTheory.homOfLE hDx_leW').op
          (X.presheaf.map (TopologicalSpace.Opens.infLELeft (W y) (W z)).op (s y)) =
          X.presheaf.map (CategoryTheory.homOfLE hDx_leWy).op (s y) := by
        change (CategoryTheory.CategoryStruct.comp
          (X.presheaf.map (TopologicalSpace.Opens.infLELeft (W y) (W z)).op)
          (X.presheaf.map (CategoryTheory.homOfLE hDx_leW').op)) (s y) = _
        rw [← X.presheaf.map_comp]; rfl
      have hmap_z : X.sheaf.obj.map (CategoryTheory.homOfLE hDx_leW').op
          (X.presheaf.map (TopologicalSpace.Opens.infLERight (W y) (W z)).op (s z)) =
          X.presheaf.map (CategoryTheory.homOfLE hDx_leWz).op (s z) := by
        change (CategoryTheory.CategoryStruct.comp
          (X.presheaf.map (TopologicalSpace.Opens.infLERight (W y) (W z)).op)
          (X.presheaf.map (CategoryTheory.homOfLE hDx_leW').op)) (s z) = _
        rw [← X.presheaf.map_comp]; rfl
      rw [hmap_y, hmap_z]
      apply hinj_ρDx
      apply smul_left_injective C.functionField hpw_ne
      dsimp only
      rw [ParshinPointwiseHelper.res_comp_map_eq i hDx_leWy hDx_gen (hW_gen y) (s y),
        ParshinPointwiseHelper.res_comp_map_eq i hDx_leWz hDx_gen (hW_gen z) (s z),
        ← hs y, ← hs z]
    -- Glue s_y into a ∈ Γ(X, U)
    obtain ⟨a, ha_spec, _⟩ :=
      X.sheaf.existsUnique_gluing' W U (fun y => CategoryTheory.homOfLE (hW_leU y))
        (fun p hp => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hyW ⟨p, hp⟩⟩) s hcompat
    refine ⟨a, ?_⟩
    let y₀ : U := ⟨i (genericPoint C), h⟩
    rw [hs y₀, ← ha_spec y₀]
    congr 1
    exact ParshinPointwiseHelper.res_comp_map_eq i (hW_leU y₀) (hW_gen y₀) h a

