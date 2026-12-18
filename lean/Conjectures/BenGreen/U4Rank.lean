import Mathlib

namespace U4RankAux

noncomputable section

open scoped BigOperators Matrix

section LinearAlgebra

variable {K : Type*} [Field K]

private abbrev Vec (m : ℕ) (K : Type*) := Fin m → K

private def colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : Submodule K (Vec m K) :=
  LinearMap.range A.mulVecLin

private def rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : Submodule K (Vec n K) :=
  LinearMap.range Aᵀ.mulVecLin

private lemma finrank_sup_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U W : Submodule K V) :
    Module.finrank K (U ⊔ W : Submodule K V) ≤ Module.finrank K U + Module.finrank K W := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

private lemma mulVecLin_injective {m n : ℕ} :
    Function.Injective (Matrix.mulVecLin : Matrix (Fin m) (Fin n) K → (Vec n K →ₗ[K] Vec m K)) := by
  intro A B h
  ext r c
  have hv := congr_fun (LinearMap.congr_fun h (Pi.single c 1)) r
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv

private lemma mulVecLin_toMatrix' {m n : ℕ} (f : Vec n K →ₗ[K] Vec m K) :
    (LinearMap.toMatrix' f).mulVecLin = f := by
  apply LinearMap.ext
  intro x
  funext r
  exact congr_fun (LinearMap.congr_fun (Matrix.toLin'_toMatrix' f) x) r

private lemma rank_eq_finrank_colSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix.rank A = Module.finrank K (colSpace A) := rfl

private lemma rank_eq_finrank_rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix.rank A = Module.finrank K (rowSpace A) := by
  rw [← Matrix.rank_transpose]
  rfl

private lemma colSpace_mul_eq_map {l m n : ℕ} (P : Matrix (Fin l) (Fin m) K)
    (A : Matrix (Fin m) (Fin n) K) :
    colSpace (P * A) = Submodule.map P.mulVecLin (colSpace A) := by
  unfold colSpace
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

private lemma colSpace_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K)
    (B : Matrix (Fin m) (Fin n) K) :
    colSpace (A * B) ≤ colSpace A := by
  rw [colSpace_mul_eq_map]
  rintro _ ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

private lemma rowSpace_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K)
    (B : Matrix (Fin m) (Fin n) K) :
    rowSpace (A * B) ≤ rowSpace B := by
  unfold rowSpace
  rw [Matrix.transpose_mul]
  exact colSpace_mul_le Bᵀ Aᵀ

private lemma rank_mul_le_left {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K)
    (B : Matrix (Fin m) (Fin n) K) :
    Matrix.rank (A * B) ≤ Matrix.rank A :=
  Submodule.finrank_mono (colSpace_mul_le A B)

private lemma rank_mul_le_right {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K)
    (B : Matrix (Fin m) (Fin n) K) :
    Matrix.rank (A * B) ≤ Matrix.rank B := by
  rw [rank_eq_finrank_rowSpace (A * B), rank_eq_finrank_rowSpace B]
  exact Submodule.finrank_mono (rowSpace_mul_le A B)

private lemma colSpace_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    colSpace (A + B) ≤ colSpace A ⊔ colSpace B := by
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

private lemma rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    Matrix.rank (A + B) ≤ Matrix.rank A + Matrix.rank B := by
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace, rank_eq_finrank_colSpace]
  exact (Submodule.finrank_mono (colSpace_add_le A B)).trans (finrank_sup_le _ _)

private lemma colSpace_neg_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    colSpace (-A) = colSpace A := by
  ext x
  simp only [colSpace, LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by simp [Matrix.mulVec_neg]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by simp [Matrix.mulVec_neg]⟩

private lemma rank_neg_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix.rank (-A) = Matrix.rank A := by
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace, colSpace_neg_eq]

private lemma rank_smul_eq {m n : ℕ} {c : K} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin n) K) :
    Matrix.rank (c • A) = Matrix.rank A := by
  have h : colSpace (c • A) = colSpace A := by
    ext x
    simp only [colSpace, LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨c • y, by simp [Matrix.mulVec_smul]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨c⁻¹ • y, by simp [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc]⟩
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace, h]

private lemma rank_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    Matrix.rank (A - B) ≤ Matrix.rank A + Matrix.rank B := by
  rw [sub_eq_add_neg]
  calc Matrix.rank (A + -B) ≤ Matrix.rank A + Matrix.rank (-B) := rank_add_le A (-B)
    _ = Matrix.rank A + Matrix.rank B := by rw [rank_neg_eq]

private lemma rank_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix.rank A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [rank_eq_finrank_colSpace, Submodule.finrank_eq_zero] at h
    have hlin : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp h
    exact mulVecLin_injective (by simpa using hlin)
  · rintro rfl
    simp [Matrix.rank]

private lemma colSpace_smul_le {m n : ℕ} (c : K) (A : Matrix (Fin m) (Fin n) K) :
    colSpace (c • A) ≤ colSpace A := by
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ c ⟨v, rfl⟩

private lemma colSpace_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    colSpace (A - B) ≤ colSpace A ⊔ colSpace B := by
  rw [sub_eq_add_neg]
  simpa [colSpace_neg_eq] using colSpace_add_le A (-B)

private lemma rowSpace_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    rowSpace (A - B) ≤ rowSpace A ⊔ rowSpace B := by
  unfold rowSpace
  rw [Matrix.transpose_sub]
  exact colSpace_sub_le Aᵀ Bᵀ

private lemma projDim_def_add_inf {m : ℕ} (U S : Submodule K (Vec m K)) :
    Module.finrank K (Submodule.map U.mkQ S) + Module.finrank K (S ⊓ U : Submodule K (Vec m K)) =
      Module.finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict S)
  have hrange : LinearMap.range (U.mkQ.domRestrict S) = Submodule.map U.mkQ S := by
    ext x
    simp [Submodule.mem_map]
  have hker : Module.finrank K (LinearMap.ker (U.mkQ.domRestrict S)) =
      Module.finrank K (S ⊓ U : Submodule K (Vec m K)) := by
    have e : LinearMap.ker (U.mkQ.domRestrict S) ≃ₗ[K] (S ⊓ U : Submodule K (Vec m K)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (Submodule.Quotient.mk_eq_zero U).mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, (Submodule.Quotient.mk_eq_zero U).mpr y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hrange, hker] at h
  exact h

private lemma finrank_map_eq_mkQ_of_ker {l m : ℕ} (f : Vec m K →ₗ[K] Vec l K)
    (U : Submodule K (Vec m K)) (hker : LinearMap.ker f = U) (S : Submodule K (Vec m K)) :
    Module.finrank K (Submodule.map f S) = Module.finrank K (Submodule.map U.mkQ S) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have hrange : LinearMap.range (f.domRestrict S) = Submodule.map f S := by
    ext x
    simp [Submodule.mem_map]
  have hker1 : Module.finrank K (LinearMap.ker (f.domRestrict S)) =
      Module.finrank K (S ⊓ U : Submodule K (Vec m K)) := by
    have e : LinearMap.ker (f.domRestrict S) ≃ₗ[K] (S ⊓ U : Submodule K (Vec m K)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by rw [← hker]; exact x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩, by change f y.1 = 0; rw [← LinearMap.mem_ker, hker]; exact y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hrange, hker1] at h1
  have h2 := projDim_def_add_inf U S
  omega

private lemma finrank_map_of_injective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (g : V →ₗ[K] W) (hg : Function.Injective g) (T : Submodule K V) :
    Module.finrank K (Submodule.map g T) = Module.finrank K T := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict T)
  have hrange : LinearMap.range (g.domRestrict T) = Submodule.map g T := by
    ext x
    simp [Submodule.mem_map]
  have hker : LinearMap.ker (g.domRestrict T) = ⊥ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact ⟨fun h0 => hg (by simpa using h0), fun h0 => by simp [h0]⟩
  rw [hrange, hker, finrank_bot, add_zero] at h
  exact h

private lemma finrank_map_inf_eq_mkQ_of_ker {l m : ℕ} (f : Vec m K →ₗ[K] Vec l K)
    (U : Submodule K (Vec m K)) (hker : LinearMap.ker f = U)
    (S₁ S₂ : Submodule K (Vec m K)) :
    Module.finrank K (Submodule.map f S₁ ⊓ Submodule.map f S₂ : Submodule K (Vec l K)) =
      Module.finrank K (Submodule.map U.mkQ S₁ ⊓ Submodule.map U.mkQ S₂ :
        Submodule K ((Vec m K) ⧸ U)) := by
  let g : (Vec m K ⧸ U) →ₗ[K] Vec l K := U.liftQ f (by rw [← hker])
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  have hcomp : ∀ S : Submodule K (Vec m K),
      Submodule.map f S = Submodule.map g (Submodule.map U.mkQ S) := by
    intro S
    rw [← Submodule.map_comp]
    have hfg : g.comp U.mkQ = f := Submodule.liftQ_mkQ U f (by rw [← hker])
    rw [hfg]
  rw [hcomp S₁, hcomp S₂, ← Submodule.map_inf _ hg_inj]
  exact finrank_map_of_injective g hg_inj _

private lemma finrank_le_mkQ_add_mkQ_add_inf {m : ℕ} (W U₁ U₂ : Submodule K (Vec m K)) :
    Module.finrank K W ≤
      Module.finrank K (Submodule.map U₁.mkQ W) +
      Module.finrank K (Submodule.map U₂.mkQ W) +
      Module.finrank K (U₁ ⊓ U₂ : Submodule K (Vec m K)) := by
  have h1 := projDim_def_add_inf U₁ W
  have h2 := projDim_def_add_inf U₂ W
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ U₁) (W ⊓ U₂)
  have hle1 : Module.finrank K ((W ⊓ U₁) ⊔ (W ⊓ U₂) : Submodule K (Vec m K)) ≤ Module.finrank K W :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have hle2 : Module.finrank K ((W ⊓ U₁) ⊓ (W ⊓ U₂) : Submodule K (Vec m K)) ≤
      Module.finrank K (U₁ ⊓ U₂ : Submodule K (Vec m K)) :=
    Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  omega

private lemma exists_proj_ker {m : ℕ} (U : Submodule K (Vec m K)) :
    ∃ P : Matrix (Fin m) (Fin m) K,
      P * P = P ∧ LinearMap.ker P.mulVecLin = U ∧ colSpace (1 - P) = U := by
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let q := Submodule.projectionOnto W U hUW.symm
  let f : Vec m K →ₗ[K] Vec m K := W.subtype.comp q
  let P : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix' f
  have hP : P.mulVecLin = f := mulVecLin_toMatrix' f
  have hq_left : ∀ w ∈ W, (q w : Vec m K) = w := fun w hw =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hUW.symm ⟨w, hw⟩)
  have hq_right : ∀ u ∈ U, (q u : Vec m K) = 0 := fun u hu =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right hUW.symm ⟨u, hu⟩)
  have hf_id : f.comp f = f := by
    apply LinearMap.ext
    intro x
    exact hq_left (q x : Vec m K) (q x).2
  have hPP : P * P = P := by
    apply mulVecLin_injective
    rw [Matrix.mulVecLin_mul, hP, hf_id]
  have hker : LinearMap.ker P.mulVecLin = U := by
    rw [hP]
    ext x
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · intro hx
      have htop : x ∈ W ⊔ U := by rw [hUW.symm.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨w, hw, u, hu, rfl⟩
      have hqw : (q (w + u) : Vec m K) = w := by
        have hadd : (q (w + u) : Vec m K) = (q w : Vec m K) + (q u : Vec m K) := by
          simp [map_add]
        rw [hadd, hq_left w hw, hq_right u hu, add_zero]
      rw [hqw] at hx
      rw [hx, zero_add]
      exact hu
    · intro hx
      exact hq_right x hx
  have hcol : colSpace (1 - P) = U := by
    ext x
    simp only [colSpace, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← hker, LinearMap.mem_ker]
      have hsub : (1 - P).mulVecLin y = y - P.mulVecLin y := by simp
      rw [hsub, map_sub, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hPP, sub_self]
    · intro hx
      refine ⟨x, ?_⟩
      have hPx : P.mulVecLin x = 0 := by rw [← LinearMap.mem_ker, hker]; exact hx
      simp [hPx]
  exact ⟨P, hPP, hker, hcol⟩

private def projMat {m : ℕ} (U : Submodule K (Vec m K)) : Matrix (Fin m) (Fin m) K :=
  Classical.choose (exists_proj_ker U)

private lemma projMat_ker {m : ℕ} (U : Submodule K (Vec m K)) :
    LinearMap.ker (projMat U).mulVecLin = U :=
  (Classical.choose_spec (exists_proj_ker U)).2.1

private lemma projMat_one_sub_colSpace {m : ℕ} (U : Submodule K (Vec m K)) :
    colSpace (1 - projMat U) = U :=
  (Classical.choose_spec (exists_proj_ker U)).2.2

private lemma rank_one_sub_projMat {m : ℕ} (U : Submodule K (Vec m K)) :
    Matrix.rank (1 - projMat U) = Module.finrank K U := by
  rw [rank_eq_finrank_colSpace]
  exact congrArg (fun S : Submodule K (Vec m K) => Module.finrank K S) (projMat_one_sub_colSpace U)

private lemma projMat_mul_eq_of_le {m : ℕ} {U₁ U₂ : Submodule K (Vec m K)} (h : U₁ ≤ U₂) :
    projMat U₂ * projMat U₁ = projMat U₂ := by
  apply mulVecLin_injective
  apply LinearMap.ext
  intro x
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
  have hmem : x - (projMat U₁).mulVecLin x ∈ U₂ := by
    have h1 : x - (projMat U₁).mulVecLin x ∈ colSpace (1 - projMat U₁) := ⟨x, by simp⟩
    rw [projMat_one_sub_colSpace] at h1
    exact h h1
  have h0 : (projMat U₂).mulVecLin (x - (projMat U₁).mulVecLin x) = 0 := by
    rw [← LinearMap.mem_ker, projMat_ker]
    exact hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

private lemma exists_three_way_proj {m : ℕ} (A B : Submodule K (Vec m K)) :
    ∃ P₀ P₁ P₂ : Matrix (Fin m) (Fin m) K,
      P₀ + P₁ + P₂ = 1 ∧
      colSpace P₀ ≤ B ∧
      colSpace P₁ ≤ A ∧
      LinearMap.ker (P₁ + P₂).mulVecLin = B ∧
      LinearMap.ker P₂.mulVecLin = A ⊔ B ∧
      (P₁ + P₂) * P₁ = P₁ ∧
      P₁ * (P₁ + P₂) = P₁ := by
  obtain ⟨A₁sub, hA₁sub⟩ := Submodule.exists_isCompl ((A ⊓ B).comap A.subtype)
  let A₁ : Submodule K (Vec m K) := Submodule.map A.subtype A₁sub
  have hA₁_le : A₁ ≤ A := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hA₁_disj : Disjoint A₁ B := by
    rw [Submodule.disjoint_def]
    intro x hxA₁ hxB
    rcases hxA₁ with ⟨y, hy1, rfl⟩
    have hy2 : y ∈ (A ⊓ B).comap A.subtype := ⟨y.2, hxB⟩
    have hy0 : y = 0 := by
      have hbot := hA₁sub.inf_eq_bot
      have hmem : y ∈ (A ⊓ B).comap A.subtype ⊓ A₁sub := ⟨hy2, hy1⟩
      rw [hbot] at hmem
      exact hmem
    simp [hy0]
  have hBA₁ : B ⊔ A₁ = A ⊔ B := by
    apply le_antisymm
    · exact sup_le le_sup_right (hA₁_le.trans le_sup_left)
    · refine sup_le ?_ le_sup_left
      intro x hxA
      have htop : (⟨x, hxA⟩ : A) ∈ (A ⊓ B).comap A.subtype ⊔ A₁sub := by
        rw [hA₁sub.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
      have hx : x = u.1 + v.1 := congrArg Subtype.val huv.symm
      rw [hx]
      exact Submodule.add_mem_sup hu.2 ⟨v, hv, rfl⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hB_compl : IsCompl B (A₁ ⊔ W) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxB hxAW
      rcases Submodule.mem_sup.mp hxAW with ⟨a, ha, w, hw, rfl⟩
      have hwAB : w ∈ A ⊔ B := by
        have h1 : a + w - a ∈ A ⊔ B :=
          Submodule.sub_mem _ (Submodule.mem_sup_right hxB) (Submodule.mem_sup_left (hA₁_le ha))
        simpa using h1
      have hw0 : w = 0 := Submodule.disjoint_def.mp hW.disjoint w hwAB hw
      subst hw0
      rw [add_zero] at hxB ⊢
      exact Submodule.disjoint_def.mp hA₁_disj a ha hxB
    · rw [codisjoint_iff, ← sup_assoc, hBA₁, hW.sup_eq_top]
  let q₀ := Submodule.projectionOnto B (A₁ ⊔ W) hB_compl
  let q₂ := Submodule.projectionOnto W (A ⊔ B) hW.symm
  let f₀ : Vec m K →ₗ[K] Vec m K := B.subtype.comp q₀
  let f₂ : Vec m K →ₗ[K] Vec m K := W.subtype.comp q₂
  let f₁ : Vec m K →ₗ[K] Vec m K := LinearMap.id - f₀ - f₂
  let P₀ : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix' f₀
  let P₁ : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix' f₁
  let P₂ : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix' f₂
  have hP₀ : P₀.mulVecLin = f₀ := mulVecLin_toMatrix' f₀
  have hP₁ : P₁.mulVecLin = f₁ := mulVecLin_toMatrix' f₁
  have hP₂ : P₂.mulVecLin = f₂ := mulVecLin_toMatrix' f₂
  have hf₀_B : ∀ b ∈ B, f₀ b = b := fun b hb =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hB_compl ⟨b, hb⟩)
  have hf₀_AW : ∀ y ∈ A₁ ⊔ W, f₀ y = 0 := fun y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right hB_compl ⟨y, hy⟩)
  have hf₂_AB : ∀ y ∈ A ⊔ B, f₂ y = 0 := fun y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right hW.symm ⟨y, hy⟩)
  have hf₂_W : ∀ w ∈ W, f₂ w = w := fun w hw =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hW.symm ⟨w, hw⟩)
  have hdecomp : ∀ x : Vec m K, ∃ b ∈ B, ∃ a ∈ A₁, ∃ w ∈ W, x = b + a + w := by
    intro x
    have hx1 : x ∈ (A ⊔ B) ⊔ W := by rw [hW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx1 with ⟨u, hu, w, hw, rfl⟩
    rw [← hBA₁] at hu
    rcases Submodule.mem_sup.mp hu with ⟨b, hb, a, ha, rfl⟩
    exact ⟨b, hb, a, ha, w, hw, rfl⟩
  have hf₁_eval : ∀ x : Vec m K, f₁ x ∈ A₁ := by
    intro x
    rcases hdecomp x with ⟨b, hb, a, ha, w, hw, rfl⟩
    have h0 : f₀ (b + a + w) = b := by
      rw [map_add, map_add, hf₀_B b hb, hf₀_AW a (Submodule.mem_sup_left ha),
        hf₀_AW w (Submodule.mem_sup_right hw), add_zero, add_zero]
    have h2 : f₂ (b + a + w) = w := by
      rw [map_add, map_add, hf₂_AB b (Submodule.mem_sup_right hb),
        hf₂_AB a (Submodule.mem_sup_left (hA₁_le ha)), hf₂_W w hw, zero_add, zero_add]
    have h1 : f₁ (b + a + w) = a := by
      simp only [f₁, LinearMap.sub_apply, LinearMap.id_apply, h0, h2]
      abel
    rw [h1]
    exact ha
  refine ⟨P₀, P₁, P₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.mulVecLin_add, Matrix.mulVecLin_one, LinearMap.add_apply, hP₀, hP₁, hP₂,
      f₁, LinearMap.sub_apply, LinearMap.id_apply]
    abel
  · rintro _ ⟨x, rfl⟩
    rw [hP₀]
    exact (q₀ x).2
  · rintro _ ⟨x, rfl⟩
    rw [hP₁]
    exact hA₁_le (hf₁_eval x)
  · ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_add, hP₁, hP₂, f₁,
      LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel, sub_eq_zero]
    constructor
    · intro hx
      rw [hx]
      exact (q₀ x).2
    · intro hx
      exact (hf₀_B x hx).symm
  · rw [hP₂]
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      rcases hdecomp x with ⟨b, hb, a, ha, w, hw, rfl⟩
      have h2 : f₂ (b + a + w) = w := by
        rw [map_add, map_add, hf₂_AB b (Submodule.mem_sup_right hb),
          hf₂_AB a (Submodule.mem_sup_left (hA₁_le ha)), hf₂_W w hw, zero_add, zero_add]
      rw [h2] at hx
      rw [hx, add_zero]
      exact Submodule.add_mem _ (Submodule.mem_sup_right hb) (Submodule.mem_sup_left (hA₁_le ha))
    · intro hx
      exact hf₂_AB x hx
  · apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    have h12 : (P₁ + P₂).mulVecLin = LinearMap.id - f₀ := by
      rw [Matrix.mulVecLin_add, hP₁, hP₂]
      simp [f₁]
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hP₁, h12]
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [hf₀_AW (f₁ x) (Submodule.mem_sup_left (hf₁_eval x)), sub_zero]
  · apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    have h12 : (P₁ + P₂).mulVecLin = LinearMap.id - f₀ := by
      rw [Matrix.mulVecLin_add, hP₁, hP₂]
      simp [f₁]
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hP₁, h12]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    have hf₀_id : f₀ (f₀ x) = f₀ x := hf₀_B _ (q₀ x).2
    have hf₂_f₀ : f₂ (f₀ x) = 0 := hf₂_AB _ (Submodule.mem_sup_right (q₀ x).2)
    change f₁ x - (f₀ x - f₀ (f₀ x) - f₂ (f₀ x)) = f₁ x
    rw [hf₀_id, hf₂_f₀]
    abel

private def spnDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (U : Submodule K (Vec m K)) (V : Submodule K (Vec n K)) : ℕ :=
  Matrix.rank (projMat U * A * (projMat V)ᵀ)

private lemma rank_left_proj_eq {l m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    {U : Submodule K (Vec m K)} {P₁ P₂ : Matrix (Fin l) (Fin m) K}
    (h1 : LinearMap.ker P₁.mulVecLin = U) (h2 : LinearMap.ker P₂.mulVecLin = U) :
    Matrix.rank (P₁ * A) = Matrix.rank (P₂ * A) := by
  rw [rank_eq_finrank_colSpace, rank_eq_finrank_colSpace,
    colSpace_mul_eq_map P₁ A, colSpace_mul_eq_map P₂ A,
    finrank_map_eq_mkQ_of_ker P₁.mulVecLin U h1,
    finrank_map_eq_mkQ_of_ker P₂.mulVecLin U h2]

private lemma spnDist_eq_rank_of_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    {U : Submodule K (Vec m K)} {V : Submodule K (Vec n K)}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin n) (Fin n) K}
    (hP : LinearMap.ker P.mulVecLin = U) (hQ : LinearMap.ker Q.mulVecLin = V) :
    spnDist A U V = Matrix.rank (P * A * Qᵀ) := by
  unfold spnDist
  have h1 : Matrix.rank (projMat U * (A * (projMat V)ᵀ)) = Matrix.rank (P * (A * (projMat V)ᵀ)) :=
    rank_left_proj_eq (A * (projMat V)ᵀ) (projMat_ker U) hP
  have h2 : Matrix.rank (P * A * (projMat V)ᵀ) = Matrix.rank (P * A * Qᵀ) := by
    rw [← Matrix.rank_transpose (P * A * (projMat V)ᵀ), ← Matrix.rank_transpose (P * A * Qᵀ),
      Matrix.transpose_mul (P * A) (projMat V)ᵀ, Matrix.transpose_mul (P * A) Qᵀ,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact rank_left_proj_eq (P * A)ᵀ (projMat_ker V) hQ
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2]

private lemma spnDist_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (U : Submodule K (Vec m K)) (V : Submodule K (Vec n K)) :
    spnDist Aᵀ V U = spnDist A U V := by
  unfold spnDist
  rw [← Matrix.rank_transpose (projMat U * A * (projMat V)ᵀ),
    Matrix.transpose_mul (projMat U * A) (projMat V)ᵀ, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma spnDist_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K)
    (U : Submodule K (Vec m K)) (V : Submodule K (Vec n K)) :
    spnDist (A + B) U V ≤ spnDist A U V + spnDist B U V := by
  unfold spnDist
  rw [Matrix.mul_add, Matrix.add_mul]
  exact rank_add_le _ _

private lemma spnDist_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K)
    (U : Submodule K (Vec m K)) (V : Submodule K (Vec n K)) :
    spnDist (A - B) U V ≤ spnDist A U V + spnDist B U V := by
  unfold spnDist
  rw [Matrix.mul_sub, Matrix.sub_mul]
  exact rank_sub_le _ _

private lemma spnDist_smul {m n : ℕ} {c : K} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin n) K)
    (U : Submodule K (Vec m K)) (V : Submodule K (Vec n K)) :
    spnDist (c • A) U V = spnDist A U V := by
  unfold spnDist
  rw [Matrix.mul_smul, Matrix.smul_mul, rank_smul_eq hc]

private lemma spnDist_le_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (U : Submodule K (Vec m K)) (V : Submodule K (Vec n K)) :
    spnDist A U V ≤ Matrix.rank A := by
  unfold spnDist
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma spnDist_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    {U₁ U₂ : Submodule K (Vec m K)} {V₁ V₂ : Submodule K (Vec n K)}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    spnDist A U₂ V₂ ≤ spnDist A U₁ V₁ := by
  unfold spnDist
  have hPU : projMat U₂ * projMat U₁ = projMat U₂ := projMat_mul_eq_of_le hU
  have hQV : (projMat V₁)ᵀ * (projMat V₂)ᵀ = (projMat V₂)ᵀ := by
    rw [← Matrix.transpose_mul, projMat_mul_eq_of_le hV]
  have heq : projMat U₂ * A * (projMat V₂)ᵀ =
      projMat U₂ * (projMat U₁ * A * (projMat V₁)ᵀ) * (projMat V₂)ᵀ := by
    calc projMat U₂ * A * (projMat V₂)ᵀ
        = (projMat U₂ * projMat U₁) * A * ((projMat V₁)ᵀ * (projMat V₂)ᵀ) := by rw [hPU, hQV]
      _ = projMat U₂ * (projMat U₁ * A * (projMat V₁)ᵀ) * (projMat V₂)ᵀ := by
          simp only [Matrix.mul_assoc]
  rw [heq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma spnDist_eq_zero_of_colSpace_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    {U : Submodule K (Vec m K)} (h : colSpace A ≤ U) (V : Submodule K (Vec n K)) :
    spnDist A U V = 0 := by
  unfold spnDist
  have h0 : projMat U * A = 0 := by
    apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_zero, LinearMap.zero_apply]
    rw [← LinearMap.mem_ker, projMat_ker]
    exact h ⟨x, rfl⟩
  rw [h0, Matrix.zero_mul]
  simp [Matrix.rank]

private lemma spnDist_eq_zero_of_rowSpace_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (U : Submodule K (Vec m K)) {V : Submodule K (Vec n K)} (h : rowSpace A ≤ V) :
    spnDist A U V = 0 := by
  rw [← spnDist_transpose]
  exact spnDist_eq_zero_of_colSpace_le Aᵀ h U

private lemma spnDist_proj_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (P₀ : Matrix (Fin m) (Fin m) K) (Q₀ : Matrix (Fin n) (Fin n) K)
    (X : Submodule K (Vec m K)) (Y : Submodule K (Vec n K)) :
    spnDist (P₀ * M * Q₀ᵀ) (Submodule.map P₀.mulVecLin X) (Submodule.map Q₀.mulVecLin Y) ≤
      spnDist M X Y := by
  unfold spnDist
  set P' := projMat (Submodule.map P₀.mulVecLin X)
  set Q' := projMat (Submodule.map Q₀.mulVecLin Y)
  have hP' : P' * P₀ * projMat X = P' * P₀ := by
    apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    have hmem : P₀.mulVecLin (x - (projMat X).mulVecLin x) ∈ Submodule.map P₀.mulVecLin X := by
      have h1 : x - (projMat X).mulVecLin x ∈ colSpace (1 - projMat X) := ⟨x, by simp⟩
      rw [projMat_one_sub_colSpace] at h1
      exact ⟨x - (projMat X).mulVecLin x, h1, rfl⟩
    have h0 : P'.mulVecLin (P₀.mulVecLin (x - (projMat X).mulVecLin x)) = 0 := by
      rw [← LinearMap.mem_ker, projMat_ker]
      exact hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hQ' : Q' * Q₀ * projMat Y = Q' * Q₀ := by
    apply mulVecLin_injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    have hmem : Q₀.mulVecLin (x - (projMat Y).mulVecLin x) ∈ Submodule.map Q₀.mulVecLin Y := by
      have h1 : x - (projMat Y).mulVecLin x ∈ colSpace (1 - projMat Y) := ⟨x, by simp⟩
      rw [projMat_one_sub_colSpace] at h1
      exact ⟨x - (projMat Y).mulVecLin x, h1, rfl⟩
    have h0 : Q'.mulVecLin (Q₀.mulVecLin (x - (projMat Y).mulVecLin x)) = 0 := by
      rw [← LinearMap.mem_ker, projMat_ker]
      exact hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hQ'T : (projMat Y)ᵀ * Q₀ᵀ * Q'ᵀ = Q₀ᵀ * Q'ᵀ := by
    calc (projMat Y)ᵀ * Q₀ᵀ * Q'ᵀ
        = (Q' * Q₀ * projMat Y)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Q' * Q₀)ᵀ := by rw [hQ']
      _ = Q₀ᵀ * Q'ᵀ := Matrix.transpose_mul Q' Q₀
  have heq : P' * (P₀ * M * Q₀ᵀ) * Q'ᵀ =
      (P' * P₀) * (projMat X * M * (projMat Y)ᵀ) * (Q₀ᵀ * Q'ᵀ) := by
    calc P' * (P₀ * M * Q₀ᵀ) * Q'ᵀ
        = (P' * P₀) * M * (Q₀ᵀ * Q'ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (P' * P₀ * projMat X) * M * ((projMat Y)ᵀ * Q₀ᵀ * Q'ᵀ) := by rw [hP', hQ'T]
      _ = (P' * P₀) * (projMat X * M * (projMat Y)ᵀ) * (Q₀ᵀ * Q'ᵀ) := by
          simp only [Matrix.mul_assoc]
  rw [heq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma spn_extract {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (A₁ A₂ : Submodule K (Vec m K)) (B₁ B₂ : Submodule K (Vec n K)) :
    ∃ J : Matrix (Fin m) (Fin n) K,
      colSpace J ≤ A₁ ∧ rowSpace J ≤ B₁ ∧
      spnDist (M - J) A₂ B₂ ≤ spnDist M (A₁ ⊔ A₂) B₂ + spnDist M A₂ (B₁ ⊔ B₂) := by
  obtain ⟨P₀, P₁, P₂, _, _, hP₁col, hP₁₂ker, hP₂ker, hP₁₂mul, _⟩ := exists_three_way_proj A₁ A₂
  obtain ⟨Q₂, Q₁, Q₀, _, _, hQ₁col, hQ₁₀ker, hQ₀ker, hQ₁₀mul, hQ₁mul₁₀⟩ := exists_three_way_proj B₁ B₂
  let J : Matrix (Fin m) (Fin n) K := P₁ * M * Q₁ᵀ
  refine ⟨J, ?_, ?_, ?_⟩
  · exact (colSpace_mul_le _ _).trans ((colSpace_mul_le _ _).trans hP₁col)
  · have : rowSpace J = colSpace (Q₁ * Mᵀ * P₁ᵀ) := by
      unfold rowSpace colSpace
      rw [show Jᵀ = Q₁ * Mᵀ * P₁ᵀ by
        simp only [J, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
    rw [this]
    exact (colSpace_mul_le _ _).trans ((colSpace_mul_le _ _).trans hQ₁col)
  · rw [spnDist_eq_rank_of_ker (M - J) hP₁₂ker hQ₁₀ker]
    have hQJT : Q₁ᵀ * (Q₁ + Q₀)ᵀ = Q₁ᵀ := by
      rw [← Matrix.transpose_mul, hQ₁₀mul]
    have hQTJ : (Q₁ + Q₀)ᵀ * Q₁ᵀ = Q₁ᵀ := by
      rw [← Matrix.transpose_mul, hQ₁mul₁₀]
    have hJfix : (P₁ + P₂) * J * (Q₁ + Q₀)ᵀ = J := by
      calc (P₁ + P₂) * (P₁ * M * Q₁ᵀ) * (Q₁ + Q₀)ᵀ
          = ((P₁ + P₂) * P₁) * M * (Q₁ᵀ * (Q₁ + Q₀)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = P₁ * M * Q₁ᵀ := by rw [hP₁₂mul, hQJT]
    have hdecomp : (P₁ + P₂) * (M - J) * (Q₁ + Q₀)ᵀ =
        P₂ * M * Q₁ᵀ + (P₁ + P₂) * M * Q₀ᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hJfix, Matrix.transpose_add, Matrix.mul_add,
        Matrix.add_mul P₁ P₂ M, Matrix.add_mul (P₁ * M) (P₂ * M) Q₁ᵀ]
      simp only [J]
      abel
    rw [hdecomp]
    have hterm1 : Matrix.rank (P₂ * M * Q₁ᵀ) ≤ spnDist M (A₁ ⊔ A₂) B₂ := by
      rw [spnDist_eq_rank_of_ker M hP₂ker hQ₁₀ker]
      have : P₂ * M * Q₁ᵀ = (P₂ * M * (Q₁ + Q₀)ᵀ) * Q₁ᵀ := by
        rw [Matrix.mul_assoc (P₂ * M), hQTJ]
      rw [this]
      exact rank_mul_le_left _ _
    have hterm2 : Matrix.rank ((P₁ + P₂) * M * Q₀ᵀ) = spnDist M A₂ (B₁ ⊔ B₂) :=
      (spnDist_eq_rank_of_ker M hP₁₂ker hQ₀ker).symm
    calc Matrix.rank (P₂ * M * Q₁ᵀ + (P₁ + P₂) * M * Q₀ᵀ)
        ≤ Matrix.rank (P₂ * M * Q₁ᵀ) + Matrix.rank ((P₁ + P₂) * M * Q₀ᵀ) := rank_add_le _ _
      _ ≤ spnDist M (A₁ ⊔ A₂) B₂ + spnDist M A₂ (B₁ ⊔ B₂) := by rw [hterm2]; omega

private lemma rank_le_of_colSpace_rowSpace_spnDist {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    {A X : Submodule K (Vec m K)} {B Y : Submodule K (Vec n K)}
    (hA : colSpace M ≤ A) (hB : rowSpace M ≤ B) :
    Matrix.rank M ≤ Module.finrank K (A ⊓ X : Submodule K (Vec m K)) +
      Module.finrank K (B ⊓ Y : Submodule K (Vec n K)) + spnDist M X Y := by
  set P := projMat X
  set Q := projMat Y
  have h1 : Matrix.rank (M * Qᵀ) =
      spnDist M X Y + Module.finrank K (colSpace (M * Qᵀ) ⊓ X : Submodule K (Vec m K)) := by
    have hsp : spnDist M X Y = Module.finrank K (Submodule.map X.mkQ (colSpace (M * Qᵀ))) := by
      unfold spnDist
      rw [Matrix.mul_assoc, rank_eq_finrank_colSpace, colSpace_mul_eq_map (projMat X) (M * Qᵀ),
        finrank_map_eq_mkQ_of_ker (projMat X).mulVecLin X (projMat_ker X)]
    rw [rank_eq_finrank_colSpace (M * Qᵀ), hsp]
    exact (projDim_def_add_inf X (colSpace (M * Qᵀ))).symm
  have h1' : Module.finrank K (colSpace (M * Qᵀ) ⊓ X : Submodule K (Vec m K)) ≤
      Module.finrank K (A ⊓ X : Submodule K (Vec m K)) :=
    Submodule.finrank_mono (inf_le_inf_right X ((colSpace_mul_le M Qᵀ).trans hA))
  have h2 : Matrix.rank M =
      Matrix.rank (M * Qᵀ) + Module.finrank K (rowSpace M ⊓ Y : Submodule K (Vec n K)) := by
    have hMQ : Matrix.rank (M * Qᵀ) = Module.finrank K (Submodule.map Y.mkQ (rowSpace M)) := by
      rw [← Matrix.rank_transpose (M * Qᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
        rank_eq_finrank_colSpace, colSpace_mul_eq_map Q Mᵀ,
        finrank_map_eq_mkQ_of_ker Q.mulVecLin Y (projMat_ker Y)]
      rfl
    rw [rank_eq_finrank_rowSpace M, hMQ]
    exact (projDim_def_add_inf Y (rowSpace M)).symm
  have h2' : Module.finrank K (rowSpace M ⊓ Y : Submodule K (Vec n K)) ≤
      Module.finrank K (B ⊓ Y : Submodule K (Vec n K)) :=
    Submodule.finrank_mono (inf_le_inf_right Y hB)
  omega

private lemma rank_le_four_spnDist {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (A₁ A₂ A₃ : Submodule K (Vec m K)) (B₁ B₂ : Submodule K (Vec n K)) :
    Matrix.rank M ≤
      spnDist M A₁ B₁ + spnDist M A₃ B₁ + spnDist M A₁ B₂ + spnDist M A₂ B₂ +
      Module.finrank K (A₁ ⊓ A₃ : Submodule K (Vec m K)) +
      Module.finrank K (A₁ ⊓ A₂ : Submodule K (Vec m K)) +
      Module.finrank K (B₁ ⊓ B₂ : Submodule K (Vec n K)) := by
  have hrow : Matrix.rank M ≤
      Matrix.rank (M * (projMat B₁)ᵀ) + Matrix.rank (M * (projMat B₂)ᵀ) +
      Module.finrank K (B₁ ⊓ B₂ : Submodule K (Vec n K)) := by
    have h := finrank_le_mkQ_add_mkQ_add_inf (rowSpace M) B₁ B₂
    rw [← rank_eq_finrank_rowSpace M] at h
    have hb : ∀ B : Submodule K (Vec n K),
        Module.finrank K (Submodule.map B.mkQ (rowSpace M)) = Matrix.rank (M * (projMat B)ᵀ) := by
      intro B
      rw [← Matrix.rank_transpose (M * (projMat B)ᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose, rank_eq_finrank_colSpace,
        colSpace_mul_eq_map (projMat B) Mᵀ,
        finrank_map_eq_mkQ_of_ker (projMat B).mulVecLin B (projMat_ker B)]
      rfl
    rw [hb B₁, hb B₂] at h
    exact h
  have hcol : ∀ (U₁ U₂ : Submodule K (Vec m K)) (B : Submodule K (Vec n K)),
      Matrix.rank (M * (projMat B)ᵀ) ≤
        spnDist M U₁ B + spnDist M U₂ B + Module.finrank K (U₁ ⊓ U₂ : Submodule K (Vec m K)) := by
    intro U₁ U₂ B
    have h := finrank_le_mkQ_add_mkQ_add_inf (colSpace (M * (projMat B)ᵀ)) U₁ U₂
    rw [← rank_eq_finrank_colSpace] at h
    have ha : ∀ U : Submodule K (Vec m K),
        Module.finrank K (Submodule.map U.mkQ (colSpace (M * (projMat B)ᵀ))) = spnDist M U B := by
      intro U
      unfold spnDist
      rw [Matrix.mul_assoc, rank_eq_finrank_colSpace,
        colSpace_mul_eq_map (projMat U) (M * (projMat B)ᵀ),
        finrank_map_eq_mkQ_of_ker (projMat U).mulVecLin U (projMat_ker U)]
    rw [ha U₁, ha U₂] at h
    exact h
  have hc1 := hcol A₁ A₃ B₁
  have hc2 := hcol A₁ A₂ B₂
  omega

private lemma exists_min_subspace {m : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Finite K]
    (Z : Ω → Submodule K (Vec m K)) (t : ℝ) :
    ∃ D : Submodule K (Vec m K),
      (∑ ω : Ω, (Module.finrank K (Submodule.map D.mkQ (Z ω)) : ℝ)) +
        t * (Fintype.card Ω : ℝ) * (Module.finrank K D : ℝ) ≤
        ∑ ω : Ω, (Module.finrank K (Z ω) : ℝ) ∧
      ∀ S : Submodule K (Vec m K),
        (∑ ω : Ω, (Module.finrank K
          (Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S :
            Submodule K ((Vec m K) ⧸ D)) : ℝ)) ≤
          t * (Fintype.card Ω : ℝ) * (Module.finrank K (Submodule.map D.mkQ S) : ℝ) := by
  have : Finite (Submodule K (Vec m K)) :=
    Finite.of_injective (fun U : Submodule K (Vec m K) => (U : Set (Vec m K)))
      SetLike.coe_injective
  let Φ : Submodule K (Vec m K) → ℝ := fun D =>
    (∑ ω : Ω, (Module.finrank K (Submodule.map D.mkQ (Z ω)) : ℝ)) +
      t * (Fintype.card Ω : ℝ) * (Module.finrank K D : ℝ)
  obtain ⟨D, hDmin⟩ := Finite.exists_min Φ
  refine ⟨D, ?_, ?_⟩
  · have hbot := hDmin ⊥
    have h0 : Φ ⊥ = ∑ ω : Ω, (Module.finrank K (Z ω) : ℝ) := by
      simp only [Φ, finrank_bot K (Vec m K), Nat.cast_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h := projDim_def_add_inf (⊥ : Submodule K (Vec m K)) (Z ω)
      rw [inf_bot_eq, finrank_bot K (Vec m K), add_zero] at h
      exact_mod_cast h
    linarith
  · intro S
    have hsup := hDmin (D ⊔ S)
    have hDdim : Module.finrank K (D ⊔ S : Submodule K (Vec m K)) =
        Module.finrank K D + Module.finrank K (Submodule.map D.mkQ S) := by
      have h := projDim_def_add_inf D (D ⊔ S)
      have hmap : Submodule.map D.mkQ (D ⊔ S) = Submodule.map D.mkQ S := by
        rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
      have hinf : (D ⊔ S) ⊓ D = D := inf_eq_right.mpr (le_sup_left : D ≤ D ⊔ S)
      rw [hmap, hinf] at h
      omega
    have hZdim : ∀ ω : Ω,
        Module.finrank K (Submodule.map D.mkQ (Z ω)) =
          Module.finrank K (Submodule.map (D ⊔ S).mkQ (Z ω)) +
          Module.finrank K (Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S :
            Submodule K ((Vec m K) ⧸ D)) := by
      intro ω
      have h1 := projDim_def_add_inf D (Z ω)
      have h2 := projDim_def_add_inf (D ⊔ S) (Z ω)
      have h3 := projDim_def_add_inf D (Z ω ⊓ (D ⊔ S))
      have hinf3 : (Z ω ⊓ (D ⊔ S)) ⊓ D = Z ω ⊓ D := by
        rw [inf_assoc, inf_eq_right.mpr (le_sup_left : D ≤ D ⊔ S)]
      have hmap3 : Submodule.map D.mkQ (Z ω ⊓ (D ⊔ S)) =
          Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S := by
        ext y
        simp only [Submodule.mem_map, Submodule.mem_inf]
        constructor
        · rintro ⟨x, ⟨hxZ, hxDS⟩, rfl⟩
          refine ⟨⟨x, hxZ, rfl⟩, ?_⟩
          rcases Submodule.mem_sup.mp hxDS with ⟨d, hd, s, hs, rfl⟩
          refine ⟨s, hs, ?_⟩
          have hd0 : D.mkQ d = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hd
          rw [map_add, hd0, zero_add]
        · rintro ⟨⟨z, hz, rfl⟩, ⟨s, hs, hzs⟩⟩
          have hsub : z - s ∈ D := by
            rw [← Submodule.Quotient.mk_eq_zero D]
            change D.mkQ (z - s) = 0
            rw [map_sub, hzs, sub_self]
          refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          have : z = (z - s) + s := by abel
          rw [this]
          exact Submodule.add_mem_sup hsub hs
      rw [hinf3, hmap3] at h3
      omega
    have hsum : (∑ ω : Ω, (Module.finrank K (Submodule.map D.mkQ (Z ω)) : ℝ)) =
        (∑ ω : Ω, (Module.finrank K (Submodule.map (D ⊔ S).mkQ (Z ω)) : ℝ)) +
        (∑ ω : Ω, (Module.finrank K
          (Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S :
            Submodule K ((Vec m K) ⧸ D)) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact_mod_cast hZdim ω
    have hDdimR : (Module.finrank K (D ⊔ S : Submodule K (Vec m K)) : ℝ) =
        (Module.finrank K D : ℝ) + (Module.finrank K (Submodule.map D.mkQ S) : ℝ) := by
      exact_mod_cast hDdim
    simp only [Φ] at hsup
    rw [hsum, hDdimR] at hsup
    linarith

private lemma exists_le_of_sum_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (B : ℝ) (hsum : ∑ a : α, f a ≤ (Fintype.card α : ℝ) * B) :
    ∃ a : α, f a ≤ B := by
  by_contra h
  push Not at h
  have hlt : (Fintype.card α : ℝ) * B < ∑ a : α, f a := by
    calc (Fintype.card α : ℝ) * B = ∑ _a : α, B := by simp
      _ < ∑ a : α, f a := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => h a)
  linarith

end LinearAlgebra

section Stability

variable {p : ℕ} [Fact p.Prime]

private lemma two_ne_zero_zmod (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

private def cob {i j : ℕ} {H : Type} [AddCommGroup H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) (x y : H) : Matrix (Fin i) (Fin j) (ZMod p) :=
  F x + F y - F (x + y)

private def defectNat {i j : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) : ℕ :=
  ∑ x : H, ∑ y : H, Matrix.rank (cob F x y)

private def defectR {i j : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) : ℝ :=
  ∑ x : H, ∑ y : H, (Matrix.rank (cob F x y) : ℝ)

private lemma defectNat_cast {i j : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) :
    (defectNat F : ℝ) = defectR F := by
  simp [defectNat, defectR]

private lemma defectR_nonneg {i j : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) : 0 ≤ defectR F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma cob_odd_symm_neg_sum {i j : ℕ} {H : Type} [AddCommGroup H]
    {F : H → Matrix (Fin i) (Fin j) (ZMod p)} (hodd : ∀ x, F (-x) = -F x) (x y : H) :
    cob F x (-x - y) = cob F x y := by
  unfold cob
  have h1 : x + (-x - y) = -y := by abel
  have h2 : -x - y = -(x + y) := by abel
  rw [h1, h2, hodd, hodd]
  abel

private lemma cob_odd_comm {i j : ℕ} {H : Type} [AddCommGroup H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) (x y : H) :
    cob F y x = cob F x y := by
  unfold cob
  rw [add_comm y x, add_comm (F y) (F x)]

private lemma odd_partA_one_side {i j : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht : 0 < t) :
    ∃ (U : H → Submodule (ZMod p) (Vec i (ZMod p)))
      (V : H → Submodule (ZMod p) (Vec j (ZMod p))),
      (∀ g, U (-g) = U g) ∧ (∀ g, V (-g) = V g) ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank (ZMod p) (U g) : ℝ)) ≤
        (2 / t) * defectR F ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank (ZMod p) (V g) : ℝ)) ≤
        8 * defectR F ∧
      (∑ x : H, ∑ y : H, (spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) : ℝ)) ≤
        2 * t * defectR F := by
  have : Nonempty H := ⟨0⟩
  set N : ℝ := (Fintype.card H : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hW_exists : ∀ z : H, ∃ D : Submodule (ZMod p) (Vec i (ZMod p)),
      (∑ x : H, (Module.finrank (ZMod p) (Submodule.map D.mkQ (colSpace (cob F x (z - x)))) : ℝ)) +
        t * N * (Module.finrank (ZMod p) D : ℝ) ≤
        ∑ x : H, (Module.finrank (ZMod p) (colSpace (cob F x (z - x))) : ℝ) ∧
      ∀ S : Submodule (ZMod p) (Vec i (ZMod p)),
        (∑ x : H, (Module.finrank (ZMod p)
          (Submodule.map D.mkQ (colSpace (cob F x (z - x))) ⊓ Submodule.map D.mkQ S :
            Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ D)) : ℝ)) ≤
          t * N * (Module.finrank (ZMod p) (Submodule.map D.mkQ S) : ℝ) := fun z =>
    exists_min_subspace (fun x => colSpace (cob F x (z - x))) t
  choose W hW1 hW2 using hW_exists
  have hR_reidx : ∑ z : H, ∑ x : H, (Module.finrank (ZMod p) (colSpace (cob F x (z - x))) : ℝ) =
      defectR F := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    simp [rank_eq_finrank_colSpace]
  have hW_dim : N * (∑ z : H, (Module.finrank (ZMod p) (W z) : ℝ)) ≤ (1 / t) * defectR F := by
    have hsum1 : (∑ z : H, ∑ x : H,
        (Module.finrank (ZMod p) (Submodule.map (W z).mkQ (colSpace (cob F x (z - x)))) : ℝ)) +
        t * N * (∑ z : H, (Module.finrank (ZMod p) (W z) : ℝ)) ≤ defectR F := by
      rw [← hR_reidx, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => hW1 z
    have hnn : 0 ≤ ∑ z : H, ∑ x : H,
        (Module.finrank (ZMod p) (Submodule.map (W z).mkQ (colSpace (cob F x (z - x)))) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have htN : t * (N * ∑ z : H, (Module.finrank (ZMod p) (W z) : ℝ)) ≤ defectR F := by linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]
    linarith
  let interW : H → H → H → ℕ := fun x y k =>
    Module.finrank (ZMod p)
      (Submodule.map (W (x + y)).mkQ (colSpace (cob F x y)) ⊓
       Submodule.map (W (x + y)).mkQ (colSpace (cob F (x + k) (y - k))) :
        Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ W (x + y)))
  have hinterW_sum : ∑ k : H, ∑ x : H, ∑ y : H, (interW x y k : ℝ) ≤ t * N * defectR F := by
    have hstep1 : ∑ z : H, ∑ x' : H, ∑ x : H,
        (Module.finrank (ZMod p)
          (Submodule.map (W z).mkQ (colSpace (cob F x (z - x))) ⊓
           Submodule.map (W z).mkQ (colSpace (cob F x' (z - x'))) :
            Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ W z)) : ℝ) ≤ t * N * defectR F := by
      have h1 : ∀ z : H, ∑ x' : H, ∑ x : H,
          (Module.finrank (ZMod p)
            (Submodule.map (W z).mkQ (colSpace (cob F x (z - x))) ⊓
             Submodule.map (W z).mkQ (colSpace (cob F x' (z - x'))) :
              Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ W z)) : ℝ) ≤
          t * N * ∑ x' : H, (Module.finrank (ZMod p)
            (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) := fun z => by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x' _ => hW2 z (colSpace (cob F x' (z - x')))
      have h2 : ∑ z : H, ∑ x' : H,
          (Module.finrank (ZMod p) (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) ≤
          defectR F := by
        rw [← hR_reidx]
        refine Finset.sum_le_sum fun z _ => ?_
        have := hW1 z
        have hnn : 0 ≤ t * N * (Module.finrank (ZMod p) (W z) : ℝ) := by positivity
        linarith
      calc ∑ z : H, ∑ x' : H, ∑ x : H, _
          ≤ ∑ z : H, t * N * ∑ x' : H, (Module.finrank (ZMod p)
              (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) :=
            Finset.sum_le_sum fun z _ => h1 z
        _ = t * N * ∑ z : H, ∑ x' : H, (Module.finrank (ZMod p)
              (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ t * N * defectR F := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hreidx : (∑ k : H, ∑ x : H, ∑ y : H, (interW x y k : ℝ)) =
        ∑ z : H, ∑ x' : H, ∑ x : H,
          (Module.finrank (ZMod p)
            (Submodule.map (W z).mkQ (colSpace (cob F x (z - x))) ⊓
             Submodule.map (W z).mkQ (colSpace (cob F x' (z - x'))) :
              Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ W z)) : ℝ) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let e : (H × H) × H ≃ (H × H) × H :=
        { toFun := fun p => ((p.1.2 + p.2, p.1.2 + p.1.1), p.1.2)
          invFun := fun q => ((q.1.2 - q.2, q.2), q.1.1 - q.2)
          left_inv := fun ⟨⟨k, x⟩, y⟩ => by ext <;> dsimp <;> abel
          right_inv := fun ⟨⟨z, x'⟩, x⟩ => by ext <;> dsimp <;> abel }
      refine Fintype.sum_equiv e _ _ fun ⟨⟨k, x⟩, y⟩ => ?_
      change (interW x y k : ℝ) =
        (Module.finrank (ZMod p)
          (Submodule.map (W (x + y)).mkQ (colSpace (cob F x (x + y - x))) ⊓
           Submodule.map (W (x + y)).mkQ (colSpace (cob F (x + k) (x + y - (x + k)))) :
            Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ W (x + y))) : ℝ)
      have h1 : x + y - x = y := by abel
      have h2 : x + y - (x + k) = y - k := by abel
      rw [h1, h2]
    rw [hreidx]
    exact hstep1
  let B : H → H → H → Matrix (Fin i) (Fin j) (ZMod p) := fun k x₀ g =>
    (F (g + k) - F g) - (F (x₀ + k) - F x₀)
  have hB_eq : ∀ k x₀ g, B k x₀ g = cob F x₀ k - cob F g k := fun k x₀ g => by
    simp only [B, cob]
    abel
  have hB_sum : ∑ k : H, ∑ x₀ : H, ∑ g : H, (Matrix.rank (B k x₀ g) : ℝ) ≤ 2 * N * defectR F := by
    have hpt : ∀ k x₀ g : H, (Matrix.rank (B k x₀ g) : ℝ) ≤
        (Matrix.rank (cob F x₀ k) : ℝ) + (Matrix.rank (cob F g k) : ℝ) := fun k x₀ g => by
      rw [hB_eq]
      exact_mod_cast rank_sub_le (cob F x₀ k) (cob F g k)
    calc ∑ k : H, ∑ x₀ : H, ∑ g : H, (Matrix.rank (B k x₀ g) : ℝ)
        ≤ ∑ k : H, ∑ x₀ : H, ∑ g : H,
            ((Matrix.rank (cob F x₀ k) : ℝ) + (Matrix.rank (cob F g k) : ℝ)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun g _ =>
            hpt k x₀ g
      _ = (∑ k : H, ∑ x₀ : H, ∑ _g : H, (Matrix.rank (cob F x₀ k) : ℝ)) +
          (∑ k : H, ∑ _x₀ : H, ∑ g : H, (Matrix.rank (cob F g k) : ℝ)) := by
          simp only [Finset.sum_add_distrib]
      _ = N * defectR F + N * defectR F := by
          have h1 : (∑ k : H, ∑ x₀ : H, ∑ _g : H, (Matrix.rank (cob F x₀ k) : ℝ)) = N * defectR F := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            rfl
          have h2 : (∑ k : H, ∑ _x₀ : H, ∑ g : H, (Matrix.rank (cob F g k) : ℝ)) = N * defectR F := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            rfl
          rw [h1, h2]
      _ = 2 * N * defectR F := by ring
  let f₁ : H → ℝ := fun k => ∑ x : H, ∑ y : H, (interW x y k : ℝ)
  let f₂ : H → H → ℝ := fun k x₀ => ∑ g : H, (Matrix.rank (B k x₀ g) : ℝ)
  have hcomb_sum : ∑ p : H × H, ((1 / t) * f₁ p.1 + (N / 2) * f₂ p.1 p.2) ≤
      (Fintype.card (H × H) : ℝ) * (2 * defectR F) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib]
    have hs1 : ∑ k : H, ∑ _x₀ : H, (1 / t) * f₁ k ≤ N ^ 2 * defectR F := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      calc N * ((1 / t) * ∑ k : H, f₁ k)
          ≤ N * ((1 / t) * (t * N * defectR F)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinterW_sum (by positivity))
              (le_of_lt hNpos)
        _ = N ^ 2 * defectR F := by field_simp [ne_of_gt ht]
    have hs2 : ∑ k : H, ∑ x₀ : H, (N / 2) * f₂ k x₀ ≤ N ^ 2 * defectR F := by
      simp only [← Finset.mul_sum]
      calc (N / 2) * ∑ k : H, ∑ x₀ : H, f₂ k x₀
          ≤ (N / 2) * (2 * N * defectR F) :=
            mul_le_mul_of_nonneg_left hB_sum (by positivity)
        _ = N ^ 2 * defectR F := by ring
    have hcard : (Fintype.card (H × H) : ℝ) = N ^ 2 := by
      rw [Fintype.card_prod, Nat.cast_mul, sq]
    rw [hcard]
    linarith
  obtain ⟨⟨k, x₀⟩, hkx⟩ := exists_le_of_sum_le _ (2 * defectR F) hcomb_sum
  have hf₁_nn : 0 ≤ f₁ k := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf₂_nn : 0 ≤ f₂ k x₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf₁_le : f₁ k ≤ 2 * t * defectR F := by
    have h1 : (1 / t) * f₁ k ≤ 2 * defectR F := by
      have : 0 ≤ (N / 2) * f₂ k x₀ := by positivity
      linarith
    have h2 : f₁ k / t ≤ 2 * defectR F := by simpa [one_div, div_eq_inv_mul] using h1
    rwa [div_le_iff₀ ht, mul_right_comm] at h2
  have hf₂_le : N * f₂ k x₀ ≤ 4 * defectR F := by
    have h1 : (N / 2) * f₂ k x₀ ≤ 2 * defectR F := by
      have : 0 ≤ (1 / t) * f₁ k := by positivity
      linarith
    linarith
  let V₀ : H → Submodule (ZMod p) (Vec j (ZMod p)) := fun g => rowSpace (B k x₀ g)
  let U : H → Submodule (ZMod p) (Vec i (ZMod p)) := fun g => W g ⊔ W (-g)
  let V : H → Submodule (ZMod p) (Vec j (ZMod p)) := fun g => V₀ g ⊔ V₀ (-g)
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_⟩
  · intro g; simp only [U, neg_neg, sup_comm]
  · intro g; simp only [V, neg_neg, sup_comm]
  · have hU_le : ∑ g : H, (Module.finrank (ZMod p) (U g) : ℝ) ≤
        2 * ∑ g : H, (Module.finrank (ZMod p) (W g) : ℝ) := by
      have h1 : ∑ g : H, (Module.finrank (ZMod p) (U g) : ℝ) ≤
          ∑ g : H, ((Module.finrank (ZMod p) (W g) : ℝ) + (Module.finrank (ZMod p) (W (-g)) : ℝ)) :=
        Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (W g) (W (-g))
      rw [Finset.sum_add_distrib] at h1
      have hneg : ∑ g : H, (Module.finrank (ZMod p) (W (-g)) : ℝ) =
          ∑ g : H, (Module.finrank (ZMod p) (W g) : ℝ) :=
        Fintype.sum_equiv (Equiv.neg H) _ _ fun _ => rfl
      linarith
    calc N * ∑ g : H, (Module.finrank (ZMod p) (U g) : ℝ)
        ≤ N * (2 * ∑ g : H, (Module.finrank (ZMod p) (W g) : ℝ)) :=
          mul_le_mul_of_nonneg_left hU_le (le_of_lt hNpos)
      _ = 2 * (N * ∑ g : H, (Module.finrank (ZMod p) (W g) : ℝ)) := by ring
      _ ≤ 2 * ((1 / t) * defectR F) := mul_le_mul_of_nonneg_left hW_dim (by norm_num)
      _ = (2 / t) * defectR F := by ring
  · have hV_le : ∑ g : H, (Module.finrank (ZMod p) (V g) : ℝ) ≤ 2 * f₂ k x₀ := by
      have h1 : ∑ g : H, (Module.finrank (ZMod p) (V g) : ℝ) ≤
          ∑ g : H, ((Module.finrank (ZMod p) (V₀ g) : ℝ) + (Module.finrank (ZMod p) (V₀ (-g)) : ℝ)) :=
        Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (V₀ g) (V₀ (-g))
      rw [Finset.sum_add_distrib] at h1
      have hneg : ∑ g : H, (Module.finrank (ZMod p) (V₀ (-g)) : ℝ) =
          ∑ g : H, (Module.finrank (ZMod p) (V₀ g) : ℝ) :=
        Fintype.sum_equiv (Equiv.neg H) _ _ fun _ => rfl
      have hV0 : ∑ g : H, (Module.finrank (ZMod p) (V₀ g) : ℝ) = f₂ k x₀ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        simp [V₀, rank_eq_finrank_rowSpace]
      linarith
    calc N * ∑ g : H, (Module.finrank (ZMod p) (V g) : ℝ)
        ≤ N * (2 * f₂ k x₀) := mul_le_mul_of_nonneg_left hV_le (le_of_lt hNpos)
      _ = 2 * (N * f₂ k x₀) := by ring
      _ ≤ 2 * (4 * defectR F) := mul_le_mul_of_nonneg_left hf₂_le (by norm_num)
      _ = 8 * defectR F := by ring
  · have hpt : ∀ x y : H, spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) ≤ interW x y k := by
      intro x y
      have hmono : spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) ≤
          spnDist (cob F x y) (W (x + y)) (V₀ x ⊔ V₀ (-y)) :=
        spnDist_mono _ le_sup_left (sup_le_sup le_sup_left le_sup_right)
      refine hmono.trans ?_
      unfold spnDist
      set P := projMat (W (x + y))
      set Q := projMat (V₀ x ⊔ V₀ (-y))
      have hshift : cob F (x + k) (y - k) - cob F x y = B k x₀ x - B k x₀ (-y) := by
        unfold cob B
        have h1 : (x + k) + (y - k) = x + y := by abel
        have h2 : -y + k = -(y - k) := by abel
        rw [h1, h2, hodd (y - k), hodd y]
        abel
      have hkill : ∀ g : H, V₀ g ≤ V₀ x ⊔ V₀ (-y) → B k x₀ g * Qᵀ = 0 := by
        intro g hg
        have hT : Q * (B k x₀ g)ᵀ = 0 := by
          apply mulVecLin_injective
          apply LinearMap.ext
          intro v
          rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_zero,
            LinearMap.zero_apply, ← LinearMap.mem_ker, projMat_ker]
          exact hg ⟨v, rfl⟩
        have := congrArg Matrix.transpose hT
        simpa [Matrix.transpose_mul] using this
      have heqQ : cob F (x + k) (y - k) * Qᵀ = cob F x y * Qᵀ := by
        have h0 : (cob F (x + k) (y - k) - cob F x y) * Qᵀ = 0 := by
          rw [hshift, Matrix.sub_mul, hkill x le_sup_left, hkill (-y) le_sup_right, sub_self]
        rw [Matrix.sub_mul, sub_eq_zero] at h0
        exact h0
      have hsub : colSpace (P * cob F x y * Qᵀ) ≤
          Submodule.map P.mulVecLin (colSpace (cob F x y)) ⊓
          Submodule.map P.mulVecLin (colSpace (cob F (x + k) (y - k))) := by
        refine le_inf ?_ ?_
        · rw [← colSpace_mul_eq_map]
          exact colSpace_mul_le (P * cob F x y) Qᵀ
        · rw [← colSpace_mul_eq_map, Matrix.mul_assoc, ← heqQ, ← Matrix.mul_assoc]
          exact colSpace_mul_le (P * cob F (x + k) (y - k)) Qᵀ
      calc Matrix.rank (P * cob F x y * Qᵀ)
          ≤ Module.finrank (ZMod p)
              (Submodule.map P.mulVecLin (colSpace (cob F x y)) ⊓
               Submodule.map P.mulVecLin (colSpace (cob F (x + k) (y - k))) :
                Submodule (ZMod p) (Vec i (ZMod p))) := Submodule.finrank_mono hsub
        _ = interW x y k :=
            finrank_map_inf_eq_mkQ_of_ker P.mulVecLin (W (x + y)) (projMat_ker (W (x + y))) _ _
    calc ∑ x : H, ∑ y : H, (spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) : ℝ)
        ≤ ∑ x : H, ∑ y : H, (interW x y k : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
      _ = f₁ k := rfl
      _ ≤ 2 * t * defectR F := hf₁_le

private lemma odd_partA_merged {i j : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (A : H → Submodule (ZMod p) (Vec i (ZMod p)))
      (B : H → Submodule (ZMod p) (Vec j (ZMod p))),
      (∀ g, A (-g) = A g) ∧ (∀ g, B (-g) = B g) ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ)) ≤
        (10 / t) * defectR F ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ)) ≤
        (10 / t) * defectR F ∧
      (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)) ≤
        2 * t * defectR F ∧
      (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) ≤
        2 * t * defectR F := by
  set N : ℝ := (Fintype.card H : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hRnn : 0 ≤ defectR F := defectR_nonneg F
  obtain ⟨U₁, V₁, hU₁sym, hV₁sym, hU₁dim, hV₁dim, hUV₁⟩ := odd_partA_one_side F hodd t ht0
  let FT : H → Matrix (Fin j) (Fin i) (ZMod p) := fun x => (F x)ᵀ
  have hFTodd : ∀ x, FT (-x) = -FT x := fun x => by simp [FT, hodd x]
  have hFTcob : ∀ x y, cob FT x y = (cob F x y)ᵀ := fun x y => by
    simp [FT, cob, Matrix.transpose_add, Matrix.transpose_sub]
  have hFTdef : defectR FT = defectR F := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hFTcob, Matrix.rank_transpose]
  obtain ⟨W₂, U₂, hW₂sym, hU₂sym, hW₂dim, hU₂dim, hWU₂⟩ := odd_partA_one_side FT hFTodd t ht0
  rw [hFTdef] at hW₂dim hU₂dim hWU₂
  let A : H → Submodule (ZMod p) (Vec i (ZMod p)) := fun g => U₁ g ⊔ U₂ g
  let B : H → Submodule (ZMod p) (Vec j (ZMod p)) := fun g => V₁ g ⊔ W₂ g
  have hAsym : ∀ g, A (-g) = A g := fun g => by simp [A, hU₁sym g, hU₂sym g]
  have hBsym : ∀ g, B (-g) = B g := fun g => by simp [B, hV₁sym g, hW₂sym g]
  have h8 : 8 * defectR F ≤ (8 / t) * defectR F := by
    have : 8 ≤ 8 / t := by rw [le_div_iff₀ ht0]; nlinarith
    exact mul_le_mul_of_nonneg_right this hRnn
  refine ⟨A, B, hAsym, hBsym, ?_, ?_, ?_, ?_⟩
  · have hsup : ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) ≤
        (∑ g : H, (Module.finrank (ZMod p) (U₁ g) : ℝ)) +
        (∑ g : H, (Module.finrank (ZMod p) (U₂ g) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (U₁ g) (U₂ g)
    have hmul : N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) ≤
        N * (∑ g : H, (Module.finrank (ZMod p) (U₁ g) : ℝ)) +
        N * (∑ g : H, (Module.finrank (ZMod p) (U₂ g) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsup (le_of_lt hNpos)
      linarith
    have hU₁dim' : N * ∑ g : H, (Module.finrank (ZMod p) (U₁ g) : ℝ) ≤ (2 / t) * defectR F := hU₁dim
    have hU₂dim' : N * ∑ g : H, (Module.finrank (ZMod p) (U₂ g) : ℝ) ≤ 8 * defectR F := hU₂dim
    have hadd : (2 / t) * defectR F + (8 / t) * defectR F = (10 / t) * defectR F := by ring
    linarith
  · have hsup : ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (∑ g : H, (Module.finrank (ZMod p) (V₁ g) : ℝ)) +
        (∑ g : H, (Module.finrank (ZMod p) (W₂ g) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (V₁ g) (W₂ g)
    have hmul : N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        N * (∑ g : H, (Module.finrank (ZMod p) (V₁ g) : ℝ)) +
        N * (∑ g : H, (Module.finrank (ZMod p) (W₂ g) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsup (le_of_lt hNpos)
      linarith
    have hV₁dim' : N * ∑ g : H, (Module.finrank (ZMod p) (V₁ g) : ℝ) ≤ 8 * defectR F := hV₁dim
    have hW₂dim' : N * ∑ g : H, (Module.finrank (ZMod p) (W₂ g) : ℝ) ≤ (2 / t) * defectR F := hW₂dim
    have hadd : (2 / t) * defectR F + (8 / t) * defectR F = (10 / t) * defectR F := by ring
    linarith
  · calc ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)
        ≤ ∑ x : H, ∑ y : H, (spnDist (cob F x y) (U₂ x ⊔ U₂ y) (W₂ (x + y)) : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            exact_mod_cast spnDist_mono (cob F x y) (sup_le_sup le_sup_right le_sup_right) le_sup_right
      _ = ∑ x : H, ∑ y : H, (spnDist (cob FT x y) (W₂ (x + y)) (U₂ x ⊔ U₂ y) : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hFTcob, spnDist_transpose]
      _ ≤ 2 * t * defectR F := hWU₂
  · have hAB1 : ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A (x + y)) (B x ⊔ B y) : ℝ) ≤
        2 * t * defectR F := by
      calc ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A (x + y)) (B x ⊔ B y) : ℝ)
          ≤ ∑ x : H, ∑ y : H, (spnDist (cob F x y) (U₁ (x + y)) (V₁ x ⊔ V₁ y) : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
              exact_mod_cast spnDist_mono (cob F x y) le_sup_left (sup_le_sup le_sup_left le_sup_left)
        _ ≤ 2 * t * defectR F := hUV₁
    have heq : (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) =
        ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A (x + y)) (B x ⊔ B y) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      let e : H ≃ H :=
        { toFun := fun y => -x - y
          invFun := fun y => -x - y
          left_inv := fun y => by
            dsimp only
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
              neg_add_cancel, zero_add]
          right_inv := fun y => by
            dsimp only
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
              neg_add_cancel, zero_add] }
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have h1 : x + (-x - y) = -y := by abel
      have h2 : -x - y = -(x + y) := by abel
      simp only [e, Equiv.coe_fn_mk]
      rw [cob_odd_symm_neg_sum hodd, h1, h2, hAsym y, hBsym (x + y)]
    rw [heq]
    exact hAB1

private lemma odd_partBC_extract {i j : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht0 : 0 < t)
    (A : H → Submodule (ZMod p) (Vec i (ZMod p)))
    (B : H → Submodule (ZMod p) (Vec j (ZMod p)))
    (hAsym : ∀ g, A (-g) = A g) (hBsym : ∀ g, B (-g) = B g)
    (hAdim : (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ)) ≤
      (10 / t) * defectR F)
    (hBdim : (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ)) ≤
      (10 / t) * defectR F)
    (hAB2 : (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)) ≤
      2 * t * defectR F)
    (hAB1_perm : (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) ≤
      2 * t * defectR F) :
    ∃ (V₀ : Submodule (ZMod p) (Vec i (ZMod p)))
      (W₀ : Submodule (ZMod p) (Vec j (ZMod p)))
      (C : H → Matrix (Fin i) (Fin j) (ZMod p)),
      (Fintype.card H : ℝ) ^ 2 * (Module.finrank (ZMod p) V₀ : ℝ) ≤ (10 / t ^ 3) * defectR F ∧
      (Fintype.card H : ℝ) ^ 2 * (Module.finrank (ZMod p) W₀ : ℝ) ≤ (10 / t ^ 3) * defectR F ∧
      (∀ S : Submodule (ZMod p) (Vec i (ZMod p)),
        ∑ a : H, (Module.finrank (ZMod p)
          (Submodule.map (projMat V₀).mulVecLin (A a) ⊓
           Submodule.map (projMat V₀).mulVecLin S :
            Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) ≤
          t ^ 2 * (Fintype.card H : ℝ) * (Module.finrank (ZMod p) S : ℝ)) ∧
      (∀ S : Submodule (ZMod p) (Vec j (ZMod p)),
        ∑ a : H, (Module.finrank (ZMod p)
          (Submodule.map (projMat W₀).mulVecLin (B a) ⊓
           Submodule.map (projMat W₀).mulVecLin S :
            Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) ≤
          t ^ 2 * (Fintype.card H : ℝ) * (Module.finrank (ZMod p) S : ℝ)) ∧
      (∀ a, colSpace (C a) ≤ Submodule.map (projMat V₀).mulVecLin (A a)) ∧
      (∀ a, rowSpace (C a) ≤ Submodule.map (projMat W₀).mulVecLin (B a)) ∧
      (∑ a : H, ∑ b : H,
        (spnDist (cob (fun x => projMat V₀ * F x * (projMat W₀)ᵀ - C x) a b)
          (Submodule.map (projMat V₀).mulVecLin (A b))
          (Submodule.map (projMat W₀).mulVecLin (B (a + b))) : ℝ)) ≤ 76 * t * defectR F := by
  have : Nonempty H := ⟨0⟩
  set N : ℝ := (Fintype.card H : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hJ_exists : ∀ x y : H, ∃ J : Matrix (Fin i) (Fin j) (ZMod p),
      colSpace J ≤ A x ∧ rowSpace J ≤ B x ∧
      spnDist (cob F x y - J) (A y) (B (x + y)) ≤
        spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) +
        spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) :=
    fun x y => spn_extract (cob F x y) (A x) (A y) (B x) (B (x + y))
  choose J hJcol hJrow hJdist using hJ_exists
  have hJdist_sum : ∑ x : H, ∑ y : H, (spnDist (cob F x y - J x y) (A y) (B (x + y)) : ℝ) ≤
      4 * t * defectR F := by
    calc ∑ x : H, ∑ y : H, (spnDist (cob F x y - J x y) (A y) (B (x + y)) : ℝ)
        ≤ ∑ x : H, ∑ y : H, ((spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ) +
            (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hJdist x y
      _ = (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)) +
          (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 2 * t * defectR F + 2 * t * defectR F := add_le_add hAB2 hAB1_perm
      _ = 4 * t * defectR F := by ring
  obtain ⟨V₀, hV₀1, hV₀2⟩ := exists_min_subspace A (t ^ 2)
  obtain ⟨W₀, hW₀1, hW₀2⟩ := exists_min_subspace B (t ^ 2)
  have hV₀_dim : N ^ 2 * (Module.finrank (ZMod p) V₀ : ℝ) ≤ (10 / t ^ 3) * defectR F := by
    have hnn : 0 ≤ ∑ a : H, (Module.finrank (ZMod p) (Submodule.map V₀.mkQ (A a)) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : t ^ 2 * N * (Module.finrank (ZMod p) V₀ : ℝ) ≤
        ∑ a : H, (Module.finrank (ZMod p) (A a) : ℝ) := by linarith
    have h2 : t ^ 2 * (N ^ 2 * (Module.finrank (ZMod p) V₀ : ℝ)) ≤ (10 / t) * defectR F := by
      calc t ^ 2 * (N ^ 2 * (Module.finrank (ZMod p) V₀ : ℝ))
          = N * (t ^ 2 * N * (Module.finrank (ZMod p) V₀ : ℝ)) := by ring
        _ ≤ N * ∑ a : H, (Module.finrank (ZMod p) (A a) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
        _ ≤ (10 / t) * defectR F := hAdim
    have h3 : N ^ 2 * (Module.finrank (ZMod p) V₀ : ℝ) ≤ ((10 / t) * defectR F) / t ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos ht0)).mpr (by linarith)
    calc N ^ 2 * (Module.finrank (ZMod p) V₀ : ℝ)
        ≤ ((10 / t) * defectR F) / t ^ 2 := h3
      _ = (10 / t ^ 3) * defectR F := by field_simp [ne_of_gt ht0]
  have hW₀_dim : N ^ 2 * (Module.finrank (ZMod p) W₀ : ℝ) ≤ (10 / t ^ 3) * defectR F := by
    have hnn : 0 ≤ ∑ a : H, (Module.finrank (ZMod p) (Submodule.map W₀.mkQ (B a)) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : t ^ 2 * N * (Module.finrank (ZMod p) W₀ : ℝ) ≤
        ∑ a : H, (Module.finrank (ZMod p) (B a) : ℝ) := by linarith
    have h2 : t ^ 2 * (N ^ 2 * (Module.finrank (ZMod p) W₀ : ℝ)) ≤ (10 / t) * defectR F := by
      calc t ^ 2 * (N ^ 2 * (Module.finrank (ZMod p) W₀ : ℝ))
          = N * (t ^ 2 * N * (Module.finrank (ZMod p) W₀ : ℝ)) := by ring
        _ ≤ N * ∑ a : H, (Module.finrank (ZMod p) (B a) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
        _ ≤ (10 / t) * defectR F := hBdim
    have h3 : N ^ 2 * (Module.finrank (ZMod p) W₀ : ℝ) ≤ ((10 / t) * defectR F) / t ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos ht0)).mpr (by linarith)
    calc N ^ 2 * (Module.finrank (ZMod p) W₀ : ℝ)
        ≤ ((10 / t) * defectR F) / t ^ 2 := h3
      _ = (10 / t ^ 3) * defectR F := by field_simp [ne_of_gt ht0]
  let P₀ := projMat V₀
  let Q₀ := projMat W₀
  let Abar : H → Submodule (ZMod p) (Vec i (ZMod p)) := fun g => Submodule.map P₀.mulVecLin (A g)
  let Bbar : H → Submodule (ZMod p) (Vec j (ZMod p)) := fun g => Submodule.map Q₀.mulVecLin (B g)
  have hAbar_inter : ∀ S : Submodule (ZMod p) (Vec i (ZMod p)),
      ∑ a : H, (Module.finrank (ZMod p)
        (Abar a ⊓ Submodule.map P₀.mulVecLin S : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) ≤
        t ^ 2 * N * (Module.finrank (ZMod p) S : ℝ) := by
    intro S
    have h1 : ∀ a : H, Module.finrank (ZMod p)
        (Abar a ⊓ Submodule.map P₀.mulVecLin S : Submodule (ZMod p) (Vec i (ZMod p))) =
        Module.finrank (ZMod p)
          (Submodule.map V₀.mkQ (A a) ⊓ Submodule.map V₀.mkQ S :
            Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ V₀)) :=
      fun a => finrank_map_inf_eq_mkQ_of_ker P₀.mulVecLin V₀ (projMat_ker V₀) (A a) S
    have h2 : Module.finrank (ZMod p) (Submodule.map V₀.mkQ S) ≤ Module.finrank (ZMod p) S := by
      have := projDim_def_add_inf V₀ S; omega
    calc ∑ a : H, (Module.finrank (ZMod p)
            (Abar a ⊓ Submodule.map P₀.mulVecLin S : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ)
        = ∑ a : H, (Module.finrank (ZMod p)
            (Submodule.map V₀.mkQ (A a) ⊓ Submodule.map V₀.mkQ S :
              Submodule (ZMod p) ((Vec i (ZMod p)) ⧸ V₀)) : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_; exact_mod_cast h1 a
      _ ≤ t ^ 2 * N * (Module.finrank (ZMod p) (Submodule.map V₀.mkQ S) : ℝ) := hV₀2 S
      _ ≤ t ^ 2 * N * (Module.finrank (ZMod p) S : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
  have hBbar_inter : ∀ S : Submodule (ZMod p) (Vec j (ZMod p)),
      ∑ a : H, (Module.finrank (ZMod p)
        (Bbar a ⊓ Submodule.map Q₀.mulVecLin S : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) ≤
        t ^ 2 * N * (Module.finrank (ZMod p) S : ℝ) := by
    intro S
    have h1 : ∀ a : H, Module.finrank (ZMod p)
        (Bbar a ⊓ Submodule.map Q₀.mulVecLin S : Submodule (ZMod p) (Vec j (ZMod p))) =
        Module.finrank (ZMod p)
          (Submodule.map W₀.mkQ (B a) ⊓ Submodule.map W₀.mkQ S :
            Submodule (ZMod p) ((Vec j (ZMod p)) ⧸ W₀)) :=
      fun a => finrank_map_inf_eq_mkQ_of_ker Q₀.mulVecLin W₀ (projMat_ker W₀) (B a) S
    have h2 : Module.finrank (ZMod p) (Submodule.map W₀.mkQ S) ≤ Module.finrank (ZMod p) S := by
      have := projDim_def_add_inf W₀ S; omega
    calc ∑ a : H, (Module.finrank (ZMod p)
            (Bbar a ⊓ Submodule.map Q₀.mulVecLin S : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)
        = ∑ a : H, (Module.finrank (ZMod p)
            (Submodule.map W₀.mkQ (B a) ⊓ Submodule.map W₀.mkQ S :
              Submodule (ZMod p) ((Vec j (ZMod p)) ⧸ W₀)) : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_; exact_mod_cast h1 a
      _ ≤ t ^ 2 * N * (Module.finrank (ZMod p) (Submodule.map W₀.mkQ S) : ℝ) := hW₀2 S
      _ ≤ t ^ 2 * N * (Module.finrank (ZMod p) S : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
  let Jbar : H → H → Matrix (Fin i) (Fin j) (ZMod p) := fun a b => P₀ * J a b * Q₀ᵀ
  have hJbar_col : ∀ a b, colSpace (Jbar a b) ≤ Abar a := fun a b => by
    calc colSpace (P₀ * J a b * Q₀ᵀ)
        ≤ colSpace (P₀ * J a b) := colSpace_mul_le _ _
      _ = Submodule.map P₀.mulVecLin (colSpace (J a b)) := colSpace_mul_eq_map _ _
      _ ≤ Submodule.map P₀.mulVecLin (A a) := Submodule.map_mono (hJcol a b)
  have hJbar_row : ∀ a b, rowSpace (Jbar a b) ≤ Bbar a := fun a b => by
    have hr : rowSpace (P₀ * J a b * Q₀ᵀ) = colSpace (Q₀ * (J a b)ᵀ * P₀ᵀ) := by
      unfold rowSpace colSpace
      rw [show (P₀ * J a b * Q₀ᵀ)ᵀ = Q₀ * (J a b)ᵀ * P₀ᵀ by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
    rw [hr]
    calc colSpace (Q₀ * (J a b)ᵀ * P₀ᵀ)
        ≤ colSpace (Q₀ * (J a b)ᵀ) := colSpace_mul_le _ _
      _ = Submodule.map Q₀.mulVecLin (rowSpace (J a b)) := colSpace_mul_eq_map _ _
      _ ≤ Submodule.map Q₀.mulVecLin (B a) := Submodule.map_mono (hJrow a b)
  have hJbar_diff_pt : ∀ a b s : H,
      Matrix.rank (Jbar a b - Jbar a s) ≤
        Module.finrank (ZMod p)
          (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
            Submodule (ZMod p) (Vec i (ZMod p))) +
        Module.finrank (ZMod p)
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
            Submodule (ZMod p) (Vec j (ZMod p))) +
        spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) +
        spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) +
        spnDist (cob F a b - J a b) (A b) (B (a + b)) +
        spnDist (cob F a s - J a s) (A s) (B (a + s)) := by
    intro a b s
    set X := A b ⊔ A s ⊔ A (s - b)
    set Y := B (a + b) ⊔ B (a + s) ⊔ B (s - b)
    have hcol : colSpace (Jbar a b - Jbar a s) ≤ Abar a :=
      (colSpace_sub_le _ _).trans (sup_le (hJbar_col a b) (hJbar_col a s))
    have hrow : rowSpace (Jbar a b - Jbar a s) ≤ Bbar a :=
      (rowSpace_sub_le _ _).trans (sup_le (hJbar_row a b) (hJbar_row a s))
    have h1 := rank_le_of_colSpace_rowSpace_spnDist (Jbar a b - Jbar a s)
      (X := Submodule.map P₀.mulVecLin X) (Y := Submodule.map Q₀.mulVecLin Y) hcol hrow
    have hJdiff_mat : Jbar a b - Jbar a s = P₀ * (J a b - J a s) * Q₀ᵀ := by
      simp [Jbar, Matrix.mul_sub, Matrix.sub_mul]
    have h2 : spnDist (Jbar a b - Jbar a s) (Submodule.map P₀.mulVecLin X)
        (Submodule.map Q₀.mulVecLin Y) ≤ spnDist (J a b - J a s) X Y := by
      rw [hJdiff_mat]
      exact spnDist_proj_le (J a b - J a s) P₀ Q₀ X Y
    have hcocyc : J a b - J a s =
        (cob F b (s - b) - cob F (a + b) (s - b)) -
        ((cob F a b - J a b) - (cob F a s - J a s)) := by
      unfold cob
      have h1' : b + (s - b) = s := by abel
      have h2' : (a + b) + (s - b) = a + s := by abel
      rw [h1', h2']
      abel
    have h3 : spnDist (J a b - J a s) X Y ≤
        spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) +
        spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) +
        spnDist (cob F a b - J a b) (A b) (B (a + b)) +
        spnDist (cob F a s - J a s) (A s) (B (a + s)) := by
      rw [hcocyc]
      have ha := spnDist_sub_le (cob F b (s - b) - cob F (a + b) (s - b))
        ((cob F a b - J a b) - (cob F a s - J a s)) X Y
      have hb := spnDist_sub_le (cob F b (s - b)) (cob F (a + b) (s - b)) X Y
      have hc := spnDist_sub_le (cob F a b - J a b) (cob F a s - J a s) X Y
      have hm1 : spnDist (cob F b (s - b)) X Y ≤
          spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) :=
        spnDist_mono _ le_sup_left le_sup_right
      have hm2 : spnDist (cob F (a + b) (s - b)) X Y ≤
          spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) :=
        spnDist_mono _ le_sup_right le_sup_left
      have hm3 : spnDist (cob F a b - J a b) X Y ≤
          spnDist (cob F a b - J a b) (A b) (B (a + b)) :=
        spnDist_mono _ (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left)
      have hm4 : spnDist (cob F a s - J a s) X Y ≤
          spnDist (cob F a s - J a s) (A s) (B (a + s)) :=
        spnDist_mono _ (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left)
      omega
    omega
  have hsum_T1 : ∑ s : H, ∑ a : H, ∑ b : H,
      (Module.finrank (ZMod p)
        (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
          Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) ≤ 30 * t * N * defectR F := by
    have h1 : ∀ s b : H, ∑ a : H,
        (Module.finrank (ZMod p)
          (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
            Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) ≤
        t ^ 2 * N * ((Module.finrank (ZMod p) (A b) : ℝ) +
          (Module.finrank (ZMod p) (A s) : ℝ) + (Module.finrank (ZMod p) (A (s - b)) : ℝ)) := by
      intro s b
      refine (hAbar_inter (A b ⊔ A s ⊔ A (s - b))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : Module.finrank (ZMod p) (A b ⊔ A s ⊔ A (s - b) : Submodule (ZMod p) (Vec i (ZMod p))) ≤
          Module.finrank (ZMod p) (A b) + Module.finrank (ZMod p) (A s) +
          Module.finrank (ZMod p) (A (s - b)) := by
        have h1' := finrank_sup_le (A b ⊔ A s) (A (s - b))
        have h2' := finrank_sup_le (A b) (A s)
        omega
      exact_mod_cast hle
    have h2 : ∑ s : H, ∑ b : H, ((Module.finrank (ZMod p) (A b) : ℝ) +
        (Module.finrank (ZMod p) (A s) : ℝ) + (Module.finrank (ZMod p) (A (s - b)) : ℝ)) =
        3 * N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) := by
      simp only [Finset.sum_add_distrib]
      have ha : ∑ _s : H, ∑ b : H, (Module.finrank (ZMod p) (A b) : ℝ) =
          N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) := by simp [N]
      have hb : ∑ s : H, ∑ _b : H, (Module.finrank (ZMod p) (A s) : ℝ) =
          N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) := by simp [N, Finset.mul_sum]
      have hc : ∑ s : H, ∑ b : H, (Module.finrank (ZMod p) (A (s - b)) : ℝ) =
          N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) := by
        calc ∑ s : H, ∑ b : H, (Module.finrank (ZMod p) (A (s - b)) : ℝ)
            = ∑ _s : H, ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) :=
              Finset.sum_congr rfl fun s _ => Fintype.sum_equiv (Equiv.subLeft s) _ _ fun _ => rfl
          _ = N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ) := by simp [N]
      rw [ha, hb, hc]; ring
    calc ∑ s : H, ∑ a : H, ∑ b : H, _
        = ∑ s : H, ∑ b : H, ∑ a : H, _ :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ ≤ ∑ s : H, ∑ b : H, t ^ 2 * N * ((Module.finrank (ZMod p) (A b) : ℝ) +
            (Module.finrank (ZMod p) (A s) : ℝ) + (Module.finrank (ZMod p) (A (s - b)) : ℝ)) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => h1 s b
      _ = t ^ 2 * N * (3 * N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ)) := by
          simp only [← Finset.mul_sum, h2]
      _ = 3 * t ^ 2 * N * (N * ∑ g : H, (Module.finrank (ZMod p) (A g) : ℝ)) := by ring
      _ ≤ 3 * t ^ 2 * N * ((10 / t) * defectR F) :=
          mul_le_mul_of_nonneg_left hAdim (by positivity)
      _ = 30 * t * N * defectR F := by field_simp [ne_of_gt ht0]; ring
  have hsum_T2 : ∑ s : H, ∑ a : H, ∑ b : H,
      (Module.finrank (ZMod p)
        (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
          Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) ≤ 30 * t * N * defectR F := by
    have hreidx : (∑ s : H, ∑ a : H, ∑ b : H,
        (Module.finrank (ZMod p)
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
            Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)) =
        ∑ u : H, ∑ v : H, ∑ a : H,
          (Module.finrank (ZMod p)
            (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B u ⊔ B v ⊔ B (v - u)) :
              Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let e : (H × H) × H ≃ (H × H) × H :=
        { toFun := fun p => ((p.1.2 + p.2, p.1.2 + p.1.1), p.1.2)
          invFun := fun q => ((q.1.2 - q.2, q.2), q.1.1 - q.2)
          left_inv := fun ⟨⟨s, a⟩, b⟩ => by ext <;> dsimp <;> abel
          right_inv := fun ⟨⟨u, v⟩, a⟩ => by ext <;> dsimp <;> abel }
      refine Fintype.sum_equiv e _ _ fun ⟨⟨s, a⟩, b⟩ => ?_
      change (Module.finrank (ZMod p)
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
            Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) =
        (Module.finrank (ZMod p)
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (a + s - (a + b))) :
            Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)
      have hsub : a + s - (a + b) = s - b := by abel
      rw [hsub]
    rw [hreidx]
    have h1 : ∀ u v : H, ∑ a : H,
        (Module.finrank (ZMod p)
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B u ⊔ B v ⊔ B (v - u)) :
            Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) ≤
        t ^ 2 * N * ((Module.finrank (ZMod p) (B u) : ℝ) +
          (Module.finrank (ZMod p) (B v) : ℝ) + (Module.finrank (ZMod p) (B (v - u)) : ℝ)) := by
      intro u v
      refine (hBbar_inter (B u ⊔ B v ⊔ B (v - u))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : Module.finrank (ZMod p) (B u ⊔ B v ⊔ B (v - u) : Submodule (ZMod p) (Vec j (ZMod p))) ≤
          Module.finrank (ZMod p) (B u) + Module.finrank (ZMod p) (B v) +
          Module.finrank (ZMod p) (B (v - u)) := by
        have h1' := finrank_sup_le (B u ⊔ B v) (B (v - u))
        have h2' := finrank_sup_le (B u) (B v)
        omega
      exact_mod_cast hle
    have h2 : ∑ u : H, ∑ v : H, ((Module.finrank (ZMod p) (B u) : ℝ) +
        (Module.finrank (ZMod p) (B v) : ℝ) + (Module.finrank (ZMod p) (B (v - u)) : ℝ)) =
        3 * N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) := by
      simp only [Finset.sum_add_distrib]
      have ha : ∑ u : H, ∑ _v : H, (Module.finrank (ZMod p) (B u) : ℝ) =
          N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) := by simp [N, Finset.mul_sum]
      have hb : ∑ _u : H, ∑ v : H, (Module.finrank (ZMod p) (B v) : ℝ) =
          N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) := by simp [N]
      have hc : ∑ u : H, ∑ v : H, (Module.finrank (ZMod p) (B (v - u)) : ℝ) =
          N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) := by
        calc ∑ u : H, ∑ v : H, (Module.finrank (ZMod p) (B (v - u)) : ℝ)
            = ∑ _u : H, ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) :=
              Finset.sum_congr rfl fun u _ => Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ => rfl
          _ = N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ) := by simp [N]
      rw [ha, hb, hc]; ring
    calc ∑ u : H, ∑ v : H, ∑ a : H, _
        ≤ ∑ u : H, ∑ v : H, t ^ 2 * N * ((Module.finrank (ZMod p) (B u) : ℝ) +
            (Module.finrank (ZMod p) (B v) : ℝ) + (Module.finrank (ZMod p) (B (v - u)) : ℝ)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v
      _ = t ^ 2 * N * (3 * N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ)) := by
          simp only [← Finset.mul_sum, h2]
      _ = 3 * t ^ 2 * N * (N * ∑ g : H, (Module.finrank (ZMod p) (B g) : ℝ)) := by ring
      _ ≤ 3 * t ^ 2 * N * ((10 / t) * defectR F) :=
          mul_le_mul_of_nonneg_left hBdim (by positivity)
      _ = 30 * t * N * defectR F := by field_simp [ne_of_gt ht0]; ring
  have hsum_T3 : ∑ s : H, ∑ a : H, ∑ b : H,
      (spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) : ℝ) ≤ 2 * t * N * defectR F := by
    have hreidx : (∑ s : H, ∑ _a : H, ∑ b : H,
        (spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) : ℝ)) =
        N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Fintype.sum_equiv (Equiv.neg H) _ _ fun s => ?_
      have h1 : b + (-s) = -(s - b) := by abel
      have h2 : cob F b (-s) = cob F b (s - b) := by
        have := cob_odd_symm_neg_sum hodd b (s - b)
        have h3 : -b - (s - b) = -s := by abel
        rw [h3] at this
        exact this
      simp only [Equiv.neg_apply]
      rw [h2, h1, hAsym s, hBsym (s - b)]
    rw [hreidx]
    calc N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)
        ≤ N * (2 * t * defectR F) := mul_le_mul_of_nonneg_left hAB2 (le_of_lt hNpos)
      _ = 2 * t * N * defectR F := by ring
  have hsum_T4 : ∑ s : H, ∑ a : H, ∑ b : H,
      (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ) ≤
      2 * t * N * defectR F := by
    have hreidx : (∑ s : H, ∑ a : H, ∑ b : H,
        (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ)) =
        N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ) := by
      calc (∑ s : H, ∑ a : H, ∑ b : H,
              (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ))
          = ∑ b : H, ∑ x : H, ∑ y : H,
              (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ) := by
            rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
              ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
            let e : (H × H) × H ≃ (H × H) × H :=
              { toFun := fun p => ((p.2, p.1.2 + p.2), p.1.1 - p.2)
                invFun := fun q => ((q.2 + q.1.1, q.1.2 - q.1.1), q.1.1)
                left_inv := fun ⟨⟨s, a⟩, b⟩ => by ext <;> dsimp <;> abel
                right_inv := fun ⟨⟨b, x⟩, y⟩ => by ext <;> dsimp <;> abel }
            refine Fintype.sum_equiv e _ _ fun ⟨⟨s, a⟩, b⟩ => ?_
            have h1 : (a + b) + (s - b) = a + s := by abel
            simp only [e, Equiv.coe_fn_mk, h1]
        _ = N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ) := by
            simp [N]
    rw [hreidx]
    calc N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)
        ≤ N * (2 * t * defectR F) := mul_le_mul_of_nonneg_left hAB1_perm (le_of_lt hNpos)
      _ = 2 * t * N * defectR F := by ring
  have hsum_T5 : ∑ _s : H, ∑ a : H, ∑ b : H,
      (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ) ≤ 4 * t * N * defectR F := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc N * ∑ a : H, ∑ b : H, (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ)
        ≤ N * (4 * t * defectR F) := mul_le_mul_of_nonneg_left hJdist_sum (le_of_lt hNpos)
      _ = 4 * t * N * defectR F := by ring
  have hsum_T6 : ∑ s : H, ∑ a : H, ∑ _b : H,
      (spnDist (cob F a s - J a s) (A s) (B (a + s)) : ℝ) ≤ 4 * t * N * defectR F := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    calc N * ∑ a : H, ∑ s : H, (spnDist (cob F a s - J a s) (A s) (B (a + s)) : ℝ)
        ≤ N * (4 * t * defectR F) := mul_le_mul_of_nonneg_left hJdist_sum (le_of_lt hNpos)
      _ = 4 * t * N * defectR F := by ring
  have hJbar_tot : ∑ s : H, ∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s) : ℝ) ≤
      N * (72 * t * defectR F) := by
    have hsum_le : ∑ s : H, ∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s) : ℝ) ≤
        (∑ s : H, ∑ a : H, ∑ b : H,
          (Module.finrank (ZMod p)
            (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
              Submodule (ZMod p) (Vec i (ZMod p))) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ b : H,
          (Module.finrank (ZMod p)
            (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
              Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ b : H,
          (spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ b : H,
          (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ)) +
        (∑ _s : H, ∑ a : H, ∑ b : H,
          (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ _b : H,
          (spnDist (cob F a s - J a s) (A s) (B (a + s)) : ℝ)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        by exact_mod_cast hJbar_diff_pt a b s
    linarith
  obtain ⟨s₀, hs₀⟩ := exists_le_of_sum_le
    (fun s => ∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s) : ℝ))
    (72 * t * defectR F) hJbar_tot
  let C : H → Matrix (Fin i) (Fin j) (ZMod p) := fun a => Jbar a s₀
  refine ⟨V₀, W₀, C, hV₀_dim, hW₀_dim, hAbar_inter, hBbar_inter,
    fun a => hJbar_col a s₀, fun a => hJbar_row a s₀, ?_⟩
  have hFtilde_spn : ∀ a b : H,
      spnDist (cob (fun x => P₀ * F x * Q₀ᵀ - C x) a b) (Abar b) (Bbar (a + b)) ≤
        spnDist (cob F a b - J a b) (A b) (B (a + b)) + Matrix.rank (Jbar a b - Jbar a s₀) := by
    intro a b
    have hdecomp : cob (fun x => P₀ * F x * Q₀ᵀ - C x) a b =
        (P₀ * (cob F a b - J a b) * Q₀ᵀ + (Jbar a b - Jbar a s₀)) + (-C b + C (a + b)) := by
      simp only [cob, Jbar, C, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hdecomp]
    have h1 := spnDist_add_le (P₀ * (cob F a b - J a b) * Q₀ᵀ + (Jbar a b - Jbar a s₀))
      (-C b + C (a + b)) (Abar b) (Bbar (a + b))
    have h2 := spnDist_add_le (P₀ * (cob F a b - J a b) * Q₀ᵀ) (Jbar a b - Jbar a s₀)
      (Abar b) (Bbar (a + b))
    have h3 := spnDist_add_le (-C b) (C (a + b)) (Abar b) (Bbar (a + b))
    have hz1 : spnDist (-C b) (Abar b) (Bbar (a + b)) = 0 :=
      spnDist_eq_zero_of_colSpace_le _ (by rw [colSpace_neg_eq]; exact hJbar_col b s₀) _
    have hz2 : spnDist (C (a + b)) (Abar b) (Bbar (a + b)) = 0 :=
      spnDist_eq_zero_of_rowSpace_le _ _ (hJbar_row (a + b) s₀)
    have hp1 : spnDist (P₀ * (cob F a b - J a b) * Q₀ᵀ) (Abar b) (Bbar (a + b)) ≤
        spnDist (cob F a b - J a b) (A b) (B (a + b)) :=
      spnDist_proj_le _ P₀ Q₀ (A b) (B (a + b))
    have hp2 : spnDist (Jbar a b - Jbar a s₀) (Abar b) (Bbar (a + b)) ≤
        Matrix.rank (Jbar a b - Jbar a s₀) := spnDist_le_rank _ _ _
    omega
  calc ∑ a : H, ∑ b : H,
        (spnDist (cob (fun x => P₀ * F x * Q₀ᵀ - C x) a b) (Abar b) (Bbar (a + b)) : ℝ)
      ≤ ∑ a : H, ∑ b : H, ((spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ) +
          (Matrix.rank (Jbar a b - Jbar a s₀) : ℝ)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          exact_mod_cast hFtilde_spn a b
    _ = (∑ a : H, ∑ b : H, (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ)) +
        (∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s₀) : ℝ)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 4 * t * defectR F + 72 * t * defectR F := add_le_add hJdist_sum hs₀
    _ = 76 * t * defectR F := by ring

private lemma odd_one_step_contraction (hp5 : 5 ≤ p) {i j : ℕ} {H : Type}
    [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ F₁ : H → Matrix (Fin i) (Fin j) (ZMod p),
      (∀ x, F₁ (-x) = -F₁ x) ∧
      (Fintype.card H : ℝ) * (∑ x : H, (Matrix.rank (F x - F₁ x) : ℝ)) ≤
        (30 / t ^ 3) * defectR F ∧
      defectR F₁ ≤ 638 * t * defectR F := by
  set N : ℝ := (Fintype.card H : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hRnn : 0 ≤ defectR F := defectR_nonneg F
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  set half : ZMod p := (2 : ZMod p)⁻¹
  have hhalf_ne : half ≠ 0 := inv_ne_zero h2ne
  obtain ⟨A, B, hAsym, hBsym, hAdim, hBdim, hAB2, hAB1_perm⟩ :=
    odd_partA_merged F hodd t ht0 ht1
  obtain ⟨V₀, W₀, C, hV₀_dim, hW₀_dim, hAbar_inter, hBbar_inter, hCcol, hCrow, hFtilde_sum⟩ :=
    odd_partBC_extract F hodd t ht0 A B hAsym hBsym hAdim hBdim hAB2 hAB1_perm
  let P₀ := projMat V₀
  let Q₀ := projMat W₀
  let Abar : H → Submodule (ZMod p) (Vec i (ZMod p)) := fun g => Submodule.map P₀.mulVecLin (A g)
  let Bbar : H → Submodule (ZMod p) (Vec j (ZMod p)) := fun g => Submodule.map Q₀.mulVecLin (B g)
  have hAbar_sym : ∀ g, Abar (-g) = Abar g := fun g => by simp [Abar, hAsym g]
  have hBbar_sym : ∀ g, Bbar (-g) = Bbar g := fun g => by simp [Bbar, hBsym g]
  let Ftilde : H → Matrix (Fin i) (Fin j) (ZMod p) := fun a => P₀ * F a * Q₀ᵀ - C a
  let F₁ : H → Matrix (Fin i) (Fin j) (ZMod p) := fun a => half • (Ftilde a - Ftilde (-a))
  have hF₁_odd : ∀ a, F₁ (-a) = -F₁ a := fun a => by
    simp only [F₁, neg_neg, ← smul_neg, neg_sub]
  have hC_odd_eq : ∀ a, F₁ a = P₀ * F a * Q₀ᵀ - half • (C a - C (-a)) := fun a => by
    have h2 : half + half = (1 : ZMod p) := by
      have : (2 : ZMod p) * half = 1 := mul_inv_cancel₀ h2ne
      rw [two_mul] at this
      exact this
    have hPF : P₀ * F (-a) * Q₀ᵀ = -(P₀ * F a * Q₀ᵀ) := by
      rw [hodd a, Matrix.mul_neg, Matrix.neg_mul]
    simp only [F₁, Ftilde, hPF]
    have hsplit : (P₀ * F a * Q₀ᵀ - C a) - (-(P₀ * F a * Q₀ᵀ) - C (-a)) =
        (P₀ * F a * Q₀ᵀ + P₀ * F a * Q₀ᵀ) - (C a - C (-a)) := by abel
    rw [hsplit, smul_sub, smul_add, ← add_smul, h2, one_smul]
  refine ⟨F₁, hF₁_odd, ?_, ?_⟩
  · have hdist_pt : ∀ a : H, Matrix.rank (F a - F₁ a) ≤
        Module.finrank (ZMod p) V₀ + Module.finrank (ZMod p) W₀ +
        Module.finrank (ZMod p) (A a) := by
      intro a
      have hdecomp : F a - F₁ a =
          (1 - P₀) * F a + P₀ * F a * (1 - Q₀)ᵀ + half • (C a - C (-a)) := by
        rw [hC_odd_eq a, Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub,
          Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one]
        abel
      rw [hdecomp]
      have h1 : Matrix.rank ((1 - P₀) * F a) ≤ Module.finrank (ZMod p) V₀ :=
        (rank_mul_le_left _ _).trans (le_of_eq (rank_one_sub_projMat V₀))
      have h2 : Matrix.rank (P₀ * F a * (1 - Q₀)ᵀ) ≤ Module.finrank (ZMod p) W₀ :=
        (rank_mul_le_right _ _).trans
          (by rw [Matrix.rank_transpose]; exact le_of_eq (rank_one_sub_projMat W₀))
      have h3 : Matrix.rank (half • (C a - C (-a))) ≤ Module.finrank (ZMod p) (A a) := by
        have hcol : colSpace (half • (C a - C (-a))) ≤ Abar a := by
          refine (colSpace_smul_le _ _).trans ((colSpace_sub_le _ _).trans ?_)
          exact sup_le (hCcol a) (by rw [← hAbar_sym a]; exact hCcol (-a))
        calc Matrix.rank (half • (C a - C (-a)))
            ≤ Module.finrank (ZMod p) (Abar a) := Submodule.finrank_mono hcol
          _ = Module.finrank (ZMod p) (Submodule.map V₀.mkQ (A a)) :=
              finrank_map_eq_mkQ_of_ker P₀.mulVecLin V₀ (projMat_ker V₀) (A a)
          _ ≤ Module.finrank (ZMod p) (A a) := by
              have := projDim_def_add_inf V₀ (A a); omega
      have ha := rank_add_le ((1 - P₀) * F a + P₀ * F a * (1 - Q₀)ᵀ) (half • (C a - C (-a)))
      have hb := rank_add_le ((1 - P₀) * F a) (P₀ * F a * (1 - Q₀)ᵀ)
      omega
    have h10 : (10 / t) * defectR F ≤ (10 / t ^ 3) * defectR F := by
      have : 10 / t ≤ 10 / t ^ 3 := by
        rw [div_le_div_iff₀ ht0 (pow_pos ht0 3)]
        have : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
        nlinarith
      exact mul_le_mul_of_nonneg_right this hRnn
    calc N * ∑ a : H, (Matrix.rank (F a - F₁ a) : ℝ)
        ≤ N * ∑ a : H, ((Module.finrank (ZMod p) V₀ : ℝ) + (Module.finrank (ZMod p) W₀ : ℝ) +
            (Module.finrank (ZMod p) (A a) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => by exact_mod_cast hdist_pt a) (le_of_lt hNpos)
      _ = N ^ 2 * (Module.finrank (ZMod p) V₀ : ℝ) + N ^ 2 * (Module.finrank (ZMod p) W₀ : ℝ) +
          N * ∑ a : H, (Module.finrank (ZMod p) (A a) : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (10 / t ^ 3) * defectR F + (10 / t ^ 3) * defectR F + (10 / t) * defectR F := by
          exact add_le_add (add_le_add hV₀_dim hW₀_dim) hAdim
      _ ≤ (10 / t ^ 3) * defectR F + (10 / t ^ 3) * defectR F + (10 / t ^ 3) * defectR F := by
          exact add_le_add le_rfl h10
      _ = (30 / t ^ 3) * defectR F := by ring
  · have hF₁_spn_base : ∑ a : H, ∑ b : H,
        (spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) : ℝ) ≤ 152 * t * defectR F := by
      have hpt : ∀ a b : H, spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) ≤
          spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) +
          spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) := by
        intro a b
        have hcob : cob F₁ a b = half • (cob Ftilde a b - cob Ftilde (-a) (-b)) := by
          simp only [cob, F₁, ← smul_add, ← smul_sub]
          congr 1
          have h1 : -(a + b) = -a + -b := by abel
          rw [h1]
          abel
        rw [hcob, spnDist_smul hhalf_ne]
        have hneg : -a + -b = -(a + b) := by abel
        rw [hneg, hAbar_sym b, hBbar_sym (a + b)]
        exact spnDist_sub_le _ _ _ _
      have hneg_sum : (∑ a : H, ∑ b : H,
          (spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) : ℝ)) =
          ∑ a : H, ∑ b : H, (spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ) := by
        refine Fintype.sum_equiv (Equiv.neg H) _ _ fun a => ?_
        exact Fintype.sum_equiv (Equiv.neg H) _ _ fun b => rfl
      calc ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) : ℝ)
          ≤ ∑ a : H, ∑ b : H, ((spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ) +
              (spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) : ℝ)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by exact_mod_cast hpt a b
        _ = (∑ a : H, ∑ b : H, (spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ)) +
            (∑ a : H, ∑ b : H, (spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) : ℝ)) := by
            simp only [Finset.sum_add_distrib]
        _ = 2 * ∑ a : H, ∑ b : H, (spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ) := by
            rw [hneg_sum]; ring
        _ ≤ 2 * (76 * t * defectR F) := mul_le_mul_of_nonneg_left hFtilde_sum (by norm_num)
        _ = 152 * t * defectR F := by ring
    have hs_ab : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ) ≤
        152 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ)) =
          ∑ x : H, ∑ y : H, (spnDist (cob F₁ x y) (Abar y) (Bbar (x + y)) : ℝ) := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let e : H × H ≃ H × H :=
          { toFun := fun p => (-p.1 - p.2, p.1)
            invFun := fun q => (q.2, -q.1 - q.2)
            left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp only; abel)
            right_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp only; abel) rfl }
        refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => ?_
        have h1 : (-a - b) + a = -b := by abel
        have h2 : cob F₁ (-a - b) a = cob F₁ a b := by
          rw [cob_odd_comm, cob_odd_symm_neg_sum hF₁_odd]
        simp only [e, Equiv.coe_fn_mk]
        rw [h1, h2, hBbar_sym b]
      rw [heq]; exact hF₁_spn_base
    have hs_cb : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ) ≤
        152 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ)) =
          ∑ x : H, ∑ y : H, (spnDist (cob F₁ x y) (Abar y) (Bbar (x + y)) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        let e : H ≃ H :=
          { toFun := fun b => -a - b
            invFun := fun y => -a - y
            left_inv := fun b => by
              dsimp only
              rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
                neg_add_cancel, zero_add]
            right_inv := fun y => by
              dsimp only
              rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
                neg_add_cancel, zero_add] }
        refine Fintype.sum_equiv e _ _ fun b => ?_
        have h1 : a + (-a - b) = -b := by abel
        simp only [e, Equiv.coe_fn_mk]
        rw [cob_odd_symm_neg_sum hF₁_odd, h1, hBbar_sym b]
      rw [heq]; exact hF₁_spn_base
    have hs_ac : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ) ≤
        152 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ)) =
          ∑ x : H, ∑ y : H, (spnDist (cob F₁ x y) (Abar y) (Bbar (x + y)) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        have h1 : -a - b = -(b + a) := by abel
        rw [cob_odd_comm F₁ b a, h1, hBbar_sym (b + a)]
      rw [heq]; exact hF₁_spn_base
    have hs_bc : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ) ≤
        152 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ)) =
          ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have h1 : -a - b = -(a + b) := by abel
        rw [h1, hBbar_sym (a + b)]
      rw [heq]; exact hF₁_spn_base
    have hi_A : ∑ a : H, ∑ b : H,
        (Module.finrank (ZMod p) (Abar a ⊓ Abar b : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) ≤
        10 * t * defectR F := by
      calc ∑ a : H, ∑ b : H,
            (Module.finrank (ZMod p) (Abar a ⊓ Abar b : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ)
          = ∑ b : H, ∑ a : H,
            (Module.finrank (ZMod p) (Abar a ⊓ Abar b : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) :=
            Finset.sum_comm
        _ ≤ ∑ b : H, t ^ 2 * N * (Module.finrank (ZMod p) (A b) : ℝ) :=
            Finset.sum_le_sum fun b _ => hAbar_inter (A b)
        _ = t ^ 2 * (N * ∑ b : H, (Module.finrank (ZMod p) (A b) : ℝ)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ t ^ 2 * ((10 / t) * defectR F) := mul_le_mul_of_nonneg_left hAdim (by positivity)
        _ = 10 * t * defectR F := by field_simp [ne_of_gt ht0]
    have hi_Ac : ∑ a : H, ∑ b : H,
        (Module.finrank (ZMod p)
          (Abar a ⊓ Abar (-a - b) : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) ≤
        10 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H,
          (Module.finrank (ZMod p)
            (Abar a ⊓ Abar (-a - b) : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ)) =
          ∑ a : H, ∑ c : H,
            (Module.finrank (ZMod p) (Abar a ⊓ Abar c : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Fintype.sum_equiv (Equiv.subLeft (-a)) _ _ fun _ => rfl
      rw [heq]; exact hi_A
    have hi_Bc : ∑ a : H, ∑ b : H,
        (Module.finrank (ZMod p)
          (Bbar b ⊓ Bbar (-a - b) : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) ≤
        10 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H,
          (Module.finrank (ZMod p)
            (Bbar b ⊓ Bbar (-a - b) : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)) =
          ∑ c : H, ∑ b : H,
            (Module.finrank (ZMod p) (Bbar b ⊓ Bbar c : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) := by
        rw [Finset.sum_comm]
        calc ∑ b : H, ∑ a : H,
              (Module.finrank (ZMod p)
                (Bbar b ⊓ Bbar (-a - b) : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)
            = ∑ b : H, ∑ c : H,
              (Module.finrank (ZMod p)
                (Bbar b ⊓ Bbar c : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              let e : H ≃ H :=
                { toFun := fun a => -a - b
                  invFun := fun c => -c - b
                  left_inv := fun a => by
                    dsimp only
                    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_assoc, add_neg_cancel, add_zero]
                  right_inv := fun c => by
                    dsimp only
                    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_assoc, add_neg_cancel, add_zero] }
              exact Fintype.sum_equiv e _ _ fun _ => rfl
          _ = ∑ c : H, ∑ b : H,
              (Module.finrank (ZMod p)
                (Bbar b ⊓ Bbar c : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) := Finset.sum_comm
      rw [heq]
      calc ∑ c : H, ∑ b : H,
            (Module.finrank (ZMod p) (Bbar b ⊓ Bbar c : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)
          ≤ ∑ c : H, t ^ 2 * N * (Module.finrank (ZMod p) (B c) : ℝ) :=
            Finset.sum_le_sum fun c _ => hBbar_inter (B c)
        _ = t ^ 2 * (N * ∑ c : H, (Module.finrank (ZMod p) (B c) : ℝ)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ t ^ 2 * ((10 / t) * defectR F) := mul_le_mul_of_nonneg_left hBdim (by positivity)
        _ = 10 * t * defectR F := by field_simp [ne_of_gt ht0]
    have hpt_all : ∀ a b : H, (Matrix.rank (cob F₁ a b) : ℝ) ≤
        (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ) +
        (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ) +
        (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ) +
        (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ) +
        (Module.finrank (ZMod p) (Abar a ⊓ Abar (-a - b) : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) +
        (Module.finrank (ZMod p) (Abar a ⊓ Abar b : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ) +
        (Module.finrank (ZMod p) (Bbar b ⊓ Bbar (-a - b) : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ) :=
      fun a b => by
        exact_mod_cast rank_le_four_spnDist (cob F₁ a b) (Abar a) (Abar b) (Abar (-a - b))
          (Bbar b) (Bbar (-a - b))
    have hsum_all : defectR F₁ ≤
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ)) +
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ)) +
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ)) +
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ)) +
        (∑ a : H, ∑ b : H, (Module.finrank (ZMod p)
          (Abar a ⊓ Abar (-a - b) : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ)) +
        (∑ a : H, ∑ b : H, (Module.finrank (ZMod p)
          (Abar a ⊓ Abar b : Submodule (ZMod p) (Vec i (ZMod p))) : ℝ)) +
        (∑ a : H, ∑ b : H, (Module.finrank (ZMod p)
          (Bbar b ⊓ Bbar (-a - b) : Submodule (ZMod p) (Vec j (ZMod p))) : ℝ)) := by
      unfold defectR
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt_all a b
    linarith

private lemma odd_stability (hp5 : 5 ≤ p) {i j : ℕ} {H : Type}
    [AddCommGroup H] [Fintype H] :
    ∀ (d : ℕ) (F : H → Matrix (Fin i) (Fin j) (ZMod p)),
      (∀ x, F (-x) = -F x) → defectNat F ≤ d →
      ∃ L : H →+ Matrix (Fin i) (Fin j) (ZMod p),
        (Fintype.card H : ℝ) * (∑ x : H, (Matrix.rank (F x - L x) : ℝ)) ≤
          (60 * (1500 : ℝ) ^ 3) * defectR F := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro F hodd hd
    by_cases h0 : defectNat F = 0
    · have hzero : ∀ x y : H, cob F x y = 0 := by
        intro x y
        have hsum0 : ∑ a : H, ∑ b : H, Matrix.rank (cob F a b) = 0 := h0
        have hx0 : ∑ b : H, Matrix.rank (cob F x b) = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum0) x (Finset.mem_univ x)
        have hxy0 : Matrix.rank (cob F x y) = 0 :=
          (Finset.sum_eq_zero_iff.mp hx0) y (Finset.mem_univ y)
        exact (rank_eq_zero_iff _).mp hxy0
      have hadd : ∀ x y : H, F (x + y) = F x + F y := by
        intro x y
        have h := hzero x y
        unfold cob at h
        exact (sub_eq_zero.mp h).symm
      have hF0 : F 0 = 0 := by
        have h := hadd 0 0
        simpa using h.symm
      let L : H →+ Matrix (Fin i) (Fin j) (ZMod p) :=
        { toFun := F
          map_zero' := hF0
          map_add' := hadd }
      refine ⟨L, ?_⟩
      have hRnn : 0 ≤ defectR F := defectR_nonneg F
      have hL : ∀ x : H, F x - L x = 0 := fun x => sub_self (F x)
      simp only [hL, Matrix.rank_zero, Nat.cast_zero, Finset.sum_const_zero, mul_zero]
      positivity
    · have hpos : 0 < defectNat F := Nat.pos_of_ne_zero h0
      obtain ⟨F₁, hF₁odd, hdist, hcontr⟩ :=
        odd_one_step_contraction hp5 F hodd (1 / 1500 : ℝ) (by norm_num) (by norm_num)
      have hhalf : defectR F₁ ≤ (1 / 2 : ℝ) * defectR F := by
        have hRnn : 0 ≤ defectR F := defectR_nonneg F
        linarith
      have hlt_nat : defectNat F₁ < d := by
        have hR : (defectNat F₁ : ℝ) ≤ (1 / 2 : ℝ) * (defectNat F : ℝ) := by
          simpa [defectNat_cast] using hhalf
        have hposR : (0 : ℝ) < (defectNat F : ℝ) := by exact_mod_cast hpos
        have hltR : (defectNat F₁ : ℝ) < (defectNat F : ℝ) := by linarith
        have hltF : defectNat F₁ < defectNat F := by exact_mod_cast hltR
        omega
      obtain ⟨L, hL⟩ := ih (defectNat F₁) hlt_nat F₁ hF₁odd le_rfl
      refine ⟨L, ?_⟩
      have htri : ∑ x : H, (Matrix.rank (F x - L x) : ℝ) ≤
          (∑ x : H, (Matrix.rank (F x - F₁ x) : ℝ)) +
          (∑ x : H, (Matrix.rank (F₁ x - L x) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have hsub : F x - L x = (F x - F₁ x) + (F₁ x - L x) := by abel
        rw [hsub]
        exact_mod_cast rank_add_le (F x - F₁ x) (F₁ x - L x)
      have hNnn : (0 : ℝ) ≤ (Fintype.card H : ℝ) := Nat.cast_nonneg _
      have hdist' : (Fintype.card H : ℝ) * ∑ x : H, (Matrix.rank (F x - F₁ x) : ℝ) ≤
          (30 * (1500 : ℝ) ^ 3) * defectR F := by
        have : (30 / (1 / 1500 : ℝ) ^ 3) = 30 * (1500 : ℝ) ^ 3 := by norm_num
        rwa [this] at hdist
      calc (Fintype.card H : ℝ) * ∑ x : H, (Matrix.rank (F x - L x) : ℝ)
          ≤ (Fintype.card H : ℝ) * ((∑ x : H, (Matrix.rank (F x - F₁ x) : ℝ)) +
              (∑ x : H, (Matrix.rank (F₁ x - L x) : ℝ))) :=
            mul_le_mul_of_nonneg_left htri hNnn
        _ = (Fintype.card H : ℝ) * (∑ x : H, (Matrix.rank (F x - F₁ x) : ℝ)) +
            (Fintype.card H : ℝ) * (∑ x : H, (Matrix.rank (F₁ x - L x) : ℝ)) := by ring
        _ ≤ (30 * (1500 : ℝ) ^ 3) * defectR F + (60 * (1500 : ℝ) ^ 3) * defectR F₁ := by
            exact add_le_add hdist' hL
        _ ≤ (30 * (1500 : ℝ) ^ 3) * defectR F +
            (60 * (1500 : ℝ) ^ 3) * ((1 / 2 : ℝ) * defectR F) := by
            have hmul : (60 * (1500 : ℝ) ^ 3) * defectR F₁ ≤
                (60 * (1500 : ℝ) ^ 3) * ((1 / 2 : ℝ) * defectR F) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
            linarith
        _ = (60 * (1500 : ℝ) ^ 3) * defectR F := by ring

private lemma even_part_bound (hp5 : 5 ≤ p) {i j : ℕ} {H : Type}
    [AddCommGroup H] [Fintype H] (F : H → Matrix (Fin i) (Fin j) (ZMod p)) :
    (Fintype.card H : ℝ) * ∑ y : H, (Matrix.rank ((2 : ZMod p)⁻¹ • (F y + F (-y))) : ℝ) ≤
      4 * defectR F := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  let Feven : H → Matrix (Fin i) (Fin j) (ZMod p) := fun x => (2 : ZMod p)⁻¹ • (F x + F (-x))
  have hpt : ∀ x y : H, Matrix.rank (Feven y) ≤
      Matrix.rank (cob F x y) + Matrix.rank (cob F (-x) (-y)) +
      Matrix.rank (cob F (x + y) (-y)) + Matrix.rank (cob F (-x - y) y) := by
    intro x y
    have h4eq : (4 : ZMod p) • Feven y =
        (cob F x y + cob F (-x) (-y)) + (cob F (x + y) (-y) + cob F (-x - y) y) := by
      have h4half : (4 : ZMod p) * (2 : ZMod p)⁻¹ = 2 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
      have hlhs : (4 : ZMod p) • Feven y = (F y + F (-y)) + (F y + F (-y)) := by
        simp only [Feven, smul_smul, h4half, two_smul]
      rw [hlhs]
      unfold cob
      have h1 : -x + -y = -(x + y) := by abel
      have h2 : (x + y) + -y = x := by abel
      have h3 : (-x - y) + y = -x := by abel
      have h4 : -x - y = -(x + y) := by abel
      rw [h1, h2, h3, h4]
      abel
    rw [← rank_smul_eq h4ne (Feven y), h4eq]
    have ha := rank_add_le (cob F x y + cob F (-x) (-y))
      (cob F (x + y) (-y) + cob F (-x - y) y)
    have hb := rank_add_le (cob F x y) (cob F (-x) (-y))
    have hc := rank_add_le (cob F (x + y) (-y)) (cob F (-x - y) y)
    omega
  have hs1 : ∑ x : H, ∑ y : H, (Matrix.rank (cob F (-x) (-y)) : ℝ) = defectR F := by
    refine Fintype.sum_equiv (Equiv.neg H) _ _ fun x => ?_
    exact Fintype.sum_equiv (Equiv.neg H) _ _ fun y => rfl
  have hs2 : ∑ x : H, ∑ y : H, (Matrix.rank (cob F (x + y) (-y)) : ℝ) = defectR F := by
    unfold defectR
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : H × H ≃ H × H :=
      { toFun := fun p => (p.1 + p.2, -p.2)
        invFun := fun q => (q.1 + q.2, -q.2)
        left_inv := fun ⟨x, y⟩ => by ext <;> (dsimp; abel)
        right_inv := fun ⟨u, v⟩ => by ext <;> (dsimp; abel) }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hs3 : ∑ x : H, ∑ y : H, (Matrix.rank (cob F (-x - y) y) : ℝ) = defectR F := by
    unfold defectR
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : H × H ≃ H × H :=
      { toFun := fun p => (-p.1 - p.2, p.2)
        invFun := fun q => (-q.1 - q.2, q.2)
        left_inv := fun ⟨x, y⟩ => Prod.ext (by
          dsimp only
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_assoc, add_neg_cancel, add_zero]) rfl
        right_inv := fun ⟨u, v⟩ => Prod.ext (by
          dsimp only
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_assoc, add_neg_cancel, add_zero]) rfl }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  calc (Fintype.card H : ℝ) * ∑ y : H, (Matrix.rank (Feven y) : ℝ)
      = ∑ _x : H, ∑ y : H, (Matrix.rank (Feven y) : ℝ) := by simp
    _ ≤ ∑ x : H, ∑ y : H,
          ((Matrix.rank (cob F x y) : ℝ) + (Matrix.rank (cob F (-x) (-y)) : ℝ) +
           (Matrix.rank (cob F (x + y) (-y)) : ℝ) + (Matrix.rank (cob F (-x - y) y) : ℝ)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
    _ = defectR F +
        (∑ x : H, ∑ y : H, (Matrix.rank (cob F (-x) (-y)) : ℝ)) +
        (∑ x : H, ∑ y : H, (Matrix.rank (cob F (x + y) (-y)) : ℝ)) +
        (∑ x : H, ∑ y : H, (Matrix.rank (cob F (-x - y) y) : ℝ)) := by
        simp only [Finset.sum_add_distrib]; rfl
    _ = 4 * defectR F := by rw [hs1, hs2, hs3]; ring

private lemma full_stability (hp5 : 5 ≤ p) {i j : ℕ} {H : Type}
    [AddCommGroup H] [Fintype H] (F : H → Matrix (Fin i) (Fin j) (ZMod p)) :
    ∃ L : H →+ Matrix (Fin i) (Fin j) (ZMod p),
      (Fintype.card H : ℝ) * (∑ x : H, (Matrix.rank (F x - L x) : ℝ)) ≤
        (120 * (1500 : ℝ) ^ 3 + 4) * defectR F := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  set half : ZMod p := (2 : ZMod p)⁻¹
  have hhalf_ne : half ≠ 0 := inv_ne_zero h2ne
  have h2half : half + half = (1 : ZMod p) := by
    have : (2 : ZMod p) * half = 1 := mul_inv_cancel₀ h2ne
    rw [two_mul] at this
    exact this
  let Fodd : H → Matrix (Fin i) (Fin j) (ZMod p) := fun x => half • (F x - F (-x))
  let Feven : H → Matrix (Fin i) (Fin j) (ZMod p) := fun x => half • (F x + F (-x))
  have hsplit : ∀ x, F x = Fodd x + Feven x := fun x => by
    simp only [Fodd, Feven, ← smul_add]
    have h1 : (F x - F (-x)) + (F x + F (-x)) = F x + F x := by abel
    rw [h1, smul_add, ← add_smul, h2half, one_smul]
  have hFodd_odd : ∀ x, Fodd (-x) = -Fodd x := fun x => by
    simp only [Fodd, neg_neg, ← smul_neg, neg_sub]
  have hodd_def : defectR Fodd ≤ 2 * defectR F := by
    have hpt : ∀ x y : H, Matrix.rank (cob Fodd x y) ≤
        Matrix.rank (cob F x y) + Matrix.rank (cob F (-x) (-y)) := by
      intro x y
      have h1 : cob Fodd x y = half • (cob F x y - cob F (-x) (-y)) := by
        simp only [cob, Fodd, ← smul_add, ← smul_sub]
        congr 1
        have hneg : -(x + y) = -x + -y := by abel
        rw [hneg]
        abel
      rw [h1, rank_smul_eq hhalf_ne]
      exact rank_sub_le _ _
    have hneg_sum : ∑ x : H, ∑ y : H, (Matrix.rank (cob F (-x) (-y)) : ℝ) = defectR F := by
      refine Fintype.sum_equiv (Equiv.neg H) _ _ fun x => ?_
      exact Fintype.sum_equiv (Equiv.neg H) _ _ fun y => rfl
    calc defectR Fodd
        ≤ ∑ x : H, ∑ y : H, ((Matrix.rank (cob F x y) : ℝ) +
            (Matrix.rank (cob F (-x) (-y)) : ℝ)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
      _ = defectR F + ∑ x : H, ∑ y : H, (Matrix.rank (cob F (-x) (-y)) : ℝ) := by
          simp only [Finset.sum_add_distrib]; rfl
      _ = 2 * defectR F := by rw [hneg_sum]; ring
  have heven_bd := even_part_bound hp5 F
  obtain ⟨L, hL⟩ := odd_stability hp5 (defectNat Fodd) Fodd hFodd_odd le_rfl
  refine ⟨L, ?_⟩
  have htri : ∑ x : H, (Matrix.rank (F x - L x) : ℝ) ≤
      (∑ x : H, (Matrix.rank (Fodd x - L x) : ℝ)) +
      (∑ x : H, (Matrix.rank (Feven x) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : F x - L x = (Fodd x - L x) + Feven x := by rw [hsplit x]; abel
    rw [h1]
    exact_mod_cast rank_add_le (Fodd x - L x) (Feven x)
  have hNnn : (0 : ℝ) ≤ (Fintype.card H : ℝ) := Nat.cast_nonneg _
  calc (Fintype.card H : ℝ) * ∑ x : H, (Matrix.rank (F x - L x) : ℝ)
      ≤ (Fintype.card H : ℝ) * ((∑ x : H, (Matrix.rank (Fodd x - L x) : ℝ)) +
          (∑ x : H, (Matrix.rank (Feven x) : ℝ))) :=
        mul_le_mul_of_nonneg_left htri hNnn
    _ = (Fintype.card H : ℝ) * (∑ x : H, (Matrix.rank (Fodd x - L x) : ℝ)) +
        (Fintype.card H : ℝ) * (∑ x : H, (Matrix.rank (Feven x) : ℝ)) := by ring
    _ ≤ (60 * (1500 : ℝ) ^ 3) * defectR Fodd + 4 * defectR F := add_le_add hL heven_bd
    _ ≤ (60 * (1500 : ℝ) ^ 3) * (2 * defectR F) + 4 * defectR F := by
        have hmul : (60 * (1500 : ℝ) ^ 3) * defectR Fodd ≤
            (60 * (1500 : ℝ) ^ 3) * (2 * defectR F) :=
          mul_le_mul_of_nonneg_left hodd_def (by positivity)
        linarith
    _ = (120 * (1500 : ℝ) ^ 3 + 4) * defectR F := by ring

end Stability

end
end U4RankAux

theorem Conjectures.BenGreen.U4Rank : (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ i j : ℕ,
    let M := Matrix (Fin i) (Fin j) (ZMod p)
    let rk := fun a : M => (Matrix.rank a : ℝ)
    ∀ (H : Type) [AddCommGroup H] [Fintype H] (F : H → M),
    ∃ L : H →+ M, (Fintype.card H : ℝ) * (∑ x, rk (F x - L x)) ≤
      K * ∑ x, ∑ y, rk (F x + F y - F (x+y))) := by
  refine ⟨120 * (1500 : ℝ) ^ 3 + 4, by positivity, ?_⟩
  intro p _ hp5 i j
  dsimp only
  intro H _ _ F
  exact U4RankAux.full_stability hp5 F
