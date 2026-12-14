import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourModels
import Conjectures.Goldbach.PolynomialTripleCollisions.Columns
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFields
import Conjectures.Goldbach.PolynomialTripleCollisions.Limit

-- BLConstExtend
section
namespace BLConstExtend
open IntermediateField

private theorem finite_type {F H K L : Type} [Field F] [Field H] [Field K] [Field L]
    [Algebra F H] [Algebra F K] [Algebra F L] [Algebra H L] [Algebra K L]
    [IsScalarTower F H L] [IsScalarTower F K L] [Algebra.EssFiniteType F H]
    (gen : adjoin H (Set.range (algebraMap K L)) = ⊤) : Algebra.EssFiniteType K L := by
  classical
  obtain ⟨s, hs⟩ := fg_top F H
  let T := s.image (algebraMap H L)
  let A := adjoin K (T : Set L)
  have hH (x : H) : algebraMap H L x ∈ A := by
    have hx : x ∈ adjoin F (s : Set H) := hs.symm ▸ mem_top
    induction hx using adjoin_induction with
    | mem x hx =>
      exact subset_adjoin K _ (Finset.mem_image_of_mem _ hx)
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L]
      exact A.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact A.inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy
  refine fg_top_iff.mp ⟨T, top_unique ?_⟩
  intro x htop
  clear htop
  have hx : x ∈ adjoin H (Set.range (algebraMap K L)) := gen.symm ▸ mem_top
  change x ∈ A
  induction hx using adjoin_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact A.algebraMap_mem _
  | algebraMap x => exact hH x
  | add x y _ _ hx hy => exact A.add_mem hx hy
  | inv x _ hx => exact A.inv_mem hx
  | mul x y _ _ hx hy => exact A.mul_mem hx hy

theorem curve_of_basis {K L J : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] [Fintype J] {t : J → L}
    (hc : Fintype.card J = 1) (ht : IsTranscendenceBasis K t) : BLFour.IsCurve K L := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hc
  let : Nonempty J := ⟨i⟩
  have er : Set.range t = {t i} := Set.range_eq_singleton (fun j => congrArg t (hi j))
  have halg := ht.isAlgebraic_field
  rw [er] at halg
  let : Algebra.EssFiniteType K⟮t i⟯ L := Algebra.EssFiniteType.of_comp K _ L
  refine ⟨t i, ?_, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
  rintro ⟨a, ha⟩
  exact ht.1.transcendental i (ha ▸ isAlgebraic_algebraMap a)

theorem basis_up {F H K L J : Type} [Field F] [Field H] [Field K] [Field L]
    [Algebra F H] [Algebra F K] [Algebra F L] [Algebra H L] [Algebra K L]
    [IsScalarTower F H L] [IsScalarTower F K L] [Algebra.IsAlgebraic F K]
    [Algebra.IsAlgebraic H L] {t : J → H} (ht : IsTranscendenceBasis F t) :
    IsTranscendenceBasis K (algebraMap H L ∘ t) :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff F K).mp ht.algebraMap_comp

theorem obtain_fields {F H J : Type} [Field F] [CharZero F] [Field H] [Algebra F H]
    [Algebra.EssFiniteType F H] [Fintype J] {t : J → H}
    (hc : Fintype.card J = 1) (ht : IsTranscendenceBasis F t) :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra F K) (_ : Algebra F L)
      (_ : Algebra H L) (_ : Algebra K L) (_ : IsScalarTower F H L) (_ : IsScalarTower F K L),
      CharZero K ∧ CharZero L ∧ IsAlgClosure F K ∧ IsAlgClosed K ∧ IsGalois H L ∧
      adjoin H {x : L | IsAlgebraic F x} = ⊤ ∧ BLFour.IsCurve K L ∧
      IsTranscendenceBasis K (algebraMap H L ∘ t) := by
  let : CharZero H := charZero_of_injective_algebraMap (algebraMap F H).injective
  let Ω := AlgebraicClosure H
  let K := algebraicClosure F Ω
  let L := adjoin H (K : Set Ω)
  let : Normal H L := by
    apply normal_iff_forall_map_le.mpr
    intro σ
    change (adjoin H (K : Set Ω)).map σ ≤ adjoin H (K : Set Ω)
    rw [adjoin_map, adjoin_le_iff]
    rintro y ⟨x, hx, rfl⟩
    exact subset_adjoin H _ ((map_mem_algebraicClosure_iff (σ.restrictScalars F)).mpr hx)
  have gal : IsGalois H L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hKL : K ≤ L.restrictScalars F := subset_adjoin H _
  let j : K →ₐ[F] L := inclusion hKL
  let : Algebra K L := j.toRingHom.toAlgebra
  let : IsScalarTower F K L := .of_algebraMap_eq (fun a => (j.commutes a).symm)
  let : IsAlgClosure F K := inferInstanceAs (IsAlgClosure F (algebraicClosure F Ω))
  have gen : adjoin H (Set.range (algebraMap K L)) = ⊤ := by
    apply map_injective L.val
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    have e : L.val '' Set.range (algebraMap K L) = (K : Set Ω) := by
      rw [← Set.range_comp]
      exact Subtype.range_val
    rw [e]
  have constants : adjoin H {x : L | IsAlgebraic F x} = ⊤ := by
    refine top_unique (gen.ge.trans (adjoin.mono H _ _ ?_))
    rintro x ⟨a, rfl⟩
    exact IsAlgebraic.algHom j (Algebra.IsAlgebraic.isAlgebraic a)
  let : Algebra.EssFiniteType K L := finite_type (F := F) gen
  have hb := basis_up (K := K) (L := L) ht
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsAlgClosure.isAlgClosed F, gal, constants, curve_of_basis hc hb, hb⟩

end BLConstExtend
end

-- BLConstBasic
section
namespace BLConst

open Polynomial
open scoped Classical

variable {F H L : Type*} [Field F] [Field H] [Field L]
    [Algebra F L] [Algebra H L] {w : AbsoluteValue L ℝ}

theorem const_le (hw : IsNonarchimedean w)
    (hf : ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1)
    {x : L} (hx : IsAlgebraic F x) : w x ≤ 1 := by
  by_contra! h
  obtain ⟨p, hp, hp'⟩ := hx
  let g := fun i => p.coeff i • x ^ i
  have hg : w (g p.natDegree) = w x ^ p.natDegree := by
    dsimp only [g]
    rw [Algebra.smul_def, map_mul, hf (p.coeff p.natDegree) (leadingCoeff_ne_zero.mpr hp),
      one_mul, map_pow]
  have hs : (∑ i ∈ Finset.range (p.natDegree + 1), g i) = 0 := by
    rw [aeval_eq_sum_range] at hp'
    exact hp'
  have he := hw.apply_sum_eq_of_lt g w.map_neg (Finset.self_mem_range_succ p.natDegree)
  have hmax : ∀ j ∈ Finset.range (p.natDegree+1), j ≠ p.natDegree →
      w (g j) < w (g p.natDegree) := by
    intro j hj hne
    rw [hg]
    by_cases h0 : p.coeff j = 0
    · simp only [g, h0, zero_smul, map_zero]
      exact pow_pos (zero_lt_one.trans h) _
    dsimp only [g]
    rw [Algebra.smul_def, map_mul, hf _ h0, one_mul, map_pow]
    exact pow_lt_pow_right₀ h (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hne)
  specialize he hmax
  rw [hs, map_zero, hg] at he
  exact (pow_pos (zero_lt_one.trans h) p.natDegree).ne he

theorem const_one (hw : IsNonarchimedean w)
    (hf : ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1)
    {x : L} (hx : IsAlgebraic F x) (hne : x ≠ 0) : w x = 1 := by
  have hi := const_le hw hf hx.inv
  rw [map_inv₀, inv_le_one₀ (w.pos hne)] at hi
  exact le_antisymm (const_le hw hf hx) hi

theorem const_deriv [CharZero F] (D : Derivation F L L)
    {x : L} (hx : IsAlgebraic F x) : D x = 0 := by
  have hd := D.map_aeval (minpoly F x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hd
  have hs := (minpoly.irreducible hx.isIntegral).separable
  exact (mul_eq_zero.mp hd.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F x))

theorem orbit_finite [Algebra.IsAlgebraic H L] (y : L) :
    (Set.range fun σ : L ≃ₐ[H] L => σ y).Finite := by
  apply ((minpoly H y).rootSet_finite L).subset
  rintro _ ⟨σ,rfl⟩
  apply (mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral y))).mpr
  rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]

theorem sub_le (hw : IsNonarchimedean w) (x y : L) :
    w (x-y) ≤ max (w x) (w y) := by
  simpa only [sub_eq_add_neg, w.map_neg] using hw x (-y)

theorem avoid [Infinite F] (hw : IsNonarchimedean w)
    (hf : ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1)
    {s : Set L} (hs : s.Finite) :
    ∃ a : F, ∀ x ∈ s, 1 ≤ w (x + algebraMap F L a) := by
  let bad := fun x : L => {a : F | w (x + algebraMap F L a) < 1}
  have hb (x) : (bad x).Subsingleton := by
    intro a ha b hb
    by_contra hn
    have h := (sub_le hw _ _).trans_lt (max_lt ha hb)
    rw [add_sub_add_left_eq_sub, ← map_sub, hf _ (sub_ne_zero.mpr hn)] at h
    exact h.false
  obtain ⟨a,ha⟩ := (hs.biUnion (fun x _ => (hb x).finite)).exists_notMem
  exact ⟨a,fun x hx => le_of_not_gt fun h =>
    ha (Set.mem_iUnion₂.mpr ⟨x,hx,h⟩)⟩

end BLConst
end

-- BLConstTrace
section
namespace BLConst

open scoped Classical

variable {F H L : Type*} [Field F] [Field H] [Field L]
    [Algebra F L] [Algebra H L] [IsGalois H L] {w : AbsoluteValue L ℝ} {R : ℝ}

theorem orbit_sum (y : L) :
    ∃ s : Finset L, s.Nonempty ∧ (∀ z ∈ s, ∃ σ : L ≃ₐ[H] L, σ y = z) ∧
      ∃ a : H, algebraMap H L a = ∑ z ∈ s, z := by
  let s := (orbit_finite (H := H) y).toFinset
  have hs (z : L) : z ∈ s ↔ ∃ σ : L ≃ₐ[H] L, σ y = z := Set.Finite.mem_toFinset _
  refine ⟨s, ⟨y, (hs y).mpr ⟨AlgEquiv.refl, rfl⟩⟩, fun z => (hs z).mp, ?_⟩
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := H) _).mpr
  intro σ
  have hp (τ : L ≃ₐ[H] L) (z) (hz : z ∈ s) : τ z ∈ s := by
    obtain ⟨ρ,rfl⟩ := (hs z).mp hz
    exact (hs _).mpr ⟨ρ.trans τ, rfl⟩
  rw [map_sum]
  exact Finset.sum_bij' (fun z _ => σ z) (fun z _ => σ.symm z) (hp σ) (hp σ.symm)
    (fun z _ => σ.symm_apply_apply z) (fun z _ => σ.apply_symm_apply z) (fun _ _ => rfl)

theorem bounded_base (D : Derivation F L L) (hw : IsNonarchimedean w)
    (hD : ∀ a : H, w (algebraMap H L a) = 1 → w (D (algebraMap H L a)) ≤ R)
    (x : H) (hx : w (algebraMap H L x) ≤ 1) : w (D (algebraMap H L x)) ≤ R := by
  rcases hx.eq_or_lt with h | h
  · exact hD x h
  have he : w (algebraMap H L (x+1)) = 1 := by
    rw [map_add, map_one]
    exact (hw.add_eq_right_of_lt w.map_neg (h.trans_eq (map_one w).symm)).trans (map_one w)
  simpa only [map_add, map_one, Derivation.map_one_eq_zero, add_zero] using hD _ he

theorem orbit_average [CharZero F] (D : Derivation F L L) (hw : IsNonarchimedean w)
    (hf : ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1)
    (hD : ∀ a : H, w (algebraMap H L a) = 1 → w (D (algebraMap H L a)) ≤ R)
    (y : L) (hy : ∀ σ : L ≃ₐ[H] L, w (σ y) ≤ 1)
    (hd : ∀ σ : L ≃ₐ[H] L, w (D (σ y - y)) ≤ R) : w (D y) ≤ R := by
  obtain ⟨s, hs, horb, a, ha⟩ := orbit_sum (H := H) y
  have h1 : w (D (algebraMap H L a)) ≤ R := by
    apply bounded_base D hw hD
    rw [ha]
    obtain ⟨b, hb, he⟩ := hw.finset_image_add_of_nonempty (fun z => z) hs
    obtain ⟨σ, rfl⟩ := horb b hb
    exact he.trans (hy σ)
  have h2 : w (∑ z ∈ s, D (z - y)) ≤ R := by
    obtain ⟨b, hb, he⟩ := hw.finset_image_add_of_nonempty (fun z => D (z-y)) hs
    obtain ⟨σ, rfl⟩ := horb b hb
    exact he.trans (hd σ)
  have hc : w (s.card : L) = 1 := by
    simpa only [map_natCast] using hf (s.card : F) (Nat.cast_ne_zero.mpr hs.card_pos.ne')
  have he := (sub_le hw _ _).trans (max_le h1 h2)
  simp only [ha, map_sum, map_sub, Finset.sum_sub_distrib, Finset.sum_const,
    sub_sub_cancel, nsmul_eq_mul, map_mul, hc, one_mul] at he
  exact he

end BLConst
end

-- BLConstLift
section
namespace BLConst
open scoped Classical

variable {F H L : Type*} [Field F] [Field H] [Field L] [CharZero F]
    [Algebra F H] [Algebra F L] [Algebra H L] [IsScalarTower F H L] [IsGalois H L]
    {w : AbsoluteValue L ℝ} {R : ℝ}

omit [CharZero F] [IsGalois H L] in
theorem alg_conj {b : L} (hb : IsAlgebraic F b) (σ : L ≃ₐ[H] L) :
    IsAlgebraic F (σ b) :=
  hb.algHom (σ.restrictScalars F).toAlgHom

theorem sum_bound (D : Derivation F L L) (hw : IsNonarchimedean w)
    (hf : ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1)
    (hD : ∀ a : H, w (algebraMap H L a) = 1 → w (D (algebraMap H L a)) ≤ R)
    {ι : Type*} (s : Finset ι) (a : ι → H) (b : ι → L) (hb : ∀ i, IsAlgebraic F (b i))
    {y : L} (hy : y = ∑ i ∈ s, algebraMap H L (a i) * b i)
    (hu : ∀ σ : L ≃ₐ[H] L, w (σ y) ≤ 1) : w (D y) ≤ R := by
  induction s using Finset.induction_on generalizing b y with
  | empty =>
    have hh := hD 1 (by simp)
    simpa only [hy, Finset.sum_empty, map_one, map_zero, Derivation.map_one_eq_zero] using hh
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hy
    by_cases h0 : b i = 0
    · simp only [h0, mul_zero, zero_add] at hy
      exact ih b hb hy hu
    let z := y * (b i)⁻¹
    have hz (σ : L ≃ₐ[H] L) : w (σ z) ≤ 1 := by
      dsimp only [z]
      rw [map_mul, map_inv₀, map_mul, map_inv₀,
        const_one hw hf (alg_conj (hb i) σ) ((map_ne_zero σ).mpr h0), inv_one, mul_one]
      exact hu σ
    have he : z = algebraMap H L (a i) +
        ∑ k ∈ s, algebraMap H L (a k) * (b k * (b i)⁻¹) := by
      dsimp only [z]
      rw [hy, add_mul, mul_assoc, mul_inv_cancel₀ h0, mul_one, Finset.sum_mul]
      simp only [mul_assoc]
    have hd : w (D z) ≤ R := by
      apply orbit_average D hw hf hD z hz
      intro σ
      let c := fun k => b k * (b i)⁻¹
      have hc (k) : IsAlgebraic F (c k) := (hb k).mul (hb i).inv
      refine ih (fun k => σ (c k) - c k) (fun k => (alg_conj (hc k) σ).sub (hc k)) ?_ ?_
      · rw [he, map_add, σ.commutes, add_sub_add_left_eq_sub, map_sum]
        simp only [map_mul, σ.commutes, mul_sub, Finset.sum_sub_distrib, c]
      · intro τ
        rw [map_sub]
        exact (sub_le hw _ _).trans (max_le (hz (σ.trans τ)) (hz τ))
    have he' : y = b i * z := by
      dsimp only [z]
      rw [← mul_assoc, mul_comm (b i), mul_assoc, mul_inv_cancel₀ h0, mul_one]
    rw [he', D.leibniz, const_deriv D (hb i), smul_zero, add_zero, smul_eq_mul,
      map_mul, const_one hw hf (hb i) h0, one_mul]
    exact hd

theorem conjugate_bound (D : Derivation F L L) (hw : IsNonarchimedean w)
    (hf : ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1)
    (hD : ∀ a : H, w (algebraMap H L a) = 1 → w (D (algebraMap H L a)) ≤ R)
    {y : L} (hy : y ∈ IntermediateField.adjoin H {z : L | IsAlgebraic F z})
    (hu : ∀ σ : L ≃ₐ[H] L, w (σ y) ≤ 1) : w (D y) ≤ R := by
  let C := {z : L | IsAlgebraic F z}
  change y ∈ Subalgebra.toSubmodule (IntermediateField.adjoin H C).toSubalgebra at hy
  rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_eq_span,
    Finsupp.mem_span_iff_linearCombination] at hy
  obtain ⟨l, hl⟩ := hy
  have he : Submonoid.closure C ≤ (algebraicClosure F L).toSubmonoid :=
    Submonoid.closure_le.mpr fun _ hz => mem_algebraicClosure_iff.mpr hz
  apply sum_bound D hw hf hD l.support l (fun i => (i : L))
    (fun i => mem_algebraicClosure_iff.mp (he i.prop)) _ hu
  change (∑ i ∈ l.support, l i • (i : L)) = y at hl
  simpa only [Algebra.smul_def] using hl.symm

theorem lift_units (D : Derivation F L L) (hw : IsNonarchimedean w)
    (hf : ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1)
    (hD : ∀ a : H, w (algebraMap H L a) = 1 → w (D (algebraMap H L a)) ≤ R)
    (hgen : IntermediateField.adjoin H {z : L | IsAlgebraic F z} = ⊤)
    (y : L) (hy : w y = 1) : w (D y) ≤ R := by
  obtain ⟨a,ha⟩ := avoid hw hf (orbit_finite (H := H) y)
  have hu : w (y + algebraMap F L a) = 1 := by
    apply le_antisymm _ (ha y ⟨AlgEquiv.refl, rfl⟩)
    apply (hw _ _).trans
    apply max_le hy.le
    exact const_le hw hf (isAlgebraic_algebraMap _)
  have he : w (D (y + algebraMap F L a)⁻¹) ≤ R := by
    apply conjugate_bound D hw hf hD (by rw [hgen]; exact IntermediateField.mem_top)
    intro σ
    rw [map_inv₀, map_inv₀, map_add, IsScalarTower.algebraMap_apply F H L, σ.commutes]
    have hb := ha _ ⟨σ,rfl⟩
    rw [IsScalarTower.algebraMap_apply F H L] at hb
    exact (inv_le_one₀ (zero_lt_one.trans_le hb)).mpr hb
  rw [D.leibniz_inv, map_add, D.map_algebraMap, add_zero, smul_eq_mul, map_mul, w.map_neg,
    map_pow, map_inv₀, hu, inv_one, one_pow, one_mul] at he
  exact he

end BLConst
end

-- BLConstCosts
section
noncomputable section
namespace BLConstCosts
open Polynomial Finset BLConst
open scoped Classical

variable {F K H L : Type} [Field F] [Field K] [Field H] [Field L]

theorem orbit_product [Algebra H L] [IsGalois H L] {y : L} (hy : y ≠ 0) :
    ∃ s : Finset L, s.Nonempty ∧ (∀ z ∈ s, ∃ σ : L ≃ₐ[H] L, σ y = z) ∧
      ∃ a : H, a ≠ 0 ∧ algebraMap H L a = ∏ z ∈ s, z := by
  let s := (orbit_finite (H := H) y).toFinset
  have hs (z : L) : z ∈ s ↔ ∃ σ : L ≃ₐ[H] L, σ y = z := Set.Finite.mem_toFinset _
  refine ⟨s, ⟨y, (hs y).mpr ⟨AlgEquiv.refl, rfl⟩⟩, fun z => (hs z).mp, ?_⟩
  have hp (τ : L ≃ₐ[H] L) (z) (hz : z ∈ s) : τ z ∈ s := by
    obtain ⟨ρ,rfl⟩ := (hs z).mp hz
    exact (hs _).mpr ⟨ρ.trans τ, rfl⟩
  have fixed (σ : L ≃ₐ[H] L) : σ (∏ z ∈ s, z) = ∏ z ∈ s, z := by
    rw [map_prod]
    exact Finset.prod_bij' (fun z _ => σ z) (fun z _ => σ.symm z) (hp σ) (hp σ.symm)
      (fun z _ => σ.symm_apply_apply z) (fun z _ => σ.apply_symm_apply z) (fun _ _ => rfl)
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := H) _).mpr fixed
  refine ⟨a,fun hz => ?_,ha⟩
  rw [hz,map_zero] at ha
  apply (prod_ne_zero_iff.mpr ?_) ha.symm
  intro z hz'
  obtain ⟨σ,rfl⟩ := (hs z).mp hz'
  exact (map_ne_zero_iff σ σ.injective).mpr hy

def lplus (w : AbsoluteValue L ℝ) (x : L) := max (Real.log (w x)) 0

theorem monic_bound [Algebra F L] (w : AbsoluteValue L ℝ) (hw : IsNonarchimedean w)
    {x : L} {p : F[X]} (hp : p.Monic) (he : aeval x p = 0) (hx : 1 < w x) :
    ∃ i : Fin (p.natDegree+1), w x ≤ w (algebraMap F L (p.coeff i.val)) := by
  by_contra! h
  let g := fun i => p.coeff i • x ^ i
  have hg : w (g p.natDegree) = w x ^ p.natDegree := by
    unfold g
    rw [hp.coeff_natDegree,one_smul,map_pow]
  have hr : (∑ i ∈ range (p.natDegree+1), g i) = 0 := by
    rw [aeval_eq_sum_range] at he
    exact he
  have hs := hw.apply_sum_eq_of_lt g w.map_neg (self_mem_range_succ p.natDegree)
  have hmax (i : ℕ) (hi : i ∈ range (p.natDegree+1)) (hne : i ≠ p.natDegree) :
      w (g i) < w (g p.natDegree) := by
    rw [hg]
    dsimp only [g]
    rw [Algebra.smul_def, map_mul, map_pow]
    have hi' := mem_range.mp hi
    have hlt := h ⟨i, hi'⟩
    apply (mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_one.trans hx) i)).trans_le
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx.le (by omega)
  specialize hs hmax
  rw [hr,map_zero,hg] at hs
  exact (pow_pos (zero_lt_one.trans hx) p.natDegree).ne hs

theorem weight [Algebra F L] (w : AbsoluteValue L ℝ) (hw : IsNonarchimedean w)
    {x : L} {p : F[X]} (hp : p.Monic) (he : aeval x p = 0) :
    lplus w x ≤ ∑ i : Fin (p.natDegree+1), lplus w (algebraMap F L (p.coeff i.val)) := by
  have hn (i : Fin (p.natDegree+1)) : 0 ≤ lplus w (algebraMap F L (p.coeff i.val)) :=
    le_max_right _ _
  rcases lt_or_ge 1 (w x) with h|h
  · obtain ⟨i,hi⟩ := monic_bound w hw hp he h
    exact le_trans (max_le_max (Real.log_le_log (zero_lt_one.trans h) hi) le_rfl)
      (single_le_sum (f:=fun j : Fin (p.natDegree+1) =>
        lplus w (algebraMap F L (p.coeff j.val))) (fun j _ => hn j) (mem_univ i))
  · exact (max_le (Real.log_nonpos (w.nonneg _) h) le_rfl).trans (sum_nonneg fun i _ => hn i)

theorem constants (F : Type) [Field F] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [Algebra.IsAlgebraic F K]
    {n : ℕ} (A : Fin n → K) :
    ∃ m : ℕ, ∃ B : Fin m → F,
      ∀ w : AbsoluteValue L ℝ, IsNonarchimedean w →
      (∑ i, lplus w (algebraMap K L (A i))) ≤ ∑ i, lplus w (algebraMap F L (B i)) := by
  let p := fun i => minpoly F (A i)
  let I := Σ i, Fin ((p i).natDegree+1)
  let e := Fintype.equivFin I
  let b := fun i : I => (p i.1).coeff i.2.val
  refine ⟨_, fun i => b (e.symm i), fun w hw => ?_⟩
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  unfold I at *
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro i _
  exact weight w hw (minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) (A i))) (by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero])

end BLConstCosts
end
end

-- BLDlogLift
section
noncomputable section
namespace BLDlogLift
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry KaehlerDifferential Module

variable {H L : Type} [Field H] [Field L] [CharZero L]
    [Algebra ℚ H] [Algebra ℚ L] [Algebra H L] [IsScalarTower ℚ H L]
    [Algebra.IsAlgebraic H L]

theorem full (H : Type) [Field H] [Algebra ℚ H]
    [Algebra H L] [IsScalarTower ℚ H L] [Algebra.IsAlgebraic H L] :
    Submodule.span L (Set.range (fun a => dlog ℚ (algebraMap H L a))) = ⊤ := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ H
  have ht : IsTranscendenceBasis ℚ (algebraMap H L ∘ (Subtype.val : s → H)) :=
    hs.algebraMap_comp
  apply top_unique
  rw [← (kaehlerBasis ht).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [kaehlerBasis_apply, ← self_smul_dlog]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,rfl⟩)

theorem lift (D₀ : Derivation ℚ L L) (w : AbsoluteValue L ℝ)
    (hw : IsNonarchimedean w)
    (hq : ∀ a : ℚ, a ≠ 0 → w (algebraMap ℚ L a) = 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ a : H, w (D₀ (algebraMap H L a) / algebraMap H L a) ≤ R)
    (y : L) : w (D₀ y / y) ≤ R := by
  let O := (Gauss.toValuation w hw).valuationSubring
  have hO : ∀ a : ℚ, algebraMap ℚ L a ∈ O := by
    intro a
    change w (algebraMap ℚ L a) ≤ 1
    by_cases ha : a = 0
    · simp [ha]
    exact (hq a ha).le
  have hi := BLUpstream.iso.restrict ℚ H O hO _ (dlog_mem ℚ O y)
    (by rw [full H]; exact Submodule.mem_top)
  let g := D₀.liftKaehlerDifferential
  have he (x : L) : g (dlog ℚ x) = D₀ x / x := by
    unfold g
    rw [dlog, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      smul_eq_mul, div_eq_inv_mul]
  rw [← he]
  generalize dlog ℚ y = ω at hi ⊢
  induction hi using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    rw [he]
    exact hd x
  | zero => simp [hR]
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (hw _ _).trans (max_le ha hb)
  | smul c a _ ha =>
    change w (g ((c:L) • a)) ≤ R
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) (show w (c:L) ≤ 1 from c.property)).trans ha

end BLDlogLift
end
end

-- BLTestLift
section
noncomputable section
namespace BLTestLift
open BLRowCert BLRowDeriv

variable {F K H L J : Type} [Field F] [Field K] [Field H] [Field L]
    [CharZero F] [CharZero K] [CharZero H] [CharZero L]
    [Algebra F H] [Algebra F K] [Algebra F L]
    [Algebra K L] [Algebra H L] [IsScalarTower F H L] [IsScalarTower F K L]
    [Algebra ℚ H] [Algebra ℚ L] [IsScalarTower ℚ H L]
    [Fintype J] [DecidableEq J]
    {v : AbsoluteValue H ℝ} {w : AbsoluteValue L ℝ}

omit [CharZero F] [CharZero H] [Algebra ℚ H] in
theorem test_iff (hc : Fintype.card J = 1) (d : J → Derivation F H H)
    (u : Prop) (R : ℝ) (i : J) :
    test v d u R ↔ ∀ x : H, (u → v x = 1) → v (d i x / x) ≤ R := by
  constructor
  · intro ht x hx
    have hh := ht (fun _ => x) (fun hu _ => hx hu)
    rw [Matrix.det_eq_elem_of_card_eq_one hc i,Matrix.of_apply] at hh
    exact hh
  · intro h x hx
    rw [Matrix.det_eq_elem_of_card_eq_one hc i, Matrix.of_apply]
    exact h _ (fun hu => hx hu i)

omit [CharZero F] [Algebra ℚ H] [IsScalarTower ℚ H L] [Fintype J] in
theorem deriv {z : J → H} (hz : IsTranscendenceBasis F z)
    (hz' : IsTranscendenceBasis K (algebraMap H L ∘ z)) (i : J) (x : H) :
    partialD hz' i (algebraMap H L x) = algebraMap H L (partialD hz i x) := by
  apply BLRowDeriv.compare hz (algebraMap H L)
    ((partialD hz' i).restrictScalars ℚ) (partialD hz i) _ _ x
  · intro a
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L]
    exact (partialD hz' i).map_algebraMap _
  · intro j
    change partialD hz' i ((algebraMap H L ∘ z) j) = _
    rw [partial_apply, partial_apply]
    simp only [apply_ite (algebraMap H L), map_zero, map_one]

omit [CharZero H] [CharZero L] in
theorem trivial (hwv : ∀ x, w (algebraMap H L x) = v x)
    (ht : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1) :
    ∀ a : ℚ, a ≠ 0 → w (algebraMap ℚ L a) = 1 := by
  intro a ha
  rw [IsScalarTower.algebraMap_apply ℚ H L,hwv,ht a ha]

omit [CharZero F] [CharZero H] [CharZero L] [Algebra ℚ H] [Algebra ℚ L]
  [IsScalarTower ℚ H L] in
theorem trivial_base (hwv : ∀ x, w (algebraMap H L x) = v x)
    (ht : ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1) :
    ∀ a : F, a ≠ 0 → w (algebraMap F L a) = 1 := by
  intro a ha
  rw [IsScalarTower.algebraMap_apply F H L,hwv,ht a ha]

variable [IsGalois H L]

theorem lift (hc : Fintype.card J = 1) (i : J)
    {z : J → H} (hz : IsTranscendenceBasis F z)
    (hz' : IsTranscendenceBasis K (algebraMap H L ∘ z))
    (hgen : IntermediateField.adjoin H {a : L | IsAlgebraic F a} = ⊤)
    (hw : IsNonarchimedean w) (hwv : ∀ x, w (algebraMap H L x) = v x)
    (ht : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    {u : Prop} (hu : u → ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1)
    {R : ℝ} (hR : 0 ≤ R) (h : test v (partialD hz) u R) :
    test w (partialD hz') u R := by
  have hd := (test_iff hc _ _ _ i).mp h
  apply (test_iff hc _ _ _ i).mpr
  intro y hy
  by_cases h' : u
  · rw [map_div₀,hy h',div_one]
    refine BLConst.lift_units ((partialD hz' i).restrictScalars F)
      hw (trivial_base hwv (hu h')) ?_ hgen y (hy h')
    intro a ha
    rw [Derivation.restrictScalars_apply,deriv hz hz',hwv]
    rw [hwv] at ha
    have hh := hd a (fun _ => ha)
    rwa [map_div₀,ha,div_one] at hh
  · refine BLDlogLift.lift (H:=H) ((partialD hz' i).restrictScalars ℚ)
      _ hw (trivial hwv ht) hR ?_ y
    intro a
    rw [Derivation.restrictScalars_apply,deriv hz hz', ← map_div₀,hwv]
    exact hd a (fun he => (h' he).elim)

end BLTestLift
end
end

-- BLAbsExtend
section
namespace BLAbsExtend
open UniformSpace

private theorem on_completion {H : Type*} [NormedField H]
    (h : IsNonarchimedean (norm : H → ℝ)) :
    IsUltrametricDist (Completion H) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  change ‖x + y‖ ≤ max ‖x‖ ‖y‖
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_le <;> fun_prop
  | ih a b => simpa only [← Completion.coe_add, Completion.norm_coe] using h a b

private theorem from_completion {H L : Type*} [NormedField H] [Field L] [Algebra H L]
    [Algebra.IsAlgebraic H L] (hu : IsNonarchimedean (norm : H → ℝ))
    (hnt : ∃ x : H, 1 < ‖x‖) :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ x, w (algebraMap H L x) = ‖x‖ := by
  let : NontriviallyNormedField (Completion H) :=
    { (inferInstance : NormedField (Completion H)) with
      non_trivial := by
        obtain ⟨a, ha⟩ := hnt
        exact ⟨(a : Completion H), by rwa [Completion.norm_coe]⟩ }
  let : IsUltrametricDist (Completion H) := on_completion hu
  let C := AlgebraicClosure (Completion H)
  let j : L →ₐ[H] C := IsAlgClosed.lift
  let v := (spectralMulAlgNorm (Completion H) C).toMulRingNorm.toAbsoluteValue
  refine ⟨v.comp (f := j.toRingHom) j.injective, ?_, ?_⟩
  · intro a b
    change spectralNorm (Completion H) C (j (a + b)) ≤
      spectralNorm (Completion H) C (j a) ⊔ spectralNorm (Completion H) C (j b)
    rw [map_add]
    exact isNonarchimedean_spectralNorm (j a) (j b)
  · intro a
    change spectralNorm (Completion H) C (j (algebraMap H L a)) = ‖a‖
    rw [j.commutes, IsScalarTower.algebraMap_apply H (Completion H) C,
        spectralNorm_extends]
    exact Completion.norm_coe a

theorem extend {H L : Type*} [Field H] [Field L] [Algebra H L]
    [Algebra.IsAlgebraic H L] (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v) :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ x, w (algebraMap H L x) = v x := by
  classical
  by_cases h : v.IsNontrivial
  · let : NormedField H := v.toNormedField
    exact from_completion (H := H) (L := L) hv h.exists_abv_gt_one
  · refine ⟨.trivial, ?_, ?_⟩
    · intro a b
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      rcases eq_or_ne (a + b) 0 with hz | hz
      · rw [hz, map_zero, AbsoluteValue.trivial_apply ha]
        exact zero_le_one.trans le_sup_left
      · rw [AbsoluteValue.trivial_apply hz, AbsoluteValue.trivial_apply ha]
        exact le_sup_left
    · intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [AbsoluteValue.trivial_apply ((map_ne_zero (algebraMap H L)).mpr hx),
          (v.not_isNontrivial_iff.mp h) x hx]

end BLAbsExtend
end

-- BLOrbitBound
section
noncomputable section
namespace BLOrbitBound
open BLConstCosts BLRowCert

variable {F H L : Type} [Field F] [Field H] [Field L]
    [Algebra F H] [Algebra H L] [Algebra F L] [IsScalarTower F H L]
    [Algebra.IsAlgebraic H L] {n : ℕ}

theorem power (q c d : ℕ) (R : ℝ) (v : AbsoluteValue H ℝ) (B : Fin n → F) :
    (R^q * Real.exp (charge v c B)) ^ d =
      R^(q*d) * Real.exp (charge v (c*d) B) := by
  rw [mul_pow, pow_mul, ← Real.exp_nat_mul]
  congr 2
  unfold charge
  rw [Nat.cast_mul]
  ring

theorem ratio {q c d : ℕ} (hd : 0 < d) :
    ((c*d : ℕ):ℝ) / ((q*d : ℕ):ℝ) = (c:ℝ) / q := by
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by exact_mod_cast hd.ne')]

omit [Algebra F L] [IsScalarTower F H L] in
theorem bound {B : Fin n → F} {q c : ℕ} {y : L} {x : H} {s : Finset L}
    (hs : ∀ z ∈ s, ∃ σ : L ≃ₐ[H] L, σ y = z)
    (hx : algebraMap H L x = ∏ z ∈ s, z)
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (R : ℝ)
    (hh : ∀ w : AbsoluteValue L ℝ, IsNonarchimedean w →
      (∀ t : H, w (algebraMap H L t) = v t) →
      w y ≤ R ^ q * Real.exp (charge v c B)) :
    v x ≤ R^(q*s.card) * Real.exp (charge v (c*s.card) B) := by
  obtain ⟨w,hw,he⟩ := BLAbsExtend.extend (L:=L) v hv
  rw [← he, hx, map_prod, ← power, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun z _ => w.nonneg z) ?_
  intro z hz
  obtain ⟨σ,rfl⟩ := hs z hz
  refine hh (pull w σ.toRingEquiv.toRingHom) ?_ ?_
  · intro a b
    change w (σ (a+b)) ≤ _
    rw [map_add]
    exact hw _ _
  · intro t
    change w (σ (algebraMap H L t)) = _
    rw [σ.commutes,he]

omit [Algebra.IsAlgebraic H L] in
theorem same {B : Fin n → F} (c : ℕ) {v : AbsoluteValue H ℝ} {w : AbsoluteValue L ℝ}
    (h : ∀ t : H, w (algebraMap H L t) = v t) :
    charge w c B = charge v c B := by
  unfold charge
  simp only [IsScalarTower.algebraMap_apply F H L, h]

end BLOrbitBound
end
end

-- BLDescend
section
noncomputable section
namespace BLDescend
open BLRowCert BLConstCosts BLTestLift

variable {F K H L σ J : Type} [Field F] [Field K] [Field H] [Field L]
    [CharZero F] [CharZero K] [CharZero H] [CharZero L]
    [Algebra F H] [Algebra F K] [Algebra F L]
    [Algebra K L] [Algebra H L] [IsScalarTower F H L] [IsScalarTower F K L]
    [Algebra ℚ H] [Algebra ℚ L] [IsScalarTower ℚ H L]
    [Algebra.IsAlgebraic F K] [IsGalois H L]
    [Fintype J] [DecidableEq J]

theorem available {x : σ → H} {j : J → σ} (hc : Fintype.card J = 1)
    (hz : IsTranscendenceBasis F (x ∘ j))
    (hz' : IsTranscendenceBasis K (algebraMap H L ∘ (x ∘ j)))
    (hgen : IntermediateField.adjoin H {a : L | IsAlgebraic F a} = ⊤)
    (ha : Available (algebraMap H L ∘ x) j hz') :
    Available x j hz := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  obtain ⟨b,B,hB⟩ := ha
  obtain ⟨d,A,hA⟩ := constants (L:=L) F B
  refine ⟨d,A, fun ε hε => ?_⟩
  obtain ⟨q,c,hq,hr,f,hf,hbound⟩ := hB ε hε
  obtain ⟨s,hs,hs',a,ha,he⟩ := orbit_product (H:=H) hf
  have hpos := Finset.card_pos.mpr hs
  refine ⟨q*s.card, c*s.card, Nat.mul_pos hq hpos,
    by rw [BLOrbitBound.ratio hpos]; exact hr, a, ha, ?_⟩
  intro v hv ht u hu hi R hR htest
  apply BLOrbitBound.bound hs' he v hv R
  intro w hw hwv
  have hbase (h : u) (k : K) (hk : k ≠ 0) : w (algebraMap K L k) = 1 := by
    have hk' : IsAlgebraic F (algebraMap K L k) :=
      (Algebra.IsAlgebraic.isAlgebraic (R:=F) k).algHom (IsScalarTower.toAlgHom F K L)
    exact BLConst.const_one hw (trivial_base hwv (hu h)) hk'
      ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hk)
  have hint (h : u) (a : σ) : w ((algebraMap H L ∘ x) a) ≤ 1 := by
    rw [Function.comp_apply, hwv]
    exact hi h a
  have htest' := BLTestLift.lift hc i hz hz' hgen hw hwv ht hu hR htest
  refine le_trans (hbound w hw (trivial hwv ht) u hbase hint R hR htest') ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR _)
  apply Real.exp_le_exp.mpr
  rw [← BLOrbitBound.same c hwv]
  exact mul_le_mul_of_nonneg_left (hA w hw) (Nat.cast_nonneg _)

end BLDescend
end
end
