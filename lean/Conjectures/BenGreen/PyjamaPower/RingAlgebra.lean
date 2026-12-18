import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs

/-!
# Algebraic Infrastructure for `R_ℓ = ℤ[i][ζ + ζ⁻¹]` (Section 5 Support)

Provides the clean matrix-based algebra for `RealRing ℓ` and `CycloGauss ℓ`
(with `Odd ℓ`, `3 ≤ ℓ`, `d = (ℓ - 1) / 2`):
1. `xBasisReal`, `toCoords`, `fromCoords`: free `ℤ[i]`-basis `{x_0, ..., x_{d-1}}` of `CycloGauss ℓ`,
   and bijection `CycloGaussMod ℓ m ≃ (Fin d → ZMod m × ZMod m)`.
2. `Vmat`, `Vmat_isUnit`, `Vmat_inv_entry_le`: the `d × d` real embedding matrix
   `V_{j,k} = σ_j(x_k)` is invertible and every entry of `V⁻¹` has absolute value `≤ 2^d * d!`.
3. `normZ`, `normZ_eq_prod_norm_sq`, `exists_conj_mul_eq_normZ`, `isUnit_redMod_iff_coprime`:
   integer norm `N_{K/ℚ}(b) = ∏_j ‖σ_j(b)‖^2`, adjugate denominator identity, and
   coprimality criterion `IsUnit (redMod ℓ m b) ↔ Nat.Coprime m (normZ b).natAbs`.
-/

noncomputable section

namespace PyjamaUpper

open Finset Real Polynomial Matrix
open scoped BigOperators

namespace RingAlg

variable {ℓ : ℕ}

/-! ## Power Basis and Chebyshev Basis `{x_0, ..., x_{d-1}}` of `RealRing ℓ` -/

/-- The real basis elements `x_0 = 1`, `x_k = C_k(ξ)` (`1 ≤ k < d`) in `RealRing ℓ`. -/
def xElemReal (ℓ : ℕ) (k : Fin ((ℓ - 1) / 2)) : RealRing ℓ :=
  if k.val = 0 then 1 else AdjoinRoot.mk (minPolyXi ℓ) (chebC k.val)

lemma cycloGauss_xElem_eq (ℓ : ℕ) (k : Fin ((ℓ - 1) / 2)) :
    CycloGauss.xElem ℓ k = ⟨xElemReal ℓ k, 0⟩ := by
  unfold CycloGauss.xElem xElemReal
  split_ifs <;> rfl

lemma embReal_xElemReal (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (j k : Fin ((ℓ - 1) / 2)) :
    ((embReal hℓ_odd hℓ3 j (xElemReal ℓ k) : ℝ) : ℂ) =
      emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ k) := by
  rw [cycloGauss_xElem_eq]
  change ((embReal hℓ_odd hℓ3 j (xElemReal ℓ k) : ℝ) : ℂ) =
    (embReal hℓ_odd hℓ3 j (xElemReal ℓ k) : ℂ) + (embReal hℓ_odd hℓ3 j 0 : ℂ) * Complex.I
  simp

lemma abs_embReal_xElemReal_le_two (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (j k : Fin ((ℓ - 1) / 2)) :
    |embReal hℓ_odd hℓ3 j (xElemReal ℓ k)| ≤ 2 := by
  have h := embReal_xElemReal hℓ_odd hℓ3 j k
  have hnorm : |embReal hℓ_odd hℓ3 j (xElemReal ℓ k)| = ‖emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ k)‖ := by
    rw [← h, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, emb_xElem]
  split_ifs
  · norm_num
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.abs_cos_le_one (2 * Real.pi * ((j.val : ℝ) + 1) * (k.val : ℝ) / (ℓ : ℝ))]

/-- Power basis of `RealRing ℓ = AdjoinRoot (minPolyXi ℓ)` reindexed to `Fin ((ℓ - 1) / 2)`. -/
def pbReal (hℓ3 : 3 ≤ ℓ) : Module.Basis (Fin ((ℓ - 1) / 2)) ℤ (RealRing ℓ) :=
  let pb := AdjoinRoot.powerBasis' (minPolyXi_monic hℓ3)
  have hdim : pb.dim = (ℓ - 1) / 2 := by
    change (minPolyXi ℓ).natDegree = (ℓ - 1) / 2
    exact minPolyXi_natDegree hℓ3
  pb.basis.reindex (finCongr hdim)

lemma pbReal_apply (hℓ3 : 3 ≤ ℓ) (k : Fin ((ℓ - 1) / 2)) :
    pbReal hℓ3 k = AdjoinRoot.root (minPolyXi ℓ) ^ k.val := by
  unfold pbReal
  simp [AdjoinRoot.powerBasis'_gen]

/-- Change-of-basis matrix `U i k` expressing `xElemReal k` in the power basis `pbReal`. -/
def chebChangeMat (ℓ : ℕ) : Matrix (Fin ((ℓ - 1) / 2)) (Fin ((ℓ - 1) / 2)) ℤ :=
  fun i k => if k.val = 0 then (if i.val = 0 then 1 else 0) else (chebC k.val).coeff i.val

lemma chebChangeMat_upperTriangular (ℓ : ℕ) :
    (chebChangeMat ℓ).BlockTriangular id := by
  intro i k hik
  change k < i at hik
  have hki : k.val < i.val := hik
  unfold chebChangeMat
  split_ifs with hk0 hi0
  · omega
  · rfl
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [chebC_natDegree (by omega)]
    exact hki

private lemma finsupp_sum_apply {ι α M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma chebChangeMat_diag (ℓ : ℕ) (k : Fin ((ℓ - 1) / 2)) :
    chebChangeMat ℓ k k = 1 := by
  unfold chebChangeMat
  split_ifs with hk0
  · simp
  · have hmon := chebC_monic (show 1 ≤ k.val by omega)
    have hdeg := chebC_natDegree (show 1 ≤ k.val by omega)
    conv_lhs => arg 2; rw [← hdeg]
    exact hmon.leadingCoeff

lemma chebChangeMat_det (ℓ : ℕ) : (chebChangeMat ℓ).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (chebChangeMat_upperTriangular ℓ)]
  simp [chebChangeMat_diag]

lemma xElemReal_eq_sum_pbReal (hℓ3 : 3 ≤ ℓ) (k : Fin ((ℓ - 1) / 2)) :
    xElemReal ℓ k = ∑ i : Fin ((ℓ - 1) / 2), chebChangeMat ℓ i k • pbReal hℓ3 i := by
  unfold xElemReal chebChangeMat
  split_ifs with hk0
  · have h0lt : 0 < (ℓ - 1) / 2 := Nat.zero_lt_of_lt k.isLt
    rw [Finset.sum_eq_single ⟨0, h0lt⟩]
    · simp [pbReal_apply]
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hdeg : (chebC k.val).natDegree = k.val := chebC_natDegree (by omega)
    have hpoly : chebC k.val = ∑ i ∈ Finset.range ((ℓ - 1) / 2),
        Polynomial.C ((chebC k.val).coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range' (chebC k.val) ((ℓ - 1) / 2) (by rw [hdeg]; exact k.isLt)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Polynomial.C_mul_X_pow_eq_monomial (R := ℤ)).symm
    conv_lhs => rw [hpoly, map_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i =>
      AdjoinRoot.mk (minPolyXi ℓ) (Polynomial.C ((chebC k.val).coeff i) * Polynomial.X ^ i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    change AdjoinRoot.mk (minPolyXi ℓ) (Polynomial.C ((chebC k.val).coeff i.val) * Polynomial.X ^ i.val) =
      (chebC k.val).coeff i.val • pbReal hℓ3 i
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, pbReal_apply, zsmul_eq_mul]
    rfl

/-- Free `ℤ`-basis `{x_0, ..., x_{d-1}}` of `RealRing ℓ`. -/
def xBasisReal (hℓ3 : 3 ≤ ℓ) : Module.Basis (Fin ((ℓ - 1) / 2)) ℤ (RealRing ℓ) :=
  let f : RealRing ℓ →ₗ[ℤ] RealRing ℓ := Matrix.toLin (pbReal hℓ3) (pbReal hℓ3) (chebChangeMat ℓ)
  have hf : IsUnit (LinearMap.toMatrix (pbReal hℓ3) (pbReal hℓ3) f).det := by
    rw [LinearMap.toMatrix_toLin, chebChangeMat_det]
    exact isUnit_one
  (pbReal hℓ3).map (LinearEquiv.ofIsUnitDet hf)

lemma xBasisReal_apply (hℓ3 : 3 ≤ ℓ) (k : Fin ((ℓ - 1) / 2)) :
    xBasisReal hℓ3 k = xElemReal ℓ k := by
  dsimp [xBasisReal]
  rw [LinearEquiv.ofIsUnitDet_apply, Matrix.toLin_self, xElemReal_eq_sum_pbReal hℓ3 k]

/-- Coordinate map `CycloGauss ℓ → (Fin d → GaussianInt)` in the `ℤ[i]`-basis `{x_0, ..., x_{d-1}}`. -/
def toCoords (hℓ3 : 3 ≤ ℓ) (a : CycloGauss ℓ) : Fin ((ℓ - 1) / 2) → GaussianInt :=
  fun k => ⟨(xBasisReal hℓ3).repr a.re k, (xBasisReal hℓ3).repr a.im k⟩

/-- Reconstruction map `(Fin d → GaussianInt) → CycloGauss ℓ`. -/
def fromCoords (ℓ : ℕ) (c : Fin ((ℓ - 1) / 2) → GaussianInt) : CycloGauss ℓ :=
  ∑ k : Fin ((ℓ - 1) / 2), CycloGauss.gaussToR ℓ (c k) * CycloGauss.xElem ℓ k

lemma fromCoords_re (ℓ : ℕ) (c : Fin ((ℓ - 1) / 2) → GaussianInt) :
    (fromCoords ℓ c).re = ∑ k : Fin ((ℓ - 1) / 2), (c k).re • xElemReal ℓ k := by
  unfold fromCoords
  have hre : ∀ s : Finset (Fin ((ℓ - 1) / 2)),
      (∑ k ∈ s, CycloGauss.gaussToR ℓ (c k) * CycloGauss.xElem ℓ k).re =
      ∑ k ∈ s, (CycloGauss.gaussToR ℓ (c k) * CycloGauss.xElem ℓ k).re := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CycloGauss.add_re, ih]
  rw [hre]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cycloGauss_xElem_eq, CycloGauss.mul_re]
  simp [CycloGauss.gaussToR, zsmul_eq_mul]

lemma fromCoords_im (ℓ : ℕ) (c : Fin ((ℓ - 1) / 2) → GaussianInt) :
    (fromCoords ℓ c).im = ∑ k : Fin ((ℓ - 1) / 2), (c k).im • xElemReal ℓ k := by
  unfold fromCoords
  have him : ∀ s : Finset (Fin ((ℓ - 1) / 2)),
      (∑ k ∈ s, CycloGauss.gaussToR ℓ (c k) * CycloGauss.xElem ℓ k).im =
      ∑ k ∈ s, (CycloGauss.gaussToR ℓ (c k) * CycloGauss.xElem ℓ k).im := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CycloGauss.add_im, ih]
  rw [him]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cycloGauss_xElem_eq, CycloGauss.mul_im]
  simp [CycloGauss.gaussToR, zsmul_eq_mul]

lemma fromCoords_toCoords (hℓ3 : 3 ≤ ℓ) (a : CycloGauss ℓ) :
    fromCoords ℓ (toCoords hℓ3 a) = a := by
  apply CycloGauss.ext
  · rw [fromCoords_re]
    simp_rw [toCoords, ← xBasisReal_apply hℓ3]
    exact (xBasisReal hℓ3).sum_repr a.re
  · rw [fromCoords_im]
    simp_rw [toCoords, ← xBasisReal_apply hℓ3]
    exact (xBasisReal hℓ3).sum_repr a.im

lemma toCoords_fromCoords (hℓ3 : 3 ≤ ℓ) (c : Fin ((ℓ - 1) / 2) → GaussianInt) :
    toCoords hℓ3 (fromCoords ℓ c) = c := by
  funext k
  ext
  · dsimp [toCoords]
    rw [fromCoords_re]
    simp_rw [← xBasisReal_apply hℓ3]
    rw [map_sum, finsupp_sum_apply]
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · dsimp [toCoords]
    rw [fromCoords_im]
    simp_rw [← xBasisReal_apply hℓ3]
    rw [map_sum, finsupp_sum_apply]
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma emb_fromCoords (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (j : Fin ((ℓ - 1) / 2))
    (c : Fin ((ℓ - 1) / 2) → GaussianInt) :
    emb hℓ_odd hℓ3 j (fromCoords ℓ c) =
      ∑ k : Fin ((ℓ - 1) / 2), gaussToC (c k) * emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ k) := by
  unfold fromCoords
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, emb_gaussToR]

/-! ## Modular Coordinates: `CycloGaussMod ℓ m ≃ (Fin d → ZMod m × ZMod m)` -/

/-- Basis elements `redMod (xElem k)` in `CycloGaussMod ℓ m`. -/
def xElemMod (ℓ m : ℕ) (k : Fin ((ℓ - 1) / 2)) : CycloGaussMod ℓ m :=
  CycloGaussMod.redMod ℓ m (CycloGauss.xElem ℓ k)

/-- Build an element of `CycloGaussMod ℓ m` from `2d` coordinates in `ZMod m`. -/
def fromCoordsMod (ℓ m : ℕ) (c : Fin ((ℓ - 1) / 2) → ZMod m × ZMod m) : CycloGaussMod ℓ m :=
  ∑ k : Fin ((ℓ - 1) / 2),
    ⟨((c k).1 : RealRingMod ℓ m), ((c k).2 : RealRingMod ℓ m)⟩ * xElemMod ℓ m k

lemma redMod_fromCoords (ℓ m : ℕ) (c : Fin ((ℓ - 1) / 2) → GaussianInt) :
    CycloGaussMod.redMod ℓ m (fromCoords ℓ c) =
      fromCoordsMod ℓ m (fun k => (((c k).re : ZMod m), ((c k).im : ZMod m))) := by
  unfold fromCoords fromCoordsMod xElemMod
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  congr 1
  apply CycloGaussMod.ext <;> simp [CycloGaussMod.redMod, CycloGauss.gaussToR, map_intCast]

lemma fromCoordsMod_surjective (hℓ3 : 3 ≤ ℓ) (m : ℕ) [NeZero m] :
    Function.Surjective (fromCoordsMod ℓ m) := by
  intro y
  -- First show `redReal ℓ m : RealRing ℓ →+* RealRingMod ℓ m` is surjective
  have hsurjR : Function.Surjective (CycloGaussMod.redReal ℓ m) := by
    intro r
    induction r using AdjoinRoot.induction_on with | ih p =>
    -- Lift `p : Polynomial (ZMod m)` to `Polynomial ℤ`
    let q : Polynomial ℤ :=
      ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i
    refine ⟨AdjoinRoot.mk (minPolyXi ℓ) q, ?_⟩
    rw [CycloGaussMod.redReal, AdjoinRoot.lift_mk]
    have hq_map : q.map (Int.castRingHom (ZMod m)) = p := by
      ext i
      rw [Polynomial.coeff_map]
      have hcoeff : q.coeff i = ∑ j ∈ Finset.range (p.natDegree + 1),
          (Polynomial.C ((p.coeff j).val : ℤ) * Polynomial.X ^ j).coeff i := by
        dsimp [q]
        exact map_sum (Polynomial.lcoeff ℤ i) _ _
      rw [hcoeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hi
      · rw [map_natCast, ZMod.natCast_zmod_val]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
    rw [← Polynomial.eval₂_map, hq_map]
    have hmk : ∀ f : Polynomial (ZMod m),
        Polynomial.eval₂ (AdjoinRoot.of ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))))
          (AdjoinRoot.root ((minPolyXi ℓ).map (Int.castRingHom (ZMod m)))) f =
        AdjoinRoot.mk ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))) f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [Polynomial.eval₂_add, map_add, h₁, h₂]
      | monomial n a =>
        rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact hmk p
  obtain ⟨r1, hr1⟩ := hsurjR y.re
  obtain ⟨r2, hr2⟩ := hsurjR y.im
  let a : CycloGauss ℓ := ⟨r1, r2⟩
  have ha : CycloGaussMod.redMod ℓ m a = y := by
    apply CycloGaussMod.ext
    · exact hr1
    · exact hr2
  refine ⟨fun k => (((toCoords hℓ3 a k).re : ZMod m), ((toCoords hℓ3 a k).im : ZMod m)), ?_⟩
  rw [← redMod_fromCoords, fromCoords_toCoords hℓ3 a, ha]

lemma fromCoordsMod_bijective (hℓ3 : 3 ≤ ℓ) (m : ℕ) [NeZero m] :
    Function.Bijective (fromCoordsMod ℓ m) := by
  have : Finite (CycloGaussMod ℓ m) := CycloGaussMod.finite_cycloGaussMod ℓ m hℓ3
  have : Fintype (CycloGaussMod ℓ m) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin ((ℓ - 1) / 2) → ZMod m × ZMod m) =
      Fintype.card (CycloGaussMod ℓ m) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        CycloGaussMod.natCard_cycloGaussMod ℓ m hℓ3, Nat.card_fun, Nat.card_prod,
        Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin,
        ← sq, ← pow_mul, mul_comm 2]
  exact (Fintype.bijective_iff_surjective_and_card (fromCoordsMod ℓ m)).mpr
    ⟨fromCoordsMod_surjective hℓ3 m, hcard⟩

/-- Equivalence `CycloGaussMod ℓ m ≃ (Fin d → ZMod m × ZMod m)` showing there are `≤ m^(2d)`
additive homomorphisms `CycloGaussMod ℓ m →+ ZMod m`. -/
lemma natCard_addMonoidHom_cycloGaussMod_le (hℓ3 : 3 ≤ ℓ) (m : ℕ) [NeZero m] :
    Nat.card (CycloGaussMod ℓ m →+ ZMod m) ≤ m ^ (2 * ((ℓ - 1) / 2)) := by
  let evalF : (CycloGaussMod ℓ m →+ ZMod m) → (Fin ((ℓ - 1) / 2) → ZMod m × ZMod m) :=
    fun Λ k => (Λ (xElemMod ℓ m k), Λ (⟨0, 1⟩ * xElemMod ℓ m k))
  have hinj : Function.Injective evalF := by
    intro Λ₁ Λ₂ heq
    ext y
    obtain ⟨c, rfl⟩ := fromCoordsMod_surjective hℓ3 m y
    unfold fromCoordsMod
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit : (⟨((c k).1 : RealRingMod ℓ m), ((c k).2 : RealRingMod ℓ m)⟩ : CycloGaussMod ℓ m) *
        xElemMod ℓ m k =
        ((c k).1.val : ℕ) • xElemMod ℓ m k + ((c k).2.val : ℕ) • (⟨0, 1⟩ * xElemMod ℓ m k) := by
      have hnat : ∀ n : ℕ, ((n : CycloGaussMod ℓ m).re = (n : RealRingMod ℓ m)) ∧
          ((n : CycloGaussMod ℓ m).im = 0) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => simp [ih]
      have hcast : ∀ a : ZMod m, ((a.val : ℕ) : RealRingMod ℓ m) = (a : RealRingMod ℓ m) := by
        intro a
        rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_zmod_val]
      have h1 : (⟨((c k).1 : RealRingMod ℓ m), ((c k).2 : RealRingMod ℓ m)⟩ : CycloGaussMod ℓ m) =
          (((c k).1.val : ℕ) : CycloGaussMod ℓ m) +
          (((c k).2.val : ℕ) : CycloGaussMod ℓ m) * ⟨0, 1⟩ := by
        apply CycloGaussMod.ext
        · rw [CycloGaussMod.add_re, CycloGaussMod.mul_re,
              (hnat (c k).1.val).1, (hnat (c k).2.val).1, (hnat (c k).2.val).2, hcast]
          simp
        · rw [CycloGaussMod.add_im, CycloGaussMod.mul_im,
              (hnat (c k).1.val).2, (hnat (c k).2.val).1, (hnat (c k).2.val).2, hcast]
          simp
      rw [h1, add_mul, mul_assoc, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsplit, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul]
    have hk := congrFun heq k
    simp only [evalF, Prod.mk.injEq] at hk
    rw [hk.1, hk.2]
  calc Nat.card (CycloGaussMod ℓ m →+ ZMod m)
      ≤ Nat.card (Fin ((ℓ - 1) / 2) → ZMod m × ZMod m) := Nat.card_le_card_of_injective evalF hinj
    _ = m ^ (2 * ((ℓ - 1) / 2)) := by
      rw [Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
          Nat.card_eq_fintype_card, Fintype.card_fin, ← sq, ← pow_mul, mul_comm 2]

/-! ## Vandermonde Matrix, Companion Diagonalization, and `V⁻¹` Entry Bound -/

/-- The `d × d` Vandermonde matrix `W_{j, k} = (xiVal ℓ j)^k`. -/
def Wmat (ℓ : ℕ) : Matrix (Fin ((ℓ - 1) / 2)) (Fin ((ℓ - 1) / 2)) ℝ :=
  Matrix.vandermonde (xiVal ℓ)

/-- The `d × d` real embedding matrix `V_{j, k} = σ_j(x_k)`. -/
def Vmat (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) : Matrix (Fin ((ℓ - 1) / 2)) (Fin ((ℓ - 1) / 2)) ℝ :=
  fun j k => embReal hℓ_odd hℓ3 j (xElemReal ℓ k)

lemma Vmat_eq_Wmat_mul_U (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) :
    Vmat hℓ_odd hℓ3 = Wmat ℓ * (chebChangeMat ℓ).map (Int.castRingHom ℝ) := by
  ext j k
  rw [Vmat, xElemReal_eq_sum_pbReal hℓ3 k, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, pbReal_apply, map_pow]
  have hroot : embReal hℓ_odd hℓ3 j (AdjoinRoot.root (minPolyXi ℓ)) = xiVal ℓ j :=
    AdjoinRoot.lift_root _
  rw [hroot, Wmat, Matrix.vandermonde_apply]
  simp [mul_comm]

lemma xiVal_injective (hℓ3 : 3 ≤ ℓ) : Function.Injective (xiVal ℓ) := by
  intro j₁ j₂ heq
  unfold xiVal at heq
  have hcos : Real.cos (2 * Real.pi * ((j₁.val : ℝ) + 1) / (ℓ : ℝ)) =
      Real.cos (2 * Real.pi * ((j₂.val : ℝ) + 1) / (ℓ : ℝ)) := by linarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem : ∀ j : Fin ((ℓ - 1) / 2),
      2 * Real.pi * ((j.val : ℝ) + 1) / (ℓ : ℝ) ∈ Set.Icc 0 Real.pi := by
    intro j
    constructor
    · positivity
    · rw [div_le_iff₀ hℓpos]
      have hj : 2 * (j.val + 1) ≤ ℓ := by omega
      have hjR : (2 : ℝ) * ((j.val : ℝ) + 1) ≤ (ℓ : ℝ) := by exact_mod_cast hj
      nlinarith [Real.pi_pos]
  have harg := Real.strictAntiOn_cos.injOn (hmem j₁) (hmem j₂) hcos
  have hval : (j₁.val : ℝ) + 1 = (j₂.val : ℝ) + 1 := by
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    have h1 := congrArg (· * (ℓ : ℝ)) harg
    rw [div_mul_cancel₀ _ hℓpos.ne', div_mul_cancel₀ _ hℓpos.ne'] at h1
    exact mul_left_cancel₀ h2pi h1
  exact Fin.ext (by exact_mod_cast (by linarith : (j₁.val : ℝ) = (j₂.val : ℝ)))

lemma Wmat_det_ne_zero (hℓ3 : 3 ≤ ℓ) : (Wmat ℓ).det ≠ 0 := by
  rw [Wmat, Matrix.det_vandermonde]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr (fun h => ne_of_gt hj (xiVal_injective hℓ3 h))

lemma Vmat_det_eq_Wmat_det (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) :
    (Vmat hℓ_odd hℓ3).det = (Wmat ℓ).det := by
  rw [Vmat_eq_Wmat_mul_U, Matrix.det_mul]
  have hdetU : ((chebChangeMat ℓ).map (Int.castRingHom ℝ)).det = 1 := by
    have h := (RingHom.map_det (Int.castRingHom ℝ) (chebChangeMat ℓ)).symm
    change ((chebChangeMat ℓ).map (Int.castRingHom ℝ)).det = ((chebChangeMat ℓ).det : ℝ) at h
    rw [h, chebChangeMat_det, Int.cast_one]
  rw [hdetU, mul_one]

lemma Vmat_det_ne_zero (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) :
    (Vmat hℓ_odd hℓ3).det ≠ 0 := by
  rw [Vmat_det_eq_Wmat_det]
  exact Wmat_det_ne_zero hℓ3

/-- Integer matrix of left multiplication by `r : RealRing ℓ` in the power basis `pbReal`. -/
def leftMulReal (hℓ3 : 3 ≤ ℓ) (r : RealRing ℓ) :
    Matrix (Fin ((ℓ - 1) / 2)) (Fin ((ℓ - 1) / 2)) ℤ :=
  fun i k => (pbReal hℓ3).repr (r * pbReal hℓ3 k) i

lemma leftMulReal_one (hℓ3 : 3 ≤ ℓ) : leftMulReal hℓ3 1 = 1 := by
  ext i k
  simp [leftMulReal, Matrix.one_apply, Finsupp.single_apply, eq_comm]

lemma leftMulReal_mul (hℓ3 : 3 ≤ ℓ) (r s : RealRing ℓ) :
    leftMulReal hℓ3 (r * s) = leftMulReal hℓ3 r * leftMulReal hℓ3 s := by
  ext i k
  rw [Matrix.mul_apply]
  unfold leftMulReal
  have hs : s * pbReal hℓ3 k = ∑ j, (pbReal hℓ3).repr (s * pbReal hℓ3 k) j • pbReal hℓ3 j :=
    ((pbReal hℓ3).sum_repr _).symm
  conv_lhs => rw [mul_assoc, hs, Finset.mul_sum, map_sum, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma leftMulReal_add (hℓ3 : 3 ≤ ℓ) (r s : RealRing ℓ) :
    leftMulReal hℓ3 (r + s) = leftMulReal hℓ3 r + leftMulReal hℓ3 s := by
  ext i k
  simp [leftMulReal, add_mul]

lemma leftMulReal_neg (hℓ3 : 3 ≤ ℓ) (r : RealRing ℓ) :
    leftMulReal hℓ3 (-r) = -leftMulReal hℓ3 r := by
  ext i k
  simp [leftMulReal, neg_mul]

lemma Wmat_mul_leftMulReal (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (r : RealRing ℓ) :
    Wmat ℓ * (leftMulReal hℓ3 r).map (Int.castRingHom ℝ) =
      Matrix.diagonal (fun j => embReal hℓ_odd hℓ3 j r) * Wmat ℓ := by
  ext j k
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  have hrepr : r * pbReal hℓ3 k = ∑ i, leftMulReal hℓ3 r i k • pbReal hℓ3 i :=
    ((pbReal hℓ3).sum_repr _).symm
  have hemb := congrArg (embReal hℓ_odd hℓ3 j) hrepr
  rw [map_mul, map_sum] at hemb
  have hroot : embReal hℓ_odd hℓ3 j (AdjoinRoot.root (minPolyXi ℓ)) = xiVal ℓ j :=
    AdjoinRoot.lift_root _
  rw [pbReal_apply, map_pow, hroot] at hemb
  have hW : ∀ i : Fin ((ℓ - 1) / 2), Wmat ℓ j i = xiVal ℓ j ^ i.val := fun i => by
    rw [Wmat, Matrix.vandermonde_apply]
  rw [hW k, hemb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hW i, zsmul_eq_mul, map_mul, map_intCast, pbReal_apply, map_pow, hroot, Matrix.map_apply]
  simp [mul_comm]

lemma sum_embReal_eq_trace (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (r : RealRing ℓ) :
    ∑ j : Fin ((ℓ - 1) / 2), embReal hℓ_odd hℓ3 j r = ((leftMulReal hℓ3 r).trace : ℝ) := by
  have hinv : IsUnit (Wmat ℓ).det := isUnit_iff_ne_zero.mpr (Wmat_det_ne_zero hℓ3)
  have hdiag : Matrix.diagonal (fun j => embReal hℓ_odd hℓ3 j r) =
      Wmat ℓ * (leftMulReal hℓ3 r).map (Int.castRingHom ℝ) * (Wmat ℓ)⁻¹ := by
    rw [Wmat_mul_leftMulReal, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  have htr := congrArg Matrix.trace hdiag
  rw [Matrix.trace_diagonal] at htr
  rw [htr, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mul]
  simp [Matrix.trace]

lemma one_le_abs_Vmat_det (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) :
    (1 : ℝ) ≤ |(Vmat hℓ_odd hℓ3).det| := by
  let G_int : Matrix (Fin ((ℓ - 1) / 2)) (Fin ((ℓ - 1) / 2)) ℤ :=
    fun k l => (leftMulReal hℓ3 (xElemReal ℓ k * xElemReal ℓ l)).trace
  have hG_eq : (Vmat hℓ_odd hℓ3)ᵀ * Vmat hℓ_odd hℓ3 = G_int.map (Int.castRingHom ℝ) := by
    ext k l
    rw [Matrix.mul_apply, Matrix.map_apply]
    dsimp [G_int, Vmat]
    rw [← sum_embReal_eq_trace hℓ_odd hℓ3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
  have hdet_sq : (Vmat hℓ_odd hℓ3).det ^ 2 = (G_int.det : ℝ) := by
    calc (Vmat hℓ_odd hℓ3).det ^ 2
        = ((Vmat hℓ_odd hℓ3)ᵀ).det * (Vmat hℓ_odd hℓ3).det := by rw [Matrix.det_transpose, sq]
      _ = ((Vmat hℓ_odd hℓ3)ᵀ * Vmat hℓ_odd hℓ3).det := (Matrix.det_mul _ _).symm
      _ = (G_int.map (Int.castRingHom ℝ)).det := by rw [hG_eq]
      _ = (G_int.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) G_int).symm
  have hG_ne : G_int.det ≠ 0 := by
    intro h0
    have hsq0 : (Vmat hℓ_odd hℓ3).det ^ 2 = 0 := by rw [hdet_sq, h0, Int.cast_zero]
    exact Vmat_det_ne_zero hℓ_odd hℓ3 (sq_eq_zero_iff.mp hsq0)
  have h1 : (1 : ℝ) ≤ |(G_int.det : ℝ)| := by
    have hZ : (1 : ℤ) ≤ |G_int.det| := Int.one_le_abs hG_ne
    have hR : ((1 : ℤ) : ℝ) ≤ (|G_int.det| : ℤ) := by exact_mod_cast hZ
    simpa [Int.cast_abs] using hR
  have hnn : 0 ≤ (G_int.det : ℝ) := by rw [← hdet_sq]; positivity
  have hsq1 : (1 : ℝ) ≤ |(Vmat hℓ_odd hℓ3).det| ^ 2 := by
    rw [sq_abs, hdet_sq]
    rwa [abs_of_nonneg hnn] at h1
  nlinarith [abs_nonneg (Vmat hℓ_odd hℓ3).det]

private lemma abs_det_le_of_entry_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (n.factorial : ℝ) * B ^ n := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(↑(Equiv.Perm.sign σ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        have hprod_le : ∀ s : Finset (Fin n), ∏ i ∈ s, |A (σ i) i| ≤ B ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB
        simpa using hprod_le Finset.univ
    _ = (n.factorial : ℝ) * B ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Every entry of `V⁻¹` has absolute value at most `2^d * d!`. -/
lemma abs_Vmat_inv_le (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (k j : Fin ((ℓ - 1) / 2)) :
    |(Vmat hℓ_odd hℓ3)⁻¹ k j| ≤ (2 : ℝ) ^ ((ℓ - 1) / 2) * (((ℓ - 1) / 2).factorial : ℝ) := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul, abs_inv]
  have hdet1 : (1 : ℝ) ≤ |(Vmat hℓ_odd hℓ3).det| := one_le_abs_Vmat_det hℓ_odd hℓ3
  have hinv_le1 : |(Vmat hℓ_odd hℓ3).det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdet1
  have hadj : |(Vmat hℓ_odd hℓ3).adjugate k j| ≤
      (2 : ℝ) ^ ((ℓ - 1) / 2) * (((ℓ - 1) / 2).factorial : ℝ) := by
    rw [Matrix.adjugate_apply]
    -- Use `adjugate_apply`: `(adj A) k j = det (updateRow A j (Pi.single k 1))`
    have hupd : ∀ r c : Fin ((ℓ - 1) / 2),
        |(Matrix.updateRow (Vmat hℓ_odd hℓ3) j (Pi.single k 1)) r c| ≤ 2 := by
      intro r c
      by_cases hr : r = j
      · subst hr
        rw [Matrix.updateRow_self]
        by_cases hc : c = k
        · subst hc; simp
        · simp [Pi.single_eq_of_ne hc]
      · rw [Matrix.updateRow_ne hr]
        exact abs_embReal_xElemReal_le_two hℓ_odd hℓ3 r c
    simpa [mul_comm] using abs_det_le_of_entry_le
      (Matrix.updateRow (Vmat hℓ_odd hℓ3) j (Pi.single k 1)) (by norm_num) hupd
  calc |(Vmat hℓ_odd hℓ3).det|⁻¹ * |(Vmat hℓ_odd hℓ3).adjugate k j|
      ≤ 1 * |(Vmat hℓ_odd hℓ3).adjugate k j| :=
        mul_le_mul_of_nonneg_right hinv_le1 (abs_nonneg _)
    _ ≤ (2 : ℝ) ^ ((ℓ - 1) / 2) * (((ℓ - 1) / 2).factorial : ℝ) := by linarith

/-! ## Integer Norm `normZ : CycloGauss ℓ → ℤ`, Adjugate Denominator, and Coprimality -/

/-- `2d × 2d` integer matrix of left multiplication by `b : CycloGauss ℓ`. -/
def leftMulCG (hℓ3 : 3 ≤ ℓ) (b : CycloGauss ℓ) :
    Matrix (Fin ((ℓ - 1) / 2) ⊕ Fin ((ℓ - 1) / 2))
           (Fin ((ℓ - 1) / 2) ⊕ Fin ((ℓ - 1) / 2)) ℤ :=
  Matrix.fromBlocks
    (leftMulReal hℓ3 b.re) (-leftMulReal hℓ3 b.im)
    (leftMulReal hℓ3 b.im) (leftMulReal hℓ3 b.re)

lemma leftMulCG_one (hℓ3 : 3 ≤ ℓ) : leftMulCG hℓ3 1 = 1 := by
  unfold leftMulCG
  simp [leftMulReal_one, show leftMulReal hℓ3 0 = 0 from by ext i k; simp [leftMulReal],
    Matrix.fromBlocks_one]

lemma leftMulCG_mul (hℓ3 : 3 ≤ ℓ) (a b : CycloGauss ℓ) :
    leftMulCG hℓ3 (a * b) = leftMulCG hℓ3 a * leftMulCG hℓ3 b := by
  unfold leftMulCG
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;> simp [leftMulReal_add, leftMulReal_neg, leftMulReal_mul, sub_eq_add_neg, add_comm]

/-- Integer norm `N_{K/ℚ}(b) = det(leftMulCG b) ∈ ℤ`. -/
def normZ (hℓ3 : 3 ≤ ℓ) (b : CycloGauss ℓ) : ℤ :=
  (leftMulCG hℓ3 b).det

lemma normZ_mul (hℓ3 : 3 ≤ ℓ) (a b : CycloGauss ℓ) :
    normZ hℓ3 (a * b) = normZ hℓ3 a * normZ hℓ3 b := by
  rw [normZ, leftMulCG_mul, Matrix.det_mul, normZ, normZ]

lemma normZ_one (hℓ3 : 3 ≤ ℓ) : normZ hℓ3 1 = 1 := by
  rw [normZ, leftMulCG_one, Matrix.det_one]

lemma normZ_eq_prod_norm_sq (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (b : CycloGauss ℓ) :
    (normZ hℓ3 b : ℝ) = ∏ j : Fin ((ℓ - 1) / 2), ‖emb hℓ_odd hℓ3 j b‖ ^ 2 := by
  -- Work in `ℂ`: conjugate `leftMulCG b` by `P = [[W, i*W], [W, -i*W]]`
  set d := (ℓ - 1) / 2
  let WC : Matrix (Fin d) (Fin d) ℂ := (Wmat ℓ).map Complex.ofRealHom
  let P : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
    Matrix.fromBlocks WC (Complex.I • WC) WC ((-Complex.I) • WC)
  let Q : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
    Matrix.fromBlocks ((2 : ℂ)⁻¹ • WC⁻¹) ((2 : ℂ)⁻¹ • WC⁻¹)
      ((-(Complex.I / 2)) • WC⁻¹) ((Complex.I / 2) • WC⁻¹)
  have hWC_det : WC.det ≠ 0 := by
    have h1 : WC.det = ((Wmat ℓ).det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom (Wmat ℓ)).symm
    rw [h1]
    exact Complex.ofReal_ne_zero.mpr (Wmat_det_ne_zero hℓ3)
  have hWC_unit : IsUnit WC.det := isUnit_iff_ne_zero.mpr hWC_det
  have hPQ : P * Q = 1 := by
    dsimp [P, Q]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have hmul : WC * WC⁻¹ = 1 := Matrix.mul_nonsing_inv WC hWC_unit
    congr 1
    · simp only [Matrix.mul_smul, Matrix.smul_mul, hmul, smul_smul]
      rw [← add_smul]
      have : (2 : ℂ)⁻¹ + -(Complex.I / 2) * Complex.I = 1 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, one_smul]
    · simp only [Matrix.mul_smul, Matrix.smul_mul, hmul, smul_smul]
      rw [← add_smul]
      have : (2 : ℂ)⁻¹ + (Complex.I / 2) * Complex.I = 0 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, zero_smul]
    · simp only [Matrix.mul_smul, Matrix.smul_mul, hmul, smul_smul]
      rw [← add_smul]
      have : (2 : ℂ)⁻¹ + -(Complex.I / 2) * -Complex.I = 0 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, zero_smul]
    · simp only [Matrix.mul_smul, Matrix.smul_mul, hmul, smul_smul]
      rw [← add_smul]
      have : (2 : ℂ)⁻¹ + (Complex.I / 2) * -Complex.I = 1 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, one_smul]
  have hW_rel : ∀ r : RealRing ℓ,
      WC * (leftMulReal hℓ3 r).map (Int.castRingHom ℂ) =
        Matrix.diagonal (fun j => (embReal hℓ_odd hℓ3 j r : ℂ)) * WC := by
    intro r
    have hR := Wmat_mul_leftMulReal hℓ_odd hℓ3 r
    have hC := congrArg (Matrix.map · Complex.ofRealHom) hR
    rw [Matrix.map_mul, Matrix.map_mul] at hC
    convert hC using 1
    · congr 1
    · congr 1
      ext i j; simp [Matrix.diagonal]
      split_ifs <;> simp
  let D1 : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => emb hℓ_odd hℓ3 j b)
  let D2 : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => starRingEnd ℂ (emb hℓ_odd hℓ3 j b))
  have hP_mul : P * (leftMulCG hℓ3 b).map (Int.castRingHom ℂ) =
      Matrix.fromBlocks D1 0 0 D2 * P := by
    have hmap : (leftMulCG hℓ3 b).map (Int.castRingHom ℂ) =
        Matrix.fromBlocks ((leftMulReal hℓ3 b.re).map (Int.castRingHom ℂ))
          (-((leftMulReal hℓ3 b.im).map (Int.castRingHom ℂ)))
          ((leftMulReal hℓ3 b.im).map (Int.castRingHom ℂ))
          ((leftMulReal hℓ3 b.re).map (Int.castRingHom ℂ)) := by
      ext (i | i) (j | j) <;> simp [leftMulCG]
    rw [hmap]
    change Matrix.fromBlocks WC (Complex.I • WC) WC ((-Complex.I) • WC) * _ =
      Matrix.fromBlocks D1 0 0 D2 * Matrix.fromBlocks WC (Complex.I • WC) WC ((-Complex.I) • WC)
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h1 := hW_rel b.re
    have h2 := hW_rel b.im
    have hD1_eq : D1 = Matrix.diagonal (fun j => (embReal hℓ_odd hℓ3 j b.re : ℂ)) +
        Complex.I • Matrix.diagonal (fun j => (embReal hℓ_odd hℓ3 j b.im : ℂ)) := by
      ext i j; simp [D1, emb, Matrix.diagonal]; split_ifs <;> ring
    have hD2_eq : D2 = Matrix.diagonal (fun j => (embReal hℓ_odd hℓ3 j b.re : ℂ)) -
        Complex.I • Matrix.diagonal (fun j => (embReal hℓ_odd hℓ3 j b.im : ℂ)) := by
      ext i j
      simp only [D2, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs
      · change starRingEnd ℂ ((embReal hℓ_odd hℓ3 i b.re : ℂ) + (embReal hℓ_odd hℓ3 i b.im : ℂ) * Complex.I) = _
        simp [Complex.conj_ofReal, Complex.conj_I]; ring
      · simp
    congr 1
    · rw [Matrix.smul_mul, h1, h2, hD1_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_neg, Matrix.smul_mul, h1, h2, hD1_eq, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
          Matrix.zero_mul, add_zero]
      abel
    · rw [Matrix.smul_mul, h1, h2, hD2_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.zero_mul, zero_add]
      rw [neg_smul, sub_eq_add_neg]
    · rw [Matrix.mul_neg, Matrix.smul_mul, h1, h2, hD2_eq, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
          mul_neg, Complex.I_mul_I, neg_neg, one_smul,
          Matrix.zero_mul, smul_zero, zero_add]
      abel
  have hdetC : ((normZ hℓ3 b : ℝ) : ℂ) = ((∏ j : Fin d, ‖emb hℓ_odd hℓ3 j b‖ ^ 2 : ℝ) : ℂ) := by
    have hdet_P_ne : P.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hPQ
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hdet_eq := congrArg Matrix.det hP_mul
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.fromBlocks D1 0 0 D2).det P.det] at hdet_eq
    have hdet_cancel := mul_left_cancel₀ hdet_P_ne hdet_eq
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_diagonal,
        ← Finset.prod_mul_distrib] at hdet_cancel
    have hlhs : ((leftMulCG hℓ3 b).map (Int.castRingHom ℂ)).det = ((normZ hℓ3 b : ℝ) : ℂ) := by
      have h := (RingHom.map_det (Int.castRingHom ℂ) (leftMulCG hℓ3 b)).symm
      simpa [normZ] using h
    rw [hlhs] at hdet_cancel
    rw [hdet_cancel, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
  exact Complex.ofReal_injective hdetC

lemma normZ_conj (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (b : CycloGauss ℓ) :
    normZ hℓ3 (CycloGauss.conj ℓ b) = normZ hℓ3 b := by
  have hR : (normZ hℓ3 (CycloGauss.conj ℓ b) : ℝ) = (normZ hℓ3 b : ℝ) := by
    rw [normZ_eq_prod_norm_sq hℓ_odd hℓ3, normZ_eq_prod_norm_sq hℓ_odd hℓ3]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [emb_conj, RCLike.norm_conj]
  exact_mod_cast hR

lemma normZ_nonneg (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (b : CycloGauss ℓ) :
    0 ≤ normZ hℓ3 b := by
  have hR : (0 : ℝ) ≤ (normZ hℓ3 b : ℝ) := by
    rw [normZ_eq_prod_norm_sq hℓ_odd hℓ3]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  exact_mod_cast hR

lemma normZ_pos_of_emb_ne_zero (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (b : CycloGauss ℓ)
    (hb : ∀ j : Fin ((ℓ - 1) / 2), emb hℓ_odd hℓ3 j b ≠ 0) :
    0 < normZ hℓ3 b := by
  have hR : (0 : ℝ) < (normZ hℓ3 b : ℝ) := by
    rw [normZ_eq_prod_norm_sq hℓ_odd hℓ3]
    exact Finset.prod_pos fun j _ => sq_pos_of_pos (norm_pos_iff.mpr (hb j))
  exact_mod_cast hR

/-- Coordinate vector of `a : CycloGauss ℓ` in the `2d` power basis `(pbReal, i * pbReal)`. -/
def vecOfCG (hℓ3 : 3 ≤ ℓ) (a : CycloGauss ℓ) : Fin ((ℓ - 1) / 2) ⊕ Fin ((ℓ - 1) / 2) → ℤ :=
  Sum.elim ((pbReal hℓ3).repr a.re) ((pbReal hℓ3).repr a.im)

/-- Inverse of `vecOfCG`. -/
def cgOfVec (hℓ3 : 3 ≤ ℓ) (v : Fin ((ℓ - 1) / 2) ⊕ Fin ((ℓ - 1) / 2) → ℤ) : CycloGauss ℓ :=
  ⟨∑ i, v (Sum.inl i) • pbReal hℓ3 i, ∑ i, v (Sum.inr i) • pbReal hℓ3 i⟩

lemma cgOfVec_vecOfCG (hℓ3 : 3 ≤ ℓ) (a : CycloGauss ℓ) :
    cgOfVec hℓ3 (vecOfCG hℓ3 a) = a := by
  apply CycloGauss.ext
  · exact (pbReal hℓ3).sum_repr a.re
  · exact (pbReal hℓ3).sum_repr a.im

lemma vecOfCG_mul (hℓ3 : 3 ≤ ℓ) (b a : CycloGauss ℓ) :
    vecOfCG hℓ3 (b * a) = (leftMulCG hℓ3 b).mulVec (vecOfCG hℓ3 a) := by
  have hreal : ∀ r s : RealRing ℓ,
      ⇑((pbReal hℓ3).repr (r * s)) = (leftMulReal hℓ3 r).mulVec ⇑((pbReal hℓ3).repr s) := by
    intro r s
    funext i
    rw [Matrix.mulVec, dotProduct]
    have hs : s = ∑ k, (pbReal hℓ3).repr s k • pbReal hℓ3 k := ((pbReal hℓ3).sum_repr s).symm
    conv_lhs => rw [hs, Finset.mul_sum, map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  funext x
  cases x with
  | inl i =>
    simp only [vecOfCG, Sum.elim_inl, CycloGauss.mul_re, leftMulCG, Matrix.fromBlocks_mulVec,
      Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_sub, Finsupp.sub_apply, sub_eq_add_neg]
    have h1 := congrFun (hreal b.re a.re) i
    have h2 := congrFun (hreal b.im a.im) i
    rw [h1, h2]
  | inr i =>
    simp only [vecOfCG, Sum.elim_inr, CycloGauss.mul_im, leftMulCG, Matrix.fromBlocks_mulVec,
      Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_add, Finsupp.add_apply]
    have h1 := congrFun (hreal b.re a.im) i
    have h2 := congrFun (hreal b.im a.re) i
    rw [h1, h2, add_comm]

/-- Adjugate denominator identity: there exists `b_adj : CycloGauss ℓ` with `b * b_adj = normZ b`. -/
lemma exists_mul_eq_normZ (hℓ3 : 3 ≤ ℓ) (b : CycloGauss ℓ) :
    ∃ c : CycloGauss ℓ, b * c = (normZ hℓ3 b : CycloGauss ℓ) := by
  let v1 := vecOfCG hℓ3 1
  let c := cgOfVec hℓ3 ((leftMulCG hℓ3 b).adjugate.mulVec v1)
  refine ⟨c, ?_⟩
  have hvec_c : vecOfCG hℓ3 c = (leftMulCG hℓ3 b).adjugate.mulVec v1 := by
    funext x
    cases x with
    | inl i =>
      dsimp [vecOfCG, c, cgOfVec]
      rw [map_sum, finsupp_sum_apply]
      simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    | inr i =>
      dsimp [vecOfCG, c, cgOfVec]
      rw [map_sum, finsupp_sum_apply]
      simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmul : vecOfCG hℓ3 (b * c) = vecOfCG hℓ3 (normZ hℓ3 b : CycloGauss ℓ) := by
    rw [vecOfCG_mul, hvec_c, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    funext x
    cases x with
    | inl i =>
      simp only [Pi.smul_apply, smul_eq_mul, v1, vecOfCG, Sum.elim_inl, CycloGauss.one_re,
        CycloGauss.intCast_re, normZ]
      have : ((leftMulCG hℓ3 b).det : RealRing ℓ) = (leftMulCG hℓ3 b).det • (1 : RealRing ℓ) := by
        simp [zsmul_eq_mul]
      rw [this, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    | inr i =>
      simp [v1, vecOfCG]
  have hcg := congrArg (cgOfVec hℓ3) hmul
  rwa [cgOfVec_vecOfCG, cgOfVec_vecOfCG] at hcg

/-- Coprimality criterion: `redMod ℓ m b` is a unit iff `Nat.Coprime m (normZ b).natAbs`. -/
lemma isUnit_redMod_iff_coprime (hℓ3 : 3 ≤ ℓ) (m : ℕ) [NeZero m] (b : CycloGauss ℓ) :
    IsUnit (CycloGaussMod.redMod ℓ m b) ↔ Nat.Coprime m (normZ hℓ3 b).natAbs := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := fromCoordsMod_surjective hℓ3 m ((u⁻¹ : (CycloGaussMod ℓ m)ˣ) : CycloGaussMod ℓ m)
    let a : CycloGauss ℓ := fromCoords ℓ (fun k => ⟨((c k).1.val : ℤ), ((c k).2.val : ℤ)⟩)
    have ha : CycloGaussMod.redMod ℓ m a = ((u⁻¹ : (CycloGaussMod ℓ m)ˣ) : CycloGaussMod ℓ m) := by
      rw [redMod_fromCoords]
      convert hc using 1
      congr 1; funext k; ext <;> simp
    have hprod : CycloGaussMod.redMod ℓ m (b * a) = 1 := by
      rw [map_mul, ← hu, ha, Units.mul_inv]
    -- Therefore `(leftMulCG (b * a) - 1)` has all entries divisible by `m`!
    have hmod_mat : ((leftMulCG hℓ3 (b * a)).map (Int.castRingHom (ZMod m))) = 1 := by
      -- Since `redMod (b * a - 1) = 0`, `b * a - 1` has coordinates divisible by `m`
      -- Even cleaner: for every `x : CycloGauss ℓ`, `redMod ((b * a - 1) * x) = 0`!
      -- Check entries of `leftMulReal ((b * a).re - 1)` and `leftMulReal (b * a).im` are 0 mod m!
      have hre1 : CycloGaussMod.redReal ℓ m (b * a).re = 1 := by
        have := congrArg CycloGaussMod.re hprod; simpa [CycloGaussMod.redMod] using this
      have him0 : CycloGaussMod.redReal ℓ m (b * a).im = 0 := by
        have := congrArg CycloGaussMod.im hprod; simpa [CycloGaussMod.redMod] using this
      have hreal_mod : ∀ r : RealRing ℓ, CycloGaussMod.redReal ℓ m r = 0 →
          (leftMulReal hℓ3 r).map (Int.castRingHom (ZMod m)) = 0 := by
        intro r hr0
        ext i k
        simp only [Matrix.map_apply, Matrix.zero_apply]
        have hzero : CycloGaussMod.redReal ℓ m (r * pbReal hℓ3 k) = 0 := by
          rw [map_mul, hr0, zero_mul]
        have hsum := ((pbReal hℓ3).sum_repr (r * pbReal hℓ3 k)).symm
        have hred := congrArg (CycloGaussMod.redReal ℓ m) hsum
        rw [hzero, map_sum] at hred
        have hmon : ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))).Monic :=
          (minPolyXi_monic hℓ3).map _
        by_cases hm1 : m = 1
        · subst hm1; exact Subsingleton.elim _ _
        · have : Fact (1 < m) := ⟨by have := NeZero.ne m; omega⟩
          let pbm := AdjoinRoot.powerBasis' hmon
          have hdim : pbm.dim = (ℓ - 1) / 2 := by
            change ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))).natDegree = (ℓ - 1) / 2
            rw [(minPolyXi_monic hℓ3).natDegree_map, minPolyXi_natDegree hℓ3]
          let bm := pbm.basis.reindex (finCongr hdim)
          have hred_pb : ∀ j : Fin ((ℓ - 1) / 2),
              CycloGaussMod.redReal ℓ m (pbReal hℓ3 j) = bm j := by
            intro j
            rw [pbReal_apply, map_pow]
            have hr : CycloGaussMod.redReal ℓ m (AdjoinRoot.root (minPolyXi ℓ)) =
                AdjoinRoot.root ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))) :=
              AdjoinRoot.lift_root _
            rw [hr]
            simp [bm, pbm, AdjoinRoot.powerBasis'_gen]
          have hrepr_zero := congrArg (fun x => bm.repr x i) hred.symm
          rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, finsupp_sum_apply] at hrepr_zero
          have hterm : ∀ j : Fin ((ℓ - 1) / 2),
              bm.repr (CycloGaussMod.redReal ℓ m ((pbReal hℓ3).repr (r * pbReal hℓ3 k) j • pbReal hℓ3 j)) i =
              if j = i then (((pbReal hℓ3).repr (r * pbReal hℓ3 k) j : ℤ) : ZMod m) else 0 := by
            intro j
            rw [zsmul_eq_mul, map_mul, map_intCast, hred_pb j]
            have hsmul : (((pbReal hℓ3).repr (r * pbReal hℓ3 k) j : ℤ) : RealRingMod ℓ m) * bm j =
                (((pbReal hℓ3).repr (r * pbReal hℓ3 k) j : ℤ) : ZMod m) • bm j := by
              rw [Algebra.smul_def]; rfl
            rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                Module.Basis.repr_self, Finsupp.single_apply]
            split_ifs <;> simp
          simp_rw [hterm] at hrepr_zero
          simpa [leftMulReal] using hrepr_zero
      have hA : (leftMulReal hℓ3 (b * a).re).map (Int.castRingHom (ZMod m)) = 1 := by
        have h0 := hreal_mod ((b * a).re - 1) (by rw [map_sub, hre1, map_one, sub_self])
        have hsub : leftMulReal hℓ3 ((b * a).re - 1) = leftMulReal hℓ3 (b * a).re - 1 := by
          rw [sub_eq_add_neg, leftMulReal_add, leftMulReal_neg, leftMulReal_one, ← sub_eq_add_neg]
        rw [hsub] at h0
        ext i j
        have hij := congrFun (congrFun h0 i) j
        simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply, sub_eq_zero] at hij
        simpa [Matrix.one_apply] using hij
      have hB : (leftMulReal hℓ3 (b * a).im).map (Int.castRingHom (ZMod m)) = 0 :=
        hreal_mod (b * a).im him0
      ext (i | i) (j | j)
      · have := congrFun (congrFun hA i) j; simpa [leftMulCG, Matrix.one_apply] using this
      · have := congrFun (congrFun hB i) j; simpa [leftMulCG] using this
      · have := congrFun (congrFun hB i) j; simpa [leftMulCG] using this
      · have := congrFun (congrFun hA i) j; simpa [leftMulCG, Matrix.one_apply] using this
    have hdet1 : ((normZ hℓ3 b : ℤ) : ZMod m) * ((normZ hℓ3 a : ℤ) : ZMod m) = 1 := by
      have h := congrArg Matrix.det hmod_mat
      have hmd : ((leftMulCG hℓ3 (b * a)).map (Int.castRingHom (ZMod m))).det =
          ((normZ hℓ3 (b * a) : ℤ) : ZMod m) :=
        (RingHom.map_det (Int.castRingHom (ZMod m)) (leftMulCG hℓ3 (b * a))).symm
      rw [hmd, Matrix.det_one, normZ_mul, Int.cast_mul] at h
      exact h
    have hunit : IsUnit ((normZ hℓ3 b : ℤ) : ZMod m) :=
      isUnit_iff_exists_inv.mpr ⟨_, hdet1⟩
    have hunit_abs : IsUnit ((normZ hℓ3 b).natAbs : ZMod m) := by
      rcases Int.natAbs_eq (normZ hℓ3 b) with h | h
      · have heq := congrArg (Int.castRingHom (ZMod m)) h
        simp only [map_natCast] at heq
        change ((normZ hℓ3 b : ℤ) : ZMod m) = ((normZ hℓ3 b).natAbs : ZMod m) at heq
        rwa [← heq]
      · have heq := congrArg (Int.castRingHom (ZMod m)) h
        simp only [map_neg, map_natCast] at heq
        change ((normZ hℓ3 b : ℤ) : ZMod m) = -((normZ hℓ3 b).natAbs : ZMod m) at heq
        have hneg : ((normZ hℓ3 b).natAbs : ZMod m) = -((normZ hℓ3 b : ℤ) : ZMod m) := by
          rw [heq, neg_neg]
        rw [hneg]
        exact hunit.neg
    exact (ZMod.isUnit_iff_coprime _ _).mp hunit_abs |>.symm
  · intro hcop
    obtain ⟨c, hc⟩ := exists_mul_eq_normZ hℓ3 b
    have hunit_abs : IsUnit ((normZ hℓ3 b).natAbs : ZMod m) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
    have hunit_z : IsUnit ((normZ hℓ3 b : ℤ) : ZMod m) := by
      rcases Int.natAbs_eq (normZ hℓ3 b) with h | h
      · have heq := congrArg (Int.castRingHom (ZMod m)) h
        simp only [map_natCast] at heq
        change ((normZ hℓ3 b : ℤ) : ZMod m) = ((normZ hℓ3 b).natAbs : ZMod m) at heq
        rwa [heq]
      · have heq := congrArg (Int.castRingHom (ZMod m)) h
        simp only [map_neg, map_natCast] at heq
        change ((normZ hℓ3 b : ℤ) : ZMod m) = -((normZ hℓ3 b).natAbs : ZMod m) at heq
        rw [heq]
        exact hunit_abs.neg
    obtain ⟨v, hv⟩ := hunit_z
    have hred := congrArg (CycloGaussMod.redMod ℓ m) hc
    rw [map_mul, map_intCast] at hred
    let invN : CycloGaussMod ℓ m := ⟨(((v⁻¹ : (ZMod m)ˣ) : ZMod m) : RealRingMod ℓ m), 0⟩
    refine isUnit_iff_exists_inv.mpr ⟨CycloGaussMod.redMod ℓ m c * invN, ?_⟩
    rw [← mul_assoc, hred]
    have hN : ((normZ hℓ3 b : ℤ) : CycloGaussMod ℓ m) = ⟨(((v : (ZMod m)ˣ) : ZMod m) : RealRingMod ℓ m), 0⟩ := by
      apply CycloGaussMod.ext
      · change (((normZ hℓ3 b : ℤ) : ZMod m) : RealRingMod ℓ m) = _
        rw [hv]
      · simp
    rw [hN]
    apply CycloGaussMod.ext
    · change (((v : (ZMod m)ˣ) : ZMod m) : RealRingMod ℓ m) *
          (((v⁻¹ : (ZMod m)ˣ) : ZMod m) : RealRingMod ℓ m) - 0 * 0 = 1
      rw [mul_zero, sub_zero, ← map_mul, Units.mul_inv, map_one]
    · simp [invN]

end RingAlg

end PyjamaUpper
