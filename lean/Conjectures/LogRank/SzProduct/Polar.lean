import Mathlib

/- Orthogonal change of row coordinates for the trace form of the
simultaneous tensor estimate in Song–Zhang, Lemma 3.5. -/
namespace SZC.Polar
open Matrix WithLp
open scoped MatrixOrder

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Equal norms induce an isometry on the range even if the maps are singular. -/
private lemma lift_iso (f g : V →ₗ[ℝ] V) (h : ∀ x, ‖f x‖ = ‖g x‖) :
    ∃ L : V →ₗᵢ[ℝ] V, ∀ x, L (f x) = g x := by
  have same (x y : V) (e : f x = f y) : g x = g y := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, ← h, map_sub, e, sub_self, norm_zero]
  choose r hr using fun x : LinearMap.range f =>
    (show ∃ y, f y = x.val from x.property)
  let A : LinearMap.range f →ₗᵢ[ℝ] V :=
    { toFun := fun x => g (r x)
      map_add' := by
        intro x y
        change g _ = g _ + g _
        rw [← map_add]
        exact same _ _ (by rw [map_add, hr, hr, hr]; rfl)
      map_smul' := by
        intro a x
        change g _ = a • g _
        rw [← map_smul]
        exact same _ _ (by rw [map_smul, hr, hr]; rfl)
      norm_map' := by
        intro x
        change ‖g (r x)‖ = ‖x.val‖
        rw [← h,hr] }
  refine ⟨A.extend, fun x => ?_⟩
  let y : LinearMap.range f := ⟨f x, x, rfl⟩
  change A.extend y.val = _
  rw [LinearIsometry.extend_apply]
  exact same (r y) x (hr y)

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma gram_norm (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖B.toEuclideanLin x‖^2 = x.ofLp ⬝ᵥ ((Bᵀ * B) *ᵥ x.ofLp) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [star_trivial]
  rfl

private lemma of_gram (B P : Matrix ι ι ℝ) (h : Bᵀ * B = Pᵀ * P) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ U * B = P := by
  have hn (x : EuclideanSpace ℝ ι) : ‖B.toEuclideanLin x‖ = ‖P.toEuclideanLin x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [gram_norm, gram_norm, h]
  obtain ⟨L,hL⟩ := lift_iso B.toEuclideanLin P.toEuclideanLin hn
  let U := Matrix.toEuclideanLin.symm L.toLinearMap
  have hu : Matrix.toLpLin 2 2 U = L.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap
  have dot (x y : ι → ℝ) : (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
    have hi : inner ℝ (Matrix.toLpLin 2 2 U (toLp 2 y)) (Matrix.toLpLin 2 2 U (toLp 2 x)) =
        inner ℝ (toLp 2 y) (toLp 2 x) := by
      rw [hu]
      exact L.inner_map_map _ _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    exact hi
  refine ⟨U,?_,?_⟩
  · ext i j
    have e := dot (Pi.single i 1) (Pi.single j 1)
    rw [← vecMul_transpose U (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, Pi.single_apply] at e
    exact e
  · apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul_same, hu]
    exact LinearMap.ext hL

private lemma trace_left {U P : Matrix ι ι ℝ} (hu : Uᵀ * U = 1) (hp : P.PosSemidef) :
    |trace (Uᵀ * P)| ≤ trace P := by
  have hpt : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have he : trace (P * U) = trace (Uᵀ * P) := by
    rw [← trace_transpose (P * U), transpose_mul, hpt]
  have hrev : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  have hi : trace (Uᵀ * P * U) = trace P := by
    rw [trace_mul_cycle, hrev, Matrix.one_mul]
  have h (X : Matrix ι ι ℝ) : 0 ≤ trace (Xᵀ * P * X) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hp.conjTranspose_mul_mul_same X).trace_nonneg
  have plus := h (U + 1)
  have minus := h (U - 1)
  simp only [transpose_add, transpose_sub, transpose_one, add_mul, mul_add, sub_mul,
    mul_sub, Matrix.one_mul, Matrix.mul_one, trace_add, trace_sub, he, hi] at plus minus
  exact abs_le.mpr ⟨by linarith only [plus], by linarith only [minus]⟩

theorem exists_left (B : Matrix ι ι ℝ) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ (U*B).PosSemidef ∧ |B.trace| ≤ (U*B).trace := by
  let P := CFC.sqrt (Bᵀ*B)
  have hp : P.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hpt : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have hb : (Bᵀ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have he : Bᵀ * B = Pᵀ * P := by
    rw [hpt, ← sq]
    exact (CFC.sq_sqrt _ hb.nonneg).symm
  obtain ⟨U,hu,hub⟩ := of_gram B P he
  refine ⟨U,hu,hub.symm ▸ hp,?_⟩
  have h := trace_left hu hp
  rwa [← hub, ← Matrix.mul_assoc,hu,Matrix.one_mul] at h

end SZC.Polar
