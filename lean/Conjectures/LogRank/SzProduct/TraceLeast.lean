import Mathlib

/- Finite real least squares. The comparison of ranges also covers linearly
dependent coefficient lists, as required by Song–Zhang, Lemma 3.7. -/
namespace SZC.Trace

open Matrix Finset
noncomputable section
variable {ι τ γ : Type*} [Fintype ι] [Fintype τ] [Fintype γ]

omit [Fintype ι] in
/-- Solve every normal equation using a single linear rule for the right hand side. -/
theorem solve_normal (A : Matrix γ τ ℝ) (B : Matrix γ ι ℝ) :
    ∃ C : Matrix τ ι ℝ, Aᵀ * (B - A*C) = 0 := by
  have eq : LinearMap.range (Aᵀ*A).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change Aᵀ.rank ≤ (Aᵀ*A).rank
      rw [Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
  have sol (i : ι) : ∃ c : τ → ℝ, (Aᵀ*A) *ᵥ c = Aᵀ *ᵥ B.col i := by
    change (Aᵀ *ᵥ B.col i) ∈ LinearMap.range (Aᵀ*A).mulVecLin
    rw [eq]
    exact ⟨B.col i, rfl⟩
  choose c hc using sol
  let C : Matrix τ ι ℝ := Matrix.of fun j i => c i j
  refine ⟨C, ?_⟩
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, sub_eq_zero]
  ext j i
  exact (congrFun (hc i) j).symm

lemma sq_dot (x : γ → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by
  simp only [dotProduct, sq]

lemma gram_value (R : Matrix γ ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((Rᵀ*R) *ᵥ v) = ∑ i, (R *ᵥ v) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sq_dot]

lemma normal_min {A : Matrix γ τ ℝ} {B : Matrix γ ι ℝ} {C : Matrix τ ι ℝ}
    (h : Aᵀ * (B - A*C) = 0) (v : ι → ℝ) (c : τ → ℝ) :
    (∑ i, ((B - A*C) *ᵥ v) i ^ 2) ≤ ∑ i, ((B *ᵥ v) i - (A *ᵥ c) i) ^ 2 := by
  let x := (B - A*C) *ᵥ v
  let y := A *ᵥ (C *ᵥ v - c)
  have hxy : x ⬝ᵥ y = 0 := by
    dsimp only [x,y]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h,
      zero_mulVec, zero_dotProduct]
  have he : B *ᵥ v - A *ᵥ c = x + y := by
    dsimp only [x,y]
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec]
    abel
  change (∑ i, x i ^ 2) ≤ ∑ i, ((B *ᵥ v - A *ᵥ c) i) ^ 2
  rw [he, sq_dot, sq_dot, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm y x, hxy, ← sq_dot y]
  have p : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [p]

/-- The sum of a positive definite quadratic and the squared least-squares error
is again a positive definite quadratic. The witness works linearly for all v. -/
theorem least (W : Matrix ι ι ℝ) (A : Matrix γ τ ℝ) (B : Matrix γ ι ℝ)
    (hw : (Wᵀ*W).PosDef) :
    ∃ (F : Matrix ι ι ℝ) (C : Matrix τ ι ℝ), F.PosDef ∧
      (∀ v, v ⬝ᵥ (F *ᵥ v) = (∑ i, (W *ᵥ v) i ^ 2) +
        ∑ i, ((B *ᵥ v) i - (A *ᵥ (C *ᵥ v)) i) ^ 2) ∧
      ∀ v c, v ⬝ᵥ (F *ᵥ v) ≤ (∑ i, (W *ᵥ v) i ^ 2) +
        ∑ i, ((B *ᵥ v) i - (A *ᵥ c) i) ^ 2 := by
  obtain ⟨C,h⟩ := solve_normal A B
  let R := B - A*C
  have hR : (Rᵀ*R).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self R
  refine ⟨Wᵀ*W + Rᵀ*R,C,hw.add_posSemidef hR,?_,?_⟩
  · intro v
    rw [add_mulVec, dotProduct_add, gram_value, gram_value]
    simp only [R, sub_mulVec, ← mulVec_mulVec, Pi.sub_apply]
  · intro v c
    rw [add_mulVec, dotProduct_add, gram_value, gram_value]
    exact add_le_add le_rfl (normal_min h v c)

end
end SZC.Trace
