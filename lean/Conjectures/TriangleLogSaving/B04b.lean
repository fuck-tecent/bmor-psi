import Mathlib
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

lemma b04bLogDet {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) :
    Real.log M.det ≤ M.trace-(Fintype.card ι : ℝ) := by
  rw [hM.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [Real.log_prod (fun i hi => (hM.eigenvalues_pos i).ne')]
  calc
    _ ≤ ∑ i : ι, (hM.isHermitian.eigenvalues i-1) :=
      sum_le_sum (fun i hi => Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))
    _ = _ := by
      have ht := hM.isHermitian.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id,id_eq] at ht
      rw [sum_sub_distrib,← ht]; simp

lemma b04bSqrt {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    (CFC.sqrt K).IsHermitian ∧ CFC.sqrt K*CFC.sqrt K = K := by
  refine ⟨(CFC.sqrt_nonneg K).posSemidef.isHermitian,?_⟩
  rw [← sq,CFC.sq_sqrt K hK.nonneg]

lemma b04bPositive {ι : Type} [Fintype ι] [DecidableEq ι]
    (K S : Matrix ι ι ℝ) (g : ι → ℝ) (hK : (1-K).PosSemidef)
    (hS : S.IsHermitian) (hSS : S*S = K) (hg : ∀ i, -1 < g i) :
    (1-K+S*Matrix.diagonal (fun i => 1+g i)*S).PosDef := by
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i => 1+g i)
  have hD : D.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    linarith [hg i]
  have hP : (S*D*S).PosSemidef := by
    simpa only [hS.eq] using hD.posSemidef.conjTranspose_mul_mul_same S
  have hM : (1-K+S*D*S).IsHermitian := (hK.add hP).isHermitian
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hM
  intro x hx
  have hq : star x ⬝ᵥ ((S*D*S)*ᵥx) = star (S*ᵥx) ⬝ᵥ (D*ᵥ(S*ᵥx)) := by
    simp only [star_trivial,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    have ht : S.transpose = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
    rw [ht]
  rw [add_mulVec,dotProduct_add,hq]
  by_cases hzero : S*ᵥx = 0
  · have hKx : K*ᵥx = 0 := by rw [← hSS,← mulVec_mulVec,hzero,mulVec_zero]
    rw [sub_mulVec,one_mulVec,hKx,sub_zero,hzero,mulVec_zero,dotProduct_zero,add_zero]
    exact dotProduct_star_self_pos_iff.mpr hx
  · exact add_pos_of_nonneg_of_pos (hK.dotProduct_mulVec_nonneg x) (hD.dotProduct_mulVec_pos hzero)

theorem Conjectures.TriangleLogSaving.B04b : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (g : ι → ℝ),
  K.PosSemidef → (1 - K).PosSemidef → (∀ i, -1 < g i) →
  0 < (1 + Matrix.diagonal g * K).det ∧
  Real.log ((1 + Matrix.diagonal g * K).det) ≤ ∑ i, K i i * g i) := by
  intro ι _ _ K g hK hOneK hg
  let S : Matrix ι ι ℝ := CFC.sqrt K
  have hS : S.IsHermitian := (b04bSqrt K hK).1
  have hSS : S*S = K := (b04bSqrt K hK).2
  let M : Matrix ι ι ℝ := 1-K+S*Matrix.diagonal (fun i => 1+g i)*S
  have hM : M.PosDef := b04bPositive K S g hOneK hS hSS hg
  have hMeq : M = 1+S*Matrix.diagonal g*S := by
    have hd : Matrix.diagonal (fun i => 1+g i) = 1+Matrix.diagonal g := by
      rw [← Matrix.diagonal_one,← Matrix.diagonal_add]
    dsimp only [M]
    rw [hd,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hSS]
    abel
  have hdet : (1+Matrix.diagonal g*K).det = M.det := by
    rw [hMeq,← hSS,← Matrix.mul_assoc,
      Matrix.det_one_add_mul_comm (Matrix.diagonal g*S) S,← Matrix.mul_assoc]
  have htrace : M.trace-(Fintype.card ι : ℝ) = ∑ i, K i i*g i := by
    rw [hMeq,Matrix.trace_add,Matrix.trace_one,Matrix.trace_mul_cycle,hSS]
    simp only [add_sub_cancel_left,Matrix.trace]
    change (∑ i, (K*Matrix.diagonal g) i i) = ∑ i, K i i*g i
    simp only [Matrix.mul_diagonal]
  refine ⟨?_,?_⟩
  · rw [hdet]
    exact hM.det_pos
  · rw [hdet]
    exact (b04bLogDet M hM).trans_eq htrace
