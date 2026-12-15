import Conjectures.LogRank.SzProduct.TraceMin
import Conjectures.LogRank.SzProduct.TreeOrder

/- The quadratic and cubic tensor costs in Song–Zhang, Lemma 3.7,
written in terms of the Gram matrix of the anchor differences. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

def gram (a : Matrix τ ι ℝ) (F : Matrix ι ι ℝ) := a * F * aᵀ

def stage (n k : ℝ) (T W : Matrix ι ι ℝ) (a : Matrix τ ι ℝ) (F : Matrix ι ι ℝ)
    (v : ι → ℝ) (c : τ → ℝ) : ℝ :=
  let N := gram a F
  (∑ i, (W *ᵥ v) i ^ 2) +
  k * (c ⬝ᵥ ((N ⊙ N) *ᵥ c)) +
  n^10 * (∑ i, (T *ᵥ (v - moment a c)) i ^ 2) +
  k^2 * (c ⬝ᵥ ((N ⊙ N ⊙ N) *ᵥ c))

structure Tower (n k : ℝ) (T W : Matrix ι ι ℝ) (a : Matrix τ ι ℝ)
    (F : ℕ → Matrix ι ι ℝ) : Prop where
  initial : F 0 = W*W
  pos : ∀ j, (F j).PosDef
  mono : Monotone F
  first : First n k T W a (F 1)
  step : ∀ j v, IsLeast (Set.range (stage n k T W a (F j) v)) (v ⬝ᵥ (F (j+1) *ᵥ v))

omit [Fintype τ] in
lemma gram_entry (a : Matrix τ ι ℝ) (R : Matrix ι ι ℝ) (i j : τ) :
    gram a (Rᵀ*R) i j = (R *ᵥ a i) ⬝ᵥ (R *ᵥ a j) := by
  change (a i ᵥ* (Rᵀ*R)) ⬝ᵥ a j = _
  rw [← dotProduct_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma gram_qf (a : Matrix τ ι ℝ) (F : Matrix ι ι ℝ) (c : τ → ℝ) :
    c ⬝ᵥ (gram a F *ᵥ c) = moment a c ⬝ᵥ (F *ᵥ moment a c) := by
  have he : c ᵥ* a = moment a c := by ext; rfl
  rw [gram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, he]

private lemma feature {γ : Type*} [Fintype γ] (f : τ → γ → ℝ)
    (N : Matrix τ τ ℝ) (h : ∀ i j, N i j = f i ⬝ᵥ f j) (c : τ → ℝ) :
    c ⬝ᵥ (N *ᵥ c) = ∑ i, (∑ t, c t * f t i)^2 := by
  let D : Matrix γ τ ℝ := Matrix.of fun i t => f t i
  have e : N = Dᵀ * D := by ext i j; exact h i j
  rw [e, gram_value]
  refine sum_congr rfl fun i _ => ?_
  have ei : (D *ᵥ c) i = ∑ t, c t * f t i :=
    sum_congr rfl fun t _ => mul_comm (f t i) _
  rw [ei]

lemma second_tensor (a : Matrix τ ι ℝ) {R : Matrix ι ι ℝ} (hr : Rᵀ = R) (c : τ → ℝ) :
    let N := gram a (R * R)
    c ⬝ᵥ ((N ⊙ N) *ᵥ c) = hs (R * moment₂ a c * R) := by
  intro N
  let u (t : τ) := R *ᵥ a t
  let f (t : τ) (ij : ι × ι) := u t ij.1 * u t ij.2
  have e (i j : τ) : N i j = u i ⬝ᵥ u j := by
    simpa only [hr] using gram_entry a R i j
  have h (i j : τ) : (N ⊙ N) i j = f i ⬝ᵥ f j := by
    simp only [hadamard_apply, e, dotProduct, f, Fintype.sum_prod_type, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [feature f _ h, moment₂_act hr a c, hs_sum, Fintype.sum_prod_type]
  simp only [f, u, moment₂, of_apply, mul_assoc]

lemma third_tensor (a : Matrix τ ι ℝ) {R : Matrix ι ι ℝ} (hr : Rᵀ = R) (c : τ → ℝ) :
    let N := gram a (R * R)
    c ⬝ᵥ ((N ⊙ N ⊙ N) *ᵥ c) = ∑ j, moment₃ R a c j ^ 2 := by
  intro N
  let u (t : τ) := R *ᵥ a t
  let f (t : τ) (j : ι × ι × ι) := u t j.1 * u t j.2.1 * u t j.2.2
  have e (i j : τ) : N i j = u i ⬝ᵥ u j := by
    simpa only [hr] using gram_entry a R i j
  have h (i j : τ) : (N ⊙ N ⊙ N) i j = f i ⬝ᵥ f j := by
    simp only [hadamard_apply, e, dotProduct, f, Fintype.sum_prod_type, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [feature f _ h]
  simp only [f, u, moment₃, mul_assoc]

lemma stage_cost (n k : ℝ) (T : Matrix ι ι ℝ) {W : Matrix ι ι ℝ} (hw : Wᵀ = W)
    (a : Matrix τ ι ℝ) (v : ι → ℝ) (c : τ → ℝ) :
    stage n k T W a (W*W) v c = cost n k T W a v c := by
  simp only [stage, second_tensor a hw, third_tensor a hw, cost]

lemma qf_nonneg {A : Matrix ι ι ℝ} (h : 0 ≤ A) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  simpa only [star_trivial] using h.posSemidef.dotProduct_mulVec_nonneg v

lemma qf_mono {A B : Matrix ι ι ℝ} (h : A ≤ B) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  simpa only [sub_mulVec, dotProduct_sub, sub_nonneg] using qf_nonneg (sub_nonneg.mpr h) v

lemma le_qf {A B : Matrix ι ι ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) : A ≤ B := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hb.isHermitian.sub ha.isHermitian) ?_
  intro v
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using h v

omit [Fintype τ] in
lemma gram_pos (a : Matrix τ ι ℝ) {F : Matrix ι ι ℝ} (hf : 0 ≤ F) :
    0 ≤ gram a F := by
  simpa only [gram,conjTranspose_eq_transpose_of_trivial] using
    (hf.posSemidef.mul_mul_conjTranspose_same a).nonneg

omit [Fintype τ] in
lemma gram_mono (a : Matrix τ ι ℝ) {F G : Matrix ι ι ℝ} (h : F ≤ G) :
    gram a F ≤ gram a G := by
  rw [← sub_nonneg]
  simpa only [gram, Matrix.mul_sub, Matrix.sub_mul] using gram_pos a (sub_nonneg.mpr h)

lemma stage_mono (n : ℝ) {k : ℝ} (hk : 0 ≤ k) (T W : Matrix ι ι ℝ)
    (a : Matrix τ ι ℝ) {F G : Matrix ι ι ℝ} (hf : 0 ≤ F) (h : F ≤ G)
    (v : ι → ℝ) (c : τ → ℝ) : stage n k T W a F v c ≤ stage n k T W a G v c := by
  have ha := gram_pos a hf
  have hb := gram_pos a (hf.trans h)
  have hh := gram_mono a h
  have h₂ := (Tree.schur_le hh ha).trans (Tree.schur_le' hb hh)
  have h₃ := (Tree.schur_le h₂ ha).trans (Tree.schur_le' (Tree.schur_nonneg hb hb) hh)
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (qf_mono h₂ c) hk)) le_rfl)
    (mul_le_mul_of_nonneg_left (qf_mono h₃ c) (sq_nonneg _))

end
end SZC.Trace
