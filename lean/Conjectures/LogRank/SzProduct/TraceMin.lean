import Conjectures.LogRank.SzProduct.TraceFirst
import Conjectures.LogRank.SzProduct.TraceLeast

/- First minimization in the prediction recursion of Song–Zhang, Lemma 3.7.
Only the simultaneous list estimate (7) is used from Lemma 3.5. -/
namespace SZC.Trace
open Matrix Finset

noncomputable section
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

omit [Fintype ι] in
lemma moment₂_outer (a : τ → ι → ℝ) (c : τ → ℝ) :
    moment₂ a c = ∑ t, c t • vecMulVec (a t) (a t) := by
  ext i j
  simp only [moment₂, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, mul_assoc]

lemma moment₂_act {W : Matrix ι ι ℝ} (hw : Wᵀ = W) (a : τ → ι → ℝ) (c : τ → ℝ) :
    W * moment₂ a c * W = moment₂ (fun t => W *ᵥ a t) c := by
  rw [moment₂_outer, moment₂_outer]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hw]

lemma moment_act (T : Matrix ι ι ℝ) (a : τ → ι → ℝ) (c : τ → ℝ) :
    T *ᵥ moment a c = moment (fun t => T *ᵥ a t) c := by
  ext i
  simp only [moment, mulVec, dotProduct, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring

private abbrev Channels (ι : Type*) := ((ι × ι) ⊕ (ι × ι × ι)) ⊕ ι

private def design (n k : ℝ) (T W : Matrix ι ι ℝ) (a : τ → ι → ℝ) :
    Matrix (Channels ι) τ ℝ := Matrix.of fun u t =>
  match u with
  | .inl (.inl ij) => Real.sqrt k * (W *ᵥ a t) ij.1 * (W *ᵥ a t) ij.2
  | .inl (.inr j) => k * (W *ᵥ a t) j.1 * (W *ᵥ a t) j.2.1 * (W *ᵥ a t) j.2.2
  | .inr i => n^5 * (T *ᵥ a t) i

private def target (n : ℝ) (T : Matrix ι ι ℝ) : Matrix (Channels ι) ι ℝ :=
  Matrix.of fun u j => match u with
  | .inl _ => 0
  | .inr i => n^5 * T i j

private lemma as_squares (n k : ℝ) (hk : 0 ≤ k) (T W : Matrix ι ι ℝ) (hw : Wᵀ = W)
    (a : τ → ι → ℝ) (v : ι → ℝ) (c : τ → ℝ) :
    cost n k T W a v c = (∑ i, (W *ᵥ v) i ^ 2) +
      ∑ i, ((target n T *ᵥ v) i - (design n k T W a *ᵥ c) i) ^ 2 := by
  let E := (target n T *ᵥ v) - (design n k T W a *ᵥ c)
  have formula (j : Channels ι) :
      E j = (∑ i, target n T j i * v i) - ∑ t, design n k T W a j t * c t := rfl
  have two (ij : ι × ι) :
      E (.inl (.inl ij)) = -(Real.sqrt k) * (W * moment₂ a c * W) ij.1 ij.2 := by
    rw [formula, moment₂_act hw]
    simp only [target, design, moment₂, of_apply, zero_mul, sum_const_zero, zero_sub]
    rw [neg_mul, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have three (j : ι × ι × ι) :
      E (.inl (.inr j)) = -k * moment₃ W a c j := by
    rw [formula]
    simp only [target, design, moment₃, of_apply, zero_mul, sum_const_zero, zero_sub]
    rw [neg_mul, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have last (i : ι) :
      E (.inr i) = n^5 * (T *ᵥ (v - moment a c)) i := by
    rw [formula, mulVec_sub, Pi.sub_apply, moment_act]
    change (∑ j, n^5 * T i j * v j) - (∑ t, n^5 * (T *ᵥ a t) i * c t) =
      n^5 * ((∑ j, T i j * v j) - ∑ t, c t * (T *ᵥ a t) i)
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => by ring)
      (sum_congr rfl fun _ _ => by ring)
  change cost n k T W a v c = (∑ i, (W *ᵥ v) i ^ 2) + ∑ i, E i ^ 2
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [two, three, last, mul_pow, neg_sq, Real.sq_sqrt hk,
    ← Finset.mul_sum, ← pow_mul, Fintype.sum_prod_type, cost, hs_sum]
  ring

/-- The exact variational identity, including attainment, for the first step. -/
def First (n k : ℝ) (T W : Matrix ι ι ℝ) (a : τ → ι → ℝ)
    (F : Matrix ι ι ℝ) : Prop :=
  F.PosDef ∧ ∀ v, IsLeast (Set.range (cost n k T W a v)) (v ⬝ᵥ (F *ᵥ v))

theorem first_exists (n k : ℝ) (hk : 0 ≤ k) (T W : Matrix ι ι ℝ)
    (hw : Wᵀ = W) (hww : (W * W).PosDef) (a : τ → ι → ℝ) :
    ∃ F, First n k T W a F := by
  obtain ⟨F,C,hF,hit,hlo⟩ := least W (design n k T W a) (target n T) (by rwa [hw])
  refine ⟨F,hF,fun v => ⟨⟨C *ᵥ v,?_⟩,?_⟩⟩
  · rw [as_squares n k hk T W hw, hit]
  · rintro _ ⟨c,rfl⟩
    rw [as_squares n k hk T W hw]
    exact hlo v c

variable [DecidableEq ι]

theorem first_trace {n k d : ℝ} (hn : 1 ≤ n) (hk : 0 < k) (hk2 : k^2 ≤ n)
    (hd : 0 < d) (hdn : d ≤ n+1)
    {S T J W F : Matrix ι ι ℝ} {a : τ → ι → ℝ}
    (hs1 : hs S = 1) (hinv : T * S = 1) (ht : T.PosSemidef) (hj : J.PosSemidef)
    (hw : Wᵀ = W) (hw2 : W * W = 1 + J + d⁻¹ • (T*T))
    (h7 : lists n k d T J a) (hf : First n k T W a F) :
    trace F⁻¹ ≤ 10^8 * n/k := by
  have hsym : F⁻¹ᵀ = F⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hf.1.inv.isHermitian.eq
  have hinvF := F.mul_nonsing_inv (F.isUnit_iff_isUnit_det.mp hf.1.isUnit)
  refine bound_of_first hn hk hk2 hd hdn hs1 hinv ht hj hw hw2 hsym hinvF h7 ?_
  intro v
  obtain ⟨c,hc⟩ := (hf.2 v).1
  exact ⟨c,hc.le⟩

end
end SZC.Trace
