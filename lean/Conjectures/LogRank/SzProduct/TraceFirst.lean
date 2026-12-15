import Conjectures.LogRank.SzProduct.Trace

/- The first variational step and the summation over the coordinate vectors
in Song–Zhang, Lemmas 3.7 and 3.13. -/
namespace SZC.Trace

open Matrix Finset
noncomputable section
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

def moment (a : τ → ι → ℝ) (c : τ → ℝ) (j : ι) : ℝ :=
  ∑ t, c t * a t j

def moment₂ (a : τ → ι → ℝ) (c : τ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ t, c t * a t i * a t j

def moment₃ (W : Matrix ι ι ℝ) (a : τ → ι → ℝ) (c : τ → ℝ) (j : ι × ι × ι) : ℝ :=
  ∑ t, c t * (W *ᵥ a t) j.1 * (W *ᵥ a t) j.2.1 * (W *ᵥ a t) j.2.2

def rows (a : τ → ι → ℝ) (c : ι → τ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i => moment a (c i)

omit [Fintype ι] in
lemma moment₂_symm (a : τ → ι → ℝ) (c : τ → ℝ) :
    (moment₂ a c)ᵀ = moment₂ a c := by
  ext i j
  simp only [moment₂, transpose_apply, of_apply]
  exact sum_congr rfl fun t _ => by ring

/-- First-stage cost, with the nonnegative cubic contribution placed last. -/
def cost (n k : ℝ) (T W : Matrix ι ι ℝ) (a : τ → ι → ℝ) (v : ι → ℝ) (c : τ → ℝ) : ℝ :=
  (∑ i, (W *ᵥ v) i ^ 2) +
  k * hs (W * moment₂ a c * W) +
  n^10 * (∑ i, (T *ᵥ (v - moment a c)) i ^ 2) +
  k^2 * (∑ j, moment₃ W a c j ^ 2)

/-- The trace version of (7), uniform in the coefficient lists at a fixed anchor. -/
def lists (n k d : ℝ) (T J : Matrix ι ι ℝ) (a : τ → ι → ℝ) : Prop :=
  ∀ c : ι → τ → ℝ,
    traceEstimate n k d T J (rows a c) (fun i => moment₂ a (c i))

lemma hs_rows {R : Matrix ι ι ℝ} (hR : Rᵀ = R) (X : Matrix ι ι ℝ) :
    hs (X * R) = ∑ i, ∑ j, (R *ᵥ X i) j ^ 2 := by
  rw [hs_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hR, mulVec_transpose]
  simp only [Matrix.mul_apply, vecMul, dotProduct, transpose_apply]
  exact congrArg (fun u : ℝ => u ^ 2) (sum_congr rfl fun t _ => by
    have eq : R j t = R t j := congrArg (fun M : Matrix ι ι ℝ => M t j) hR
    rw [eq])

variable [DecidableEq ι]

lemma row_eval {F Z : Matrix ι ι ℝ} (hz : Zᵀ = Z) (hf : F * Z = 1) (i : ι) :
    Z i ⬝ᵥ (F *ᵥ Z i) = Z i i := by
  have eq : F *ᵥ Z i = Pi.single i 1 := by
    ext j
    have e : Z i = fun t => Z t i := congrArg (fun M : Matrix ι ι ℝ => M i) hz.symm
    rw [e]
    change (F * Z) j i = _
    rw [hf, Matrix.one_apply, Pi.single_apply]
  rw [eq, dotProduct_single_one]

/-- Summing the selected inequalities at the rows of the symmetric inverse
and omitting the last square gives (48). -/
theorem budget {n k : ℝ} {T W F Z : Matrix ι ι ℝ} {a : τ → ι → ℝ}
    (ht : Tᵀ = T) (hw : Wᵀ = W) (hz : Zᵀ = Z) (hf : F * Z = 1)
    (h : ∀ v : ι → ℝ, ∃ c : τ → ℝ, cost n k T W a v c ≤ v ⬝ᵥ (F *ᵥ v)) :
    ∃ c : ι → τ → ℝ,
      hs (Z*W) + k * (∑ i, hs (W*moment₂ a (c i)*W)) +
        n^10 * hs ((Z-rows a c)*T) ≤ trace Z := by
  choose c hc using fun i => h (Z i)
  refine ⟨c, ?_⟩
  rw [hs_rows hw, hs_rows ht, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := hc i
  rw [row_eval hz hf] at hi
  unfold cost at hi
  have h0 : 0 ≤ k^2 * (∑ j, moment₃ W a (c i) j ^ 2) :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right h0).trans hi

/-- Conclusion of (48)–(54) starting with a variational upper comparison
for F and the simultaneous list estimate at the anchor. -/
theorem bound_of_first {n k d : ℝ} (hn : 1 ≤ n) (hk : 0 < k) (hk2 : k^2 ≤ n)
    (hd : 0 < d) (hdn : d ≤ n+1)
    {S T J W F Z : Matrix ι ι ℝ} {a : τ → ι → ℝ}
    (hs1 : hs S = 1) (hinv : T * S = 1) (ht : T.PosSemidef) (hj : J.PosSemidef)
    (hw : Wᵀ = W) (hw2 : W * W = 1 + J + d⁻¹ • (T*T))
    (hz : Zᵀ = Z) (hf : F * Z = 1)
    (h7 : lists n k d T J a)
    (h : ∀ v : ι → ℝ, ∃ c : τ → ℝ, cost n k T W a v c ≤ v ⬝ᵥ (F *ᵥ v)) :
    trace Z ≤ 10^8 * n/k := by
  have hts : Tᵀ = T := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using ht.isHermitian.eq
  obtain ⟨c,hc⟩ := budget hts hw hz hf h
  exact bound hn hk hk2 hd hdn hs1 hinv ht hj hw hw2
    (fun i => moment₂_symm a (c i)) (h7 c) hc

end
end SZC.Trace
