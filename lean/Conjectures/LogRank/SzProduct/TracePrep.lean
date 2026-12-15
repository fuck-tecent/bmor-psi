import Conjectures.LogRank.SzProduct.TraceFirst

/- The preparatory matrix and the loss of anchors in Song–Zhang,
Lemma 3.13, before the variational estimate. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- Orthogonality against a finite law evaluates any quadratic form. -/
lemma expected {p : X → ℝ} {u : X → ι → ℝ}
    (hu : ∀ i j, ∑ x, p x * u x i * u x j = if i = j then 1 else 0)
    (A : Matrix ι ι ℝ) :
    (∑ x, p x * (u x ⬝ᵥ (A *ᵥ u x))) = trace A := by
  calc
    _ = ∑ x, ∑ i, ∑ j, A i j * (p x * u x i * u x j) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, A i j * (∑ x, p x * u x i * u x j) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [Finset.mul_sum]
    _ = trace A := by simp [hu, Matrix.trace]

private lemma square_root {T J : Matrix ι ι ℝ} {d : ℝ}
    (ht : Tᵀ = T) (hj : J.PosSemidef) (hd : 0 < d) :
    ∃ W : Matrix ι ι ℝ, Wᵀ = W ∧ W.PosDef ∧ (W*W).PosDef ∧
      W * W = 1 + J + d⁻¹ • (T*T) := by
  have ht2 : (T*T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, ht] using
        posSemidef_conjTranspose_mul_self T
  let M := 1 + J + d⁻¹ • (T*T)
  have hm : M.PosDef := (PosDef.one.add_posSemidef hj).add_posSemidef
    (ht2.smul (inv_nonneg.mpr hd.le))
  let W := CFC.sqrt M
  have hw : W.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hww : W * W = M := by
    rw [← sq]
    exact CFC.sq_sqrt _ hm.posSemidef.nonneg
  have hw2 : (W*W).PosDef := hww.symm ▸ hm
  refine ⟨W, ?_, hw.posDef_iff_isUnit.mpr (isUnit_mul_self_iff.mp hw2.isUnit), hw2, hww⟩
  simpa only [conjTranspose_eq_transpose_of_trivial] using hw.isHermitian.eq

private lemma excess {T Q W : Matrix ι ι ℝ} {d : ℝ}
    (ht : Tᵀ = T) (hw : Wᵀ = W) (hww : W * W = 1 + T*Q*T + d⁻¹ • (T*T))
    (s u : ι → ℝ) (hu : T *ᵥ s = u) (hs : ∑ i, s i^2 = 1) :
    (∑ i, (W *ᵥ s) i^2) - 1 = u ⬝ᵥ ((Q + d⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ u) := by
  have v (A : Matrix ι ι ℝ) (ha : Aᵀ = A) : s ᵥ* A = A *ᵥ s := by
    rw [← vecMul_transpose, ha]
  have hs' : s ⬝ᵥ s = 1 := by simpa only [dotProduct, sq] using hs
  have hh : (∑ i, (W *ᵥ s) i^2) = s ⬝ᵥ ((W*W) *ᵥ s) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, v W hw]
    simp only [dotProduct, sq]
  have hQ : s ⬝ᵥ ((T * Q * T) *ᵥ s) = u ⬝ᵥ (Q *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, dotProduct_mulVec, v T ht, hu]
  have hT : s ⬝ᵥ ((T * T) *ᵥ s) = u ⬝ᵥ u := by
    rw [← mulVec_mulVec, hu, dotProduct_mulVec, v T ht, hu]
  rw [hh, hww, add_mulVec, add_mulVec, add_mulVec, one_mulVec,
    smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hs', hQ, hT]
  ring

/-- From the singular coordinates and the matrix certificate of (7), construct
the first-step preconditioner. The last conclusion bounds the bad mass. -/
theorem prepare {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {u : X → ι → ℝ} {σ : ι → ℝ}
    (hσ : ∀ i, 0 < σ i) (hsq : (∑ i, σ i ^ 2) = 1)
    (hu : ∀ i j, ∑ x, p x * u x i * u x j = if i = j then 1 else 0)
    (hsn : ∀ x, ∑ i, (σ i * u x i)^2 = 1)
    {Q : Matrix ι ι ℝ} (hq : Q.PosSemidef) (htr : trace Q = 1) :
    let S := diagonal σ
    let T := diagonal (fun i => (σ i)⁻¹)
    let J := T * Q * T
    let d := (Fintype.card ι : ℝ)
    let s := fun (x : X) (i : ι) => σ i * u x i
    0 < d ∧ hs S = 1 ∧ T*S = 1 ∧ T.PosSemidef ∧ J.PosSemidef ∧
      ∃ W : Matrix ι ι ℝ, Wᵀ = W ∧ W.PosDef ∧ (W*W).PosDef ∧
        W*W = 1 + J + d⁻¹ • (T*T) ∧
        (∑ x ∈ univ.filter (fun x => 17 < ∑ i, (W *ᵥ s x) i ^ 2), p x) ≤ 1/8 := by
  intro S T J d s
  have hd : 0 < d := by
    have hi : Nonempty ι := by
      by_contra! h
      simp at hsq
    unfold d
    positivity
  have hT : Tᵀ = T := diagonal_transpose _
  have hJ : J.PosSemidef := by
    simpa only [J, conjTranspose_eq_transpose_of_trivial, hT] using
      hq.mul_mul_conjTranspose_same T
  obtain ⟨W,hw,hpd,hpos,hww⟩ := square_root hT hJ hd
  refine ⟨hd, ?_, ?_, ?_, hJ, W, hw, hpd, hpos, hww, ?_⟩
  · simpa only [S, Trace.hs, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal, sq]
      using hsq
  · simp [T, S, diagonal_mul_diagonal, fun i => (hσ i).ne']
  · exact PosSemidef.diagonal fun i => inv_nonneg.mpr (hσ i).le
  · let A := Q + d⁻¹ • (1 : Matrix ι ι ℝ)
    have ha : A.PosSemidef := hq.add (PosSemidef.one.smul (inv_nonneg.mpr hd.le))
    have ha2 : trace A = 2 := by
      unfold A
      rw [trace_add, htr, trace_smul, trace_one, smul_eq_mul]
      change 1 + d⁻¹ * d = 2
      rw [inv_mul_cancel₀ hd.ne']
      norm_num
    have hh (x : X) : (∑ i, (W *ᵥ s x) i ^ 2) - 1 = u x ⬝ᵥ (A *ᵥ u x) := by
      refine excess (Q := Q) (d := d) hT hw hww _ _ ?_ (hsn x)
      ext i
      rw [show T = diagonal (fun j => (σ j)⁻¹) from rfl, mulVec_diagonal]
      exact inv_mul_cancel_left₀ (hσ i).ne' _
    have hb : 16 * (∑ x ∈ univ.filter (fun x => 17 < ∑ i, (W *ᵥ s x) i ^ 2), p x)
        ≤ trace A := by
      rw [← expected hu, Finset.sum_filter, Finset.mul_sum]
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (hp x)
        linarith only [hh x, h]
      · rw [mul_zero]
        exact mul_nonneg (hp x) (ha.dotProduct_mulVec_nonneg _)
    linarith only [hb,ha2]

/-- Intersect a set of good anchors with the retained second-moment bound. -/
lemma keep {p f : X → ℝ} (hp : ∀ x, 0 ≤ p x) (good : X → Prop) [DecidablePred good]
    (hg : 3/4 ≤ ∑ x ∈ univ.filter good, p x)
    (hf : (∑ x ∈ univ.filter (fun x => 17 < f x), p x) ≤ 1/8) :
    1/2 ≤ ∑ x ∈ univ.filter (fun x => good x ∧ f x ≤ 17), p x := by
  have h : (∑ x ∈ univ.filter good, p x) ≤
      (∑ x ∈ univ.filter (fun x => good x ∧ f x ≤ 17), p x) +
      ∑ x ∈ univ.filter (fun x => 17 < f x), p x := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases h : good x <;> by_cases u : f x ≤ 17 <;>
      simp [h, u, hp x, ← not_le (a := f x) (b := 17)]
  linarith only [h,hg,hf]

lemma keep_finset {p f : X → ℝ} (hp : ∀ x, 0 ≤ p x) (G : Finset X)
    (hg : 3/4 ≤ ∑ x ∈ G, p x)
    (hf : (∑ x ∈ univ.filter (fun x => 17 < f x), p x) ≤ 1/8) :
    1/2 ≤ ∑ x ∈ G.filter (fun x => f x ≤ 17), p x := by
  classical
  have h : univ.filter (fun x => x ∈ G) = G := by ext; simp
  rw [← h] at hg
  have e := keep hp (fun x => x ∈ G) hg hf
  rwa [← filter_filter, h] at e

/- Lists over any subfamily can be pushed forward to lists over the
whole family, including when two surviving points have identical rows. -/
omit [DecidableEq ι] in
lemma lists_comp {Y : Type} [Fintype Y] {n k d : ℝ} {T J : Matrix ι ι ℝ}
    {a : X → ι → ℝ} (h : lists n k d T J a) (f : Y → X) :
    lists n k d T J (fun y => a (f y)) := by
  classical
  intro c
  let b (i : ι) (x : X) := ∑ y, if f y = x then c i y else 0
  have hb (i : ι) (r : X → ℝ) :
      ∑ x, b i x * r x = ∑ y, c i y * r (f y) := by
    simp only [b, sum_mul]
    rw [sum_comm]
    simp
  have hr : rows a b = rows (fun y => a (f y)) c := by
    ext i j
    exact hb i (fun x => a x j)
  have ht (i : ι) : moment₂ a (b i) = moment₂ (fun y => a (f y)) (c i) := by
    ext j l
    simp only [moment₂, of_apply, mul_assoc]
    exact hb i (fun x => a x j * a x l)
  simpa only [hr, ht] using h b

end
end SZC.Trace
