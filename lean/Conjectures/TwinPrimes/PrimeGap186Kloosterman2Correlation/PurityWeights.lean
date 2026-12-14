import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Matrix

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PurityWeights.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Weight support for a pair of centered chains

The tensor products and infinitesimal tensor actions come from
`Deligne1977HyperKloostermanKl3PrimeBound.NilpotentPurity`, adapted from
Google DeepMind formal-papers under Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/NilpotentPurity.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE

We project a vector killed by the raising operator to one Cartan eigenspace,
then apply the finite-dimensional primitive vector theorem. This applies to
multiple Jordan chains with the same center. We also prove the transposed
statement directly, so the dual argument needs no inverse matrix.
-/

noncomputable section
namespace Dwork.Birch.Weights
open scoped BigOperators Matrix

section Highest

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The Cartan operator is diagonal in the selected basis. -/
structure Relations (w : ι → K) (X Y : Matrix ι ι K) : Prop where
  xy : X * Y - Y * X = Matrix.diagonal w
  hx : Matrix.diagonal w * X - X * Matrix.diagonal w = X + X
  hy : Matrix.diagonal w * Y - Y * Matrix.diagonal w = -(Y + Y)

variable {w : ι → K} {X Y : Matrix ι ι K}

theorem Relations.transpose (h : Relations w X Y) :
    Relations (fun i => -w i) Xᵀ Yᵀ := by
  constructor
  · have hv := congrArg Matrix.transpose h.xy
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose] at hv
    rw [← Matrix.diagonal_neg, ← hv, neg_sub]
  · have hv := congrArg Matrix.transpose h.hx
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_add] at hv
    rw [← Matrix.diagonal_neg, neg_mul, mul_neg, ← hv]
    abel
  · have hv := congrArg Matrix.transpose h.hy
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_neg, Matrix.transpose_add] at hv
    rw [← Matrix.diagonal_neg, neg_mul, mul_neg, ← hv]
    abel

theorem Relations.step (h : Relations w X Y) (i j : ι) (hij : X i j ≠ 0) :
    w i = w j + 2 := by
  have he := congrArg (fun A => A i j) h.hx
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  apply mul_right_cancel₀ hij
  linear_combination he

theorem Relations.primitive [CharZero K] (h : Relations w X Y) {v : ι → K}
    (hv : X *ᵥ v = 0) (i : ι) (hi : v i ≠ 0) : ∃ n : ℕ, w i = n := by
  classical
  by_cases h0 : Matrix.diagonal w = 0
  · exact ⟨0, by simpa using congrArg (fun A => A i i) h0⟩
  let : LieRing (Matrix ι ι K) := LieRing.ofAssociativeRing
  have ht : IsSl2Triple (Matrix.diagonal w) X Y := by
    exact ⟨h0, h.xy, by rw [Ring.lie_def, h.hx, two_nsmul],
      by rw [Ring.lie_def, h.hy, two_nsmul]⟩
  let u : ι → K := fun j => if w j = w i then v j else 0
  have hu : u ≠ 0 := fun hz => hi (by simpa [u] using congrFun hz i)
  have hH : Matrix.diagonal w *ᵥ u = w i • u := by
    ext j
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    simp only [u]
    split_ifs with he
    · rw [he]
    · rw [mul_zero, mul_zero]
  have hX : X *ᵥ u = 0 := by
    ext j
    by_cases hj : w j = w i + 2
    · trans (X *ᵥ v) j
      · refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : X j b = 0
        · simp only [hb, zero_mul]
        have he : w b = w i := add_right_cancel ((h.step j b hb).symm.trans hj)
        simp only [u, he, ↓reduceIte]
      · rw [hv]
    · refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : w b = w i
      · have hz : X j b = 0 := by
          by_contra hh
          exact hj ((h.step j b hh).trans (by rw [hb]))
        simp only [hz, zero_mul]
      · simp only [u, ite_eq_right hb, mul_zero]
  have hp : ht.HasPrimitiveVectorWith u (w i) := ⟨hu, hH, hX⟩
  exact hp.exists_nat

/-- A nonzero entry of the raising operator increases the ordinary weight by one. -/
theorem nil_of_weight [CharZero K] (W : ι → ℕ) (c : K) {N : ℕ}
    (h : Relations (fun i => 2 * (W i : K) - c) X Y)
    (hN : ∀ i, W i < N) : X ^ N = 0 := by
  have hs (i j : ι) (hij : X i j ≠ 0) : W i = W j + 1 := by
    have ht : (W i : K) = (W j : K) + 1 := by
      linear_combination (h.step i j hij) / 2
    exact_mod_cast ht
  have hpow (r : ℕ) (i j : ι) (hn : (X ^ r) i j ≠ 0) : W i = W j + r := by
    induction r generalizing i with
    | zero =>
      have he : i = j := by
        by_contra hne
        simp only [pow_zero, Matrix.one_apply, ite_eq_right hne, ne_eq, not_true_eq_false] at hn
      rw [he, add_zero]
    | succ r ih =>
      rw [pow_succ', Matrix.mul_apply] at hn
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [hs i b (left_ne_zero_of_mul hb), ih b (right_ne_zero_of_mul hb), add_assoc]
  ext i j
  by_contra hne
  have he := hpow N i j hne
  have hi := hN i
  omega

omit [DecidableEq ι] in
/-- A matrix strictly raising weight away from its diagonal reads the eigenvalue
at an occupied coordinate of least weight. The order can also be reversed. -/
private theorem eigen_at_min {δ : Type*} [LinearOrder δ] (W : ι → δ)
    (A : Matrix ι ι K) (hl : ∀ i j, i ≠ j → W i ≤ W j → A i j = 0)
    {μ : K} {v : ι → K} (hv : v ≠ 0) (he : A *ᵥ v = μ • v) :
    ∃ i, v i ≠ 0 ∧ μ = A i i := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun b => v b ≠ 0) W
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hi' : v i ≠ 0 := (Finset.mem_filter.mp hi).2
  refine ⟨i, hi', mul_right_cancel₀ hi' ?_⟩
  have h1 := congrFun he i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h1
  rw [← h1]
  refine Finset.sum_eq_single i (fun b _ hbi => ?_) (fun hmem => (hmem (Finset.mem_univ i)).elim)
  by_cases hb : v b = 0
  · rw [hb, mul_zero]
  · rw [hl i b hbi.symm (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)), zero_mul]

/-- The same Frobenius eigenvalue in the two highest-weight spaces has middle
weight. For the transposed pair both the order and the Cartan sign reverse. -/
theorem pure [CharZero K] (W : ι → ℕ) (m : ℕ)
    (h : Relations (fun i => 2 * (W i : K) - 2 * (m : K)) X Y)
    {q : ℕ} (hq : 2 ≤ q) (A : Matrix ι ι K)
    (hl : ∀ i j, i ≠ j → W i ≤ W j → A i j = 0)
    (hd : ∀ i, A i i = (q : K) ^ W i)
    {v φ : ι → K} {μ : K}
    (hv : v ≠ 0) (hX : X *ᵥ v = 0) (he : A *ᵥ v = μ • v)
    (hφ : φ ≠ 0) (hXt : Xᵀ *ᵥ φ = 0) (he' : Aᵀ *ᵥ φ = μ • φ) :
    μ = (q : K) ^ m := by
  obtain ⟨i, hi, hμ⟩ := eigen_at_min W A hl hv he
  obtain ⟨j, hj, hμ'⟩ := eigen_at_min (fun b => OrderDual.toDual (W b)) Aᵀ
    (fun a b hab hw => hl b a hab.symm hw) hφ he'
  rw [hd] at hμ
  rw [Matrix.transpose_apply, hd] at hμ'
  have heq : W i = W j := by
    apply Nat.pow_right_injective hq
    exact_mod_cast hμ.symm.trans hμ'
  obtain ⟨r, hr⟩ := h.primitive hX i hi
  obtain ⟨s, hs⟩ := h.transpose.primitive hXt j hj
  rw [neg_sub] at hs
  have hr' : 2 * W i = r + 2 * m := by exact_mod_cast sub_eq_iff_eq_add.mp hr
  have hs' : 2 * m = s + 2 * W j := by exact_mod_cast sub_eq_iff_eq_add.mp hs
  rw [hμ, show W i = m by omega]

end Highest

section Tensor

variable {K : Type*} [Field K] {n : ℕ}

/-- Replicate the same infinitesimal operator over all tensor factors. -/
def rep (m : ℕ) (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) K :=
  tensorMatrixSum (fun _ : Fin m => X)

theorem rep_add (m : ℕ) (A B : Matrix (Fin n) (Fin n) K) :
    rep m (A + B) = rep m A + rep m B := by
  ext i j
  simp only [rep, tensorMatrixSum_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem rep_neg (m : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    rep m (-A) = -rep m A := by
  ext i j
  simp only [rep, tensorMatrixSum_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Put one endomorphism in the given slot, with the identity elsewhere. -/
private def slot {m : ℕ} (r : Fin m) (A : Matrix (Fin n) (Fin n) K) :=
  tensorMatrixProd (fun b => if b = r then A else 1)

private theorem rep_as_sum (m : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    rep m A = ∑ r : Fin m, slot r A := by
  have h := tensorMatrixSum_mul_tensorMatrixProd (fun _ : Fin m => A) (fun _ => 1)
  rw [tensorMatrixProd_one, mul_one] at h
  refine h.trans (Finset.sum_congr rfl fun r _ => ?_)
  unfold slot
  congr 1
  ext b : 1
  by_cases hb : b = r
  · subst b
    simp
  · simp [hb]

private theorem slot_sub {m : ℕ} (r : Fin m) (A B : Matrix (Fin n) (Fin n) K) :
    slot r (A - B) = slot r A - slot r B := by
  have hs (S : Matrix (Fin n) (Fin n) K) (i j : Fin m → Fin n) :
      slot r S i j = S (i r) (j r) *
        ∏ b ∈ Finset.univ.erase r, if i b = j b then 1 else 0 := by
    rw [slot, tensorMatrixProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hb), Matrix.one_apply]
  ext i j
  rw [Matrix.sub_apply, hs, hs, hs, Matrix.sub_apply, sub_mul]

private theorem slot_mul {m : ℕ} (r : Fin m) (A B : Matrix (Fin n) (Fin n) K) :
    slot r A * slot r B = slot r (A * B) := by
  unfold slot
  rw [tensorMatrixProd_mul]
  congr 1
  funext b
  by_cases hb : b = r <;> simp [hb]

private theorem slot_swap {m : ℕ} (s r : Fin m) (hne : s ≠ r)
    (A B : Matrix (Fin n) (Fin n) K) :
    slot s A * slot r B = slot r B * slot s A := by
  unfold slot
  rw [tensorMatrixProd_mul, tensorMatrixProd_mul]
  congr 1
  funext b
  by_cases hb : b = s
  · subst b
    simp [hne]
  · simp [hb]

theorem rep_bracket (m : ℕ) (A B : Matrix (Fin n) (Fin n) K) :
    rep m A * rep m B - rep m B * rep m A = rep m (A * B - B * A) := by
  rw [rep_as_sum m B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    rep_as_sum m (A * B - B * A)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rep_as_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single r]
  · rw [slot_mul, slot_mul, slot_sub]
  · intro s _ hne
    rw [slot_swap s r hne, sub_self]
  · exact fun h => (h (Finset.mem_univ r)).elim

theorem rep_diag (m : ℕ) (w : Fin n → K) :
    rep m (Matrix.diagonal w) =
      Matrix.diagonal (fun i : Fin m → Fin n => ∑ r : Fin m, w (i r)) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [rep]
  rw [Matrix.diagonal_apply_ne _ he, rep, tensorMatrixSum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : i r = j r
  · have hh : ∃ s ∈ Finset.univ.erase r, i s ≠ j s := by
      by_contra! hf
      apply he
      funext s
      by_cases hs : s = r
      · exact hs.symm ▸ h
      · exact hf s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩)
    obtain ⟨s, hs, hne⟩ := hh
    rw [Finset.prod_eq_zero hs (ite_eq_right hne), mul_zero]
  · rw [Matrix.diagonal_apply_ne _ h, zero_mul]

theorem Relations.tensor {w : Fin n → K} {A B : Matrix (Fin n) (Fin n) K}
    (h : Relations w A B) (m : ℕ) :
    Relations (fun i : Fin m → Fin n => ∑ r : Fin m, w (i r)) (rep m A) (rep m B) := by
  constructor
  · rw [rep_bracket, h.xy, rep_diag]
  · rw [← rep_diag, rep_bracket, h.hx, rep_add]
  · rw [← rep_diag, rep_bracket, h.hy, rep_neg, rep_add]

theorem tensor_lower (W : Fin n → ℕ) {m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) K)
    (hl : ∀ r i j, i ≠ j → W i ≤ W j → A r i j = 0)
    (i j : Fin m → Fin n) (hne : i ≠ j)
    (hw : (∑ r, W (i r)) ≤ ∑ r, W (j r)) : tensorMatrixProd A i j = 0 := by
  by_contra hn
  have hs (r : Fin m) (hr : i r ≠ j r) : W (j r) < W (i r) := by
    by_contra! hle
    exact hn (Finset.prod_eq_zero (Finset.mem_univ r) (hl _ _ _ hr hle))
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  apply hw.not_gt
  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨r, Finset.mem_univ _, hs r hr⟩
  by_cases hb : i b = j b
  · rw [hb]
  · exact (hs b hb).le

end Tensor

end Dwork.Birch.Weights
