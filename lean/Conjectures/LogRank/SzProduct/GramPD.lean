import Conjectures.LogRank.SzProduct.GramBasic

/-!
Strict positivity of the Gaussian Gram kernel on distinct points.
At half the scale a null vector can be weighted by any kernel column.
A linear combination of two such weights deletes one support point at a time.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]

lemma gauss_column {s : ℝ} (hs : 0 ≤ s) (Z : Matrix ι d ℝ) (x : ι) :
    Matrix.vecMulVec (fun i => gauss s Z i x) (fun i => gauss s Z i x) ≤ gauss s Z := by
  have hp : (center Z x * (center Z x)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (center Z x)
  have ht : 0 ≤ (2*s) • (center Z x * (center Z x)ᵀ) :=
    (hp.smul (by positivity : 0 ≤ 2*s)).nonneg
  have hd := gauss_bound (show Matrix.of 1 ≤ entryExp (2*s) (center Z x * (center Z x)ᵀ)
    from (le_add_of_nonneg_right ht).trans (exp_linear hp (by positivity)))
  refine le_trans (le_of_eq ?_) hd
  ext i j
  simp [damp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply]

lemma damp_scale {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (Z : Matrix ι d ℝ) (x : ι) :
    damp s Z x * gauss t Z * damp s Z x ≤ gauss (s+t) Z := by
  have hd := (Matrix.le_iff.mp (gauss_column hs Z x)).hadamard (gauss_psd ht Z)
  rw [Matrix.le_iff]
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) hd
  ext i j
  simp only [damp, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.hadamard_apply,
    Matrix.sub_apply, Matrix.vecMulVec_apply]
  have hh : gauss (s+t) Z i j = gauss s Z i j * gauss t Z i j := by
    simp only [gauss, Matrix.of_apply, ← Real.exp_add]
    congr 1
    ring
  rw [hh]
  ring

omit [DecidableEq ι] in
lemma null_of_le {A B : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (h : A ≤ B) {v : ι → ℝ} (hv : B *ᵥ v = 0) : A *ᵥ v = 0 := by
  apply ha.dotProduct_mulVec_zero_iff.mp
  have ht := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, hv, zero_sub, dotProduct_neg, neg_nonneg] at ht
  exact le_antisymm ht (ha.dotProduct_mulVec_nonneg v)

lemma damp_null {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {Z : Matrix ι d ℝ} {v : ι → ℝ} (hv : gauss (s+t) Z *ᵥ v = 0) (x : ι) :
    gauss t Z *ᵥ (damp s Z x *ᵥ v) = 0 := by
  have hd : (damp s Z x * gauss t Z * damp s Z x).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, damp_symm] using
      (gauss_psd ht Z).mul_mul_conjTranspose_same (damp s Z x)
  have hn := null_of_le hd (damp_scale hs ht Z x) hv
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hn
  funext i
  have hh := congrFun hn i
  rw [damp, Matrix.mulVec_diagonal, Pi.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Real.exp_pos _).ne'

omit [Fintype ι] [DecidableEq ι] in
lemma gauss_lt {t : ℝ} (ht : 0 < t) {Z : Matrix ι d ℝ} (hz : Function.Injective Z)
    {i j : ι} (hij : i ≠ j) : gauss t Z i j < 1 := by
  have hh : ∃ k, Z i k ≠ Z j k := by
    by_contra! he
    exact hij (hz (funext he))
  obtain ⟨k,hk⟩ := hh
  have hp : 0 < ∑ l, (Z i l - Z j l)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨k, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hp)

private lemma null_coordinate {Z : Matrix ι d ℝ} (hz : Function.Injective Z)
    (i : ι) (S : Finset ι) (hi : i ∉ S) {v : ι → ℝ}
    (hs : ∀ j, j ≠ i → j ∉ S → v j = 0) {t : ℝ} (ht : 0 < t)
    (hv : gauss t Z *ᵥ v = 0) : v i = 0 := by
  induction S using Finset.induction_on generalizing v t with
  | empty =>
    have he := congrFun hv i
    change ∑ j, gauss t Z i j * v j = 0 at he
    rw [sum_eq_single i, gauss_diag, one_mul] at he
    · exact he
    · intro j _ hj
      rw [hs j hj (notMem_empty _), mul_zero]
    · simp
  | @insert j S hj ih =>
    have hij : i ≠ j := fun h => hi (mem_insert.mpr (.inl h))
    have hp : 0 < t / 2 := by positivity
    let a := gauss (t/2) Z j i
    let w := damp (t/2) Z i *ᵥ v - a • (damp (t/2) Z j *ᵥ v)
    have hw (k : ι) : w k = (gauss (t/2) Z k i - a * gauss (t/2) Z k j) * v k := by
      simp only [w, damp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
      ring
    have hd : gauss (t/2+t/2) Z *ᵥ v = 0 := by rwa [add_halves]
    have hk : gauss (t/2) Z *ᵥ w = 0 := by
      unfold w
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, damp_null hp.le hp.le hd i,
        damp_null hp.le hp.le hd j, smul_zero, sub_zero]
    have he := ih (fun h => hi (mem_insert_of_mem h)) (v := w) (by
      intro k hki hks
      rw [hw]
      by_cases hkj : k = j
      · subst k
        rw [gauss_diag, mul_one, show gauss (t/2) Z j i = a from rfl, sub_self, zero_mul]
      · rw [hs k hki (by simpa [hkj] using hks), mul_zero]) hp hk
    rw [hw, gauss_diag, gauss_symm (t/2) Z i j, show gauss (t/2) Z j i = a from rfl] at he
    have ha : a < 1 := gauss_lt hp hz hij.symm
    have hpos : 0 < a := Real.exp_pos _
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (by nlinarith))

theorem gauss_pd {t : ℝ} (ht : 0 < t) {Z : Matrix ι d ℝ} (hz : Function.Injective Z) :
    (gauss t Z).PosDef := by
  refine (gauss_psd ht.le Z).posDef_iff_mulVec_injective.mpr ?_
  intro v w he
  apply sub_eq_zero.mp
  funext i
  exact null_coordinate hz i (univ.erase i) (notMem_erase _ _) (v := v-w)
    (fun j hji hj => (hj (mem_erase.mpr ⟨hji, mem_univ _⟩)).elim)
    ht (by rw [Matrix.mulVec_sub, he, sub_self])

end
end SZC.Gram
