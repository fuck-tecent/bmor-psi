import Mathlib

/- Weighted singular coordinates as in Definition 3.3.
The spectral construction below adapts DistributionalSVDBregmanKL_aux.distributionalSVD_exists,
Conjectures/LogRank/ImprovedGeneralRectangleExponent.lean, lines 2070–2258, in the
Goldbach Proofs repository. That construction in turn credits
Conjectures.Cuts.Cute69bfe67e07eb96eab1dee7c. Here we use the Gram identity for both
zero and positive modes, and omit sorting. -/

namespace SZC.Spectral

structure DistributionalSVD {m n : ℕ} (x : Fin m → ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℝ) where
  value : Fin S.rank → ℝ
  left : Fin m → Fin S.rank → ℝ
  right : Fin n → Fin S.rank → ℝ
  positive : ∀ k, 0 < value k
  recover : ∀ i j, S i j = ∑ k, value k * left i k * right j k
  orth_left : ∀ k l, ∑ i, x i * left i k * left i l = if k = l then 1 else 0
  orth_right : ∀ k l, ∑ j, y j * right j k * right j l = if k = l then 1 else 0

theorem distributionalSVD_exists {m n : ℕ} (μX : Fin m → ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
    (μY : Fin n → ℝ) (hμX : ∀ i, 0 < μX i) (hμY : ∀ j, 0 < μY j) :
    Nonempty (DistributionalSVD μX S μY) := by
  classical
  let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => Real.sqrt (μX i) * Real.sqrt (μY j) * S i j
  let G : Matrix (Fin n) (Fin n) ℝ := M.conjTranspose * M
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  let eig : Fin n → ℝ := hG.eigenvalues
  have heig_nn : ∀ t, 0 ≤ eig t := fun t => (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg t
  let v : Fin n → EuclideanSpace ℝ (Fin n) := hG.eigenvectorBasis
  have hMv : ∀ t, G.mulVec (v t) = eig t • (v t) := fun t => by
    simpa [G, eig, v] using hG.mulVec_eigenvectorBasis t
  let P : Finset (Fin n) := Finset.univ.filter (fun t => eig t ≠ 0)
  have hPcard : P.card = S.rank := by
    have hM : M = Matrix.diagonal (fun i => Real.sqrt (μX i)) * S * Matrix.diagonal (fun j => Real.sqrt (μY j)) := by
      ext i j; simp [M, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
    have hdx : (Matrix.diagonal fun i => Real.sqrt (μX i)).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hμX i)).ne'
    have hdy : (Matrix.diagonal fun j => Real.sqrt (μY j)).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => (Real.sqrt_pos.mpr (hμY j)).ne'
    calc P.card = Fintype.card {t : Fin n // eig t ≠ 0} := by
                    simpa [P] using (Fintype.card_subtype (fun t : Fin n => eig t ≠ 0)).symm
         _ = G.rank := hG.rank_eq_card_non_zero_eigs.symm
         _ = M.rank := Matrix.rank_conjTranspose_mul_self M
         _ = S.rank := by rw [hM, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdy,
                                Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdx]
  let σ : Fin n → ℝ := fun t => Real.sqrt (eig t)
  have hσ_sq : ∀ t, σ t ^ 2 = eig t := fun t => Real.sq_sqrt (heig_nn t)
  let p : Fin n → Fin m → ℝ := fun t => (σ t)⁻¹ • M.mulVec (v t)
  have hv_ortho : ∀ t₁ t₂ : Fin n, dotProduct (v t₁).ofLp (v t₂).ofLp = if t₁ = t₂ then 1 else 0 := by
    intro t₁ t₂
    have h1 := hG.eigenvectorBasis.orthonormal.1
    have h2 := hG.eigenvectorBasis.orthonormal.2
    by_cases hEq : t₁ = t₂
    · subst hEq
      simp only [ite_true]
      have hn := h1 t₁
      have hinner : @inner ℝ _ _ (v t₁) (v t₁) = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [dotProduct_comm] using hinner
    · simp only [hEq, ite_false]
      have hinner : @inner ℝ _ _ (v t₁) (v t₂) = 0 := h2 hEq
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [dotProduct_comm] using hinner
  have hdot (t l : Fin n) :
      dotProduct (M.mulVec (v t)) (M.mulVec (v l)) = eig l * (if t = l then 1 else 0) := by
    calc
      _ = dotProduct (v t).ofLp (G.mulVec (v l)) := by
        rw [show G = M.transpose * M by rw [← Matrix.conjTranspose_eq_transpose_of_trivial],
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ M.transpose, Matrix.vecMul_transpose]
      _ = _ := by rw [hMv l, dotProduct_smul, smul_eq_mul, hv_ortho]
  have hp_dot (t l : Fin n) (ht : t ∈ P) :
      dotProduct (p t) (p l) = if t = l then 1 else 0 := by
    have hσ : 0 < σ t := Real.sqrt_pos.mpr
      (lt_of_le_of_ne (heig_nn t) (Ne.symm (Finset.mem_filter.mp ht).2))
    dsimp only [p]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot]
    by_cases he : t = l
    · subst l
      simp only [ite_true, ← hσ_sq t]
      field_simp [hσ.ne']
    · simp [he]
  have hM_mulVec_v : ∀ t : Fin n, M.mulVec (v t) = σ t • p t := by
    intro t
    by_cases h0 : eig t = 0
    · have hσ0 : σ t = 0 := by simp [σ, h0]
      rw [hσ0, zero_smul]
      exact dotProduct_self_eq_zero.mp (by rw [hdot, h0, zero_mul])
    · have hσpos : σ t ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (heig_nn t) (Ne.symm h0))).ne'
      simp only [p, smul_smul, mul_inv_cancel₀ hσpos, one_smul]
  have hM_svd : ∀ i j, M i j = ∑ t ∈ P, σ t * p t i * v t j := by
    intro i j
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hrepr : ∑ t : Fin n, (v t j) • (v t) = ej := by
      have h1 := hG.eigenvectorBasis.sum_repr' ej
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      simp [ej, v, EuclideanSpace.inner_single_right]
    have hcoord : ∀ k : Fin n, (∑ t : Fin n, v t j * v t k) = if k = j then 1 else 0 := by
      intro k
      have hk := congrArg (fun (x : EuclideanSpace ℝ (Fin n)) => x.ofLp k) hrepr
      simp [ej, EuclideanSpace.single, PiLp.single_apply] at hk
      simpa using hk
    have h1 : M i j = ∑ t : Fin n, v t j * M.mulVec (v t) i := by
      calc M i j = ∑ k : Fin n, M i k * (if k = j then 1 else 0) := by simp
        _ = ∑ k : Fin n, M i k * ∑ t : Fin n, v t j * v t k := by
            refine Finset.sum_congr rfl fun k _ => by rw [hcoord k]
        _ = ∑ t : Fin n, v t j * ∑ k : Fin n, M i k * v t k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ t : Fin n, v t j * M.mulVec (v t) i := rfl
    rw [h1]
    have h2 : ∑ t : Fin n, v t j * M.mulVec (v t) i = ∑ t : Fin n, σ t * p t i * v t j := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hM_mulVec_v t]; simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [h2]
    symm
    refine Finset.sum_subset (Finset.subset_univ P) fun t _ ht => ?_
    have h0 : eig t = 0 := by
      by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
    simp [σ, h0]
  let e : Fin S.rank ≃ {k // k ∈ P} := (finCongr hPcard.symm).trans P.equivFin.symm
  have hr (i j) : (∑ k : Fin S.rank, σ (e k).1 * p (e k).1 i * v (e k).1 j) = M i j := by
    rw [hM_svd, Equiv.sum_comp e (fun t : P => σ t.1 * p t.1 i * v t.1 j)]
    exact Finset.sum_coe_sort P (fun t => σ t * p t i * v t j)
  have heq (k l : Fin S.rank) : (e k).1 = (e l).1 ↔ k = l := by simp
  refine ⟨⟨(fun k => σ (e k).1), (fun i k => p (e k).1 i / Real.sqrt (μX i)),
    (fun j k => v (e k).1 j / Real.sqrt (μY j)), ?_, ?_, ?_, ?_⟩⟩
  · intro k
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (heig_nn _) (Ne.symm (Finset.mem_filter.mp (e k).2).2))
  · intro i j
    have hd := mul_ne_zero (Real.sqrt_pos.mpr (hμX i)).ne' (Real.sqrt_pos.mpr (hμY j)).ne'
    have ht (k : Fin S.rank) :
        σ (e k).1 * (p (e k).1 i / Real.sqrt (μX i)) * (v (e k).1 j / Real.sqrt (μY j)) =
        (σ (e k).1 * p (e k).1 i * v (e k).1 j) / (Real.sqrt (μX i) * Real.sqrt (μY j)) := by ring
    simp_rw [ht, ← Finset.sum_div, hr]
    exact ((div_eq_iff hd).mpr (by dsimp [M]; ring)).symm
  · intro k l
    have ht (i) : μX i * (p (e k).1 i / Real.sqrt (μX i)) * (p (e l).1 i / Real.sqrt (μX i)) =
        p (e k).1 i * p (e l).1 i := by
      field_simp [(Real.sqrt_pos.mpr (hμX i)).ne']
      nlinarith only [congrArg (fun z : ℝ => p (e k).1 i * p (e l).1 i * z) (Real.sq_sqrt (hμX i).le)]
    simp_rw [ht]
    simpa only [dotProduct, heq] using hp_dot (e k).1 (e l).1 (e k).2
  · intro k l
    have ht (j) : μY j * (v (e k).1 j / Real.sqrt (μY j)) * (v (e l).1 j / Real.sqrt (μY j)) =
        v (e k).1 j * v (e l).1 j := by
      field_simp [(Real.sqrt_pos.mpr (hμY j)).ne']
      nlinarith only [congrArg (fun z : ℝ => v (e k).1 j * v (e l).1 j * z) (Real.sq_sqrt (hμY j).le)]
    simp_rw [ht]
    simpa only [dotProduct, heq] using hv_ortho (e k).1 (e l).1

/-- Parseval for a weighted orthonormal family. -/
lemma weighted_parseval {n d : ℕ} {p : Fin n → ℝ} {U : Fin n → Fin d → ℝ}
    (hU : ∀ i j, ∑ x, p x * U x i * U x j = if i = j then 1 else 0)
    (a : Fin d → ℝ) :
    ∑ x, p x * (∑ i, a i * U x i)^2 = ∑ i, (a i)^2 := by
  calc
    _ = ∑ x, ∑ i, ∑ j, a i * a j * (p x * U x i * U x j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ i, ∑ j, a i * a j * (∑ x, p x * U x i * U x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [hU, sq]

theorem svd {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1)
    (hs : ∀ x y, S x y ^ 2 = 1) :
    ∃ (σ : Fin S.rank → ℝ) (U : Fin m → Fin S.rank → ℝ) (V : Fin n → Fin S.rank → ℝ),
      (∀ i, 0 < σ i) ∧ (∑ i, σ i^2) = 1 ∧
      (∀ i j, ∑ x, p x * U x i * U x j = if i = j then 1 else 0) ∧
      (∀ i j, ∑ y, q y * V y i * V y j = if i = j then 1 else 0) ∧
      (∀ x, ∑ i, (σ i * U x i)^2 = 1) ∧ (∀ y, ∑ i, (σ i * V y i)^2 = 1) ∧
      ∀ x y, S x y = ∑ i, σ i * U x i * V y i := by
  obtain ⟨⟨σ,U,V,hσ,hrec,hU,hV⟩⟩ := distributionalSVD_exists p S q hp hq
  have hrow (x : Fin m) : ∑ i, (σ i * U x i)^2 = 1 := by
    rw [← weighted_parseval hV (fun i => σ i * U x i)]
    simp only [← hrec, hs, mul_one, hq1]
  have hcol (y : Fin n) : ∑ i, (σ i * V y i)^2 = 1 := by
    rw [← weighted_parseval hU (fun i => σ i * V y i)]
    have hr (x : Fin m) : ∑ i, σ i * V y i * U x i = S x y := by
      rw [hrec]
      exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
    simp only [hr, hs, mul_one, hp1]
  refine ⟨σ, U, V, hσ, ?_, hU, hV, hrow, hcol, hrec⟩
  calc
    _ = ∑ i, σ i ^ 2 * (∑ x, p x * U x i * U x i) := by simp [hU]
    _ = ∑ x, p x * ∑ i, (σ i * U x i) ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 1 := by simp only [hrow, mul_one, hp1]

section Spaces

variable {m n d : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {σ : Fin d → ℝ} {U : Fin m → Fin d → ℝ} {V : Fin n → Fin d → ℝ}

lemma left_mem {q : Fin n → ℝ}
    (hσ : ∀ i, 0 < σ i)
    (hV : ∀ i j, ∑ y, q y * V y i * V y j = if i = j then 1 else 0)
    (hS : ∀ x y, S x y = ∑ i, σ i * U x i * V y i) (i : Fin d) :
    (fun x => U x i) ∈ Submodule.span ℝ (Set.range S.col) := by
  have hsum (x : Fin m) : ∑ y, q y * V y i * S x y = σ i * U x i := by
    calc
      _ = ∑ j, σ j * U x j * (∑ y, q y * V y i * V y j) := by
        simp only [hS, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      _ = _ := by simp [hV]
  have hrepr : (fun x => U x i) = (σ i)⁻¹ • ∑ y, (q y * V y i) • S.col y := by
    funext x
    simp only [Pi.smul_apply, Finset.sum_apply, Matrix.col_apply, smul_eq_mul, hsum]
    rw [inv_mul_cancel_left₀ (hσ i).ne']
  rw [hrepr]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩))

lemma right_mem {p : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i)
    (hU : ∀ i j, ∑ x, p x * U x i * U x j = if i = j then 1 else 0)
    (hS : ∀ x y, S x y = ∑ i, σ i * U x i * V y i) (i : Fin d) :
    (fun y => V y i) ∈ Submodule.span ℝ (Set.range S.row) := by
  refine left_mem (S := S.transpose) (U := V) hσ hU ?_ i
  intro y x
  rw [Matrix.transpose_apply, hS]
  exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

end Spaces

end SZC.Spectral
