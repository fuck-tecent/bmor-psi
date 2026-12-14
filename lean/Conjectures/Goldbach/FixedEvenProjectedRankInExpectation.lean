import Mathlib
open Finset Matrix
open scoped Matrix BigOperators
noncomputable section
namespace Proj25
variable {h m : ℕ}

theorem proj (B : Matrix (Fin h) (Fin m) ℝ) :
    ∃ P : Matrix (Fin h) (Fin h) ℝ, Pᵀ = P ∧ P * P = P ∧ P * B = B ∧
      P.trace ≤ (B.rank : ℝ) := by
  let v := (EuclideanSpace.basisFun (Fin h) ℝ).toBasis
  let w := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let U := LinearMap.range (Matrix.toLin w v B)
  let p := U.starProjection.toLinearMap
  have hp : LinearMap.IsProj U p :=
    ⟨U.starProjection_apply_mem, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  let P := (Matrix.toLin v v).symm p
  have hP : Matrix.toLin v v P = p := (Matrix.toLin v v).apply_symm_apply p
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · apply (Matrix.toLin v v).injective
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    have ha : Matrix.toLin v v P.conjTranspose = (Matrix.toLin v v P).adjoint :=
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint P
    rw [ha, hP]
    exact U.starProjection_isSymmetric.adjoint_eq
  · apply (Matrix.toLin v v).injective
    rw [Matrix.toLin_mul v v v, hP]
    exact LinearMap.ext fun x => hp.map_id _ (hp.map_mem x)
  · apply (Matrix.toLin w v).injective
    rw [Matrix.toLin_mul w v v, hP]
    exact LinearMap.ext fun x => hp.map_id _ (LinearMap.mem_range_self _ x)
  · rw [← P.trace_toLin_eq v, hP, hp.trace, B.rank_eq_finrank_range_toLin v w]

theorem gain (Y B : Matrix (Fin h) (Fin m) ℝ) (P : Matrix (Fin h) (Fin h) ℝ)
    (h₁ : Pᵀ = P) (h₂ : P * P = P) (h₃ : P * B = B) :
    (∑ i, ∑ j, (Y i j)^2) - (∑ i, ∑ j, ((Y-B) i j)^2) ≤
    ∑ i, ∑ j, P i j * (∑ q, Y i q * Y j q) := by
  have hs (X : Matrix (Fin h) (Fin m) ℝ) :
      (∑ i, ∑ j, (X i j)^2) = Matrix.trace (Xᵀ * X) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have ht : (∑ i, ∑ j, P i j * (∑ q, Y i q * Y j q)) =
      Matrix.trace (Yᵀ * (P * Y)) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [mul_comm (Y _ _) (Y _ _)]
  have hp : Bᵀ * P = Bᵀ := by
    rw [← h₁, ← Matrix.transpose_mul, h₃]
  have hpY : P * (P * Y) = P * Y := by rw [← Matrix.mul_assoc, h₂]
  have hn : 0 ≤ Matrix.trace ((P * Y - B)ᵀ * (P * Y - B)) := by
    rw [← hs]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [hs, hs, ht]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub] at hn ⊢
  rw [Matrix.transpose_mul, h₁, Matrix.mul_assoc Yᵀ P (P * Y), hpY,
    Matrix.mul_assoc Yᵀ P B, h₃, ← Matrix.mul_assoc Bᵀ P Y, hp] at hn
  linarith only [hn]

theorem dot_sq (Y : Matrix (Fin h) (Fin m) ℝ) (P : Matrix (Fin h) (Fin h) ℝ)
    (hp : Pᵀ = P) (hi : P*P = P) :
    (∑ i, ∑ j, P i j * (∑ q, Y i q * Y j q))^2 ≤
      P.trace * (∑ i, ∑ j, (∑ q, Y i q * Y j q)^2) := by
  have he : (∑ i, ∑ j, (P i j)^2) = P.trace := by
    have hsq : P*Pᵀ = P := by rw [hp,hi]
    calc
      _ = (P*Pᵀ).trace := by simp [Matrix.trace, Matrix.mul_apply, pow_two]
      _ = _ := by rw [hsq]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin h × Fin h))
    (fun ij => P ij.1 ij.2) (fun ij => ∑ q, Y ij.1 q * Y ij.2 q)
  simpa only [Fintype.sum_prod_type,he] using hc

theorem average {n d : ℕ} (μ D W : Fin n → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hD : ∀ i, 0 ≤ D i)
    (hW : ∀ i, W i ^ 2 ≤ d * D i) :
    (∑ i, μ i * W i) ≤ Real.sqrt ((d:ℝ) * ∑ i, μ i * D i) := by
  apply Real.le_sqrt_of_sq_le
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin n))
    (r := fun i => μ i * W i) (f := μ) (g := fun i => (d:ℝ)*(μ i*D i))
    (fun i _ => hμ i) (fun i _ => mul_nonneg (by positivity) (mul_nonneg (hμ i) (hD i)))
    (fun i _ => by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (hW i) (sq_nonneg (μ i))).trans_eq (by ring))
  rwa [hs,one_mul,← mul_sum] at h

end Proj25
end

theorem Conjectures.Goldbach.FixedEvenProjectedRankInExpectation : (by
  classical
  exact ∀ (n h m d : ℕ) (μ : Fin n → ℝ)
    (Y B : Fin n → Matrix (Fin h) (Fin m) ℝ),
    (∀ k, 0 ≤ μ k) → (∑ k, μ k) = 1 → (∀ k, (B k).rank ≤ d) →
    let E := fun f : Fin n → ℝ => ∑ k, μ k * f k
    let S := fun X : Matrix (Fin h) (Fin m) ℝ => ∑ i, ∑ j, (X i j)^2
    let D := fun X : Matrix (Fin h) (Fin m) ℝ =>
      ∑ i, ∑ j, (∑ q, X i q * X j q)^2
    E (fun k => S (Y k) - S (Y k - B k)) ≤
      Real.sqrt ((d : ℝ) * E (fun k => D (Y k)))) := by
  classical
  intro n h m d μ Y B hμ hs hB E S D
  choose P hp hi hb ht using fun k => Proj25.proj (B k)
  let W (k : Fin n) := ∑ i, ∑ j, P k i j * (∑ q, Y k i q * Y k j q)
  have hD (k : Fin n) : 0 ≤ D (Y k) := by unfold D; positivity
  have hw (k : Fin n) : W k ^ 2 ≤ d * D (Y k) := by
    refine (Proj25.dot_sq (Y k) (P k) (hp k) (hi k)).trans ?_
    exact mul_le_mul_of_nonneg_right ((ht k).trans (Nat.cast_le.mpr (hB k))) (hD k)
  refine le_trans ?_ (Proj25.average μ (fun k => D (Y k)) W hμ hs hD hw)
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (Proj25.gain (Y k) (B k) (P k) (hp k) (hi k) (hb k)) (hμ k)
