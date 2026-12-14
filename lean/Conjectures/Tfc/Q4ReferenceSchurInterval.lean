import Mathlib

-- The lower comparison keeps the full penalty (17/6)^2 / (317/6).
-- The quadratic form is unchanged along translations by a kernel vector.
private theorem matrix_form_shift {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hm : M.IsHermitian) (v z : Fin n → ℝ) (c : ℝ) :
    dotProduct (v + c • z) (M.mulVec (v + c • z)) =
      dotProduct v (M.mulVec v) + 2*c*dotProduct v (M.mulVec z) +
        c^2 * dotProduct z (M.mulVec z) := by
  have ht : M.transpose = M := by
    ext i j
    exact hm.apply i j
  have hs : dotProduct z (M.mulVec v) = dotProduct v (M.mulVec z) := by
    have he : Matrix.vecMul z M = M.mulVec z := by
      simpa only [ht] using Matrix.vecMul_transpose M z
    rw [Matrix.dotProduct_mulVec, he, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hs]
  ring

private theorem schur_cost {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x y : X) (n b : ℝ) (hx : ‖x‖^2 ≤ (17/6)^2*n) (hy : (317/6)*‖y‖^2 ≤ b) :
    0 ≤ 289/1902*n + 2 * inner ℝ x y + b := by
  have hi := (neg_le_abs (inner ℝ x y)).trans (abs_real_inner_le_norm x y)
  linarith only [hi,hx,hy,sq_nonneg (‖x‖ - 317/6 * ‖y‖)]

theorem Conjectures.Tfc.Q4ReferenceSchurInterval : (by
  classical
  exact
    ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (Alo Ahi : Matrix (Fin 64) (Fin 64) ℝ)
      (A : ℝ → Matrix (Fin 64) (Fin 64) ℝ)
      (R : ℝ → (Fin 64 → ℝ) →ₗ[ℝ] X)
      (B : ℝ → X →L[ℝ] X),
    let q := fun (M : Matrix (Fin 64) (Fin 64) ℝ) (z : Fin 64 → ℝ) =>
      Finset.univ.sum (fun i => z i * (M.mulVec z) i)
    let cross := fun s (z : Fin 64 → ℝ) h => inner ℝ (R s z) h
    Alo.IsHermitian → Ahi.IsHermitian →
    (∃ L : (Fin 64 → ℝ) ≃ₗ[ℝ] (Fin 64 → ℝ), ∀ z,
      q Alo z = -((L z 0)^2) + Finset.univ.sum (fun i : Fin 63 => (L z i.succ)^2)) →
    (∃ L : (Fin 64 → ℝ) ≃ₗ[ℝ] (Fin 64 → ℝ), ∀ z,
      q Ahi z = -((L z 0)^2) + Finset.univ.sum (fun i : Fin 63 => (L z i.succ)^2)) →
    (∀ s ∈ Set.Icc (-(1/10) : ℝ) (1/10), (A s).IsHermitian ∧ IsSelfAdjoint (B s) ∧
      (∀ h, (317/6)*‖h‖^2 ≤ inner ℝ h (B s h)) ∧
      (∀ z, ‖R s z‖^2 ≤ (17/6)^2 * Finset.univ.sum (fun i => (z i)^2)) ∧
      (∀ z, q Alo z + (289/1902)*Finset.univ.sum (fun i => (z i)^2) ≤ q (A s) z ∧
        q (A s) z ≤ q Ahi z)) →
    ∀ s ∈ Set.Icc (-(1/10) : ℝ) (1/10), ∀ (z : Fin 64 → ℝ) (h : X),
      B s h + R s z = 0 →
      (∀ u, Finset.univ.sum (fun i => u i * ((A s).mulVec z) i) + cross s u h=0) →
      z=0 ∧ h=0) := by
  classical
  intro X _ _ _ Alo Ahi A R B q cross _ _ hlo hhi hall s hs z h htail hlow
  obtain ⟨L,hL⟩ := hlo
  obtain ⟨U,hU⟩ := hhi
  obtain ⟨hA,_,hB,hR,hsand⟩ := hall s hs
  have lower (u : Fin 64 → ℝ) (y : X) :
      q Alo u ≤ q (A s) u + 2 * inner ℝ (R s u) y + inner ℝ y (B s y) := by
    linarith only [(hsand u).1,schur_cost _ _ _ _ (hR u) (hB y)]
  have ker (u) : dotProduct u ((A s).mulVec z) + inner ℝ (R s u) h = 0 := hlow u
  have ht : inner ℝ (R s z) h + inner ℝ h (B s h) = 0 := by
    rw [real_inner_comm, ← inner_add_right, add_comm, htail, inner_zero_right]
  have shifted (v : Fin 64 → ℝ) (c : ℝ) :
      q Alo (v + c • z) ≤ q (A s) v := by
    refine (lower _ (c • h)).trans_eq ?_
    change dotProduct (v + c • z) ((A s).mulVec (v + c • z)) + _ + _ =
      dotProduct v ((A s).mulVec v)
    rw [matrix_form_shift _ hA, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    linear_combination 2*c*ker v + c^2*ker z + c^2*ht
  have h0 : L z 0 = 0 := by
    by_contra hn
    let v := U.symm (Pi.single (0 : Fin 64) (1 : ℝ))
    let c := -(L v 0) / (L z 0)
    have hc : L (v + c • z) 0 = 0 := by
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        show c * L z 0 = -(L v 0) from div_mul_cancel₀ _ hn, add_neg_cancel]
    have hv : q Ahi v = -1 := by
      rw [hU]
      simp [v]
    have hp : 0 ≤ q Alo (v + c • z) := by
      rw [hL,hc]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_add]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (show ¬ (0:ℝ) ≤ -1 by norm_num) (hp.trans ((shifted v c).trans ((hsand v).2.trans_eq hv)))
  have hz : z = 0 := by
    have hu : q Alo z ≤ 0 := by
      have hh := shifted 0 1
      simpa [q] using hh
    rw [hL,h0] at hu
    have hzero : ∑ i : Fin 63, (L z i.succ)^2 = 0 := by
      exact le_antisymm (by linarith only [hu]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcomp := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (L z i.succ))).mp hzero
    apply L.injective
    rw [map_zero]
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact sq_eq_zero_iff.mp (hcomp j (Finset.mem_univ _))
  rw [hz,map_zero,add_zero] at htail
  have hh := hB h
  rw [htail,inner_zero_right] at hh
  exact ⟨hz, norm_eq_zero.mp (by nlinarith only [hh])⟩
