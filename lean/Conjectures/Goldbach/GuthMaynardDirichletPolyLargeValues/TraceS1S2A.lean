import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.LindelofMellinB

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform Matrix


-- Part 1: Elementary cubic inequality and Hermitian trace-to-eigenvalue bound

lemma ts_re_mul_I_ofReal (a b : ℝ) : ((a : ℂ) * Complex.I * (b : ℂ)).re = 0 := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma ts_conj_mul_I_ofReal (a b : ℝ) :
    starRingEnd ℂ ((a : ℂ) * Complex.I * (b : ℂ)) = -((a : ℂ) * Complex.I * (b : ℂ)) := by
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma ts_sum_cube_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (Finset.sum s f) ^ 3 ≤ (s.card : ℝ) ^ 2 * Finset.sum s (fun i => f i ^ 3) := by
  by_cases hsum0 : Finset.sum s f = 0
  · rw [hsum0]
    have hnn : 0 ≤ Finset.sum s (fun i => f i ^ 3) :=
      Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) 3
    have h0 : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [h0]
    exact mul_nonneg (sq_nonneg _) hnn
  · have hsum_pos : 0 < Finset.sum s f :=
      lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hsum0)
    have hcs1 : (Finset.sum s f) ^ 2 ≤ (s.card : ℝ) * Finset.sum s (fun i => f i ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
      simpa [nsmul_eq_mul] using h
    have hcs2 : (Finset.sum s (fun i => f i ^ 2)) ^ 2 ≤
        (Finset.sum s f) * Finset.sum s (fun i => f i ^ 3) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun i => Real.sqrt (f i)) (fun i => f i * Real.sqrt (f i))
      have hL : Finset.sum s (fun i => Real.sqrt (f i) * (f i * Real.sqrt (f i))) =
          Finset.sum s (fun i => f i ^ 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        calc Real.sqrt (f i) * (f i * Real.sqrt (f i))
            = f i * (Real.sqrt (f i) * Real.sqrt (f i)) := by ring
          _ = f i * f i := by rw [Real.mul_self_sqrt (hf i hi)]
          _ = f i ^ 2 := by ring
      have hR1 : Finset.sum s (fun i => Real.sqrt (f i) ^ 2) = Finset.sum s f :=
        Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
      have hR2 : Finset.sum s (fun i => (f i * Real.sqrt (f i)) ^ 2) =
          Finset.sum s (fun i => f i ^ 3) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mul_pow, Real.sq_sqrt (hf i hi)]
        ring
      rwa [hL, hR1, hR2] at h
    have h4 : (Finset.sum s f) ^ 4 ≤
        (s.card : ℝ) ^ 2 * ((Finset.sum s f) * Finset.sum s (fun i => f i ^ 3)) := by
      have hsq := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      rw [mul_pow] at hsq
      calc (Finset.sum s f) ^ 4 = ((Finset.sum s f) ^ 2) ^ 2 := by ring
        _ ≤ (s.card : ℝ) ^ 2 * (Finset.sum s (fun i => f i ^ 2)) ^ 2 := hsq
        _ ≤ (s.card : ℝ) ^ 2 * ((Finset.sum s f) * Finset.sum s (fun i => f i ^ 3)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have hfac : (Finset.sum s f) * ((Finset.sum s f) ^ 3) ≤
        (Finset.sum s f) * ((s.card : ℝ) ^ 2 * Finset.sum s (fun i => f i ^ 3)) := by
      linarith
    exact le_of_mul_le_mul_left hfac hsum_pos

lemma ts_cube_eigenvalue_ineq {R : ℕ} (hR : 1 ≤ R) (lam : Fin R → ℝ)
    (hlam : ∀ r : Fin R, 0 ≤ lam r) (r₀ : Fin R) :
    lam r₀ ^ 3 ≤
      4 * ((Finset.sum Finset.univ (fun r => lam r ^ 3)) -
           (Finset.sum Finset.univ lam) ^ 3 / (R : ℝ) ^ 2) +
      8 * ((Finset.sum Finset.univ lam) / (R : ℝ)) ^ 3 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set S₁ : ℝ := Finset.sum Finset.univ lam
  set S₃ : ℝ := Finset.sum Finset.univ (fun r => lam r ^ 3)
  set a : ℝ := lam r₀
  have ha_nn : 0 ≤ a := hlam r₀
  have ha_le : a ≤ S₁ :=
    Finset.single_le_sum (fun r _ => hlam r) (Finset.mem_univ r₀)
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun r _ => hlam r
  have hdiff_nn : 0 ≤ S₃ - S₁ ^ 3 / (R : ℝ) ^ 2 := by
    have h := ts_sum_cube_ge Finset.univ lam (fun r _ => hlam r)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hdiv : S₁ ^ 3 / (R : ℝ) ^ 2 ≤ S₃ := (div_le_iff₀ (sq_pos_of_pos hR_pos)).mpr (by linarith)
    linarith
  let E : Finset (Fin R) := Finset.univ.erase r₀
  have hS₁_eq : Finset.sum E lam = S₁ - a := by
    have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ r₀)
    dsimp [S₁, a, E] at h ⊢
    linarith
  have hS₃_eq : Finset.sum E (fun r => lam r ^ 3) = S₃ - a ^ 3 := by
    have h := Finset.add_sum_erase Finset.univ (fun r => lam r ^ 3) (Finset.mem_univ r₀)
    dsimp [S₃, a, E] at h ⊢
    linarith
  have hE_card : (E.card : ℝ) ≤ (R : ℝ) := by
    have hc : E.card ≤ (Finset.univ : Finset (Fin R)).card :=
      Finset.card_le_card (Finset.erase_subset r₀ Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hhold := ts_sum_cube_ge E lam (fun r _ => hlam r)
  rw [hS₁_eq, hS₃_eq] at hhold
  have hS₃_rem_nn : 0 ≤ S₃ - a ^ 3 := by
    rw [← hS₃_eq]
    exact Finset.sum_nonneg fun r _ => pow_nonneg (hlam r) 3
  have hhold' : (S₁ - a) ^ 3 ≤ (R : ℝ) ^ 2 * (S₃ - a ^ 3) := by
    calc (S₁ - a) ^ 3 ≤ (E.card : ℝ) ^ 2 * (S₃ - a ^ 3) := hhold
      _ ≤ (R : ℝ) ^ 2 * (S₃ - a ^ 3) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_card 2) hS₃_rem_nn
  have hdiv' : (S₁ - a) ^ 3 / (R : ℝ) ^ 2 ≤ S₃ - a ^ 3 :=
    (div_le_iff₀ (sq_pos_of_pos hR_pos)).mpr (by linarith)
  have hexp : S₁ ^ 3 - 3 * a * S₁ ^ 2 ≤ (S₁ - a) ^ 3 := by
    have : 0 ≤ a ^ 2 * (3 * S₁ - a) := mul_nonneg (sq_nonneg a) (by linarith)
    linarith
  have hkey : a ^ 3 ≤ (S₃ - S₁ ^ 3 / (R : ℝ) ^ 2) + 3 * a * S₁ ^ 2 / (R : ℝ) ^ 2 := by
    have h1 : (S₁ ^ 3 - 3 * a * S₁ ^ 2) / (R : ℝ) ^ 2 ≤ S₃ - a ^ 3 :=
      le_trans (div_le_div_of_nonneg_right hexp (sq_nonneg (R : ℝ))) hdiv'
    have h2 : (S₁ ^ 3 - 3 * a * S₁ ^ 2) / (R : ℝ) ^ 2 =
        S₁ ^ 3 / (R : ℝ) ^ 2 - 3 * a * S₁ ^ 2 / (R : ℝ) ^ 2 := sub_div _ _ _
    linarith
  by_cases hcase : 3 * a * S₁ ^ 2 / (R : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * a ^ 3
  · have : a ^ 3 ≤ 4 * (S₃ - S₁ ^ 3 / (R : ℝ) ^ 2) := by linarith
    have hnn : 0 ≤ 8 * (S₁ / (R : ℝ)) ^ 3 := by positivity
    linarith
  · push Not at hcase
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := le_antisymm (not_lt.mp h0) ha_nn
      rw [ha0] at hcase
      norm_num at hcase
    have ha_sq : a ^ 2 ≤ 4 * (S₁ / (R : ℝ)) ^ 2 := by
      have h1 : a * ((3 / 4 : ℝ) * a ^ 2) ≤ a * (3 * (S₁ / (R : ℝ)) ^ 2) := by
        have h2 : 3 * a * S₁ ^ 2 / (R : ℝ) ^ 2 = a * (3 * (S₁ / (R : ℝ)) ^ 2) := by ring
        linarith
      have h2 := le_of_mul_le_mul_left h1 ha_pos
      linarith
    have ha_le2 : a ≤ 2 * (S₁ / (R : ℝ)) := by
      nlinarith [div_nonneg hS₁_nn hR_pos.le]
    have ha_cube : a ^ 3 ≤ 8 * (S₁ / (R : ℝ)) ^ 3 := by
      have h1 := pow_le_pow_left₀ ha_nn ha_le2 3
      calc a ^ 3 ≤ (2 * (S₁ / (R : ℝ))) ^ 3 := h1
        _ = 8 * (S₁ / (R : ℝ)) ^ 3 := by ring
    linarith

lemma ts_matrix_trace_bound {R K : ℕ} (hR : 1 ≤ R) (A : Matrix (Fin R) (Fin K) ℂ)
    (v : Fin K → ℂ) :
    let H : Matrix (Fin R) (Fin R) ℂ := A * Aᴴ
    let l2u : ℝ := Finset.sum Finset.univ (fun i : Fin R => ‖(A *ᵥ v) i‖ ^ 2)
    let l2v : ℝ := Finset.sum Finset.univ (fun k : Fin K => ‖v k‖ ^ 2)
    l2u ^ 3 ≤ l2v ^ 3 *
      (4 * (((H ^ 3).trace).re - ((H.trace).re) ^ 3 / (R : ℝ) ^ 2) +
       8 * (((H.trace).re) / (R : ℝ)) ^ 3) := by
  intro H l2u l2v
  have hH : H.IsHermitian := by
    dsimp [H]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- All eigenvalues of H = A * Aᴴ are nonnegative
  have hquad_eq : ∀ w : Fin R → ℂ,
      (star w ⬝ᵥ (H *ᵥ w)).re = Finset.sum Finset.univ (fun k : Fin K => ‖(Aᴴ *ᵥ w) k‖ ^ 2) := by
    intro w
    have hdot : star w ⬝ᵥ (H *ᵥ w) =
        Finset.sum Finset.univ (fun k : Fin K => ((‖(Aᴴ *ᵥ w) k‖ ^ 2 : ℝ) : ℂ)) := by
      have h1 : star w ⬝ᵥ (H *ᵥ w) = star (Aᴴ *ᵥ w) ⬝ᵥ (Aᴴ *ᵥ w) := by
        dsimp [H]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hst : star w ᵥ* A = star (Aᴴ *ᵥ w) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [hst]
      rw [h1, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.star_apply]
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Complex.ofReal_re _
  have hlam_nn : ∀ r : Fin R, 0 ≤ hH.eigenvalues r := by
    intro r
    rw [hH.eigenvalues_eq r, RCLike.re_to_complex, hquad_eq]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hne : (Finset.univ : Finset (Fin R)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne
  set lam_max : ℝ := hH.eigenvalues r₀
  have hlam_le : ∀ r : Fin R, hH.eigenvalues r ≤ lam_max := fun r => hr₀_max r (Finset.mem_univ r)
  -- Spectral bound: Re ⟨w, H w⟩ ≤ lam_max * ‖w‖₂²
  have hrayleigh : ∀ w : Fin R → ℂ,
      (star w ⬝ᵥ (H *ᵥ w)).re ≤ lam_max * Finset.sum Finset.univ (fun i : Fin R => ‖w i‖ ^ 2) := by
    intro w
    let U : Matrix (Fin R) (Fin R) ℂ := (hH.eigenvectorUnitary : Matrix (Fin R) (Fin R) ℂ)
    let y : Fin R → ℂ := Uᴴ *ᵥ w
    have hU_mul : U * Uᴴ = 1 := by
      have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using this
    have hU_star_mul : Uᴴ * U = 1 := by
      have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using this
    have hH_eq : H = U * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * Uᴴ := by
      have h := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hdot_y : star w ⬝ᵥ (H *ᵥ w) =
        Finset.sum Finset.univ (fun r : Fin R => (hH.eigenvalues r : ℂ) * ((‖y r‖ ^ 2 : ℝ) : ℂ)) := by
      conv_lhs => rw [hH_eq]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hvec : star w ᵥ* U = star y := by
        dsimp [y]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hvec, dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.mulVec_diagonal, Pi.star_apply]
      have hnorm : star (y r) * y r = ((‖y r‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (y r) * ((hH.eigenvalues r : ℂ) * y r)
          = (hH.eigenvalues r : ℂ) * (star (y r) * y r) := by ring
        _ = (hH.eigenvalues r : ℂ) * ((‖y r‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
    have hnorm_y : Finset.sum Finset.univ (fun r : Fin R => ‖y r‖ ^ 2) =
        Finset.sum Finset.univ (fun i : Fin R => ‖w i‖ ^ 2) := by
      have h1 : star y ⬝ᵥ y = star w ⬝ᵥ w := by
        dsimp [y]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
      have hre := congrArg Complex.re h1
      have hsum_norm : ∀ z : Fin R → ℂ, (star z ⬝ᵥ z).re =
          Finset.sum Finset.univ (fun i : Fin R => ‖z i‖ ^ 2) := fun z => by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.star_apply]
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rwa [hsum_norm y, hsum_norm w] at hre
    rw [hdot_y, Complex.re_sum]
    have hterm : ∀ r : Fin R,
        ((hH.eigenvalues r : ℂ) * ((‖y r‖ ^ 2 : ℝ) : ℂ)).re = hH.eigenvalues r * ‖y r‖ ^ 2 := fun r => by
      simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm]
    calc Finset.sum Finset.univ (fun r : Fin R => hH.eigenvalues r * ‖y r‖ ^ 2)
        ≤ Finset.sum Finset.univ (fun r : Fin R => lam_max * ‖y r‖ ^ 2) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hlam_le r) (sq_nonneg _)
      _ = lam_max * Finset.sum Finset.univ (fun r : Fin R => ‖y r‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = lam_max * Finset.sum Finset.univ (fun i : Fin R => ‖w i‖ ^ 2) := by rw [hnorm_y]
  -- Prove l2u ≤ lam_max * l2v via Cauchy-Schwarz on ⟨Aᴴ (A v), v⟩ = l2u
  have hl2u_le : l2u ≤ lam_max * l2v := by
    by_cases hu0 : l2u = 0
    · rw [hu0]
      exact mul_nonneg (hlam_nn r₀) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hu_pos : 0 < l2u := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu0)
      let u : Fin R → ℂ := A *ᵥ v
      have hinner : ((l2u : ℝ) : ℂ) = star (Aᴴ *ᵥ u) ⬝ᵥ v := by
        have h1 : star u ⬝ᵥ u = ((l2u : ℝ) : ℂ) := by
          rw [dotProduct, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.star_apply, u]
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← h1]
        calc star u ⬝ᵥ u
            = star u ⬝ᵥ (A *ᵥ v) := rfl
          _ = (star u ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
          _ = star (Aᴴ *ᵥ u) ⬝ᵥ v := by
              conv_rhs => rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      have hcs : l2u ^ 2 ≤ (Finset.sum Finset.univ (fun k : Fin K => ‖(Aᴴ *ᵥ u) k‖ ^ 2)) * l2v := by
        have hnorm_eq : l2u = ‖star (Aᴴ *ᵥ u) ⬝ᵥ v‖ := by
          rw [← hinner, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
        have htri : l2u ≤ Finset.sum Finset.univ (fun k : Fin K => ‖(Aᴴ *ᵥ u) k‖ * ‖v k‖) := by
          rw [hnorm_eq, dotProduct]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          simp only [Pi.star_apply, norm_mul, norm_star, le_refl]
        exact (pow_le_pow_left₀ hu_pos.le htri 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖(Aᴴ *ᵥ u) k‖) (fun k => ‖v k‖))
      have hray : Finset.sum Finset.univ (fun k : Fin K => ‖(Aᴴ *ᵥ u) k‖ ^ 2) ≤ lam_max * l2u := by
        rw [← hquad_eq u]
        exact hrayleigh u
      have hmul : l2u * l2u ≤ l2u * (lam_max * l2v) := by
        calc l2u * l2u = l2u ^ 2 := by ring
          _ ≤ (Finset.sum Finset.univ (fun k : Fin K => ‖(Aᴴ *ᵥ u) k‖ ^ 2)) * l2v := hcs
          _ ≤ (lam_max * l2u) * l2v :=
              mul_le_mul_of_nonneg_right hray (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = l2u * (lam_max * l2v) := by ring
      exact le_of_mul_le_mul_left hmul hu_pos
  -- Trace identities for H and H^3
  have htr1 : (H.trace).re = Finset.sum Finset.univ hH.eigenvalues := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have htr3 : ((H ^ 3).trace).re = Finset.sum Finset.univ (fun r : Fin R => hH.eigenvalues r ^ 3) := by
    let U : Matrix (Fin R) (Fin R) ℂ := (hH.eigenvectorUnitary : Matrix (Fin R) (Fin R) ℂ)
    let D : Matrix (Fin R) (Fin R) ℂ := Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ))
    have hU_star_mul : Uᴴ * U = 1 := by
      have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using this
    have hH_eq : H = U * D * Uᴴ := by
      have h := hH.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hH3 : H ^ 3 = U * (D ^ 3) * Uᴴ := by
      rw [hH_eq]
      calc (U * D * Uᴴ) ^ 3
          = (U * D * Uᴴ) * ((U * D * Uᴴ) * (U * D * Uᴴ)) := pow_three _
        _ = U * D * (Uᴴ * U) * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * (D * D)) * Uᴴ := by rw [hU_star_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * (D ^ 3) * Uᴴ := by rw [← pow_three]
    have htr_eq : (H ^ 3).trace = (D ^ 3).trace := by
      rw [hH3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_star_mul, Matrix.one_mul]
    have hD3 : D ^ 3 = Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ) ^ 3) := by
      dsimp [D]
      rw [pow_three, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext r; ring
    rw [htr_eq, hD3, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    norm_cast
  have hcube := ts_cube_eigenvalue_ineq hR hH.eigenvalues hlam_nn r₀
  rw [← htr1, ← htr3] at hcube
  have hl2u_nn : 0 ≤ l2u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl2v_nn : 0 ≤ l2v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc l2u ^ 3 ≤ (lam_max * l2v) ^ 3 := pow_le_pow_left₀ hl2u_nn hl2u_le 3
    _ = l2v ^ 3 * lam_max ^ 3 := by ring
    _ ≤ l2v ^ 3 * (4 * (((H ^ 3).trace).re - ((H.trace).re) ^ 3 / (R : ℝ) ^ 2) +
          8 * (((H.trace).re) / (R : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hcube (pow_nonneg hl2v_nn 3)

-- Part 2: Non-stationary phase (repeated IBP) and Poisson summation for gmSmoothW

lemma ts_deriv_eq_zero_of_eq_zero_outside_Ioo {a b : ℝ} (_hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = 0) :
    ∀ x : ℝ, x ∉ Set.Ioo a b → deriv f x = 0 := by
  have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  intro x hx
  by_cases hlt : x < a
  · have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isOpen_Iio (a := a)).mem_nhds hlt] with y hy
      exact hsupp y (fun hm => absurd hm.1 (not_lt.mpr (le_of_lt hy)))
    rw [hev.deriv_eq, deriv_const]
  · by_cases hgt : b < x
    · have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
        filter_upwards [(isOpen_Ioi (a := b)).mem_nhds hgt] with y hy
        exact hsupp y (fun hm => absurd hm.2 (not_lt.mpr (le_of_lt hy)))
      rw [hev.deriv_eq, deriv_const]
    · push Not at hlt hgt
      have hcases : x = a ∨ x = b := by
        by_contra hneither
        push Not at hneither
        exact hx ⟨lt_of_le_of_ne hlt (Ne.symm hneither.1), lt_of_le_of_ne hgt hneither.2⟩
      rcases hcases with hxa | hxb
      · rw [hxa]
        have harg : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [sub_zero] using (tendsto_const_nhds (x := a)).sub h1
        have hlim : Tendsto (fun n : ℕ => deriv f (a - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv f a)) :=
          hcont.continuousAt.tendsto.comp harg
        have hzero : ∀ n : ℕ, deriv f (a - 1 / ((n : ℝ) + 1)) = 0 := fun n => by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hev : f =ᶠ[𝓝 (a - 1 / ((n : ℝ) + 1))] (fun _ => (0 : ℂ)) := by
            filter_upwards [(isOpen_Iio (a := a)).mem_nhds (Set.mem_Iio.mpr (by linarith))] with y hy
            exact hsupp y (fun hm => by linarith [hm.1, Set.mem_Iio.mp hy])
          rw [hev.deriv_eq, deriv_const]
        simp_rw [hzero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · rw [hxb]
        have harg : Tendsto (fun n : ℕ => b + 1 / ((n : ℝ) + 1)) atTop (𝓝 b) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [add_zero] using (tendsto_const_nhds (x := b)).add h1
        have hlim : Tendsto (fun n : ℕ => deriv f (b + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv f b)) :=
          hcont.continuousAt.tendsto.comp harg
        have hzero : ∀ n : ℕ, deriv f (b + 1 / ((n : ℝ) + 1)) = 0 := fun n => by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hev : f =ᶠ[𝓝 (b + 1 / ((n : ℝ) + 1))] (fun _ => (0 : ℂ)) := by
            filter_upwards [(isOpen_Ioi (a := b)).mem_nhds (Set.mem_Ioi.mpr (by linarith))] with y hy
            exact hsupp y (fun hm => by linarith [hm.2, Set.mem_Ioi.mp hy])
          rw [hev.deriv_eq, deriv_const]
        simp_rw [hzero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma ts_ibp_exp_I_pow {a b : ℝ} (hab : a < b) (ω : ℝ) (hω : ω ≠ 0) :
    ∀ j : ℕ, ∀ f : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → (∀ x : ℝ, x ∉ Set.Ioo a b → f x = 0) →
      ‖∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖ ≤
        (1 / |ω| ^ j) * ∫ x in a..b, ‖iteratedDeriv j f x‖ := by
  intro j
  induction j with
  | zero =>
    intro f hf hsupp
    simp only [pow_zero, div_one, one_mul, iteratedDeriv_zero]
    have hI : (∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
        ∫ x in a..b, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
      rw [intervalIntegral.integral_of_le hab.le]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hnot : x ∉ Set.Ioo a b := fun h => hx ⟨h.1, h.2.le⟩
      simp [hsupp x hnot]
    rw [hI]
    have hcont : Continuous (fun x : ℝ => ‖f x‖) := hf.continuous.norm
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab.le
      (f := fun x : ℝ => f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
    refine hle.trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (ω : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  | succ j ih =>
    intro f hf hsupp
    have hsupp_d : ∀ x : ℝ, x ∉ Set.Ioo a b → deriv f x = 0 :=
      ts_deriv_eq_zero_of_eq_zero_outside_Ioo hab hf hsupp
    have hf_d : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hL : (∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
        ∫ x in a..b, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
      rw [intervalIntegral.integral_of_le hab.le]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hsupp x (fun h => hx ⟨h.1, h.2.le⟩)]
    have hR : (∫ x : ℝ, deriv f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
        ∫ x in a..b, deriv f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
      rw [intervalIntegral.integral_of_le hab.le]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hsupp_d x (fun h => hx ⟨h.1, h.2.le⟩)]
    have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hibp_eq : (∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
        -(1 / (Complex.I * (ω : ℂ))) *
          ∫ x : ℝ, deriv f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
      rw [hL, hR]
      let E : ℝ → ℂ := fun x => Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) / (Complex.I * (ω : ℂ))
      have hE_deriv : ∀ x ∈ Set.uIcc a b,
          HasDerivAt E (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * (ω : ℂ) * (t : ℂ)) (Complex.I * (ω : ℂ)) x := by
          simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ω : ℂ))
        have h2 := h1.cexp.div_const (Complex.I * (ω : ℂ))
        convert h2 using 1
        have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
        field_simp [hIω, hωC]
      have hf_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt f (deriv f x) x := fun x _ =>
        (hf.differentiable (by decide)).differentiableAt.hasDerivAt
      have hcont_E : Continuous (fun x : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hE_deriv
        (hf_d.continuous.intervalIntegrable _ _) (hcont_E.intervalIntegrable _ _)
      have hfa : f a = 0 := hsupp a (fun h => lt_irrefl a h.1)
      have hfb : f b = 0 := hsupp b (fun h => lt_irrefl b h.2)
      rw [hfa, hfb, zero_mul, zero_mul, sub_zero] at hibp
      rw [hibp]
      have hpull : (∫ x in a..b, deriv f x * E x) =
          (1 / (Complex.I * (ω : ℂ))) *
            ∫ x in a..b, deriv f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        dsimp [E]; ring
      rw [hpull]; ring
    rw [hibp_eq, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hstep := ih (deriv f) hf_d hsupp_d
    have hsucc : ∀ x : ℝ, iteratedDeriv j (deriv f) x = iteratedDeriv (j + 1) f x := fun x => by
      rw [← iteratedDeriv_succ']
    simp_rw [hsucc] at hstep
    calc (1 / |ω|) * ‖∫ x : ℝ, deriv f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖
        ≤ (1 / |ω|) * ((1 / |ω| ^ j) * ∫ x in a..b, ‖iteratedDeriv (j + 1) f x‖) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (1 / |ω| ^ (j + 1)) * ∫ x in a..b, ‖iteratedDeriv (j + 1) f x‖ := by
          rw [pow_succ]; ring

lemma ts_gmHhat_zero_decay (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, τ ≠ 0 → ‖gmHhat τ 0‖ ≤ C / |τ| ^ j := by
  let g : ℝ → ℂ := fun y => ((gmBump (Real.exp y) ^ 2 * Real.exp y : ℝ) : ℂ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp (((gmBump_contDiff.comp Real.contDiff_exp).pow 2).mul
      Real.contDiff_exp)
  have hg_supp : ∀ y : ℝ, y ∉ Set.Ioo (-1 : ℝ) 1 → g y = 0 := by
    intro y hy
    have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hnot : Real.exp y ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := by
      intro hmem
      by_cases h1 : 1 ≤ y
      · have := Real.exp_le_exp.mpr h1; linarith [hmem.2]
      · have h2 : y ≤ -1 := by
          by_contra hlt; push Not at hlt h1; exact hy ⟨hlt, h1⟩
        have hexp : Real.exp y ≤ Real.exp (-1) := Real.exp_le_exp.mpr h2
        rw [Real.exp_neg] at hexp
        have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
          rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        linarith [hmem.1]
    simp [g, gmBump_eq_zero_of_not_mem_Ioo hnot]
  have hhat_eq : ∀ τ : ℝ, gmHhat τ 0 =
      ∫ y : ℝ, g y * Complex.exp (Complex.I * (τ : ℂ) * (y : ℂ)) := by
    intro τ
    have hhat : gmHhat τ 0 = ∫ u : ℝ, gmH τ u := by
      unfold gmHhat gmFourier
      rw [Real.fourier_real_eq_integral_exp_smul]
      simp
    rw [hhat]
    have hIoi : (∫ u : ℝ, gmH τ u) =
        ∫ u in Set.Ioi (0 : ℝ), ((gmBump u ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)) := by
      have h1 : (∫ u : ℝ, gmH τ u) = ∫ u in Set.Ioi (0 : ℝ), gmH τ u := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
          have : ¬ (0 < u) := hu; simp [gmH, this]
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => by simp [gmH, Set.mem_Ioi.mp hu]
    rw [hIoi]
    have himg : Set.Ioi (0 : ℝ) = Real.exp '' Set.univ := by ext u; simp [Real.range_exp]
    rw [himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn,
      MeasureTheory.setIntegral_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos y), Real.log_exp, Complex.real_smul, Complex.ofReal_mul]
    have : (τ : ℂ) * Complex.I * (y : ℂ) = Complex.I * (τ : ℂ) * (y : ℂ) := by ring
    rw [this]; ring
  set C : ℝ := (∫ y in (-1 : ℝ)..1, ‖iteratedDeriv j g y‖) + 1
  have hI_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖iteratedDeriv j g y‖ :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  refine ⟨C, by linarith, fun τ hτ => ?_⟩
  rw [hhat_eq τ]
  have hbd := ts_ibp_exp_I_pow (by norm_num : (-1 : ℝ) < 1) τ hτ j g hg_cd hg_supp
  calc ‖∫ y : ℝ, g y * Complex.exp (Complex.I * (τ : ℂ) * (y : ℂ))‖
      ≤ (1 / |τ| ^ j) * ∫ y in (-1 : ℝ)..1, ‖iteratedDeriv j g y‖ := hbd
    _ ≤ (1 / |τ| ^ j) * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (by positivity)
    _ = C / |τ| ^ j := by ring

lemma ts_osc_contDiff {φ : ℝ → ℂ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : ∀ u : ℝ, u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → φ u = 0) (τ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ => φ x * if 0 < x then Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) else 0) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 / 4 < x
  · have hev : (fun u : ℝ => φ u * if 0 < u then Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)) else 0) =ᶠ[𝓝 x]
        (fun u : ℝ => φ u * Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ))) := by
      filter_upwards [(isOpen_Ioi (a := (1 / 4 : ℝ))).mem_nhds hx] with u hu
      have hpos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
      simp [hpos]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) Real.log x := Real.contDiffAt_log.mpr (by linarith)
    have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ))) x :=
      Complex.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hlog))
    exact hφ_cd.contDiffAt.mul hexp
  · have hlt : x < 1 / 2 := by linarith
    have hev : (fun u : ℝ => φ u * if 0 < u then Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)) else 0) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_Iio (a := (1 / 2 : ℝ))).mem_nhds hlt] with u hu
      have hnot : u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := fun h => by linarith [h.1, Set.mem_Iio.mp hu]
      simp [hφ_supp u hnot]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma ts_osc_iteratedDeriv_bound :
    ∀ j : ℕ, ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ u : ℝ, u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → φ u = 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ τ u : ℝ,
        ‖iteratedDeriv j (fun x : ℝ => φ x * if 0 < x then
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) else 0) u‖ ≤
        C * (1 + |τ|) ^ j := by
  intro j
  induction j with
  | zero =>
    intro φ hφ_cd hφ_supp
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 5 / 2)).exists_bound_of_continuousOn
      hφ_cd.continuous.continuousOn
    refine ⟨max B 1, by positivity, fun τ u => ?_⟩
    simp only [iteratedDeriv_zero, pow_zero, mul_one]
    by_cases hu : u ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
    · have hpos : 0 < u := by linarith [hu.1]
      simp only [hpos, ↓reduceIte, norm_mul, Complex.norm_exp]
      have hre : ((τ : ℂ) * Complex.I * (Real.log u : ℂ)).re = 0 :=
        ts_re_mul_I_ofReal τ (Real.log u)
      rw [hre, Real.exp_zero, mul_one]
      exact le_trans (hB u ⟨hu.1.le, hu.2.le⟩) (le_max_left B 1)
    · rw [hφ_supp u hu, zero_mul, norm_zero]
      positivity
  | succ j ih =>
    intro φ hφ_cd hφ_supp
    let φ₁ : ℝ → ℂ := deriv φ
    let φ₂ : ℝ → ℂ := fun x => if 0 < x then φ x / (x : ℂ) else 0
    have hφ₁_cd : ContDiff ℝ (⊤ : ℕ∞) φ₁ := (contDiff_infty_iff_deriv.mp hφ_cd).2
    have hφ₁_supp : ∀ u : ℝ, u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → φ₁ u = 0 :=
      ts_deriv_eq_zero_of_eq_zero_outside_Ioo (by norm_num) hφ_cd hφ_supp
    have hφ₂_supp : ∀ u : ℝ, u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → φ₂ u = 0 := fun u hu => by
      dsimp [φ₂]; split_ifs <;> simp [hφ_supp u hu]
    have hφ₂_cd : ContDiff ℝ (⊤ : ℕ∞) φ₂ := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : 1 / 4 < x
      · have hev : φ₂ =ᶠ[𝓝 x] (fun u : ℝ => φ u * ((u⁻¹ : ℝ) : ℂ)) := by
          filter_upwards [(isOpen_Ioi (a := (1 / 4 : ℝ))).mem_nhds hx] with u hu
          have hpos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
          simp [φ₂, hpos, div_eq_mul_inv]
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        exact hφ_cd.contDiffAt.mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.inv (by dsimp; linarith)))
      · have hlt : x < 1 / 2 := by linarith
        have hev : φ₂ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_Iio (a := (1 / 2 : ℝ))).mem_nhds hlt] with u hu
          exact hφ₂_supp u (fun h => by linarith [h.1, Set.mem_Iio.mp hu])
        exact contDiffAt_const.congr_of_eventuallyEq hev
    obtain ⟨C₁, hC₁, hbd₁⟩ := ih φ₁ hφ₁_cd hφ₁_supp
    obtain ⟨C₂, hC₂, hbd₂⟩ := ih φ₂ hφ₂_cd hφ₂_supp
    refine ⟨C₁ + C₂, by linarith, fun τ u => ?_⟩
    let G : (ℝ → ℂ) → ℝ → ℂ := fun ψ x =>
      ψ x * if 0 < x then Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) else 0
    have hderiv_eq : deriv (G φ) = fun x => G φ₁ x + ((τ : ℂ) * Complex.I) * G φ₂ x := by
      ext x
      by_cases hx : 1 / 4 < x
      · have hpos : 0 < x := by linarith
        have hev : G φ =ᶠ[𝓝 x]
            (fun y : ℝ => φ y * Complex.exp ((τ : ℂ) * Complex.I * (Real.log y : ℂ))) := by
          filter_upwards [(isOpen_Ioi (a := (1 / 4 : ℝ))).mem_nhds hx] with y hy
          have hy0 : 0 < y := by linarith [Set.mem_Ioi.mp hy]
          simp [G, hy0]
        rw [hev.deriv_eq]
        have hd1 : HasDerivAt φ (φ₁ x) x :=
          (hφ_cd.differentiable (by decide)).differentiableAt.hasDerivAt
        have hdlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hpos.ne'
        have hdexp : HasDerivAt (fun y : ℝ => Complex.exp ((τ : ℂ) * Complex.I * (Real.log y : ℂ)))
            (Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) * ((τ : ℂ) * Complex.I * (x⁻¹ : ℝ))) x := by
          have h1 : HasDerivAt (fun y : ℝ => (τ : ℂ) * Complex.I * (Real.log y : ℂ))
              ((τ : ℂ) * Complex.I * (x⁻¹ : ℝ)) x :=
            (hdlog.ofReal_comp).const_mul ((τ : ℂ) * Complex.I)
          exact h1.cexp
        have hprod : HasDerivAt (fun y : ℝ => φ y * Complex.exp ((τ : ℂ) * Complex.I * (Real.log y : ℂ)))
            (φ₁ x * Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) +
              φ x * (Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) * ((τ : ℂ) * Complex.I * (x⁻¹ : ℝ)))) x :=
          hd1.mul hdexp
        rw [hprod.deriv]
        simp only [G, φ₂, hpos, ↓reduceIte, Complex.ofReal_inv]
        ring
      · have hlt : x < 1 / 2 := by linarith
        have hev : G φ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
          filter_upwards [(isOpen_Iio (a := (1 / 2 : ℝ))).mem_nhds hlt] with y hy
          have hnot : y ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := fun h => by linarith [h.1, Set.mem_Iio.mp hy]
          simp [G, hφ_supp y hnot]
        rw [hev.deriv_eq, deriv_const]
        have hnot : x ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := fun h => by linarith [h.1]
        simp [G, hφ₁_supp x hnot, hφ₂_supp x hnot]
    have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (G φ₁) := ts_osc_contDiff hφ₁_cd hφ₁_supp τ
    have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (G φ₂) := ts_osc_contDiff hφ₂_cd hφ₂_supp τ
    have hsucc : iteratedDeriv (j + 1) (G φ) u =
        iteratedDeriv j (G φ₁) u + ((τ : ℂ) * Complex.I) * iteratedDeriv j (G φ₂) u := by
      rw [iteratedDeriv_succ', hderiv_eq]
      have hcd2m : ContDiff ℝ (⊤ : ℕ∞) (fun x => ((τ : ℂ) * Complex.I) * G φ₂ x) :=
        contDiff_const.mul hcd2
      have hadd := iteratedDeriv_add (n := j) (x := u)
        (hcd1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hcd2m.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      have hcmul := iteratedDeriv_const_mul (n := j) (x := u) ((τ : ℂ) * Complex.I)
        (hcd2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      change iteratedDeriv j (G φ₁ + fun x => ((τ : ℂ) * Complex.I) * G φ₂ x) u = _
      rw [hadd, hcmul]
    change ‖iteratedDeriv (j + 1) (G φ) u‖ ≤ _
    rw [hsucc]
    calc ‖iteratedDeriv j (G φ₁) u + ((τ : ℂ) * Complex.I) * iteratedDeriv j (G φ₂) u‖
        ≤ ‖iteratedDeriv j (G φ₁) u‖ + ‖((τ : ℂ) * Complex.I) * iteratedDeriv j (G φ₂) u‖ :=
          norm_add_le _ _
      _ = ‖iteratedDeriv j (G φ₁) u‖ + |τ| * ‖iteratedDeriv j (G φ₂) u‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      _ ≤ C₁ * (1 + |τ|) ^ j + |τ| * (C₂ * (1 + |τ|) ^ j) := by
          have h1 := hbd₁ τ u
          have h2 := mul_le_mul_of_nonneg_left (hbd₂ τ u) (abs_nonneg τ)
          linarith
      _ ≤ C₁ * (1 + |τ|) ^ (j + 1) + C₂ * (1 + |τ|) ^ (j + 1) := by
          have h1 : (1 + |τ|) ^ j ≤ (1 + |τ|) ^ (j + 1) := by
            rw [pow_succ]; nlinarith [abs_nonneg τ, pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |τ|) j]
          have h2 : |τ| * (1 + |τ|) ^ j ≤ (1 + |τ|) ^ (j + 1) := by
            rw [pow_succ]; nlinarith [abs_nonneg τ, pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |τ|) j]
          have ha : C₁ * (1 + |τ|) ^ j ≤ C₁ * (1 + |τ|) ^ (j + 1) :=
            mul_le_mul_of_nonneg_left h1 hC₁.le
          have hb : |τ| * (C₂ * (1 + |τ|) ^ j) ≤ C₂ * (1 + |τ|) ^ (j + 1) := by
            calc |τ| * (C₂ * (1 + |τ|) ^ j) = C₂ * (|τ| * (1 + |τ|) ^ j) := by ring
              _ ≤ C₂ * (1 + |τ|) ^ (j + 1) := mul_le_mul_of_nonneg_left h2 hC₂.le
          linarith
      _ = (C₁ + C₂) * (1 + |τ|) ^ (j + 1) := by ring

lemma ts_gmHhat_xi_decay (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ξ : ℝ, ξ ≠ 0 →
      ‖gmHhat τ ξ‖ ≤ C * (1 + |τ|) ^ j / |ξ| ^ j := by
  let φ : ℝ → ℂ := fun u => ((gmBump u ^ 2 : ℝ) : ℂ)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    Complex.ofRealCLM.contDiff.comp (gmBump_contDiff.pow 2)
  have hφ_supp : ∀ u : ℝ, u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → φ u = 0 := fun u hu => by
    simp [φ, gmBump_eq_zero_of_not_mem_Ioo hu]
  obtain ⟨C₀, hC₀, hbd⟩ := ts_osc_iteratedDeriv_bound j φ hφ_cd hφ_supp
  refine ⟨2 * C₀ / (2 * Real.pi) ^ j, by positivity, fun τ ξ hξ => ?_⟩
  have hgmH_eq : gmH τ = fun x : ℝ =>
      φ x * if 0 < x then Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) else 0 := by
    ext x; dsimp [gmH, φ]; split_ifs <;> simp
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (gmH τ) := by
    rw [hgmH_eq]; exact ts_osc_contDiff hφ_cd hφ_supp τ
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → gmH τ x = 0 := fun x hx => by
    rw [hgmH_eq]; simp [hφ_supp x hx]
  have hhat_eq : gmHhat τ ξ =
      ∫ x : ℝ, gmH τ x * Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)) := by
    unfold gmHhat gmFourier
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 2; push_cast; ring
  rw [hhat_eq]
  have hω_ne : (-2 * Real.pi * ξ : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hξ
  have hibp := ts_ibp_exp_I_pow (by norm_num : (1 / 2 : ℝ) < 5 / 2) (-2 * Real.pi * ξ) hω_ne j
    (gmH τ) hcd hsupp
  have habs_ω : |-2 * Real.pi * ξ| = (2 * Real.pi) * |ξ| := by
    rw [show -2 * Real.pi * ξ = -(2 * Real.pi) * ξ by ring, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [habs_ω, mul_pow] at hibp
  have hint_le : (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖iteratedDeriv j (gmH τ) x‖) ≤
      2 * (C₀ * (1 + |τ|) ^ j) := by
    have hconst : (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖iteratedDeriv j (gmH τ) x‖) ≤
        ∫ _x in (1 / 2 : ℝ)..(5 / 2 : ℝ), C₀ * (1 + |τ|) ^ j := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
      · exact ((hcd.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).norm).intervalIntegrable _ _
      · intro x _
        rw [hgmH_eq]
        exact hbd τ x
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    have : (5 / 2 : ℝ) - (1 / 2 : ℝ) = 2 := by norm_num
    rwa [this] at hconst
  calc ‖∫ x : ℝ, gmH τ x * Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ))‖
      ≤ (1 / ((2 * Real.pi) ^ j * |ξ| ^ j)) *
          ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖iteratedDeriv j (gmH τ) x‖ := hibp
    _ ≤ (1 / ((2 * Real.pi) ^ j * |ξ| ^ j)) * (2 * (C₀ * (1 + |τ|) ^ j)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * C₀ / (2 * Real.pi) ^ j) * (1 + |τ|) ^ j / |ξ| ^ j := by ring

lemma ts_gmSmoothW_poisson {N : ℕ} (hN : 2 ≤ N) (τ : ℝ) :
    gmSmoothW N τ =
      ((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) *
        ∑' m : ℤ, gmHhat τ ((m : ℝ) * (N : ℝ)) ∧
    Summable (fun m : ℤ => gmHhat τ ((m : ℝ) * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let f : ℝ → ℂ := fun u => gmH τ (u / (N : ℝ))
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => ((gmBump u ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (gmBump_contDiff.pow 2)
  have hφ_supp : ∀ u : ℝ, u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → ((gmBump u ^ 2 : ℝ) : ℂ) = 0 :=
    fun u hu => by simp [gmBump_eq_zero_of_not_mem_Ioo hu]
  have hgmH_cont : Continuous (gmH τ) := by
    have heq : gmH τ = fun x : ℝ => ((gmBump x ^ 2 : ℝ) : ℂ) *
        if 0 < x then Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ)) else 0 := by
      ext x; dsimp [gmH]; split_ifs <;> simp
    rw [heq]
    exact (ts_osc_contDiff hφ_cd hφ_supp τ).continuous
  have hf_cont : Continuous f := hgmH_cont.comp (continuous_id.div_const (N : ℝ))
  have hf_bigo : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    rw [Filter.Eventually, Filter.mem_cocompact]
    refine ⟨Set.Icc (-(3 * (N : ℝ))) (3 * (N : ℝ)), isCompact_Icc, fun x hx => ?_⟩
    have hnot : x / (N : ℝ) ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := by
      intro hmem
      have h1 : (N : ℝ) / 2 < x := by
        have := (lt_div_iff₀ hN_pos).mp hmem.1; linarith
      have h2 : x < 5 / 2 * (N : ℝ) := by
        have := (div_lt_iff₀ hN_pos).mp hmem.2; linarith
      exact hx ⟨by linarith, by linarith⟩
    have hfz : f x = 0 := by
      dsimp [f, gmH]
      split_ifs <;> simp [gmBump_eq_zero_of_not_mem_Ioo hnot]
    change ‖f x‖ ≤ 1 * ‖|x| ^ (-(2 : ℝ))‖
    rw [hfz, norm_zero]
    positivity
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ = (N : ℂ) * gmHhat τ (ξ * (N : ℝ)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold gmHhat gmFourier
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsub := Measure.integral_comp_mul_left
      (g := fun x : ℝ => Complex.exp (((-2 * Real.pi * x * (ξ * (N : ℝ)) : ℝ) : ℂ) * Complex.I) • gmH τ x)
      ((N : ℝ)⁻¹)
    rw [inv_inv, abs_of_pos hN_pos, Complex.real_smul] at hsub
    have hcongr : (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) • f u) =
        (fun u : ℝ => Complex.exp (((-2 * Real.pi * ((N : ℝ)⁻¹ * u) * (ξ * (N : ℝ)) : ℝ) : ℂ) * Complex.I) •
          gmH τ ((N : ℝ)⁻¹ * u)) := by
      ext u
      have h1 : (N : ℝ)⁻¹ * u = u / (N : ℝ) := by rw [div_eq_inv_mul]
      have h2 : -2 * Real.pi * ((N : ℝ)⁻¹ * u) * (ξ * (N : ℝ)) = -2 * Real.pi * u * ξ := by
        field_simp [hN_pos.ne']
      rw [h2, h1]
    rw [hcongr, hsub]
    simp
  obtain ⟨C₂, hC₂, hdec2⟩ := ts_gmHhat_xi_decay 2
  have hFf_bigo : (𝓕 f) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(N : ℝ) * C₂ * (1 + |τ|) ^ 2 / (N : ℝ) ^ 2, ?_⟩
    rw [Filter.Eventually, Filter.mem_cocompact]
    refine ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun ξ hξ => ?_⟩
    have hξ_ne : ξ ≠ 0 := fun h => hξ (by rw [h]; norm_num)
    have hξN_ne : ξ * (N : ℝ) ≠ 0 := mul_ne_zero hξ_ne hN_pos.ne'
    change ‖𝓕 f ξ‖ ≤ ((N : ℝ) * C₂ * (1 + |τ|) ^ 2 / (N : ℝ) ^ 2) * ‖|ξ| ^ (-(2 : ℝ))‖
    rw [hFf_eq ξ, norm_mul, Complex.norm_natCast]
    have h1 := hdec2 τ (ξ * (N : ℝ)) hξN_ne
    rw [abs_mul, abs_of_pos hN_pos, mul_pow] at h1
    have hnorm_rhs : ‖|ξ| ^ (-(2 : ℝ))‖ = 1 / |ξ| ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg ξ), Real.rpow_two, one_div]
    rw [hnorm_rhs]
    calc (N : ℝ) * ‖gmHhat τ (ξ * (N : ℝ))‖
        ≤ (N : ℝ) * (C₂ * (1 + |τ|) ^ 2 / (|ξ| ^ 2 * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hN_pos.le
      _ = ((N : ℝ) * C₂ * (1 + |τ|) ^ 2 / (N : ℝ) ^ 2) * (1 / |ξ| ^ 2) := by ring
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont one_lt_two hf_bigo hFf_bigo 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpois
  simp_rw [hFf_eq] at hpois
  have hsumm_Ff : Summable (fun m : ℤ => (N : ℂ) * gmHhat τ ((m : ℝ) * (N : ℝ))) := by
    have hbig := hFf_bigo.comp_tendsto Int.tendsto_coe_cofinite
    have hsumm_int := Real.summable_abs_int_rpow one_lt_two
    have hs := summable_of_isBigO hsumm_int hbig
    simpa [Function.comp_def, hFf_eq] using hs
  have hsumm : Summable (fun m : ℤ => gmHhat τ ((m : ℝ) * (N : ℝ))) := by
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := hsumm_Ff.mul_left ((N : ℂ)⁻¹)
    refine h.congr fun m => ?_
    simp [hN_ne]
  -- Relate ∑' n : ℤ, f n to gmSmoothW N τ
  have hW_eq : gmSmoothW N τ =
      Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) * ∑' n : ℤ, f n := by
    have hzero : ∀ n : ℤ, n ∉ (Finset.Icc 1 (3 * N)).map ⟨Nat.cast, Nat.cast_injective⟩ → f n = 0 := by
      intro n hn
      dsimp [f, gmH]
      split_ifs with hpos
      · have hn_pos : 0 < n := by
          have : (0 : ℝ) < (n : ℝ) := (div_pos_iff_of_pos_right hN_pos).mp hpos
          exact_mod_cast this
        have hnot_le : ¬ (n ≤ (3 * N : ℤ)) := by
          intro hle
          apply hn
          rw [Finset.mem_map]
          refine ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp; omega⟩
        have hgt : (5 / 2 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hN_pos]
          have h3 : (3 * N : ℝ) < (n : ℝ) := by exact_mod_cast (not_le.mp hnot_le)
          linarith
        have hnot : (n : ℝ) / (N : ℝ) ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := fun h => by linarith [h.2]
        simp [gmBump_eq_zero_of_not_mem_Ioo hnot]
      · rfl
    rw [tsum_eq_sum hzero, Finset.sum_map, Finset.mul_sum]
    unfold gmSmoothW
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : 0 < n)
    have hdiv_pos : 0 < (n : ℝ) / (N : ℝ) := div_pos hn_pos hN_pos
    simp only [Function.Embedding.coeFn_mk, Int.cast_natCast, f, gmH, hdiv_pos, ↓reduceIte]
    rw [Real.log_div hn_pos.ne' hN_pos.ne']
    have hexp : Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
        Complex.exp ((τ : ℂ) * Complex.I * ((Real.log (n : ℝ) - Real.log (N : ℝ) : ℝ) : ℂ)) =
        Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
        = ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          (Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
            Complex.exp ((τ : ℂ) * Complex.I * ((Real.log (n : ℝ) - Real.log (N : ℝ) : ℝ) : ℂ))) := by
            rw [hexp]
      _ = _ := by ring
  rw [hW_eq, hpois, tsum_mul_left]
  exact ⟨by ring, hsumm⟩

lemma ts_gmHhat_norm_le_two (τ ξ : ℝ) : ‖gmHhat τ ξ‖ ≤ 2 := by
  unfold gmHhat gmFourier
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hI : (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • gmH τ v) =
      ∫ v in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • gmH τ v := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
    have hnot : v ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := fun h => hv ⟨h.1, h.2.le⟩
    dsimp [gmH]
    split_ifs <;> simp [gmBump_eq_zero_of_not_mem_Ioo hnot]
  rw [hI]
  have hbd : ∀ v ∈ Set.uIoc (1 / 2 : ℝ) (5 / 2 : ℝ),
      ‖Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • gmH τ v‖ ≤ 1 := by
    intro v _
    rw [smul_eq_mul, norm_mul, Complex.norm_exp]
    have hre1 : (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    rw [hre1, Real.exp_zero, one_mul]
    dsimp [gmH]
    split_ifs with hpos
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_exp]
      have hre2 : ((τ : ℂ) * Complex.I * (Real.log v : ℂ)).re = 0 :=
        ts_re_mul_I_ofReal τ (Real.log v)
      rw [hre2, Real.exp_zero, mul_one]
      have h1 := gmBump_le_one v
      have h0 := gmBump_nonneg v
      nlinarith
    · simp
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |(5 / 2 : ℝ) - (1 / 2 : ℝ)| = 2 := by norm_num
  rw [hlen, one_mul] at hle
  exact hle

lemma ts_gmSmoothW_norm_le (N : ℕ) (τ : ℝ) : ‖gmSmoothW N τ‖ ≤ 3 * (N : ℝ) := by
  unfold gmSmoothW
  calc ‖Finset.sum (Finset.Icc 1 (3 * N)) (fun n => ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖
      ≤ Finset.sum (Finset.Icc 1 (3 * N)) (fun n => ‖((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖) := norm_sum_le _ _
    _ ≤ Finset.sum (Finset.Icc 1 (3 * N)) (fun _ => (1 : ℝ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_exp]
        have hre : ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)).re = 0 :=
          ts_re_mul_I_ofReal τ (Real.log (n : ℝ))
        rw [hre, Real.exp_zero, mul_one]
        have h1 := gmBump_le_one ((n : ℝ) / (N : ℝ))
        have h0 := gmBump_nonneg ((n : ℝ) / (N : ℝ))
        nlinarith
    _ = 3 * (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        have : 3 * N + 1 - 1 = 3 * N := by omega
        rw [this]; push_cast; ring

lemma ts_tsum_inv_int_sq_le :
    (∑' m : ℤ, if m ≠ 0 then (1 : ℝ) / ((m : ℝ) ^ 2) else 0) ≤ 4 := by
  have hnat : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 1)
    exact h.congr fun k => by simp [Function.comp, one_div]
  have hnat_le : (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) ≤ 2 := by
    have htele : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ))) 1 := by
      have hterm : ∀ k : ℕ,
          (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ)) = 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := fun k => by
        have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
        have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      simp_rw [hterm]
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ n : ℕ,
            Finset.sum (Finset.range n) (fun k => (1 : ℝ) / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) =
              1 - 1 / (n + 1 : ℝ) := by
          intro n; induction n with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      · intro k
        have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k + 1) (by linarith : (k + 1 : ℝ) ≤ k + 2)
        linarith
    rw [hnat.tsum_eq_zero_add]
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    rw [h0]
    have htail : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) :=
      hnat.comp_injective (add_left_injective 1)
    have hle : (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
        ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
      refine htail.tsum_le_tsum (fun k => ?_) htele.summable
      have h1 : (0 : ℝ) < (k + 1 : ℝ) * (k + 2 : ℝ) := by positivity
      have h2 : (k + 1 : ℝ) * (k + 2 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast; nlinarith
      exact one_div_le_one_div_of_le h1 h2
    rw [htele.tsum_eq] at hle
    linarith
  let f : ℤ → ℝ := fun m => if m ≠ 0 then (1 : ℝ) / ((m : ℝ) ^ 2) else 0
  have hf_even : f.Even := fun m => by
    dsimp [f]
    by_cases hm : m = 0
    · subst hm; simp
    · have hneg : -m ≠ 0 := neg_ne_zero.mpr hm
      simp [hm, hneg]
  have hf_summ : Summable f := by
    refine (Real.summable_abs_int_rpow one_lt_two).congr fun m => ?_
    dsimp [f]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, not_false_eq_true, ↓reduceIte]
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, one_div]
  have htsum_int := tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_summ
  have hf0 : f 0 = 0 := by simp [f]
  have hpnat : (∑' n : ℕ+, f (n : ℤ)) = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
    have h1 : (∑' n : ℕ+, f ((n : ℕ) : ℤ)) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) :=
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ => f (k : ℤ))
    calc (∑' n : ℕ+, f (n : ℤ))
        = ∑' n : ℕ+, f ((n : ℕ) : ℤ) := rfl
      _ = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := h1
      _ = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
          congr 1; ext k
          have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          dsimp only [f]
          rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
          push_cast; rfl
  change ∑' m : ℤ, f m ≤ 4
  rw [htsum_int, hf0, zero_add, nsmul_eq_mul, Nat.cast_ofNat, hpnat]
  linarith


end
end GMProof
