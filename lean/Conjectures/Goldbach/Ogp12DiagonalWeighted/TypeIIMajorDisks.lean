import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMobiusHecke
import Conjectures.Goldbach.Ogp12DiagonalWeighted.FormComposition

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open NumberField Complex Filter Topology Finset Polynomial
open CMGold MaynardIdealAnalytic MaynardHeckeBoundary MaynardFiniteRay
open scoped Classical nonZeroDivisors

noncomputable section

/-! ### Section 1: Imaginary quadratic field Q(sqrt(-D)) -/

def imagQuadPoly (D : ℕ) : Polynomial ℚ := X ^ 2 + C (D : ℚ)

lemma imagQuadPoly_monic (D : ℕ) : (imagQuadPoly D).Monic := by
  unfold imagQuadPoly
  refine Polynomial.monic_X_pow_add ?_
  calc (C (D : ℚ)).degree ≤ 0 := Polynomial.degree_C_le
    _ < (2 : WithBot ℕ) := by decide

lemma imagQuadPoly_natDegree (D : ℕ) : (imagQuadPoly D).natDegree = 2 := by
  unfold imagQuadPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 2
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; decide

lemma imagQuadPoly_degree (D : ℕ) : (imagQuadPoly D).degree = 2 := by
  rw [Polynomial.degree_eq_natDegree (imagQuadPoly_monic D).ne_zero, imagQuadPoly_natDegree]
  rfl

lemma imagQuadPoly_irreducible {D : ℕ} (hD : 0 < D) : Irreducible (imagQuadPoly D) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [imagQuadPoly_natDegree]; decide) ?_
  intro r hr
  rw [Polynomial.IsRoot.def, imagQuadPoly, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  nlinarith [sq_nonneg r]

abbrev ImagQuad (D : ℕ) : Type := AdjoinRoot (imagQuadPoly D)

instance imagQuadPoly_irreducible_fact (D : ℕ) [NeZero D] :
    Fact (Irreducible (imagQuadPoly D)) :=
  ⟨imagQuadPoly_irreducible (Nat.pos_of_ne_zero (NeZero.ne D))⟩

instance imagQuadNumberField (D : ℕ) [NeZero D] : NumberField (ImagQuad D) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (ImagQuad D)).injective
  to_finiteDimensional := (AdjoinRoot.powerBasis (imagQuadPoly_monic D).ne_zero).finite

lemma imagQuad_finrank (D : ℕ) [NeZero D] : Module.finrank ℚ (ImagQuad D) = 2 := by
  let pb := AdjoinRoot.powerBasis (imagQuadPoly_monic D).ne_zero
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, imagQuadPoly_natDegree]

def omega0 (D : ℕ) : ImagQuad D := AdjoinRoot.root (imagQuadPoly D)

lemma omega0_sq (D : ℕ) : omega0 D ^ 2 = -((D : ℚ) : ImagQuad D) := by
  have h := AdjoinRoot.eval₂_root (imagQuadPoly D)
  change Polynomial.eval₂ (AdjoinRoot.of (imagQuadPoly D)) (omega0 D) (X ^ 2 + C (D : ℚ)) = 0 at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  change omega0 D ^ 2 + ((D : ℚ) : ImagQuad D) = 0 at h
  exact eq_neg_of_add_eq_zero_left h

lemma omega0_isIntegral (D : ℕ) [NeZero D] : IsIntegral ℤ (omega0 D) := by
  refine ⟨X ^ 2 + C (D : ℤ), ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add ?_
    calc (C (D : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
      _ < (2 : WithBot ℕ) := by decide
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [omega0_sq]
    simp

def omega (D : ℕ) [NeZero D] : 𝓞 (ImagQuad D) := ⟨omega0 D, omega0_isIntegral D⟩

lemma omega_sq (D : ℕ) [NeZero D] : omega D ^ 2 = -(D : 𝓞 (ImagQuad D)) := by
  apply Subtype.ext
  change omega0 D ^ 2 = -((D : ℕ) : ImagQuad D)
  rw [omega0_sq]
  simp

def imagQuadConjHom (D : ℕ) : ImagQuad D →+* ImagQuad D :=
  AdjoinRoot.lift (algebraMap ℚ (ImagQuad D)) (-omega0 D) (by
    change Polynomial.eval₂ (algebraMap ℚ (ImagQuad D)) (-omega0 D) (X ^ 2 + C (D : ℚ)) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      neg_sq, omega0_sq]
    exact neg_add_cancel _)

lemma imagQuadConjHom_omega0 (D : ℕ) : imagQuadConjHom D (omega0 D) = -omega0 D :=
  AdjoinRoot.lift_root _

lemma imagQuadConjHom_invol (D : ℕ) (x : ImagQuad D) :
    imagQuadConjHom D (imagQuadConjHom D x) = x := by
  have h : (imagQuadConjHom D).comp (imagQuadConjHom D) = RingHom.id (ImagQuad D) := by
    apply AdjoinRoot.ringHom_ext
    · ext q; simp [imagQuadConjHom]
    · change imagQuadConjHom D (imagQuadConjHom D (omega0 D)) = omega0 D
      rw [imagQuadConjHom_omega0, map_neg, imagQuadConjHom_omega0, neg_neg]
  exact congrArg (fun f => f x) h

def imagQuadConj (D : ℕ) : ImagQuad D ≃+* ImagQuad D where
  toFun := imagQuadConjHom D
  invFun := imagQuadConjHom D
  left_inv := imagQuadConjHom_invol D
  right_inv := imagQuadConjHom_invol D
  map_mul' := (imagQuadConjHom D).map_mul
  map_add' := (imagQuadConjHom D).map_add

def imagQuadIntConj (D : ℕ) [NeZero D] : 𝓞 (ImagQuad D) ≃+* 𝓞 (ImagQuad D) where
  toFun x := ⟨imagQuadConj D x.1, x.2.map (imagQuadConjHom D).toIntAlgHom⟩
  invFun x := ⟨imagQuadConj D x.1, x.2.map (imagQuadConjHom D).toIntAlgHom⟩
  left_inv x := Subtype.ext (imagQuadConjHom_invol D x.1)
  right_inv x := Subtype.ext (imagQuadConjHom_invol D x.1)
  map_mul' x y := Subtype.ext (map_mul (imagQuadConj D) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (imagQuadConj D) x.1 y.1)

lemma imagQuadIntConj_omega (D : ℕ) [NeZero D] : imagQuadIntConj D (omega D) = -omega D := by
  apply Subtype.ext
  exact imagQuadConjHom_omega0 D

def imagQuadToComplex (D : ℕ) : ImagQuad D →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (Complex.I * (Real.sqrt D : ℂ)) (by
    change Polynomial.eval₂ (algebraMap ℚ ℂ) (Complex.I * (Real.sqrt D : ℂ)) (X ^ 2 + C (D : ℚ)) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    simp)

lemma imagQuadToComplex_omega0 (D : ℕ) :
    imagQuadToComplex D (omega0 D) = Complex.I * (Real.sqrt D : ℂ) :=
  AdjoinRoot.lift_root _

def imagQuadPlace (D : ℕ) [NeZero D] : NumberField.InfinitePlace (ImagQuad D) :=
  NumberField.InfinitePlace.mk (imagQuadToComplex D)

lemma imagQuadPlace_unique (D : ℕ) [NeZero D]
    (v : NumberField.InfinitePlace (ImagQuad D)) : v = imagQuadPlace D := by
  let ψ : ImagQuad D →+* ℂ := v.embedding
  have hsq : ψ (omega0 D) ^ 2 = (Complex.I * (Real.sqrt D : ℂ)) ^ 2 := by
    rw [← map_pow, omega0_sq, map_neg, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg D)]
    simp
  have hcases : ψ (omega0 D) = Complex.I * (Real.sqrt D : ℂ) ∨
      ψ (omega0 D) = -(Complex.I * (Real.sqrt D : ℂ)) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hv : v = NumberField.InfinitePlace.mk ψ := (NumberField.InfinitePlace.mk_embedding v).symm
  rw [hv, imagQuadPlace, NumberField.InfinitePlace.mk_eq_iff]
  rcases hcases with hpos | hneg
  · left
    apply AdjoinRoot.ringHom_ext
    · ext q; simp [ψ, imagQuadToComplex]
    · change ψ (omega0 D) = imagQuadToComplex D (omega0 D)
      rw [imagQuadToComplex_omega0, hpos]
  · right
    apply AdjoinRoot.ringHom_ext
    · ext q; simp [ψ, imagQuadToComplex]
    · change starRingEnd ℂ (ψ (omega0 D)) = imagQuadToComplex D (omega0 D)
      rw [imagQuadToComplex_omega0, hneg, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring

lemma imagQuadPlace_emb_omega (D : ℕ) [NeZero D] :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      emb (omega D) (imagQuadPlace D) = Complex.I * ((ε * Real.sqrt D : ℝ) : ℂ) := by
  have hsq : (emb (omega D) (imagQuadPlace D)) ^ 2 = (Complex.I * (Real.sqrt D : ℂ)) ^ 2 := by
    change ((imagQuadPlace D).embedding (omega0 D)) ^ 2 = _
    rw [← map_pow, omega0_sq, map_neg, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg D)]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
  · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination hneg⟩

lemma imagQuad_decomp_rat (D : ℕ) [NeZero D] :
    ∀ x : ImagQuad D, ∃ α β : ℚ, x = (α : ImagQuad D) + (β : ImagQuad D) * omega0 D := by
  intro x
  let pb := AdjoinRoot.powerBasis (imagQuadPoly_monic D).ne_zero
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, imagQuadPoly_natDegree]
  let c := pb.basis.repr x
  have hx := pb.basis.sum_repr x
  have h0 : (⟨0, by omega⟩ : Fin pb.dim).val = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin pb.dim).val = 1 := rfl
  refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
  rw [← hx]
  have huniv : (univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [mem_univ, mem_insert, mem_singleton, true_iff, Fin.ext_iff]
    omega
  rw [huniv, sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  simp only [PowerBasis.coe_basis, Algebra.smul_def, pow_zero, pow_one, mul_one]
  rfl

lemma imagQuad_twoD_mul_int (D : ℕ) [NeZero D] :
    ∀ w : 𝓞 (ImagQuad D), ∃ u v : ℤ,
      ((2 * D : ℕ) : 𝓞 (ImagQuad D)) * w =
        (u : 𝓞 (ImagQuad D)) + (v : 𝓞 (ImagQuad D)) * omega D := by
  intro w
  obtain ⟨α, β, hαβ⟩ := imagQuad_decomp_rat D w.1
  have hconj : imagQuadConj D w.1 = (α : ImagQuad D) - (β : ImagQuad D) * omega0 D := by
    rw [hαβ, map_add, map_mul]
    have hα : imagQuadConj D (α : ImagQuad D) = (α : ImagQuad D) := by
      change imagQuadConjHom D (algebraMap ℚ (ImagQuad D) α) = _
      simp [imagQuadConjHom]
    have hβ : imagQuadConj D (β : ImagQuad D) = (β : ImagQuad D) := by
      change imagQuadConjHom D (algebraMap ℚ (ImagQuad D) β) = _
      simp [imagQuadConjHom]
    rw [hα, hβ, show imagQuadConj D (omega0 D) = -omega0 D from imagQuadConjHom_omega0 D]
    ring
  have hint_conj : IsIntegral ℤ (imagQuadConj D w.1) := w.2.map (imagQuadConjHom D).toIntAlgHom
  have htr : IsIntegral ℤ (algebraMap ℚ (ImagQuad D) (2 * α)) := by
    have heq : algebraMap ℚ (ImagQuad D) (2 * α) = w.1 + imagQuadConj D w.1 := by
      change ((2 * α : ℚ) : ImagQuad D) = w.1 + imagQuadConj D w.1
      rw [hconj, hαβ]; push_cast; ring
    rw [heq]
    exact w.2.add hint_conj
  have htr_q : IsIntegral ℤ (2 * α) := isIntegral_algebraMap_iff.mp htr
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_q
  have him : IsIntegral ℤ (algebraMap ℚ (ImagQuad D) (-(2 * (D : ℚ) * β))) := by
    have heq : algebraMap ℚ (ImagQuad D) (-(2 * (D : ℚ) * β)) =
        (w.1 - imagQuadConj D w.1) * omega0 D := by
      change ((-(2 * (D : ℚ) * β) : ℚ) : ImagQuad D) = (w.1 - imagQuadConj D w.1) * omega0 D
      rw [hconj, hαβ]
      have hsq : omega0 D ^ 2 = -(D : ImagQuad D) := by rw [omega0_sq]; simp
      push_cast
      linear_combination -2 * (β : ImagQuad D) * hsq
    rw [heq]
    exact (w.2.sub hint_conj).mul (omega0_isIntegral D)
  have him_q : IsIntegral ℤ (-(2 * (D : ℚ) * β)) := isIntegral_algebraMap_iff.mp him
  obtain ⟨k', hk'⟩ := IsIntegrallyClosed.isIntegral_iff.mp him_q
  refine ⟨(D : ℤ) * n, -k', ?_⟩
  apply Subtype.ext
  change (((2 * D : ℕ) : ℚ) : ImagQuad D) * w.1 =
    (((D : ℤ) * n : ℤ) : ImagQuad D) + ((-k' : ℤ) : ImagQuad D) * omega0 D
  rw [hαβ]
  have hn' : (n : ℚ) = 2 * α := hn
  have hk'' : ((-k' : ℤ) : ℚ) = 2 * (D : ℚ) * β := by
    have : (k' : ℚ) = -(2 * (D : ℚ) * β) := hk'
    push_cast; linarith
  have h1 : (((D : ℤ) * n : ℤ) : ImagQuad D) = (((2 * D : ℕ) : ℚ) : ImagQuad D) * (α : ImagQuad D) := by
    have hq : (((D : ℤ) * n : ℤ) : ℚ) = ((2 * D : ℕ) : ℚ) * α := by
      push_cast; rw [hn']; ring
    exact_mod_cast hq
  have h2 : ((-k' : ℤ) : ImagQuad D) = (((2 * D : ℕ) : ℚ) : ImagQuad D) * (β : ImagQuad D) := by
    have hq : ((-k' : ℤ) : ℚ) = ((2 * D : ℕ) : ℚ) * β := by
      rw [hk'']; push_cast; ring
    exact_mod_cast hq
  rw [h1, h2]
  ring

lemma imagQuad_nrm_linear (D : ℕ) [NeZero D] :
    ∀ u v : ℤ, nrm ((u : 𝓞 (ImagQuad D)) + (v : 𝓞 (ImagQuad D)) * omega D) =
      (u ^ 2 + (D : ℤ) * v ^ 2).natAbs := by
  intro u v
  let x : 𝓞 (ImagQuad D) := (u : 𝓞 (ImagQuad D)) + (v : 𝓞 (ImagQuad D)) * omega D
  have hnorm_rat : Algebra.norm ℚ (x : ImagQuad D) = ((u ^ 2 + (D : ℤ) * v ^ 2 : ℤ) : ℚ) := by
    let pb := AdjoinRoot.powerBasis (imagQuadPoly_monic D).ne_zero
    have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, imagQuadPoly_natDegree]
    let e : Fin 2 ≃ Fin pb.dim := finCongr hdim.symm
    let B := pb.basis.reindex e.symm
    have hB0 : B 0 = 1 := by simp [B, e, PowerBasis.coe_basis, pow_zero]
    have hB1 : B 1 = omega0 D := by simp [B, e, PowerBasis.coe_basis, pb, pow_one, omega0]
    have hnorm_det : Algebra.norm ℚ (x : ImagQuad D) = (Algebra.leftMulMatrix B (x : ImagQuad D)).det := by
      convert Algebra.norm_eq_matrix_det B (x : ImagQuad D)
      exact Subsingleton.elim _ _
    rw [hnorm_det, Matrix.det_fin_two]
    have hmul0 : (x : ImagQuad D) * B 0 = (u : ℚ) • B 0 + (v : ℚ) • B 1 := by
      rw [hB0, hB1, mul_one, Algebra.smul_def, Algebra.smul_def, mul_one]
      change ((u : ImagQuad D) + (v : ImagQuad D) * omega0 D) = _
      simp
    have hmul1 : (x : ImagQuad D) * B 1 = (-(D : ℚ) * v) • B 0 + (u : ℚ) • B 1 := by
      rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
      change ((u : ImagQuad D) + (v : ImagQuad D) * omega0 D) * omega0 D = _
      rw [add_mul, mul_assoc, ← sq, omega0_sq]
      simp only [map_neg, map_mul, map_natCast, map_intCast]
      ring
    have hrep0 : B.repr ((x : ImagQuad D) * B 0) 0 = (u : ℚ) ∧
        B.repr ((x : ImagQuad D) * B 0) 1 = (v : ℚ) := by
      rw [hmul0, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
      simp
    have hrep1 : B.repr ((x : ImagQuad D) * B 1) 0 = -(D : ℚ) * v ∧
        B.repr ((x : ImagQuad D) * B 1) 1 = (u : ℚ) := by
      rw [hmul1, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
      simp
    simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change (B.repr ((x : ImagQuad D) * B 0) 0) * (B.repr ((x : ImagQuad D) * B 1) 1) -
      (B.repr ((x : ImagQuad D) * B 1) 0) * (B.repr ((x : ImagQuad D) * B 0) 1) = _
    rw [hrep0.1, hrep0.2, hrep1.1, hrep1.2]
    push_cast
    ring
  have hnorm_int : (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ (x : ImagQuad D) :=
    Algebra.coe_norm_int x
  have hnorm_eq : Algebra.norm ℤ x = u ^ 2 + (D : ℤ) * v ^ 2 := by
    exact_mod_cast hnorm_int.trans hnorm_rat
  rw [nrm, hnorm_eq]

lemma imagQuad_norm_emb_sq (D : ℕ) [NeZero D] :
    ∀ x : 𝓞 (ImagQuad D), ‖emb x (imagQuadPlace D)‖ ^ 2 = (nrm x : ℝ) := by
  intro x
  obtain ⟨u, v, huv⟩ := imagQuad_twoD_mul_int D x
  obtain ⟨ε, hε, hω⟩ := imagQuadPlace_emb_omega D
  have h2D_pos : (0 : ℝ) < (2 * D : ℕ) :=
    Nat.cast_pos.mpr (by have := Nat.pos_of_ne_zero (NeZero.ne D); omega)
  have h2D_sq : ((2 * D : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  have hnrm_mul : nrm (((2 * D : ℕ) : 𝓞 (ImagQuad D)) * x) = (2 * D) ^ 2 * nrm x := by
    rw [nrm_mul, nrm_natCast, deg_eq, imagQuad_finrank D]
  have hnrm_uv : nrm (((2 * D : ℕ) : 𝓞 (ImagQuad D)) * x) = (u ^ 2 + (D : ℤ) * v ^ 2).natAbs := by
    rw [huv]; exact imagQuad_nrm_linear D u v
  have hemb_uv : ‖emb (((2 * D : ℕ) : 𝓞 (ImagQuad D)) * x) (imagQuadPlace D)‖ ^ 2 =
      (u : ℝ) ^ 2 + (D : ℝ) * (v : ℝ) ^ 2 := by
    rw [huv, emb_add, emb_mul, Pi.add_apply, Pi.mul_apply, hω]
    have hu : emb (u : 𝓞 (ImagQuad D)) (imagQuadPlace D) = (u : ℂ) := by simp [emb]
    have hv : emb (v : 𝓞 (ImagQuad D)) (imagQuadPlace D) = (v : ℂ) := by simp [emb]
    rw [hu, hv, Complex.sq_norm, Complex.normSq_apply]
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    simp only [add_re, add_im, intCast_re, intCast_im, mul_re, mul_im, I_re, I_im, ofReal_re,
      ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
    calc
      (u : ℝ) * (u : ℝ) + (v : ℝ) * (ε * Real.sqrt D) * ((v : ℝ) * (ε * Real.sqrt D))
          = (u : ℝ) ^ 2 + ε ^ 2 * Real.sqrt D ^ 2 * (v : ℝ) ^ 2 := by ring
      _ = (u : ℝ) ^ 2 + (D : ℝ) * (v : ℝ) ^ 2 := by rw [hε2, Real.sq_sqrt (Nat.cast_nonneg D)]; ring
  have hemb_mul : ‖emb (((2 * D : ℕ) : 𝓞 (ImagQuad D)) * x) (imagQuadPlace D)‖ ^ 2 =
      ((2 * D : ℕ) : ℝ) ^ 2 * ‖emb x (imagQuadPlace D)‖ ^ 2 := by
    rw [emb_mul, Pi.mul_apply, norm_mul, mul_pow]
    have h2 : ‖emb ((2 * D : ℕ) : 𝓞 (ImagQuad D)) (imagQuadPlace D)‖ = ((2 * D : ℕ) : ℝ) := by
      have h2e : emb ((2 * D : ℕ) : 𝓞 (ImagQuad D)) (imagQuadPlace D) = ((2 * D : ℕ) : ℂ) := by
        unfold emb; simp only [map_natCast]
      rw [h2e, Complex.norm_natCast]
    rw [h2]
  have hnonneg : (0 : ℤ) ≤ u ^ 2 + (D : ℤ) * v ^ 2 := by positivity
  have hcast : (((u ^ 2 + (D : ℤ) * v ^ 2).natAbs : ℕ) : ℝ) = (u : ℝ) ^ 2 + (D : ℝ) * (v : ℝ) ^ 2 := by
    have h1 : (((u ^ 2 + (D : ℤ) * v ^ 2).natAbs : ℕ) : ℝ) =
        (((u ^ 2 + (D : ℤ) * v ^ 2).natAbs : ℤ) : ℝ) := by simp
    rw [h1, Int.natAbs_of_nonneg hnonneg]
    push_cast; rfl
  have hcomb : ((2 * D : ℕ) : ℝ) ^ 2 * ‖emb x (imagQuadPlace D)‖ ^ 2 =
      ((2 * D : ℕ) : ℝ) ^ 2 * (nrm x : ℝ) := by
    rw [← hemb_mul, hemb_uv, ← hcast, ← hnrm_uv, hnrm_mul, Nat.cast_mul, Nat.cast_pow]
  exact mul_left_cancel₀ h2D_sq hcomb

lemma imagQuad_elemBall_finite (D : ℕ) [NeZero D] (M : ℕ) :
    {w : 𝓞 (ImagQuad D) | nrm w ≤ M}.Finite := by
  let R : ℤ := (2 * D * (M + 1) : ℕ)
  let box : Finset (ℤ × ℤ) := Icc (-R) R ×ˢ Icc (-R) R
  let g : 𝓞 (ImagQuad D) → ℤ × ℤ := fun w =>
    let h := imagQuad_twoD_mul_int D w
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hg_eq (w : 𝓞 (ImagQuad D)) :
      ((2 * D : ℕ) : 𝓞 (ImagQuad D)) * w =
        ((g w).1 : 𝓞 (ImagQuad D)) + ((g w).2 : 𝓞 (ImagQuad D)) * omega D :=
    Classical.choose_spec (Classical.choose_spec (imagQuad_twoD_mul_int D w))
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ heq
    have h1 := hg_eq w₁
    have h2 := hg_eq w₂
    rw [heq] at h1
    have h2D0 : ((2 * D : ℕ) : 𝓞 (ImagQuad D)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := Nat.pos_of_ne_zero (NeZero.ne D); omega)
    exact mul_left_cancel₀ h2D0 (h1.trans h2.symm)
  refine Set.Finite.of_finite_image (f := g) ?_ (hg_inj.injOn)
  refine box.finite_toSet.subset ?_
  rintro _ ⟨w, hw, rfl⟩
  have hnrm : nrm (((2 * D : ℕ) : 𝓞 (ImagQuad D)) * w) ≤ (2 * D) ^ 2 * M := by
    rw [nrm_mul, nrm_natCast, deg_eq, imagQuad_finrank D]
    exact Nat.mul_le_mul_left _ hw
  rw [hg_eq w, imagQuad_nrm_linear D] at hnrm
  have hnonneg : (0 : ℤ) ≤ (g w).1 ^ 2 + (D : ℤ) * (g w).2 ^ 2 := by positivity
  have hint : (g w).1 ^ 2 + (D : ℤ) * (g w).2 ^ 2 ≤ ((2 * D) ^ 2 * M : ℕ) := by
    have := Int.natAbs_of_nonneg hnonneg
    omega
  have hR2 : (((2 * D) ^ 2 * M : ℕ) : ℤ) ≤ R ^ 2 := by
    dsimp [R]
    nlinarith [sq_nonneg (2 * (D : ℤ))]
  have h1sq : (g w).1 ^ 2 ≤ R ^ 2 := by
    have : (0 : ℤ) ≤ (D : ℤ) * (g w).2 ^ 2 := by positivity
    linarith
  have h2sq : (g w).2 ^ 2 ≤ R ^ 2 := by
    have hD1 : (1 : ℤ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    nlinarith [sq_nonneg (g w).1, sq_nonneg (g w).2]
  have hRnn : (0 : ℤ) ≤ R := by dsimp [R]; positivity
  have habs1 : |(g w).1| ≤ R := by nlinarith [sq_abs (g w).1, abs_nonneg (g w).1]
  have habs2 : |(g w).2| ≤ R := by nlinarith [sq_abs (g w).2, abs_nonneg (g w).2]
  exact mem_coe.mpr (mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp habs1), mem_Icc.mpr (abs_le.mp habs2)⟩)

lemma imagQuad_units_finite (D : ℕ) [NeZero D] :
    Finite (𝓞 (ImagQuad D))ˣ := by
  have hfin := imagQuad_elemBall_finite D 1
  have hsub : Set.range (fun u : (𝓞 (ImagQuad D))ˣ => (u : 𝓞 (ImagQuad D))) ⊆
      {w : 𝓞 (ImagQuad D) | nrm w ≤ 1} := by
    rintro _ ⟨u, rfl⟩
    show nrm (u : 𝓞 (ImagQuad D)) ≤ 1
    rw [← absNorm_spanI, spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top]
  haveI : Finite (Set.range (fun u : (𝓞 (ImagQuad D))ˣ => (u : 𝓞 (ImagQuad D)))) :=
    (hfin.subset hsub).to_subtype
  exact Finite.of_injective_finite_range Units.val_injective

/-! ### Section 2: Angular modes on ImagQuad D -/

def imagQuadMode (D : ℕ) [NeZero D] (m : ℤ) :
    Arch (ImagQuad D) → ℂ :=
  fun y => (y (imagQuadPlace D) / (‖y (imagQuadPlace D)‖ : ℂ)) ^ m

private lemma unit_zpow_sub_le {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (m : ℤ) :
    ‖a ^ m - b ^ m‖ ≤ |(m : ℝ)| * ‖a - b‖ := by
  have hnat (k : ℕ) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * ‖x - y‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdecomp : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, hx, one_pow, mul_one, hy, one_mul]
      push_cast
      linarith
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    exact hnat k a b ha hb
  | negSucc k =>
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
    have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
    have ha' : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
    have hb' : ‖b⁻¹‖ = 1 := by rw [norm_inv, hb, inv_one]
    have hsub : ‖a⁻¹ - b⁻¹‖ = ‖a - b‖ := by
      have : a⁻¹ - b⁻¹ = -(a - b) / (a * b) := by field_simp; ring
      rw [this, norm_div, norm_neg, norm_mul, ha, hb, mul_one, div_one]
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    refine (hnat (k + 1) a⁻¹ b⁻¹ ha' hb').trans_eq ?_
    rw [hsub, Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]

private lemma phase_lip_aux {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) (hw : r ≤ ‖w‖) :
    ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ ≤ 2 * ‖z - w‖ / r := by
  have hzn := hr.trans_le hz
  have hwn := hr.trans_le hw
  have hwn0 : w ≠ 0 := norm_pos_iff.mp hwn
  have he : (‖z‖ : ℂ) * (z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)) =
      (z - w) + ((‖w‖ - ‖z‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) := by
    rw [Complex.ofReal_sub, sub_mul, mul_sub,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hzn.ne'),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hwn.ne')]
    ring
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
  have h1 : ‖z‖ * ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ =
      ‖(‖z‖ : ℂ) * (z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ))‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hzn.le]
  rw [h1, he]
  refine (norm_add_le _ _).trans ?_
  have hwunit : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hwn.ne']
  rw [norm_mul, hwunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm ‖w‖, two_mul]
  exact add_le_add le_rfl (abs_norm_sub_norm_le z w)

lemma imagQuadMode_good (D : ℕ) [NeZero D] (m : ℤ) :
    GoodMode (imagQuadMode D m) (1 + 2 * |(m : ℝ)|) := by
  refine {
    one_le := le_add_of_nonneg_right (by positivity)
    norm := fun x hx => by
      have h0 : x (imagQuadPlace D) ≠ 0 := hx _
      rw [imagQuadMode, norm_zpow, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0), one_zpow]
    mul := fun {x y} _ _ => by
      simp only [imagQuadMode, Pi.mul_apply, norm_mul, Complex.ofReal_mul]
      rw [← div_mul_div_comm, mul_zpow]
    scale := fun x _ r hr => by
      simp only [imagQuadMode, Pi.smul_apply, Complex.real_smul, norm_mul,
        Complex.norm_of_nonneg hr.le, Complex.ofReal_mul]
      rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    lip := fun x y r hr hx hy => by
      have hxv : r ≤ ‖x (imagQuadPlace D)‖ := hx (imagQuadPlace D)
      have hyv : r ≤ ‖y (imagQuadPlace D)‖ := hy (imagQuadPlace D)
      have hx0 : ‖x (imagQuadPlace D)‖ ≠ 0 := (hr.trans_le hxv).ne'
      have hy0 : ‖y (imagQuadPlace D)‖ ≠ 0 := (hr.trans_le hyv).ne'
      have ha : ‖x (imagQuadPlace D) / (‖x (imagQuadPlace D)‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hx0]
      have hb : ‖y (imagQuadPlace D) / (‖y (imagQuadPlace D)‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hy0]
      refine (unit_zpow_sub_le ha hb m).trans ?_
      have hpl := phase_lip_aux hr hxv hyv
      have hdist : ‖x (imagQuadPlace D) - y (imagQuadPlace D)‖ ≤ ‖x - y‖ :=
        norm_le_pi_norm (x - y) (imagQuadPlace D)
      calc
        |(m : ℝ)| * ‖x (imagQuadPlace D) / (‖x (imagQuadPlace D)‖ : ℂ) -
            y (imagQuadPlace D) / (‖y (imagQuadPlace D)‖ : ℂ)‖
            ≤ |(m : ℝ)| * (2 * ‖x - y‖ / r) :=
          mul_le_mul_of_nonneg_left (hpl.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdist (by norm_num)) hr.le)) (abs_nonneg _)
        _ = (2 * |(m : ℝ)|) * ‖x - y‖ / r := by ring
        _ ≤ (1 + 2 * |(m : ℝ)|) * ‖x - y‖ / r := by gcongr; linarith
  }

lemma imagQuadMode_sq_ne_one (D : ℕ) [NeZero D] {m : ℤ} (hm : m ≠ 0) :
    ∃ a : 𝓞 (ImagQuad D), a ≠ 0 ∧ (imagQuadMode D m (emb a)) ^ 2 ≠ 1 := by
  obtain ⟨ε, hε, hω⟩ := imagQuadPlace_emb_omega D
  let k : ℕ := 2 * m.natAbs * D + 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let a : 𝓞 (ImagQuad D) := (k : 𝓞 (ImagQuad D)) + omega D
  have ha_emb : emb a (imagQuadPlace D) = (k : ℂ) + Complex.I * ((ε * Real.sqrt D : ℝ) : ℂ) := by
    rw [emb_add, Pi.add_apply, hω]; simp [a, emb]
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, emb_zero, Pi.zero_apply] at ha_emb
    have hre := congrArg Complex.re ha_emb
    simp at hre
    linarith
  refine ⟨a, ha0, ?_⟩
  let t : ℝ := Real.sqrt D / k
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D)))) hk_pos
  let θ : ℝ := Real.arctan t
  have hθ_pos : 0 < θ := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono ht_pos
  have hθ_le : θ ≤ t := by
    have h := Real.arctan_le_self ht_pos.le
    exact h
  have hnorm_a : ‖emb a (imagQuadPlace D)‖ = Real.sqrt ((k : ℝ) ^ 2 + D) := by
    have hsq := imagQuad_norm_emb_sq D a
    have hn : nrm a = k ^ 2 + D := by
      have := imagQuad_nrm_linear D k 1
      simp only [Int.cast_natCast, Int.cast_one, one_mul] at this
      have h1 : ((k : ℤ) ^ 2 + (D : ℤ) * 1 ^ 2).natAbs = k ^ 2 + D := by
        have : (k : ℤ) ^ 2 + (D : ℤ) * 1 ^ 2 = ((k ^ 2 + D : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_natCast]
      rw [h1] at this
      exact this
    rw [hn, Nat.cast_add, Nat.cast_pow] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdir : emb a (imagQuadPlace D) / (‖emb a (imagQuadPlace D)‖ : ℂ) =
      Complex.exp (Complex.I * ((ε * θ : ℝ) : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    -- Use Complex.ext
    apply Complex.ext
    · rw [hnorm_a, ha_emb]
      have hcos : Real.cos (ε * θ) = (k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 + D) := by
        have hce : Real.cos (ε * θ) = Real.cos θ := by
          rcases hε with rfl | rfl
          · simp
          · simp [Real.cos_neg]
        rw [hce, Real.cos_arctan]
        have h1 : 1 + t ^ 2 = ((k : ℝ) ^ 2 + D) / (k : ℝ) ^ 2 := by
          unfold t; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]; field_simp
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hk_pos.le, one_div_div]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos]
      simp [Complex.div_ofReal_re]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_im]
    · rw [hnorm_a, ha_emb]
      have hsin : Real.sin (ε * θ) = ε * Real.sqrt D / Real.sqrt ((k : ℝ) ^ 2 + D) := by
        have hse : Real.sin (ε * θ) = ε * Real.sin θ := by
          rcases hε with rfl | rfl
          · simp
          · simp [Real.sin_neg]
        rw [hse, Real.sin_arctan]
        have h1 : 1 + t ^ 2 = ((k : ℝ) ^ 2 + D) / (k : ℝ) ^ 2 := by
          unfold t; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]; field_simp
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hk_pos.le]
        unfold t
        field_simp
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]
      simp [Complex.div_ofReal_im]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_im]
  rw [imagQuadMode, hdir, ← zpow_natCast (_ ^ m) 2, ← zpow_mul, ← Complex.exp_int_mul]
  have harg : ((m * (2 : ℕ) : ℤ) : ℂ) * (Complex.I * ((ε * θ : ℝ) : ℂ)) =
      Complex.I * (((2 * (m : ℝ) * ε * θ : ℝ) : ℂ)) := by push_cast; ring
  rw [harg]
  intro heq
  have him := congrArg Complex.im heq
  rw [mul_comm Complex.I, Complex.exp_mul_I] at him
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, Complex.sin_ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
    Complex.one_im] at him
  have habs_lt : |2 * (m : ℝ) * ε * θ| < Real.pi := by
    have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsqrt_le : Real.sqrt D ≤ (D : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg D, ?_⟩
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
      nlinarith
    have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
    have h1 : 2 * |(m : ℝ)| * θ < 1 := by
      have h2 : 2 * |(m : ℝ)| * t < 1 := by
        unfold t
        rw [mul_div_assoc', div_lt_one hk_pos]
        have hmcast : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [hmcast]
        have hkdef : (k : ℝ) = 2 * (m.natAbs : ℝ) * (D : ℝ) + 1 := by unfold k; push_cast; ring
        rw [hkdef]
        nlinarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * (m.natAbs : ℝ))]
      exact (mul_le_mul_of_nonneg_left hθ_le (by positivity)).trans_lt h2
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hεabs, mul_one,
      abs_of_pos hθ_pos]
    linarith
  have hne0 : 2 * (m : ℝ) * ε * θ ≠ 0 := by
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    positivity
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · have hsin_neg : Real.sin (-(2 * (m : ℝ) * ε * θ)) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp habs_lt).1])
    rw [Real.sin_neg] at hsin_neg
    linarith
  · have hsin_pos : Real.sin (2 * (m : ℝ) * ε * θ) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp habs_lt).2
    linarith

/-! ### Section 3: Primitive reduced form A and ideal J_A -/

def formEmbed {a b : ℕ} [NeZero (a * b)] (_ha : 0 < a) (_hb : 0 < b) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (z : ℤ × ℤ) :
    𝓞 (ImagQuad (a * b)) :=
  (A 0 0 : 𝓞 (ImagQuad (a * b))) * (z.1 : 𝓞 (ImagQuad (a * b))) +
    ((A 0 1 : 𝓞 (ImagQuad (a * b))) + omega (a * b)) * (z.2 : 𝓞 (ImagQuad (a * b)))

def formIdeal {a b : ℕ} [NeZero (a * b)] (_ha : 0 < a) (_hb : 0 < b) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Ideal (𝓞 (ImagQuad (a * b))) :=
  Ideal.span {(A 0 0 : 𝓞 (ImagQuad (a * b))), (A 0 1 : 𝓞 (ImagQuad (a * b))) + omega (a * b)}

lemma formEmbed_mem_formIdeal {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (z : ℤ × ℤ) :
    formEmbed ha hb A z ∈ formIdeal ha hb A := by
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

lemma formEmbed_add {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (z w : ℤ × ℤ) :
    formEmbed ha hb A (z.1 + w.1, z.2 + w.2) = formEmbed ha hb A z + formEmbed ha hb A w := by
  simp only [formEmbed, Int.cast_add]; ring

lemma formEmbed_smul {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (c : ℤ) (z : ℤ × ℤ) :
    formEmbed ha hb A (c * z.1, c * z.2) = (c : 𝓞 (ImagQuad (a * b))) * formEmbed ha hb A z := by
  simp only [formEmbed, Int.cast_mul]; ring

lemma formEmbed_injective {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A) :
    Function.Injective (formEmbed ha hb A) := by
  intro z w heq
  obtain ⟨ε, hε, hω⟩ := imagQuadPlace_emb_omega (a * b)
  have hemb := congrArg (fun x => emb x (imagQuadPlace (a * b))) heq
  simp only [formEmbed, emb_add, emb_mul, Pi.add_apply, Pi.mul_apply, hω] at hemb
  have hcast (n : ℤ) : emb (n : 𝓞 (ImagQuad (a * b))) (imagQuadPlace (a * b)) = (n : ℂ) := by
    simp [emb]
  simp only [hcast] at hemb
  have him := congrArg Complex.im hemb
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, mul_zero, add_zero, zero_add,
    I_re, I_im, ofReal_re, ofReal_im, one_mul] at him
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hsqrt0 : Real.sqrt (a * b : ℕ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos ha hb))).ne'
  have hz2 : (z.2 : ℝ) = (w.2 : ℝ) := by
    have h1 : ε * Real.sqrt (a * b : ℕ) * (z.2 : ℝ) = ε * Real.sqrt (a * b : ℕ) * (w.2 : ℝ) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero hε0 hsqrt0) h1
  have hz2' : z.2 = w.2 := by exact_mod_cast hz2
  have hre := congrArg Complex.re hemb
  simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, mul_zero, sub_zero, add_zero,
    I_re, I_im, ofReal_re, ofReal_im, one_mul] at hre
  rw [hz2] at hre
  have hp0 : (A 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA.pos.ne'
  have hz1 : (z.1 : ℝ) = (w.1 : ℝ) := mul_left_cancel₀ hp0 (by linarith)
  exact Prod.ext (by exact_mod_cast hz1) hz2'

lemma formIdeal_mul_conj {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    (hprim : Nat.gcd (A 0 0).natAbs (Nat.gcd (2 * (A 0 1).natAbs) (A 1 1).natAbs) = 1) :
    formIdeal ha hb A * (formIdeal ha hb A).map (imagQuadIntConj (a * b)).toRingHom =
      Ideal.span {(A 0 0 : 𝓞 (ImagQuad (a * b)))} := by
  let p : 𝓞 (ImagQuad (a * b)) := (A 0 0 : 𝓞 (ImagQuad (a * b)))
  let q : 𝓞 (ImagQuad (a * b)) := (A 0 1 : 𝓞 (ImagQuad (a * b)))
  let r : 𝓞 (ImagQuad (a * b)) := (A 1 1 : 𝓞 (ImagQuad (a * b)))
  have hdet : A 0 0 * A 1 1 - A 0 1 ^ 2 = (a * b : ℕ) := by
    have h10 : A 1 0 = A 0 1 := congrArg (fun N => N 0 1) hA.sym
    have hd := hA.det
    rw [Matrix.det_fin_two, h10] at hd
    push_cast; linear_combination hd
  have hprod_qq : (q + omega (a * b)) * (q - omega (a * b)) = p * r := by
    have h1 : (q + omega (a * b)) * (q - omega (a * b)) = q ^ 2 - omega (a * b) ^ 2 := by ring
    rw [h1, omega_sq (a * b), sub_neg_eq_add]
    have h2 : (A 0 1 : ℤ) ^ 2 + ((a * b : ℕ) : ℤ) = A 0 0 * A 1 1 := by linarith
    dsimp only [p, q, r]
    exact_mod_cast h2
  have hmap : (formIdeal ha hb A).map (imagQuadIntConj (a * b)).toRingHom = Ideal.span {p, q - omega (a * b)} := by
    rw [formIdeal, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; exact map_intCast _ _
      · right; rw [map_add, map_intCast, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          imagQuadIntConj_omega (a * b), sub_eq_add_neg]
    · rintro (rfl | rfl)
      · exact ⟨p, Or.inl rfl, map_intCast _ _⟩
      · exact ⟨q + omega (a * b), Or.inr rfl, by
          rw [map_add, map_intCast, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            imagQuadIntConj_omega (a * b), sub_eq_add_neg]⟩
  rw [hmap]
  apply le_antisymm
  · rw [formIdeal, Ideal.span_mul_span]
    rw [Ideal.span_le]
    rintro x ⟨u, hu, v, hv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact dvd_mul_right p p
    · exact dvd_mul_right p _
    · exact dvd_mul_left p _
    · change p ∣ (q + omega (a * b)) * (q - omega (a * b))
      rw [hprod_qq]; exact dvd_mul_right p r
  · rw [Ideal.span_singleton_le_iff_mem]
    have hp_mem : p * p ∈ formIdeal ha hb A * Ideal.span {p, q - omega (a * b)} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp [p])) (Ideal.subset_span (by simp))
    have hpr_mem : p * r ∈ formIdeal ha hb A * Ideal.span {p, q - omega (a * b)} := by
      rw [← hprod_qq]
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp [q])) (Ideal.subset_span (by simp))
    have hp2q_mem : p * (2 * q) ∈ formIdeal ha hb A * Ideal.span {p, q - omega (a * b)} := by
      have h1 : p * (q - omega (a * b)) ∈ formIdeal ha hb A * Ideal.span {p, q - omega (a * b)} :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp [p])) (Ideal.subset_span (by simp))
      have h2 : (q + omega (a * b)) * p ∈ formIdeal ha hb A * Ideal.span {p, q - omega (a * b)} :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp [q])) (Ideal.subset_span (by simp))
      have hsum : p * (q - omega (a * b)) + (q + omega (a * b)) * p = p * (2 * q) := by ring
      rw [← hsum]
      exact Ideal.add_mem _ h1 h2
    -- Use Bezout for gcd(|p|, gcd(2|q|, |r|)) = 1
    let g2 := Nat.gcd (2 * (A 0 1).natAbs) (A 1 1).natAbs
    have hbez1 : ((A 0 0).natAbs : ℤ) * Nat.gcdA (A 0 0).natAbs g2 +
        (g2 : ℤ) * Nat.gcdB (A 0 0).natAbs g2 = 1 := by
      have := Nat.gcd_eq_gcd_ab (A 0 0).natAbs g2
      rw [hprim] at this
      exact this.symm
    have hbez2 : ((2 * (A 0 1).natAbs : ℕ) : ℤ) * Nat.gcdA (2 * (A 0 1).natAbs) (A 1 1).natAbs +
        ((A 1 1).natAbs : ℤ) * Nat.gcdB (2 * (A 0 1).natAbs) (A 1 1).natAbs = (g2 : ℤ) :=
      (Nat.gcd_eq_gcd_ab (2 * (A 0 1).natAbs) (A 1 1).natAbs).symm
    obtain ⟨sp, hsp⟩ : ∃ s : ℤ, s * A 0 0 = ((A 0 0).natAbs : ℤ) :=
      ⟨1, by rw [one_mul, Int.natAbs_of_nonneg hA.pos.le]⟩
    obtain ⟨sq, hsq⟩ : ∃ s : ℤ, s * (2 * A 0 1) = ((2 * (A 0 1).natAbs : ℕ) : ℤ) := by
      rcases le_total 0 (A 0 1) with h | h
      · exact ⟨1, by push_cast; rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, by push_cast; rw [abs_of_nonpos h]; ring⟩
    obtain ⟨sr, hsr⟩ : ∃ s : ℤ, s * A 1 1 = ((A 1 1).natAbs : ℤ) :=
      ⟨1, by rw [one_mul, Int.natAbs_of_nonneg (hA.pos.le.trans hA.le_diag)]⟩
    let c1 : ℤ := sp * Nat.gcdA (A 0 0).natAbs g2
    let c2 : ℤ := sq * Nat.gcdA (2 * (A 0 1).natAbs) (A 1 1).natAbs * Nat.gcdB (A 0 0).natAbs g2
    let c3 : ℤ := sr * Nat.gcdB (2 * (A 0 1).natAbs) (A 1 1).natAbs * Nat.gcdB (A 0 0).natAbs g2
    have hlin : c1 * A 0 0 + c2 * (2 * A 0 1) + c3 * A 1 1 = 1 := by
      dsimp only [c1, c2, c3]
      linear_combination hbez1 + Nat.gcdB (A 0 0).natAbs g2 * hbez2 +
        Nat.gcdA (A 0 0).natAbs g2 * hsp +
        Nat.gcdA (2 * (A 0 1).natAbs) (A 1 1).natAbs * Nat.gcdB (A 0 0).natAbs g2 * hsq +
        Nat.gcdB (2 * (A 0 1).natAbs) (A 1 1).natAbs * Nat.gcdB (A 0 0).natAbs g2 * hsr
    have hcomb : p = (c1 : 𝓞 (ImagQuad (a * b))) * (p * p) +
        (c2 : 𝓞 (ImagQuad (a * b))) * (p * (2 * q)) +
        (c3 : 𝓞 (ImagQuad (a * b))) * (p * r) := by
      have hcast : ((c1 * A 0 0 + c2 * (2 * A 0 1) + c3 * A 1 1 : ℤ) : 𝓞 (ImagQuad (a * b))) = 1 := by
        rw [hlin, Int.cast_one]
      calc p = p * 1 := (mul_one p).symm
        _ = p * ((c1 : 𝓞 (ImagQuad (a * b))) * p + (c2 : 𝓞 (ImagQuad (a * b))) * (2 * q) +
              (c3 : 𝓞 (ImagQuad (a * b))) * r) := by
            rw [← hcast]; push_cast; rfl
        _ = _ := by ring
    have hmem : (c1 : 𝓞 (ImagQuad (a * b))) * (p * p) +
        (c2 : 𝓞 (ImagQuad (a * b))) * (p * (2 * q)) +
        (c3 : 𝓞 (ImagQuad (a * b))) * (p * r) ∈
        formIdeal ha hb A * Ideal.span {p, q - omega (a * b)} :=
      Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp_mem)
        (Ideal.mul_mem_left _ _ hp2q_mem)) (Ideal.mul_mem_left _ _ hpr_mem)
    exact Eq.mp (congrArg (· ∈ formIdeal ha hb A * Ideal.span {p, q - omega (a * b)}) hcomb.symm) hmem

lemma formIdeal_absNorm {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    (hprim : Nat.gcd (A 0 0).natAbs (Nat.gcd (2 * (A 0 1).natAbs) (A 1 1).natAbs) = 1) :
    (formIdeal ha hb A).absNorm = (A 0 0).natAbs := by
  have hmul := formIdeal_mul_conj ha hb hA hprim
  have hnorm_eq : ((formIdeal ha hb A).map (imagQuadIntConj (a * b)).toRingHom).absNorm =
      (formIdeal ha hb A).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    change Nat.card (𝓞 (ImagQuad (a * b)) ⧸ _) = Nat.card (𝓞 (ImagQuad (a * b)) ⧸ _)
    exact Nat.card_congr (Ideal.quotientEquiv (formIdeal ha hb A)
      ((formIdeal ha hb A).map (imagQuadIntConj (a * b)).toRingHom) (imagQuadIntConj (a * b)) rfl).symm.toEquiv
  have hprod : (formIdeal ha hb A).absNorm ^ 2 = (A 0 0).natAbs ^ 2 := by
    calc (formIdeal ha hb A).absNorm ^ 2
        = (formIdeal ha hb A).absNorm * ((formIdeal ha hb A).map (imagQuadIntConj (a * b)).toRingHom).absNorm := by
          rw [sq, hnorm_eq]
      _ = (formIdeal ha hb A * (formIdeal ha hb A).map (imagQuadIntConj (a * b)).toRingHom).absNorm :=
          (map_mul Ideal.absNorm _ _).symm
      _ = (Ideal.span {(A 0 0 : 𝓞 (ImagQuad (a * b)))}).absNorm := by rw [hmul]
      _ = (A 0 0).natAbs ^ 2 := by
          rw [Ideal.absNorm_span_singleton]
          have hp : (A 0 0 : 𝓞 (ImagQuad (a * b))) = ((A 0 0).natAbs : 𝓞 (ImagQuad (a * b))) := by
            have h00 : ((A 0 0).natAbs : ℤ) = A 0 0 := Int.natAbs_of_nonneg hA.pos.le
            rw [← h00, Int.cast_natCast, Int.natAbs_natCast]
          rw [hp, Algebra.norm_natCast, NumberField.RingOfIntegers.rank (ImagQuad (a * b)),
            imagQuad_finrank (a * b), Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hprod

lemma formIdeal_ne_zero {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    (hprim : Nat.gcd (A 0 0).natAbs (Nat.gcd (2 * (A 0 1).natAbs) (A 1 1).natAbs) = 1) :
    formIdeal ha hb A ≠ 0 := by
  intro h0
  have := formIdeal_absNorm ha hb hA hprim
  rw [h0] at this
  change Ideal.absNorm ⊥ = (A 0 0).natAbs at this
  rw [Ideal.absNorm_bot] at this
  have hpos : 0 < (A 0 0).natAbs := Int.natAbs_pos.mpr hA.pos.ne'
  omega

lemma nrm_formEmbed {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A) (z : ℤ × ℤ) :
    nrm (formEmbed ha hb A z) = (A 0 0).natAbs * (quadForm A (vec2 z)).toNat := by
  have hrewrite : formEmbed ha hb A z =
      ((A 0 0 * z.1 + A 0 1 * z.2 : ℤ) : 𝓞 (ImagQuad (a * b))) +
      (z.2 : 𝓞 (ImagQuad (a * b))) * omega (a * b) := by
    simp only [formEmbed, Int.cast_add, Int.cast_mul]; ring
  rw [hrewrite, imagQuad_nrm_linear (a * b)]
  have hdet : A 0 0 * A 1 1 - A 0 1 ^ 2 = (a * b : ℕ) := by
    have h10 : A 1 0 = A 0 1 := congrArg (fun N => N 0 1) hA.sym
    have hd := hA.det
    rw [Matrix.det_fin_two, h10] at hd
    push_cast; linear_combination hd
  have hid : (A 0 0 * z.1 + A 0 1 * z.2) ^ 2 + ((a * b : ℕ) : ℤ) * z.2 ^ 2 =
      A 0 0 * quadForm A (vec2 z) := by
    rw [quadForm_expand A hA.sym]
    simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -z.2 ^ 2 * hdet
  rw [hid, Int.natAbs_mul]
  congr 1
  exact by have h := isReduced_nonneg hA (vec2 z); omega

def formLatIndex (a b : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  2 * (a * b) * (A 0 0).natAbs

lemma formLatIndex_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A) :
    0 < formLatIndex a b A := by
  unfold formLatIndex
  have hp : 0 < (A 0 0).natAbs := Int.natAbs_pos.mpr hA.pos.ne'
  positivity

lemma formLatIndex_mul_mem_range {a b : ℕ} [NeZero (a * b)] (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A) :
    ∀ w : 𝓞 (ImagQuad (a * b)),
      ((formLatIndex a b A : ℕ) : 𝓞 (ImagQuad (a * b))) * w ∈ Set.range (formEmbed ha hb A) := by
  intro w
  obtain ⟨u, v, huv⟩ := imagQuad_twoD_mul_int (a * b) w
  have hp : ((A 0 0).natAbs : ℤ) = A 0 0 := Int.natAbs_of_nonneg hA.pos.le
  refine ⟨(u - A 0 1 * v, A 0 0 * v), ?_⟩
  have h1 : ((formLatIndex a b A : ℕ) : 𝓞 (ImagQuad (a * b))) * w =
      (A 0 0 : 𝓞 (ImagQuad (a * b))) * (((2 * (a * b) : ℕ) : 𝓞 (ImagQuad (a * b))) * w) := by
    unfold formLatIndex
    rw [Nat.cast_mul, mul_comm ((2 * (a * b) : ℕ) : 𝓞 (ImagQuad (a * b))), mul_assoc]
    congr 1
    rw [← hp, Int.cast_natCast, Int.natAbs_natCast]
  rw [h1, huv]
  simp only [formEmbed, Int.cast_sub, Int.cast_mul]
  ring

/-! ### Section 4: Finite abelian group & MulChar orthogonality -/

private lemma fin_commGroup_char_orthog {G : Type} [CommGroup G] [Fintype G]
    (e : G ≃* (G →* ℂ)) (g : G) :
    (∑ T : G, e T g) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases hg : g = 1
  · subst hg; simp
  · rw [if_neg hg]
    letI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite (G := G)⟩
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
    let T₀ := e.symm ((Units.coeHom ℂ).comp χ)
    have hT₀ : e T₀ g ≠ 1 := by
      dsimp only [T₀]
      rw [MulEquiv.apply_symm_apply]
      exact fun he => hχ (Units.ext he)
    apply eq_zero_of_mul_eq_self_left hT₀
    rw [mul_sum]
    have h1 : (∑ T : G, e T₀ g * e T g) = ∑ T : G, e (T₀ * T) g :=
      sum_congr rfl fun T _ => by rw [map_mul, MonoidHom.mul_apply]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft T₀) _ _ (fun _ => rfl)

private lemma mulChar_indicator_unit {R : Type} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
    (a : Rˣ) (x : R) :
    (∑ χ : MulChar R ℂ, (χ a)⁻¹ * χ x) =
      if x = (a : R) then (Fintype.card Rˣ : ℂ) else 0 := by
  letI : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite (G := Rˣ)⟩
  let e : Rˣ ≃* (Rˣ →* ℂ) :=
    (MonoidHom.toHomUnitsMulEquiv.trans
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Rˣ ℂ).some).symm
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have h1 : (∑ χ : MulChar R ℂ, (χ a)⁻¹ * χ (u : R)) =
        ∑ T : Rˣ, e T (a⁻¹ * u) := by
      refine Fintype.sum_equiv (MulChar.equivToUnitHom.trans
        (MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans e.symm.toEquiv)) _ _ fun χ => ?_
      have hχa : χ (a : R) * χ (a⁻¹ : Rˣ) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have hinv : (χ (a : R))⁻¹ = χ (a⁻¹ : Rˣ) := inv_eq_of_mul_eq_one_right hχa
      rw [hinv, ← map_mul, ← Units.val_mul]
      change χ ↑(a⁻¹ * u) = (e (e.symm (MonoidHom.toHomUnitsMulEquiv.symm (MulChar.equivToUnitHom χ)))) (a⁻¹ * u)
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [h1, fin_commGroup_char_orthog e (a⁻¹ * u)]
    have heq : a⁻¹ * u = 1 ↔ (u : R) = (a : R) := by
      rw [inv_mul_eq_one, eq_comm, Units.ext_iff]
    simp [heq]
  · have hne : x ≠ (a : R) := fun h => hx (h ▸ a.isUnit)
    rw [if_neg hne]
    refine sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hx, mul_zero]

private lemma sum_units_char_zero {G : Type} [CommGroup G] [Fintype G]
    (f : G →* ℂ) :
    (∑ u : G, f u) = if ∀ u, f u = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases hall : ∀ u, f u = 1
  · simp [hall]
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨v, hv⟩ := hall
    have hshift : (∑ u : G, f u) = ∑ u : G, f (v * u) := by
      symm
      exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun _ => rfl)
    have hmul : (∑ u : G, f (v * u)) = f v * ∑ u : G, f u := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => map_mul f v u
    rw [hmul] at hshift
    exact (mul_eq_zero.mp (by linear_combination -hshift : (f v - 1) * ∑ u : G, f u = 0)).resolve_left
      (sub_ne_zero.mpr hv)

/-! ### Section 5: Ideal ball & congruence-to-Hecke saving -/

def idealElemBall (D : ℕ) [NeZero D] :
    Ideal (𝓞 (ImagQuad D)) → ℕ → Finset (𝓞 (ImagQuad D)) :=
  fun B N => ((imagQuad_elemBall_finite D (B.absNorm * N)).toFinset).filter (fun w => w ≠ 0 ∧ w ∈ B)

lemma mem_idealElemBall (D : ℕ) [NeZero D] :
    ∀ {B : Ideal (𝓞 (ImagQuad D))} {N : ℕ} {w : 𝓞 (ImagQuad D)},
      w ∈ idealElemBall D B N ↔ w ≠ 0 ∧ w ∈ B ∧ nrm w ≤ B.absNorm * N := by
  intro B N w
  simp only [idealElemBall, mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  tauto

private lemma lift_mulChar {K : Type} [Field K] [NumberField K]
    {d₁ d₂ : Ideal (𝓞 K)} (hdvd : d₁ ∣ d₂) (χ : MulChar (𝓞 K ⧸ d₁) ℂ) :
    ∃ χ' : MulChar (𝓞 K ⧸ d₂) ℂ, ∀ x : 𝓞 K,
      χ' (Ideal.Quotient.mk d₂ x) =
        if IsCoprime (spanI x) d₂ then χ (Ideal.Quotient.mk d₁ x) else 0 := by
  have hle : d₂ ≤ d₁ := Ideal.dvd_iff_le.mp hdvd
  let π : 𝓞 K ⧸ d₂ →+* 𝓞 K ⧸ d₁ := Ideal.Quotient.factor hle
  let χ' : MulChar (𝓞 K ⧸ d₂) ℂ := {
    toFun := fun y => if IsUnit y then χ (π y) else 0
    map_one' := by rw [if_pos isUnit_one, map_one, map_one]
    map_mul' := fun y₁ y₂ => by
      by_cases h1 : IsUnit y₁ <;> by_cases h2 : IsUnit y₂
      · rw [if_pos (h1.mul h2), if_pos h1, if_pos h2, map_mul, map_mul]
      · rw [if_neg (fun h => h2 (IsUnit.mul_iff.mp h).2), if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg (fun h => h1 (IsUnit.mul_iff.mp h).1), if_neg h1, zero_mul]
      · rw [if_neg (fun h => h1 (IsUnit.mul_iff.mp h).1), if_neg h1, zero_mul]
    map_nonunit' := fun y hy => if_neg hy
  }
  refine ⟨χ', fun x => ?_⟩
  by_cases hc : IsCoprime (spanI x) d₂
  · rw [if_pos hc]
    have hu : IsUnit (Ideal.Quotient.mk d₂ x) := (unit_residue x).mpr hc
    change (if IsUnit (Ideal.Quotient.mk d₂ x) then χ (π (Ideal.Quotient.mk d₂ x)) else 0) = _
    rw [if_pos hu]
    rfl
  · rw [if_neg hc]
    have hnu : ¬ IsUnit (Ideal.Quotient.mk d₂ x) := by rwa [unit_residue]
    exact MulChar.map_nonunit χ' hnu

private lemma ideal_coprime_nat_iff {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    I.absNorm.Coprime k ↔ IsCoprime I (Ideal.span {(k : 𝓞 K)}) := by
  constructor
  · intro hc
    rw [← ideal_isRelPrime_iff_isCoprime]
    have hk0 : (Ideal.span {(k : 𝓞 K)}) ≠ 0 := by
      change Ideal.span {(k : 𝓞 K)} ≠ ⊥
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hk
    refine isRelPrime_of_coprime_absNorm hI hk0 ?_
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]
    exact hc.pow_right _
  · intro hc
    by_contra hnot
    obtain ⟨p, hp, hpI, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hP_ex : ∃ P : Ideal (𝓞 K), Prime P ∧ P ∣ I ∧ p ∣ P.absNorm := by
      have heq : I = (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm
      rw [heq, map_multiset_prod] at hpI
      have hdvd_ms : ∀ s : Multiset ℕ, p ∣ s.prod → ∃ n ∈ s, p ∣ n := by
        intro s
        refine Multiset.induction_on s (fun h => absurd h (by simp [hp.ne_one])) ?_
        intro a s ih h
        rw [Multiset.prod_cons] at h
        rcases hp.dvd_mul.mp h with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨n, hn, hpn⟩ := ih hs
          exact ⟨n, Multiset.mem_cons_of_mem hn, hpn⟩
      obtain ⟨n, hn, hpn⟩ := hdvd_ms _ hpI
      obtain ⟨P, hPI, rfl⟩ := Multiset.mem_map.mp hn
      exact ⟨P, UniqueFactorizationMonoid.prime_of_normalized_factor P hPI,
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPI, hpn⟩
    obtain ⟨P, hPp, hPI, hpP⟩ := hP_ex
    have hPmem : (p : 𝓞 K) ∈ P := by
      have hPprime : P.IsPrime := Ideal.isPrime_of_prime hPp
      have hmem : (P.absNorm : 𝓞 K) ∈ P := Ideal.absNorm_mem P
      have hPnorm_pos : 0 < P.absNorm := CMGold.absNorm_pos hPp.ne_zero
      have hprod_mem : ((P.absNorm.primeFactorsList.prod : ℕ) : 𝓞 K) ∈ P := by
        rwa [Nat.prod_primeFactorsList hPnorm_pos.ne']
      have hlist : ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → ((l.prod : ℕ) : 𝓞 K) ∈ P →
          ∃ q ∈ l, (q : 𝓞 K) ∈ P := by
        intro l
        induction l with
        | nil =>
          intro _ h1
          exfalso
          exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using h1) isUnit_one)
        | cons q t ih =>
          intro hl hmem'
          rw [List.prod_cons, Nat.cast_mul] at hmem'
          rcases hPprime.mem_or_mem hmem' with hq | ht
          · exact ⟨q, List.mem_cons_self .., hq⟩
          · obtain ⟨r, hr, hrP⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem q hx)) ht
            exact ⟨r, List.mem_cons_of_mem q hr, hrP⟩
      obtain ⟨q, hqmem, hqP⟩ := hlist P.absNorm.primeFactorsList
        (fun q hq => Nat.prime_of_mem_primeFactorsList hq) hprod_mem
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hqmem
      have hqdvd : P ∣ Ideal.span {(q : 𝓞 K)} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqP)
      have hqnorm : P.absNorm ∣ (Ideal.span {(q : 𝓞 K)}).absNorm := Ideal.absNorm.map_dvd hqdvd
      rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow,
        Int.natAbs_natCast] at hqnorm
      have hpq : p = q := by
        have := hpP.trans hqnorm
        exact (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow this)
      rwa [hpq]
    have hPk : P ∣ Ideal.span {(k : 𝓞 K)} := by
      obtain ⟨m, rfl⟩ := hpk
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
      exact P.mul_mem_right _ hPmem
    have htop := Ideal.isCoprime_iff_sup_eq.mp hc
    have hPle : I ⊔ Ideal.span {(k : 𝓞 K)} ≤ P :=
      sup_le (Ideal.dvd_iff_le.mp hPI) (Ideal.dvd_iff_le.mp hPk)
    rw [htop] at hPle
    exact (Ideal.isPrime_of_prime hPp).ne_top (top_unique hPle)

set_option maxHeartbeats 800000 in
theorem residue_class_angular_saving (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D)))
    (hJ : J ≠ 0) (E Jexp : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      ∀ N : ℕ, (N : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ E →
      ∀ w₀ : 𝓞 (ImagQuad D), w₀ ∈ J →
      ‖∑ w ∈ (idealElemBall D J N).filter
          (fun w => Ideal.Quotient.mk (Ideal.span {(u : 𝓞 (ImagQuad D))}) w =
            Ideal.Quotient.mk (Ideal.span {(u : 𝓞 (ImagQuad D))}) w₀),
        (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * imagQuadMode D m (emb w)‖ ≤
        X / Real.log X ^ Jexp := by
  letI : Finite (𝓞 (ImagQuad D))ˣ := imagQuad_units_finite D
  letI : Fintype (𝓞 (ImagQuad D))ˣ := Fintype.ofFinite _
  letI : Finite (MaynardClassChar.Character (ImagQuad D)) :=
    Finite.of_equiv _ (MaynardClassChar.dual (ImagQuad D)).toEquiv
  letI : Fintype (MaynardClassChar.Character (ImagQuad D)) := Fintype.ofFinite _
  let hUcard : ℝ := Fintype.card (𝓞 (ImagQuad D))ˣ
  let Bexp : ℝ := 12 * E + 6
  let Aexp : ℝ := 2 * (Jexp : ℝ) + 4 * E + 2
  obtain ⟨C₀, hC₀, hsave⟩ := angular_natMu_uniform (ImagQuad D) Aexp Bexp (by positivity) (by positivity)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hsave
  obtain ⟨δ₀, C₁, hδ₀, _, hC₁, hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving (ImagQuad D)
  let R := dedekindZeta_residue (ImagQuad D)
  have hR : 0 < R := dedekindZeta_residue_pos (ImagQuad D)
  have hball_triv (M : ℕ) : ((idealBall (ImagQuad D) M).card : ℝ) ≤ (R + C₁) * M := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have he : idealBall (ImagQuad D) 0 = ∅ := by
        ext I; simp only [mem_idealBall, notMem_empty, iff_false]
        exact fun h => (CMGold.absNorm_pos h.1).not_ge h.2
      simp [he]
    · have hc := (abs_le.mp (hcount M hM)).2
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hpow : (M : ℝ) ^ (1 - δ₀) ≤ M := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : 1 - δ₀ ≤ 1)
      have hC1_nn : 0 ≤ C₁ := zero_le_one.trans hC₁
      nlinarith
  let Cbig : ℝ := max (max (hUcard * C₀) (hUcard * (R + C₁))) 1
  have hlog_small : ∀ᶠ X : ℝ in atTop,
      4 ≤ Real.log X ∧ Cbig ≤ Real.log X ∧
      (3 : ℝ) ≤ Real.log X ∧
      (J.absNorm : ℝ) ^ 2 ≤ Real.log X ∧
      X₀ ≤ Real.sqrt X ∧
      (Real.log X) ^ (Jexp : ℝ) ≤ Real.sqrt X / (hUcard * (R + C₁) + 1) := by
    have h1 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max (max 4 Cbig) (max 3 ((J.absNorm : ℝ) ^ 2))))
    have h2 := (Real.tendsto_sqrt_atTop).eventually (eventually_ge_atTop X₀)
    have h3 := (isLittleO_log_rpow_rpow_atTop (Jexp : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (hUcard * (R + C₁) + 1) by positivity)
    filter_upwards [h1, h2, h3, eventually_gt_atTop (1 : ℝ)] with X hX1 hX2 hX3 hgt1
    have hX0 : 0 < X := zero_lt_one.trans hgt1
    have hl0 : 0 < Real.log X := Real.log_pos hgt1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_eq_rpow] at hX3
    refine ⟨(le_max_left 4 Cbig).trans ((le_max_left _ _).trans hX1),
      (le_max_right 4 Cbig).trans ((le_max_left _ _).trans hX1),
      (le_max_left 3 _).trans ((le_max_right _ _).trans hX1),
      (le_max_right 3 _).trans ((le_max_right _ _).trans hX1), hX2, ?_⟩
    simpa only [one_div_mul_eq_div] using hX3
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog_small] with X hX1 ⟨hl4, hlC, hl3, hlJ, hX0sq, hsq_triv⟩
  intro N hNX u hu huX m hmX w₀ hw₀
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  have hl1 : 1 ≤ Real.log X := by linarith
  -- Reduce to d := Ideal.span {u} ⊓ J (actually take d := Ideal.span {u} * J so J ∣ d!)
  -- Wait: w ∈ J and w ≡ w₀ (mod u) is EQUIVALENT to w ≡ w₀ (mod d0) where d0 := J ⊓ Ideal.span {u}!
  let d_u : Ideal (𝓞 (ImagQuad D)) := Ideal.span {(u : 𝓞 (ImagQuad D))}
  have hd_u0 : d_u ≠ 0 := by
    change Ideal.span {(u : 𝓞 (ImagQuad D))} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hu.ne'
  let d0 : Ideal (𝓞 (ImagQuad D)) := J ⊓ d_u
  have hd0_ne : d0 ≠ 0 := by
    have hmul_le : J * d_u ≤ d0 := le_inf Ideal.mul_le_left Ideal.mul_le_right
    intro h0
    rw [h0] at hmul_le
    exact mul_ne_zero hJ hd_u0 (le_bot_iff.mp hmul_le)
  have hJ_dvd_d0 : J ∣ d0 := Ideal.dvd_iff_le.mpr inf_le_left
  have hd0_norm_le : d0.absNorm ≤ J.absNorm * u ^ 2 := by
    have hd : d0 ∣ J * d_u := Ideal.dvd_iff_le.mpr (le_inf Ideal.mul_le_left Ideal.mul_le_right)
    have h1 := Nat.le_of_dvd (CMGold.absNorm_pos (mul_ne_zero hJ hd_u0)) (Ideal.absNorm.map_dvd hd)
    rw [map_mul] at h1
    dsimp only [d_u] at h1
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
      NumberField.RingOfIntegers.rank (ImagQuad D), imagQuad_finrank D,
      Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  -- Set G := spanI w₀ ⊔ d0
  let G : Ideal (𝓞 (ImagQuad D)) := spanI w₀ ⊔ d0
  have hG0 : G ≠ 0 := fun h => hd0_ne (le_bot_iff.mp (le_sup_right.trans_eq h))
  have hJ_dvd_G : J ∣ G := Ideal.dvd_iff_le.mpr (sup_le ((Ideal.span_singleton_le_iff_mem J).mpr hw₀) inf_le_left)
  have hG_dvd_d0 : G ∣ d0 := Ideal.dvd_iff_le.mpr le_sup_right
  let D_id : Ideal (𝓞 (ImagQuad D)) := idealDiv G J
  have hD_id0 : D_id ≠ 0 := idealDiv_ne_zero hG0 hJ_dvd_G
  have hG_eq : J * D_id = G := mul_idealDiv hJ_dvd_G
  let d' : Ideal (𝓞 (ImagQuad D)) := idealDiv d0 G
  have hd'0 : d' ≠ 0 := idealDiv_ne_zero hd0_ne hG_dvd_d0
  have hd0_eq : G * d' = d0 := mul_idealDiv hG_dvd_d0
  -- Filter condition equivalence: w ∈ idealElemBall D J N ∧ mk d_u w = mk d_u w₀
  -- iff w ∈ idealElemBall D J N ∧ w - w₀ ∈ d0
  let S_w := (idealElemBall D J N).filter
    (fun w => Ideal.Quotient.mk d_u w = Ideal.Quotient.mk d_u w₀)
  -- Check if D_id.absNorm is squarefree; if not, every term has moebius = 0!
  by_cases hDsf : ¬ Squarefree D_id.absNorm
  · have hzero : ∑ w ∈ S_w, (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
        imagQuadMode D m (emb w) = 0 := by
      refine sum_eq_zero fun w hw => ?_
      have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
      have hw_d0 : w - w₀ ∈ d0 :=
        ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp hw).2⟩
      have hw_G : w ∈ G := by
        have h1 : w - w₀ ∈ G := Ideal.mem_sup_right hw_d0
        have h2 : w₀ ∈ G := Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀)
        simpa only [sub_add_cancel] using G.add_mem h1 h2
      have hG_dvd_w : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr hw_G)
      have hnrm_dvd : J.absNorm * D_id.absNorm ∣ nrm w := by
        rw [← map_mul, hG_eq, ← absNorm_spanI]
        exact map_dvd Ideal.absNorm hG_dvd_w
      have hD_dvd : D_id.absNorm ∣ nrm w / J.absNorm := by
        obtain ⟨k, hk⟩ := hnrm_dvd
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hJ)]
        exact dvd_mul_right _ _
      have hnsq : ¬ Squarefree (nrm w / J.absNorm) := fun hsf => hDsf (hsf.squarefree_of_dvd hD_dvd)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_mul]
    rw [hzero, norm_zero]
    positivity
  push_neg at hDsf
  -- Now split on whether (N / D_id.absNorm : ℝ) ^ 2 ≤ X (trivial bound) vs > X (Hecke saving)!
  let N' : ℕ := N / D_id.absNorm
  rcases le_total ((N' : ℝ) ^ 2) X with hsmall | hlarge
  · -- Trivial bound via bijection to idealBall (ImagQuad D) N'
    have htriv_S : (S_w.card : ℝ) ≤ hUcard * ((idealBall (ImagQuad D) N').card : ℝ) := by
      let mapI : 𝓞 (ImagQuad D) → Ideal (𝓞 (ImagQuad D)) := fun w => idealDiv (spanI w) G
      have hmaps : ∀ w ∈ S_w, mapI w ∈ idealBall (ImagQuad D) N' := by
        intro w hw
        have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
        have hw_d0 : w - w₀ ∈ d0 :=
          ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp hw).2⟩
        have hw_G : w ∈ G := by
          simpa only [sub_add_cancel] using G.add_mem (Ideal.mem_sup_right hw_d0) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))
        have hG_dvd : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr hw_G)
        have hsw0 : spanI w ≠ 0 := mt spanI_eq_zero.mp hw_ball.1
        rw [mem_idealBall]
        refine ⟨idealDiv_ne_zero hsw0 hG_dvd, ?_⟩
        have hmul_norm : J.absNorm * (D_id.absNorm * (mapI w).absNorm) = nrm w := by
          rw [← mul_assoc, ← map_mul, hG_eq, ← map_mul, mul_idealDiv hG_dvd, absNorm_spanI]
        rw [Nat.le_div_iff_mul_le (CMGold.absNorm_pos hD_id0), mul_comm (mapI w).absNorm]
        exact Nat.le_of_mul_le_mul_left (by rw [hmul_norm]; exact hw_ball.2.2) (CMGold.absNorm_pos hJ)
      have hfiber (I : Ideal (𝓞 (ImagQuad D))) (hI : I ∈ idealBall (ImagQuad D) N') :
          (S_w.filter (fun w => mapI w = I)).card ≤ Fintype.card (𝓞 (ImagQuad D))ˣ := by
        rcases (S_w.filter (fun w => mapI w = I)).eq_empty_or_nonempty with hemp | ⟨y₁, hy₁⟩
        · rw [hemp, card_empty]; exact Nat.zero_le _
        have hy₁_ball := (mem_idealElemBall D).mp (mem_filter.mp (mem_filter.mp hy₁).1).1
        have hy₁_d0 : y₁ - w₀ ∈ d0 :=
          ⟨J.sub_mem hy₁_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp (mem_filter.mp hy₁).1).2⟩
        have hy₁_G : G ∣ spanI y₁ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr
          (by simpa only [sub_add_cancel] using G.add_mem (Ideal.mem_sup_right hy₁_d0) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))))
        have hy₁_span : spanI y₁ = G * I := by
          rw [← (mem_filter.mp hy₁).2]; exact (mul_idealDiv hy₁_G).symm
        have hsub : S_w.filter (fun w => mapI w = I) ⊆
            (univ : Finset (𝓞 (ImagQuad D))ˣ).image (fun u : (𝓞 (ImagQuad D))ˣ => y₁ * (u : 𝓞 (ImagQuad D))) := by
          intro w hw
          have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp (mem_filter.mp hw).1).1
          have hw_d0 : w - w₀ ∈ d0 :=
            ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp (mem_filter.mp hw).1).2⟩
          have hw_G : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr
            (by simpa only [sub_add_cancel] using G.add_mem (Ideal.mem_sup_right hw_d0) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))))
          have hw_span : spanI w = spanI y₁ := by
            rw [hy₁_span, ← (mem_filter.mp hw).2]; exact (mul_idealDiv hw_G).symm
          obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {y₁} = Ideal.span {w} from hw_span.symm)
          exact mem_image.mpr ⟨u, mem_univ u, hu⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by simp))
      have hcard_nat : S_w.card ≤ Fintype.card (𝓞 (ImagQuad D))ˣ * (idealBall (ImagQuad D) N').card := by
        have heq_set : S_w = (idealBall (ImagQuad D) N').biUnion (fun I => S_w.filter (fun w => mapI w = I)) := by
          ext w; simp only [mem_biUnion, mem_filter]
          exact ⟨fun hw => ⟨mapI w, hmaps w hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
        rw [heq_set, Finset.card_biUnion (fun I _ J' _ hne => disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
        calc
          ∑ I ∈ idealBall (ImagQuad D) N', (S_w.filter (fun w => mapI w = I)).card
              ≤ ∑ _I ∈ idealBall (ImagQuad D) N', Fintype.card (𝓞 (ImagQuad D))ˣ :=
            sum_le_sum hfiber
          _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
      dsimp only [hUcard]
      exact_mod_cast hcard_nat
    have hnorm_term (w : 𝓞 (ImagQuad D)) (hw : w ∈ S_w) :
        ‖(ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * imagQuadMode D m (emb w)‖ ≤ 1 := by
      have hw0 := ((mem_idealElemBall D).mp (mem_filter.mp hw).1).1
      rw [norm_mul, (imagQuadMode_good D m).norm _ (emb_ne_zero hw0), mul_one, Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 hnorm_term).trans ?_)
    rw [nsmul_eq_mul, mul_one]
    have hN'_le : (N' : ℝ) ≤ Real.sqrt X := (Real.le_sqrt (Nat.cast_nonneg _) hX0.le).mpr hsmall
    have hstep1 : (S_w.card : ℝ) ≤ (hUcard * (R + C₁)) * Real.sqrt X := by
      calc (S_w.card : ℝ) ≤ hUcard * ((idealBall (ImagQuad D) N').card : ℝ) := htriv_S
        _ ≤ hUcard * ((R + C₁) * N') := mul_le_mul_of_nonneg_left (hball_triv N') (by positivity)
        _ = (hUcard * (R + C₁)) * N' := by ring
        _ ≤ (hUcard * (R + C₁)) * Real.sqrt X := mul_le_mul_of_nonneg_left hN'_le (by positivity)
    refine hstep1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hsq_pos : 0 < hUcard * (R + C₁) + 1 := by positivity
    have h1 := (le_div_iff₀ hsq_pos).mp hsq_triv
    calc
      hUcard * (R + C₁) * Real.sqrt X * Real.log X ^ Jexp
          ≤ (hUcard * (R + C₁) + 1) * Real.log X ^ Jexp * Real.sqrt X := by
        have : 0 ≤ Real.sqrt X * Real.log X ^ Jexp := by positivity
        nlinarith
      _ ≤ Real.sqrt X * Real.sqrt X := by
        have h1' : (hUcard * (R + C₁) + 1) * Real.log X ^ Jexp ≤ Real.sqrt X := by
          simpa only [Real.rpow_natCast, mul_comm] using h1
        exact mul_le_mul_of_nonneg_right h1' (Real.sqrt_nonneg X)
      _ = X := Real.mul_self_sqrt hX0.le
  -- Main case: X ≤ (N' : ℝ) ^ 2, so N' ≥ √X ≥ X₀!
  have hN'_ge_sq : Real.sqrt X ≤ (N' : ℝ) := (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr hlarge
  have hN'_ge_X0 : X₀ ≤ (N' : ℝ) := hX0sq.trans hN'_ge_sq
  have hN'_gt1 : (1 : ℝ) < N' := by
    have h1 : 1 < Real.sqrt X := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hX1
    linarith
  have hlog_N'_ge : Real.log X / 2 ≤ Real.log N' := by
    have := Real.log_le_log (Real.sqrt_pos.mpr hX0) hN'_ge_sq
    rwa [Real.log_sqrt hX0.le] at this
  have hlog_N'_pos : 0 < Real.log N' := by linarith
  have hlog_N'_ge2 : 2 ≤ Real.log N' := by linarith
  -- Construct J₀ in [G]⁻¹ coprime to d', γ with spanI γ = J₀ * G, β ∈ J₀ with β ≠ 0, β - 1 ∈ d', B = idealDiv (spanI β) J₀
  let G' : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨G, mem_nonZeroDivisors_of_ne_zero hG0⟩
  obtain ⟨J₀, hJ₀_class, hJ₀_cop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 G')⁻¹ hd'0
  have hJ₀0 : J₀.val ≠ 0 := nonZeroDivisors.coe_ne_zero J₀
  have hJG_class : ClassGroup.mk0 (J₀ * G') = 1 := by
    rw [map_mul, hJ₀_class, inv_mul_cancel]
  obtain ⟨γ, hγ_eq⟩ := (ClassGroup.mk0_eq_one_iff (J₀ * G').property).mp hJG_class
  have hγ_span : spanI γ = J₀.val * G := hγ_eq.symm
  have hγ0 : γ ≠ 0 := by
    intro h0
    have hsp0 : spanI (0 : 𝓞 (ImagQuad D)) = 0 := by simp [spanI]
    rw [h0, hsp0] at hγ_span; exact mul_ne_zero hJ₀0 hG0 hγ_span.symm
  obtain ⟨β, hβ_mem, hβ0, hβ_sub⟩ : ∃ β : 𝓞 (ImagQuad D), β ∈ J₀.val ∧ β ≠ 0 ∧ β - 1 ∈ d' := by
    by_cases hd'1 : d' = ⊤
    · obtain ⟨β, hβm, hβne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ₀0
      exact ⟨β, hβm, hβne, hd'1 ▸ Submodule.mem_top⟩
    · obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := Submodule.mem_sup.mp
        (show (1 : 𝓞 (ImagQuad D)) ∈ J₀.val ⊔ d' by rw [Ideal.isCoprime_iff_sup_eq.mp hJ₀_cop]; exact Submodule.mem_top)
      have ha₁0 : a₁ ≠ 0 := by
        intro h0; rw [h0, zero_add] at hab
        exact hd'1 (Ideal.eq_top_of_isUnit_mem d' (hab ▸ hb₁) isUnit_one)
      refine ⟨a₁, ha₁, ha₁0, ?_⟩
      have : a₁ - 1 = -b₁ := eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hab, sub_self])
      rw [this]; exact d'.neg_mem hb₁
  have hJ₀_dvd_β : J₀.val ∣ spanI β := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J₀.val).mpr hβ_mem)
  let B : Ideal (𝓞 (ImagQuad D)) := idealDiv (spanI β) J₀.val
  have hB0 : B ≠ 0 := idealDiv_ne_zero (mt spanI_eq_zero.mp hβ0) hJ₀_dvd_β
  have hβ_span : spanI β = J₀.val * B := (mul_idealDiv hJ₀_dvd_β).symm
  have hβ_cop_d' : IsCoprime (spanI β) d' := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 (ImagQuad D)) = β - (β - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self β))
      (Ideal.mem_sup_right hβ_sub)
  have hB_cop_d' : IsCoprime B d' := hβ_cop_d'.of_isCoprime_of_dvd_left ⟨J₀.val, by rw [hβ_span, mul_comm]⟩
  -- Find y₀ such that β * w₀ = γ * y₀
  have hβw₀_mem : β * w₀ ∈ spanI γ := by
    rw [hγ_span]
    exact Ideal.mul_mem_mul hβ_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))
  obtain ⟨y₀, hy₀_eq⟩ := Ideal.mem_span_singleton.mp hβw₀_mem
  -- Note hy₀_eq : β * w₀ = γ * y₀
  -- Show y₀ is a unit mod d'
  have hy₀_unit : IsUnit (Ideal.Quotient.mk d' y₀) := by
    rw [unit_residue]
    have hsup_G : spanI w₀ ⊔ d0 = G := rfl
    have hmul_sup : J₀.val * G * (spanI y₀ ⊔ d') = J₀.val * G := by
      rw [Ideal.mul_sup, ← hγ_span, ← spanI_mul, ← hy₀_eq, spanI_mul, hβ_span, hγ_span,
        mul_assoc J₀.val G d', hd0_eq]
      calc J₀.val * B * spanI w₀ ⊔ J₀.val * d0
          = J₀.val * (B * spanI w₀ ⊔ d0) := by rw [Ideal.mul_sup, mul_assoc]
        _ = J₀.val * G := by
          congr 1
          have hle1 : B * spanI w₀ ⊔ d0 ≤ G :=
            sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right
          have hle2 : G ≤ B * spanI w₀ ⊔ d0 := by
            -- B + d' = 1 => G = G * (B + d') = B * G + G * d' = B * (spanI w₀ ⊔ d0) + d0 ≤ B * spanI w₀ ⊔ d0
            calc G = G * ⊤ := (Ideal.mul_top G).symm
              _ = G * (B ⊔ d') := by rw [Ideal.isCoprime_iff_sup_eq.mp hB_cop_d']
              _ = G * B ⊔ G * d' := Ideal.mul_sup G B d'
              _ = B * (spanI w₀ ⊔ d0) ⊔ d0 := by rw [mul_comm G B, hd0_eq]
              _ = B * spanI w₀ ⊔ B * d0 ⊔ d0 := by rw [Ideal.mul_sup]
              _ ≤ B * spanI w₀ ⊔ d0 := sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right)) le_sup_right
          exact le_antisymm hle1 hle2
    have hcancel : spanI y₀ ⊔ d' = 1 := by
      have h1 : J₀.val * G * (spanI y₀ ⊔ d') = J₀.val * G * 1 := by rw [hmul_sup, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hJ₀0 hG0) h1
    rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.one_eq_top]
    exact hcancel
  let y₀_u : (𝓞 (ImagQuad D) ⧸ d')ˣ := hy₀_unit.unit
  -- Bijection between S_w and S_y := (idealElemBall D B N').filter (fun y => mk d' y = mk d' y₀)
  let S_y := (idealElemBall D B N').filter
    (fun y => Ideal.Quotient.mk d' y = Ideal.Quotient.mk d' y₀)
  have hbij : ∃ (f : 𝓞 (ImagQuad D) → 𝓞 (ImagQuad D)),
      (∀ w ∈ S_w, β * w = γ * f w) ∧
      (∀ w ∈ S_w, f w ∈ S_y) ∧
      Set.InjOn f S_w ∧
      (∀ y ∈ S_y, ∃ w ∈ S_w, f w = y) := by
    have hex_y (w : 𝓞 (ImagQuad D)) (hw : w ∈ S_w) : ∃ y, β * w = γ * y := by
      have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
      have hw_d0 : w - w₀ ∈ d0 :=
        ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp hw).2⟩
      have hw_G : w ∈ G := by
        simpa only [sub_add_cancel] using G.add_mem (Ideal.mem_sup_right hw_d0) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))
      have hmem : β * w ∈ spanI γ := by rw [hγ_span]; exact Ideal.mul_mem_mul hβ_mem hw_G
      exact Ideal.mem_span_singleton.mp hmem
    let f : 𝓞 (ImagQuad D) → 𝓞 (ImagQuad D) := fun w =>
      if h : w ∈ S_w then Classical.choose (hex_y w h) else 0
    have hf_eq (w : 𝓞 (ImagQuad D)) (hw : w ∈ S_w) : β * w = γ * f w := by
      simp only [f, dite_eq_left, hw]; exact Classical.choose_spec (hex_y w hw)
    have hf_maps (w : 𝓞 (ImagQuad D)) (hw : w ∈ S_w) : f w ∈ S_y := by
      have hrel := hf_eq w hw
      have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
      have hw_d0 : w - w₀ ∈ d0 :=
        ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp hw).2⟩
      have hw_G : w ∈ G := by
        simpa only [sub_add_cancel] using G.add_mem (Ideal.mem_sup_right hw_d0) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))
      have hfw0 : f w ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hrel; exact mul_ne_zero hβ0 hw_ball.1 hrel
      have hspan_rel : B * idealDiv (spanI w) G = spanI (f w) := by
        have h1 : J₀.val * G * spanI (f w) = J₀.val * G * (B * idealDiv (spanI w) G) := by
          rw [← hγ_span, ← spanI_mul, ← hrel, spanI_mul, hβ_span]
          have hG_dvd : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr hw_G)
          calc J₀.val * B * spanI w = J₀.val * B * (G * idealDiv (spanI w) G) := by rw [mul_idealDiv hG_dvd]
            _ = J₀.val * G * (B * idealDiv (spanI w) G) := by ring
            _ = spanI γ * (B * idealDiv (spanI w) G) := by rw [hγ_span]
        exact (mul_left_cancel₀ (mul_ne_zero hJ₀0 hG0) h1).symm
      have hfw_B : f w ∈ B := by
        have hle : spanI (f w) ≤ B := hspan_rel ▸ Ideal.mul_le_left
        exact (Ideal.span_singleton_le_iff_mem B).mp hle
      have hfw_nrm : nrm (f w) ≤ B.absNorm * N' := by
        rw [← absNorm_spanI, ← hspan_rel, map_mul]
        apply Nat.mul_le_mul_left
        have hG_dvd : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr hw_G)
        have hmul_norm : J.absNorm * (D_id.absNorm * (idealDiv (spanI w) G).absNorm) = nrm w := by
          rw [← mul_assoc, ← map_mul, hG_eq, ← map_mul, mul_idealDiv hG_dvd, absNorm_spanI]
        rw [Nat.le_div_iff_mul_le (CMGold.absNorm_pos hD_id0), mul_comm (idealDiv (spanI w) G).absNorm]
        exact Nat.le_of_mul_le_mul_left (by rw [hmul_norm]; exact hw_ball.2.2) (CMGold.absNorm_pos hJ)
      have hfw_cong : Ideal.Quotient.mk d' (f w) = Ideal.Quotient.mk d' y₀ := by
        rw [Ideal.Quotient.eq]
        have h1 : γ * (f w - y₀) = β * (w - w₀) := by linear_combination -(hrel) + hy₀_eq
        have h2 : γ * (f w - y₀) ∈ spanI γ * d' := by
          rw [h1, hγ_span, mul_assoc, hd0_eq]
          exact Ideal.mul_mem_mul hβ_mem hw_d0
        have h3 : spanI γ * spanI (f w - y₀) ≤ spanI γ * d' := by
          rw [← spanI_mul, spanI, Ideal.span_singleton_le_iff_mem]; exact h2
        have h4 : spanI (f w - y₀) ≤ d' := by
          rw [← Ideal.dvd_iff_le] at h3 ⊢
          exact (mul_dvd_mul_iff_left (mt spanI_eq_zero.mp hγ0)).mp h3
        exact (Ideal.span_singleton_le_iff_mem d').mp h4
      exact mem_filter.mpr ⟨(mem_idealElemBall D).mpr ⟨hfw0, hfw_B, hfw_nrm⟩, hfw_cong⟩
    have hf_inj : Set.InjOn f S_w := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := hf_eq w₁ hw₁
      have h2 := hf_eq w₂ hw₂
      rw [heq] at h1
      exact mul_left_cancel₀ hβ0 (h1.trans h2.symm)
    have hf_surj : ∀ y ∈ S_y, ∃ w ∈ S_w, f w = y := by
      intro y hy
      have hy_ball := (mem_idealElemBall D).mp (mem_filter.mp hy).1
      have hy_cong : y - y₀ ∈ d' := Ideal.Quotient.eq.mp (mem_filter.mp hy).2
      have hγy_mem : γ * y ∈ spanI β * G := by
        have h1 : spanI (γ * y) ≤ spanI β * G := by
          rw [spanI_mul, hγ_span, hβ_span]
          have hyB : spanI y ≤ B := (Ideal.span_singleton_le_iff_mem B).mpr hy_ball.2.1
          calc J₀.val * G * spanI y = J₀.val * spanI y * G := by ring
            _ ≤ J₀.val * B * G := Ideal.mul_mono (Ideal.mul_mono le_rfl hyB) le_rfl
        exact (Ideal.span_singleton_le_iff_mem _).mp h1
      obtain ⟨w, hw_eq⟩ := Ideal.mem_span_singleton.mp (Ideal.mul_le_left hγy_mem)
      -- hw_eq : γ * y = β * w
      have hw0' : w ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hw_eq; exact mul_ne_zero hγ0 hy_ball.1 hw_eq
      have hw_G : w ∈ G := by
        have h1 : spanI β * spanI w ≤ spanI β * G := by
          rw [← spanI_mul, ← hw_eq]; exact (Ideal.span_singleton_le_iff_mem _).mpr hγy_mem
        rw [← Ideal.dvd_iff_le] at h1
        have h2 := (mul_dvd_mul_iff_left (mt spanI_eq_zero.mp hβ0)).mp h1
        exact (Ideal.span_singleton_le_iff_mem G).mp (Ideal.dvd_iff_le.mp h2)
      have hw_J : w ∈ J := Ideal.dvd_iff_le.mp hJ_dvd_G hw_G
      have hw_d0 : w - w₀ ∈ d0 := by
        have h1 : β * (w - w₀) = γ * (y - y₀) := by linear_combination -hw_eq - hy₀_eq
        have h2 : spanI β * spanI (w - w₀) ≤ J₀.val * G * d' := by
          rw [← spanI_mul, h1, spanI_mul, hγ_span]
          exact Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem d').mpr hy_cong)
        rw [hβ_span, mul_assoc J₀.val B, mul_assoc J₀.val G] at h2
        rw [← Ideal.dvd_iff_le] at h2
        have h3 := (mul_dvd_mul_iff_left hJ₀0).mp h2
        -- G * d' ∣ B * spanI (w - w₀)
        by_cases hww₀ : w - w₀ = 0
        · rw [hww₀]; exact d0.zero_mem
        have hG_dvd_sub : G ∣ spanI (w - w₀) :=
          Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr (G.sub_mem hw_G (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))))
        let L := idealDiv (spanI (w - w₀)) G
        have hL : spanI (w - w₀) = G * L := (mul_idealDiv hG_dvd_sub).symm
        rw [hL, mul_left_comm B G L] at h3
        have h4 : d' ∣ B * L := (mul_dvd_mul_iff_left hG0).mp h3
        have h5 : d' ∣ L := (ideal_isRelPrime_iff_isCoprime.mpr hB_cop_d'.symm).dvd_of_dvd_mul_left h4
        rw [← hd0_eq]
        apply (Ideal.span_singleton_le_iff_mem (G * d')).mp
        change spanI (w - w₀) ≤ G * d'
        rw [hL, ← Ideal.dvd_iff_le]
        exact mul_dvd_mul_left G h5
      have hw_nrm : nrm w ≤ J.absNorm * N := by
        have h1 : nrm γ * nrm y = nrm β * nrm w := by rw [← nrm_mul, ← nrm_mul, hw_eq]
        have hγn : nrm γ = J₀.val.absNorm * (J.absNorm * D_id.absNorm) := by
          rw [← absNorm_spanI, hγ_span, map_mul, ← hG_eq, map_mul]
        have hβn : nrm β = J₀.val.absNorm * B.absNorm := by
          rw [← absNorm_spanI, hβ_span, map_mul]
        rw [hγn, hβn] at h1
        have h2 : J.absNorm * D_id.absNorm * nrm y = B.absNorm * nrm w := by
          have : J₀.val.absNorm * (J.absNorm * D_id.absNorm * nrm y) =
              J₀.val.absNorm * (B.absNorm * nrm w) := by linear_combination h1
          exact Nat.mul_left_cancel (CMGold.absNorm_pos hJ₀0) this
        have h3 : B.absNorm * nrm w ≤ B.absNorm * (J.absNorm * N) := by
          rw [← h2]
          calc J.absNorm * D_id.absNorm * nrm y
              ≤ J.absNorm * D_id.absNorm * (B.absNorm * N') := Nat.mul_le_mul_left _ hy_ball.2.2
            _ = B.absNorm * (J.absNorm * (D_id.absNorm * N')) := by ring
            _ ≤ B.absNorm * (J.absNorm * N) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le N D_id.absNorm))
        exact Nat.le_of_mul_le_mul_left h3 (CMGold.absNorm_pos hB0)
      have hw_mem : w ∈ S_w := mem_filter.mpr
        ⟨(mem_idealElemBall D).mpr ⟨hw0', hw_J, hw_nrm⟩, Ideal.Quotient.eq.mpr hw_d0.2⟩
      exact ⟨w, hw_mem, mul_left_cancel₀ hγ0 ((hf_eq w hw_mem).symm.trans hw_eq.symm)⟩
    exact ⟨f, hf_eq, hf_maps, hf_inj, hf_surj⟩
  obtain ⟨f, hf_eq, hf_maps, hf_inj, hf_surj⟩ := hbij
  -- Rewrite sum over S_w as c₀ * sum over S_y
  let c₀ : ℂ := imagQuadMode D m (emb γ) * (imagQuadMode D m (emb β))⁻¹
  have hc₀_norm : ‖c₀‖ = 1 := by
    rw [norm_mul, norm_inv, (imagQuadMode_good D m).norm _ (emb_ne_zero hγ0),
      (imagQuadMode_good D m).norm _ (emb_ne_zero hβ0), inv_one, mul_one]
  have hsum_Sy : (∑ w ∈ S_w, (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
      imagQuadMode D m (emb w)) =
      c₀ * (ArithmeticFunction.moebius D_id.absNorm : ℂ) *
        ∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y) := by
    rw [mul_assoc, mul_sum, mul_sum]
    refine sum_bij (fun w _ => f w) hf_maps hf_inj (fun y hy => by
      obtain ⟨w, hw, rfl⟩ := hf_surj y hy; exact ⟨w, hw, rfl⟩) (fun w hw => ?_)
    have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
    have hfw_ball := (mem_idealElemBall D).mp (mem_filter.mp (hf_maps w hw)).1
    have hrel := hf_eq w hw
    have hmode : imagQuadMode D m (emb w) = c₀ * imagQuadMode D m (emb (f w)) := by
      have h1 : imagQuadMode D m (emb β) * imagQuadMode D m (emb w) =
          imagQuadMode D m (emb γ) * imagQuadMode D m (emb (f w)) := by
        rw [← (imagQuadMode_good D m).mul (emb_ne_zero hβ0) (emb_ne_zero hw_ball.1),
          ← (imagQuadMode_good D m).mul (emb_ne_zero hγ0) (emb_ne_zero hfw_ball.1),
          ← emb_mul, ← emb_mul, hrel]
      have hβm0 : imagQuadMode D m (emb β) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [(imagQuadMode_good D m).norm _ (emb_ne_zero hβ0)]; norm_num)
      dsimp only [c₀]
      linear_combination (imagQuadMode D m (emb β))⁻¹ * h1 -
        (imagQuadMode D m (emb w)) * (inv_mul_cancel₀ hβm0)
    have hnrm_eq : nrm w / J.absNorm = D_id.absNorm * (nrm (f w) / B.absNorm) := by
      have h1 : nrm β * nrm w = nrm γ * nrm (f w) := by rw [← nrm_mul, ← nrm_mul, hrel]
      have hγn : nrm γ = J₀.val.absNorm * (J.absNorm * D_id.absNorm) := by
        rw [← absNorm_spanI, hγ_span, map_mul, ← hG_eq, map_mul]
      have hβn : nrm β = J₀.val.absNorm * B.absNorm := by
        rw [← absNorm_spanI, hβ_span, map_mul]
      rw [hβn, hγn] at h1
      have h2 : B.absNorm * nrm w = J.absNorm * D_id.absNorm * nrm (f w) := by
        have : J₀.val.absNorm * (B.absNorm * nrm w) =
            J₀.val.absNorm * (J.absNorm * D_id.absNorm * nrm (f w)) := by linear_combination h1
        exact Nat.mul_left_cancel (CMGold.absNorm_pos hJ₀0) this
      have hB_dvd : B.absNorm ∣ nrm (f w) := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hfw_ball.2.1))
      have hJ_dvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hw_ball.2.1))
      obtain ⟨kw, hkw⟩ := hJ_dvd
      obtain ⟨ky, hky⟩ := hB_dvd
      rw [hkw, hky, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hJ),
        Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hB0)]
      have h3 : (B.absNorm * J.absNorm) * kw = (B.absNorm * J.absNorm) * (D_id.absNorm * ky) := by
        rw [hkw, hky] at h2; linear_combination h2
      exact Nat.mul_left_cancel (Nat.mul_pos (CMGold.absNorm_pos hB0) (CMGold.absNorm_pos hJ)) h3
    rw [hmode, hnrm_eq]
    by_cases hcop : D_id.absNorm.Coprime (nrm (f w) / B.absNorm)
    · rw [if_pos hcop, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        Int.cast_mul]
      ring
    · rw [if_neg hcop, zero_mul, mul_zero, mul_zero]
      have hnsq : ¬ Squarefree (D_id.absNorm * (nrm (f w) / B.absNorm)) :=
        fun hsf => hcop (Nat.coprime_of_squarefree_mul hsf)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_mul]
  rw [hsum_Sy, norm_mul, norm_mul, hc₀_norm, one_mul, Complex.norm_intCast]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)).trans ?_
  -- Expand S_y congruence via MulChar (𝓞 K ⧸ d') ℂ
  letI : Finite (𝓞 (ImagQuad D) ⧸ d') := Ring.HasFiniteQuotients.finiteQuotient hd'0
  letI : Fintype (𝓞 (ImagQuad D) ⧸ d') := Fintype.ofFinite _
  letI : NeZero (Monoid.exponent (𝓞 (ImagQuad D) ⧸ d')ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite (G := (𝓞 (ImagQuad D) ⧸ d')ˣ)⟩
  let e_d' : (𝓞 (ImagQuad D) ⧸ d')ˣ ≃* ((𝓞 (ImagQuad D) ⧸ d')ˣ →* ℂ) :=
    (MonoidHom.toHomUnitsMulEquiv.trans
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (𝓞 (ImagQuad D) ⧸ d')ˣ ℂ).some).symm
  letI : Fintype (MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ) :=
    Fintype.ofEquiv (𝓞 (ImagQuad D) ⧸ d')ˣ
      (e_d'.toEquiv.trans (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans MulChar.equivToUnitHom.symm))
  let phi_d' : ℕ := Fintype.card (𝓞 (ImagQuad D) ⧸ d')ˣ
  have hphi_pos : (0 : ℝ) < phi_d' := Nat.cast_pos.mpr Fintype.card_pos
  have hexpand : (phi_d' : ℂ) * (∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
        then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
        imagQuadMode D m (emb y)) =
      ∑ χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ, (χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d'))⁻¹ *
        ∑ y ∈ idealElemBall D B N',
          (if D_id.absNorm.Coprime (nrm y / B.absNorm)
            then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y) := by
    have h1 : (phi_d' : ℂ) * (∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y)) =
        ∑ y ∈ idealElemBall D B N',
          (if Ideal.Quotient.mk d' y = (y₀_u : 𝓞 (ImagQuad D) ⧸ d') then (phi_d' : ℂ) else 0) *
          ((if D_id.absNorm.Coprime (nrm y / B.absNorm)
            then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
            imagQuadMode D m (emb y)) := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      change _ = (if Ideal.Quotient.mk d' y = Ideal.Quotient.mk d' y₀ then (phi_d' : ℂ) else 0) * _
      split_ifs <;> ring
    rw [h1]
    dsimp only [phi_d']
    simp_rw [← mulChar_indicator_unit y₀_u, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => by ring
  -- Bound each χ-term uniformly by hUcard * C₀ * N' / (Real.log N') ^ Aexp
  have hchi_bound (χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ) :
      ‖∑ y ∈ idealElemBall D B N',
          (if D_id.absNorm.Coprime (nrm y / B.absNorm)
            then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)‖ ≤
        hUcard * C₀ * (N' : ℝ) / (Real.log N') ^ Aexp := by
    -- Check unit compatibility
    let uHom : (𝓞 (ImagQuad D))ˣ →* ℂ := {
      toFun := fun u => χ (Ideal.Quotient.mk d' (u : 𝓞 (ImagQuad D))) *
        imagQuadMode D m (emb (u : 𝓞 (ImagQuad D)))
      map_one' := by
        simp only [Units.val_one, map_one, emb_one]
        rw [imagQuadMode]
        simp
      map_mul' := fun u v => by
        simp only [Units.val_mul, map_mul, emb_mul]
        rw [(imagQuadMode_good D m).mul (emb_ne_zero u.ne_zero) (emb_ne_zero v.ne_zero)]
        ring
    }
    -- Group idealElemBall D B N' by I = idealDiv (spanI y) B ∈ idealBall (ImagQuad D) N'
    let mapI : 𝓞 (ImagQuad D) → Ideal (𝓞 (ImagQuad D)) := fun y => idealDiv (spanI y) B
    have hmaps : ∀ y ∈ idealElemBall D B N', mapI y ∈ idealBall (ImagQuad D) N' := by
      intro y hy
      have hyb := (mem_idealElemBall D).mp hy
      have hB_dvd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyb.2.1)
      rw [mem_idealBall]
      refine ⟨idealDiv_ne_zero (mt spanI_eq_zero.mp hyb.1) hB_dvd, ?_⟩
      have hn : B.absNorm * (mapI y).absNorm = nrm y := by
        rw [← map_mul, mul_idealDiv hB_dvd, absNorm_spanI]
      exact Nat.le_of_mul_le_mul_left (by rw [hn]; exact hyb.2.2) (CMGold.absNorm_pos hB0)
    rw [← sum_fiberwise_of_maps_to hmaps]
    by_cases hcompat : ∀ u : (𝓞 (ImagQuad D))ˣ, uHom u = 1
    · -- Compatible: lift χ to d'' = d' * Ideal.span {D_id.absNorm} and realize as ξ''
      let d_D : Ideal (𝓞 (ImagQuad D)) := Ideal.span {(D_id.absNorm : 𝓞 (ImagQuad D))}
      have hd_D0 : d_D ≠ 0 := by
        change Ideal.span {(D_id.absNorm : 𝓞 (ImagQuad D))} ≠ ⊥
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr (CMGold.absNorm_pos hD_id0).ne'
      let d'' : Ideal (𝓞 (ImagQuad D)) := d' * d_D
      have hd''0 : d'' ≠ 0 := mul_ne_zero hd'0 hd_D0
      obtain ⟨χ'', hχ''⟩ := lift_mulChar (dvd_mul_right d' d_D) χ
      have hcompat'' : ∀ u : (𝓞 (ImagQuad D))ˣ,
          χ'' (Ideal.Quotient.mk d'' (u : 𝓞 (ImagQuad D))) *
            imagQuadMode D m (emb (u : 𝓞 (ImagQuad D))) = 1 := by
        intro u
        rw [hχ'' (u : 𝓞 (ImagQuad D)), if_pos (by
          rw [spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top]
          exact isCoprime_one_left)]
        exact hcompat u
      obtain ⟨ξ, hξ⟩ := exists_angular_realizing χ (imagQuadMode_good D m) hcompat
      obtain ⟨ξ'', hξ''⟩ := exists_angular_realizing χ'' (imagQuadMode_good D m) hcompat''
      -- For each I ∈ idealBall K N', fiber sum equals
      --   if idealClass I = (idealClass B)⁻¹ then hUcard * ξ B * (if D_id.absNorm.Coprime I.absNorm then μ(I.absNorm) * ξ I else 0) else 0
      -- And notice: if D_id.absNorm.Coprime I.absNorm then ξ I = ξ'' I (wait: ξ'' I = 0 unless IsCoprime I d_D, which IS D_id.absNorm.Coprime I.absNorm!)
      -- Wait: what about ξ'' vs ξ on coprime ideals? Since χ'' agrees with χ on ideals coprime to d'',
      -- ξ'' = idealTwist ρ₀ * (if IsCoprime · d_D then ξ · else 0) for some ρ₀!
      -- Even simpler: compute directly with ξ''? Wait: we only need ξ''(spanI y) = χ''(mk d'' y) * ψ(emb y),
      -- which is ZERO if ¬ IsCoprime (spanI y) d_D (i.e., if B is not coprime to d_D)!
      -- WAIT A SECOND! B might NOT be coprime to d_D, ONLY to d'!
      -- So use ξ (realizing χ on d') for y ∈ B:
      --   χ (mk d' y) * ψ(emb y) = ξ (spanI y) = ξ B * ξ I!
      -- And then define ξ_res : Ideal (𝓞 K) →*₀ ℂ by ξ_res I := if IsCoprime I d_D then ξ I else 0!
      -- Does ξ_res realize χ''?
      --   For x ≠ 0: ξ_res (spanI x) = if IsCoprime (spanI x) d_D then ξ (spanI x) else 0
      --     = if IsCoprime (spanI x) d_D then χ (mk d' x) * ψ(emb x) else 0
      --     = (if IsCoprime (spanI x) d'' then χ (mk d' x) else 0) * ψ(emb x)
      --     (because χ (mk d' x) = 0 whenever ¬ IsCoprime (spanI x) d'!)
      --     = χ'' (mk d'' x) * ψ(emb x)!!
      -- OH! THAT'S SO CLEAN! ξ_res DIRECTLY realizes χ'' with NO class twist discrepancy!
      let ξ_res : Ideal (𝓞 (ImagQuad D)) →*₀ ℂ := {
        toFun := fun I => if IsCoprime I d_D then ξ I else 0
        map_zero' := by
          by_cases h : IsCoprime 0 d_D
          · rw [if_pos h, map_zero]
          · rw [if_neg h]
        map_one' := by rw [if_pos isCoprime_one_left, map_one]
        map_mul' := fun I₁ I₂ => by
          by_cases h1 : IsCoprime I₁ d_D <;> by_cases h2 : IsCoprime I₂ d_D
          · simp [h1, h2, h1.mul_left h2, map_mul]
          · have h12 : ¬ IsCoprime (I₁ * I₂) d_D := fun h => h2 (IsCoprime.mul_left_iff.mp h).2
            simp [h1, h2, h12]
          · have h12 : ¬ IsCoprime (I₁ * I₂) d_D := fun h => h1 (IsCoprime.mul_left_iff.mp h).1
            simp [h1, h2, h12]
          · have h12 : ¬ IsCoprime (I₁ * I₂) d_D := fun h => h1 (IsCoprime.mul_left_iff.mp h).1
            simp [h1, h2, h12]
      }
      have hξ_res : AngularRealizes χ'' (imagQuadMode D m) ξ_res := by
        intro x hx
        change (if IsCoprime (spanI x) d_D then ξ (spanI x) else 0) = _
        rw [hξ x hx, hχ'' x]
        by_cases h1 : IsCoprime (spanI x) d'
        · by_cases h2 : IsCoprime (spanI x) d_D
          · rw [if_pos h2, if_pos (IsCoprime.mul_right h1 h2)]
          · have h12 : ¬ IsCoprime (spanI x) d'' := fun h => h2 (IsCoprime.mul_right_iff.mp h).2
            rw [if_neg h2, if_neg h12, zero_mul]
        · have h12 : ¬ IsCoprime (spanI x) d'' := fun h => h1 (IsCoprime.mul_right_iff.mp h).1
          have hχ0 : χ (Ideal.Quotient.mk d' x) = 0 :=
            MulChar.map_nonunit χ (by rwa [unit_residue])
          rw [if_neg h12, hχ0, zero_mul, ite_self]
      let idealClass (I : Ideal (𝓞 (ImagQuad D))) : ClassGroup (𝓞 (ImagQuad D)) :=
        if h : I ≠ 0 then ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ else 1
      have idealClass_eq {I : Ideal (𝓞 (ImagQuad D))} (hI : I ≠ 0) :
          idealClass I = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ :=
        dif_pos hI
      have hfiber_val (I : Ideal (𝓞 (ImagQuad D))) (hI : I ∈ idealBall (ImagQuad D) N') :
          (∑ y ∈ (idealElemBall D B N').filter (fun y => mapI y = I),
            (if D_id.absNorm.Coprime (nrm y / B.absNorm)
              then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
            χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)) =
          if idealClass I = (idealClass B)⁻¹ then
            (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
          else 0 := by
        have hI0 := (mem_idealBall.mp hI).1
        have hIN := (mem_idealBall.mp hI).2
        by_cases hcl : idealClass I = (idealClass B)⁻¹
        · rw [if_pos hcl]
          let B0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero hB0⟩
          let I0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
          have hBI1 : ClassGroup.mk0 (B0 * I0) = 1 := by
            rw [map_mul, ← idealClass_eq hB0, ← idealClass_eq hI0, hcl, mul_inv_cancel]
          obtain ⟨y₁, hy₁⟩ := (ClassGroup.mk0_eq_one_iff (B0 * I0).property).mp hBI1
          have hy₁_span : spanI y₁ = B * I := hy₁.symm
          have hy₁0 : y₁ ≠ 0 := by
            intro h0
            have hsp0 : spanI (0 : 𝓞 (ImagQuad D)) = 0 := by simp [spanI]
            rw [h0, hsp0] at hy₁_span; exact mul_ne_zero hB0 hI0 hy₁_span.symm
          have hset_eq : (idealElemBall D B N').filter (fun y => mapI y = I) =
              (univ : Finset (𝓞 (ImagQuad D))ˣ).image (fun u : (𝓞 (ImagQuad D))ˣ => y₁ * (u : 𝓞 (ImagQuad D))) := by
            ext y
            simp only [mem_filter, mem_idealElemBall D, mem_image, mem_univ, true_and]
            constructor
            · rintro ⟨⟨hy0, hyB, _⟩, hmap⟩
              have hB_dvd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyB)
              have hsp : spanI y = spanI y₁ := by
                rw [hy₁_span, ← hmap]; exact (mul_idealDiv hB_dvd).symm
              exact Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {y₁} = Ideal.span {y} from hsp.symm)
            · rintro ⟨u, rfl⟩
              have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
                rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
                  Ideal.mul_top, hy₁_span]
              refine ⟨⟨mul_ne_zero hy₁0 u.ne_zero, ?_, ?_⟩, ?_⟩
              · have hle : spanI (y₁ * (u : 𝓞 (ImagQuad D))) ≤ B := hsp ▸ Ideal.mul_le_left
                exact (Ideal.span_singleton_le_iff_mem B).mp hle
              · rw [← absNorm_spanI, hsp, map_mul]; exact Nat.mul_le_mul_left _ hIN
              · dsimp only [mapI]; rw [hsp, idealDiv_mul_right hB0]
          rw [hset_eq, sum_image (fun u₁ _ u₂ _ h => Units.ext (mul_left_cancel₀ hy₁0 h))]
          have hterm (u : (𝓞 (ImagQuad D))ˣ) :
              (if D_id.absNorm.Coprime (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm)
                then (ArithmeticFunction.moebius (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm) : ℂ) else 0) *
              χ (Ideal.Quotient.mk d' (y₁ * (u : 𝓞 (ImagQuad D)))) *
              imagQuadMode D m (emb (y₁ * (u : 𝓞 (ImagQuad D)))) =
              ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I := by
            have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
              rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
                Ideal.mul_top, hy₁_span]
            have hnrm_u : nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm = I.absNorm := by
              rw [← absNorm_spanI, hsp, map_mul, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hB0)]
            rw [hnrm_u, mul_assoc, ← hξ _ (mul_ne_zero hy₁0 u.ne_zero), hsp, map_mul]
            change _ = ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * (if IsCoprime I d_D then ξ I else 0)
            have hcop_iff : D_id.absNorm.Coprime I.absNorm ↔ IsCoprime I d_D := by
              rw [Nat.coprime_comm]
              exact ideal_coprime_nat_iff hI0 (CMGold.absNorm_pos hD_id0).ne'
            by_cases h1 : D_id.absNorm.Coprime I.absNorm
            · rw [if_pos h1, if_pos (hcop_iff.mp h1)]; ring
            · rw [if_neg h1, if_neg (mt hcop_iff.mpr h1)]; ring
          simp_rw [hterm]
          rw [sum_const, card_univ, nsmul_eq_mul]
          dsimp only [hUcard]
          push_cast
          ring
        · rw [if_neg hcl]
          have hemp : (idealElemBall D B N').filter (fun y => mapI y = I) = ∅ := by
            ext y
            simp only [mem_filter, mem_idealElemBall D, notMem_empty, iff_false, not_and]
            rintro ⟨hy0, hyB, _⟩ hmap
            have hB_dvd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyB)
            have hsp : spanI y = B * I := by rw [← hmap]; exact (mul_idealDiv hB_dvd).symm
            let B0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero hB0⟩
            let I0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
            have h1 : ClassGroup.mk0 (B0 * I0) = 1 :=
              (ClassGroup.mk0_eq_one_iff (B0 * I0).property).mpr ⟨y, hsp.symm⟩
            rw [map_mul, ← idealClass_eq hB0, ← idealClass_eq hI0] at h1
            exact hcl (eq_inv_of_mul_eq_one_right h1)
          rw [hemp, sum_empty]
      rw [sum_congr rfl hfiber_val]
      -- Expand idealClass I = (idealClass B)⁻¹ via Character (ImagQuad D)
      let cB : ClassGroup (𝓞 (ImagQuad D)) := (idealClass B)⁻¹
      have hclass_expand : (∑ I ∈ idealBall (ImagQuad D) N',
            if idealClass I = cB then
              (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
            else 0) =
          (hUcard : ℂ) * ξ B / (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) *
            ∑ ρ : MaynardClassChar.Character (ImagQuad D),
              (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
                (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I := by
        have hcard_pos : (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        have hstep1 (I : Ideal (𝓞 (ImagQuad D))) (hI : I ∈ idealBall (ImagQuad D) N') :
            (if idealClass I = cB then (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) else 0) =
              ∑ ρ : MaynardClassChar.Character (ImagQuad D), (ρ cB)⁻¹ * ρ (idealClass I) := by
          have h1 : (∑ ρ : MaynardClassChar.Character (ImagQuad D), (ρ cB)⁻¹ * ρ (idealClass I)) =
              ∑ T : ClassGroup (𝓞 (ImagQuad D)),
                MaynardClassChar.dual (ImagQuad D) T (cB⁻¹ * idealClass I) := by
            refine Fintype.sum_equiv (MaynardClassChar.dual (ImagQuad D)).symm.toEquiv _ _ fun ρ => ?_
            change (ρ cB)⁻¹ * ρ (idealClass I) =
              MaynardClassChar.dual (ImagQuad D) ((MaynardClassChar.dual (ImagQuad D)).symm ρ) (cB⁻¹ * idealClass I)
            rw [MulEquiv.apply_symm_apply, map_mul]
            have hinv : (ρ cB)⁻¹ = ρ cB⁻¹ :=
              inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])
            rw [hinv]
          rw [h1, fin_commGroup_char_orthog (MaynardClassChar.dual (ImagQuad D)) (cB⁻¹ * idealClass I)]
          have heq : cB⁻¹ * idealClass I = 1 ↔ idealClass I = cB := by
            rw [inv_mul_eq_one, eq_comm]
          simp [heq]
        have hmul : (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) *
            (∑ I ∈ idealBall (ImagQuad D) N',
              if idealClass I = cB then
                (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
              else 0) =
            (hUcard : ℂ) * ξ B *
              ∑ ρ : MaynardClassChar.Character (ImagQuad D),
                (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
                  (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I := by
          rw [mul_sum]
          have h2 : (∑ I ∈ idealBall (ImagQuad D) N',
              (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) *
                if idealClass I = cB then
                  (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
                else 0) =
              ∑ I ∈ idealBall (ImagQuad D) N',
                (∑ ρ : MaynardClassChar.Character (ImagQuad D), (ρ cB)⁻¹ * ρ (idealClass I)) *
                  ((hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I) := by
            refine sum_congr rfl fun I hI => ?_
            rw [← hstep1 I hI]
            split_ifs <;> ring
          rw [h2]
          simp_rw [sum_mul]
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun I hI => ?_
          have hI0 := (mem_idealBall.mp hI).1
          change _ = (hUcard : ℂ) * ξ B * ((ρ cB)⁻¹ * ((ArithmeticFunction.moebius I.absNorm : ℂ) *
            (MaynardClassChar.idealTwist ρ I * ξ_res I)))
          rw [MaynardClassChar.idealTwist_apply ρ hI0]
          have hcl_eq : MaynardClassOrbit.idealClass I = idealClass I := by
            rw [MaynardClassOrbit.idealClass_eq hI0, idealClass_eq hI0]
          rw [hcl_eq]
          ring
        rw [div_mul_eq_mul_div, eq_div_iff hcard_pos, mul_comm]
        exact hmul
      rw [hclass_expand, norm_mul, norm_div, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ hUcard),
        Complex.norm_natCast]
      have hξB : ‖ξ B‖ ≤ 1 := hξ.norm_le hd'0 (imagQuadMode_good D m) B
      -- Apply hX₀ to each ρ!
      have hd''_norm : (d''.absNorm : ℝ) ≤ (Real.log N') ^ Bexp := by
        have hd''_le : d''.absNorm ≤ (J.absNorm * u ^ 2) ^ 3 := by
          have hd'_dvd : d' ∣ d0 := ⟨G, by rw [mul_comm, hd0_eq]⟩
          have hd'_le : d'.absNorm ≤ d0.absNorm := Nat.le_of_dvd (CMGold.absNorm_pos hd0_ne) (Ideal.absNorm.map_dvd hd'_dvd)
          have hD_dvd : D_id ∣ d0 := (dvd_mul_left D_id J).trans (hG_eq.symm ▸ hG_dvd_d0)
          have hD_le : D_id.absNorm ≤ d0.absNorm := Nat.le_of_dvd (CMGold.absNorm_pos hd0_ne) (Ideal.absNorm.map_dvd hD_dvd)
          have hdD_norm : d_D.absNorm = D_id.absNorm ^ 2 := by
            dsimp only [d_D]
            rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
              NumberField.RingOfIntegers.rank (ImagQuad D), imagQuad_finrank D,
              Int.natAbs_pow, Int.natAbs_natCast]
          calc d''.absNorm = d'.absNorm * d_D.absNorm := map_mul Ideal.absNorm d' d_D
            _ = d'.absNorm * D_id.absNorm ^ 2 := by rw [hdD_norm]
            _ ≤ d0.absNorm * d0.absNorm ^ 2 := Nat.mul_le_mul hd'_le (Nat.pow_le_pow_left hD_le 2)
            _ = d0.absNorm ^ 3 := by ring
            _ ≤ (J.absNorm * u ^ 2) ^ 3 := Nat.pow_le_pow_left hd0_norm_le 3
        have hcast : (d''.absNorm : ℝ) ≤ ((J.absNorm : ℝ) * (u : ℝ) ^ 2) ^ 3 := by
          exact_mod_cast hd''_le
        have hlogX_le : Real.log X ≤ (Real.log N') ^ 2 := by nlinarith
        have hu_le : (u : ℝ) ≤ (Real.log N') ^ (2 * E) := by
          refine huX.trans ?_
          rw [pow_mul]
          exact pow_le_pow_left₀ hl0.le hlogX_le E
        have hJ_le : (J.absNorm : ℝ) ≤ (Real.log N') ^ 2 := by
          have hJ1 : (1 : ℝ) ≤ J.absNorm := by exact_mod_cast CMGold.absNorm_pos hJ
          have : (J.absNorm : ℝ) ≤ (J.absNorm : ℝ) ^ 2 := by nlinarith
          exact this.trans (hlJ.trans hlogX_le)
        refine hcast.trans ?_
        calc
          ((J.absNorm : ℝ) * (u : ℝ) ^ 2) ^ 3
              ≤ ((Real.log N') ^ 2 * ((Real.log N') ^ (2 * E)) ^ 2) ^ 3 := by gcongr
          _ = (Real.log N') ^ (12 * E + 6) := by ring
          _ ≤ (Real.log N') ^ Bexp := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            unfold Bexp; push_cast; linarith
      have hL_le : 1 + 2 * |(m : ℝ)| ≤ (Real.log N') ^ Bexp := by
        have hlogX_le : Real.log X ≤ (Real.log N') ^ 2 := by nlinarith
        have hm_le : |(m : ℝ)| ≤ (Real.log N') ^ (2 * E) := by
          refine hmX.trans ?_
          rw [pow_mul]
          exact pow_le_pow_left₀ hl0.le hlogX_le E
        have h1 : (1 : ℝ) ≤ (Real.log N') ^ (2 * E) := one_le_pow₀ (by linarith)
        have h3 : (3 : ℝ) ≤ (Real.log N') ^ 2 := hl3.trans hlogX_le
        calc
          1 + 2 * |(m : ℝ)| ≤ 3 * (Real.log N') ^ (2 * E) := by linarith
          _ ≤ (Real.log N') ^ 2 * (Real.log N') ^ (2 * E) := by gcongr
          _ = (Real.log N') ^ (2 * E + 2) := by ring
          _ ≤ (Real.log N') ^ Bexp := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            unfold Bexp; push_cast; linarith
      have hmode_cond : (∃ a : 𝓞 (ImagQuad D), a ≠ 0 ∧ (imagQuadMode D m (emb a)) ^ 2 ≠ 1) ∨
          imagQuadMode D m = fun _ => 1 := by
        by_cases hm0 : m = 0
        · right; subst hm0; funext y; simp [imagQuadMode]
        · left; exact imagQuadMode_sq_ne_one D hm0
      have hrho_bound (ρ : MaynardClassChar.Character (ImagQuad D)) :
          ‖(ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
            (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I‖ ≤
            C₀ * (N' : ℝ) / (Real.log N') ^ Aexp := by
        have hρnorm : ‖(ρ cB)⁻¹‖ = 1 := by
          rw [norm_inv]
          have h1 : ‖ρ cB‖ = 1 := by
            have hpow := (pow_eq_one_iff_of_nonneg (norm_nonneg (ρ cB))
              (Fintype.card_pos (α := ClassGroup (𝓞 (ImagQuad D)))).ne').mp
            apply hpow
            rw [← norm_pow, ← map_pow, pow_card_eq_one, map_one, norm_one]
          rw [h1, inv_one]
        rw [norm_mul, hρnorm, one_mul]
        have hstep := hX₀ (N' : ℝ) hN'_ge_X0 d'' hd''0 hd''_norm χ''
          (imagQuadMode_good D m) hL_le hmode_cond (MaynardClassChar.idealTwist ρ * ξ_res)
          (hξ_res.twist ρ)
        simpa only [Nat.floor_natCast] using hstep
      have hsum_rho : ‖∑ ρ : MaynardClassChar.Character (ImagQuad D),
            (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
              (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I‖ ≤
          (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) * (C₀ * (N' : ℝ) / (Real.log N') ^ Aexp) := by
        refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun ρ _ => hrho_bound ρ)).trans ?_)
        rw [nsmul_eq_mul, card_univ]
        have hcard_dual : Fintype.card (MaynardClassChar.Character (ImagQuad D)) =
            Fintype.card (ClassGroup (𝓞 (ImagQuad D))) :=
          Fintype.card_congr (MaynardClassChar.dual (ImagQuad D)).symm.toEquiv
        rw [hcard_dual]
      have hcard_pos : (0 : ℝ) < Fintype.card (ClassGroup (𝓞 (ImagQuad D))) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc
        hUcard * ‖ξ B‖ / (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) *
            ‖∑ ρ : MaynardClassChar.Character (ImagQuad D),
              (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
                (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I‖
            ≤ hUcard * 1 / (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) *
              ((Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) * (C₀ * (N' : ℝ) / (Real.log N') ^ Aexp)) := by
          gcongr
        _ = hUcard * C₀ * (N' : ℝ) / (Real.log N') ^ Aexp := by field_simp
    · -- Incompatible: every fiber sums to 0!
      push_neg at hcompat
      have hzero_fiber (I : Ideal (𝓞 (ImagQuad D))) (hI : I ∈ idealBall (ImagQuad D) N') :
          (∑ y ∈ (idealElemBall D B N').filter (fun y => mapI y = I),
            (if D_id.absNorm.Coprime (nrm y / B.absNorm)
              then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
            χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)) = 0 := by
        rcases ((idealElemBall D B N').filter (fun y => mapI y = I)).eq_empty_or_nonempty with hemp | ⟨y₁, hy₁⟩
        · rw [hemp, sum_empty]
        have hy₁_ball := (mem_idealElemBall D).mp (mem_filter.mp hy₁).1
        have hB_dvd : B ∣ spanI y₁ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hy₁_ball.2.1)
        have hy₁_span : spanI y₁ = B * I := by
          rw [← (mem_filter.mp hy₁).2]; exact (mul_idealDiv hB_dvd).symm
        have hI0 := (mem_idealBall.mp hI).1
        have hIN := (mem_idealBall.mp hI).2
        have hset_eq : (idealElemBall D B N').filter (fun y => mapI y = I) =
            (univ : Finset (𝓞 (ImagQuad D))ˣ).image (fun u : (𝓞 (ImagQuad D))ˣ => y₁ * (u : 𝓞 (ImagQuad D))) := by
          ext y
          simp only [mem_filter, mem_idealElemBall D, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨⟨hy0, hyB, _⟩, hmap⟩
            have hBd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyB)
            have hsp : spanI y = spanI y₁ := by rw [hy₁_span, ← hmap]; exact (mul_idealDiv hBd).symm
            exact Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {y₁} = Ideal.span {y} from hsp.symm)
          · rintro ⟨u, rfl⟩
            have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
              rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
                Ideal.mul_top, hy₁_span]
            refine ⟨⟨mul_ne_zero hy₁_ball.1 u.ne_zero, ?_, ?_⟩, ?_⟩
            · have hle : spanI (y₁ * (u : 𝓞 (ImagQuad D))) ≤ B := hsp ▸ Ideal.mul_le_left
              exact (Ideal.span_singleton_le_iff_mem B).mp hle
            · rw [← absNorm_spanI, hsp, map_mul]; exact Nat.mul_le_mul_left _ hIN
            · dsimp only [mapI]; rw [hsp, idealDiv_mul_right hB0]
        rw [hset_eq, sum_image (fun u₁ _ u₂ _ h => Units.ext (mul_left_cancel₀ hy₁_ball.1 h))]
        have hfactor (u : (𝓞 (ImagQuad D))ˣ) :
            (if D_id.absNorm.Coprime (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm)
              then (ArithmeticFunction.moebius (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm) : ℂ) else 0) *
            χ (Ideal.Quotient.mk d' (y₁ * (u : 𝓞 (ImagQuad D)))) *
            imagQuadMode D m (emb (y₁ * (u : 𝓞 (ImagQuad D)))) =
            ((if D_id.absNorm.Coprime I.absNorm then (ArithmeticFunction.moebius I.absNorm : ℂ) else 0) *
              χ (Ideal.Quotient.mk d' y₁) * imagQuadMode D m (emb y₁)) * uHom u := by
          have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
            rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
              Ideal.mul_top, hy₁_span]
          have hnrm_u : nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm = I.absNorm := by
            rw [← absNorm_spanI, hsp, map_mul, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hB0)]
          rw [hnrm_u, map_mul, map_mul, emb_mul,
            (imagQuadMode_good D m).mul (emb_ne_zero hy₁_ball.1) (emb_ne_zero u.ne_zero)]
          change _ = _ * (χ (Ideal.Quotient.mk d' (u : 𝓞 (ImagQuad D))) * imagQuadMode D m (emb (u : 𝓞 (ImagQuad D))))
          ring
        simp_rw [hfactor, ← mul_sum]
        have hzero_u : (∑ u : (𝓞 (ImagQuad D))ˣ, uHom u) = 0 := by
          rw [sum_units_char_zero uHom, if_neg (fun hall => let ⟨u, hu⟩ := hcompat; hu (hall u))]
        rw [hzero_u, mul_zero]
      rw [sum_eq_zero hzero_fiber, norm_zero]
      positivity
  -- Combine all χ-terms
  have hcomb : (phi_d' : ℝ) * ‖∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
        then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
        imagQuadMode D m (emb y)‖ ≤
      (phi_d' : ℝ) * (hUcard * C₀ * (N' : ℝ) / (Real.log N') ^ Aexp) := by
    have hlhs : (phi_d' : ℝ) * ‖∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y)‖ =
        ‖(phi_d' : ℂ) * ∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hlhs, hexpand]
    refine (norm_sum_le _ _).trans ?_
    have hcard_chi : Fintype.card (MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ) = phi_d' :=
      Fintype.card_congr (MulChar.equivToUnitHom.trans
        (MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans e_d'.symm.toEquiv))
    calc
      ∑ χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ,
          ‖(χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d'))⁻¹ *
            ∑ y ∈ idealElemBall D B N',
              (if D_id.absNorm.Coprime (nrm y / B.absNorm)
                then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
              χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)‖
          ≤ ∑ _χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ,
              (hUcard * C₀ * (N' : ℝ) / (Real.log N') ^ Aexp) := by
        refine sum_le_sum fun χ _ => ?_
        have hχu : ‖(χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d'))⁻¹‖ = 1 := by
          rw [norm_inv]
          have h1 : ‖χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d')‖ = 1 := by
            have hpow := (pow_eq_one_iff_of_nonneg (norm_nonneg (χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d')))
              (Fintype.card_pos (α := (𝓞 (ImagQuad D) ⧸ d')ˣ)).ne').mp
            apply hpow
            rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
              Units.val_one, map_one, norm_one]
          rw [h1, inv_one]
        rw [norm_mul, hχu, one_mul]
        exact hchi_bound χ
      _ = (phi_d' : ℝ) * (hUcard * C₀ * (N' : ℝ) / (Real.log N') ^ Aexp) := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard_chi]
  have hmain_le : ‖∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
        then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
        imagQuadMode D m (emb y)‖ ≤
      hUcard * C₀ * (N' : ℝ) / (Real.log N') ^ Aexp :=
    le_of_mul_le_mul_left hcomb hphi_pos
  refine hmain_le.trans ?_
  have hN'_le_X : (N' : ℝ) ≤ X := (Nat.cast_le.mpr (Nat.div_le_self N D_id.absNorm)).trans hNX
  have hC_le : hUcard * C₀ ≤ Real.log X :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hlC
  have hlog_pow : (Real.log X) ^ (Jexp + 1) ≤ (Real.log N') ^ Aexp := by
    have hlogX_le : Real.log X ≤ (Real.log N') ^ 2 := by nlinarith
    have h1 : (Real.log X) ^ (Jexp + 1) ≤ ((Real.log N') ^ 2) ^ (Jexp + 1) :=
      pow_le_pow_left₀ hl0.le hlogX_le (Jexp + 1)
    refine h1.trans ?_
    rw [← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold Aexp; push_cast; linarith
  calc
    hUcard * C₀ * (N' : ℝ) / (Real.log N') ^ Aexp
        ≤ Real.log X * X / (Real.log X) ^ (Jexp + 1) :=
      div_le_div₀ (by positivity) (mul_le_mul hC_le hN'_le_X (Nat.cast_nonneg _) hl0.le)
        (by positivity) hlog_pow
    _ = X / (Real.log X) ^ Jexp := by rw [pow_succ]; field_simp

def PeriodicIdealWeight (D : ℕ) [NeZero D] (u : ℕ) :
    (𝓞 (ImagQuad D) → ℂ) → Prop :=
  fun g => (∀ w, ‖g w‖ ≤ 1) ∧
    ∀ w₁ w₂, Ideal.Quotient.mk (Ideal.span {(u : 𝓞 (ImagQuad D))}) w₁ =
      Ideal.Quotient.mk (Ideal.span {(u : 𝓞 (ImagQuad D))}) w₂ → g w₁ = g w₂

theorem periodic_disk_saving_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D)))
    (hJ : J ≠ 0) (E Jexp : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      ∀ N : ℕ, (N : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ E →
      ∀ g : 𝓞 (ImagQuad D) → ℂ, PeriodicIdealWeight D u g →
      ‖∑ w ∈ idealElemBall D J N,
        (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
          imagQuadMode D m (emb w) * g w‖ ≤
        X / Real.log X ^ Jexp := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    residue_class_angular_saving D J hJ E (2 * E + Jexp)] with X hX1 hres
  intro N hNX u hu huX m hmX g hg
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  let d_u : Ideal (𝓞 (ImagQuad D)) := Ideal.span {(u : 𝓞 (ImagQuad D))}
  have hd_u0 : d_u ≠ 0 := by
    change Ideal.span {(u : 𝓞 (ImagQuad D))} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hu.ne'
  have : Finite (𝓞 (ImagQuad D) ⧸ d_u) := Ring.HasFiniteQuotients.finiteQuotient hd_u0
  let : Fintype (𝓞 (ImagQuad D) ⧸ d_u) := Fintype.ofFinite _
  have hcard_u : Fintype.card (𝓞 (ImagQuad D) ⧸ d_u) = u ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    change Submodule.cardQuot d_u = u ^ 2
    rw [← Ideal.absNorm_apply]
    dsimp only [d_u]
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
      NumberField.RingOfIntegers.rank (ImagQuad D), imagQuad_finrank D,
      Int.natAbs_pow, Int.natAbs_natCast]
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (𝓞 (ImagQuad D) ⧸ d_u)))
    (g := Ideal.Quotient.mk d_u) (fun _ _ => mem_univ _)]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ c : 𝓞 (ImagQuad D) ⧸ d_u,
        ‖∑ w ∈ (idealElemBall D J N).filter (fun w => Ideal.Quotient.mk d_u w = c),
          (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
            imagQuadMode D m (emb w) * g w‖
        ≤ ∑ _c : 𝓞 (ImagQuad D) ⧸ d_u, X / Real.log X ^ (2 * E + Jexp) := by
      refine sum_le_sum fun c _ => ?_
      rcases ((idealElemBall D J N).filter (fun w => Ideal.Quotient.mk d_u w = c)).eq_empty_or_nonempty
        with hemp | ⟨w₀, hw₀⟩
      · rw [hemp, sum_empty, norm_zero]; positivity
      have hw₀_J : w₀ ∈ J := ((mem_idealElemBall D).mp (mem_filter.mp hw₀).1).2.1
      have hw₀_c : Ideal.Quotient.mk d_u w₀ = c := (mem_filter.mp hw₀).2
      have hconst : (∑ w ∈ (idealElemBall D J N).filter (fun w => Ideal.Quotient.mk d_u w = c),
            (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
              imagQuadMode D m (emb w) * g w) =
          (∑ w ∈ (idealElemBall D J N).filter
              (fun w => Ideal.Quotient.mk d_u w = Ideal.Quotient.mk d_u w₀),
            (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
              imagQuadMode D m (emb w)) * g w₀ := by
        rw [hw₀_c, sum_mul]
        refine sum_congr rfl fun w hw => ?_
        rw [hg.2 w w₀ ((mem_filter.mp hw).2.trans hw₀_c.symm)]
      rw [hconst, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg.1 w₀)).trans
        (hres N hNX u hu huX m hmX w₀ hw₀_J)
    _ = (u : ℝ) ^ 2 * (X / Real.log X ^ (2 * E + Jexp)) := by
      rw [sum_const, card_univ, nsmul_eq_mul, hcard_u, Nat.cast_pow]
    _ ≤ (Real.log X ^ E) ^ 2 * (X / Real.log X ^ (2 * E + Jexp)) := by gcongr
    _ = X / Real.log X ^ Jexp := by rw [← pow_mul, mul_comm E 2, pow_add]; field_simp

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux