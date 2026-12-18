import Mathlib

/- Adapted from Hertaspace sic-povm-lean commit e74571352233162adee70895903d82f8465fd054, Apache-2.0. -/

noncomputable section

namespace Conjectures.QuantumProblems.SicAllDimensions

open Matrix

theorem rank_eq_trace_of_idem {d : Nat} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A * A = A) :
    ((A.rank : ℕ) : ℂ) = A.trace := by
  have he : IsIdempotentElem A.mulVecLin := by
    apply LinearMap.ext
    intro v
    simp only [mul_apply_eq_comp, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, hA]
  have htrL : A.trace = LinearMap.trace ℂ (Fin d → ℂ) A.mulVecLin := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d))]
    congr 1
    ext i j
    simp [Matrix.mulVecLin, LinearMap.toMatrix]
  have hr : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
    rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))]
    rfl
  have hp : LinearMap.IsProj (LinearMap.range A.mulVecLin) A.mulVecLin :=
    LinearMap.IsIdempotentElem.isProj_range A.mulVecLin he
  rw [htrL, LinearMap.IsProj.trace hp, ← hr]

/-- A rank-one Hermitian projector is `ψ ψᴴ` for a unit vector `ψ`. -/
theorem exists_unit_of_rank_one {d : Nat} (A : Matrix (Fin d) (Fin d) ℂ) (hH : A.IsHermitian)
    (hA : A * A = A) (h1 : A.rank = 1) :
    ∃ ψ : Fin d → ℂ, ∑ i, Complex.normSq (ψ i) = 1 ∧ ∀ i j, A i j = ψ i * star (ψ j) := by
  have hcj : ∀ k l, A l k = star (A k l) := fun k l => by
    have h1' : Matrix.conjTranspose A l k = A l k := by rw [show Matrix.conjTranspose A = A from hH]
    rw [Matrix.conjTranspose_apply] at h1'
    exact h1'.symm
  have htr : (1 : ℂ) = A.trace := by
    have h2 := rank_eq_trace_of_idem A hA
    rw [h1] at h2
    exact_mod_cast h2
  obtain ⟨k, hk⟩ : ∃ k, A k k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : A.trace = (0:ℂ) := by
      show ∑ i, Matrix.diag A i = 0
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [Matrix.diag_apply]
      exact hcon i
    rw [hz] at htr
    exact absurd htr (by norm_num)
  set u : Fin d → ℂ := fun i => A i k with hu
  have hAu : A *ᵥ u = u := by
    funext i
    have h2 : (A * A) i k = A i k := congrFun (congrFun hA i) k
    rw [Matrix.mul_apply] at h2
    show ∑ l, A i l * u l = u i
    simpa [hu] using h2
  have hrk : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 1 := by
    have h5 : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
      rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))]
      rfl
    rw [← h5]
    exact h1
  have huMem : u ∈ LinearMap.range A.mulVecLin := by
    refine ⟨u, ?_⟩
    show A *ᵥ u = u
    exact hAu
  have hspan : LinearMap.range A.mulVecLin = Submodule.span ℂ {u} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hrk huMem (fun h => hk (congrFun h k))
  have hcol : ∀ j, (fun i => A i j) ∈ LinearMap.range A.mulVecLin := by
    intro j
    refine ⟨Pi.single j (1:ℂ), ?_⟩
    funext i
    show (A *ᵥ Pi.single j (1:ℂ)) i = A i j
    simp [Matrix.mulVec]
  have hdec : ∀ j, ∃ c : ℂ, ∀ i, A i j = c * u i := by
    intro j
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hcol j)
    exact ⟨c, fun i => by simpa using (congrFun hc i).symm⟩
  have hform : ∀ i j, A i j = A i k * A k j / A k k := by
    intro i j
    obtain ⟨c, hc⟩ := hdec j
    have hik : A i j = c * A i k := hc i
    have hkj : A k j = c * A k k := hc k
    rw [hik, hkj]
    field_simp [hk]
  -- A k k = ofReal (∑ normSq (A k l)), positive
  have hkksum : A k k = ∑ l, ((Complex.normSq (A k l) : ℝ) : ℂ) := by
    have h2 : (A * A) k k = A k k := congrFun (congrFun hA k) k
    rw [Matrix.mul_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hcj k l]
    simp only [Complex.star_def, Complex.mul_conj]
  have hsumnn : 0 ≤ ∑ l, Complex.normSq (A k l) :=
    Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _)
  have hrne : (∑ l, Complex.normSq (A k l)) ≠ 0 := by
    intro hz
    apply hk
    rw [hkksum, ← Complex.ofReal_sum, hz]
    simp
  obtain ⟨r, hr0, hrc⟩ : ∃ r : ℝ, 0 < r ∧ ((r : ℂ) = A k k) := by
    refine ⟨∑ l, Complex.normSq (A k l), lt_of_le_of_ne hsumnn (Ne.symm hrne), ?_⟩
    rw [hkksum]
    exact Complex.ofReal_sum _ _
  -- the column sum equals the row sum
  have hcolsum : ∑ i, Complex.normSq (A i k) = r := by
    have h7 : ((∑ i, Complex.normSq (A i k) : ℝ) : ℂ) = A k k := by
      rw [Complex.ofReal_sum, hkksum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcj k i]
      simp only [Complex.star_def, Complex.normSq_conj]
    exact Complex.ofReal_inj.mp (h7.trans hrc.symm)
  refine ⟨fun i => A i k / ((Real.sqrt r : ℂ)), ?_, ?_⟩
  · have hdiv : ∀ i, Complex.normSq (A i k / ((Real.sqrt r : ℂ)))
        = Complex.normSq (A i k) / r := by
      intro i
      rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hr0.le]
    show ∑ i, Complex.normSq (A i k / ((Real.sqrt r : ℂ))) = 1
    rw [Finset.sum_congr rfl (fun i _ => hdiv i), ← Finset.sum_div, hcolsum, div_self hr0.ne']
  · intro i j
    rw [hform i j, hcj j k, ← hrc]
    show A i k * star (A j k) / ((r : ℝ) : ℂ)
      = A i k / ((Real.sqrt r : ℂ)) * star (A j k / ((Real.sqrt r : ℂ)))
    have hsd : star (A j k / ((Real.sqrt r : ℂ)))
        = star (A j k) / star ((Real.sqrt r : ℂ)) := star_div₀ _ _
    have hs : star ((Real.sqrt r : ℂ)) = ((Real.sqrt r : ℂ)) := by simp
    rw [hsd, hs, div_mul_div_comm]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr0.le]

theorem sic_vectors_of_rank1_projectors
    (hProj : ∀ d : ℕ, d ≥ 1 →
      ∃ P : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ,
        (∀ p, (P p).conjTranspose = P p ∧ (P p) ^ 2 = P p ∧ (P p).rank = 1) ∧
        (∀ p q, p ≠ q → (P p * P q).trace = 1 / ((d : ℂ) + 1))) :
    ∀ d : ℕ, 1 ≤ d →
      ∃ ψ : Fin (d^2) → EuclideanSpace ℂ (Fin d),
        (∀ i, ‖ψ i‖ = 1) ∧
        ∀ i j : Fin (d^2), i ≠ j →
          Complex.normSq (∑ a : Fin d, star ((ψ i) a) * (ψ j) a) = ((d:ℝ)+1)⁻¹ := by
  intro d hd
  obtain ⟨P, hP, htrace⟩ := hProj d hd
  let e : Fin (d ^ 2) ≃ Fin d × Fin d := Fintype.equivOfCardEq (by simp [pow_two])
  classical
  have hvExists : ∀ p : Fin d × Fin d, ∃ w : Fin d → ℂ,
      (∑ a, Complex.normSq (w a) = 1) ∧ ∀ a b, P p a b = w a * star (w b) := by
    intro p
    have hp := hP p
    exact exists_unit_of_rank_one (P p) (hp.1) (by simpa [pow_two] using hp.2.1) hp.2.2
  let v : Fin d × Fin d → Fin d → ℂ := fun p => Classical.choose (hvExists p)
  have hvNorm (p : Fin d × Fin d) : ∑ a, Complex.normSq (v p a) = 1 :=
    (Classical.choose_spec (hvExists p)).1
  have hvMat (p : Fin d × Fin d) (a b : Fin d) :
      P p a b = v p a * star (v p b) := (Classical.choose_spec (hvExists p)).2 a b
  let ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d) := fun i =>
    (EuclideanSpace.equiv (Fin d) ℂ).symm (v (e i))
  refine ⟨ψ, ?_, ?_⟩
  · intro i
    have hn : ‖ψ i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [ψ, EuclideanSpace, WithLp.equiv, Complex.sq_norm] using hvNorm (e i)
    nlinarith [norm_nonneg (ψ i)]
  · intro i j hij
    have hij' : e i ≠ e j := e.injective.ne hij
    have htr := htrace (e i) (e j) hij'
    have hfactor : (P (e i) * P (e j)).trace =
        (∑ a, star (v (e i) a) * v (e j) a) *
        (∑ b, star (v (e j) b) * v (e i) b) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hvMat]
      have hmul : (∑ a, star (v (e i) a) * v (e j) a) *
          (∑ b, star (v (e j) b) * v (e i) b) =
          ∑ a, ∑ b, (star (v (e i) a) * v (e j) a) *
            (star (v (e j) b) * v (e i) b) := Fintype.sum_mul_sum _ _
      rw [hmul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring
    let u := ∑ a, star (v (e i) a) * v (e j) a
    have hnormComplex : (Complex.normSq u : ℂ) = 1 / ((d : ℂ) + 1) := by
      have hconj : star u = ∑ b, star (v (e j) b) * v (e i) b := by
        rw [star_sum]
        simp only [star_mul, star_star]
      rw [Complex.normSq_eq_conj_mul_self]
      change star u * u = 1 / ((d : ℂ) + 1)
      calc
        star u * u = (∑ b, star (v (e j) b) * v (e i) b) * u := by
          rw [hconj]
        _ = u * (∑ b, star (v (e j) b) * v (e i) b) := by ring
        _ = (P (e i) * P (e j)).trace := hfactor.symm
        _ = 1 / ((d : ℂ) + 1) := htr
    have hnorm : Complex.normSq u = ((d : ℝ) + 1)⁻¹ := by
      apply Complex.ofReal_injective
      simpa [u, Complex.ofReal_div, Complex.ofReal_add] using hnormComplex
    simpa [u, ψ, EuclideanSpace, WithLp.equiv] using hnorm

end Conjectures.QuantumProblems.SicAllDimensions
