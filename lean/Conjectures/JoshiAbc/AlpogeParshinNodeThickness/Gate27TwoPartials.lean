import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27Tangent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
namespace ParshinThickness

variable {R : Type*} [CommRing R]

noncomputable def deletingMinor {m : ℕ} (J : Matrix (Fin m) (Fin (m+1)) R) (a : Fin (m+1)) : R :=
  (J.submatrix id a.succAbove).det

private theorem cofactor_vector_kernel {m : ℕ} (J : Matrix (Fin m) (Fin (m+1)) R) :
    J *ᵥ (fun a => (-1 : R) ^ (a : ℕ) * deletingMinor J a) = 0 := by
  classical
  funext i
  let M := Matrix.of (Fin.cons (J i) (fun k => J k))
  have h0 : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
    (by funext j; rfl)
  rw [Matrix.det_succ_row_zero] at h0
  change (∑ j, J i j * ((-1 : R) ^ (j : ℕ) * deletingMinor J j)) = 0
  convert h0 using 1
  apply Finset.sum_congr rfl
  intro j _
  change _ = (-1 : R) ^ (j : ℕ) * J i j * deletingMinor J j
  ring

private theorem kernel_vanish_on_remaining {n : ℕ}
    (J : Matrix (Fin (n+1)) (Fin (n+1+1)) R)
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))
    (hu : IsUnit (J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (v : Fin (n+1+1) → R) (h : J *ᵥ v = 0) (ha : v a = 0) (hc : v (a.succAbove j) = 0) :
    v = 0 := by
  let M := J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)
  let w : Fin n → R := v ∘ a.succAbove ∘ j.succAbove
  have hw : M *ᵥ w = 0 := by
    funext l
    have hl := congrFun h (i.succAbove l)
    change (∑ b, J (i.succAbove l) b * v b) = 0 at hl
    rw [Fin.sum_univ_succAbove _ a] at hl
    rw [Fin.sum_univ_succAbove _ j] at hl
    change (∑ k, J (i.succAbove l) (a.succAbove (j.succAbove k)) * v (a.succAbove (j.succAbove k))) = 0
    simpa [ha, hc] using hl
  have w0 : w = 0 := Matrix.mulVec_injective_of_isUnit (M.isUnit_iff_isUnit_det.mpr hu)
    (by simpa using hw)
  funext l
  refine Fin.succAboveCases a ha (fun k => ?_) l
  exact Fin.succAboveCases j hc (fun t => congrFun w0 t) k

theorem two_deletions_generate {n : ℕ} (J : Matrix (Fin (n+1)) (Fin (n+1+1)) R)
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))
    (hu : IsUnit (J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det) :
    Ideal.span (Set.range (deletingMinor J)) = Ideal.span {deletingMinor J a, deletingMinor J (a.succAbove j)} := by
  let I : Ideal R := Ideal.span {deletingMinor J a, deletingMinor J (a.succAbove j)}
  let q := Ideal.Quotient.mk I
  let K := J.map q
  have hq (l) : deletingMinor K l = q (deletingMinor J l) := by
    exact (RingHom.map_det_submatrix q J id l.succAbove).symm
  have hu' : IsUnit (K.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det := by
    rw [← RingHom.map_det_submatrix]
    exact hu.map q
  have ha : q (deletingMinor J a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have hc : q (deletingMinor J (a.succAbove j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hz := kernel_vanish_on_remaining K i a j hu' _ (cofactor_vector_kernel K)
    (by simp [hq, ha]) (by simp [hq, hc])
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hl := congrFun hz l
    change (-1 : R ⧸ I) ^ (l : ℕ) * deletingMinor K l = 0 at hl
    rw [hq] at hl
    exact (isUnit_neg_one.pow (l : ℕ)).mul_right_inj.mp (by simpa using hl)
  · apply Ideal.span_mono
    rintro x (hx | hx)
    · exact ⟨a,hx.symm⟩
    · exact ⟨a.succAbove j,(Set.mem_singleton_iff.mp hx).symm⟩

theorem deletingMinor_mem_iff_transversal_derivative {n : ℕ}
    (J : Matrix (Fin (n+1)) (Fin (n+1+1)) R)
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))
    (hu : IsUnit (J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (w : Fin (n+1+1) → R) (ha : w a = 0) (hc : w (a.succAbove j) = 1)
    (hder : ∀ l, (J *ᵥ w) (i.succAbove l) = 0) (I : Ideal R) :
    deletingMinor J a ∈ I ↔ (J *ᵥ w) i ∈ I := by
  classical
  let M := J.submatrix id a.succAbove
  let v := w ∘ a.succAbove
  have he : M *ᵥ v = Pi.single i ((J *ᵥ w) i) := by
    have h (k) : (M *ᵥ v) k = (J *ᵥ w) k := by
      change _ = ∑ l, J k l * w l
      rw [Fin.sum_univ_succAbove _ a, ha, mul_zero, zero_add]
      rfl
    funext k
    rw [h]
    refine Fin.succAboveCases i (by simp) (fun l => ?_) k
    rw [hder]
    simp [Fin.succAbove_ne]
  have hdet : M.det = M.adjugate j i * ((J *ᵥ w) i) := by
    have h := congrArg (fun z => (M.adjugate *ᵥ z) j) he
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h
    change M.det * w (a.succAbove j) = M.adjugate j ⬝ᵥ Pi.single i ((J *ᵥ w) i) at h
    rwa [hc, mul_one, dotProduct_single] at h
  have hunit : IsUnit (M.adjugate j i) := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    exact (isUnit_neg_one.pow _).mul hu
  change M.det ∈ I ↔ _
  rw [hdet, Ideal.unit_mul_mem_iff_mem I hunit]

theorem two_transverse_derivatives_generate {n : ℕ} (J : Matrix (Fin (n+1)) (Fin (n+1+1)) R)
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))
    (hu : IsUnit (J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (u v : Fin (n+1+1) → R)
    (u0 : u a = 1) (u1 : u (a.succAbove j) = 0)
    (v0 : v a = 0) (v1 : v (a.succAbove j) = 1)
    (hu' : ∀ l, (J *ᵥ u) (i.succAbove l) = 0)
    (hv' : ∀ l, (J *ᵥ v) (i.succAbove l) = 0) :
    Ideal.span (Set.range (deletingMinor J)) = Ideal.span {(J *ᵥ u) i, (J *ᵥ v) i} := by
  let c := a.succAbove j
  let t := j.predAbove a
  have ht : c.succAbove t = a := Fin.succAbove_succAbove_predAbove _ _
  have hp : IsUnit (J.submatrix i.succAbove (c.succAbove ∘ t.succAbove)).det := by
    have he : (c.succAbove ∘ t.succAbove) = (a.succAbove ∘ j.succAbove) := by
      funext l
      exact Fin.succAbove_succAbove_succAbove_predAbove a j l
    rwa [he]
  have ha := deletingMinor_mem_iff_transversal_derivative J i a j hu v v0 v1 hv'
  have hc := deletingMinor_mem_iff_transversal_derivative J i c t hp u u1 (ht ▸ u0) hu'
  rw [two_deletions_generate J i a j hu]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro x (rfl | hx)
    · exact (ha _).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact (hc _).mpr (Ideal.subset_span (Set.mem_insert _ _))
  · rintro x (rfl | hx)
    · exact (hc _).mp (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact (ha _).mp (Ideal.subset_span (Set.mem_insert _ _))

open MvPolynomial

theorem direction_chain {A T σ : Type*} [CommRing A] [CommRing T] [Algebra A T] [Fintype σ]
    (g : MvPolynomial σ A →ₐ[A] T) (d : Derivation A T T) (p : MvPolynomial σ A) :
    d (g p) = direction g (fun l => d (g (X l))) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    change d (g (algebraMap A (MvPolynomial σ A) r)) = _
    rw [g.commutes, d.map_algebraMap]
    simp [direction_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, d.leibniz, direction_mul, hp, smul_eq_mul, smul_eq_mul]
    have hX : direction g (fun l => d (g (X l))) (X j) = d (g (X j)) := by
      simp [direction_apply, pderiv_X, Pi.single_apply, eq_comm]
    rw [hX]

section Presentation
variable {A B T W : Type} [CommRing A] [CommRing B] [CommRing T] [CommRing W]
  [Algebra A B] [Algebra A T] [Algebra A W] {n : ℕ}

noncomputable def curveJacobian27 (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (e : B →ₐ[A] W) : Matrix (Fin (n+1)) (Fin (n+1+1)) W :=
  Matrix.of fun k l => e ((aeval P.val) (pderiv l (P.relation k)))

theorem chart_ideal_on_transversal_surface (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (d : Derivation A B B)
    (hd : ∀ p, d (aeval P.val p) = aeval P.val (ParshinJacobian.determinant P.relation p))
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))
    (e : B →ₐ[A] W) (g : MvPolynomial (Fin (n+1+1)) A →ₐ[A] T) (t : T →ₐ[A] W)
    (comm : t.comp g = e.comp (aeval P.val))
    (hrel : ∀ l, g (P.relation (i.succAbove l)) = 0)
    (hu : IsUnit ((curveJacobian27 P e).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (Dx Dy : Derivation A T T)
    (hx : t (Dx (g (X a))) = 1 ∧ t (Dx (g (X (a.succAbove j)))) = 0)
    (hy : t (Dy (g (X a))) = 0 ∧ t (Dy (g (X (a.succAbove j)))) = 1) :
    (Ideal.span (Set.range d)).map e.toRingHom =
      Ideal.span {t (Dx (g (P.relation i))), t (Dy (g (P.relation i)))} := by
  let J := curveJacobian27 P e
  let w := fun (D : Derivation A T T) l => t (D (g (X l)))
  have hw (D : Derivation A T T) (k) : (J *ᵥ w D) k = t (D (g (P.relation k))) := by
    rw [direction_chain g D, direction_apply, map_sum]
    change (∑ l, e ((aeval P.val) (pderiv l (P.relation k))) * t (D (g (X l)))) = _
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul, mul_comm]
    exact congrArg (t (D (g (X l))) * ·) (AlgHom.congr_fun comm _).symm
  have hr (D : Derivation A T T) (l) : (J *ᵥ w D) (i.succAbove l) = 0 := by
    rw [hw, hrel, map_zero, map_zero]
  have hm (l) : e (maximalMinor P l) = deletingMinor J l := by
    change ((e.comp (aeval P.val)).toRingHom) (minorPolynomial27 P l) = _
    exact RingHom.map_det_submatrix (e.comp (aeval P.val)).toRingHom
      (Matrix.of fun k u => pderiv u (P.relation k)) id l.succAbove
  rw [chart_ideal_eq_maximal_minors P d hd, Ideal.map_span, ← Set.range_comp]
  change Ideal.span (Set.range (fun l => e (maximalMinor P l))) = _
  simp only [hm]
  rw [two_transverse_derivatives_generate J i a j hu (w Dx) (w Dy)
    hx.1 hx.2 hy.1 hy.2 (hr Dx) (hr Dy), hw, hw]

end Presentation
end ParshinThickness
