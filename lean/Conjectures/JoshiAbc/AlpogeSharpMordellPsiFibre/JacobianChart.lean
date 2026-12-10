import Mathlib

namespace PsiFibre
open MvPolynomial

noncomputable section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

def chartDerivation (e : MvPolynomial (Fin 1) A ≃ₐ[A] B) : Derivation A B B where
  toLinearMap := e.toLinearMap.comp ((pderiv 0).toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [map_add]

theorem chartDerivation_apply (e : MvPolynomial (Fin 1) A ≃ₐ[A] B) (p : MvPolynomial (Fin 1) A) :
    chartDerivation e (e p) = e (pderiv 0 p) := by
  change e (pderiv (0 : Fin 1) (e.symm (e p))) = _
  rw [e.symm_apply_apply]

theorem chartJacobian (e : MvPolynomial (Fin 1) A ≃ₐ[A] B) :
    (∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∀ p,
      chartDerivation e (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val
        ((Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p P.relation i)).det)) ∧
      Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range (chartDerivation e))) := by
  have hmap : ∀ p : MvPolynomial (Fin 1) A, MvPolynomial.aeval (fun i => e (X i)) p = e p := by
    intro p
    have eq : MvPolynomial.aeval (fun i => e (X i)) = e.toAlgHom := by ext i; simp
    exact congrArg (fun f : MvPolynomial (Fin 1) A →ₐ[A] B => f p) eq
  constructor
  · let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    let P := ((Algebra.Presentation.mvPolynomial A (Fin 1)).reindex (Equiv.refl _) finZeroEquiv'.{1}).ofAlgEquiv e
    refine ⟨0, P, fun p => ?_⟩
    have hv : P.val = (fun i => e (X i)) := rfl
    rw [hv, hmap, chartDerivation_apply, hmap, Matrix.det_unique]
    congr 2
  · have h1 : (1 : B) ∈ Ideal.span (Set.range (chartDerivation e)) := by
      refine Ideal.subset_span ⟨e (X 0), ?_⟩
      simp [chartDerivation_apply]
    have htop := (Ideal.eq_top_iff_one _).mpr h1
    have : Subsingleton (B ⧸ Ideal.span (Set.range (chartDerivation e))) := by rw [htop]; infer_instance
    exact Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) (fun x => ⟨0,Subsingleton.elim _ x⟩)

end
end PsiFibre
