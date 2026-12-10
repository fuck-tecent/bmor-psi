import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartAway
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.Spec

/-!
# Algebraic charts and the scheme-level chart predicate (PG3 helper)

`AlgChart R S` : `S` has a presentation over `R` with `n+1` variables and `n`
relations whose Jacobian quotient is formally unramified.  It is stable under
algebra isomorphisms and under localisation away from one element, and an
algebraic chart on sections over an affine open gives `Chart f U δ`.
-/

open MvPolynomial CategoryTheory AlgebraicGeometry

namespace ParshinFibre.NodeChartShell

/-- Algebraic form of the chart condition. -/
def AlgChart (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ (n : ℕ) (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n)),
    Algebra.FormallyUnramified R (S ⧸ Ideal.span (Set.range (ParshinJacobian.descended P)))

section Algebra

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']

theorem descended_ofAlgEquiv {n : ℕ} (P : Algebra.Presentation R S (Fin (n + 1)) (Fin n))
    (e : S ≃ₐ[R] S') (s : S) :
    ParshinJacobian.descended (P.ofAlgEquiv e) (e s) = e (ParshinJacobian.descended P s) := by
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective s
  have hv : (P.ofAlgEquiv e).val = e ∘ P.val := rfl
  have hd : ∀ p : MvPolynomial (Fin (n + 1)) R,
      e (aeval P.val p) = aeval (P.ofAlgEquiv e).val p := by
    intro p; rw [hv]; exact MvPolynomial.comp_aeval_apply (f := P.val) e.toAlgHom p
  rw [hd q, ParshinJacobian.descended_aeval, ParshinJacobian.descended_aeval, hd]
  rfl

theorem algChart_of_equiv (e : S ≃ₐ[R] S') (h : AlgChart R S) : AlgChart R S' := by
  obtain ⟨n, P, hP⟩ := h
  refine ⟨n, P.ofAlgEquiv e, ?_⟩
  have hJ : Ideal.span (Set.range (ParshinJacobian.descended (P.ofAlgEquiv e))) =
      (Ideal.span (Set.range (ParshinJacobian.descended P))).map e := by
    rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨ParshinJacobian.descended P (e.symm y), ⟨_, rfl⟩, ?_⟩
      rw [← descended_ofAlgEquiv, AlgEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨e s, descended_ofAlgEquiv P e s⟩
  rw [hJ]
  exact Algebra.FormallyUnramified.of_equiv
    (Ideal.quotientEquivAlg _ _ e rfl)

theorem algChart_away {T : Type*} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (g : S) [IsLocalization.Away g T] (h : AlgChart R S) : AlgChart R T := by
  obtain ⟨n, P, hP⟩ := h
  obtain ⟨P', hP'⟩ := NodeChartAway.away_chart (T := T) P g hP
  exact ⟨n + 1, P', hP'⟩

end Algebra

/-- An algebraic chart on sections over affine opens gives the chart predicate. -/
theorem chart_of_algChart {X T : Scheme.{0}} (f : X ⟶ T) (U : X.Opens) (V : T.Opens)
    (h : U ≤ (TopologicalSpace.Opens.map f.base).obj V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V)
    (hc : letI := (f.appLE V U h).hom.toAlgebra
      AlgChart (T.presheaf.obj (Opposite.op V)) (X.presheaf.obj (Opposite.op U))) :
    ∃ δ, Chart f U δ := by
  let _ := (f.appLE V U h).hom.toAlgebra
  obtain ⟨n, P, hP⟩ := hc
  exact ⟨ParshinJacobian.descended P, V, h, hU, hV, ParshinJacobian.descended P,
    fun _ => rfl, ⟨n, P, ParshinJacobian.descended_aeval P⟩, hP⟩

/-- An algebraic chart on `Γ(U₀)[1/g]` gives a chart on the basic open `D(g) ⊆ U₀`. -/
theorem chart_basicOpen {X T : Scheme.{0}} (f : X ⟶ T) (U₀ : X.Opens) (V : T.Opens)
    (h : U₀ ≤ (TopologicalSpace.Opens.map f.base).obj V) (hU : IsAffineOpen U₀)
    (hV : IsAffineOpen V) (g : Γ(X, U₀))
    (hc : letI := (f.appLE V U₀ h).hom.toAlgebra
      AlgChart Γ(T, V) (Localization.Away g)) :
    ∃ δ, Chart f (X.basicOpen g) δ := by
  have h' : X.basicOpen g ≤ (TopologicalSpace.Opens.map f.base).obj V :=
    (X.basicOpen_le g).trans h
  refine chart_of_algChart f _ V h' (hU.basicOpen g) hV ?_
  letI : Algebra Γ(T, V) Γ(X, U₀) := (f.appLE V U₀ h).hom.toAlgebra
  letI : Algebra Γ(T, V) Γ(X, X.basicOpen g) := (f.appLE V (X.basicOpen g) h').hom.toAlgebra
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  have : IsScalarTower Γ(T, V) Γ(X, U₀) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      change (f.appLE V (X.basicOpen g) h').hom x =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((f.appLE V U₀ h).hom x)
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map])
  exact algChart_of_equiv ((IsLocalization.algEquiv (Submonoid.powers g)
    (Localization.Away g) Γ(X, X.basicOpen g)).restrictScalars Γ(T, V)) hc


end ParshinFibre.NodeChartShell
