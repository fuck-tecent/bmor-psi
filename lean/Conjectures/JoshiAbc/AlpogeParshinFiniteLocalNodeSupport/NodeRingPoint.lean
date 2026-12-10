import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.NodeLift
import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.NodeDescent
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

namespace ParshinNodeObstruction

noncomputable section

variable {A : Type*} [CommRing A]

abbrev nodeRelation (b : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b

abbrev nodeRing (b : A) :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span {nodeRelation b}

abbrev nodeX (b : A) (i : Fin 2) : nodeRing b :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem nodeX_mul (b : A) : nodeX b 0 * nodeX b 1 = algebraMap A (nodeRing b) b := by
  apply sub_eq_zero.mp
  change (Ideal.Quotient.mk _ (MvPolynomial.X 0) * Ideal.Quotient.mk _ (MvPolynomial.X 1) -
      Ideal.Quotient.mk _ (MvPolynomial.C b)) = 0
  rw [← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton (nodeRelation b))

theorem node_parameter_eq_zero (b : A) {k : Type*} [Field k] [Algebra A k]
    (ρ : nodeRing b →ₐ[A] k) (hx : ∀ i, ρ (nodeX b i) = 0) :
    algebraMap A k b = 0 := by
  rw [← ρ.commutes, ← nodeX_mul, map_mul, hx 0, zero_mul]

/-- At a point where both coordinates vanish, the two independent first-order
directions give a lift of that same residue homomorphism. -/
theorem node_first_jet (b : A) {k : Type*} [Field k] [Algebra A k]
    (ρ : nodeRing b →ₐ[A] k) (hx : ∀ i, ρ (nodeX b i) = 0) :
    ∃ j : nodeRing b →ₐ[A] FirstJet k,
      (residue.restrictScalars A).comp j = ρ ∧
        j (nodeX b 0) = epsX ∧ j (nodeX b 1) = epsY := by
  have hb := node_parameter_eq_zero b ρ hx
  have hb' : algebraMap A (FirstJet k) b = 0 := by
    rw [IsScalarTower.algebraMap_apply A k (FirstJet k), hb, map_zero]
  let t : Fin 2 → FirstJet k := ![epsX, epsY]
  let ψ : MvPolynomial (Fin 2) A →ₐ[A] FirstJet k := MvPolynomial.aeval t
  have hker : Ideal.span {nodeRelation b} ≤ RingHom.ker ψ.toRingHom := by
    rw [Ideal.span_le]
    apply Set.singleton_subset_iff.mpr
    change ψ (nodeRelation b) = 0
    simp [nodeRelation, ψ, t, eps_mul, hb']
  let j : nodeRing b →ₐ[A] FirstJet k :=
    Ideal.Quotient.liftₐ _ ψ (fun _ hp => hker hp)
  have hj (i : Fin 2) : j (nodeX b i) = t i := by
    change ψ (MvPolynomial.X i) = t i
    exact MvPolynomial.aeval_X _ _
  refine ⟨j, ?_, hj 0, hj 1⟩
  let q := Ideal.Quotient.mkₐ A (Ideal.span {nodeRelation b})
  have he : ((residue.restrictScalars A).comp j).comp q = ρ.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    change residue (j (nodeX b i)) = ρ (nodeX b i)
    rw [hj, hx]
    fin_cases i <;> rfl
  apply AlgHom.ext
  intro a
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective A _ a
  exact DFunLike.congr_fun he P

/-- An affine étale neighbourhood of the origin of a node cannot be smooth
over the base. The residue field is taken at the prime of the neighbourhood. -/
theorem parshin_node_obstruction (b : A)
    (B : CommRingCat) (h : nodeRing b →+* B) (w : PrimeSpectrum B)
    (he : h.Etale) (hs : (h.comp (algebraMap A (nodeRing b))).Smooth)
    (hw : ∀ i, h (nodeX b i) ∈ w.asIdeal) : False := by
  let : Algebra (nodeRing b) B := h.toAlgebra
  let : Algebra A B := (h.comp (algebraMap A (nodeRing b))).toAlgebra
  have : IsScalarTower A (nodeRing b) B :=
    IsScalarTower.of_algebraMap_eq' (R := A) (S := nodeRing b) (A := B) rfl
  have : Algebra.Etale (nodeRing b) B := he
  have : Algebra.Smooth A B := hs
  let k := w.asIdeal.ResidueField
  let : Algebra A k := ((algebraMap B k).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B k :=
    IsScalarTower.of_algebraMap_eq' (R := A) (S := B) (A := k) rfl
  let pt : B →ₐ[A] k := IsScalarTower.toAlgHom A B k
  let ρ := pt.comp (IsScalarTower.toAlgHom A (nodeRing b) B)
  have hx (i : Fin 2) : ρ (nodeX b i) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hw i)
  obtain ⟨j, hres, hjx, hjy⟩ := node_first_jet b ρ hx
  exact double_lift (nodeX b 0) (nodeX b 1) b (nodeX_mul b) pt
    (node_parameter_eq_zero b ρ hx) j (fun n => DFunLike.congr_fun hres n) hjx hjy

end

end ParshinNodeObstruction

namespace ParshinNodeDescent

open CategoryTheory AlgebraicGeometry ParshinNodeObstruction

/-- A smooth model has no point satisfying the frozen two-coordinate node
condition, for any value of the smoothing parameter. -/
theorem no_smooth_node {A : Type*} [CommRing A] {X : Scheme}
    (f : X ⟶ Spec (.of A)) [Smooth f] (y : X) (b : A) :
    ¬ ∃ (Y : Scheme) (u : Y ⟶ X) (v : Y ⟶ Spec (.of (nodeRing b))) (z : Y),
      Etale u ∧ Etale v ∧
      u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (nodeRing b))) ∧
      u z = y ∧ ∀ i, nodeX b i ∈ (v z).asIdeal :=
  parshin_no_etale_node_of_obstruction (algebraMap A (nodeRing b)) (nodeX b)
    (parshin_node_obstruction b) f y

end ParshinNodeDescent
