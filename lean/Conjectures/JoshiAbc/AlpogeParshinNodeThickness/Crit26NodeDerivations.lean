import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Scout25NoNode
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26EtaleDerivations
import Mathlib.Algebra.MvPolynomial.Derivation

open GoldbachNode
namespace ParshinNodeThickness

variable {R P M : Type*} [CommRing R] [CommRing P] [Algebra R P] [AddCommGroup M]
  [Module R M] [Module P M] [IsScalarTower R P M]

noncomputable def descendDerivation (I : Ideal P)
    [Module (P ⧸ I) M] [IsScalarTower P (P ⧸ I) M] [IsScalarTower R (P ⧸ I) M]
    (d : Derivation R P M) (h : ∀ p ∈ I, d p = 0) : Derivation R (P ⧸ I) M where
  toLinearMap := (I.restrictScalars R).liftQ d.toLinearMap (fun p hp => h p hp)
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' x y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change d (x*y) = Ideal.Quotient.mk I x • d y + Ideal.Quotient.mk I y • d x
    rw [d.leibniz]
    exact congrArg₂ (· + ·) (IsScalarTower.algebraMap_smul (P ⧸ I) x (d y)).symm
      (IsScalarTower.algebraMap_smul (P ⧸ I) y (d x)).symm

theorem node_derivative_coordinates_injective (b : R) (B : Type*) [CommRing B]
    [Algebra R B] [Algebra (NodeRing b) B] [IsScalarTower R (NodeRing b) B] :
    Function.Injective (fun d : Derivation R (NodeRing b) B => fun i => d (coord b i)) := by
  let P := MvPolynomial (Fin 2) R
  let := ((algebraMap (NodeRing b) B).comp (Ideal.Quotient.mk (nodeIdeal b))).toAlgebra
  have : IsScalarTower P (NodeRing b) B :=
    IsScalarTower.of_algebraMap_eq' (R := P) (S := NodeRing b) (A := B) rfl
  have : IsScalarTower R P B := .of_algebraMap_eq (fun r => IsScalarTower.algebraMap_apply R (NodeRing b) B r)
  intro d e h
  have hde : d.compAlgebraMap P = e.compAlgebraMap P :=
    MvPolynomial.derivation_ext (fun i => congrFun h i)
  ext x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun hde p

theorem node_derivative_coordinates_surjective_at_crossing (b : R) (B : Type*) [CommRing B]
    [Algebra R B] [Algebra (NodeRing b) B] [IsScalarTower R (NodeRing b) B]
    (hc : ∀ i, algebraMap (NodeRing b) B (coord b i) = 0) :
    Function.Surjective (fun d : Derivation R (NodeRing b) B => fun i => d (coord b i)) := by
  intro v
  let P := MvPolynomial (Fin 2) R
  let := ((algebraMap (NodeRing b) B).comp (Ideal.Quotient.mk (nodeIdeal b))).toAlgebra
  have : IsScalarTower P (NodeRing b) B :=
    IsScalarTower.of_algebraMap_eq' (R := P) (S := NodeRing b) (A := B) rfl
  have : IsScalarTower R P B := .of_algebraMap_eq (fun r => IsScalarTower.algebraMap_apply R (NodeRing b) B r)
  let d := MvPolynomial.mkDerivation R v
  let g : P := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b
  have hg : algebraMap P B g = 0 := by
    change algebraMap (NodeRing b) B (Ideal.Quotient.mk _ g) = 0
    rw [show Ideal.Quotient.mk (nodeIdeal b) g = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hdg : d g = 0 := by
    have hx (i : Fin 2) : algebraMap P B (MvPolynomial.X i) = 0 := hc i
    change d (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b) = 0
    rw [map_sub, d.leibniz]
    simp [Algebra.smul_def, d]
    rw [hx 0, hx 1, zero_mul, zero_mul, zero_add]
  have hd : ∀ p ∈ nodeIdeal b, d p = 0 := by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    change d (g * q) = 0
    rw [d.leibniz, Algebra.smul_def g, hg, hdg, zero_mul, smul_zero, add_zero]
  refine ⟨descendDerivation _ d hd, ?_⟩
  funext i
  exact MvPolynomial.mkDerivation_X R v i

end ParshinNodeThickness
