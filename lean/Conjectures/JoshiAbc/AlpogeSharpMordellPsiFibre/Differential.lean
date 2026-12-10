import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Ampleness
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.JacobianChart

namespace PsiFibre.Model
open CategoryTheory AlgebraicGeometry PsiFibreCoordinates
noncomputable section
local instance : IsIntegral L := line_integral ℚ
abbrev K := L.functionField
abbrev Base := S.presheaf.stalk (π (genericPoint L))
abbrev Top := Γ(S,⊤)
local instance : Algebra Base K := (π.stalkMap (genericPoint L)).hom.toAlgebra

def baseIso : Base ≅ CommRingCat.of ℚ :=
  eqToIso (congrArg (fun x : S => S.presheaf.stalk x) (Subsingleton.elim _ (IsLocalRing.closedPoint ℚ))) ≪≫
    AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℚ)

def topRat : Top ≃+* ℚ := (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv

theorem outOfRat {R B : Type*} [CommRing R] [CommRing B] (e : R ≃+* ℚ) (f g : R →+* B) : f = g := by
  ext x
  obtain ⟨a,rfl⟩ := e.symm.surjective x
  exact congrArg (fun m : ℚ →+* B => m a) (RingHom.ext_rat (f.comp e.symm.toRingHom) (g.comp e.symm.toRingHom))

def θ := KaehlerDifferential.D Base K t

theorem theta_ne : θ ≠ 0 := by
  let _ : SmoothOfRelativeDimension 1 π := line_smooth _
  let _ : GeometricallyIntegral π := line_geometricallyIntegral _
  let _ : Algebra ℚ K := A ℚ L π
  let _ : Algebra Base ℚ := baseIso.hom.hom.toAlgebra
  have : IsScalarTower Base ℚ K := IsScalarTower.of_algebraMap_eq' (outOfRat baseIso.commRingCatIsoToRingEquiv _ _)
  intro hz
  have zero : KaehlerDifferential.D ℚ K t = 0 := by
    have H := congrArg (KaehlerDifferential.map Base ℚ K K) hz
    simpa only [θ, KaehlerDifferential.map_D,Algebra.algebraMap_self_apply,map_zero] using H
  obtain ⟨w,_,hw,_⟩ := (PsiFibrePluriRank.B4a_toFF ℚ L π).1.sep
  apply hw
  let u := (fieldChart ℚ).hom w
  have eq : A₀.value u.num / A₀.value u.denom = w :=
    (map_div₀ (fieldChart ℚ).inv.hom _ _).symm.trans
      ((congrArg (fun k => (fieldChart ℚ).inv k) u.num_div_denom).trans
        ((fieldChart ℚ).commRingCatIsoToRingEquiv.symm_apply_apply _))
  have zp (p : Polynomial ℚ) : KaehlerDifferential.D ℚ K (A₀.value p) = 0 := by
    rw [value_eval]
    change KaehlerDifferential.D ℚ K (Polynomial.aeval t p) = 0
    rw [Derivation.map_aeval,zero,smul_zero]
  rw [← eq,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,zp,zp,smul_zero,smul_zero,smul_zero,add_zero]

theorem polynomialChain {A' O H : Type*} [CommRing A'] [CommRing O] [Field H] [Algebra O H]
    (ρ : MvPolynomial (Fin 1) A' →+* H)
    (hc : ∀ a, ∃ o : O, ρ (MvPolynomial.C a) = algebraMap O H o)
    (p : MvPolynomial (Fin 1) A') :
    KaehlerDifferential.D O H (ρ p) =
      ρ (MvPolynomial.pderiv 0 p) • KaehlerDifferential.D O H (ρ (MvPolynomial.X 0)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨o,ho⟩ := hc a
    rw [ho,Derivation.map_algebraMap,MvPolynomial.pderiv_C,map_zero,zero_smul]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_smul]
  | mul_X p j hp =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [map_mul,Derivation.leibniz,hp,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X_self,
      mul_one,map_add,map_mul,add_smul,smul_smul]
    simp only [mul_comm,add_comm]

abbrev B (A' : PolyChart ℚ L) := Γ(L,A'.U)
abbrev genHom (A' : PolyChart ℚ L) : B A' ⟶ K := L.presheaf.germ A'.U _ A'.eta_mem
abbrev chartAlgebra (A' : PolyChart ℚ L) : Algebra Top (B A') :=
  (π.appLE ⊤ A'.U (by simp)).hom.toAlgebra

def chartRing (A' : PolyChart ℚ L) : MvPolynomial (Fin 1) Top ≃+* B A' :=
  ((MvPolynomial.mapEquiv (Fin 1) topRat).trans
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv).trans A'.sections.commRingCatIsoToRingEquiv

def chartAlg (A' : PolyChart ℚ L) : letI _ := chartAlgebra A'
    MvPolynomial (Fin 1) Top ≃ₐ[Top] B A' := by
  let _ := chartAlgebra A'
  refine { __ := chartRing A', commutes' := ?_ }
  intro a
  exact congrArg (fun m : Top →+* B A' => m a)
    (outOfRat topRat ((chartRing A').toRingHom.comp MvPolynomial.C) (algebraMap Top (B A')))

theorem chart_variable (A' : PolyChart ℚ L) :
    genHom A' (chartAlg A' (MvPolynomial.X 0)) = A'.t := by
  have he : chartAlg A' (MvPolynomial.X 0) = A'.sections.hom Polynomial.X := by
    change A'.sections.hom ((MvPolynomial.uniqueAlgEquiv ℚ (Fin 1))
      ((MvPolynomial.map topRat.toRingHom) (MvPolynomial.X 0))) = _
    rw [MvPolynomial.map_X,MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_X]
  rw [he]
  apply A'.fieldIso.commRingCatIsoToRingEquiv.injective
  have hv := congrArg (fun m : CommRingCat.of (Polynomial ℚ) ⟶ CommRingCat.of (RatFunc ℚ) => m Polynomial.X) A'.sections_generic
  exact hv.trans (A'.fieldIso.commRingCatIsoToRingEquiv.apply_symm_apply _).symm

theorem localDifferential (A' : PolyChart ℚ L) (a : B A') :
    letI _ := chartAlgebra A'
    KaehlerDifferential.D Base K (genHom A' a) =
      genHom A' (chartDerivation (chartAlg A') a) • KaehlerDifferential.D Base K A'.t := by
  let _ := chartAlgebra A'
  let e := chartAlg A'
  let ρ := (genHom A').hom.comp e.toRingHom
  let coeff := baseIso.symm.commRingCatIsoToRingEquiv.toRingHom.comp topRat.toRingHom
  have eq := outOfRat topRat (ρ.comp MvPolynomial.C) ((algebraMap Base K).comp coeff)
  obtain ⟨p,rfl⟩ := e.surjective a
  rw [chartDerivation_apply, ← chart_variable A']
  exact polynomialChain ρ (fun b => ⟨coeff b,congrArg (fun m : Top →+* K => m b) eq⟩) p

end
end PsiFibre.Model
