import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Differential

namespace PsiFibre.Model
open CategoryTheory AlgebraicGeometry PsiFibreCoordinates
noncomputable section
local instance : IsIntegral L := line_integral ℚ
local instance : Algebra Base K := (π.stalkMap (genericPoint L)).hom.toAlgebra

def jacobianOpen (U : L.Opens) (e : K) : Prop :=
  ∃ (V : S.Opens) (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint L ∈ U),
    IsAffineOpen U ∧ IsAffineOpen V ∧
    (let A := Γ(S,V)
     let B := Γ(L,U)
     letI _ : Algebra A B := (π.appLE V U h).hom.toAlgebra
     ∃ δ : Derivation A B B, (∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n+1)) (Fin n)),
       ∀ p, δ (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val
         ((Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p P.relation i)).det)) ∧
       Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ)) ∧
       ∀ a, KaehlerDifferential.D Base K (L.presheaf.germ U _ g a) =
         (L.presheaf.germ U _ g (δ a) : K) • (e • θ))

theorem jacobian_chart (A' : PolyChart ℚ L) (e : K) (he : KaehlerDifferential.D Base K A'.t = e • θ) :
    jacobianOpen A'.U e := by
  let _ := chartAlgebra A'
  have h := chartJacobian (chartAlg A')
  refine ⟨⊤,by simp,A'.eta_mem,A'.affineU,isAffineOpen_top S,chartDerivation (chartAlg A'),h.1,h.2,?_⟩
  intro a
  exact (localDifferential A' a).trans (congrArg (fun x => (genHom A' (chartDerivation (chartAlg A') a) : K) • x) he)

theorem dualizing (y : L) : ∃ U e, y ∈ U ∧ jacobianOpen U e ∧ ∀ w ∈ U, UA w (e / c w) := by
  by_cases h : y ∈ A₀.U
  · exact ⟨A₀.U,1,h,jacobian_chart A₀ 1 (one_smul K θ).symm,fun _ => c_finite⟩
  · refine ⟨A₁.U,-v^2,other_chart h,jacobian_chart A₁ _ ?_,fun _ => c_recip⟩
    rw [reciprocal_t]
    exact Derivation.leibniz_inv _ _

theorem connected : GeometricallyConnected π := by
  rw [geometricallyConnected_iff]
  intro F _ g Y i hy sq
  have : IsIntegral Y := (line_geometricallyIntegral _).geometrically_isIntegral g i hy sq
  infer_instance

end
end PsiFibre.Model
