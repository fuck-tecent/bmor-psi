import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.LocalAlgebra.InvertibleIdealLocal
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.LocalAlgebra.TensorIdealInclusion

namespace OAI


namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

def idealPowerInclusion (J : LineBundle X) (ι : J.sheaf ⟶ O X) :
    ∀ n : ℕ, (J.pow n).sheaf ⟶ O X
  | 0 => 𝟙 _
  | n+1 => tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n

lemma idealPowerInclusion_mono (J : LineBundle X) (ι : J.sheaf ⟶ O X) [Mono ι]
    (n : ℕ) : Mono (idealPowerInclusion J ι n) := by
  induction n with
  | zero => change Mono (𝟙 (O X)); infer_instance
  | succ n ih =>
    let := ih
    let := tensorInclusion_mono J (J.pow n) ι
    change Mono (tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n)
    infer_instance

def idealPowerFrame (J : LineBundle X) (U : X.Opens)
    (e : J.sheaf.restrict U.ι ≅ O U.toScheme) :
    ∀ n : ℕ, (J.pow n).sheaf.restrict U.ι ≅ O U.toScheme
  | 0 => Scheme.Modules.restrictUnitIso U.ι
  | n+1 => tensorFrame J (J.pow n) U e (idealPowerFrame J U e n)

def affineMapCoefficient {M N : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme) (a : M ⟶ N) : Γ(X,U.1) :=
  U.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map a ≫ f.hom))

lemma affineMapCoefficient_comp {M N P : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme)
    (g : P.restrict U.1.ι ≅ O U.1.toScheme) (a : M ⟶ N) (b : N ⟶ P) :
    affineMapCoefficient U e g (a ≫ b) =
      affineMapCoefficient U e f a * affineMapCoefficient U f g b := by
  unfold affineMapCoefficient
  rw [← map_mul,← endValue_comp]
  simp only [Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

private lemma affineMapCoefficient_id {M : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme) :
    affineMapCoefficient U e e (𝟙 M) = 1 := by
  simp only [affineMapCoefficient]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, endValue_id, map_one]

lemma idealPowerInclusion_ideal (J : LineBundle X) (ι : J.sheaf ⟶ O X)
    (U : X.affineOpens) (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) (n : ℕ) :
    Ideal.span (Set.singleton (affineMapCoefficient U (idealPowerFrame J U.1 e n)
      (Scheme.Modules.restrictUnitIso U.1.ι) (idealPowerInclusion J ι n))) =
      (Ideal.span (Set.singleton (affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) ι)))^n := by
  induction n with
  | zero =>
    simp only [idealPowerFrame, idealPowerInclusion]
    exact (congrArg (fun r : Γ(X,U.1) => Ideal.span {r})
      (affineMapCoefficient_id U (Scheme.Modules.restrictUnitIso U.1.ι))).trans (by simp)
  | succ n ih =>
    change Ideal.span (Set.singleton (affineMapCoefficient U (tensorFrame J (J.pow n) U.1 e (idealPowerFrame J U.1 e n))
      (Scheme.Modules.restrictUnitIso U.1.ι) (tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n))) = _
    let frame := idealPowerFrame J U.1 e n
    let tensor := tensorInclusion J (J.pow n) ι
    let incl := idealPowerInclusion J ι n
    let sourceFrame := tensorFrame J (J.pow n) U.1 e frame
    let unitFrame := Scheme.Modules.restrictUnitIso U.1.ι
    let a : Γ(X,U.1) := affineMapCoefficient U sourceFrame frame tensor
    let b : Γ(X,U.1) := affineMapCoefficient U frame unitFrame incl
    let s : Γ(X,U.1) := affineMapCoefficient U e unitFrame ι
    have ha : Ideal.span ({a} : Set Γ(X,U.1)) = Ideal.span ({s} : Set Γ(X,U.1)) :=
      tensor_inclusion_ideal J (J.pow n) ι U e frame
    have hb : Ideal.span ({b} : Set Γ(X,U.1)) = (Ideal.span ({s} : Set Γ(X,U.1))) ^ n := ih
    have hab : affineMapCoefficient U sourceFrame unitFrame (tensor ≫ incl) = a * b :=
      affineMapCoefficient_comp U sourceFrame frame unitFrame tensor incl
    calc
      _ = Ideal.span ({a * b} : Set Γ(X,U.1)) :=
        congrArg (fun r : Γ(X,U.1) => Ideal.span ({r} : Set Γ(X,U.1))) hab
      _ = Ideal.span ({a} : Set Γ(X,U.1)) * Ideal.span ({b} : Set Γ(X,U.1)) :=
        (Ideal.span_singleton_mul_span_singleton a b).symm
      _ = Ideal.span ({s} : Set Γ(X,U.1)) * (Ideal.span ({s} : Set Γ(X,U.1))) ^ n :=
        congrArg₂ (· * ·) ha hb
      _ = _ := (pow_succ' _ _).symm

end
end PiExponentSeshadri.Geometry

end OAI
