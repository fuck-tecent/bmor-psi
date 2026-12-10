import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceDerivations
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneCoords
import Mathlib.RingTheory.TensorProduct.MvPolynomial

open Algebra MvPolynomial
open scoped TensorProduct

namespace ParshinThickness.Surface
variable {A S E : Type} [CommRing A] [CommRing S] [CommRing E] [Algebra A S] [Algebra A E]

theorem etale_lTensor {B : Type} [CommRing B] [Algebra A B] (f : B →ₐ[A] S) (hf : f.Etale) :
    (Algebra.TensorProduct.lTensor (S := E) E f).Etale := by
  let : Algebra B (E ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  let : Algebra S (E ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
  algebraize [f.toRingHom, (Algebra.TensorProduct.lTensor (S := E) E f).toRingHom]
  let e : E ⊗[A] S ≃ₐ[E ⊗[A] B] (E ⊗[A] B) ⊗[B] S :=
    { __ := (Algebra.IsPushout.cancelBaseChangeAlg _ _ _ _ _).symm,
      commutes' x := AlgHom.congr_fun (Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor A B S E) x }
  exact Algebra.Etale.of_equiv e.symm

theorem etale_tensor_coordinates (u : Fin 2 → S) (hu : (aeval (R := A) u).Etale) :
    (aeval (R := E) (fun i => (1 : E) ⊗ₜ[A] u i)).Etale := by
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) A E).symm
  let f := Algebra.TensorProduct.lTensor (S := E) E (aeval (R := A) u)
  have eq : aeval (R := E) (fun i => (1 : E) ⊗ₜ[A] u i) = f.comp e.toAlgHom := by
    ext i
    simp [e,f]
  rw [eq]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.bijective) (etale_lTensor _ hu)

theorem etale_localized_coordinates (u : Fin 2 → S) (hu : (aeval (R := A) u).Etale) (t : S) :
    (aeval (R := A) (fun i => algebraMap S (Localization.Away t) (u i))).Etale := by
  let g := IsScalarTower.toAlgHom A S (Localization.Away t)
  have eq : aeval (R := A) (fun i => algebraMap S (Localization.Away t) (u i)) = g.comp (aeval u) := by
    ext i
    simp [g]
  rw [eq]
  exact RingHom.Etale.stableUnderComposition _ _ hu (RingHom.etale_algebraMap.mpr inferInstance)

theorem etale_translated_coordinates (u : Fin 2 → S) (hu : (aeval (R := A) u).Etale) (c : Fin 2 → A) :
    (aeval (R := A) (fun i => u i - algebraMap A S (c i))).Etale := by
  let f := aeval (R := A) (fun i => (X i : MvPolynomial (Fin 2) A) - C (c i))
  let g := aeval (R := A) (fun i => (X i : MvPolynomial (Fin 2) A) + C (c i))
  have hfg : f.comp g = AlgHom.id A _ := by ext; simp [f,g]
  have hgf : g.comp f = AlgHom.id A _ := by ext; simp [f,g]
  have hl : Function.LeftInverse g f := fun z => AlgHom.congr_fun hgf z
  have hr : Function.RightInverse g f := fun z => AlgHom.congr_fun hfg z
  have bij : Function.Bijective f := ⟨hl.injective, hr.surjective⟩
  have eq : aeval (R := A) (fun i => u i - algebraMap A S (c i)) = (aeval u).comp f := by
    ext i
    simp [f]
  rw [eq]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective bij) hu

end ParshinThickness.Surface
