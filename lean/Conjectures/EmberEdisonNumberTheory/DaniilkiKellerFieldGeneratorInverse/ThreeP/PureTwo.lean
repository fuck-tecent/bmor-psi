import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Zeta
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/PureTwo.lean
-/

open Polynomial

namespace RationalFibre.ThreeP

variable {k : Type*} [Field k] {E : Type*} [Field E] [Algebra k E]

 
theorem ev_injective_of_algInd {u t : E}
    (hAI : AlgebraicIndependent k (fun o : Option Unit => o.elim t (fun _ => u))) :
    Function.Injective (ev k u t) := by
  set g : Option Unit → E := fun o => o.elim t (fun _ => u) with hg
  let φin : k[X] →+* MvPolynomial (Option Unit) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none)
  let φ : k[X][X] →+* MvPolynomial (Option Unit) k :=
    Polynomial.eval₂RingHom φin (MvPolynomial.X (some ()))
  let ψ : MvPolynomial (Option Unit) k →+* k[X][X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun o => o.elim (Polynomial.C Polynomial.X) (fun _ => Polynomial.X))
  have hψφ : ψ.comp φ = RingHom.id _ := by
    have hin : (ψ.comp φ).comp Polynomial.C = Polynomial.C := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [φ, φin, ψ]
      · simp [φ, φin, ψ]
    apply Polynomial.ringHom_ext
    · intro b
      simpa using RingHom.congr_fun hin b
    · simp [φ, ψ]
  have hev : (ev k u t) = (MvPolynomial.aeval g).toRingHom.comp φ := by
    have hin : (ev k u t).comp Polynomial.C =
        ((MvPolynomial.aeval g).toRingHom.comp φ).comp Polynomial.C := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [φ, φin, g, ev, evT]
      · simp [φ, φin, g, ev, evT]
    apply Polynomial.ringHom_ext
    · intro b
      exact RingHom.congr_fun hin b
    · simp [φ, g, ev]
  have hai := algebraicIndependent_iff_injective_aeval.mp hAI
  intro R S h
  have h1 : MvPolynomial.aeval g (φ R) = MvPolynomial.aeval g (φ S) := by
    have e1 := RingHom.congr_fun hev R
    have e2 := RingHom.congr_fun hev S
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
    rw [← e1, ← e2, h]
  have h2 := congrArg ψ (hai h1)
  have e3 := RingHom.congr_fun hψφ R
  have e4 := RingHom.congr_fun hψφ S
  simp only [RingHom.comp_apply, RingHom.id_apply] at e3 e4
  rw [e3, e4] at h2
  exact h2

 
theorem isPureTwo_of_transcendental {u t : E} (hu : Transcendental k u)
    (ht : Transcendental (IntermediateField.adjoin k ({u} : Set E)) t)
    (htop : IntermediateField.adjoin k ({u, t} : Set E) = ⊤) : IsPureTwo k u t := by
  have ht' : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => u)) t := by
    rw [Set.range_const]
    exact Transcendental.of_tower_top_of_subalgebra_le
      (IntermediateField.algebra_adjoin_le_adjoin k _) ht
  have hAI : AlgebraicIndependent k (fun o : Option Unit => o.elim t (fun _ => u)) :=
    AlgebraicIndependent.option_iff.mpr ⟨algebraicIndependent_unique_type_iff.mpr hu, ht'⟩
  have hinj := ev_injective_of_algInd hAI
  exact ⟨hinj, gen_of_adjoin hinj htop⟩

end RationalFibre.ThreeP
