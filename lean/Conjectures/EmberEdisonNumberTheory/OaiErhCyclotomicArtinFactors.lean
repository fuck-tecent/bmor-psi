import Mathlib
import Main
import Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis
import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerFactors
import Conjectures.EmberEdisonNumberTheory.OaiErhArtinEulerFactors
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original module ExtendedRiemannHypothesis/FormalConjectures.
SPDX-License-Identifier: Apache-2.0. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Artin.Cyclotomic

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith NumberField Filter
open scoped Topology Classical

open DirichletCharacter IsCyclotomicExtension

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

section Cyclotomic

variable {F : Type} [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]

/-- The one-dimensional representation attached to a Dirichlet character. -/
def cyclotomicRep (χ : DirichletCharacter ℂ q) (F : Type) [Field F]
    [NumberField F] [IsCyclotomicExtension {q} ℚ F] : Representation ℂ Gal(F/ℚ) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (χ.toMonoidHom.comp (Units.coeHom _ |>.comp ((zeta_spec q ℚ F).autToPow ℚ)))

/-- For a rational prime `p` not dividing `q`, arithmetic Frobenius acts on the
`q`-th roots of unity by raising to the power `p`. -/
private lemma frobenius_pow (v : FinPlace ℚ) (w : FinPlace F)
    [hw : w.asIdeal.LiesOver v.asIdeal] (hp : ¬v.resPrime.val ∣ q)
    (g : Gal(F/ℚ)) (hg : IsArithFrobAt (𝓞 ℚ) g w.asIdeal) :
    ((zeta_spec q ℚ F).autToPow ℚ g : ZMod q) = v.resPrime.val := by
  have hn : (q : 𝓞 F) ∉ w.asIdeal := by
    simpa only [← FinPlace.natCast_mem v, Ideal.mem_of_liesOver w.asIdeal v.asIdeal,
      map_natCast] using hp
  have hz := zeta_spec q ℚ F
  have he := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hg
    hz.toInteger_isPrimitiveRoot.pow_eq_one hn
  rw [← hw.over, ← Ideal.absNorm_eq_natCard] at he
  change g • hz.toInteger = hz.toInteger ^ v.asIdeal.absNorm at he
  rw [v.absNorm_of_rank_one (Module.finrank_self ℚ)] at he
  have hpow : g (zeta q ℚ F) = zeta q ℚ F ^ v.resPrime.val := by
    exact congrArg (algebraMap (𝓞 F) F) he |>.trans (map_pow _ _ _)
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hz.autToPow_spec ℚ g, hpow, ZMod.val_natCast, ← pow_eq_pow_mod _ hz.pow_eq_one]

lemma eulerFactor [IsGalois ℚ F] {D : FinitePrime ℚ → ℂ → ℂ}
    (hD : HasArtinEulerFactors (cyclotomicRep χ F) D)
    (v : FinPlace ℚ) (hp : ¬v.resPrime.val ∣ q) (s : ℂ) :
    D v s = 1 - χ v.resPrime.val * (v.resPrime.val : ℂ) ^ (-s) := by
  obtain ⟨w, hw⟩ := hD.exists_prime v
  obtain ⟨g, hg⟩ := hD.exists_frobenius w
  have hpow := frobenius_pow v w hp g hg
  -- Multiplying Frobenius by an inertia element leaves its action on roots unchanged.
  have htop : inertiaInvariants (cyclotomicRep χ F) w = ⊤ := by
    refine top_unique fun x _ => ?_
    intro i
    have hi : IsArithFrobAt (𝓞 ℚ) (i.val * g) w.asIdeal := by
      intro y
      change (i.val * g) • y - y ^ Nat.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) ∈ w.asIdeal
      rw [mul_smul, ← sub_add_sub_cancel _ (g • y)]
      exact w.asIdeal.add_mem ((Ideal.mem_inertia.mp i.property) (g • y)) (hg y)
    have he : i.val * g = g := (zeta_spec q ℚ F).autToPow_injective ℚ
      (Units.ext ((frobenius_pow v w hp _ hi).trans hpow.symm))
    change cyclotomicRep χ F i.val x = x
    rw [mul_right_cancel (he.trans (one_mul g).symm), map_one]
    rfl
  obtain ⟨h, hformula⟩ := hD.formula v w hw g hg
  have hdim : Module.finrank ℂ (inertiaInvariants (cyclotomicRep χ F) w) = 1 := by
    rw [htop, finrank_top, Module.finrank_self]
  have hres : (cyclotomicRep χ F g).restrict h =
      χ v.resPrime.val • (1 : Module.End ℂ (inertiaInvariants (cyclotomicRep χ F) w)) := by
    rw [← hpow]
    rfl
  have hsub (a : ℂ) (f : Module.End ℂ (inertiaInvariants (cyclotomicRep χ F) w)) :
      f - a • f = (1 - a) • f := by
    simpa only [one_smul] using (sub_smul (1 : ℂ) a f).symm
  rw [hformula, hres, v.absNorm_of_rank_one (Module.finrank_self ℚ),
    smul_smul, hsub, LinearMap.det_smul, hdim, pow_one, map_one, mul_one, mul_comm]

end Cyclotomic

end OAI.NumberTheory.Transcendence.Artin.Cyclotomic

theorem Conjectures.EmberEdisonNumberTheory.OaiErhCyclotomicArtinFactors :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      let F := CyclotomicField q ℚ
      letI : IsCyclotomicExtension {q} ℚ F := CyclotomicField.isCyclotomicExtension q ℚ
      letI : IsGalois ℚ F := IsCyclotomicExtension.isGalois {q} ℚ F
      let ρ : Representation ℂ Gal(F/ℚ) ℂ :=
        (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
          (χ.toMonoidHom.comp (Units.coeHom _ |>.comp
            ((IsCyclotomicExtension.zeta_spec q ℚ F).autToPow ℚ)))
      ∃ D, OAI.NumberTheory.ExtendedRiemannHypothesis.HasArtinEulerFactors ρ D ∧
        ∀ v : OAI.NumberTheory.Transcendence.Arith.FinPlace ℚ, ¬ v.resPrime.val ∣ q → ∀ s : ℂ,
          D v s = 1 - χ v.resPrime.val * (v.resPrime.val : ℂ) ^ (-s)) := by
  intro q _ χ
  dsimp only
  let F := CyclotomicField q ℚ
  letI : IsCyclotomicExtension {q} ℚ F := CyclotomicField.isCyclotomicExtension q ℚ
  letI : IsGalois ℚ F := IsCyclotomicExtension.isGalois {q} ℚ F
  let ρ := OAI.NumberTheory.Transcendence.Artin.Cyclotomic.cyclotomicRep χ F
  obtain ⟨D, hD, _⟩ := Conjectures.EmberEdisonNumberTheory.OaiErhArtinEulerFactors ℚ F ℂ ρ
  exact ⟨D, hD, fun v hv s => OAI.NumberTheory.Transcendence.Artin.Cyclotomic.eulerFactor hD v hv s⟩
