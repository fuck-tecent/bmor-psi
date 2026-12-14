import Mathlib
import Main
import Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis
import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerFactors
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2
import Conjectures.EmberEdisonNumberTheory.OaiErhCyclotomicArtinFactors

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original module ExtendedRiemannHypothesis/FormalConjectures.
SPDX-License-Identifier: Apache-2.0. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Artin.Cyclotomic

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith NumberField Filter DirichletCharacter IsCyclotomicExtension
open scoped Topology Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem regularOffLine (hArtin : ArtinCriticalStrip) (hne : χ ≠ 1) : RegularOffCriticalLine χ.LFunction := by
  let F := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ F := by
    exact CyclotomicField.isCyclotomicExtension q ℚ
  let := IsCyclotomicExtension.isGalois {q} ℚ F
  obtain ⟨D, hD, h⟩ := hArtin ℚ F ℂ (cyclotomicRep χ F)
  let e : FinPlace ℚ ≃ Nat.Primes := Equiv.ofBijective FinPlace.resPrime
    ⟨FinPlace.rat_resPrime_injective, FinPlace.resPrime_surjective⟩
  let S := q.primeFactors.preimage (fun v : FinPlace ℚ => v.resPrime.val)
    (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨L, hL, hreg⟩ := h S
  suffices L = χ.LFunction by rwa [← this]
  refine Thesis.meroNF_ext (x := 2) hL.nf
    (fun s _ => ((differentiable_LFunction hne).analyticAt s).meromorphicNFAt) ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  have hright : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hright] with s hs
  rw [LFunction_eq_LSeries χ hs]
  refine (hL.euler s hs).unique
    ((e.hasProd_iff.mpr (χ.LSeries_eulerProduct_hasProd hs)).congr_fun ?_)
  intro v
  change (if v ∈ S then 1 else (D v s)⁻¹) =
    (1 - χ v.resPrime.val * (v.resPrime.val : ℂ) ^ (-s))⁻¹
  have hv : v ∈ S ↔ v.resPrime.val ∣ q := by
    refine Finset.mem_preimage.trans ?_
    exact Nat.mem_primeFactors.trans
      ⟨fun h => h.2.1, fun h => ⟨v.resPrime.property, h, NeZero.ne q⟩⟩
  by_cases hp : v.resPrime.val ∣ q
  · have hnu : ¬ IsUnit (v.resPrime.val : ZMod q) := by
      rwa [ZMod.isUnit_iff_coprime, v.resPrime.property.coprime_iff_not_dvd, not_not]
    rw [ite_eq_left (hv.mpr hp), χ.map_nonunit hnu, zero_mul, sub_zero, inv_one]
  · rw [ite_eq_right (mt hv.mp hp), eulerFactor hD v hp]

end OAI.NumberTheory.Transcendence.Artin.Cyclotomic

theorem Conjectures.EmberEdisonNumberTheory.OaiErhDirichletArtinComparison :
    (OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinCriticalStrip →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        OAI.NumberTheory.ExtendedRiemannHypothesis.RegularOffCriticalLine χ.LFunction) := by
  intro hArtin q _ χ hχ
  exact OAI.NumberTheory.Transcendence.Artin.Cyclotomic.regularOffLine hArtin hχ
