import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerFactors

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Uniqueness.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

open Filter
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

theorem meromorphic_euler_unique
    {ι : Type*} [DecidableEq ι] (D : ι → ℂ → ℂ) (S : Finset ι) (L L' : ℂ → ℂ)
    (hL : MeromorphicNFOn L Set.univ) (hL' : MeromorphicNFOn L' Set.univ)
    (h : ∀ s : ℂ, 1 < s.re → HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L s))
    (h' : ∀ s : ℂ, 1 < s.re → HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L' s)) :
    L = L' := by
  have hr : ∀ᶠ s : ℂ in 𝓝[≠] 2, 1 < s.re :=
    eventually_nhdsWithin_of_eventually_nhds
      (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num)))
  have he : L =ᶠ[𝓝[≠] 2] L' := hr.mono fun s hs => (h s hs).unique (h' s hs)
  have hzero : meromorphicOrderAt (L - L') (2 : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr
      (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using he)
  funext x
  have hx : meromorphicOrderAt (L - L') x = ⊤ := by
    by_contra hn
    exact (hL.meromorphicOn.sub hL'.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ x) (Set.mem_univ (2 : ℂ)) hn hzero
  have hex : L =ᶠ[𝓝[≠] x] L' := by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp hx
  exact (((hL (Set.mem_univ x)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hL' (Set.mem_univ x))).mp hex).eq_of_nhds

end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K]
variable {D D' : FinitePrime K → ℂ → ℂ}

theorem HasHeckeEulerFactors.unique {χ : HeckeCharacter K}
    (h : HasHeckeEulerFactors χ D) (h' : HasHeckeEulerFactors χ D') : D = D' := by
  funext v s
  obtain ⟨x, hx⟩ := h.exists_uniformizer v
  rw [h.formula v x hx, h'.formula v x hx]

theorem HasArtinEulerFactors.unique
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gal(F/K) V}
    (h : HasArtinEulerFactors ρ D) (h' : HasArtinEulerFactors ρ D') : D = D' := by
  funext v s
  obtain ⟨w, hw⟩ := h.exists_prime v
  obtain ⟨g, hg⟩ := h.exists_frobenius w
  obtain ⟨_, hD⟩ := h.formula v w hw g hg
  obtain ⟨_, hD'⟩ := h'.formula v w hw g hg
  rw [hD, hD']

end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open scoped Classical

theorem IsLFunction.unique {K : Type} [Field K] [NumberField K]
    {D : FinitePrime K → ℂ → ℂ} {S : Finset (FinitePrime K)} {L L' : ℂ → ℂ}
    (h : IsLFunction D S L) (h' : IsLFunction D S L') : L = L' :=
  meromorphic_euler_unique D S L L' h.nf h'.nf h.euler h'.euler

end OAI.NumberTheory.ExtendedRiemannHypothesis
