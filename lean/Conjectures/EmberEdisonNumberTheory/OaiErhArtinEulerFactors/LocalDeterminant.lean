import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiErhEulerUniqueness.EulerFactors
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Artin.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

open NumberField
open scoped Pointwise

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section

section Invariants

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)

private abbrev fixed (U : Subgroup G) : Submodule ℂ V :=
  Representation.invariants (ρ.comp U.subtype)

private theorem action_mul (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

private theorem fixed_conjugate {U W : Subgroup G} (τ : G)
    (hw : W = U.map (MulAut.conj τ)) {x : V} (hx : x ∈ fixed ρ U) :
    ρ τ x ∈ fixed ρ W := by
  intro u
  have hmem : (u : G) ∈ U.map (MulAut.conj τ) := hw ▸ u.property
  obtain ⟨v, hv, he⟩ := hmem
  have hcomm : (u : G) * τ = τ * v := by
    rw [← he]
    simp [MulAut.conj_apply, mul_assoc]
  change ρ (u : G) (ρ τ x) = ρ τ x
  rw [← action_mul, hcomm, action_mul]
  exact congrArg (ρ τ) (hx ⟨v, hv⟩)

private def fixedEquiv {U W : Subgroup G} (τ : G)
    (hw : W = U.map (MulAut.conj τ)) (hu : U = W.map (MulAut.conj τ⁻¹)) :
    (fixed ρ U) ≃ₗ[ℂ] (fixed ρ W) where
  toFun x := ⟨ρ τ x, fixed_conjugate ρ τ hw x.property⟩
  invFun x := ⟨ρ τ⁻¹ x, fixed_conjugate ρ τ⁻¹ hu x.property⟩
  left_inv x := by
    apply Subtype.ext
    change ρ τ⁻¹ (ρ τ x) = x.val
    rw [← action_mul, inv_mul_cancel, map_one]
    rfl
  right_inv x := by
    apply Subtype.ext
    change ρ τ (ρ τ⁻¹ x) = x.val
    rw [← action_mul, mul_inv_cancel, map_one]
    rfl
  map_add' x y := Subtype.ext ((ρ τ).map_add x y)
  map_smul' a x := Subtype.ext ((ρ τ).map_smul a x)

private theorem det_restrict_conj {U W : Subgroup G} (τ g : G)
    (hw : W = U.map (MulAut.conj τ)) (hu : U = W.map (MulAut.conj τ⁻¹))
    (hg : ∀ x ∈ fixed ρ U, ρ g x ∈ fixed ρ U)
    (hg' : ∀ x ∈ fixed ρ W, ρ (τ * g * τ⁻¹) x ∈ fixed ρ W) (z : ℂ) :
    LinearMap.det ((1 : Module.End ℂ (fixed ρ W)) - z • (ρ (τ * g * τ⁻¹)).restrict hg') =
      LinearMap.det ((1 : Module.End ℂ (fixed ρ U)) - z • (ρ g).restrict hg) := by
  let e := fixedEquiv ρ τ hw hu
  let f : Module.End ℂ (fixed ρ U) := 1 - z • (ρ g).restrict hg
  let f' : Module.End ℂ (fixed ρ W) := 1 - z • (ρ (τ * g * τ⁻¹)).restrict hg'
  have intertwines (x : fixed ρ U) : f' (e x) = e (f x) := by
    have heval : (ρ (τ * g * τ⁻¹)).restrict hg' (e x) = e ((ρ g).restrict hg x) := by
      apply Subtype.ext
      change ρ (τ * g * τ⁻¹) (ρ τ x) = ρ τ (ρ g x)
      rw [← action_mul, ← action_mul]
      simp [mul_assoc]
    change e x - z • ((ρ (τ * g * τ⁻¹)).restrict hg' (e x)) =
      e.toLinearMap (x - z • ((ρ g).restrict hg x))
    rw [map_sub e.toLinearMap, map_smul e.toLinearMap, heval] <;> rfl
  have he : f' = e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    change f' x = e (f (e.symm x))
    rw [← intertwines, e.apply_symm_apply]
  change LinearMap.det f' = LinearMap.det f
  rw [he]
  exact LinearMap.det_conj f e

end Invariants

section ArtinFactors

open OAI.NumberTheory.Transcendence.Arith

variable {K F V : Type} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsGalois K F] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V)

private theorem frob_fixed {w : FinitePrime F} {g : Gal(F/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    ∀ x ∈ inertiaInvariants ρ w, ρ g x ∈ inertiaInvariants ρ w := by
  intro x hx
  refine fixed_conjugate ρ g ?_ hx
  rw [← Ideal.inertia_smul, MulAction.mem_stabilizer_iff.mp hg.mem_stabilizer]

private theorem same_frob_restrict {w : FinitePrime F} {g g' : Gal(F/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (hg' : IsArithFrobAt (𝓞 K) g' w.asIdeal) :
    (ρ g).restrict (frob_fixed ρ hg) = (ρ g').restrict (frob_fixed ρ hg') := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hj := hg.mul_inv_mem_inertia hg'
  have hx := frob_fixed ρ hg' x x.property
  have h : ρ (g * g'⁻¹) (ρ g' x) = ρ g' x := hx ⟨_, hj⟩
  rw [← action_mul, mul_assoc, inv_mul_cancel, mul_one] at h
  exact h

private theorem comparison {v : FinitePrime K} {w w' : FinitePrime F} {g g' : Gal(F/K)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (hw' : w'.asIdeal.LiesOver v.asIdeal)
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (hg' : IsArithFrobAt (𝓞 K) g' w'.asIdeal)
    (z : ℂ) :
    LinearMap.det (1 - z • (ρ g).restrict (frob_fixed ρ hg)) =
      LinearMap.det (1 - z • (ρ g').restrict (frob_fixed ρ hg')) := by
  letI := hw
  letI := hw'
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
    (𝓞 K) (𝓞 F) Gal(F/K) w.asIdeal w'.asIdeal
    (hw.over.symm.trans hw'.over)
  have hconj : IsArithFrobAt (𝓞 K) (τ * g * τ⁻¹) w'.asIdeal := hτ ▸ hg.conj τ
  rw [← same_frob_restrict ρ hconj hg']
  have hh : w'.asIdeal.inertia Gal(F/K) = (w.asIdeal.inertia Gal(F/K)).map (MulAut.conj τ) := by
    rw [hτ, Ideal.inertia_smul]
  have hh' : w.asIdeal.inertia Gal(F/K) = (w'.asIdeal.inertia Gal(F/K)).map (MulAut.conj τ⁻¹) := by
    rw [← Ideal.inertia_smul, hτ, inv_smul_smul]
  exact (det_restrict_conj ρ τ g hh hh' (frob_fixed ρ hg) (frob_fixed ρ hconj) z).symm

/-- The finite local denominator has a unique definition independent of primes and lifts. -/
theorem artinEulerFactors_existsUnique : ∃! D, HasArtinEulerFactors ρ D := by
  classical
  have hw (v : FinitePrime K) : ∃ w : FinitePrime F, w.asIdeal.LiesOver v.asIdeal := by
    obtain ⟨w, h⟩ := FinPlace.comap_surjective (algebraMap K F) v
    exact ⟨w, FinPlace.liesOver_iff.mpr h⟩
  have hg (w : FinitePrime F) : ∃ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal := by
    have := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    exact IsArithFrobAt.exists_of_isInvariant _ _ _
  let w (v : FinitePrime K) := (hw v).choose
  let g (v : FinitePrime K) := (hg (w v)).choose
  let h (v : FinitePrime K) := (hg (w v)).choose_spec
  let D (v : FinitePrime K) (s : ℂ) :=
    LinearMap.det (1 - ((v.asIdeal.absNorm : ℂ) ^ (-s)) • (ρ (g v)).restrict (frob_fixed ρ (h v)))
  refine ⟨D, ⟨hw, hg, ?_⟩, ?_⟩
  · intro v u hu a ha
    exact ⟨frob_fixed ρ ha, fun s => comparison ρ (hw v).choose_spec hu (h v) ha _⟩
  · intro D' hD'
    funext v s
    obtain ⟨_, he⟩ := hD'.formula v (w v) (hw v).choose_spec (g v) (h v)
    exact he s

end ArtinFactors

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
