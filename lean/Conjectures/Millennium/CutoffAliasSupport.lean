import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Statement from OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd
-- NavierStokes.FourierAlias.cutoffAlias_supported_on_transition
-- Independently proved here for the frozen statement. Use local constancy directly.

open Filter Topology


theorem Conjectures.Millennium.CutoffAliasSupport : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], let P := ℝ × ℝ
    let Z := ℝ × P
    let total := fun (M : ℝ) (v : P) (g : Z → E) (z : Z) =>
      ∫ t : ℝ, g (z + (t,(M*t) • v))
    ∀ c d M : ℝ, ∀ v : P, ∀ g : Z → E, ∀ χ : ℝ → ℝ,
      (∀ u ≤ c, χ u = 0) → (∀ u, d ≤ u → χ u = 1) →
      Function.support (fun z : Z => deriv χ z.1 • total M v g z) ⊆
        Prod.fst ⁻¹' (Set.Icc c d)) := by
  intro E _ _ P Z total c d M v g χ hc hd z hz
  change deriv χ z.1 • total M v g z ≠ 0 at hz
  have hne : deriv χ z.1 ≠ 0 := by
    intro he
    exact hz (by rw [he, zero_smul])
  change c ≤ z.1 ∧ z.1 ≤ d
  constructor
  · by_contra! h
    have he : χ =ᶠ[𝓝 z.1] fun _ => 0 :=
      (gt_mem_nhds h).mono (fun u hu => hc u (le_of_lt hu))
    exact hne (he.deriv_eq.trans (deriv_const _ _))
  · by_contra! h
    have he : χ =ᶠ[𝓝 z.1] fun _ => 1 :=
      (lt_mem_nhds h).mono (fun u hu => hd u (le_of_lt hu))
    exact hne (he.deriv_eq.trans (deriv_const _ _))
