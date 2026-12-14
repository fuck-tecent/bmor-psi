import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.AnalyticNumberTheory.LargeSieve.Multiplicative

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.LargeSieve.CharacterIndicators (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators
open Classical

noncomputable section

theorem charIndicator_ap {q : ℕ} (hq : 0 < q) {l : ℕ} (hl : IsUnit (l : ZMod q)) (n : ℕ) :
    (if n ≡ l [MOD q] then (1 : ℂ) else 0) =
      (Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ (n : ZMod q) * star (χ (l : ZMod q)) := by
  rw [charOrthSum hq]
  by_cases hmod : n ≡ l [MOD q]
  · have heq : (n : ZMod q) = (l : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff n l q).mpr hmod

    have hn : IsUnit (n : ZMod q) := by simpa [heq] using hl
    have hφ : (Nat.totient q : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    rw [if_pos hmod, if_pos ⟨hn, hl, heq⟩]
    exact (inv_mul_cancel₀ hφ).symm
  ·
    have hne : (n : ZMod q) ≠ (l : ZMod q) :=
      fun heq => hmod ((ZMod.natCast_eq_natCast_iff n l q).mp heq)
    simp [hmod, hne]

end

end AnalyticNumberTheory.LargeSieve
