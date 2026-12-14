import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTargetSplitting.Jacobian_TargetSplitting

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTargetSplitting :
    (∀ {ι : Type} {s p : ℕ} [NeZero s] [Fact p.Prime]
      {D E : ℝ} {f : OAI.NumberTheory.ABC.Witt.WP (Option ι) s (ZMod p)},
      let B := fun (d e : ℝ) (g : OAI.NumberTheory.ABC.Witt.WP (Option ι) s (ZMod p)) =>
        OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (d * (p ^ (s - 1) : ℕ)) g ∧
        OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.energy p) (e * (p ^ (s - 1) : ℕ)) g
      B D E f →
      OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.scaledWt p (fun i : Option ι => i.elim 0 (fun _ => 1)))
        (E * (p ^ (s - 1) : ℕ)) f →
      0 ≤ D → 0 ≤ E → ∀ (L : ℕ) {x : Option ι → ℤ}, (x none : ZMod p) ≠ 0 →
        ∃ r q : OAI.NumberTheory.ABC.Witt.WP (Option ι) s (ZMod p), B (L + (E + E)) E r ∧ B D E q ∧
          OAI.NumberTheory.ABC.Witt.waeval (fun j => (x j : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))) r = 0 ∧
          f = r + (MvPolynomial.X (none, (0 : Fin s)) ^ (p ^ (s - 1))) ^ L * q) := by
  intro ι s p _ _ D E f
  dsimp only
  intro h ha hd he L x hx
  obtain ⟨r, q, hr, hq, hz, hf⟩ := OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.split
    (f := f) ⟨h.1, h.2⟩ ha hd he L hx
  exact ⟨r, q, ⟨hr.deg, hr.en⟩, ⟨hq.deg, hq.en⟩, hz, hf⟩
