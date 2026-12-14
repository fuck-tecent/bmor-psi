import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape.Unbounded_LinearForms_HorizontalPacket_Curves

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt

 

theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p))) (Unitriangular.map C (f g) * simple i X) =
        f (g * simple i x) := by simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
