import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Balance
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Dimension

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Scope.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


def Covers (f : Idl → ℝ) (σ r b B : ℝ) : Prop :=
  ∀ ⦃M⦄, 0 < M → ∀ ⦃s⦄, s ⊆ band B M → ∀ ⦃y t : ℝ⦄, 0 ≤ y → r*M ≤ t →
    ∀ (a : Weight R) (m : Idl → R → Prop), Control a m f ell s y t σ b

def Bound (f : Idl → ℝ) (σ r b : ℝ) := ∀ᶠ B in atTop, Covers f σ r b B

theorem switch_set (hs : s ⊆ band B M) {M' : ℝ} :
    s \ (s ∩ band B M') ⊆ band M' M := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp (hs hp)
  exact mem_band.mpr ⟨h₁,lt_of_not_ge (fun h =>
    hn (mem_inter.mpr ⟨hp,mem_band.mpr ⟨h₁,h₂,h⟩⟩)),h₃⟩

theorem shrink_ratio (h : Dimension f k) {M' ρ : ℝ} (hb : 2 ≤ B) (hm : 2 ≤ M')
    (hs : s ⊆ band B M) (hr : (V f (band M' M))⁻¹ ≤ ρ) :
    V f (s ∩ band B M') ≤ V f s * ρ := by
  have hv := ((h.regular hb M).sub hs).V_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hv.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (h.regular hm M).V_pos]
  have hp : 0 < V f (s ∩ band B M') := ((h.regular hb M).sub (inter_subset_left.trans hs)).V_pos
  have he : V f (s \ (s ∩ band B M')) * V f (s ∩ band B M') = V f s :=
    prod_sdiff inter_subset_left
  exact (mul_le_mul_of_nonneg_left ((h.regular hm M).V_le (switch_set hs)) hp.le).trans_eq
    ((mul_comm ..).trans he)

end Sieve
end Disc47
