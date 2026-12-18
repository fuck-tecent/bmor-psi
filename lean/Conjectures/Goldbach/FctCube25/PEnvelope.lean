import Conjectures.Goldbach.FctCube25.PCover

/- A Galois-stable envelope for the eight points, enlarged by inversion.
   The root set construction follows the finite-fiber method of OpenAI/math,
   OAI.NumberTheory.Beal.Cyclic.Fiber, under the Apache-2.0 license.
   https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
   SPDX-License-Identifier: Apache-2.0
   See https://www.apache.org/licenses/LICENSE-2.0 .
   The roots and multiplicities here are obtained from the quartic identity. -/
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

namespace CubeTwentyFive.Price

def regular (t : Qbar) : Prop := t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1

lemma regular_inv {t : Qbar} (ht : regular t) : regular (t⁻¹) := by
  simpa [regular, inv_eq_iff_eq_inv] using ht

namespace Cover

variable {x y z : ℤ}

lemma envelope (r : Cover y z) (h : Core x y z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i t, t^2 = (r.a i / r.b i)^2 → t ∈ R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset 2 ((r.a i / r.b i)^2)
  have cs : S.card ≤ 8 := by
    have hc : S.card ≤ (Finset.univ : Finset (Fin 4)).card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
        (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    exact hc.trans (by simp)
  have mem (t : Qbar) : t ∈ S ↔ ∃ i, t^2 = (r.a i / r.b i)^2 := by
    simp [S, Polynomial.mem_nthRootsFinset (by decide : 0 < 2)]
  have zero (t : Qbar) : t ∈ S ↔
      (t^2 - 1) * (t^2 - 9)^3 + ratio y z * (t^2)^3 = 0 := by
    rw [mem, ← r.split, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, sub_eq_zero]
  have stable (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    rw [zero] at ht ⊢
    simpa [ratio, map_div₀, map_ofNat] using congrArg σ ht
  have nr : ratio y z ≠ 0 := by
    obtain ⟨hy,hz⟩ := base_nonzero h
    unfold ratio
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) (pow_ne_zero _ hz)
  have safe (t : Qbar) (ht : t ∈ S) : regular t := by
    have e := (zero t).mp ht
    refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] at e <;> norm_num at e
    · exact nr e
    · exact nr e
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · have hcard : (S.image Inv.inv).card ≤ 8 := Finset.card_image_le.trans cs
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add cs hcard)
  · intro t ht σ
    simp only [Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with ht | ⟨u,hu,rfl⟩
    · exact ⟨fun _ => .inl (stable t ht σ), fun _ => .inr ⟨σ t,stable t ht σ,rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨σ u,stable u hu σ,rfl⟩, fun _ => .inl (stable u hu σ)⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with a | b
    · exact safe _ a
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp b
      exact regular_inv (safe _ hu)
  · exact fun i t he => Finset.mem_union_left _ ((mem t).mpr ⟨i,he⟩)

end Cover
end CubeTwentyFive.Price
