import Mathlib
import Conjectures.BenGreen.SumOfCubes.Basis

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the solution of Green problem 26 by @LearnChtholly.
Source https://github.com/lefttosolve2/open-math-agents
proofs/Green26.green_26.variants.open.lean
Git blob 2111a7ae2c978fd4cc24193134fd0effa2266b5b
Changes for this submission include modularization, toolchain compatibility edits,
and an explicit construction of the selected summands in the final theorem.
-/
noncomputable section
open scoped BigOperators Classical Matrix Pointwise
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem Conjectures.BenGreen.SumOfCubes : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], ∃ C : ℕ, ∀ n : ℕ, ∀ A : Fin C → Set (Fin n → ZMod p), (∀ i, ∃ L : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p), A i = L '' {x | ∀ j, x j = 0 ∨ x j = 1}) → ∀ x : Fin n → ZMod p, ∃ a : Fin C → (Fin n → ZMod p), (∀ i, a i ∈ A i) ∧ ∑ i, a i = x) := by
  intro p hp_fact
  have hp : p.Prime := hp_fact.out
  refine ⟨2 * p - 2, ?_⟩
  intro n A hA
  intro v
  choose φ hφ using hA
  have hsum_mem : ∀ S : Finset (Fin (2 * p - 2) × Fin n),
      ∃ a : Fin (2 * p - 2) → (Fin n → ZMod p), (∀ i, a i ∈ A i) ∧
      ∑ i, a i = ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) := by
    intro S
    let g : Fin (2 * p - 2) → (Fin n → ZMod p) := fun i =>
      φ i (fun j => if (i, j) ∈ S then (1 : ZMod p) else 0)
    have hmem : ∀ i, g i ∈ A i := by
      intro i
      rw [hφ i]
      refine ⟨fun j => if (i, j) ∈ S then (1 : ZMod p) else 0, ?_, rfl⟩
      intro j
      by_cases h : (i, j) ∈ S
      · right; simp [h]
      · left; simp [h]
    have hsum_eq : ∑ i : Fin (2 * p - 2), g i = ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) := by
      have hg : ∀ i : Fin (2 * p - 2),
          g i = ∑ j : Fin n, if (i, j) ∈ S then φ i (Pi.single j (1 : ZMod p)) else 0 := by
        intro i
        have hvec : (fun j : Fin n => if (i, j) ∈ S then (1 : ZMod p) else 0) =
            ∑ j : Fin n, if (i, j) ∈ S then Pi.single j (1 : ZMod p) else 0 := by
          ext k
          simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single k]
          · by_cases h : (i, k) ∈ S <;> simp [h]
          · intro j _ hjk
            by_cases h : (i, j) ∈ S <;> simp [h, Pi.single_eq_of_ne (Ne.symm hjk)]
          · intro h; exact absurd (Finset.mem_univ k) h
        change φ i (fun j => if (i, j) ∈ S then (1 : ZMod p) else 0) = _
        rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (i, j) ∈ S <;> simp [h]
      calc ∑ i : Fin (2 * p - 2), g i
          = ∑ i : Fin (2 * p - 2), ∑ j : Fin n,
              if (i, j) ∈ S then φ i (Pi.single j (1 : ZMod p)) else 0 :=
                Finset.sum_congr rfl fun i _ => hg i
        _ = ∑ x : Fin (2 * p - 2) × Fin n,
              if x ∈ S then φ x.1 (Pi.single x.2 (1 : ZMod p)) else 0 :=
                (Fintype.sum_prod_type
                  (fun x : Fin (2 * p - 2) × Fin n =>
                    if x ∈ S then φ x.1 (Pi.single x.2 (1 : ZMod p)) else 0)).symm
        _ = ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) := by
              rw [← Finset.sum_filter]
              have hf : (Finset.univ.filter fun x : Fin (2 * p - 2) × Fin n => x ∈ S) = S := by
                ext x; simp
              rw [hf]
    exact ⟨g, hmem, hsum_eq⟩
  by_cases hn : n = 0
  · subst hn
    have hv0 : v = ∑ x ∈ (∅ : Finset (Fin (2 * p - 2) × Fin 0)),
        φ x.1 (Pi.single x.2 (1 : ZMod p)) := Subsingleton.elim _ _
    rw [hv0]
    exact hsum_mem ∅
  · by_cases hp2 : p = 2
    · subst hp2
      let e0 : Fin (2 * 2 - 2) := ⟨0, by omega⟩
      let u : Fin n → ZMod 2 := (φ e0).symm v
      let S : Finset (Fin (2 * 2 - 2) × Fin n) :=
        (Finset.univ.filter fun j : Fin n => u j = 1).image (fun j => (e0, j))
      have hS_eq : ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod 2)) = v := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => (Prod.mk.inj h).2)]
        dsimp only
        rw [← map_sum]
        have hu_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => u j = 1),
            Pi.single j (1 : ZMod 2) = u := by
          ext k
          simp only [Finset.sum_apply]
          by_cases hk : u k = 1
          · rw [Finset.sum_eq_single k]
            · simp [hk]
            · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) h
          · rw [Finset.sum_eq_zero]
            · match hval : u k with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => exact absurd hval hk
            · intro j hj
              have hjk : k ≠ j := fun h => hk (h ▸ (Finset.mem_filter.mp hj).2)
              simp [Pi.single_eq_of_ne hjk]
        rw [hu_eq, LinearEquiv.apply_symm_apply]
      rw [← hS_eq]
      exact hsum_mem S
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      let B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p) :=
        fun i j => φ i (Pi.single j (1 : ZMod p))
      have hB : ∀ i : Fin (2 * p - 2), LinearIndependent (ZMod p) (B i) := fun i => by
        simpa [B, Function.comp_def, Pi.basisFun_apply] using
          ((Pi.basisFun (ZMod p) (Fin n)).linearIndependent).map' (φ i).toLinearMap (φ i).ker
      let rem := (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ ∅
      let m := Fintype.card {q : Fin (2 * p - 2) × Fin n // q ∈ rem}
      let e : Fin m ≃ {q : Fin (2 * p - 2) × Fin n // q ∈ rem} :=
        (Fintype.equivFin {q : Fin (2 * p - 2) × Fin n // q ∈ rem}).symm
      obtain ⟨hli, hBU⟩ := z145.z190 B hB ∅ (Nat.zero_le _) e
      have hprod : z145.prodPow p (fun i j => B (e j).1.1 (e j).1.2 i) ≠ 0 :=
        z145.z214 hp hp_gt2 (fun i j => B (e j).1.1 (e j).1.2 i) hli hBU
      obtain ⟨I₀, hI₀sum⟩ :=
        z145.z164 hp (fun j => B (e j).1.1 (e j).1.2) hprod v
      have hinj : Function.Injective (fun j : Fin m => (e j).1) :=
        fun j₁ j₂ h => e.injective (Subtype.ext h)
      let S : Finset (Fin (2 * p - 2) × Fin n) := I₀.image (fun j => (e j).1)
      have hS_eq : ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) = v := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        exact hI₀sum
      rw [← hS_eq]
      exact hsum_mem S
end

/- The Apache 2.0 license for this adaptation and its source is in the repository root LICENSE file.
https://www.apache.org/licenses/LICENSE-2.0 -/
