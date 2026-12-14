import Conjectures.Erdos.P20.Instance
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Filter.Basic
import Mathlib.Algebra.Order.Ring.Nat

-- Reduces the precise Erdős threshold convention to the fixed-base interface
-- of OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

open scoped Classical

theorem Conjectures.Erdos.P20 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let f (n k : ℕ) := sInf {m : ℕ | ∀ (V : Type) (F : Finset (Finset V)),
  (∀ S ∈ F, S.card = n) → m ≤ F.card → ∃ B ⊆ F, B.card = k ∧
    ∃ core : Finset V, ∀ S ∈ B, ∀ T ∈ B, S ≠ T → S ∩ T = core};
∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → f n k < c ^ n
) := by
  have hbase := OAI.Combinatorics.Sunflower.erdosRadoSunflower.{0}
  classical
  intro _ k _
  obtain ⟨C, _, hC⟩ := hbase (max 3 k) (le_max_left _ _)
  refine ⟨C + 2, by omega, fun n hn => ?_⟩
  have lt₁ := Nat.pow_lt_pow_left (show C < C + 1 by omega) hn.ne'
  have lt₂ := Nat.pow_lt_pow_left (show C + 1 < C + 2 by omega) hn.ne'
  apply lt_of_le_of_lt _ (lt_of_le_of_lt (Nat.succ_le_of_lt lt₁) lt₂)
  apply Nat.sInf_le
  intro V F hF hcard
  obtain ⟨G, hGF, hG, core, hcore⟩ := hC n V F hF hcard
  obtain ⟨B,hBG,hB⟩ := Finset.exists_subset_card_eq
    (show k ≤ G.card by rw [hG]; exact le_max_right _ _)
  exact ⟨B,hBG.trans hGF,hB,core,fun S hS T hT => hcore S (hBG hS) T (hBG hT)⟩
