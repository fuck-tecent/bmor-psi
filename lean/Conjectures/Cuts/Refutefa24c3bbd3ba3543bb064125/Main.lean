import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperBound
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerBound
import Mathlib.Topology.Order.DenselyOrdered

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof

open Matrix Filter
open scoped Topology

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem strict_decrease_eventually : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    orbitDist (blockRepeat 2 (pairA t)) (blockRepeat 2 (pairB t)) <
      orbitDist (pairA t) (pairB t) := by
  obtain ⟨C₀, hup⟩ := doubled_upper_bound
  filter_upwards [hup, single_lower_bound C₀] with t h₁ h₂
  exact lt_of_pow_lt_pow_left₀ 2 (orbitDist_nonneg _ _) (h₁.trans_lt h₂)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem main_theorem : ∃ a b : Fin 18 → ℂ,
    orbitDist (blockRepeat 2 (diagonal a)) (blockRepeat 2 (diagonal b)) <
      orbitDist (diagonal a) (diagonal b) := by
  obtain ⟨t, ht⟩ := strict_decrease_eventually.exists
  exact ⟨diagA t, diagB t, ht⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem question_false :
    ¬ ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      A * Aᴴ = Aᴴ * A → B * Bᴴ = Bᴴ * B →
        orbitDist (blockRepeat k A) (blockRepeat k B) = orbitDist A B := by
  intro h
  obtain ⟨a, b, hlt⟩ := main_theorem
  have hnormal : ∀ d : Fin 18 → ℂ,
      diagonal d * (diagonal d)ᴴ = (diagonal d)ᴴ * diagonal d := by
    intro d
    rw [diagonal_conjTranspose]
    exact (commute_diagonal d (star d)).eq
  exact hlt.ne
    (h 18 (by norm_num) 2 (by norm_num) (diagonal a) (diagonal b) (hnormal a) (hnormal b))

end AimeOrbitProof
