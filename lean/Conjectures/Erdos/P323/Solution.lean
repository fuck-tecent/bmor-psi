import Mathlib
import Conjectures.Erdos.P323.Bound
import Conjectures.Erdos.P323.Sieve
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- Solution
section
noncomputable section
open Filter Finset Asymptotics
open scoped Classical

namespace JSP269

theorem bounded_good_boxes {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k)
    {η : ℝ} (hη : 0 ≤ η) (hcrit : m = k → 0 < η) :
    BoundedGoodBoxes m k η := by
  obtain ⟨δ,C,hδ,hC,hS⟩ := sieve323 m k hm hmk η hη hcrit
  obtain ⟨M,hM⟩ := Vertical.level_bound m (show 0 < k by omega) hδ
  refine ⟨C,hC,M,?_⟩
  filter_upwards [hS,eventually_ge_atTop m] with P hP hmP
  obtain ⟨B,S,hB,hsize,hrow⟩ := hP
  refine ⟨S,fun x hx i => ((hrow x hx).1 i).2.trans (hB i).2,hsize,fun n => ?_⟩
  apply hM P (by omega) hmP B _ n
  refine ⟨hB,fun x hx => ?_⟩
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  exact ⟨hrow x hx,hn⟩

theorem erdos_323 :
    (∀ k ≥ 1, ∀ ε > (0 : ℝ),
      (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f k k x : ℝ))) ∧
    (∀ k m : ℕ, 1 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k m x : ℝ))) := by
  constructor
  · intro k hk ε hε
    by_cases hk1 : k = 1
    · subst k; exact critical_one ε hε
    exact critical_of_bounded_good_boxes hk
      (fun _ he _ => bounded_good_boxes (by omega) le_rfl he.le (fun _ => he)) ε hε
  · intro k m hm hmk
    by_cases hm1 : m = 1
    · subst m; simpa using singles (show 0 < k by omega)
    have h := bounded_good_boxes (show 2 ≤ m by omega) hmk.le
      (show (0:ℝ) ≤ 0 by exact le_rfl) (fun he => (hmk.ne he).elim)
    simpa using lower_of_bounded_good_boxes hm (show 0 < k by omega) (by positivity) h

end JSP269
end
end

