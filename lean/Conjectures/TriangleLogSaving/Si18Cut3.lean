import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Si18Partition

noncomputable def ramp (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else if 1 ≤ x then 0 else Real.cos (Real.pi * x / 2) ^ 2

theorem left {x : ℝ} (h : x ≤ 0) : ramp x = 1 := ite_eq_left h

theorem right {x : ℝ} (h : 1 ≤ x) : ramp x = 0 := by
  rw [ramp, ite_eq_right (by linarith), ite_eq_left h]

theorem middle {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    ramp x = Real.cos (Real.pi * x / 2) ^ 2 := by
  rcases h.eq_or_lt with h|h
  · subst x
    simp [ramp]
  rcases h'.eq_or_lt with h'|h'
  · subst x
    simp [ramp]
  rw [ramp, ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h')]

theorem bounds (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 := by
  unfold ramp
  split
  · simp
  split
  · simp
  refine ⟨sq_nonneg _, ?_⟩
  linarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2),
    sq_nonneg (Real.sin (Real.pi * x / 2))]

theorem diff (x : ℝ) :
    (if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0) =
      ramp x - ramp (x + 1) := by
  by_cases hx : |x| ≤ 1
  · rw [ite_eq_left hx]
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    rcases le_total x 0 with h|h
    · rw [left h, middle (by linarith : 0 ≤ x+1) (by linarith),
        show Real.pi * (x+1) / 2 = Real.pi * x / 2 + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, neg_sq]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2)]
    · rw [middle h h2, right (by linarith : 1 ≤ x+1), sub_zero]
  rw [ite_eq_right hx]
  rw [abs_le, not_and_or] at hx
  rcases hx with h|h
  · rw [left (by linarith : x ≤ 0), left (by linarith : x+1 ≤ 0), sub_self]
  · rw [right (by linarith : 1 ≤ x), right (by linarith : 1 ≤ x+1), sub_self]

end Si18Partition

open Si18Partition

theorem Conjectures.TriangleLogSaving.Si18Cut3 : (let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
∀ (K : ℕ) (t a : ℝ), 4 ≤ K → 0 < a →
  let J := Finset.Icc 1 (K - 2)
  let c : ℕ → ℝ := fun j => t + ((j : ℝ) + 1 / 2) * a
  (∀ u : ℝ, t + 3 * a / 2 ≤ u → u ≤ t + ((K : ℝ) - 3 / 2) * a →
    (∑ j ∈ J, g ((u - c j) / a)) = 1) ∧
  (∀ u : ℝ, (∑ j ∈ J, g ((u - c j) / a)) ≤ 1) ∧
  (∀ u : ℝ, (J.filter (fun j => 0 < g ((u - c j) / a))).card ≤ 2)) := by
  intro g K t a hK ha J c
  let v : ℝ → ℝ := fun u => (u - t) / a - 1 / 2
  have term (u : ℝ) (j : ℕ) : g ((u - c j) / a) =
      ramp (v u - j) - ramp (v u - j + 1) := by
    have h : (u - c j) / a = v u - j := by
      dsimp [c, v]
      field_simp
      ring
    rw [h]
    exact Si18Partition.diff _
  have telesc (u : ℝ) :
      (∑ j ∈ J, g ((u - c j) / a)) =
        ramp (v u - ((K - 2 : ℕ) : ℝ)) - ramp (v u) := by
    let F : ℕ → ℝ := fun j => ramp (v u - j + 1)
    have hF (j : ℕ) : F (j+1) = ramp (v u - j) := by
      simp [F, sub_add_eq_sub_sub]
    calc
      _ = ∑ j ∈ J, (F (j+1) - F j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [term, hF]
      _ = F (K - 2 + 1) - F 1 :=
        Finset.sum_Icc_sub (show 1 ≤ K - 2 by omega) F
      _ = _ := by rw [hF]; simp [F]
  refine ⟨?_, ?_, ?_⟩
  · intro u hlo hhi
    have h₁ : 1 ≤ v u := by
      unfold v
      have hh : 3 / 2 ≤ (u - t) / a := (le_div_iff₀ ha).mpr (by linarith)
      linarith
    have h₂ : v u - ((K - 2 : ℕ) : ℝ) ≤ 0 := by
      rw [Nat.cast_sub (show 2 ≤ K by omega), Nat.cast_ofNat]
      unfold v
      have hh : (u - t) / a ≤ (K : ℝ) - 3 / 2 := (div_le_iff₀ ha).mpr (by linarith)
      linarith
    rw [telesc, left h₂, right h₁, sub_zero]
  · intro u
    rw [telesc]
    exact (sub_le_self _ (bounds _).1).trans (bounds _).2
  · intro u
    apply le_trans _ (Finset.card_le_two (a := ⌊v u⌋₊) (b := ⌊v u⌋₊ + 1))
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj,hpos⟩ := Finset.mem_filter.mp hj
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    rw [term] at hpos
    have hx : v u - j < 1 := by
      by_contra! h
      rw [right h, right (by linarith : 1 ≤ v u - j + 1)] at hpos
      linarith
    have hy : 0 < v u - j + 1 := by
      by_contra! h
      rw [left (by linarith : v u - j ≤ 0), left h] at hpos
      linarith
    have hv : 0 ≤ v u := by linarith
    have lo : ⌊v u⌋₊ < j + 1 := (Nat.floor_lt hv).mpr (by push_cast; linarith)
    have hi : j < ⌊v u⌋₊ + 2 := by
      have h : (j : ℝ) < (⌊v u⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (v u)]
      exact_mod_cast h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
