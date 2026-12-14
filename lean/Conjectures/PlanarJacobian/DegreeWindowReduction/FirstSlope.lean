import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

namespace DegreeWindow

/-- A difference (x,y) represents the loss of weight at (-1,4)
and the loss of y-degree relative to the end of the top face. -/
structure FirstSlope (s : Finset (ℤ × ℤ)) (u v : ℤ) : Prop where
  positive : 0 < u
  interior : 2*u < v
  supports : ∀ p ∈ s, u*p.2 ≤ v*p.1
  touches : (u,v) ∈ s

theorem first_slope {s : Finset (ℤ × ℤ)}
    (top : ∀ p ∈ s, 0 ≤ p.1 ∧ (p.1 = 0 → p.2 ≤ 0))
    (bad : ∃ p ∈ s, 2*p.1 < p.2) : ∃ u v, FirstSlope s u v := by
  classical
  let t := s.filter fun p => 2*p.1 < p.2
  have ht : t.Nonempty := by
    obtain ⟨p, hp, h⟩ := bad
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩
  obtain ⟨⟨u,v⟩, hmem, hleast⟩ :=
    Finset.exists_min_image t (fun p => (p.1 : ℚ) / p.2) ht
  obtain ⟨huv, hb⟩ := Finset.mem_filter.mp hmem
  have hn := top _ huv
  change 2*u < v at hb
  change 0 ≤ u ∧ (u = 0 → v ≤ 0) at hn
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  refine ⟨u, v, hu, hb, ?_, huv⟩
  rintro ⟨x,y⟩ he
  have hx : 0 ≤ x := (top _ he).1
  change u*y ≤ v*x
  by_cases h : 2*x < y
  · have hl : (u : ℚ) / v ≤ (x : ℚ) / y :=
      hleast (x,y) (Finset.mem_filter.mpr ⟨he, h⟩)
    have hy : 0 < y := by omega
    have bound := (div_le_div_iff₀ (by exact_mod_cast hv : (0:ℚ) < v)
      (by exact_mod_cast hy : (0:ℚ) < y)).mp hl
    rw [mul_comm (x:ℚ)] at bound
    exact_mod_cast bound
  · calc
      u*y ≤ u*(2*x) := Int.mul_le_mul_of_nonneg_left (by omega) hu.le
      _ = 2*u*x := by ring
      _ ≤ v*x := Int.mul_le_mul_of_nonneg_right hb.le hx

end DegreeWindow
