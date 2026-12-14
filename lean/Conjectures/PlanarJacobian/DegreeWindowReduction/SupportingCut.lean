import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstSlope
import Mathlib.Tactic.LinearCombination

namespace DegreeWindow.Chain

/-- Comparing two normals above a vertex, with negative height difference. -/
theorem high_cut {r t ρ σ u v : ℤ}
    (hr : 0 < r) (hρ : 0 < ρ) (order : r*σ ≤ t*ρ)
    (prev : r*u ≤ t*v) (neg : v ≤ 0) : ρ*u ≤ σ*v := by
  apply le_of_mul_le_mul_left _ hr
  calc
    r*(ρ*u) = ρ*(r*u) := by ring
    _ ≤ ρ*(t*v) := mul_le_mul_of_nonneg_left prev hρ.le
    _ = t*ρ*v := by ring
    _ ≤ r*σ*v := mul_le_mul_of_nonpos_right order neg
    _ = r*(σ*v) := by ring

/-- Search between a cap and the critical direction. Coordinates in S
are the horizontal gain and the vertical loss from the current vertex. -/
theorem supporting_cut {S : Finset (ℤ × ℤ)} {r t R T : ℤ}
    (hr : 0 < r) (hR : 0 < R) (lo : r*T ≤ t*R)
    (prior : ∀ p ∈ S, r*p.1 ≤ t*p.2) :
    (∀ p ∈ S, R*p.1 ≤ T*p.2) ∨
    ∃ ρ σ : ℤ, 0 < ρ ∧ r*σ ≤ t*ρ ∧ T*ρ < R*σ ∧
      (∀ p ∈ S, ρ*p.1 ≤ σ*p.2) ∧ (σ,ρ) ∈ S := by
  classical
  by_cases h : ∀ p ∈ S, R*p.1 ≤ T*p.2
  · exact Or.inl h
  right
  push Not at h
  let U := S.filter fun p => 0 < p.2
  have above (p : ℤ × ℤ) (hp : p ∈ S) (lt : T*p.2 < R*p.1) : p ∈ U := by
    exact Finset.mem_filter.mpr ⟨hp, lt_of_not_ge fun hn =>
      lt.not_ge (high_cut hr hR lo (prior p hp) hn)⟩
  obtain ⟨p,hp,lt⟩ := h
  have up := above p hp lt
  obtain ⟨⟨σ,ρ⟩,mem,hmax⟩ := Finset.exists_max_image U
    (fun e => (e.1:ℚ)/e.2) ⟨p,up⟩
  obtain ⟨hit,pos⟩ := Finset.mem_filter.mp mem
  change 0 < ρ at pos
  have lead : r*σ ≤ t*ρ := prior _ hit
  have bound (e : ℤ × ℤ) (he : e ∈ U) : ρ*e.1 ≤ σ*e.2 := by
    have q : (e.1:ℚ)/e.2 ≤ (σ:ℚ)/ρ := hmax _ he
    have ep := (Finset.mem_filter.mp he).2
    rw [mul_comm ρ]
    exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast ep : (0:ℚ) < e.2)
      (by exact_mod_cast pos : (0:ℚ) < ρ)).mp q
  refine ⟨ρ,σ,pos,lead,?_,?_,hit⟩
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ p.2 from (Finset.mem_filter.mp up).2.le)
    calc
      T*ρ*p.2 = ρ*(T*p.2) := by ring
      _ < ρ*(R*p.1) := mul_lt_mul_of_pos_left lt pos
      _ = R*(ρ*p.1) := by ring
      _ ≤ R*(σ*p.2) := mul_le_mul_of_nonneg_left (bound _ up) hR.le
      _ = R*σ*p.2 := by ring
  · intro e he
    by_cases le : e.2 ≤ 0
    · exact high_cut hr pos lead (prior e he) le
    exact bound e (Finset.mem_filter.mpr ⟨he,lt_of_not_ge le⟩)

end DegreeWindow.Chain
