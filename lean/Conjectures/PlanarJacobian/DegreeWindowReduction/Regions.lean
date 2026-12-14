import Conjectures.PlanarJacobian.DegreeWindowReduction.Hulls

namespace DegreeWindow

private theorem point_mem {v : List Index} {u : Index} (hu : u ∈ v) :
    pt u ∈ hull v :=
  subset_convexHull ℚ _ ⟨u, hu, rfl⟩

/-- Convex combinations of the origin and the two endpoints of an edge. -/
private theorem origin_triangle {v : List Index} {u w : Index}
    (h0 : (0, 0) ∈ v) (hu : u ∈ v) (hw : w ∈ v)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :
    a • pt u + b • pt w ∈ hull v := by
  have hz : (0 : ℚ × ℚ) ∈ hull v := by
    rw [show (0 : ℚ × ℚ) = pt (0, 0) by ext <;> simp [pt]]
    exact point_mem h0
  by_cases he : a + b = 0
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    simpa [h₁, h₂] using hz
  have hc : Convex ℚ (hull v) := convex_convexHull ℚ _
  have hsum := add_nonneg ha hb
  have edge := hc (point_mem hu) (point_mem hw)
    (div_nonneg ha hsum) (div_nonneg hb hsum) (by rw [← add_div, div_self he])
  have mem := hc.smul_mem_of_zero_mem hz edge (t := a + b) ⟨hsum, hs⟩
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ he, mul_div_cancel₀ _ he] at mem

/-- Barycentric coordinates with a positive common denominator. -/
private theorem triangle {v : List Index} {e u w : Index}
    (h0 : (0, 0) ∈ v) (hu : u ∈ v) (hw : w ∈ v) (a b d : ℤ)
    (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ d)
    (hx : d * e.1 = a * u.1 + b * w.1)
    (hy : d * (e.2 : ℤ) = a * (u.2 : ℤ) + b * (w.2 : ℤ)) :
    pt e ∈ hull v := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have coord (x y z : ℤ) (h : d * z = a * x + b * y) :
      (z : ℚ) = (a : ℚ) / d * x + (b : ℚ) / d * y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd'.ne', mul_comm]
    exact_mod_cast h
  have eq : pt e = ((a : ℚ) / d) • pt u + ((b : ℚ) / d) • pt w := by
    apply Prod.ext
    · simpa [pt] using coord _ _ _ hx
    · simpa [pt] using coord _ _ _ hy
  rw [eq]
  apply origin_triangle h0 hu hw
  · exact div_nonneg (by exact_mod_cast ha) hd'.le
  · exact div_nonneg (by exact_mod_cast hb) hd'.le
  · rw [← add_div, div_le_one hd']
    exact_mod_cast hs

/- Draw the rays from the origin through (24,7) and (28,8).
   The first two sectors occur in both branches. The third is needed
   only for the polygons with an extra vertex on x = 4y. -/
private theorem first_region {v : List Index} {e : Index}
    (h0 : (0, 0) ∈ v) (ha : (-1, 0) ∈ v) (hb : (48, 14) ∈ v) (hc : (56, 16) ∈ v)
    (h₂ : -2 * e.1 + 7 * (e.2 : ℤ) ≤ 2) (h₄ : -e.1 + 4 * (e.2 : ℤ) ≤ 8)
    (tail : 7 * (e.2 : ℤ) < 2 * e.1 →
      (32, 8) ∈ v ∧ e.1 ≤ 4 * (e.2 : ℤ) ∧ e.1 - 3 * (e.2 : ℤ) ≤ 8) :
    pt e ∈ hull v := by
  by_cases h : 7 * e.1 ≤ 24 * (e.2 : ℤ)
  · refine triangle h0 ha hb (2 * (24 * (e.2 : ℤ) - 7 * e.1)) e.2 14 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num <;> omega
  by_cases h' : 2 * e.1 ≤ 7 * (e.2 : ℤ)
  · refine triangle h0 hb hc (4 * (7 * (e.2 : ℤ) - 2 * e.1))
      (7 * e.1 - 24 * (e.2 : ℤ)) 8 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> omega
  obtain ⟨hd, hx, hy⟩ := tail (by omega)
  refine triangle h0 hc hd (4 * (e.2 : ℤ) - e.1)
    (2 * e.1 - 7 * (e.2 : ℤ)) 8 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> omega

private theorem second_region {v : List Index} {e : Index}
    (h0 : (0, 0) ∈ v) (ha : (2, 1) ∈ v) (hb : (72, 21) ∈ v) (hc : (84, 24) ∈ v)
    (hl : 2 * (e.2 : ℤ) ≤ e.1)
    (h₂ : -2 * e.1 + 7 * (e.2 : ℤ) ≤ 3) (h₄ : -e.1 + 4 * (e.2 : ℤ) ≤ 12)
    (tail : 7 * (e.2 : ℤ) < 2 * e.1 →
      (48, 12) ∈ v ∧ e.1 ≤ 4 * (e.2 : ℤ) ∧ e.1 - 3 * (e.2 : ℤ) ≤ 12) :
    pt e ∈ hull v := by
  by_cases h : 7 * e.1 ≤ 24 * (e.2 : ℤ)
  · refine triangle h0 ha hb (3 * (24 * (e.2 : ℤ) - 7 * e.1))
      (e.1 - 2 * (e.2 : ℤ)) 30 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> omega
  by_cases h' : 2 * e.1 ≤ 7 * (e.2 : ℤ)
  · refine triangle h0 hb hc (4 * (7 * (e.2 : ℤ) - 2 * e.1))
      (7 * e.1 - 24 * (e.2 : ℤ)) 12 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> omega
  obtain ⟨hd, hx, hy⟩ := tail (by omega)
  refine triangle h0 hc hd (4 * (e.2 : ℤ) - e.1)
    (2 * e.1 - 7 * (e.2 : ℤ)) 12 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> omega

theorem regionP₁ {e : Index}
    (h₂ : -2 * e.1 + 7 * (e.2 : ℤ) ≤ 2) (h₄ : -e.1 + 4 * (e.2 : ℤ) ≤ 8)
    (hx : e.1 ≤ 4 * (e.2 : ℤ)) (hy : e.1 - 3 * (e.2 : ℤ) ≤ 8) :
    pt e ∈ hull [(0, 0), (-1, 0), (48, 14), (56, 16), (32, 8)] :=
  first_region (by decide) (by decide) (by decide) (by decide) h₂ h₄
    (fun _ => ⟨by decide, hx, hy⟩)

theorem regionQ₁ {e : Index} (hl : 2 * (e.2 : ℤ) ≤ e.1)
    (h₂ : -2 * e.1 + 7 * (e.2 : ℤ) ≤ 3) (h₄ : -e.1 + 4 * (e.2 : ℤ) ≤ 12)
    (hx : e.1 ≤ 4 * (e.2 : ℤ)) (hy : e.1 - 3 * (e.2 : ℤ) ≤ 12) :
    pt e ∈ hull [(0, 0), (2, 1), (72, 21), (84, 24), (48, 12)] :=
  second_region (by decide) (by decide) (by decide) (by decide) hl h₂ h₄
    (fun _ => ⟨by decide, hx, hy⟩)

theorem regionP₂ {e : Index}
    (h₂ : -2 * e.1 + 7 * (e.2 : ℤ) ≤ 2) (h₄ : -e.1 + 4 * (e.2 : ℤ) ≤ 8)
    (hx : 2 * e.1 ≤ 7 * (e.2 : ℤ)) :
    pt e ∈ hull [(0, 0), (-1, 0), (48, 14), (56, 16)] :=
  first_region (by decide) (by decide) (by decide) (by decide) h₂ h₄
    (fun h => False.elim (not_lt_of_ge hx h))

theorem regionQ₂ {e : Index} (hl : 2 * (e.2 : ℤ) ≤ e.1)
    (h₂ : -2 * e.1 + 7 * (e.2 : ℤ) ≤ 3) (h₄ : -e.1 + 4 * (e.2 : ℤ) ≤ 12)
    (hx : 2 * e.1 ≤ 7 * (e.2 : ℤ)) :
    pt e ∈ hull [(0, 0), (2, 1), (72, 21), (84, 24)] :=
  second_region (by decide) (by decide) (by decide) (by decide) hl h₂ h₄
    (fun h => False.elim (not_lt_of_ge hx h))

end DegreeWindow
