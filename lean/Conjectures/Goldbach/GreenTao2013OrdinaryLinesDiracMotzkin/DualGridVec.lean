import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridBall

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

-- Unique 3rd wall of a triangle given 2 distinct walls.
noncomputable def thirdWall {P : Finset RP2} {σ : ↥P → Bool} (htri : IsTriangle P σ)
    {a b : ↥P} (hab : a ≠ b) (ha : IsWall P σ a) (hb : IsWall P σ b) : ↥P :=
  Classical.choose (triangle_has_three_walls htri hab ha hb)

lemma thirdWall_spec {P : Finset RP2} {σ : ↥P → Bool} (htri : IsTriangle P σ)
    {a b : ↥P} (hab : a ≠ b) (ha : IsWall P σ a) (hb : IsWall P σ b) :
    let c := thirdWall htri hab ha hb
    c ≠ a ∧ c ≠ b ∧ IsWall P σ c :=
  Classical.choose_spec (triangle_has_three_walls htri hab ha hb)

lemma wall_eq_of_triangle {P : Finset RP2} {σ : ↥P → Bool} (htri : IsTriangle P σ)
    {a b c h : ↥P} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : IsWall P σ a) (hb : IsWall P σ b) (hc : IsWall P σ c) (hh : IsWall P σ h) :
    h = a ∨ h = b ∨ h = c := by
  have hsub : ({a, b, c} : Finset ↥P) ⊆ wallSet P σ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [wallSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset ↥P).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset ↥P) = wallSet P σ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact le_of_eq htri.2)
  have hmem : h ∈ ({a, b, c} : Finset ↥P) := by
    rw [heq, wallSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hh⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

-- Unique 3rd point on a triple line join a b.
lemma exists_third_on_triple {P : Finset RP2} {a b : ↥P} (hab : a ≠ b)
    (hcard : (linePoints P (join a.1 b.1)).card = 3) :
    ∃ d : ↥P, d ≠ a ∧ d ≠ b ∧ incident d.1 (join a.1 b.1) ∧
      ∀ x : ↥P, incident x.1 (join a.1 b.1) → x = a ∨ x = b ∨ x = d := by
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have ha_mem : a.1 ∈ linePoints P (join a.1 b.1) :=
    Finset.mem_filter.mpr ⟨a.2, incident_join_left hab'⟩
  have hb_mem : b.1 ∈ linePoints P (join a.1 b.1) :=
    Finset.mem_filter.mpr ⟨b.2, incident_join_right hab'⟩
  have hsub : ({a.1, b.1} : Finset RP2) ⊆ linePoints P (join a.1 b.1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hne : ((linePoints P (join a.1 b.1)) \ {a.1, b.1}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
    have h2 : ({a.1, b.1} : Finset RP2).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab']), Finset.card_singleton]
    omega
  obtain ⟨d0, hd0⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hd0
  push Not at hd0
  have hd_mem : d0 ∈ P := (Finset.mem_filter.mp hd0.1).1
  have hd_inc : incident d0 (join a.1 b.1) := (Finset.mem_filter.mp hd0.1).2
  let d : ↥P := ⟨d0, hd_mem⟩
  have hda : d ≠ a := fun h => hd0.2.1 (congrArg Subtype.val h)
  have hdb : d ≠ b := fun h => hd0.2.2 (congrArg Subtype.val h)
  have hsub3 : ({a.1, b.1, d0} : Finset RP2) ⊆ linePoints P (join a.1 b.1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact ha_mem | exact hb_mem | exact hd0.1
  have hcard3 : ({a.1, b.1, d0} : Finset RP2).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab', Ne.symm hd0.2.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hd0.2.2]), Finset.card_singleton]
  have heq : ({a.1, b.1, d0} : Finset RP2) = linePoints P (join a.1 b.1) :=
    Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard3, hcard])
  refine ⟨d, hda, hdb, hd_inc, fun x hx => ?_⟩
  have hx_mem : x.1 ∈ ({a.1, b.1, d0} : Finset RP2) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨x.2, hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

-- Helper: positive linear combination in the 2D orthogonal complement of v.
lemma vec_in_span_two {u1 u2 u3 v : Vec3}
    (hv : v ≠ (0, 0, 0)) (h1v : dot3 u1 v = 0) (h2v : dot3 u2 v = 0) (h3v : dot3 u3 v = 0)
    (h12 : cross3 u1 u2 ≠ (0, 0, 0)) :
    ∃ α β : ℝ, u3 = add3 (smul3 α u1) (smul3 β u2) := by
  have hdet : det3 u1 u2 v ≠ 0 := by
    have hdot_ne : dot3 (cross3 u1 u2) v ≠ 0 := by
      have hprop : cross3 (cross3 u1 u2) v = (0, 0, 0) := by
        have hid : cross3 (cross3 u1 u2) v =
            add3 (smul3 (dot3 u1 v) u2) (smul3 (-dot3 u2 v) u1) := by
          simp only [cross3, dot3, add3, smul3]; ext <;> ring
        rw [hid, h1v, h2v]; simp [smul3, add3]
      obtain ⟨c, hc, hv_eq⟩ := (cross3_eq_zero_iff h12 hv).mp hprop
      rw [hv_eq, dot3_smul_right]
      exact mul_ne_zero hc (ne_of_gt (dot3_self_pos h12))
    simpa only [det3] using hdot_ne
  let D := det3 u1 u2 v
  let α := det3 u3 u2 v / D
  let β := det3 u1 u3 v / D
  refine ⟨α, β, ?_⟩
  have hcramer :
      D * u3.1 = det3 u3 u2 v * u1.1 + det3 u1 u3 v * u2.1 + det3 u1 u2 u3 * v.1 ∧
      D * u3.2.1 = det3 u3 u2 v * u1.2.1 + det3 u1 u3 v * u2.2.1 + det3 u1 u2 u3 * v.2.1 ∧
      D * u3.2.2 = det3 u3 u2 v * u1.2.2 + det3 u1 u3 v * u2.2.2 + det3 u1 u2 u3 * v.2.2 := by
    rcases u1 with ⟨a1, a2, a3⟩; rcases u2 with ⟨b1, b2, b3⟩
    rcases u3 with ⟨c1, c2, c3⟩; rcases v with ⟨v1, v2, v3⟩
    simp only [D, det3, dot3, cross3]
    exact ⟨by ring, by ring, by ring⟩
  obtain ⟨h1, h2, h3⟩ := hcramer
  have hdet3_0 : det3 u1 u2 u3 = 0 := by
    -- cross3 u1 u2 is proportional to v, and dot3 u3 v = 0
    have hprop : cross3 (cross3 u1 u2) v = (0, 0, 0) := by
      have hid : cross3 (cross3 u1 u2) v =
          add3 (smul3 (dot3 u1 v) u2) (smul3 (-dot3 u2 v) u1) := by
        simp only [cross3, dot3, add3, smul3]; ext <;> ring
      rw [hid, h1v, h2v]; simp [smul3, add3]
    obtain ⟨c, hc, hv_eq⟩ := (cross3_eq_zero_iff h12 hv).mp hprop
    have hdot : dot3 (cross3 u1 u2) u3 = 0 := by
      have hcomm : dot3 (cross3 u1 u2) u3 * c = dot3 u3 (smul3 c (cross3 u1 u2)) := by
        simp only [dot3, smul3]; ring
      rw [← hv_eq, h3v] at hcomm
      exact (mul_eq_zero.mp hcomm).resolve_right hc
    simpa only [det3] using hdot
  rw [hdet3_0, zero_mul, add_zero] at h1 h2 h3
  have hD : D ≠ 0 := hdet
  have hcancel : ∀ a b : ℝ, D * (a / D * b) = a * b := fun a b => by
    rw [← mul_assoc, mul_div_cancel₀ _ hD]
  ext
  · apply mul_left_cancel₀ hD
    simp only [add3, smul3, α, β]
    rw [mul_add, hcancel, hcancel]; exact h1
  · apply mul_left_cancel₀ hD
    simp only [add3, smul3, α, β]
    rw [mul_add, hcancel, hcancel]; exact h2
  · apply mul_left_cancel₀ hD
    simp only [add3, smul3, α, β]
    rw [mul_add, hcancel, hcancel]; exact h3

lemma exists_pos_perturb_subset' {P : Finset RP2} (S : Finset ↥P)
    (vecs : ↥P → Vec3) {x : Vec3} (hx : ∀ k ∈ S, 0 < dot3 (vecs k) x) (v : Vec3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ S, 0 < dot3 (vecs k) (add3 x (smul3 ε v)) := by
  by_cases hS : S.Nonempty
  · let T : Finset ℝ := S.image (fun k =>
      if dot3 (vecs k) v < 0 then dot3 (vecs k) x / (-(dot3 (vecs k) v)) else 1)
    have hT_ne : T.Nonempty := hS.image _
    have hT_pos : ∀ r ∈ T, 0 < r := by
      intro r hr; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      split_ifs with hlt
      · exact div_pos (hx k hk) (by linarith)
      · norm_num
    let m := T.min' hT_ne
    have hm_pos : 0 < m := hT_pos m (Finset.min'_mem T hT_ne)
    refine ⟨m / 2, by linarith, fun k hk => ?_⟩
    rw [dot3_add_right, dot3_smul_right]
    by_cases hlt : dot3 (vecs k) v < 0
    · have hm_le : m ≤ dot3 (vecs k) x / (-(dot3 (vecs k) v)) :=
        Finset.min'_le T _ (Finset.mem_image.mpr ⟨k, hk, by simp [hlt]⟩)
      have hpos : 0 < -(dot3 (vecs k) v) := by linarith
      have hmul : m * (-(dot3 (vecs k) v)) ≤ dot3 (vecs k) x := (le_div_iff₀ hpos).mp hm_le
      nlinarith only [hm_pos, hpos, hmul, hx k hk]
    · push Not at hlt; nlinarith only [hm_pos, hlt, hx k hk]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
    exact ⟨1, by norm_num, fun _ hk => (Finset.notMem_empty _ hk).elim⟩


lemma det3_cross3_ne_zero {u1 u2 v : Vec3} (hv : v ≠ (0, 0, 0))
    (h1v : dot3 u1 v = 0) (h2v : dot3 u2 v = 0) (h12 : cross3 u1 u2 ≠ (0, 0, 0)) :
    det3 u1 u2 v ≠ 0 := by
  have hprop : cross3 (cross3 u1 u2) v = (0, 0, 0) := by
    have hid : cross3 (cross3 u1 u2) v =
        add3 (smul3 (dot3 u1 v) u2) (smul3 (-dot3 u2 v) u1) := by
      simp only [cross3, dot3, add3, smul3]; ext <;> ring
    rw [hid, h1v, h2v]; simp [smul3, add3]
  obtain ⟨c, hc, hv_eq⟩ := (cross3_eq_zero_iff h12 hv).mp hprop
  have hdot : dot3 (cross3 u1 u2) v ≠ 0 := by
    rw [hv_eq, dot3_smul_right]; exact mul_ne_zero hc (ne_of_gt (dot3_self_pos h12))
  simpa only [det3] using hdot

lemma exists_vec_with_dots {u1 u2 v : Vec3} (hD : det3 u1 u2 v ≠ 0) (r1 r2 : ℝ) :
    ∃ w : Vec3, dot3 u1 w = r1 ∧ dot3 u2 w = r2 := by
  let p1 := cross3 u2 v
  let p2 := cross3 v u1
  let w := add3 (smul3 (r1 / det3 u1 u2 v) p1) (smul3 (r2 / det3 u1 u2 v) p2)
  refine ⟨w, ?_, ?_⟩
  · have ha1 : dot3 u1 p1 = det3 u1 u2 v := by dsimp only [p1]; unfold det3; simp only [dot3, cross3]; ring
    have ha2 : dot3 u1 p2 = 0 := by simp only [p2, dot3, cross3]; ring
    simp only [w, dot3_add_right, dot3_smul_right, ha1, ha2, mul_zero, add_zero]
    exact div_mul_cancel₀ r1 hD
  · have hb1 : dot3 u2 p1 = 0 := by simp only [p1, dot3, cross3]; ring
    have hb2 : dot3 u2 p2 = det3 u1 u2 v := by dsimp only [p2]; unfold det3; simp only [dot3, cross3]; ring
    simp only [w, dot3_add_right, dot3_smul_right, hb1, hb2, mul_zero, zero_add]
    exact div_mul_cancel₀ r2 hD

end Conjectures.Goldbach.GreenTao2013
