import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridExtract

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

private lemma dot3_add_left (a b c : Vec3) : dot3 (add3 a b) c = dot3 a c + dot3 b c := by
  simp only [dot3, add3]; ring

private lemma exists_perp_onb {h : Vec3} (hh : h ≠ (0, 0, 0)) :
    ∃ e1 e2 : Vec3,
      dot3 h e1 = 0 ∧ dot3 h e2 = 0 ∧
      dot3 e1 e1 = 1 ∧ dot3 e2 e2 = 1 ∧ dot3 e1 e2 = 0 := by
  have hex : ∃ a : Vec3, cross3 h a ≠ (0, 0, 0) := by
    by_contra hall; push Not at hall
    have h1 := hall (1, 0, 0)
    have h2 := hall (0, 1, 0)
    have h3 := hall (0, 0, 1)
    rcases h with ⟨x, y, z⟩
    simp only [cross3, Prod.mk.injEq] at h1 h2 h3
    apply hh; ext <;> dsimp <;> linarith only [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  obtain ⟨a, ha⟩ := hex
  let u1 := cross3 h a
  let u2 := cross3 h u1
  have hu1_h : dot3 h u1 = 0 := by
    rcases h with ⟨h1, h2, h3⟩; rcases a with ⟨a1, a2, a3⟩
    simp only [u1, dot3, cross3]; ring
  have hu2_h : dot3 h u2 = 0 := by
    rcases h with ⟨h1, h2, h3⟩; rcases u1 with ⟨b1, b2, b3⟩
    simp only [u2, dot3, cross3]; ring
  have hu2_u1 : dot3 u1 u2 = 0 := by
    rcases h with ⟨h1, h2, h3⟩; rcases u1 with ⟨b1, b2, b3⟩
    simp only [u2, dot3, cross3]; ring
  have hu2_ne : u2 ≠ (0, 0, 0) := by
    intro h0
    obtain ⟨t, ht, heq⟩ := (cross3_eq_zero_iff hh ha).mp h0
    have hdot : dot3 h (cross3 h a) = 0 := hu1_h
    rw [heq, dot3_smul_right] at hdot
    exact (mul_ne_zero ht (ne_of_gt (dot3_self_pos hh))) hdot
  have h1pos : 0 < dot3 u1 u1 := dot3_self_pos ha
  have h2pos : 0 < dot3 u2 u2 := dot3_self_pos hu2_ne
  let s1 := Real.sqrt (dot3 u1 u1)
  let s2 := Real.sqrt (dot3 u2 u2)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr h1pos
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr h2pos
  refine ⟨smul3 s1⁻¹ u1, smul3 s2⁻¹ u2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dot3_smul_right, hu1_h, mul_zero]
  · rw [dot3_smul_right, hu2_h, mul_zero]
  · rw [dot3_smul_left, dot3_smul_right]
    have hsq : s1 * s1 = dot3 u1 u1 := Real.mul_self_sqrt (le_of_lt h1pos)
    rw [← hsq]; field_simp [ne_of_gt hs1]
  · rw [dot3_smul_left, dot3_smul_right]
    have hsq : s2 * s2 = dot3 u2 u2 := Real.mul_self_sqrt (le_of_lt h2pos)
    rw [← hsq]; field_simp [ne_of_gt hs2]
  · rw [dot3_smul_left, dot3_smul_right, hu2_u1, mul_zero, mul_zero]

private lemma upper_semi_det_pos {x1 y1 x2 y2 : ℝ}
    (hu1 : x1 ^ 2 + y1 ^ 2 = 1) (hu2 : x2 ^ 2 + y2 ^ 2 = 1)
    (hy1 : 0 < y1 ∨ (y1 = 0 ∧ x1 = 1)) (hy2 : 0 < y2 ∨ (y2 = 0 ∧ x2 = 1))
    (hlt : x2 < x1) : 0 < x1 * y2 - y1 * x2 := by
  have hy1_nn : 0 ≤ y1 := by rcases hy1 with h | ⟨h, _⟩ <;> linarith only [h]
  have hy2_nn : 0 ≤ y2 := by rcases hy2 with h | ⟨h, _⟩ <;> linarith only [h]
  have hy2_pos : 0 < y2 := by
    rcases hy2 with h | ⟨_, hx2⟩
    · exact h
    · exfalso; nlinarith only [hu1, hx2, hlt]
  by_cases hx2 : 0 ≤ x2
  · have hy1_lt : y1 < y2 := by nlinarith only [hu1, hu2, hy1_nn, hy2_nn, hx2, hlt]
    nlinarith only [hx2, hlt, hy1_nn, hy2_pos, hy1_lt]
  · push Not at hx2
    by_cases hx1 : 0 ≤ x1
    · rcases eq_or_lt_of_le hx1 with rfl | hx1p
      · have hy1p : 0 < y1 := by nlinarith only [hu1, hy1_nn]
        nlinarith only [hx2, hy1p]
      · nlinarith only [hx1p, hy2_pos, hx2, hy1_nn]
    · push Not at hx1
      have hy2_lt : y2 < y1 := by nlinarith only [hu1, hu2, hy1_nn, hy2_nn, hx1, hx2, hlt]
      nlinarith only [hx1, hx2, hlt, hy2_pos, hy2_lt]

private lemma onb_comb_ne_zero {e1 e2 : Vec3} {x y : ℝ}
    (h11 : dot3 e1 e1 = 1) (h22 : dot3 e2 e2 = 1) (h12 : dot3 e1 e2 = 0)
    (hxy : x ^ 2 + y ^ 2 = 1) : add3 (smul3 x e1) (smul3 y e2) ≠ (0, 0, 0) := by
  intro h0
  have hd1 := congrArg (dot3 e1) h0
  have hd2 := congrArg (dot3 e2) h0
  have h21 : dot3 e2 e1 = 0 := by simp only [dot3] at h12 ⊢; linarith only [h12]
  rw [dot3_add_right, dot3_smul_right, dot3_smul_right, h11, h12] at hd1
  rw [dot3_add_right, dot3_smul_right, dot3_smul_right, h21, h22] at hd2
  have h01 : dot3 e1 (0, 0, 0) = 0 := by simp [dot3]
  have h02 : dot3 e2 (0, 0, 0) = 0 := by simp [dot3]
  rw [h01] at hd1; rw [h02] at hd2
  nlinarith only [hxy, hd1, hd2]

private lemma perp_eq_onb_comb {h e1 e2 v : Vec3} (hh : h ≠ (0, 0, 0))
    (he1 : dot3 h e1 = 0) (he2 : dot3 h e2 = 0)
    (h11 : dot3 e1 e1 = 1) (h22 : dot3 e2 e2 = 1) (h12 : dot3 e1 e2 = 0)
    (hv : dot3 h v = 0) :
    v = add3 (smul3 (dot3 e1 v) e1) (smul3 (dot3 e2 v) e2) := by
  let w := add3 v (add3 (smul3 (-dot3 e1 v) e1) (smul3 (-dot3 e2 v) e2))
  have hwh : dot3 h w = 0 := by
    simp only [w, dot3_add_right, dot3_smul_right, hv, he1, he2]; ring
  have hwe1 : dot3 e1 w = 0 := by
    simp only [w, dot3_add_right, dot3_smul_right, h11, h12]; ring
  have hwe2 : dot3 e2 w = 0 := by
    have h21 : dot3 e2 e1 = 0 := by simp only [dot3] at h12 ⊢; linarith only [h12]
    simp only [w, dot3_add_right, dot3_smul_right, h21, h22]; ring
  have hw0 : w = (0, 0, 0) := by
    by_contra hwne
    have hcross_ne : cross3 e1 e2 ≠ (0, 0, 0) := by
      intro hc
      have he1_ne : e1 ≠ (0, 0, 0) := fun h0 => by rw [h0] at h11; simp [dot3] at h11
      have he2_ne : e2 ≠ (0, 0, 0) := fun h0 => by rw [h0] at h22; simp [dot3] at h22
      obtain ⟨t, ht, heq⟩ := (cross3_eq_zero_iff he1_ne he2_ne).mp hc
      rw [heq, dot3_smul_right, h11] at h12; exact ht (by linarith only [h12])
    have hp1 : cross3 (cross3 e1 e2) h = (0, 0, 0) := by
      have hid : cross3 (cross3 e1 e2) h = add3 (smul3 (dot3 e1 h) e2) (smul3 (-dot3 e2 h) e1) := by
        rcases e1 with ⟨a1, a2, a3⟩; rcases e2 with ⟨b1, b2, b3⟩; rcases h with ⟨c1, c2, c3⟩
        simp only [cross3, dot3, add3, smul3]; ext <;> ring
      have h1 : dot3 e1 h = 0 := by simp only [dot3] at he1 ⊢; linarith only [he1]
      have h2 : dot3 e2 h = 0 := by simp only [dot3] at he2 ⊢; linarith only [he2]
      rw [hid, h1, h2]; simp [smul3, add3]
    have hp2 : cross3 (cross3 e1 e2) w = (0, 0, 0) := by
      have hid : cross3 (cross3 e1 e2) w = add3 (smul3 (dot3 e1 w) e2) (smul3 (-dot3 e2 w) e1) := by
        rcases e1 with ⟨a1, a2, a3⟩; rcases e2 with ⟨b1, b2, b3⟩; rcases w with ⟨c1, c2, c3⟩
        simp only [cross3, dot3, add3, smul3]; ext <;> ring
      rw [hid, hwe1, hwe2]; simp [smul3, add3]
    obtain ⟨t1, ht1, hheq⟩ := (cross3_eq_zero_iff hcross_ne hh).mp hp1
    obtain ⟨t2, ht2, hweq⟩ := (cross3_eq_zero_iff hcross_ne hwne).mp hp2
    rw [hheq, hweq, dot3_smul_left, dot3_smul_right] at hwh
    exact (mul_ne_zero ht1 (mul_ne_zero ht2 (ne_of_gt (dot3_self_pos hcross_ne)))) hwh
  rcases v with ⟨v1, v2, v3⟩; rcases e1 with ⟨a1, a2, a3⟩; rcases e2 with ⟨b1, b2, b3⟩
  simp only [w, add3, smul3, Prod.mk.injEq] at hw0 ⊢
  exact ⟨by linarith only [hw0.1], by linarith only [hw0.2.1], by linarith only [hw0.2.2]⟩

private lemma vec_zero_of_perp_det3 (d x y z : Vec3)
    (h1 : dot3 d x = 0) (h2 : dot3 d y = 0) (h3 : dot3 d z = 0) (hd : det3 x y z ≠ 0) :
    d = (0, 0, 0) := by
  rcases d with ⟨d1, d2, d3⟩; rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩; rcases z with ⟨z1, z2, z3⟩
  simp only [dot3] at h1 h2 h3; unfold det3 at hd; simp only [dot3, cross3] at hd
  have e1 : d1 * ((x2 * y3 - x3 * y2) * z1 + (x3 * y1 - x1 * y3) * z2 + (x1 * y2 - x2 * y1) * z3) = 0 := by
    have : d1 * ((x2 * y3 - x3 * y2) * z1 + (x3 * y1 - x1 * y3) * z2 + (x1 * y2 - x2 * y1) * z3) =
      (y2 * z3 - y3 * z2) * (d1 * x1 + d2 * x2 + d3 * x3) +
      (z2 * x3 - z3 * x2) * (d1 * y1 + d2 * y2 + d3 * y3) +
      (x2 * y3 - x3 * y2) * (d1 * z1 + d2 * z2 + d3 * z3) := by ring
    rw [this, h1, h2, h3]; ring
  have e2 : d2 * ((x2 * y3 - x3 * y2) * z1 + (x3 * y1 - x1 * y3) * z2 + (x1 * y2 - x2 * y1) * z3) = 0 := by
    have : d2 * ((x2 * y3 - x3 * y2) * z1 + (x3 * y1 - x1 * y3) * z2 + (x1 * y2 - x2 * y1) * z3) =
      (y3 * z1 - y1 * z3) * (d1 * x1 + d2 * x2 + d3 * x3) +
      (z3 * x1 - z1 * x3) * (d1 * y1 + d2 * y2 + d3 * y3) +
      (x3 * y1 - x1 * y3) * (d1 * z1 + d2 * z2 + d3 * z3) := by ring
    rw [this, h1, h2, h3]; ring
  have e3 : d3 * ((x2 * y3 - x3 * y2) * z1 + (x3 * y1 - x1 * y3) * z2 + (x1 * y2 - x2 * y1) * z3) = 0 := by
    have : d3 * ((x2 * y3 - x3 * y2) * z1 + (x3 * y1 - x1 * y3) * z2 + (x1 * y2 - x2 * y1) * z3) =
      (y1 * z2 - y2 * z1) * (d1 * x1 + d2 * x2 + d3 * x3) +
      (z1 * x2 - z2 * x1) * (d1 * y1 + d2 * y2 + d3 * y3) +
      (x1 * y2 - x2 * y1) * (d1 * z1 + d2 * z2 + d3 * z3) := by ring
    rw [this, h1, h2, h3]; ring
  have hd' : (x2 * y3 - x3 * y2) * z1 + (x3 * y1 - x1 * y3) * z2 + (x1 * y2 - x2 * y1) * z3 ≠ 0 := by
    intro h0; apply hd; linarith only [h0]
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_right hd')
    (Prod.ext ((mul_eq_zero.mp e2).resolve_right hd') ((mul_eq_zero.mp e3).resolve_right hd'))

-- If v is on the boundary of triangle σ with dot3 p v = 0 and dot3 q0 v = 0 (q0 ≠ p)
-- and signed dot3 >= 0 for all g ∈ P, then v must vanish on one of the other two walls w1, w2!
private lemma triangle_boundary_hits_wall {P : Finset RP2} {σ : ↥P → Bool}
    (htri : IsTriangle P σ) {p w1 w2 q0 : ↥P}
    (hw1p : w1 ≠ p) (hw2p : w2 ≠ p) (hw12 : w1 ≠ w2) (hq0p : q0 ≠ p)
    (hp : IsWall P σ p) (hw1 : IsWall P σ w1) (hw2 : IsWall P σ w2)
    {v : Vec3} (hvp : dot3 (repVec p.1) v = 0) (hvq : dot3 (repVec q0.1) v = 0)
    (hnn : ∀ g : ↥P, 0 ≤ signVal (σ g) * dot3 (repVec g.1) v) :
    dot3 (repVec w1.1) v = 0 ∨ dot3 (repVec w2.1) v = 0 := by
  by_contra hne; push Not at hne
  have hw1p_pos : 0 < signVal (σ w1) * dot3 (repVec w1.1) v :=
    lt_of_le_of_ne (hnn w1) (Ne.symm (mul_ne_zero (signVal_ne_zero _) hne.1))
  have hw2p_pos : 0 < signVal (σ w2) * dot3 (repVec w2.1) v :=
    lt_of_le_of_ne (hnn w2) (Ne.symm (mul_ne_zero (signVal_ne_zero _) hne.2))
  have hdet_ne : det3 (repVec p.1) (repVec w1.1) (repVec w2.1) ≠ 0 :=
    triangle_walls_linIndep htri.1 hw1p.symm hw12 hw2p hp hw1 hw2
  obtain ⟨u_p, _, _, hu_p1, hu_p2, hu_pp, hu_pnn⟩ :=
    triangle_vertex_nonneg htri hw12 hw2p hw1p.symm hw1 hw2 hp
  obtain ⟨u_1, _, _, hu_1p, hu_12, hu_11, hu_1nn⟩ :=
    triangle_vertex_nonneg htri hw2p.symm hw12.symm hw1p hp hw2 hw1
  obtain ⟨u_2, _, _, hu_2p, hu_21, hu_22, hu_2nn⟩ :=
    triangle_vertex_nonneg htri hw1p.symm hw12 hw2p hp hw1 hw2
  let sq := signVal (σ q0); let sp := signVal (σ p)
  let s1 := signVal (σ w1); let s2 := signVal (σ w2)
  let α := (sq * dot3 (repVec q0.1) u_p) / (sp * dot3 (repVec p.1) u_p)
  let β := (sq * dot3 (repVec q0.1) u_1) / (s1 * dot3 (repVec w1.1) u_1)
  let γ := (sq * dot3 (repVec q0.1) u_2) / (s2 * dot3 (repVec w2.1) u_2)
  have hβ : 0 ≤ β := div_nonneg (hu_1nn q0) (le_of_lt hu_11)
  have hγ : 0 ≤ γ := div_nonneg (hu_2nn q0) (le_of_lt hu_22)
  let diff := add3 (smul3 sq (repVec q0.1))
    (add3 (smul3 (-(α * sp)) (repVec p.1))
      (add3 (smul3 (-(β * s1)) (repVec w1.1)) (smul3 (-(γ * s2)) (repVec w2.1))))
  have hdu_p : dot3 diff u_p = 0 := by
    have hexp : dot3 diff u_p = sq * dot3 (repVec q0.1) u_p -
        α * (sp * dot3 (repVec p.1) u_p) - β * (s1 * dot3 (repVec w1.1) u_p) -
        γ * (s2 * dot3 (repVec w2.1) u_p) := by simp only [diff, dot3_add_left, dot3_smul_left]; ring
    rw [hexp, hu_p1, hu_p2, div_mul_cancel₀ _ (ne_of_gt hu_pp)]; ring
  have hdu_1 : dot3 diff u_1 = 0 := by
    have hexp : dot3 diff u_1 = sq * dot3 (repVec q0.1) u_1 -
        α * (sp * dot3 (repVec p.1) u_1) - β * (s1 * dot3 (repVec w1.1) u_1) -
        γ * (s2 * dot3 (repVec w2.1) u_1) := by simp only [diff, dot3_add_left, dot3_smul_left]; ring
    rw [hexp, hu_1p, hu_12, div_mul_cancel₀ _ (ne_of_gt hu_11)]; ring
  have hdu_2 : dot3 diff u_2 = 0 := by
    have hexp : dot3 diff u_2 = sq * dot3 (repVec q0.1) u_2 -
        α * (sp * dot3 (repVec p.1) u_2) - β * (s1 * dot3 (repVec w1.1) u_2) -
        γ * (s2 * dot3 (repVec w2.1) u_2) := by simp only [diff, dot3_add_left, dot3_smul_left]; ring
    rw [hexp, hu_2p, hu_21, div_mul_cancel₀ _ (ne_of_gt hu_22)]; ring
  have hdet_u : det3 u_p u_1 u_2 ≠ 0 := by
    have hprod : det3 (repVec p.1) (repVec w1.1) (repVec w2.1) * det3 u_p u_1 u_2 =
        dot3 (repVec p.1) u_p * dot3 (repVec w1.1) u_1 * dot3 (repVec w2.1) u_2 := by
      have hcb : ∀ (a b c x y z : Vec3),
          det3 a b c * det3 x y z =
            dot3 a x * (dot3 b y * dot3 c z - dot3 b z * dot3 c y) -
            dot3 a y * (dot3 b x * dot3 c z - dot3 b z * dot3 c x) +
            dot3 a z * (dot3 b x * dot3 c y - dot3 b y * dot3 c x) := by
        intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ ⟨z1, z2, z3⟩
        unfold det3; simp only [dot3, cross3]; ring
      rw [hcb, hu_p1, hu_p2, hu_1p, hu_12, hu_2p, hu_21]; ring
    intro h0; rw [h0, mul_zero] at hprod
    have hp0 : dot3 (repVec p.1) u_p ≠ 0 := fun h => by rw [h, mul_zero] at hu_pp; exact lt_irrefl 0 hu_pp
    have h10 : dot3 (repVec w1.1) u_1 ≠ 0 := fun h => by rw [h, mul_zero] at hu_11; exact lt_irrefl 0 hu_11
    have h20 : dot3 (repVec w2.1) u_2 ≠ 0 := fun h => by rw [h, mul_zero] at hu_22; exact lt_irrefl 0 hu_22
    exact mul_ne_zero (mul_ne_zero hp0 h10) h20 hprod.symm
  have hdiff0 : diff = (0, 0, 0) := vec_zero_of_perp_det3 diff u_p u_1 u_2 hdu_p hdu_1 hdu_2 hdet_u
  have hd_v : dot3 diff v = 0 := by rw [hdiff0]; simp [dot3]
  have hexp_v : dot3 diff v = sq * dot3 (repVec q0.1) v - α * (sp * dot3 (repVec p.1) v) -
      β * (s1 * dot3 (repVec w1.1) v) - γ * (s2 * dot3 (repVec w2.1) v) := by
    simp only [diff, dot3_add_left, dot3_smul_left]; ring
  rw [hvq, hvp, mul_zero, mul_zero, mul_zero] at hexp_v
  have hβ0 : β = 0 := by nlinarith only [hd_v, hexp_v, hβ, hγ, hw1p_pos, hw2p_pos]
  have hγ0 : γ = 0 := by nlinarith only [hd_v, hexp_v, hβ, hγ, hw1p_pos, hw2p_pos]
  simp only [diff, hβ0, hγ0] at hdiff0
  apply hq0p; apply Subtype.ext
  rw [← mkRP2_repVec q0.1, ← mkRP2_repVec p.1, mkRP2_eq_iff (repVec_ne_zero q0.1) (repVec_ne_zero p.1)]
  have hsq : sq ≠ 0 := signVal_ne_zero _
  have hαsp : α * sp ≠ 0 := by
    intro hα0; apply repVec_ne_zero q0.1
    simp only [add3, smul3, zero_mul, neg_zero, add_zero, hα0, Prod.mk.injEq] at hdiff0
    exact Prod.ext ((mul_eq_zero.mp hdiff0.1).resolve_left hsq)
      (Prod.ext ((mul_eq_zero.mp hdiff0.2.1).resolve_left hsq) ((mul_eq_zero.mp hdiff0.2.2).resolve_left hsq))
  refine ⟨sq / (α * sp), div_ne_zero hsq hαsp, ?_⟩
  simp only [add3, smul3, zero_mul, neg_zero, add_zero, Prod.mk.injEq] at hdiff0
  apply Prod.ext
  · change (repVec p.1).1 = sq / (α * sp) * (repVec q0.1).1
    apply mul_left_cancel₀ hαsp
    have hmul : (α * sp) * (sq / (α * sp) * (repVec q0.1).1) = sq * (repVec q0.1).1 := by rw [← mul_assoc, mul_div_cancel₀ _ hαsp]
    linarith only [hmul, hdiff0.1]
  · apply Prod.ext
    · change (repVec p.1).2.1 = sq / (α * sp) * (repVec q0.1).2.1
      apply mul_left_cancel₀ hαsp
      have hmul : (α * sp) * (sq / (α * sp) * (repVec q0.1).2.1) = sq * (repVec q0.1).2.1 := by rw [← mul_assoc, mul_div_cancel₀ _ hαsp]
      linarith only [hmul, hdiff0.2.1]
    · change (repVec p.1).2.2 = sq / (α * sp) * (repVec q0.1).2.2
      apply mul_left_cancel₀ hαsp
      have hmul : (α * sp) * (sq / (α * sp) * (repVec q0.1).2.2) = sq * (repVec q0.1).2.2 := by rw [← mul_assoc, mul_div_cancel₀ _ hαsp]
      linarith only [hmul, hdiff0.2.2]

private lemma upper_semi_unit_rep {p l : RP2} {e1 e2 : Vec3}
    (he1 : dot3 (repVec p) e1 = 0) (he2 : dot3 (repVec p) e2 = 0)
    (h11 : dot3 e1 e1 = 1) (h22 : dot3 e2 e2 = 1) (h12 : dot3 e1 e2 = 0)
    (hl : incident p l) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ (0 < y ∨ (y = 0 ∧ x = 1)) ∧
      ∀ hv : add3 (smul3 x e1) (smul3 y e2) ≠ (0, 0, 0),
        mkRP2 (add3 (smul3 x e1) (smul3 y e2)) hv = l := by
  have hdot : dot3 (repVec p) (repVec l) = 0 := (incident_iff_dot3_repVec p l).mp hl
  have hcomb := perp_eq_onb_comb (repVec_ne_zero p) he1 he2 h11 h22 h12 hdot
  let a := dot3 e1 (repVec l)
  let b := dot3 e2 (repVec l)
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    have ha0 : a = 0 := by nlinarith only [hle]
    have hb0 : b = 0 := by nlinarith only [hle]
    apply repVec_ne_zero l; rw [hcomb]; simp [a, b, ha0, hb0, smul3, add3]
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hab_pos
  have hnorm : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    have hsq : r * r = a ^ 2 + b ^ 2 := Real.mul_self_sqrt (le_of_lt hab_pos)
    field_simp [ne_of_gt hr]; nlinarith only [hsq]
  by_cases hpos : 0 < b ∨ (b = 0 ∧ 0 < a)
  · refine ⟨a / r, b / r, hnorm, ?_, fun hv => ?_⟩
    · rcases hpos with hb | ⟨hb, ha⟩
      · exact Or.inl (div_pos hb hr)
      · right; refine ⟨by rw [hb, zero_div], ?_⟩
        have h1 : (a / r) ^ 2 = 1 := by rw [hb, zero_div] at hnorm; linarith only [hnorm]
        have h2 : 0 < a / r := div_pos ha hr
        nlinarith only [h1, h2]
    · rw [← mkRP2_repVec l, mkRP2_eq_iff hv (repVec_ne_zero l)]
      refine ⟨r, ne_of_gt hr, ?_⟩
      rw [hcomb]; rcases e1 with ⟨u1, u2, u3⟩; rcases e2 with ⟨w1, w2, w3⟩
      simp only [smul3, add3, Prod.mk.injEq, a, b]
      refine ⟨by field_simp [ne_of_gt hr], by field_simp [ne_of_gt hr], by field_simp [ne_of_gt hr]⟩
  · push Not at hpos
    refine ⟨-(a / r), -(b / r), by linarith only [hnorm], ?_, fun hv => ?_⟩
    · rcases lt_or_eq_of_le hpos.1 with hb | hb
      · exact Or.inl (by linarith only [div_neg_of_neg_of_pos hb hr])
      · right; refine ⟨by rw [hb, zero_div, neg_zero], ?_⟩
        have ha_neg : a < 0 := by
          have ha_le := hpos.2 hb
          by_contra hge; push Not at hge
          have ha0 : a = 0 := le_antisymm ha_le hge
          rw [ha0, hb] at hab_pos; norm_num at hab_pos
        have h1 : (-(a / r)) ^ 2 = 1 := by rw [hb, zero_div] at hnorm; linarith only [hnorm]
        have h2 : 0 < -(a / r) := by linarith only [div_neg_of_neg_of_pos ha_neg hr]
        nlinarith only [h1, h2]
    · rw [← mkRP2_repVec l, mkRP2_eq_iff hv (repVec_ne_zero l)]
      refine ⟨-r, neg_ne_zero.mpr (ne_of_gt hr), ?_⟩
      rw [hcomb]; rcases e1 with ⟨u1, u2, u3⟩; rcases e2 with ⟨w1, w2, w3⟩
      simp only [smul3, add3, Prod.mk.injEq, a, b]
      refine ⟨by field_simp [ne_of_gt hr]; ring, by field_simp [ne_of_gt hr]; ring, by field_simp [ne_of_gt hr]; ring⟩

-- Linearly ordered chambers along a single dual line p^*.
set_option maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem dual_line_chamber_chain {P : Finset RP2} (p : ↥P) :
    let Lp := (P.erase p.1).image (fun q => join p.1 q)
    ∃ (ls : Fin Lp.card → RP2) (σs : Fin (Lp.card - 1) → (↥P → Bool)),
      Function.Injective ls ∧
      (∀ i, ls i ∈ Lp) ∧
      (∀ l ∈ Lp, ∃ i, ls i = l) ∧
      (∀ i, Realizable P (σs i)) ∧
      (∀ i, IsWall P (σs i) p) ∧
      Function.Injective σs ∧
      (∀ (i : ℕ) (hi : i + 1 < Lp.card - 1) (q : ↥P),
        q ≠ p →
        (σs ⟨i, by omega⟩ q ≠ σs ⟨i + 1, hi⟩ q ↔ incident q.1 (ls ⟨i + 1, by omega⟩))) ∧
      (∀ (i : ℕ) (hi : i + 1 < Lp.card - 1),
        IsGoodChamber P (σs ⟨i, by omega⟩) →
        ∃ (a c : ↥P), a ≠ p ∧ c ≠ p ∧ a ≠ c ∧
          IsWall P (σs ⟨i, by omega⟩) a ∧
          (∀ q : ↥P, incident q.1 (ls ⟨i + 1, by omega⟩) ↔ q = p ∨ q = a ∨ q = c) ∧
          σs ⟨i + 1, hi⟩ = flipSign (flipSign (σs ⟨i, by omega⟩) a) c) := by
  intro Lp
  obtain ⟨e1, e2, he1, he2, h11, h22, h12⟩ := exists_perp_onb (repVec_ne_zero p.1)
  have hu_ex := fun (l : RP2) (hl : incident p.1 l) => upper_semi_unit_rep he1 he2 h11 h22 h12 hl
  let xCoord : RP2 → ℝ := fun l =>
    if h : incident p.1 l then Classical.choose (hu_ex l h) else 0
  let yCoord : RP2 → ℝ := fun l =>
    if h : incident p.1 l then Classical.choose (Classical.choose_spec (hu_ex l h)) else 0
  have hxy_spec : ∀ l ∈ Lp,
      xCoord l ^ 2 + yCoord l ^ 2 = 1 ∧ (0 < yCoord l ∨ (yCoord l = 0 ∧ xCoord l = 1)) ∧
      ∀ hv : add3 (smul3 (xCoord l) e1) (smul3 (yCoord l) e2) ≠ (0, 0, 0),
        mkRP2 (add3 (smul3 (xCoord l) e1) (smul3 (yCoord l) e2)) hv = l := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
    have hinc : incident p.1 (join p.1 q) := incident_join_left (Finset.mem_erase.mp hq).1.symm
    simpa only [xCoord, yCoord, hinc, ↓reduceDIte] using
      Classical.choose_spec (Classical.choose_spec (hu_ex (join p.1 q) hinc))
  have hx_inj : Set.InjOn (fun l => -xCoord l) (Lp : Set RP2) := by
    intro l1 hl1 l2 hl2 hneg
    have hxeq : xCoord l1 = xCoord l2 := by linarith only [hneg]
    have hs1 := hxy_spec l1 hl1; have hs2 := hxy_spec l2 hl2
    have hy1_nn : 0 ≤ yCoord l1 := by rcases hs1.2.1 with h | ⟨h, _⟩ <;> linarith only [h]
    have hy2_nn : 0 ≤ yCoord l2 := by rcases hs2.2.1 with h | ⟨h, _⟩ <;> linarith only [h]
    have hysq : yCoord l1 ^ 2 = yCoord l2 ^ 2 := by rw [hxeq] at hs1; linarith only [hs1.1, hs2.1]
    have hyeq : yCoord l1 = yCoord l2 := by nlinarith only [hysq, hy1_nn, hy2_nn]
    have hv1 := onb_comb_ne_zero h11 h22 h12 hs1.1
    have hv2 := onb_comb_ne_zero h11 h22 h12 hs2.1
    rw [← hs1.2.2 hv1, ← hs2.2.2 hv2]; congr 1; rw [hxeq, hyeq]
  let xs : Finset ℝ := Lp.image (fun l => -xCoord l)
  have hxs_card : xs.card = Lp.card := Finset.card_image_of_injOn hx_inj
  let eFin : Fin Lp.card ≃o xs := Finset.orderIsoOfFin xs hxs_card
  have hinv_ex : ∀ i : Fin Lp.card, ∃ l ∈ Lp, -xCoord l = (eFin i).1 := fun i =>
    Finset.mem_image.mp (eFin i).2
  let ls : Fin Lp.card → RP2 := fun i => Classical.choose (hinv_ex i)
  have hls_mem : ∀ i, ls i ∈ Lp := fun i => (Classical.choose_spec (hinv_ex i)).1
  have hls_x : ∀ i, -xCoord (ls i) = (eFin i).1 := fun i => (Classical.choose_spec (hinv_ex i)).2
  have hls_inj : Function.Injective ls := fun i j hij =>
    eFin.injective (Subtype.ext (by rw [← hls_x i, ← hls_x j, hij]))
  have hls_surj : ∀ l ∈ Lp, ∃ i, ls i = l := by
    intro l hl
    refine ⟨eFin.symm ⟨-xCoord l, Finset.mem_image_of_mem _ hl⟩, ?_⟩
    apply hx_inj (hls_mem _) hl
    dsimp only; rw [hls_x]; simp
  have hls_mono : ∀ i j : Fin Lp.card, i < j → xCoord (ls j) < xCoord (ls i) := by
    intro i j hij
    have hlt : (eFin i).1 < (eFin j).1 := eFin.strictMono hij
    rw [← hls_x i, ← hls_x j] at hlt; linarith only [hlt]
  let vOf : Fin Lp.card → Vec3 := fun i =>
    add3 (smul3 (xCoord (ls i)) e1) (smul3 (yCoord (ls i)) e2)
  let mid : Fin (Lp.card - 1) → Vec3 := fun i =>
    add3 (vOf ⟨i.1, by omega⟩) (vOf ⟨i.1 + 1, by omega⟩)
  have hq_dot : ∀ (q : ↥P) (hq : q ≠ p), ∃ (k : Fin Lp.card) (lam : ℝ),
      ls k = join p.1 q.1 ∧ lam ≠ 0 ∧
      ∀ (x y : ℝ), dot3 (repVec q.1) (add3 (smul3 x e1) (smul3 y e2)) =
        lam * (xCoord (ls k) * y - yCoord (ls k) * x) := by
    intro q hq
    obtain ⟨k, hk⟩ := hls_surj _ (Finset.mem_image.mpr ⟨q.1, Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hq, q.2⟩, rfl⟩)
    have hsk := hxy_spec (ls k) (hls_mem k)
    have hvk_ne : vOf k ≠ (0, 0, 0) := onb_comb_ne_zero h11 h22 h12 hsk.1
    have hinc_q : incident q.1 (ls k) := by rw [hk]; exact incident_join_right (Subtype.coe_ne_coe.mpr hq).symm
    have hdot_k : dot3 (repVec q.1) (vOf k) = 0 := by
      rw [← hsk.2.2 hvk_ne, incident_iff_dot3_repVec] at hinc_q
      have hrep := mkRP2_repVec (mkRP2 (vOf k) hvk_ne)
      rw [mkRP2_eq_iff (repVec_ne_zero _) hvk_ne] at hrep
      obtain ⟨c0, _, hceq⟩ := hrep
      have h1 := congrArg (dot3 (repVec q.1)) hceq
      rw [dot3_smul_right, hinc_q, mul_zero] at h1; exact h1
    let a1 := dot3 (repVec q.1) e1; let a2 := dot3 (repVec q.1) e2
    have h0eq : a1 * xCoord (ls k) + a2 * yCoord (ls k) = 0 := by
      have hexp : dot3 (repVec q.1) (vOf k) = xCoord (ls k) * a1 + yCoord (ls k) * a2 := by
        simp only [vOf, dot3_add_right, dot3_smul_right, a1, a2]
      linarith only [hdot_k, hexp]
    have ha_ne : a1 ≠ 0 ∨ a2 ≠ 0 := by
      by_contra h0; push Not at h0
      have hcross_ne : cross3 e1 e2 ≠ (0, 0, 0) := by
        intro hc
        have he1_ne : e1 ≠ (0, 0, 0) := fun h0' => by rw [h0'] at h11; simp [dot3] at h11
        have he2_ne : e2 ≠ (0, 0, 0) := fun h0' => by rw [h0'] at h22; simp [dot3] at h22
        obtain ⟨t, ht, heq⟩ := (cross3_eq_zero_iff he1_ne he2_ne).mp hc
        rw [heq, dot3_smul_right, h11] at h12; exact ht (by linarith only [h12])
      have hp1 : cross3 (cross3 e1 e2) (repVec p.1) = (0, 0, 0) := by
        have hid : cross3 (cross3 e1 e2) (repVec p.1) =
            add3 (smul3 (dot3 e1 (repVec p.1)) e2) (smul3 (-dot3 e2 (repVec p.1)) e1) := by
          rcases e1 with ⟨u1, u2, u3⟩; rcases e2 with ⟨w1, w2, w3⟩; rcases repVec p.1 with ⟨p1, p2, p3⟩
          simp only [cross3, dot3, add3, smul3]; ext <;> ring
        have h1 : dot3 e1 (repVec p.1) = 0 := by simp only [dot3] at he1 ⊢; linarith only [he1]
        have h2 : dot3 e2 (repVec p.1) = 0 := by simp only [dot3] at he2 ⊢; linarith only [he2]
        rw [hid, h1, h2]; simp [smul3, add3]
      have hp2 : cross3 (cross3 e1 e2) (repVec q.1) = (0, 0, 0) := by
        have hid : cross3 (cross3 e1 e2) (repVec q.1) =
            add3 (smul3 (dot3 e1 (repVec q.1)) e2) (smul3 (-dot3 e2 (repVec q.1)) e1) := by
          rcases e1 with ⟨u1, u2, u3⟩; rcases e2 with ⟨w1, w2, w3⟩; rcases repVec q.1 with ⟨q1, q2, q3⟩
          simp only [cross3, dot3, add3, smul3]; ext <;> ring
        have h1 : dot3 e1 (repVec q.1) = 0 := by simp only [dot3, a1] at h0 ⊢; linarith only [h0.1]
        have h2 : dot3 e2 (repVec q.1) = 0 := by simp only [dot3, a2] at h0 ⊢; linarith only [h0.2]
        rw [hid, h1, h2]; simp [smul3, add3]
      obtain ⟨t1, ht1, hpeq⟩ := (cross3_eq_zero_iff hcross_ne (repVec_ne_zero p.1)).mp hp1
      obtain ⟨t2, ht2, hqeq⟩ := (cross3_eq_zero_iff hcross_ne (repVec_ne_zero q.1)).mp hp2
      apply hq; apply Subtype.ext
      rw [← mkRP2_repVec q.1, ← mkRP2_repVec p.1, mkRP2_eq_iff (repVec_ne_zero q.1) (repVec_ne_zero p.1)]
      refine ⟨t1 / t2, div_ne_zero ht1 ht2, ?_⟩
      rw [hpeq, hqeq]; rcases cross3 e1 e2 with ⟨c1, c2, c3⟩
      simp only [smul3, Prod.mk.injEq]; refine ⟨by field_simp [ht2], by field_simp [ht2], by field_simp [ht2]⟩
    let lam := a2 * xCoord (ls k) - a1 * yCoord (ls k)
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hsq : (a1 * xCoord (ls k) + a2 * yCoord (ls k)) ^ 2 +
          (a2 * xCoord (ls k) - a1 * yCoord (ls k)) ^ 2 =
          (a1 ^ 2 + a2 ^ 2) * (xCoord (ls k) ^ 2 + yCoord (ls k) ^ 2) := by ring
      rw [h0eq, show a2 * xCoord (ls k) - a1 * yCoord (ls k) = 0 from h0, hsk.1] at hsq
      rcases ha_ne with h | h
      · exact h (sq_eq_zero_iff.mp (by nlinarith only [hsq]))
      · exact h (sq_eq_zero_iff.mp (by nlinarith only [hsq]))
    refine ⟨k, lam, hk, hlam_ne, fun x y => ?_⟩
    have ha1 : a1 = -lam * yCoord (ls k) := by
      have hid : -lam * yCoord (ls k) = a1 * (xCoord (ls k) ^ 2 + yCoord (ls k) ^ 2) -
          xCoord (ls k) * (a1 * xCoord (ls k) + a2 * yCoord (ls k)) := by simp only [lam]; ring
      rw [hid, hsk.1, h0eq]; ring
    have ha2 : a2 = lam * xCoord (ls k) := by
      have hid : lam * xCoord (ls k) = a2 * (xCoord (ls k) ^ 2 + yCoord (ls k) ^ 2) -
          yCoord (ls k) * (a1 * xCoord (ls k) + a2 * yCoord (ls k)) := by simp only [lam]; ring
      rw [hid, hsk.1, h0eq]; ring
    rw [dot3_add_right, dot3_smul_right, dot3_smul_right]
    change x * a1 + y * a2 = _; rw [ha1, ha2]; ring
  have hmid_sign : ∀ (i : Fin (Lp.card - 1)) (k : Fin Lp.card),
      let detv := xCoord (ls k) * (yCoord (ls ⟨i.1, by omega⟩) + yCoord (ls ⟨i.1 + 1, by omega⟩)) -
                  yCoord (ls k) * (xCoord (ls ⟨i.1, by omega⟩) + xCoord (ls ⟨i.1 + 1, by omega⟩))
      (k.1 ≤ i.1 → 0 < detv) ∧ (i.1 + 1 ≤ k.1 → detv < 0) := by
    intro i k
    have hsk := hxy_spec (ls k) (hls_mem k)
    have hsi := hxy_spec (ls ⟨i.1, by omega⟩) (hls_mem _)
    have hsi1 := hxy_spec (ls ⟨i.1 + 1, by omega⟩) (hls_mem _)
    constructor
    · intro hle
      have h1 : 0 ≤ xCoord (ls k) * yCoord (ls ⟨i.1, by omega⟩) -
          yCoord (ls k) * xCoord (ls ⟨i.1, by omega⟩) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hfk : k = ⟨i.1, by omega⟩ := Fin.ext heq; rw [hfk]; ring_nf; exact le_refl 0
        · exact le_of_lt (upper_semi_det_pos hsk.1 hsi.1 hsk.2.1 hsi.2.1 (hls_mono k ⟨i.1, by omega⟩ hlt))
      have h2 := upper_semi_det_pos hsk.1 hsi1.1 hsk.2.1 hsi1.2.1
        (hls_mono k ⟨i.1 + 1, by omega⟩ (by show k.1 < i.1 + 1; omega))
      linarith only [h1, h2]
    · intro hge
      have h1 := upper_semi_det_pos hsi.1 hsk.1 hsi.2.1 hsk.2.1
        (hls_mono ⟨i.1, by omega⟩ k (by show i.1 < k.1; omega))
      have h2 : 0 ≤ xCoord (ls ⟨i.1 + 1, by omega⟩) * yCoord (ls k) -
          yCoord (ls ⟨i.1 + 1, by omega⟩) * xCoord (ls k) := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hfk : (⟨i.1 + 1, by omega⟩ : Fin Lp.card) = k := Fin.ext heq; rw [hfk]; ring_nf; exact le_refl 0
        · exact le_of_lt (upper_semi_det_pos hsi1.1 hsk.1 hsi1.2.1 hsk.2.1 (hls_mono ⟨i.1 + 1, by omega⟩ k hlt))
      linarith only [h1, h2]
  let σs : Fin (Lp.card - 1) → (↥P → Bool) := fun i q =>
    if q = p then true else decide (0 < dot3 (repVec q.1) (mid i))
  have hmid_eq : ∀ i : Fin (Lp.card - 1),
      mid i = add3 (smul3 (xCoord (ls ⟨i.1, by omega⟩) + xCoord (ls ⟨i.1 + 1, by omega⟩)) e1)
                   (smul3 (yCoord (ls ⟨i.1, by omega⟩) + yCoord (ls ⟨i.1 + 1, by omega⟩)) e2) := by
    intro i; rcases e1 with ⟨u1, u2, u3⟩; rcases e2 with ⟨w1, w2, w3⟩
    simp only [mid, vOf, add3, smul3, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  have hmid_ne : ∀ (i : Fin (Lp.card - 1)) (q : ↥P), q ≠ p → dot3 (repVec q.1) (mid i) ≠ 0 := by
    intro i q hq
    obtain ⟨k, lam, _, hlam, hdot⟩ := hq_dot q hq
    rw [hmid_eq i, hdot]; apply mul_ne_zero hlam
    rcases le_or_gt k.1 i.1 with hle | hgt
    · exact ne_of_gt ((hmid_sign i k).1 hle)
    · exact ne_of_lt ((hmid_sign i k).2 (by omega))
  have hwall : ∀ i, IsWall P (σs i) p := by
    intro i
    have hmid_p : dot3 (repVec p.1) (mid i) = 0 := by
      rw [hmid_eq i, dot3_add_right, dot3_smul_right, dot3_smul_right, he1, he2]; ring
    have hp_pos : 0 < dot3 (repVec p.1) (repVec p.1) := dot3_self_pos (repVec_ne_zero p.1)
    have hpos_q : ∀ q : ↥P, q ≠ p → 0 < signVal (σs i q) * dot3 (repVec q.1) (mid i) := by
      intro q hq; have hne := hmid_ne i q hq; simp only [σs, hq, ↓reduceIte]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_lt.mpr (le_of_lt hlt), signVal]; linarith only [hlt]
      · simp [hgt, signVal]
    let S := (Finset.univ : Finset ↥P).erase p
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ↥P, q ≠ p →
        0 < signVal (σs i q) * dot3 (repVec q.1) (add3 (mid i) (smul3 ε (repVec p.1))) ∧
        0 < signVal (σs i q) * dot3 (repVec q.1) (add3 (mid i) (smul3 (-ε) (repVec p.1))) := by
      by_cases hSe : S.Nonempty
      · let f : ↥P → ℝ := fun q =>
          (signVal (σs i q) * dot3 (repVec q.1) (mid i)) / (|dot3 (repVec q.1) (repVec p.1)| + 1)
        obtain ⟨q0, hq0, hmin⟩ := S.exists_min_image f hSe
        have hf0 : 0 < f q0 := div_pos (hpos_q q0 (Finset.mem_erase.mp hq0).1) (by positivity)
        refine ⟨f q0 / 2, by linarith only [hf0], fun q hq => ?_⟩
        have hden : 0 < |dot3 (repVec q.1) (repVec p.1)| + 1 := by positivity
        have h1 := (le_div_iff₀ hden).mp (hmin q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩))
        have hbd : f q0 / 2 * (|dot3 (repVec q.1) (repVec p.1)| + 1) <
            signVal (σs i q) * dot3 (repVec q.1) (mid i) := by nlinarith only [hf0, hden, h1]
        have habs : |signVal (σs i q) * dot3 (repVec q.1) (repVec p.1)| ≤
            |dot3 (repVec q.1) (repVec p.1)| + 1 := by
          rw [abs_mul]; have hs : |signVal (σs i q)| = 1 := by cases σs i q <;> simp [signVal]
          rw [hs, one_mul]; linarith only [abs_nonneg (dot3 (repVec q.1) (repVec p.1))]
        constructor
        · rw [dot3_add_right, dot3_smul_right, mul_add]
          have hterm := neg_abs_le (signVal (σs i q) * dot3 (repVec q.1) (repVec p.1))
          have hmul : signVal (σs i q) * (f q0 / 2 * dot3 (repVec q.1) (repVec p.1)) =
              (f q0 / 2) * (signVal (σs i q) * dot3 (repVec q.1) (repVec p.1)) := by ring
          rw [hmul]; nlinarith only [hbd, habs, hterm, hf0]
        · rw [dot3_add_right, dot3_smul_right, mul_add]
          have hterm := le_abs_self (signVal (σs i q) * dot3 (repVec q.1) (repVec p.1))
          have hmul : signVal (σs i q) * (-(f q0 / 2) * dot3 (repVec q.1) (repVec p.1)) =
              -(f q0 / 2) * (signVal (σs i q) * dot3 (repVec q.1) (repVec p.1)) := by ring
          rw [hmul]; nlinarith only [hbd, habs, hterm, hf0]
      · refine ⟨1, one_pos, fun q hq => (hSe ⟨q, Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩⟩).elim⟩
    obtain ⟨ε, hε, hpert⟩ := hex_eps
    refine ⟨add3 (mid i) (smul3 (-ε) (repVec p.1)), fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      change 0 < signVal (flipSign (σs i) q q) * dot3 (repVec q.1) (add3 (mid i) (smul3 (-ε) (repVec q.1)))
      rw [flipSign_apply_self]
      have hsi : σs i q = true := by simp [σs]
      rw [hsi]
      simp only [Bool.not_true, signVal, Bool.false_eq_true, ↓reduceIte, dot3_add_right, dot3_smul_right, hmid_p, zero_add]
      nlinarith only [hε, hp_pos]
    · change 0 < signVal (flipSign (σs i) p q) * dot3 (repVec q.1) (add3 (mid i) (smul3 (-ε) (repVec p.1)))
      rw [flipSign_apply_ne _ hqp]; exact (hpert q hqp).2
  have hflip_iff : ∀ (i : ℕ) (hi : i + 1 < Lp.card - 1) (q : ↥P), q ≠ p →
      (σs ⟨i, by omega⟩ q ≠ σs ⟨i + 1, hi⟩ q ↔ incident q.1 (ls ⟨i + 1, by omega⟩)) := by
    intro i hi q hq
    obtain ⟨k, lam, hk, hlam, hdot⟩ := hq_dot q hq
    have hd1 : dot3 (repVec q.1) (mid ⟨i, by omega⟩) =
        lam * (xCoord (ls k) * (yCoord (ls ⟨i, by omega⟩) + yCoord (ls ⟨i + 1, by omega⟩)) -
               yCoord (ls k) * (xCoord (ls ⟨i, by omega⟩) + xCoord (ls ⟨i + 1, by omega⟩))) := by
      rw [hmid_eq, hdot]
    have hd2 : dot3 (repVec q.1) (mid ⟨i + 1, hi⟩) =
        lam * (xCoord (ls k) * (yCoord (ls ⟨i + 1, by omega⟩) + yCoord (ls ⟨i + 2, by omega⟩)) -
               yCoord (ls k) * (xCoord (ls ⟨i + 1, by omega⟩) + xCoord (ls ⟨i + 2, by omega⟩))) := by
      rw [hmid_eq, hdot]
    have hinc_iff : incident q.1 (ls ⟨i + 1, by omega⟩) ↔ k = ⟨i + 1, by omega⟩ := by
      constructor
      · intro hinc; apply hls_inj; rw [hk]
        exact (join_unique (Subtype.coe_ne_coe.mpr hq).symm
          (by obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp (hls_mem ⟨i + 1, by omega⟩)
              rw [← hreq]; exact incident_join_left (Finset.mem_erase.mp hr).1.symm)
          hinc).symm
      · intro hkeq; rw [← hkeq, hk]; exact incident_join_right (Subtype.coe_ne_coe.mpr hq).symm
    rw [hinc_iff]; simp only [σs, hq, ↓reduceIte]
    constructor
    · intro hne; by_contra hkne
      have hsame : 0 < dot3 (repVec q.1) (mid ⟨i, by omega⟩) * dot3 (repVec q.1) (mid ⟨i + 1, hi⟩) := by
        rw [hd1, hd2]
        have hsq : 0 < lam * lam := mul_self_pos.mpr hlam
        have hprod : ∀ a b : ℝ, (lam * a) * (lam * b) = (lam * lam) * (a * b) := fun a b => by ring
        rw [hprod]; apply mul_pos hsq
        have hkne' : k.1 ≠ i + 1 := fun heq => hkne (Fin.ext heq)
        rcases lt_or_gt_of_ne hkne' with hlt | hgt
        · exact mul_pos ((hmid_sign ⟨i, by omega⟩ k).1 (by dsimp only; omega)) ((hmid_sign ⟨i + 1, hi⟩ k).1 (by dsimp only; omega))
        · exact mul_pos_of_neg_of_neg ((hmid_sign ⟨i, by omega⟩ k).2 (by dsimp only; omega)) ((hmid_sign ⟨i + 1, hi⟩ k).2 (by dsimp only; omega))
      apply hne; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      constructor <;> intro h <;> nlinarith only [hsame, h]
    · intro hkeq
      have hopp : dot3 (repVec q.1) (mid ⟨i, by omega⟩) * dot3 (repVec q.1) (mid ⟨i + 1, hi⟩) < 0 := by
        rw [hd1, hd2]
        have hsq : 0 < lam * lam := mul_self_pos.mpr hlam
        have hprod : ∀ a b : ℝ, (lam * a) * (lam * b) = (lam * lam) * (a * b) := fun a b => by ring
        rw [hprod]
        have h1 := (hmid_sign ⟨i, by omega⟩ k).2 (by rw [hkeq])
        have h2 := (hmid_sign ⟨i + 1, hi⟩ k).1 (by rw [hkeq])
        exact mul_neg_of_pos_of_neg hsq (mul_neg_of_neg_of_pos h1 h2)
      intro heq
      have hiff := Bool.eq_iff_iff.mp heq; simp only [decide_eq_true_eq] at hiff
      rcases lt_or_gt_of_ne (hmid_ne ⟨i, by omega⟩ q hq) with h1 | h1
      · have h2 : ¬ (0 < dot3 (repVec q.1) (mid ⟨i + 1, hi⟩)) := fun h2 => (not_lt.mpr (le_of_lt h1)) (hiff.mpr h2)
        nlinarith only [hopp, h1, h2]
      · have h2 : 0 < dot3 (repVec q.1) (mid ⟨i + 1, hi⟩) := hiff.mp h1
        nlinarith only [hopp, h1, h2]
  have hσ_inj : Function.Injective σs := by
    intro i j hij; by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨q, hq_mem, hq_eq⟩ := Finset.mem_image.mp (hls_mem ⟨i.1 + 1, by omega⟩)
    have hq_ne : (⟨q, (Finset.mem_erase.mp hq_mem).2⟩ : ↥P) ≠ p :=
      fun h => (Finset.mem_erase.mp hq_mem).1 (congrArg Subtype.val h)
    obtain ⟨k, lam, hk, hlam, hdot⟩ := hq_dot ⟨q, (Finset.mem_erase.mp hq_mem).2⟩ hq_ne
    have hkeq : k = ⟨i.1 + 1, by omega⟩ := hls_inj (hk.trans hq_eq)
    have hopp : dot3 (repVec q) (mid i) * dot3 (repVec q) (mid j) < 0 := by
      rw [hmid_eq i, hmid_eq j, hdot, hdot]
      have hsq : 0 < lam * lam := mul_self_pos.mpr hlam
      have hprod : ∀ a b : ℝ, (lam * a) * (lam * b) = (lam * lam) * (a * b) := fun a b => by ring
      rw [hprod]
      have h1 := (hmid_sign i k).2 (by rw [hkeq])
      have h2 := (hmid_sign j k).1 (by rw [hkeq]; show i.1 + 1 ≤ j.1; omega)
      exact mul_neg_of_pos_of_neg hsq (mul_neg_of_neg_of_pos h1 h2)
    have hqeq := congrFun hij ⟨q, (Finset.mem_erase.mp hq_mem).2⟩
    simp only [σs, hq_ne, ↓reduceIte] at hqeq
    have hiff := Bool.eq_iff_iff.mp hqeq; simp only [decide_eq_true_eq] at hiff
    rcases lt_or_gt_of_ne (hmid_ne i ⟨q, (Finset.mem_erase.mp hq_mem).2⟩ hq_ne) with h1 | h1
    · have h2 : ¬ (0 < dot3 (repVec q) (mid j)) := fun h2 => (not_lt.mpr (le_of_lt h1)) (hiff.mpr h2)
      nlinarith only [hopp, h1, h2]
    · have h2 : 0 < dot3 (repVec q) (mid j) := hiff.mp h1
      nlinarith only [hopp, h1, h2]
  have hreal : ∀ i : Fin (Lp.card - 1), Realizable P (σs i) := by
    intro i
    have hmid_p : dot3 (repVec p.1) (mid i) = 0 := by
      rw [hmid_eq, dot3_add_right, dot3_smul_right, dot3_smul_right, he1, he2]; ring
    have hp_pos : 0 < dot3 (repVec p.1) (repVec p.1) := dot3_self_pos (repVec_ne_zero p.1)
    have hpos_q : ∀ q : ↥P, q ≠ p → 0 < signVal (σs i q) * dot3 (repVec q.1) (mid i) := by
      intro q hq; have hne := hmid_ne i q hq; simp only [σs, hq, ↓reduceIte]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_lt.mpr (le_of_lt hlt), signVal]; linarith only [hlt]
      · simp [hgt, signVal]
    let S : Finset ↥P := Finset.univ.erase p
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ↥P, q ≠ p →
        0 < signVal (σs i q) * dot3 (repVec q.1) (add3 (mid i) (smul3 ε (repVec p.1))) := by
      by_cases hSe : S.Nonempty
      · let f : ↥P → ℝ := fun q =>
          (signVal (σs i q) * dot3 (repVec q.1) (mid i)) / (|dot3 (repVec q.1) (repVec p.1)| + 1)
        obtain ⟨q0, hq0S, hq0min⟩ := Finset.exists_min_image S f hSe
        have hq0ne : q0 ≠ p := (Finset.mem_erase.mp hq0S).1
        have hf0 : 0 < f q0 := div_pos (hpos_q q0 hq0ne) (by linarith [abs_nonneg (dot3 (repVec q0.1) (repVec p.1))])
        refine ⟨f q0 / 2, by linarith, fun q hqp => ?_⟩
        have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
        have hle := hq0min q hqS
        have hden : 0 < |dot3 (repVec q.1) (repVec p.1)| + 1 := by linarith [abs_nonneg (dot3 (repVec q.1) (repVec p.1))]
        have hbd : f q0 * (|dot3 (repVec q.1) (repVec p.1)| + 1) ≤ signVal (σs i q) * dot3 (repVec q.1) (mid i) :=
          (le_div_iff₀ hden).mp hle
        have habs : |signVal (σs i q) * dot3 (repVec q.1) (repVec p.1)| = |dot3 (repVec q.1) (repVec p.1)| := by
          cases σs i q <;> simp [signVal]
        rw [dot3_add_right, dot3_smul_right, mul_add]
        have hterm := neg_abs_le (signVal (σs i q) * dot3 (repVec q.1) (repVec p.1))
        have hmul : signVal (σs i q) * (f q0 / 2 * dot3 (repVec q.1) (repVec p.1)) =
            (f q0 / 2) * (signVal (σs i q) * dot3 (repVec q.1) (repVec p.1)) := by ring
        have hnn := abs_nonneg (dot3 (repVec q.1) (repVec p.1)); rw [habs] at hterm; rw [hmul]; nlinarith only [hbd, hterm, hf0, hnn]
      · refine ⟨1, one_pos, fun q hq => (hSe ⟨q, Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩⟩).elim⟩
    obtain ⟨ε, hε, hpert⟩ := hex_eps
    refine ⟨add3 (mid i) (smul3 ε (repVec p.1)), fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have hsi : σs i q = true := by simp [σs]
      rw [hsi]; simp only [signVal, ↓reduceIte, dot3_add_right, dot3_smul_right, hmid_p, zero_add]
      nlinarith only [hε, hp_pos]
    · exact hpert q hqp
  refine ⟨ls, σs, hls_inj, hls_mem, hls_surj, hreal, hwall, hσ_inj, hflip_iff, ?_⟩
  intro i hi hgood
  have hvi1_nn : ∀ q : ↥P, 0 ≤ signVal (σs ⟨i, by omega⟩ q) * dot3 (repVec q.1) (vOf ⟨i + 1, by omega⟩) := by
    intro q
    by_cases hqp : q = p
    · subst hqp
      have h0 : dot3 (repVec q.1) (vOf ⟨i + 1, by omega⟩) = 0 := by
        simp only [vOf, dot3_add_right, dot3_smul_right, he1, he2]; ring
      rw [h0, mul_zero]
    · obtain ⟨k, lam, _, hlam, hdot⟩ := hq_dot q hqp
      have hdv : dot3 (repVec q.1) (vOf ⟨i + 1, by omega⟩) =
          lam * (xCoord (ls k) * yCoord (ls ⟨i + 1, by omega⟩) -
                 yCoord (ls k) * xCoord (ls ⟨i + 1, by omega⟩)) := hdot _ _
      have hdm : dot3 (repVec q.1) (mid ⟨i, by omega⟩) =
          lam * (xCoord (ls k) * (yCoord (ls ⟨i, by omega⟩) + yCoord (ls ⟨i + 1, by omega⟩)) -
                 yCoord (ls k) * (xCoord (ls ⟨i, by omega⟩) + xCoord (ls ⟨i + 1, by omega⟩))) := by
        rw [hmid_eq, hdot]
      by_cases hkeq : k = ⟨i + 1, by omega⟩
      · rw [hdv, hkeq]; ring_nf; exact le_refl 0
      · have hsame : 0 < dot3 (repVec q.1) (mid ⟨i, by omega⟩) * dot3 (repVec q.1) (vOf ⟨i + 1, by omega⟩) := by
          rw [hdm, hdv]
          have hsq : 0 < lam * lam := mul_self_pos.mpr hlam
          have hprod : ∀ a b : ℝ, (lam * a) * (lam * b) = (lam * lam) * (a * b) := fun a b => by ring
          rw [hprod]; apply mul_pos hsq
          have hsk := hxy_spec (ls k) (hls_mem k); have hsi1 := hxy_spec (ls ⟨i + 1, by omega⟩) (hls_mem _)
          have hkne' : k.1 ≠ i + 1 := fun heq => hkeq (Fin.ext heq)
          rcases lt_or_gt_of_ne hkne' with hlt | hgt
          · exact mul_pos ((hmid_sign ⟨i, by omega⟩ k).1 (by dsimp only; omega))
              (upper_semi_det_pos hsk.1 hsi1.1 hsk.2.1 hsi1.2.1 (hls_mono k ⟨i + 1, by omega⟩ (Fin.lt_def.mpr hlt)))
          · have h2 := upper_semi_det_pos hsi1.1 hsk.1 hsi1.2.1 hsk.2.1 (hls_mono ⟨i + 1, by omega⟩ k (Fin.lt_def.mpr hgt))
            exact mul_pos_of_neg_of_neg ((hmid_sign ⟨i, by omega⟩ k).2 (by dsimp only; omega)) (by linarith only [h2])
        have hpos_m : 0 < signVal (σs ⟨i, by omega⟩ q) * dot3 (repVec q.1) (mid ⟨i, by omega⟩) := by
          have hne := hmid_ne ⟨i, by omega⟩ q hqp; simp only [σs, hqp, ↓reduceIte]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [not_lt.mpr (le_of_lt hlt), signVal]; linarith only [hlt]
          · simp [hgt, signVal]
        have hsq : signVal (σs ⟨i, by omega⟩ q) * signVal (σs ⟨i, by omega⟩ q) = 1 := by
          cases σs ⟨i, by omega⟩ q <;> simp [signVal]
        nlinarith only [hsame, hpos_m, hsq]
  have hp_mem : p ∈ wallSet P (σs ⟨i, by omega⟩) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwall ⟨i, by omega⟩⟩
  have h3 : (wallSet P (σs ⟨i, by omega⟩)).card = 3 := hgood.1.2
  have h2 : ((wallSet P (σs ⟨i, by omega⟩)).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hp_mem, h3]
  obtain ⟨w1, w2, hw12, hset2⟩ := Finset.card_eq_two.mp h2
  have hw1_m : w1 ∈ (wallSet P (σs ⟨i, by omega⟩)).erase p := by rw [hset2]; simp
  have hw2_m : w2 ∈ (wallSet P (σs ⟨i, by omega⟩)).erase p := by rw [hset2]; simp
  have hw1_ne : w1 ≠ p := (Finset.mem_erase.mp hw1_m).1
  have hw2_ne : w2 ≠ p := (Finset.mem_erase.mp hw2_m).1
  have hw1 : IsWall P (σs ⟨i, by omega⟩) w1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hw1_m).2).2
  have hw2 : IsWall P (σs ⟨i, by omega⟩) w2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hw2_m).2).2
  obtain ⟨q0, hq0_mem, hq0_eq⟩ := Finset.mem_image.mp (hls_mem ⟨i + 1, by omega⟩)
  let q0' : ↥P := ⟨q0, (Finset.mem_erase.mp hq0_mem).2⟩
  have hq0_ne : q0' ≠ p := fun h => (Finset.mem_erase.mp hq0_mem).1 (congrArg Subtype.val h)
  have hsi1 := hxy_spec (ls ⟨i + 1, by omega⟩) (hls_mem _)
  have hvi1_ne : vOf ⟨i + 1, by omega⟩ ≠ (0, 0, 0) := onb_comb_ne_zero h11 h22 h12 hsi1.1
  have hvp0 : dot3 (repVec p.1) (vOf ⟨i + 1, by omega⟩) = 0 := by
    simp only [vOf, dot3_add_right, dot3_smul_right, he1, he2]; ring
  have hq0_dot : dot3 (repVec q0'.1) (vOf ⟨i + 1, by omega⟩) = 0 := by
    have hinc : incident q0'.1 (ls ⟨i + 1, by omega⟩) := by
      rw [← hq0_eq]; exact incident_join_right (Subtype.coe_ne_coe.mpr hq0_ne).symm
    rw [← hsi1.2.2 hvi1_ne, incident_iff_dot3_repVec] at hinc
    have hrep := mkRP2_repVec (mkRP2 (vOf ⟨i + 1, by omega⟩) hvi1_ne)
    rw [mkRP2_eq_iff (repVec_ne_zero _) hvi1_ne] at hrep
    obtain ⟨c0, _, hceq⟩ := hrep
    have h1 := congrArg (dot3 (repVec q0'.1)) hceq
    rw [dot3_smul_right, hinc, mul_zero] at h1; exact h1
  have hhit := triangle_boundary_hits_wall hgood.1 hw1_ne hw2_ne hw12 hq0_ne (hwall _) hw1 hw2 hvp0 hq0_dot hvi1_nn
  have hdot_to_inc : ∀ w : ↥P, dot3 (repVec w.1) (vOf ⟨i + 1, by omega⟩) = 0 →
      incident w.1 (ls ⟨i + 1, by omega⟩) := by
    intro w h0
    rw [← hsi1.2.2 hvi1_ne, incident_iff_dot3_repVec]
    have hrep := mkRP2_repVec (mkRP2 (vOf ⟨i + 1, by omega⟩) hvi1_ne)
    rw [mkRP2_eq_iff (repVec_ne_zero _) hvi1_ne] at hrep
    obtain ⟨c0, hc0, hceq⟩ := hrep
    have h1 := congrArg (dot3 (repVec w.1)) hceq
    rw [h0, dot3_smul_right] at h1; exact (mul_eq_zero.mp h1.symm).resolve_left hc0
  have ha_ex : ∃ a : ↥P, a ≠ p ∧ IsWall P (σs ⟨i, by omega⟩) a ∧ incident a.1 (ls ⟨i + 1, by omega⟩) := by
    rcases hhit with h | h
    · exact ⟨w1, hw1_ne, hw1, hdot_to_inc w1 h⟩
    · exact ⟨w2, hw2_ne, hw2, hdot_to_inc w2 h⟩
  obtain ⟨a, hap, haw, hainc⟩ := ha_ex
  have hls_eq : ls ⟨i + 1, by omega⟩ = join p.1 a.1 := by
    have hpinc : incident p.1 (ls ⟨i + 1, by omega⟩) := by
      rw [← hq0_eq]; exact incident_join_left (Finset.mem_erase.mp hq0_mem).1.symm
    exact join_unique (Subtype.coe_ne_coe.mpr hap).symm hpinc hainc
  have htr : (linePoints P (join p.1 a.1)).card = 3 :=
    hgood.2 p a hap.symm (hwall ⟨i, by omega⟩) haw
  let c : ↥P := thirdOnTriple hap.symm htr
  have hc_sp := thirdOnTriple_spec hap.symm htr
  refine ⟨a, c, hap, hc_sp.1, hc_sp.2.1.symm, haw, ?_, ?_⟩
  · intro q; rw [hls_eq]; constructor
    · intro hinc
      rcases hc_sp.2.2.2 q hinc with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact incident_join_left (Subtype.coe_ne_coe.mpr hap).symm
      · exact incident_join_right (Subtype.coe_ne_coe.mpr hap).symm
      · exact hc_sp.2.2.1
  · funext q
    by_cases hqp : q = p
    · subst hqp; rw [flipSign_apply_ne _ hc_sp.1.symm, flipSign_apply_ne _ hap.symm]; simp [σs]
    · have hfl := hflip_iff i hi q hqp
      by_cases hqa : q = a
      · subst hqa; rw [flipSign_apply_ne _ hc_sp.2.1.symm, flipSign_apply_self]
        have hne : σs ⟨i, by omega⟩ q ≠ σs ⟨i + 1, hi⟩ q := hfl.mpr hainc
        revert hne; cases σs ⟨i, by omega⟩ q <;> cases σs ⟨i + 1, hi⟩ q <;> decide
      · by_cases hqc : q = c
        · rw [hqc, flipSign_apply_self, flipSign_apply_ne _ (hqc ▸ hqa)]
          have hne : σs ⟨i, by omega⟩ c ≠ σs ⟨i + 1, hi⟩ c := (hqc ▸ hfl).mpr (by rw [hls_eq]; exact hc_sp.2.2.1)
          generalize σs ⟨i, by omega⟩ c = b1 at hne ⊢
          generalize σs ⟨i + 1, hi⟩ c = b2 at hne ⊢
          revert hne; cases b1 <;> cases b2 <;> decide
        · rw [flipSign_apply_ne _ hqc, flipSign_apply_ne _ hqa]
          have hni : ¬ incident q.1 (ls ⟨i + 1, by omega⟩) := by
            rw [hls_eq]; intro hinc
            rcases hc_sp.2.2.2 q hinc with h | h | h
            · exact hqp h
            · exact hqa h
            · exact hqc h
          exact (not_ne_iff.mp (fun h => hni (hfl.mp h))).symm

end Conjectures.Goldbach.GreenTao2013
