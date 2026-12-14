import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Basics

namespace Joint
open Finset
noncomputable section
open scoped Classical

theorem jb_origin {s b R h C : ℝ} (P : Params s b R h C) (z w : ℝ) :
    0 < basic R h C 0 0 z w := by
  have he : basic R h C 0 0 z w =
      (2-2*h)*(w-1/2)^2 + (1+h)/2 - R + C/4 - m*(1-R)*(1+h) := by
    unfold basic row
    ring
  have hs : 0 ≤ (2-2*h)*(w-1/2)^2 :=
    mul_nonneg (by linarith [P.hb.2]) (sq_nonneg _)
  have ht := mul_nonneg (show 0 ≤ R by linarith [P.rb.1])
    (show 0 ≤ 1+h by linarith [P.hb.1])
  rw [he, m]
  linarith only [hs, ht, P.hb.1, P.rb.2, P.cb.1]

theorem jb_lhs {s b R h C : ℝ} (P : Params s b R h C) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    0 < lhs h u v := by
  have he : lhs h u v = (1-h)*(u^2+v^2)+h*(u-v)^2 := by unfold lhs; ring
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by linarith [P.hb.2]) (by positivity))
    (mul_nonneg (by linarith [P.hb.1]) (sq_nonneg _))

theorem jb_tilt {s b R h C : ℝ} (P : Params s b R h C) : tilt s R C ≤ C := by
  rw [tilt, div_le_iff₀ (by linarith [P.sb.2])]
  have hs : 0 ≤ s := by linarith [P.sb.1]
  linarith only [mul_le_mul_of_nonneg_right P.rb.1 hs, P.sb.2, P.cb.1]

theorem jb_adj {s b R h C : ℝ} (P : Params s b R h C) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (v : ℝ) :
    lin R h C u v ≤ adj s R h C u v := by
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr (jb_tilt P)) hu.le) (sub_nonneg.mpr hu1)
  unfold lin adj
  linarith only [hh]

theorem jb_adj_zero {s b R h C : ℝ} (P : Params s b R h C) : adj s R h C s 0 = 0 := by
  have hs : 0 < 1-s := by linarith [P.sb.2]
  unfold adj tilt
  field_simp
  ring

theorem jb_lin {s b R h C : ℝ} (P : Params s b R h C) :
    2 * lhs h 1 (1-s) * (1-b) = lin R h C 1 (1-s) := by
  unfold lhs lin
  linear_combination -P.stat2

theorem jb_basic (R h C u v z w : ℝ) :
    basic R h C u v z w = base R h C u v +
      lhs h u v*z^2 - lin R h C u v*z +
      lhs h (1-v) (1-u)*w^2 - lin R h C (1-v) (1-u)*w := by
  unfold basic row base lhs lin con
  ring

theorem jb_square {A D B l L r z w : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hl : l ≤ L) (hz : 0 ≤ z) (hc : 0 ≤ 4*A*D*B-D*L^2-A*r^2) :
    0 ≤ B+A*z^2-l*z+D*w^2-r*w ∧
      (B+A*z^2-l*z+D*w^2-r*w = 0 →
        4*A*D*B-D*L^2-A*r^2 = 0 ∧ 2*A*z = L ∧ 2*D*w = r) := by
  have he : 4*A*D*(B+A*z^2-l*z+D*w^2-r*w) =
      (4*A*D*B-D*L^2-A*r^2) + D*(2*A*z-L)^2 + A*(2*D*w-r)^2 +
      4*A*D*(L-l)*z := by ring
  have ha : 0 ≤ D*(2*A*z-L)^2 := by positivity
  have hb : 0 ≤ A*(2*D*w-r)^2 := by positivity
  have ht : 0 ≤ 4*A*D*(L-l)*z := mul_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) hz
  constructor
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A*D by positivity)
    rw [he]
    exact add_nonneg (add_nonneg (add_nonneg hc ha) hb) ht
  intro h
  rw [h, mul_zero] at he
  have h1 : D*(2*A*z-L)^2 = 0 := by linarith only [he, hc, ha, hb, ht]
  have h2 : A*(2*D*w-r)^2 = 0 := by linarith only [he, hc, ha, hb, ht]
  refine ⟨by linarith only [he, hc, ha, hb, ht], ?_, ?_⟩
  · simpa [sub_eq_zero] using (mul_eq_zero.mp h1).resolve_left hD.ne'
  · simpa [sub_eq_zero] using (mul_eq_zero.mp h2).resolve_left hA.ne'

theorem bound {s b R h C : ℝ} (P : Params s b R h C)
    (cert : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u+v ≤ 1 →
      0 ≤ det s R h C u v ∧ (det s R h C u v = 0 → v=0 ∧ (u=0 ∨ u=s))) :
    ∀ u v z w : ℝ, 0 ≤ v → v ≤ u → u+v ≤ 1 → z ∈ unit → w ∈ unit →
      0 ≤ basic R h C u v z w ∧
        (basic R h C u v z w = 0 → u=s ∧ v=0 ∧ z=0 ∧ w=1-b) := by
  intro u v z w hv hvu huv hz _
  rcases (hv.trans hvu).eq_or_lt with hu | hu
  · have hv0 := le_antisymm (hvu.trans hu.ge) hv
    subst u
    subst v
    have hpos := jb_origin P z w
    exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩
  have hA := jb_lhs P hu v
  have hD := jb_lhs P (show 0 < 1-v by linarith) (1-u)
  have hL := jb_adj P hu (by linarith) v
  obtain ⟨hc, hce⟩ := cert u v hv hvu huv
  unfold det at hc
  rw [jb_basic]
  obtain ⟨hn, he⟩ := jb_square (w := w) hA hD hL hz.1 hc
  refine ⟨hn, fun hh => ?_⟩
  obtain ⟨hdet, hz', hw'⟩ := he hh
  obtain ⟨hv0, hu0⟩ := hce hdet
  have hus := hu0.resolve_left hu.ne'
  subst u
  subst v
  rw [jb_adj_zero P] at hz'
  have hz0 := (mul_eq_zero.mp hz').resolve_left (show 0 < 2*lhs h s 0 by positivity).ne'
  rw [sub_zero] at hw' hD
  have hw0 := mul_left_cancel₀ (show 0 < 2 * lhs h 1 (1-s) by positivity).ne'
    (hw'.trans (jb_lin P).symm)
  exact ⟨rfl, rfl, hz0, hw0⟩

end
end Joint
