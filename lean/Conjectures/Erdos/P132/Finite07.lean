import Mathlib
import Conjectures.Erdos.P132.Finite06
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X : Finset Pt} {D s a b c d : ℝ} {p : ℕ → Pt} {m : ℕ} {x y z u v w : Pt}

section
lemma weighted_zero (x y u v w z : Pt) (a b : ℝ) :
    (b*Rolling.dx x y u v-a*Rolling.dx x y v w+b*Rolling.dx x y w z)^2 +
    (b*Rolling.dy x y u v-a*Rolling.dy x y v w+b*Rolling.dy x y w z)^2 =
    dist x y^2 * (b^2*dist u z^2 + (a+b)^2*dist v w^2 -
      b*(a+b)*(dist u w^2+dist v z^2-dist u v^2-dist w z^2)) := by
  have h := coords_dist x y u z
  have h' := coords_dist x y v w
  have h₁ := coords_dist x y u w
  have h₂ := coords_dist x y v z
  have h₃ := coords_dist x y u v
  have h₄ := coords_dist x y w z
  unfold Rolling.dx Rolling.dy
  linear_combination b^2*h + (a+b)^2*h' - (b*(a+b))*(h₁+h₂-h₃-h₄)

lemma cancellation (x y : Pt) (h₁ : dist u v = a) (h₂ : dist v w = b) (h₃ : dist w z = a)
    (h₄ : dist u w = c) (h₅ : dist v z = c) (h₆ : dist u z = d)
    (h : d = a+b) (hc : c^2 = a^2+b*d) :
    b*Rolling.dx x y u v-a*Rolling.dx x y v w+b*Rolling.dx x y w z = 0 := by
  have hh := weighted_zero x y u v w z a b
  rw [h₁,h₂,h₃,h₄,h₅,h₆,hc,h] at hh
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  linarith only [hh,sq_nonneg (b*Rolling.dy x y u v-a*Rolling.dy x y v w+b*Rolling.dy x y w z)]

lemma MarkedRow.alternate (F : MarkedRow X D s p m) (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (e₀ : dist (p 0) (p 1) = a) (e₁ : dist (p 1) (p 2) = b)
    (e₂ : dist (p 2) (p 3) = a) (e₃ : dist (p 3) (p 4) = b)
    (h₀ : dist (p 0) (p 2) = c) (h₁ : dist (p 1) (p 3) = c)
    (h₂ : dist (p 2) (p 4) = c) (k₀ : dist (p 0) (p 3) = d) (k₁ : dist (p 1) (p 4) = d) :
    False := by
  have hw := F.width
  have H := symmetric_four (e₀.trans e₂.symm) (h₀.trans h₁.symm)
    (F.bowed.extend (by decide) (by decide) (by omega)) (by
      rw [turn_swap (p 0) (p 3),turn_swap (p 0) (p 3) (p 2),neg_mul_neg]
      exact mul_pos (F.order (by decide) (by decide) (by omega)) (F.order (by decide) (by decide) (by omega)))
  have K := symmetric_four (e₁.trans e₃.symm) (h₁.trans h₂.symm)
    (F.bowed.extend (by decide) (by decide) (by omega)) (by
      rw [turn_swap (p 1) (p 4),turn_swap (p 1) (p 4) (p 3),neg_mul_neg]
      exact mul_pos (F.order (by decide) (by decide) (by omega)) (F.order (by decide) (by decide) (by omega)))
  rw [e₀,h₀,k₀,e₁,mul_comm d b] at H
  rw [e₁,h₁,k₁,e₂,mul_comm d a] at K
  have hd : d=a+b := mul_left_cancel₀ (sub_ne_zero.mpr hne) (by linarith only [H,K])
  have v₁ := cancellation (p 0) (p m) e₀ e₁ e₂ h₀ h₁ k₀ hd H
  have v₂ := cancellation (p 0) (p m) e₁ e₂ e₃ h₁ h₂ k₁ (hd.trans (add_comm _ _)) K
  unfold Rolling.dx at v₁ v₂
  linarith only [v₁,v₂,mul_pos hb (sub_pos.mpr (F.rise (show 0<1 by decide) (by omega))),
    mul_pos ha (sub_pos.mpr (F.rise (show 3<4 by decide) hm))]
end
end

section
variable {X : Finset Pt} {D s a b c d : ℝ} {p : ℕ → Pt} {m : ℕ} {x y z u : Pt}

section
lemma FourBase.cross_low {δ : ℝ} {f g v t q : Pt}
    (F : FourBase X D s δ x y v f g t q)
    (h : dist y f = dist x g) (he : dist x t = δ) :
    dist t g^2 ≤ s*δ := by
  have hx := F.cross_square h
  have hl := F.less_both.1.trans F.width
  have hi := dist_triangle x t y
  rw [he] at hx hl
  rw [F.ab,F.zb,he] at hi
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [hx,mul_nonneg (mul_nonneg F.positive.le (sub_nonneg.mpr hl.le))
    (sub_nonneg.mpr hi)]

lemma FourRanks.step_scale (F : FourRanks X D s p m a b c d) : b^2 ≤ s*a := by
  have ha := F.pos
  have hb := ha.trans F.ab
  by_cases h : 3*s ≤ 8*b
  · obtain ⟨_,_,_,_,_,_,_,B,_⟩ := F.base_four
    obtain ⟨_,T⟩ := B.third_top
    have he := B.first_fan F.gap₁ h
    have hf := B.same_width (he.trans (B.rev.first_fan F.gap₁ h).symm)
    have hh := B.cross_low hf he
    have ht := B.symmetric_ranks hf T
    rw [he] at ht
    have hn := F.gap₁.cover _ (rest_sub B.rz) _ B.hq (active_ne_rest B.vq B.rz).symm
    exact ((sq_le_sq₀ hb.le dist_nonneg).mpr (hn.resolve_left ht.1.ne')).trans hh
  have hx : b < 2*a := by
    apply (sq_lt_sq₀ hb.le (by positivity)).mp
    linarith only [F.gap₁.ceiling,mul_lt_mul_of_pos_right rt3_range.2 (sq_pos_of_pos ha)]
  linarith only [mul_lt_mul_of_pos_left hx hb,mul_lt_mul_of_pos_right (lt_of_not_ge h) ha,
    mul_pos ha hb]

lemma step_out (h₁ : dist x y = a) (h₂ : dist y z = a) (h₃ : dist z u = a)
    (h₄ : dist x z = c) (h₅ : dist y u = b) (h₆ : dist x u = d)
    (h₇ : 0 < turn x y z) (h₈ : 0 < turn x z u) :
    d^2-c^2 < 2*b^2-3*a^2 := by
  have h := along_eq z x y
  have hl := along_eq z u y
  have hr := along_eq z u x
  rw [dist_comm z y,h₂,dist_comm z x,h₄,h₁] at h
  rw [dist_comm z y,h₂,dist_comm u y,h₅,h₃] at hl
  rw [dist_comm z x,h₄,dist_comm u x,h₆,h₃] at hr
  have hk := coord_dot z x u y
  have hne := (positive_turn_ne h₇).2.1
  have hc : 0 < c^2 := sq_pos_of_pos ((dist_pos.mpr hne).trans_eq h₄)
  rw [dist_comm z x,h₄,show along z x y = c^2/2 by linarith only [h],
    show along z x u = along z u x by exact along_swap' _ _ _] at hk
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [hk,mul_neg_of_neg_of_pos (rev_turn h₈) (next_turn (next_turn h₇)),
    congrArg (fun v => c^2*v) hl,congrArg (fun v => c^2*v) hr]

lemma small_return (G : FirstGap X a b) (h : a*d = b^2-a^2) (he : b < c)
    (hl : d^2=c^2+s*a) (hh : b^2 ≤ s*a) : False := by
  have ha := G.positive
  have hb := ha.trans G.gap
  have hc : d^2 ≤ 2*b^2 := by
    have hp : rt3 > 0 := by linarith only [rt3_range.1]
    have hx : 0 < d := by nlinarith only [(sq_lt_sq₀ ha.le hb.le).mpr G.gap,h,ha]
    have hz : (d-a)^2 ≤ 3*a^2 := by
      have hi : d-a ≤ rt3*a := by
        apply le_of_mul_le_mul_left _ ha
        linarith only [G.ceiling,h]
      have hu : -(rt3*a) ≤ d-a := by
        linarith only [hx,mul_le_mul_of_nonneg_right
          (show 1 ≤ rt3 by linarith only [rt3_range.1]) ha.le]
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hu),
        congrArg (fun r => r*a^2) rt3_sq]
    linarith only [hz,h]
  linarith only [hc,hl,hh,(sq_lt_sq₀ hb.le (hb.trans he).le).mpr he]
end
end

section
variable {X : Finset Pt} {D s a b c d : ℝ} {p : ℕ → Pt} {m : ℕ} {x y : Pt}

section
namespace FourRanks
variable (F : FourRanks X D s p 5 a b c d)
include F

lemma no_12121 (H : Row12121 (tint (subPalette X D) p)) : False := by
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅,h₆,h₇,_,h₈,h₉,_⟩ := H
  exact F.alternate (by decide) F.pos (F.pos.trans F.ab) F.ab.ne
    (F.at_a (by decide) (by decide) h₁)
    (F.at_b (by decide) (by decide) h₂)
    (F.at_a (by decide) (by decide) h₃)
    (F.at_b (by decide) (by decide) h₄)
    (F.at_c (by decide) (by decide) h₅)
    (F.at_c (by decide) (by decide) h₆)
    (F.at_c (by decide) (by decide) h₇)
    (F.at_d (by decide) (by decide) h₈)
    (F.at_d (by decide) (by decide) h₉)

lemma no_21212 (H : Row21212 (tint (subPalette X D) p)) : False := by
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅,h₆,h₇,_,h₈,h₉,_⟩ := H
  exact F.alternate (by decide) (F.pos.trans F.ab) F.pos F.ab.ne'
    (F.at_b (by decide) (by decide) h₁)
    (F.at_a (by decide) (by decide) h₂)
    (F.at_b (by decide) (by decide) h₃)
    (F.at_a (by decide) (by decide) h₄)
    (F.at_c (by decide) (by decide) h₅)
    (F.at_c (by decide) (by decide) h₆)
    (F.at_c (by decide) (by decide) h₇)
    (F.at_d (by decide) (by decide) h₈)
    (F.at_d (by decide) (by decide) h₉)

lemma middle (h₁ : tint (subPalette X D) p 0 2 = 3)
    (h₂ : tint (subPalette X D) p 3 5 = 3)
    (h₃ : tint (subPalette X D) p 0 3 = 4)
    (h₄ : tint (subPalette X D) p 2 5 = 4)
    (h₅ : tint (subPalette X D) p 2 3 = 1) : d^2=c^2+s*a := by
  have hc := F.at_c (by decide) (by decide) h₁
  have hd := F.at_d (by decide) (by decide) h₃
  have h := symmetric_four (hc.trans (F.at_c (by decide) (by decide) h₂).symm)
    (hd.trans (F.at_d (by decide) (by decide) h₄).symm)
    (F.bowed.extend (by decide) (by decide) (by decide))
    (F.order4 (by decide) (by decide) (by decide) (by decide))
  rwa [hc,hd,F.base,F.at_a (by decide) (by decide) h₅] at h

lemma no_21112 (H : Row21112 (tint (subPalette X D) p)) : False := by
  obtain ⟨_,h₁,h₂,h₃,_,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,_⟩ := H
  have h := F.low F.d_mem (by rw [F.rd];exact ⟨1,by decide,h₁,h₂,h₃,h₅,h₆,h₉⟩)
  exact small_return F.gap₁ h F.bc (F.middle h₄ h₇ h₈ h₁₀ h₂) F.step_scale

lemma no_11111 (H : Row11111 (tint (subPalette X D) p)) : False := by
  obtain ⟨h₀,h₁,h₂,h₃,_,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,_⟩ := H
  have h := F.low F.c_mem (by rw [F.rc];exact ⟨1,by decide,h₁,h₂,h₃,h₅,h₆,h₉⟩)
  have H' := F.middle h₄ h₇ h₈ h₁₀ h₂
  have hw := F.width
  have hu := F.at_a (by decide) (by decide) h₀
  have hv := F.at_a (by decide) (by decide) h₁
  have ht := F.at_c (by decide) (by decide) h₄
  have hh := step_out hu hv (F.at_a (by decide) (by decide) h₂)
    ht (F.at_b (by decide) (by decide) h₅) (F.at_d (by decide) (by decide) h₈)
    (F.order (by decide) (by decide) (by omega)) (F.order (by decide) (by decide) (by omega))
  have he := dist_triangle (p 0) (p 1) (p 2)
  rw [hu,hv,ht] at he
  linarith only [h,H',hh,F.step_scale,mul_le_mul_of_nonneg_left he F.pos.le]

end FourRanks

lemma MarkedRow.five (M : MarkedRow X D s p m) (h : m=5) : False := by
  subst m
  obtain ⟨_,_,_,_,F⟩ := M.colors
  rcases M.law.five M.last_color with h|h|h|h|h|h|h|h
  · exact M.nonflat h
  · exact M.nonflat h
  · exact M.nonflat h
  · exact F.rigid h
  · exact F.no_12121 h
  · exact F.no_21212 h
  · exact F.no_11111 h
  exact F.no_21112 h

theorem Bridge.only_thirteen (G : Bridge X D s x y) :
    X.card = 13 ∧ (smaller X D s).card = 4 := by
  obtain ⟨_,H⟩ := G.marked
  have : (smaller X D s).card ≠ 5 := H.five
  have := G.odd_size
  have := G.fifteen
  omega
end
end

section
variable {X : Finset Pt} {D s δ t h j : ℝ} {a b u p q z w : Pt}

section
lemma wide_fan (H : Thin D s δ) (hd : 3*D < 4*s) (hj : s ≤ 2*j) (ht : 0 ≤ t)
    (he : (D^2-s^2+δ^2)*t^2 = δ^4 + j^2*(D^2-s^2-δ^2)) :
    δ < t ∧ t < j := by
  have hs := H.positive
  have ha := H.short
  have hj' : 0 < j := by linarith only [hs,hj]
  have hm : 4*δ^2 < D^2-s^2-δ^2 := by
    linarith only [H.linear,mul_lt_mul_of_pos_right (H.tiny hd) ha,mul_pos hs ha]
  have hk : 5*δ^2 < 4*j^2 := by
    have h : 4*δ < 3*j := by linarith only [H.tiny hd,hj]
    linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr h,sq_pos_of_pos hj']
  have ht' : 0 < D^2-s^2+δ^2 := by linarith only [hm,sq_pos_of_pos ha]
  have hh : 0 < j^2-δ^2 := by linarith only [hk,sq_pos_of_pos ha]
  constructor
  · apply (sq_lt_sq₀ ha.le ht).mp
    apply lt_of_mul_lt_mul_left _ ht'.le
    linarith only [he,mul_lt_mul_of_pos_left hm hh,
      mul_lt_mul_of_pos_left hk (sq_pos_of_pos ha)]
  apply (sq_lt_sq₀ ht hj'.le).mp
  apply lt_of_mul_lt_mul_left _ ht'.le
  linarith only [he,mul_pos (sq_pos_of_pos ha) (show 0 < 2*j^2-δ^2 by
    linarith only [hk,sq_pos_of_pos ha])]

namespace FourBase
variable (F : FourBase X D s δ a b u p q z w)
include F

lemma cross_general :
    (D^2-s^2+dist a z^2)*dist z q^2 =
    dist a z^4 + dist a q^2*(D^2-s^2-dist a z^2) := by
  obtain ⟨he,hf⟩ := diam_side F.bp (active_ne_rest F.va F.rz) F.ab F.ap F.zb F.zp
  have h₁ := coord_dot a z b q
  have h₂ := coord_dot a z p q
  rw [he,hf,neg_mul] at h₁
  have h₃ := along_eq a z p
  have h₄ := along_eq a z q
  have h₅ := along_eq a b q
  have h₆ := along_eq a p q
  rw [F.ap,F.zp] at h₃
  rw [F.ab,F.bq] at h₅
  rw [F.ap,F.pq] at h₆
  linarith only [h₁,h₂,congrArg (fun v => v*along a z q) h₃,
    congrArg (fun v => (D^2-s^2+dist a z^2)*v) h₄,congrArg (fun v => dist a z^2*v) h₅,
    congrArg (fun v => dist a z^2*v) h₆]

lemma center_mem : dist a z ∈ smaller X D s := by
  have h := F.less_both.1.trans F.width
  exact mem_smaller.mpr ⟨h.ne,(h.trans F.gap).ne,
    realize F.ha (rest_sub F.rz) (active_ne_rest F.va F.rz)⟩

lemma side_mem : dist b p ∈ smaller X D s := mem_smaller.mpr
  ⟨F.width.ne,(F.width.trans F.gap).ne,realize F.hb F.hp F.bp⟩

lemma fan_order (h : dist b p < dist a q) : dist a z < dist b w := by
  by_contra! he
  have hx := F.thin.short
  have hy := F.rev.thin.short
  have hu := (sq_le_sq₀ hy.le hx.le).mpr he
  have hl := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr h
  have hs : 0 ≤ D^2-s^2-dist a z^2 := by linarith only [F.thin.linear,mul_pos F.positive hx]
  have hk : 0 ≤ 4*s^2-dist a q^2 := by linarith only [sq_cap F.rev.width.le,sq_nonneg s]
  linarith only [F.fan_eq,F.rev.fan_eq,mul_lt_mul_of_pos_right hl (sq_pos_of_pos hx),
    mul_le_mul_of_nonneg_left hu hk,
    (sq_le_sq₀ hs (show 0 ≤ D^2-s^2-dist b w^2 by linarith only [hs,hu])).mpr
      (show D^2-s^2-dist a z^2 ≤ D^2-s^2-dist b w^2 by linarith only [hu])]

lemma nested (h : dist a q < dist b p) (hw : s ≤ 2*dist a q) :
    5 ≤ (smaller X D s).card := by
  have he := F.rev.fan_order h
  have H := wide_fan F.thin F.range hw dist_nonneg F.cross_general
  have hl := H.2.trans F.rev.width
  have hh : dist z q ∈ smaller X D s := mem_smaller.mpr ⟨hl.ne,(hl.trans F.gap).ne,
    realize (rest_sub F.rz) F.hq (active_ne_rest F.vq F.rz).symm⟩
  have := rank_pos F.rev.center_mem
  have := rank_step F.center_mem he
  have := rank_step hh H.1
  have := rank_step F.rev.side_mem H.2
  have := rank_step F.side_mem h
  have := rank_cap (smaller X D s) (dist b p)
  omega

end FourBase
end
end

section
variable {X : Finset Pt} {D s δ h j k t : ℝ} {a b u p q z w : Pt} {f : ℕ → Pt}

section

structure MatchedFans (X : Finset Pt) (D s δ t h : ℝ) (a b u p q z w : Pt) : Prop
    extends FourBase X D s δ a b u p q z w where
  count : (smaller X D s).card = 4
  center : dist a z = δ
  center' : dist b w = δ
  across : dist z q = t
  side : dist b p = h
  side' : dist a q = h
  r₂ : rankD (smaller X D s) t = 2
  r₃ : rankD (smaller X D s) h = 3
  first_two : FirstGap X δ t

namespace FourRanks
variable (H : FourRanks X D s f 4 δ t h k)
include H

lemma twice_third : s ≤ 2*h := by
  have h₁ := H.bowed.upper (show 0 < 2 by decide) (by decide)
  have h₂ := H.bowed.upper (show 2 < 4 by decide) (by decide)
  have hc := H.card
  have hr := H.rc
  unfold tint at h₁ h₂
  have hv := (rank_le_iff (H.bowed.color (show 0 < 2 by decide) (by decide))).mp
    (show _ ≤ rankD (subPalette X D) h by omega)
  have hu := (rank_le_iff (H.bowed.color (show 2 < 4 by decide) (by decide))).mp
    (show _ ≤ rankD (subPalette X D) h by omega)
  linarith only [H.base,dist_triangle (f 0) (f 2) (f 4),hv,hu]

lemma wide (F : FourBase X D s δ a b u p q z w) (he : dist a z ≠ dist b w) :
    s ≤ 2*dist b p := by
  obtain ⟨hh,rh⟩ := H.small H.c_mem H.rc (by decide)
  have h₁ := rank_step F.side_mem F.less_both.1
  have h₂ := rank_step F.side_mem F.rev.less_both.2
  have h₃ := rank_pos F.center_mem
  have h₄ := rank_pos F.rev.center_mem
  have hn : rankD (smaller X D s) (dist a z) ≠ rankD (smaller X D s) (dist b w) :=
    fun h => he (rank_eq F.center_mem F.rev.center_mem h)
  have hl : h ≤ dist b p := (rank_le_iff hh).mp (by omega)
  linarith only [H.twice_third,hl]

lemma matching (F : FourBase X D s δ a b u p q z w) : dist b p = dist a q := by
  by_contra hn
  have he : dist a z ≠ dist b w := fun h => hn (F.same_width h)
  have := H.exact_size
  rcases lt_or_gt_of_ne hn with hx|hx
  · have := F.rev.nested hx (H.wide F he)
    omega
  have := F.nested hx (H.wide F.rev he.symm)
  omega

lemma matched (F : FourBase X D s δ a b u p q z w) : MatchedFans X D s δ t h a b u p q z w := by
  have he := H.matching F
  obtain ⟨T,HT⟩ := F.third_top
  have ranks {a b u p q z w : Pt} (L : FourBase X D s δ a b u p q z w)
      (hh : dist b p = dist a q) : dist a z = δ ∧ dist z q = t ∧ dist b p = h := by
    obtain ⟨h₁,h₂,h₃⟩ := L.symmetric_ranks hh HT
    have hx : dist z q ∈ smaller X D s :=
      mem_smaller.mpr ⟨(h₂.trans L.width).ne,(h₂.trans (L.width.trans L.gap)).ne,
        realize (rest_sub L.rz) L.hq (active_ne_rest L.vq L.rz).symm⟩
    have := rank_pos L.center_mem
    have := rank_step hx h₁
    have := rank_step L.side_mem h₂
    have := rank_step HT.third h₃
    have := rank_cap (smaller X D s) T
    have := H.exact_size
    obtain ⟨ha,ra⟩ := H.small H.a_mem H.ra (by decide)
    obtain ⟨hb,rb⟩ := H.small H.b_mem H.rb (by decide)
    obtain ⟨hc,rc⟩ := H.small H.c_mem H.rc (by decide)
    exact ⟨rank_eq L.center_mem ha (by omega),rank_eq hx hb (by omega),
      rank_eq L.side_mem hc (by omega)⟩
  obtain ⟨h₁,h₂,h₃⟩ := ranks F he
  exact ⟨F,H.exact_size,h₁,(ranks F.rev he.symm).1,h₂,h₃,he.symm.trans h₃,
    (H.small H.b_mem H.rb (by decide)).2,(H.small H.c_mem H.rc (by decide)).2,H.gap₁⟩

end FourRanks

lemma Bridge.matched (G : Bridge X D s a b) :
    ∃ δ t h a b u p q z w, MatchedFans X D s δ t h a b u p q z w := by
  obtain ⟨f,H⟩ := G.marked
  rw [G.only_thirteen.2] at H
  obtain ⟨_,_,_,_,F⟩ := H.colors
  obtain ⟨_,_,_,_,_,_,_,B,_⟩ := F.base_four
  exact ⟨_,_,_,_,_,_,_,_,_,_,F.matched B⟩
end
end

section
variable {X : Finset Pt} {D s δ t h : ℝ} {a b u p q z w : Pt}

section
lemma fan_scale (G : FirstGap X δ t) (hs : 0 < s) (hd : s < D) (hk : D ≤ δ+s)
    (hδ : δ^2 ≤ D^2-s^2)
    (hf : (D^2-s^2-δ^2)^2 = (4*s^2-D*(D-s))*δ^2)
    (he : D*t^2 = s*δ^2+s^2*(D-s)) :
    5*s < 4*D := by
  by_contra! hn
  have hD := hs.trans hd
  have ha := G.positive
  have h₀ : D*(D-s) ≤ 5/16*s^2 := by
    linarith only [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hd.le),
      mul_le_mul_of_nonneg_left hn hs.le]
  have hu : 48/25*s*δ ≤ D^2-s^2-δ^2 := by
    apply (sq_le_sq₀ (by positivity) (sub_nonneg.mpr hδ)).mp
    linarith only [hf,mul_le_mul_of_nonneg_right h₀ (sq_nonneg δ),
      mul_nonneg (sq_nonneg s) (sq_nonneg δ)]
  have h₁ : 24*δ ≤ 25*(D-s) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hu,(sq_le_sq₀ (sub_nonneg.mpr hd.le) ha.le).mpr
      (show D-s ≤ δ by linarith only [hk])]
  have h₂ : 576*δ^2 ≤ 625*(D-s)^2 := by
    linarith only [(sq_le_sq₀ (by positivity) (by have := sub_pos.mpr hd;positivity)).mpr h₁]
  have h₃ : 576*D*δ^2 ≤ 196*s^2*(D-s) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hD.le,
      mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hd.le),
      mul_pos (sq_pos_of_pos hs) (sub_pos.mpr hd)]
  have hr : rt3 < 26/15 := by nlinarith only [rt3_sq]
  linarith only [he,mul_le_mul_of_nonneg_left G.ceiling hD.le,
    mul_lt_mul_of_pos_right hr (mul_pos hD (sq_pos_of_pos ha)),
    mul_le_mul_of_nonneg_right hn (sq_nonneg δ),h₃,mul_pos hD (sq_pos_of_pos ha)]

namespace MatchedFans
variable (F : MatchedFans X D s δ t h a b u p q z w)
include F

lemma equal : dist b p = dist a q := F.side.trans F.side'.symm

lemma product : h^2 = D*(D-s) := by
  rw [← F.side]
  exact (F.symmetric F.equal).1

lemma cross_eq : D*t^2 = s*δ^2+s^2*(D-s) := by
  rw [← F.across,← F.center]
  exact F.cross_square F.equal

lemma small_gap : D ≤ δ+s := by
  linarith only [F.ab,F.zb,F.center,dist_triangle a z b]

lemma lower_cross : s*(D-s) ≤ t^2 := by
  have hi : (D-s)^2 ≤ δ^2 := (sq_le_sq₀ (sub_nonneg.mpr F.gap.le) F.minD.pos.le).mpr
    (by linarith only [F.small_gap])
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.cross_eq,mul_le_mul_of_nonneg_left hi F.positive.le]

lemma high_scale : 5*s < 4*D := by
  have hf := F.fan_eq
  have ht := F.thin.linear
  rw [F.side,F.product,F.center] at hf
  rw [F.center] at ht
  exact fan_scale F.first_two F.positive F.gap F.small_gap
    (by linarith only [ht,mul_pos F.positive F.minD.pos]) hf F.cross_eq

lemma cross_lt : t < s := by
  obtain ⟨_,T⟩ := F.third_top
  exact F.across.symm.trans_lt ((F.symmetric_ranks F.equal T).2.1.trans F.width)

end MatchedFans
end

section
namespace MatchedFans
variable (F : MatchedFans X D s δ t h a b u p q z w)
include F

lemma between_centers : D*dist z w = s^2-δ^2 := by
  have hx := F.bias F.hb F.ha F.hp F.bp F.swap.ab F.ap F.rz ((dist_comm _ _).trans F.zb)
  have hy := F.bias F.ha F.hb F.hq F.aq F.ab F.bq F.rw' ((dist_comm _ _).trans F.wa)
  rw [turn_rev b a z,turn_rev b a p,neg_mul_neg,(F.symmetric F.equal).2] at hx
  have h₁ := along_eq a b z
  have h₂ := along_eq a b w
  rw [F.ab,F.center,dist_comm b z,F.zb] at h₁
  rw [F.ab,F.center',dist_comm a w,F.wa] at h₂
  have h₃ := coords a b z
  have h₄ := coords a b w
  rw [F.ab,F.center,show along a b z = (D^2+δ^2-s^2)/2 by linarith only [h₁]] at h₃
  rw [F.ab,dist_comm a w,F.wa,show along a b w = (D^2+s^2-δ^2)/2 by linarith only [h₂]] at h₄
  have he : turn a b z = turn a b w := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a b z^2 = turn a b w^2 by
      linarith only [h₃,h₄])).resolve_right ?_
    intro h
    rw [h,neg_mul] at hx
    linarith only [hx,hy]
  have hd := coords_dist a b z w
  rw [F.ab,he,sub_self,show along a b z-along a b w = -(s^2-δ^2) by
    linarith only [h₁,h₂]] at hd
  have hl : δ < s := by linarith only [F.tiny,F.positive]
  apply (sq_eq_sq₀ (mul_nonneg F.pos.le dist_nonneg)
    (sub_nonneg.mpr ((sq_le_sq₀ F.minD.pos.le F.positive.le).mpr hl.le))).mp
  rw [mul_pow];linarith only [hd]

lemma across_lt : t < dist z w := by
  have ht := F.cross_low F.equal F.center
  rw [F.across] at ht
  have h : s-δ ≤ dist z w := by
    linarith only [dist_triangle z w b,F.zb,dist_comm w b,F.center']
  have hd := F.minD.pos
  have ha := F.first_two.positive.trans F.first_two.gap
  have hl : 0 < 3*s-8*δ := sub_pos.mpr F.tiny
  have hu : 0 < s-δ := by linarith only [hl,hd]
  refine lt_of_lt_of_le ((sq_lt_sq₀ ha.le hu.le).mp ?_) h
  linarith only [ht,mul_pos hl (show 0 < 3*s-δ by linarith only [hd,hl]),sq_pos_of_pos hd]

lemma corner_max : dist z w ≤ 2*s-D := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.between_centers,(sq_le_sq₀ (sub_nonneg.mpr F.gap.le) F.minD.pos.le).mpr
    (show D-s ≤ δ by linarith only [F.small_gap])]

lemma side_half : 2*h < D := by
  have hp := F.pos
  have ht := F.side.symm.trans_lt F.width
  have hn := (dist_pos.mpr F.bp).trans_eq F.side
  apply (sq_lt_sq₀ (by positivity) hp.le).mp
  linarith only [F.product,mul_lt_mul_of_pos_left F.range hp]

lemma low_scale (he : dist z w = h) : 100*s < 77*D := by
  by_contra! hx
  have hh := F.between_centers
  rw [he] at hh
  have hp := F.pos
  have ha := F.minD.pos
  have hs := F.positive
  linarith only [hh,(sq_le_sq₀ (by positivity) (by positivity)).mpr hx,
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr F.tiny,
    mul_lt_mul_of_pos_left F.side_half hp,sq_pos_of_pos hp]

end MatchedFans
end
end

section
variable {X : Finset Pt} {D s δ t h U V K L P Q T : ℝ} {a b u p q z w r : Pt}

section
lemma wide_chord (hs : 0 < s) (hD : s < D) (h₁ : 3*D < 4*s) (h₂ : 5*s < 4*D)
    (h₃ : 2*U ≤ D^2+2*s^2-D*s) (h₄ : 0 ≤ U) (h₅ : U^2+V^2 = D^2*s^2)
    (h₆ : h^2 = D*(D-s)) :
    D^2*h^2 < 4*V^2 ∧ D^2*(2*s-D)^2 < 4*V^2 := by
  have hd := hs.trans hD
  have hu := (sq_le_sq₀ (show 0 ≤ 2*U by positivity) (by linarith only [h₃,h₄])).mpr h₃
  have hl : 0 < 2*s-D := by linarith only [h₁,hd]
  have hx : D^2*h^2 < 4*V^2 := by
    have hk : (3*D)^3 < (4*s)^3 := by
      linarith only [mul_pos (sub_pos.mpr h₁) (show 0 < (4*s)^2+4*s*(3*D)+(3*D)^2 by positivity)]
    have hr : 0 < 4*s^3+s*D^2-2*D^3 := by
      linarith only [hk,mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hd),pow_pos hd 3]
    rw [h₆]
    linarith only [h₅,hu,mul_pos (sub_pos.mpr hD) hr]
  refine ⟨hx,?_⟩
  have hm : s^2*(2*s-D) < 2*D^2*(D-s) := by
    have hh : 5*(2*s-D) < 3*D := by linarith only [h₂]
    linarith only [mul_lt_mul_of_pos_left hh (sq_pos_of_pos hs),
      mul_lt_mul_of_pos_right ((sq_lt_sq₀ (by positivity) (by positivity)).mpr h₂) hd,
      mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hd),pow_pos hd 3]
  linarith only [h₅,hu,mul_pos hl (sub_pos.mpr hm)]

lemma opposite_chord (hK : 0 < K) (hh : 0 ≤ P) (hl : P ≤ U)
    (h : K*U+L*V < K*P+L*Q) (ht : K*U+L*V < K*U)
    (he : U^2+V^2=P^2+Q^2) : 4*V^2 ≤ (V-Q)^2 := by
  have h₁ : L*V < L*Q := by linarith only [h,mul_le_mul_of_nonneg_left hl hK.le]
  have h₂ : V^2 ≤ Q^2 := by linarith only [he,(sq_le_sq₀ hh (hh.trans hl)).mpr hl]
  have h₃ : 0 < L*Q := by
    by_contra! h₃
    have hk := (sq_lt_sq₀ (neg_nonneg.mpr h₃) (neg_nonneg.mpr (h₁.le.trans h₃))).mpr
      (neg_lt_neg h₁)
    rw [neg_sq,neg_sq,mul_pow,mul_pow] at hk
    exact hk.not_ge (mul_le_mul_of_nonneg_left h₂ (sq_nonneg L))
  have h₄ : V*Q < 0 := by
    apply neg_of_mul_neg_right _ (sq_nonneg L)
    rw [sq,mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos (by linarith only [ht]) h₃
  have h₅ : V^2 ≤ -(V*Q) := by
    apply (sq_le_sq₀ (sq_nonneg V) (neg_nonneg.mpr h₄.le)).mp
    rw [neg_sq,mul_pow]
    exact (sq _).le.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg V))
  linarith only [h₂,h₅]

namespace MatchedFans
variable (F : MatchedFans X D s δ t h a b u p q z w)
include F

lemma half_span :
    D^2*h^2 < 4*turn b q z^2 ∧ D^2*(2*s-D)^2 < 4*turn b q z^2 := by
  have he := along_eq b q z
  rw [F.bq,dist_comm b z,F.zb,dist_comm q z,F.across] at he
  have ht := coords b q z
  rw [F.bq,dist_comm b z,F.zb] at ht
  refine wide_chord F.positive F.gap F.range F.high_scale ?_ ?_ ht F.product
  · linarith only [he,F.lower_cross]
  linarith only [he,(sq_le_sq₀ (F.first_two.positive.trans F.first_two.gap).le F.positive.le).mpr F.cross_lt.le,sq_nonneg D]

lemma offset : along b q p = (D^2+h^2-s^2)/2 := by
  have ht := along_eq b q p
  rw [F.bq,F.side,dist_comm q p,F.pq] at ht
  linarith only [ht]

lemma behind : along b q p * along b q z + turn b q p * turn b q z < along b q p * along b q z := by
  have he := along_eq b q z
  rw [F.bq,dist_comm b z,F.zb,dist_comm q z,F.across] at he
  have hx := along_eq b p z
  rw [F.side,dist_comm b z,F.zb,dist_comm p z,F.zp] at hx
  have hk := (sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap
  have hv : 2*h^2 < 2*along b q p := by
    rw [F.offset,F.product]
    linarith only [mul_pos F.positive (sub_pos.mpr F.gap)]
  have hu : D^2 ≤ 2*along b q z := by linarith only [he,(sq_le_sq₀ (F.first_two.positive.trans F.first_two.gap).le F.positive.le).mpr F.cross_lt.le]
  rw [coord_dot,F.bq]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ along b q p by
    linarith only [hv,sq_nonneg h]),mul_lt_mul_of_pos_right hv (sq_pos_of_pos F.pos),
    congrArg (fun v => D^2*v) hx]

end MatchedFans
end
end

section
variable {X : Finset Pt} {D s δ t h : ℝ} {a b u p q z w r : Pt}

section
namespace MatchedFans
variable (F : MatchedFans X D s δ t h a b u p q z w)
include F

lemma qr_bound (hr : r ∈ innerEnds X D s) : t ≤ dist q r ∧ dist q r ≤ s :=
  ⟨(F.first_two.cover q F.hq r (inner_X hr) (active_ne_inner F.vq hr)).resolve_left
    (F.short.avoid_inner F.vq hr),by rw [dist_comm]; exact F.rest_limit (inner_rest hr) F.hq⟩

lemma far (hr : r ∈ innerEnds X D s) (hb : dist b r = s) :
    h < dist z r ∧ dist z w < dist z r := by
  have hp : dist p r < s := by
    refine lt_of_le_of_ne ?_ (F.no_inner_fan F.hb F.ha F.hp F.bp F.swap.ab F.ap hr hb)
    rw [dist_comm]
    exact F.rest_limit (inner_rest hr) F.hp
  have hx := along_eq b q z
  rw [F.bq,dist_comm b z,F.zb,dist_comm q z,F.across] at hx
  have hy := along_eq b q r
  rw [F.bq,hb] at hy
  have hu := coords b q z
  have hv := coords b q r
  rw [dist_comm b z,F.zb] at hu
  rw [hb] at hv
  have h₁ : 0 < along b q p := by
    rw [F.offset]
    linarith only [sq_nonneg h,(sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap]
  have h₂ : 0 ≤ along b q r := by
    linarith only [hy,sq_nonneg D,sq_cap (F.qr_bound hr).2]
  have h₃ : along b q r ≤ along b q z := by
    linarith only [hx,hy,(sq_le_sq₀ (F.first_two.positive.trans F.first_two.gap).le
      dist_nonneg).mpr (F.qr_bound hr).1]
  have h₄ : along b p z < along b p r := by
    have hl := along_eq b p z
    have ht := along_eq b p r
    rw [dist_comm b z,F.zb,dist_comm p z,F.zp] at hl
    rw [hb] at ht
    linarith only [hl,ht,(sq_lt_sq₀ dist_nonneg F.positive.le).mpr hp]
  have h₅ := opposite_chord h₁ h₂ h₃ (by
    rw [coord_dot,coord_dot,F.bq]
    exact mul_lt_mul_of_pos_left h₄ (sq_pos_of_pos F.pos)) F.behind (hu.trans hv.symm)
  have h₆ := coords_dist b q z r
  rw [F.bq] at h₆
  have hc : 4*turn b q z^2 ≤ D^2*dist z r^2 := by
    linarith only [h₅,h₆,sq_nonneg (along b q z - along b q r)]
  have hh := F.half_span
  exact ⟨(sq_lt_sq₀ (F.side ▸ dist_nonneg) dist_nonneg).mp
      (lt_of_mul_lt_mul_left (hh.1.trans_le hc) (sq_nonneg D)),
    F.corner_max.trans_lt ((sq_lt_sq₀ (by linarith only [F.range,F.pos]) dist_nonneg).mp
      (lt_of_mul_lt_mul_left (hh.2.trans_le hc) (sq_nonneg D)))⟩

end MatchedFans
end

section
namespace MatchedFans
variable (F : MatchedFans X D s δ t h a b u p q z w)
include F

lemma corner_closer (hr : r ∈ innerEnds X D s) : dist z r < dist a r := by
  have ha := (active_ne_rest F.va F.rz).symm
  have hd := dist_pos.mpr ha
  obtain ⟨he,hf⟩ := diam_side F.bp ha F.zb F.zp F.ab F.ap
  have hn : along z a b < 0 := by
    have hh := along_eq z a b
    rw [dist_comm z a,F.zb,F.ab] at hh
    linarith only [hh,F.center_gap,
      mul_pos (mul_pos (Real.sqrt_pos.mpr (show (0:ℝ)<3 by norm_num)) F.positive)
        (dist_pos.mpr ha.symm)]
  have dot (v : Pt) (hv : v ∈ X) (hzv : dist z v = s) :
      0 ≤ along z a v * along z a r + turn z a v * turn z a r := by
    rw [coord_dot]
    apply mul_nonneg (sq_nonneg _)
    apply inside_along
    rw [hzv,dist_comm]
    exact F.rest_limit (inner_rest hr) hv
  have hb := dot b F.hb F.zb
  have hp := dot p F.hp F.zp
  rw [← he,← neg_eq_iff_eq_neg.mpr hf] at hp
  have hw : along z a r ≤ 0 := by
    by_contra! hx
    linarith only [hb,hp,mul_neg_of_neg_of_pos hn hx]
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    (by linarith only [along_eq z a r,hw,sq_pos_of_pos hd])

lemma last_ranks (hr : r ∈ innerEnds X D s) (hb : dist b r = s) :
    dist a r = s ∧ dist z w = h := by
  have hz := F.corner_closer hr
  obtain ⟨hl,hu⟩ := F.far hr hb
  have hk := lt_of_le_of_ne (F.rest_limit F.rz (inner_X hr)) (Single_free F.hz (inner_sub hr))
  have hw := F.across_lt
  have hp := (F.first_two.positive.trans F.first_two.gap).trans hw
  have h₁ := (mem_smaller (D:=D) (s:=s)).mpr ⟨hk.ne,(hk.trans F.gap).ne,
    realize (rest_sub F.rz) (inner_X hr) (dist_pos.mp (hp.trans hu))⟩
  have h₂ := (mem_smaller (D:=D) (s:=s)).mpr ⟨(hu.trans hk).ne,(hu.trans (hk.trans F.gap)).ne,
    realize (rest_sub F.rz) (rest_sub F.rw') (dist_pos.mp hp)⟩
  have := rank_step h₁ hl
  have := rank_step h₁ hu
  have := rank_step h₂ hw
  have := F.count
  have := F.r₂
  have := F.r₃
  have := rank_cap (smaller X D s) (dist z r)
  constructor
  · by_contra hn
    have ha : dist a r < s := lt_of_le_of_ne (by
      rw [dist_comm]; exact F.rest_limit (inner_rest hr) F.ha) hn
    have h₃ := (mem_smaller (D:=D) (s:=s)).mpr ⟨hn,(ha.trans F.gap).ne,
      realize F.ha (inner_X hr) (active_ne_inner F.va hr)⟩
    have := rank_step h₃ hz
    have := rank_cap (smaller X D s) (dist a r)
    omega
  have hj := F.side_mem
  rw [F.side] at hj
  exact rank_eq h₂ hj (by omega)

end MatchedFans
end
end

section
variable {D s e P Q : ℝ}

section
lemma end_polynomial (hd : 0 < D) (h₁ : 3*D < 4*s) (h₂ : 100*s < 77*D) :
    4*(s^2 + D*(D-s)/2 - s*(D-s))^2 < (4*s^2-D^2)*(4*D^2-(D+s)^2) := by
  let x := 4*s - 3*D
  have hx : 0 < x := sub_pos.mpr h₁
  have hx' : 10*x < D := by unfold x;linarith only [h₂,hd]
  have hl := mul_lt_mul_of_pos_left hx' (pow_pos hd 3)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx'.le 2) (sq_nonneg D)
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx'.le 3) hd.le
  have ho := pow_le_pow_left₀ (by positivity) hx'.le 4
  rw [show s=(3*D+x)/4 by unfold x;ring]
  linarith only [hl,hm,hn,ho,pow_pos hd 4]

lemma end_inequality (hs : 0 < s) (hd : s < D) (h₁ : 3*D < 4*s) (h₂ : 100*s < 77*D)
    (hl : s*(D-s) ≤ e) (hu : e ≤ s^2)
    (hp : 4*P^2 = D^2*(4*s^2-D^2)) (hq : 4*Q^2 = D^2*(4*D^2-(D+s)^2))
    (he : 2*P*Q = D^2*(s^2+D*(D-s)/2-e)) : False := by
  have hD := hs.trans hd
  have hx := end_polynomial hD h₁ h₂
  have hy := (sq_le_sq₀ (show 0 ≤ s^2+D*(D-s)/2-e by
    linarith only [hu,mul_pos hD (sub_pos.mpr hd)]) (show 0 ≤ s^2 + D*(D-s)/2 - s*(D-s) by
    linarith only [hl,hu,mul_pos hD (sub_pos.mpr hd)])).mpr (by linarith only [hl])
  have hi := congrArg (fun x => x^2) he
  change (2*P*Q)^2 = (D^2*(s^2+D*(D-s)/2-e))^2 at hi
  have hw : 4*P^2*(4*Q^2) = D^2*(4*s^2-D^2)*(D^2*(4*D^2-(D+s)^2)) := by rw [hp,hq]
  linarith only [hi,hw,mul_lt_mul_of_pos_left hx (pow_pos hD 4),
    mul_le_mul_of_nonneg_left hy (pow_pos hD 4).le]
end
end

section
variable {X : Finset Pt} {D s δ t h : ℝ} {a b u p q z w r : Pt}

section
namespace MatchedFans
variable (F : MatchedFans X D s δ t h a b u p q z w)
include F

theorem impossible : False := by
  obtain ⟨r,hr,hb⟩ := F.center_r F.center_b
  obtain ⟨ha,hw⟩ := F.last_ranks hr hb
  have h₁ := along_eq a b r
  have h₂ := along_eq a b q
  rw [F.ab,ha,hb] at h₁
  rw [F.ab,F.side',F.bq,F.product] at h₂
  have h₃ : along a b r = D^2/2 := by linarith only [h₁]
  have h₄ : along a b q = D*(D-s)/2 := by linarith only [h₂]
  have hp := coords a b r
  have hq := coords a b q
  rw [F.ab,ha,h₃] at hp
  rw [F.ab,F.side',F.product,h₄] at hq
  have hd := coord_dot a b q r
  rw [F.ab,h₃,h₄,mul_comm (turn a b q)] at hd
  have ht := along_eq a q r
  rw [F.side',F.product,ha] at ht
  have hl := F.lower_cross.trans ((sq_le_sq₀ (F.first_two.positive.trans F.first_two.gap).le
    dist_nonneg).mpr (F.qr_bound hr).1)
  refine end_inequality (P:=turn a b r) (Q:=turn a b q) F.positive F.gap F.range
    (F.low_scale hw) hl (sq_cap (F.qr_bound hr).2) ?_ ?_ ?_
  · linarith only [hp]
  · linarith only [hq]
  linarith only [hd,congrArg (fun v => D^2*v) ht]

end MatchedFans

theorem Bridge.impossible (G : Bridge X D s a b) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,F⟩ := G.matched
  exact F.impossible

theorem Near.impossible (N : Near X D s) : False := by
  obtain ⟨_,_,G⟩ := N.bridge
  exact G.impossible

theorem Top.loose (T : Top X D s) : ∃ a b c d, Loose X D s a b c d :=
  T.loose_or_near.resolve_right Near.impossible

theorem first_near (hX : 5 ≤ X.card)
    (h : ∀ D, (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) →
      ∀ a ∈ X, ∀ b ∈ X, ∀ x ∈ X, ∀ y ∈ X, dist a b = D → dist x y = D →
        dist a x = D ∨ dist a y = D ∨ dist b x = D ∨ dist b y = D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra hn
  obtain ⟨D,B⟩ := bad_of_failure hX hn
  obtain ⟨s,T⟩ := B.top
  exact Near.impossible ⟨T,h D B.bound⟩
end
end

section

structure Wheel (X C : Finset Pt) (D s : ℝ) : Prop extends Top X D s where
  sub : C ⊆ X
  odd : Nonbip C D
  neighbors : ∀ a ∈ C, 1 < (shell C a D).card

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

lemma Nonbip.remove (N : Nonbip C D) (hD : 0 < D) (a : Pt)
    (hc : (shell C a D).card ≤ 1) : Nonbip (C.erase a) D := by
  intro f
  let g (b : Pt) : Bool := if b = a then decide (∀ x ∈ shell C a D, f x = false) else f b
  have off {x : Pt} (hx : x ≠ a) : g x = f x := if_neg hx
  have edge {b : Pt} (hb : b ∈ C) (hab : dist a b = D) : g a ≠ g b := by
    rw [off (ne_of_length hab hD).symm]
    have hm : b ∈ shell C a D := mem_shell.mpr ⟨hb,hab⟩
    simp only [g,if_pos rfl]
    cases h : f b
    · have he (x) (hx : x ∈ shell C a D) : f x = false := by
        rw [card_le_one.mp hc _ hx _ hm,h]
      rw [decide_eq_true he]; decide
    · intro h'
      have ht := of_decide_eq_true h'
      exact Bool.noConfusion (h.symm.trans (ht b hm))
  obtain ⟨x,hx,y,hy,hxy,he⟩ := N g
  have hxa : x ≠ a := by rintro rfl; exact edge hy hxy he
  have hya : y ≠ a := by rintro rfl; exact edge hx ((dist_comm _ _).trans hxy) he.symm
  rw [off hxa,off hya] at he
  exact ⟨x,mem_erase.mpr ⟨hxa,hx⟩,y,mem_erase.mpr ⟨hya,hy⟩,hxy,he⟩

lemma Nonbip.wheel (N : Nonbip X D) (T : Top X D s) : ∃ C, Wheel X C D s := by
  let S := X.powerset.filter fun A => Nonbip A D
  have hh : S.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,N⟩⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image S Finset.card hh
  obtain ⟨hsub,h⟩ := mem_filter.mp hA
  have he := mem_powerset.mp hsub
  refine ⟨A,T,he,h,?_⟩
  intro a ha
  by_contra! hc
  have hk : A.erase a ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans he),h.remove T.pos a hc⟩
  exact (card_erase_lt_of_mem ha).not_ge (hm _ hk)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma pair (ha : a ∈ C) : ∃ b ∈ C, ∃ c ∈ C, b ≠ c ∧ dist a b = D ∧ dist a c = D := by
  obtain ⟨b,hb,c,hc,hne⟩ := one_lt_card.mp (G.neighbors _ ha)
  exact ⟨b,shell_sub hb,c,shell_sub hc,hne,(mem_shell.mp hb).2,(mem_shell.mp hc).2⟩

lemma next (ha : a ∈ C) (z : Pt) : ∃ b ∈ C, b ≠ z ∧ dist a b = D := by
  obtain ⟨b,hb,c,hc,hn,h,k⟩ := G.pair ha
  by_cases he : b = z
  · exact ⟨c,hc,he ▸ hn.symm,k⟩
  exact ⟨b,hb,he,h⟩

lemma pin : C ⊆ active X D := by
  intro a ha
  obtain ⟨b,hb,_,h⟩ := G.next ha a
  exact mem_pin (G.sub ha) (G.sub hb) h

lemma touches (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = D) : x ∈ C ∨ y ∈ C := by
  by_contra! ht
  obtain ⟨a,ha,b,hb,hab,hf⟩ := G.odd (fun z => decide (0 ≤ turn x y z))
  have he : (0 ≤ turn x y a) ↔ (0 ≤ turn x y b) := by simpa using hf
  have n {z} (h : z ∈ C) : z ≠ x ∧ z ≠ y :=
    ⟨fun e => ht.1 (e ▸ h),fun e => ht.2 (e ▸ h)⟩
  have hc := (G.lens hx hy hxy).cut (by norm_num : (1:ℝ)^2=1) (G.sub ha) (G.sub hb)
    (n ha).1 (n ha).2 (n hb).1 (n hb).2 hab.ge
  simp only [one_mul] at hc
  rcases hc with h|h
  · exact h.2.not_ge (he.mp h.1.le)
  exact h.1.not_ge (he.mpr h.2.le)

lemma partner (hx : x ∈ active X D) : ∃ a ∈ C, dist x a = D := by
  by_cases h : x ∈ C
  · obtain ⟨a,ha,_,he⟩ := G.next h x
    exact ⟨a,ha,he⟩
  obtain ⟨a,ha,he⟩ := active_support hx
  exact ⟨a,(G.touches (active_sub hx) (active_sub ha) he).resolve_left h,he⟩

end Wheel
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma total_odd : Nonbip X D := by
  intro f
  obtain ⟨x,hx,y,hy,h⟩ := G.odd f
  exact ⟨x,G.sub hx,y,G.sub hy,h⟩

lemma dry : Dry X D s :=
  fun _ hx _ hy => (G.total_odd.inside G.toTop hx hy).ne

lemma visible_set (ha : a ∈ C) : visible X a D = shell C a D := by
  have h : shell C a D ⊆ visible X a D := by
    intro x hx
    obtain ⟨hx,e⟩ := mem_shell.mp hx
    obtain ⟨y,hy,hn,he⟩ := G.next hx a
    exact G.visible_other (G.sub hx) e (G.sub hy) hn he
  exact (eq_of_subset_of_card_le h ((G.fan_limit a).trans (G.neighbors a ha))).symm

lemma count (ha : a ∈ C) : (shell C a D).card = 2 := by
  have := G.neighbors a ha
  have h := G.fan_limit a
  rw [G.visible_set ha] at h
  omega

lemma circuit : distMult C D = C.card := by
  have he : ∑ a ∈ C, (shell C a D).card = ∑ _a ∈ C, 2 :=
    sum_congr rfl fun _ ha => G.count ha
  unfold shell at he
  rw [sum_const,smul_eq_mul,← two_mul_edgeCount_eq_sum_deg C D G.pos] at he
  change 2 * distMult C D = C.card * 2 at he
  omega

lemma only (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hn : b ≠ c)
    (hab : dist a b = D) (hac : dist a c = D) :
    shell C a D = {b,c} := by
  exact (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨mem_shell.mpr ⟨hb,hab⟩,singleton_subset_iff.mpr
      (mem_shell.mpr ⟨hc,hac⟩)⟩)
    (by rw [G.count ha,card_pair hn])).symm

lemma see (ha : a ∈ C) (hx : x ∈ X) (hax : dist a x = D)
    (hz : z ∈ X) (hz' : z ≠ a)
    (h : ∀ y ∈ X, dist a y = D → dist z y ≤ dist z x) : x ∈ C := by
  have he : x ∈ visible X a D := mem_visible.mpr
    ⟨mem_shell.mpr ⟨hx,hax⟩,z,hz,hz',fun _ hes => h _ (shell_sub hes) (mem_shell.mp hes).2⟩
  rw [G.visible_set ha] at he
  exact shell_sub he

lemma center_sub : centers X D s ⊆ C := by
  intro x hx
  obtain ⟨a,ha,hxa⟩ := G.partner (centers_sub hx)
  have hv := G.visible_contact (G.sub ha) hx ((dist_comm _ _).trans hxa)
  rw [G.visible_set ha] at hv
  exact shell_sub hv

lemma unique (hx : x ∈ X) (hn : x ∉ C) (ha : a ∈ X) (hb : b ∈ X)
    (hxa : dist x a = D) (hxb : dist x b = D) : a = b := by
  by_contra h
  have ha' := (G.touches hx ha hxa).resolve_left hn
  have hv := G.visible_other hx ((dist_comm _ _).trans hxa) hb (Ne.symm h) hxb
  rw [G.visible_set ha'] at hv
  exact hn (shell_sub hv)

end Wheel
end

section
lemma dir_of_ne {u : ℝ} (h : u ≠ 0) : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*u := by
  rcases h.lt_or_gt with k|k
  · exact ⟨-1,by norm_num,by linarith⟩
  exact ⟨1,by norm_num,by simpa⟩

lemma Held.trans_dir (H : Held C)
    (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : 0 < e*turn x a b) (h' : 0 < e*turn x b c) : 0 < e*turn x a c := by
  rcases mul_pos_iff.mp h with hu|hu
  · exact mul_pos hu.1 (H.trans hx ha hb hc hu.2 (pos_of_mul_pos_right h' hu.1.le))
  have hv : turn x b c < 0 := neg_of_mul_pos_right h' hu.1.le
  rw [turn_swap x a c]
  exact mul_pos_of_neg_of_neg hu.1 (neg_neg_of_pos (H.trans hx hc hb ha
    (by rwa [turn_swap,neg_pos]) (by rw [turn_swap,neg_pos];exact hu.2)))

lemma Bad.beyond (B : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (hy : y ∈ active X D)
    (hab : dist a b = D) (hne : y ≠ a) (hay : dist a y ≠ D)
    (hz : z ∈ active X D) (hyz : dist y z = D)
    (he : e^2 = 1) (h : 0 < e*turn a b y) : 0 < e*turn a z y := by
  by_cases hzb : z = b
  · rwa [hzb]
  have hz' : z ≠ a := by rintro rfl; exact hay ((dist_comm _ _).trans hyz)
  have hy' : y ≠ b := by rintro rfl; exact hay hab
  have L := B.lens ha hb hab
  have ht := L.cut_aux he (active_sub hy) (active_sub hz) hne hy' hz' hzb hyz.ge h.le
  exact B.held.trans_dir L.left hz L.right hy (by rwa [turn_swap,mul_neg,neg_pos]) h

lemma Bad.outside (B : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hy : y ∈ active X D) (hab : dist a b = D) (hac : dist a c = D)
    (hne : y ≠ a) (hay : dist a y ≠ D) (he : e^2 = 1)
    (h : 0 < e*turn a b y) : 0 < e*turn a c y := by
  obtain ⟨z,hz,hyz⟩ := active_support hy
  have hl := B.beyond ha hb hy hab hne hay hz hyz he h
  have hu := (B.lens ha hc hac).off he hy hne (by rintro rfl; exact hay hac)
  rcases hu.lt_or_gt with k | k
  · have hm := B.beyond ha hc hy hac hne hay hz hyz (sign_neg he)
      (by rwa [neg_mul,neg_pos])
    rw [neg_mul,neg_pos] at hm
    exact (hl.asymm hm).elim
  exact k

lemma Bad.fan_between (B : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hx : x ∈ X) (hab : dist a b = D) (hac : dist a c = D) (hax : dist a x = D)
    (hbc : b ≠ c) (hxb : x ≠ b) (hxc : x ≠ c)
    (hb' : supported X a D b) (hc' : supported X a D c)
    (he : e^2 = 1) (h : 0 < e*turn a x b) : e*turn a x c < 0 := by
  have hl := (B.lens ha hx hax).off he (mem_pin' ha hc hac) (ne_of_length hac B.pos).symm hxc.symm
  by_contra! hn
  have hh := lt_of_le_of_ne hn hl.symm
  have ht := supported_turn B.pos hb' hc hac hbc
  rcases mul_pos_iff.mp h with k|k
  · have hu := pos_of_mul_pos_right hh k.1.le
    rcases ht.lt_or_gt with r|r
    · exact middle_contact B.pos hx hb hax hab hc' hu (by rwa [turn_swap,neg_pos])
    exact middle_contact B.pos hx hc hax hac hb' k.2 r
  have hu := neg_of_mul_pos_right hh k.1.le
  rcases ht.lt_or_gt with r|r
  · exact middle_contact B.pos hc hx hac hax hb' (by rwa [turn_swap,neg_pos])
      (by rw [turn_swap,neg_pos]; exact k.2)
  exact middle_contact B.pos hb hx hab hax hc' r (by rwa [turn_swap,neg_pos])
end

section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma supported_by (hb : b ∈ C) (hab : dist a b = D) : supported X a D b := by
  obtain ⟨c,hc,hca,hbc⟩ := G.next hb a
  exact ⟨hab,c,hca,(dist_comm _ _).trans hbc,G.bound _ (G.sub hc)⟩

lemma face (ha : a ∈ C) (hx : x ∈ C) (hq : q ∈ C) (hb : b ∈ C)
    (hxa : dist x a = D) (hxq : dist x q = D) (hab : dist a b = D)
    (haq : a ≠ q) (hbx : b ≠ x) (he : e^2 = 1) (h : e*turn x a q < 0) :
    0 < e*turn a x b := by
  have hxb : dist x b ≠ D := fun hh => G.no_triangle (G.sub hx) (G.sub ha) (G.sub hb) hxa hh hab
  have hbq : b ≠ q := by rintro rfl; exact hxb hxq
  have hl := (G.lens (G.sub hx) (G.sub hq) hxq).cut_aux he (G.sub ha) (G.sub hb)
    (ne_of_length hxa G.pos).symm haq hbx hbq hab.ge (by rw [turn_swap,mul_neg]; linarith)
  have hu := G.outside (G.sub hx) (G.sub hq) (G.sub ha) (G.pin hb) hxq hxa hbx hxb
    (sign_neg he) (by rwa [neg_mul,neg_pos])
  rwa [turn_rev,mul_neg,← neg_mul]

lemma heading (hx : x ∈ active X D) (hy : y ∈ active X D) (hxy : x ≠ y)
    (hd : dist x y ≠ D) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ e : ℝ, e^2 = 1 ∧ dist a x = D ∧ dist a b = D ∧
      0 < e * turn a x b ∧ e * turn a x y < 0 := by
  by_cases h : x ∈ C
  · obtain ⟨a,ha,q,hq,hn,hxa,hxq⟩ := G.pair h
    obtain ⟨e,he,ht⟩ := dir_of_ne (G.held.general hx (G.pin ha) hy
      (ne_of_length hxa G.pos) hxy (by rintro rfl;exact hd hxa))
    have hu := G.outside (G.sub h) (G.sub ha) (G.sub hq) hy hxa hxq hxy.symm hd he ht
    have hl := G.held.general hx (G.pin ha) (G.pin hq) (ne_of_length hxa G.pos)
      (ne_of_length hxq G.pos) hn
    rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hl).lt_or_gt with k|k
    · obtain ⟨b,hb,hbx,hab⟩ := G.next ha x
      exact ⟨a,ha,b,hb,e,he,(dist_comm _ _).trans hxa,hab,
        G.face ha h hq hb hxa hxq hab hn hbx he k,by rwa [turn_rev,mul_neg,neg_lt_zero]⟩
    obtain ⟨b,hb,hbx,hqb⟩ := G.next hq x
    exact ⟨q,hq,b,hb,e,he,(dist_comm _ _).trans hxq,hqb,
      G.face hq h ha hb hxq hxa hqb hn.symm hbx he (by rwa [turn_swap,mul_neg,neg_lt_zero]),
      by rwa [turn_rev,mul_neg,neg_lt_zero]⟩
  obtain ⟨a,ha,hxa⟩ := G.partner hx
  have hax := (dist_comm _ _).trans hxa
  obtain ⟨b,hb,c,hc,hn,hab,hac⟩ := G.pair ha
  obtain ⟨e,he,ht⟩ := dir_of_ne (G.held.general hx (G.pin ha) hy
    (ne_of_length hxa G.pos) hxy (by rintro rfl;exact hd hxa))
  have hh : e * turn a x y < 0 := by rwa [turn_rev,mul_neg,neg_lt_zero]
  have n {p} (hp : p ∈ C) : x ≠ p := fun h' => h (h' ▸ hp)
  have hl := (G.lens (G.sub ha) (active_sub hx) hax).off he (G.pin hb)
    (ne_of_length hab G.pos).symm (n hb).symm
  rcases hl.lt_or_gt with k|k
  · have hu := G.fan_between (G.sub ha) (G.sub hb) (G.sub hc) (active_sub hx)
      hab hac hax hn (n hb) (n hc) (G.supported_by hb hab) (G.supported_by hc hac)
      (sign_neg he) (by rwa [neg_mul,neg_pos])
    exact ⟨a,ha,c,hc,e,he,hax,hac,by rwa [neg_mul,neg_lt_zero] at hu,hh⟩
  exact ⟨a,ha,b,hb,e,he,hax,hab,k,hh⟩

end Wheel
end

section
lemma Held.same_side (H : Held C) (ha : a ∈ C) (hb : b ∈ C) (hx : x ∈ C) (hy : y ∈ C)
    (he : e^2 = 1) (h : 0 < e * turn a b x) (h' : 0 < e * turn a b y)
    (hn : x ≠ y) (hax : dist a x ≤ s) (hay : dist a y ≤ s)
    (hbx : dist b x ≤ s) (hby : dist b y ≤ s) : dist a b + dist x y < 2*s := by
  have hl := H.general ha hx hy (by rintro rfl; simp at h) (by rintro rfl; simp at h') hn
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hl).lt_or_gt with k|k
  · rw [dist_comm x y]
    linarith only [H.monge_dir ha hb hy hx h' (by rwa [turn_swap,mul_neg,neg_pos]),hay,hbx]
  linarith only [H.monge_dir ha hb hx hy h k,hax,hby]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma long (hx : x ∈ active X D) (hy : y ∈ active X D) (hn : x ≠ y)
    (hu : dist x y < D) (hl : 2*s-D ≤ dist x y) :
    ∃ a ∈ C, ∃ b ∈ C, FanEdge X D (dist x y) a b x y := by
  obtain ⟨a,ha,b,hb,e,he,hax,hab,ht,hk⟩ := G.heading hx hy hn hu.ne
  have hxa := (ne_of_length hax G.pos).symm
  have hxb : x ≠ b := by rintro rfl; simp at ht
  have hya : y ≠ a := by rintro rfl; simp at hk
  refine ⟨a,ha,b,hb,G.sub ha,G.sub hb,active_sub hx,active_sub hy,hab,hax,?_,rfl,hxb,hya⟩
  by_contra hby
  have hbx : dist b x ≠ D := G.no_triangle (G.sub ha) (G.sub hb) (active_sub hx) hab hax
  have h₁ : 0 < e*turn b a x := by rwa [turn_cycle]
  have h₂ : 0 < e*turn b a y := by
    rw [turn_cycle]
    exact G.held.trans_dir (G.pin ha) hy hx (G.pin hb) (by rwa [turn_swap,mul_neg,neg_pos]) ht
  have hyb : y ≠ b := by rintro rfl; simp at h₂
  obtain ⟨c,hc,hca,hbc⟩ := G.next hb a
  have hcx : c ≠ x := by rintro rfl; exact hbx hbc
  have h₃ := (G.lens (G.sub ha) (active_sub hx) hax).cut_aux he (G.sub hb) (G.sub hc)
    (ne_of_length hab G.pos).symm hxb.symm hca hcx hbc.ge ht.le
  have hcy : dist c y ≠ D := by
    intro h
    have hh := (G.lens (G.sub ha) (active_sub hx) hax).cut_aux (sign_neg he)
      (G.sub hc) (active_sub hy) hca hcx hya hn.symm h.ge (by rw [neg_mul];linarith only [h₃])
    rw [neg_mul,neg_lt_zero] at hh
    exact hk.asymm hh
  have hcx' : dist c x ≠ D := G.no_four (G.sub ha) (G.sub hc) (G.sub hb) (active_sub hx)
    hca.symm hxb.symm hab hax ((dist_comm _ _).trans hbc)
  have hba := (dist_comm _ _).trans hab
  have h₄ := G.outside (G.sub hb) (G.sub ha) (G.sub hc) hx hba hbc hxb hbx he h₁
  have h₅ := G.outside (G.sub hb) (G.sub ha) (G.sub hc) hy hba hbc hyb hby he h₂
  have h₆ := G.held.same_side (G.pin hb) (G.pin hc) hx hy he h₄ h₅ hn
    (G.cap _ (G.sub hb) _ (active_sub hx) hbx) (G.cap _ (G.sub hb) _ (active_sub hy) hby)
    (G.cap _ (G.sub hc) _ (active_sub hx) hcx') (G.cap _ (G.sub hc) _ (active_sub hy) hcy)
  linarith only [h₆,hbc,hl]

lemma at_second (hx : x ∈ active X D) (hy : y ∈ active X D) (he : dist x y = s) :
    ∃ a ∈ C, ∃ b ∈ C, FanEdge X D s a b x y := by
  have hh := G.long hx hy (ne_of_length he G.positive) (he.trans_lt G.gap)
    (by linarith only [G.gap,he])
  rwa [he] at hh

theorem internal : distMult (active X D) s ≤ C.card :=
  (G.fan_mult (fun _ hx _ hy => G.at_second hx hy)).trans_eq G.circuit

end Wheel
end

section

def ArcMix (a x y z : Pt) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α+β ∧ z-a = α • (x-a) + β • (y-a)

lemma arc_mix (hr : 0 < r) (hax : dist a x = r) (hay : dist a y = r)
    (haz : dist a z = r) (hxy : dist x y ≤ r) (hxz : dist x z ≤ r) (hyz : dist y z ≤ r)
    (hn : x ≠ y) (hm : x ≠ z) (hk : y ≠ z)
    (hx : ∃ u : Pt, u ≠ a ∧ dist u y ≤ dist u x ∧ dist u z ≤ dist u x ∧ dist u x ≤ r)
    (hy : ∃ u : Pt, u ≠ a ∧ dist u x ≤ dist u y ∧ dist u z ≤ dist u y ∧ dist u y ≤ r) :
    ArcMix a x y z := by
  rcases unit_cone_middle_vector (norm_dir hr hax) (norm_dir hr hay) (norm_dir hr haz)
      (dir_ne hr a hn) (dir_ne hr a hm) (dir_ne hr a hk)
      (arc_dot hr hax hay hxy) (arc_dot hr hax haz hxz) (arc_dot hr hay haz hyz) with h|h|h
  · obtain ⟨α,β,hα,hβ,hs,he⟩ := h
    refine ⟨α,β,hα,hβ,hs,?_⟩
    apply smul_right_injective Pt (inv_ne_zero hr.ne')
    dsimp only
    rwa [smul_add,smul_comm r⁻¹ α,smul_comm r⁻¹ β]
  · obtain ⟨u,hua,h₁,h₂,h₃⟩ := hx
    exact (arc_not_tight hr hay haz hax hua h₁ h₂ h₃ h).elim
  obtain ⟨u,hua,h₁,h₂,h₃⟩ := hy
  exact (arc_not_tight hr haz hax hay hua h₂ h₁ h₃ h).elim

lemma ArcMix.deficit (H : ArcMix a x y z) (hax : dist a x = r) (hay : dist a y = r)
    (haz : dist a z = r) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α+β ∧
      ∀ u : Pt, r^2-dist z u^2 = α*(r^2-dist x u^2) + β*(r^2-dist y u^2) +
        (α+β-1)*dist a u^2 := by
  obtain ⟨α,β,hα,hβ,hs,he⟩ := H
  refine ⟨α,β,hα,hβ,hs,?_⟩
  intro u
  have hh : along a u z = α*along a u x + β*along a u y := by
    unfold along
    rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have h₁ := along_eq a u x
  have h₂ := along_eq a u y
  have h₃ := along_eq a u z
  rw [hax,dist_comm u x] at h₁
  rw [hay,dist_comm u y] at h₂
  rw [haz,dist_comm u z] at h₃
  linarith only [hh,congrArg (fun v => α*v) h₁,congrArg (fun v => β*v) h₂,h₃]

lemma ArcMix.strict (H : ArcMix a x y z) (hax : dist a x = r) (hay : dist a y = r)
    (haz : dist a z = r) (hne : a ≠ u) (hxu : dist x u ≤ t) (hyu : dist y u ≤ t)
    (ht : t ≤ r) : dist z u < t := by
  obtain ⟨α,β,hα,hβ,hs,he⟩ := H.deficit hax hay haz
  have hp := dist_nonneg.trans hxu
  apply (sq_lt_sq₀ dist_nonneg hp).mp
  have hk := (sq_le_sq₀ hp (hp.trans ht)).mpr ht
  linarith only [he u,mul_le_mul_of_nonneg_left (sq_cap hxu) hα.le,
    mul_le_mul_of_nonneg_left (sq_cap hyu) hβ.le,
    mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hk),
    mul_pos (sub_pos.mpr hs) (sq_pos_of_pos (dist_pos.mpr hne))]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma mix (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hx : x ∈ X) (hn : x ∉ C)
    (hbc : b ≠ c) (hab : dist a b = D) (hac : dist a c = D) (hax : dist a x = D) :
    ArcMix a b c x := by
  obtain ⟨p,hpa,hpb,h₁⟩ := (G.supported_by hb hab).2
  obtain ⟨q,hqa,hqc,h₂⟩ := (G.supported_by hc hac).2
  exact arc_mix G.pos hab hac hax (G.bound _ (G.sub hb) _ (G.sub hc))
    (G.bound _ (G.sub hb) _ hx) (G.bound _ (G.sub hc) _ hx) hbc (fun h => hn (h ▸ hb))
    (fun h => hn (h ▸ hc))
    ⟨p,hpa,(h₁ _ (G.sub hc)).trans_eq hpb.symm,(h₁ _ hx).trans_eq hpb.symm,hpb.le⟩
    ⟨q,hqa,(h₂ _ (G.sub hb)).trans_eq hqc.symm,(h₂ _ hx).trans_eq hqc.symm,hqc.le⟩

end Wheel
end

section
lemma half_small (he : e ^ 2 = 1) (hxy : s ≤ dist x y)
    (hxp : dist x p ≤ s) (hyp : dist y p ≤ s)
    (hxq : dist x q ≤ s) (hyq : dist y q ≤ s)
    (hp : 0 ≤ e * turn x y p) (hq : e * turn x y p ≤ e * turn x y q)
    (h : s ≤ dist p q) : p = x ∨ p = y := by
  by_contra! hne
  have h₁ := strict_along (hyp.trans hxy) hne.1.symm
  have h₂ := strict_along_right (hxp.trans hxy) hne.2.symm
  have a := oriented_coords he x y q
  have b := oriented_dist he x y p q
  have b' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (dist_nonneg.trans hxp) dist_nonneg).mpr h)
    (sq_nonneg (dist x y))
  have h₃ : (e * turn x y p - e * turn x y q) ^ 2 ≤ (e * turn x y q) ^ 2 := by
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hq), sq_nonneg (e * turn x y p)]
  rcases le_total (along x y p) (along x y q) with k | k
  · have hq' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hxp)).mpr hxq)
      (sq_nonneg (dist x y))
    nlinarith only [a, b, b', hq', h₃, sq_pos_of_pos h₁, mul_nonneg h₁.le (sub_nonneg.mpr k)]
  · have ha := oriented_coords he y x q
    rw [turn_rev, mul_neg, neg_sq, along_rev, dist_comm y x] at ha
    have hq' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hxp)).mpr hyq)
      (sq_nonneg (dist x y))
    nlinarith only [ha, b, b', hq', h₃, sq_pos_of_pos (sub_pos.mpr h₂),
      mul_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr k)]

def InDisks (C : Finset Pt) (r : ℝ) (x : Pt) : Prop := ∀ a ∈ C, dist x a ≤ r

lemma InDisks.rev (h : InDisks C r x) (ha : a ∈ C) : dist a x ≤ r :=
  (dist_comm _ _).trans_le (h a ha)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma out (h : r < D) (hx : InDisks C r x) (ha : a ∈ C) : x ≠ a := by
  rintro rfl
  obtain ⟨b,hb,_,hab⟩ := G.next ha x
  exact (hx _ hb).not_gt (h.trans_eq hab.symm)

lemma disks (h : r < D) (hx : InDisks C r x) (hy : InDisks C r y) : dist x y < r := by
  by_contra! hh
  obtain ⟨a,ha,b,hb,hab,hf⟩ := G.odd (fun z => decide (0 ≤ turn x y z))
  have he : (0 ≤ turn x y a) ↔ (0 ≤ turn x y b) := by simpa using hf
  have sub (e : ℝ) (he : e^2 = 1) (h₁ : 0 ≤ e*turn x y a) (h₂ : 0 ≤ e*turn x y b) : False := by
    rcases le_total (e*turn x y a) (e*turn x y b) with k|k
    · exact (half_small he hh (hx _ ha) (hy _ ha) (hx _ hb) (hy _ hb)
        h₁ k (h.le.trans_eq hab.symm)).elim (G.out h hx ha).symm (G.out h hy ha).symm
    exact (half_small he hh (hx _ hb) (hy _ hb) (hx _ ha) (hy _ ha)
        h₂ k (h.le.trans_eq ((dist_comm b a).trans hab).symm)).elim
          (G.out h hx hb).symm (G.out h hy hb).symm
  by_cases ht : 0 ≤ turn x y a
  · exact sub 1 (by norm_num) (by simpa) (by simpa using he.mp ht)
  have hv := mt he.mpr ht
  exact sub (-1) (by norm_num) (by linarith) (by linarith)

lemma rest_disks (hx : x ∈ rest X D) : InDisks C s x :=
  fun _ ha => G.rest_limit hx (G.sub ha)

lemma interior (h : r < D) (hx : InDisks C r x) (hy : y ∈ active X D)
    (hn : y ∉ C) : dist x y < r := by
  obtain ⟨a,ha,e⟩ := G.partner hy
  obtain ⟨b,hb,c,hc,hn',hab,hac⟩ := G.pair ha
  have hm := G.mix ha hb hc (active_sub hy) hn hn' hab hac ((dist_comm _ _).trans e)
  rw [dist_comm]
  exact hm.strict hab hac ((dist_comm _ _).trans e) (G.out h hx ha).symm
    (hx.rev hb) (hx.rev hc) h.le

lemma all_disks (h : r < D) (hx : InDisks C r x) : InDisks (active X D) r x := by
  intro y hy
  by_cases hn : y ∈ C
  · exact hx y hn
  exact (G.interior h hx hy hn).le

end Wheel
end
end

section

structure CloseGap (D s r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ s
  close : 4*D^2*(s^2-r^2) ≤ s^2*(D^2-s^2)

structure Spoke (X C : Finset Pt) (D s : ℝ) (a b c : Pt) : Prop extends Wheel X C D s where
  ha : a ∈ C
  hb : b ∈ C
  hc : c ∈ C
  ne : b ≠ c
  ab : dist a b = D
  ac : dist a c = D

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

lemma Top.close (T : Top X D s) : CloseGap D s s :=
  ⟨T.positive,le_rfl,by
    rw [sub_self,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((sq_le_sq₀ T.positive.le T.pos.le).mpr T.gap.le))⟩

lemma CloseGap.sq (H : CloseGap D s r) (T : Top X D s) : D^2 ≤ 16*(r^2)/7 := by
  have h := T.strong_ratio
  have hp := sq_pos_of_pos T.pos
  apply le_of_mul_le_mul_left _ hp
  linarith only [H.close,sq_nonneg (D^2-2*s^2),mul_lt_mul_of_pos_left h hp]

lemma CloseGap.wide (H : CloseGap D s r) (T : Top X D s) : 2*s-D < r := by
  have hs := T.positive
  have hd := T.pos
  have ht := T.strong_ratio
  have hl : 2*D < 3*s := by nlinarith only [hs,hd,ht]
  have hu : s^2*(D^2-s^2) ≤ D^2*(D^2-s^2) := by
    have hk := (sq_lt_sq₀ hs.le hd.le).mpr T.gap
    exact mul_le_mul_of_nonneg_right hk.le (sub_nonneg.mpr hk.le)
  have hi : D^2-s^2 < 4*(s^2-(2*s-D)^2) := by
    linarith only [mul_pos (sub_pos.mpr T.gap) (show 0 < 11*s-5*D by linarith)]
  by_contra! hh
  have hh' := (sq_le_sq₀ H.pos.le (H.pos.le.trans hh)).mpr hh
  linarith only [H.close,hu,mul_lt_mul_of_pos_left hi (sq_pos_of_pos hd),
    mul_le_mul_of_nonneg_left hh' (sq_nonneg D)]

lemma Wheel.spoke (G : Wheel X C D s) (ha : a ∈ C) : ∃ b c, Spoke X C D s a b c := by
  obtain ⟨b,hb,c,hc,hn,h,k⟩ := G.pair ha
  exact ⟨b,c,G,ha,hb,hc,hn,h,k⟩

lemma Wheel.other (G : Wheel X C D s) (ha : a ∈ C) (hb : b ∈ C) (hab : dist a b = D) :
    ∃ c, Spoke X C D s a b c := by
  obtain ⟨c,hc,hn,hac⟩ := G.next ha b
  exact ⟨c,G,ha,hb,hc,hn.symm,hab,hac⟩

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma rev : Spoke X C D s a c b := ⟨P.toWheel,P.ha,P.hc,P.hb,P.ne.symm,P.ac,P.ab⟩
lemma xa : a ∈ X := P.sub P.ha
lemma xb : b ∈ X := P.sub P.hb
lemma xc : c ∈ X := P.sub P.hc
lemma bc : dist b c ≤ s := P.cap _ P.xb _ P.xc (P.no_triangle P.xa P.xb P.xc P.ab P.ac)
lemma list : shell C a D = {b,c} := P.only P.ha P.hb P.hc P.ne P.ab P.ac

lemma cases (hx : x ∈ C) (h : dist a x = D) : x = b ∨ x = c := by
  have he : x ∈ shell C a D := mem_shell.mpr ⟨hx,h⟩
  simpa [P.list] using he

lemma advance : ∃ d, Spoke X C D s b a d :=
  P.other P.hb P.ha ((dist_comm _ _).trans P.ab)

lemma neither (hx : x ∈ C) (hxb : x ≠ b) (hxc : x ≠ c) : dist a x ≤ s :=
  P.cap _ P.xa _ (P.sub hx) (fun h => (P.cases hx h).elim hxb hxc)

end Spoke
end

section

structure Inset (X C : Finset Pt) (D s r : ℝ) (a b c z : Pt) : Prop
    extends Spoke X C D s a b c where
  zone : CloseGap D s r
  zb : dist z b = r
  zc : dist z c = r
  short : 12*dist a z < 5*D
  projection : ∃ k : ℝ, dist a z ≤ k*D ∧ k ≤ 1 ∧
    ∀ y, 2*along a z y = k*(along a b y + along a c y)

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

lemma midpoint_sq (hab : dist a b = D) (hac : dist a c = D) :
    dist a (blend b c (1/2))^2 = D^2-dist b c^2/4 := by
  have h : dist a (blend b c (1/2))^2 =
      (dist a b^2+dist a c^2)/2 - dist b c^2/4 := by
    simp only [dist_sq_pt,blend,mkPt_zero,mkPt_one]
    ring
  rw [h,hab,hac];ring

lemma inset_metric (hab : dist a b = D) (hac : dist a c = D) (k : ℝ) :
    dist (blend a (blend b c (1/2)) k) b^2 =
      (1-k)^2*dist a (blend b c (1/2))^2+dist b c^2/4 := by
  have h : dist (blend a (blend b c (1/2)) k) b^2 =
      (1-k)^2*dist a (blend b c (1/2))^2+dist b c^2/4+
        (1-k)*(dist a b^2-dist a c^2)/2 := by
    simp only [dist_sq_pt,blend,mkPt_zero,mkPt_one]
    ring
  rw [h,hab,hac,sub_self,mul_zero,zero_div,add_zero]

lemma inset_lengths {p q d : ℝ} (H : CloseGap D s r) (T : Top X D s)
    (hd : d^2 ≤ s^2) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p^2 = D^2-d^2/4) (hf : q^2 = r^2-d^2/4) :
    0 < p ∧ p ≤ D ∧ q < p ∧ 12*(p-q) < 5*D := by
  have H₁ := H.sq T
  have H₂ := H.close
  have hD := T.pos
  have hs := T.positive
  have hh := (sq_lt_sq₀ hs.le hD.le).mpr T.gap
  have hr := (sq_lt_sq₀ H.pos.le hD.le).mpr (H.le.trans_lt T.gap)
  have hl : 6*D < 7*p :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp
      (by linarith only [he,hh,hd,sq_pos_of_pos hD])
  have hq' : D ≤ 2*q := by
    apply (sq_le_sq₀ hD.le (by positivity)).mp
    have hi : 4*(s^2-r^2) ≤ D^2-s^2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
      linarith only [H₂,sq_nonneg (D^2-s^2)]
    linarith only [hi,hf,hd,T.strong_ratio]
  have hm := (sq_lt_sq₀ hq hp).mp (show q^2 < p^2 by linarith only [he,hf,hr])
  refine ⟨hq.trans_lt hm,(sq_le_sq₀ hp hD.le).mp (by linarith only [he,sq_nonneg d]),hm,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ p+q by positivity)
  linarith only [he,hf,H₁,mul_lt_mul_of_pos_left hl hD,mul_le_mul_of_nonneg_left hq' hD.le,
    sq_pos_of_pos hD]

lemma Spoke.inset (P : Spoke X C D s a b c) (H : CloseGap D s r) :
    ∃ z, Inset X C D s r a b c z := by
  let p := dist a (blend b c (1/2))
  let q := Real.sqrt (r^2-dist b c^2/4)
  have he : p^2 = D^2-dist b c^2/4 := midpoint_sq P.ab P.ac
  have hh := H.sq P.toTop
  have hi := (sq_lt_sq₀ P.positive.le P.pos.le).mpr P.gap
  have hf : q^2 = r^2-dist b c^2/4 := Real.sq_sqrt (by linarith only [hh,hi,sq_cap P.bc,sq_nonneg D])
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  obtain ⟨hp,hl,ht,hu⟩ := inset_lengths H P.toTop (sq_cap P.bc) dist_nonneg hq he hf
  let k := 1-q/p
  have hk : 0 ≤ k := sub_nonneg.mpr ((div_le_one hp).mpr ht.le)
  have hu' : k ≤ 1 := sub_le_self _ (div_nonneg hq hp.le)
  have h₁ : (1-k)*p = q := by unfold k;rw [sub_sub_cancel,div_mul_cancel₀ _ (show p ≠ 0 from hp.ne')]
  have h₂ : (1-k)^2*p^2+dist b c^2/4 = r^2 := by
    rw [← mul_pow,h₁,hf];ring
  let z := blend a (blend b c (1/2)) k
  have hz : dist a z = k*p := blend_length _ _ hk
  refine ⟨z,P,H,(sq_eq_sq₀ dist_nonneg H.pos.le).mp ((inset_metric P.ab P.ac k).trans h₂),
    (sq_eq_sq₀ dist_nonneg H.pos.le).mp ?_,by linarith only [hu,h₁,hz],k,?_,hu',?_⟩
  · have ht := inset_metric P.ac P.ab k
    have e : blend c b (1/2) = blend b c (1/2) := by unfold blend; congr 1 <;> ring
    rw [e,dist_comm c b] at ht
    exact ht.trans h₂
  · exact hz.trans_le (mul_le_mul_of_nonneg_left hl hk)
  intro y
  simp only [z,along,inner_pt,PiLp.sub_apply,blend,mkPt_zero,mkPt_one]
  ring
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
lemma offset_deficit {k d v U : ℝ} (T : Top X D s) (hl : D-s ≤ l) (hu : 12*l < 5*D)
    (hk : l ≤ k*D) (hk' : k ≤ 1) (hd : d^2 ≤ s^2)
    (he : v^2 = l^2+d^2-k*U) (hv : d^2+(D^2-s^2)/2 ≤ U) :
    s^2*(D^2-s^2) < 2*D^2*(s^2-v^2) := by
  have hp := T.pos
  have hs := T.positive
  have h₁ := T.strong_ratio
  have h₂ := T.gap
  have h₃ : 7*D < 10*s := by
    nlinarith only [hp,hs,h₁]
  have h₄ : 0 < k := pos_of_mul_pos_left ((sub_pos.mpr h₂).trans_le (hl.trans hk)) hp.le
  have h₅ : k*(D^2+s^2)/2-l^2 ≤ s^2-v^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left hv h₄.le,
      mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hd)]
  have h₆ : l*(D^2+s^2)-2*D*l^2 ≤ 2*D*(s^2-v^2) := by
    linarith only [mul_le_mul_of_nonneg_left h₅ hp.le,
      mul_le_mul_of_nonneg_right hk (show 0 ≤ D^2+s^2 by positivity)]
  have h₇ : 0 < D^2+s^2-2*D*(l+(D-s)) := by
    linarith only [h₁,mul_lt_mul_of_pos_left hu hp,mul_lt_mul_of_pos_left h₃ hp,sq_pos_of_pos hp]
  have h₈ : (D-s)*(D^2+s^2)-2*D*(D-s)^2 ≤ 2*D*(s^2-v^2) := by
    linarith only [h₆,mul_nonneg (sub_nonneg.mpr hl) h₇.le]
  have h₉ : 0 < s^2+s*D-D^2 := by linarith only [h₁,mul_lt_mul_of_pos_left h₂ hs]
  linarith only [mul_le_mul_of_nonneg_left h₈ hp.le,mul_pos (sq_pos_of_pos (sub_pos.mpr h₂)) h₉]

namespace Inset
variable (F : Inset X C D s r a b c z)
include F

lemma rev : Inset X C D s r a c b z := by
  obtain ⟨k,hk,hk',h⟩ := F.projection
  exact ⟨F.toSpoke.rev,F.zone,F.zc,F.zb,F.short,k,hk,hk',fun y => by rw [h,add_comm]⟩

lemma far : D-s ≤ dist a z := by
  linarith only [dist_triangle a z b,F.ab,F.zb,F.zone.le]

lemma clear (hy : y ∈ active X D) (hay : dist a y ≤ s) :
    s^2*(D^2-s^2) < 2*D^2*(s^2-dist z y^2) := by
  have hp := F.pos
  by_cases h : a = y
  · rw [← h,dist_comm]
    have hu : 4*dist a z^2 < s^2*2 := by
      linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr F.short,
        F.strong_ratio,sq_pos_of_pos hp]
    linarith only [mul_lt_mul_of_pos_left hu (sq_pos_of_pos hp),sq_nonneg (s^2)]
  obtain ⟨k,hk,hk',he⟩ := F.projection
  have hh := along_eq a z y
  refine offset_deficit F.toTop F.far F.short hk hk' (sq_cap hay)
    (U:=along a b y+along a c y) (by linarith only [hh,he y]) ?_
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  rw [F.ab] at h₁
  rw [F.ac] at h₂
  by_cases hby : dist b y = D
  · have hcy : dist c y ≠ D := fun e =>
      F.no_four F.xa (active_sub hy) F.xb F.xc h F.ne F.ab F.ac
        ((dist_comm _ _).trans hby) ((dist_comm _ _).trans e)
    rw [hby] at h₁
    linarith only [h₁,h₂,sq_cap (F.cap _ F.xc _ (active_sub hy) hcy)]
  linarith only [h₁,h₂,sq_cap (F.cap _ F.xb _ (active_sub hy) hby),
    sq_cap (F.bound _ F.xc _ (active_sub hy))]

lemma below (hy : y ∈ active X D) (hay : dist a y ≤ s) : dist z y < r := by
  have hh := F.clear hy hay
  have ht := (sq_le_sq₀ F.zone.pos.le F.positive.le).mpr F.zone.le
  apply (sq_lt_sq₀ dist_nonneg F.zone.pos.le).mp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hh,F.zone.close,mul_le_mul_of_nonneg_left ht (sq_nonneg D)]

lemma disks : InDisks C r z := by
  intro y hy
  by_cases he : dist a y = D
  · rcases F.cases hy he with rfl | rfl
    · exact F.zb.le
    exact F.zc.le
  exact (F.below (F.pin hy) (F.cap _ F.xa _ (F.sub hy) he)).le

lemma eq_iff (hy : y ∈ C) : dist z y = r ↔ dist a y = D := by
  constructor
  · intro e
    by_contra hn
    exact (F.below (F.pin hy) (F.cap _ F.xa _ (F.sub hy) hn)).ne e
  intro he
  rcases F.cases hy he with rfl|rfl
  · exact F.zb
  exact F.zc

end Inset
end
end

section

structure Wing (X C : Finset Pt) (D s r : ℝ) (a b c x y : Pt) : Prop
    extends Spoke X C D s a b c where
  left : ∃ u, Inset X C D s r b a u x
  right : ∃ v, Inset X C D s r c a v y

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

lemma Spoke.wing (P : Spoke X C D s a b c) (H : CloseGap D s r) :
    ∃ x y, Wing X C D s r a b c x y := by
  obtain ⟨u,U⟩ := P.advance
  obtain ⟨v,V⟩ := P.rev.advance
  obtain ⟨x,F⟩ := U.inset H
  obtain ⟨y,G⟩ := V.inset H
  exact ⟨x,y,P,⟨u,F⟩,v,G⟩

namespace Wing
variable (H : Wing X C D s r a b c x y)
include H

lemma rev : Wing X C D s r a c b y x := ⟨H.toSpoke.rev,H.right,H.left⟩
lemma zone : CloseGap D s r := by obtain ⟨_,F⟩ := H.left; exact F.zone
lemma small : r < D := H.zone.le.trans_lt H.gap
lemma left_disks : InDisks C r x := by obtain ⟨_,F⟩ := H.left; exact F.disks
lemma ax : dist a x = r := by obtain ⟨_,F⟩ := H.left; exact (dist_comm _ _).trans F.zb
lemma ay : dist a y = r := H.rev.ax

lemma distinct : x ≠ y := by
  obtain ⟨u,F⟩ := H.left
  obtain ⟨v,J⟩ := H.right
  intro h
  have he : dist c u = D := (J.eq_iff F.hc).mp (h ▸ F.zc)
  exact H.no_four H.xb H.xc H.xa F.xc H.ne F.ne F.ab F.ac J.ab he

lemma ends (hz : InDisks C r z) (haz : dist a z = r) (hx : x ≠ z) (hy : y ≠ z) :
    ArcMix a x y z := by
  obtain ⟨u,F⟩ := H.left
  obtain ⟨v,J⟩ := H.right
  refine arc_mix H.zone.pos H.ax H.ay haz (H.disks H.small F.disks J.disks).le
    (H.disks H.small F.disks hz).le (H.disks H.small J.disks hz).le H.distinct hx hy
    ⟨u,F.ne.symm,?_,?_,?_⟩ ⟨v,J.ne.symm,?_,?_,?_⟩
  · rw [dist_comm u x,F.zc];exact J.disks.rev F.hc
  · rw [dist_comm u x,F.zc];exact hz.rev F.hc
  · rw [dist_comm,F.zc]
  · rw [dist_comm v y,J.zc];exact F.disks.rev J.hc
  · rw [dist_comm v y,J.zc];exact hz.rev J.hc
  · rw [dist_comm,J.zc]

lemma only_end (hz : InDisks C r z) (haz : dist a z = r) (hu : u ∈ C)
    (hne : a ≠ u) (hzu : dist z u = r) : x = z ∨ y = z := by
  by_contra! hn
  exact (ArcMix.strict (H.ends hz haz hn.1 hn.2) H.ax H.ay haz hne (H.left_disks _ hu)
    (H.rev.left_disks _ hu) le_rfl).ne hzu

end Wing

lemma Wheel.double (G : Wheel X C D s) (hr : CloseGap D s r) (hz : InDisks C r z)
    (ha : a ∈ C) (hu : u ∈ C) (hne : a ≠ u) (hza : dist z a = r) (hzu : dist z u = r) :
    ∃ b, Inset X C D s r b a u z := by
  obtain ⟨b,c,P⟩ := G.spoke ha
  obtain ⟨x,y,H⟩ := P.wing hr
  have pick {b c x y : Pt} (K : Wing X C D s r a b c x y) (hx : x = z) :
      ∃ b, Inset X C D s r b a u z := by
    obtain ⟨v,F⟩ := K.left
    subst x
    have hv := (F.cases hu ((F.eq_iff hu).mp hzu)).resolve_left hne.symm
    exact ⟨b,hv.symm ▸ F⟩
  exact (H.only_end hz ((dist_comm _ _).trans hza) hu hne hzu).elim (pick H) (pick H.rev)

lemma Wheel.two_contacts (G : Wheel X C D s) (hr : CloseGap D s r) (hz : InDisks C r z) :
    (shell C z r).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,u,hu,v,hv,hn,hn',hn''⟩ := choose_three h
  obtain ⟨_,F⟩ := G.double hr hz (shell_sub ha) (shell_sub hu) hn
    (mem_shell.mp ha).2 (mem_shell.mp hu).2
  exact (F.cases (shell_sub hv) ((F.eq_iff (shell_sub hv)).mp (mem_shell.mp hv).2)).elim
    hn'.symm hn''.symm
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
lemma coord_cross (a z b y : Pt) :
    along a z b * turn a z y - turn a z b * along a z y =
      dist a z^2 * turn a b y := by
  simp only [along,turn,det2,inner_pt,dist_sq_pt,PiLp.sub_apply]
  ring

namespace Inset
variable (F : Inset X C D s s a b c z)
include F

lemma dot_bound (hy : y ∈ active X D) (hay : dist a y = s) :
    D*along a z y < s*along a z b := by
  have hb := F.held.general (F.pin F.ha) (F.pin F.hb) hy (ne_of_length F.ab F.pos)
    (ne_of_length hay F.positive) (by rintro rfl;exact (hay.trans_lt F.gap).ne F.ab)
  obtain ⟨e,he,h₁⟩ := dir_of_ne hb
  have h₂ := F.outside F.xa F.xb F.xc hy F.ab F.ac
    (ne_of_length hay F.positive).symm (hay.trans_lt F.gap).ne he h₁
  have hp : 0 < turn a b y * turn a c y := by
    have hh := mul_pos h₁ h₂
    rwa [mul_mul_mul_comm,← sq,he,one_mul] at hh
  have hza := (F.out F.gap F.disks F.ha).symm
  obtain ⟨hu,hv⟩ := diam_side F.ne hza F.ab F.ac F.zb F.zc
  have hd := coord_cross a z b y
  have hd' := coord_cross a z c y
  rw [← hu,← neg_eq_iff_eq_neg.mpr hv] at hd'
  have h₃ : (turn a z b*along a z y)^2 < (along a z b*turn a z y)^2 := by
    have hk := mul_pos (mul_pos (sq_pos_of_pos (dist_pos.mpr hza))
      (sq_pos_of_pos (dist_pos.mpr hza))) hp
    rw [mul_mul_mul_comm,← hd,← hd'] at hk
    linarith only [hk]
  have hx := coords a z b
  have ht := coords a z y
  rw [F.ab] at hx
  rw [hay] at ht
  have hk : (D*along a z y)^2 < (s*along a z b)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (dist a z))
    linarith only [h₃,congrArg (fun w => along a z y^2*w) hx,
      congrArg (fun w => along a z b^2*w) ht]
  have hh := along_eq a z b
  rw [F.ab,F.zb] at hh
  have hl : 0 ≤ along a z b := by
    linarith only [hh,sq_nonneg (dist a z),(sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap]
  exact lt_of_not_ge fun h =>
    hk.not_ge ((sq_le_sq₀ (mul_nonneg F.positive.le hl) ((mul_nonneg F.positive.le hl).trans h)).mpr h)

lemma wide (hy : y ∈ active X D) (hay : dist a y = s) :
    2*s-D < dist z y := by
  have hx := along_eq a z b
  have ht := along_eq a z y
  rw [F.ab,F.zb] at hx
  rw [hay] at ht
  have hp := (sq_le_sq₀ (sub_nonneg.mpr F.gap.le) dist_nonneg).mpr F.far
  by_contra! hh
  linarith only [congrArg (fun u => s*u) hx,congrArg (fun u => D*u) ht,F.dot_bound hy hay,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr F.gap.le),
    mul_le_mul_of_nonneg_left (sq_cap hh) F.pos.le]

lemma top_third (H : Third X D s t) (hz : z ∈ rest X D)
    (hy : y ∈ active X D) (hay : dist a y = s) : 2*s-D < t :=
  (F.wide hy hay).trans_le (H.cap_t (rest_sub hz) (active_sub hy) (F.below hy hay.le))

end Inset
end

section
def wheelMarks (X C : Finset Pt) (D s : ℝ) :=
  C.filter (fun a => ∃ z ∈ rim X D s, ∃ b c, Inset X C D s s a b c z)

def leaves (X C : Finset Pt) (D : ℝ) := active X D \ C
def unused (X : Finset Pt) (D s : ℝ) := rest X D \ rim X D s

lemma leaf_sub : leaves X C D ⊆ active X D := sdiff_subset
lemma unused_sub : unused X D s ⊆ rest X D := sdiff_subset
lemma marks_sub : wheelMarks X C D s ⊆ C := filter_subset _ _

lemma between_mono_left {A B V : Finset Pt} (h : A ⊆ B) : betweenCount A V r ≤ betweenCount B V r := by
  rw [between_sum _ _ _ r h];omega

lemma between_mono_right {A B V : Finset Pt} (h : A ⊆ B) : betweenCount V A r ≤ betweenCount V B r := by
  rw [between_comm,between_comm V B]
  exact between_mono_left h

lemma Inset.unique (F : Inset X C D s r a b c x) (J : Inset X C D s r a p q y) : x = y := by
  have hby := (J.eq_iff F.hb).mpr F.ab
  have hcy := (J.eq_iff F.hc).mpr F.ac
  by_contra hn
  have he := rhombus hn F.ne F.zb F.zc hby hcy
  have hp := F.zone.pos
  have hh := F.zone.le.trans_lt F.gap
  have ht := F.toWheel.disks hh F.disks J.disks
  have hu := F.zone.sq F.toTop
  have hv := (sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap
  linarith only [he,sq_cap ht.le,sq_cap F.bc,hv,hu,sq_pos_of_pos hp]

lemma Inset.mark (F : Inset X C D s s a b c z) (hz : z ∈ rest X D) :
    a ∈ wheelMarks X C D s :=
  mem_filter.mpr ⟨F.ha,z,mem_rim.mpr ⟨hz,mem_pin (rest_sub hz) F.xb F.zb⟩,b,c,F⟩

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma sizes : X.card = C.card + (leaves X C D).card + (rim X D s).card + (unused X D s).card := by
  have := card_rest X D
  have := card_le_card (rim_sub (D:=D) (s:=s) (X:=X))
  have := card_le_card G.pin
  unfold leaves unused
  rw [card_sdiff_of_subset G.pin,card_sdiff_of_subset rim_sub]
  omega

lemma choice (hz : z ∈ heavy (rim X D s) C s) :
    ∃ a ∈ wheelMarks X C D s, ∃ b c, Inset X C D s s a b c z := by
  obtain ⟨hz,h⟩ := mem_heavy.mp hz
  obtain ⟨b,hb,c,hc,hn⟩ := one_lt_card.mp (show 1 < (shell C z s).card from h)
  obtain ⟨a,F⟩ := G.double G.close (G.rest_disks (rim_sub hz)) (shell_sub hb) (shell_sub hc)
    hn (mem_shell.mp hb).2 (mem_shell.mp hc).2
  exact ⟨a,F.mark (rim_sub hz),b,c,F⟩

lemma heavy_le : (heavy (rim X D s) C s).card ≤ (wheelMarks X C D s).card := by
  apply relation_bound (fun z a => ∃ b c, Inset X C D s s a b c z) (fun _ hz => G.choice hz)
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,J⟩
  exact F.unique J

lemma edges : distMult X s ≤ distMult (active X D) s + (rim X D s).card +
    (heavy (rim X D s) C s).card := by
  have hh := two_between (W:=rim X D s)
    (fun _ hz => G.two_contacts G.close (G.rest_disks (rim_sub hz)))
  rw [G.split_s,empty_mult G.positive G.dry,between_comm]
  have hl : betweenCount (rim X D s) (centers X D s) s ≤ betweenCount (rim X D s) C s :=
    between_mono_right G.center_sub
  omega

lemma budget_s : C.card + (leaves X C D).card + (unused X D s).card + 1 ≤
    distMult (active X D) s + (wheelMarks X C D s).card := by
  have := G.many
  have := G.edges
  have := G.heavy_le
  have := G.sizes
  omega

lemma marked : (leaves X C D).card + (unused X D s).card < (wheelMarks X C D s).card := by
  have := G.budget_s
  have := G.internal
  omega

end Wheel
end

section
lemma Top.unused_lt (T : Top X D s) (hz : z ∈ unused X D s) (hx : x ∈ X) :
    dist z x < s := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  exact lt_of_le_of_ne (T.rest_limit h hx)
    (fun he => h' (mem_rim.mpr ⟨h,mem_pin (rest_sub h) hx he⟩))

lemma Third.unused_le (T : Third X D s t) (hz : z ∈ unused X D s) (hx : x ∈ X) :
    dist z x ≤ t :=
  T.cap_t (rest_sub (unused_sub hz)) hx (T.unused_lt hz hx)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma at_mark :
    ∃ a ∈ wheelMarks X C D s, ∃ y ∈ active X D, dist a y = s := by
  let V := active X D
  let S := wheelMarks X C D s
  have sub : S ⊆ V := marks_sub.trans G.pin
  have he := card_sdiff_of_subset sub
  have hm : distMult (active X D) s ≤ (active V s).card := by
    rw [← active_eq V s]
    have hh := cap_mult G.positive (V:=active V s)
      (k:=2) (fun z hz => le_trans (card_le_card (show shell (active V s) z s ⊆ shell V z s from
        fun _ hw => mem_shell.mpr ⟨active_sub (shell_sub hw),(mem_shell.mp hw).2⟩))
        (G.two G.positive G.gap (active_sub hz)))
    omega
  by_contra! hn
  have hs : active V s ⊆ V \ S := by
    intro a ha
    obtain ⟨ha,y,hy,h⟩ := mem_active.mp ha
    exact mem_sdiff.mpr ⟨ha,fun h' => hn _ h' _ hy h⟩
  have hL : (leaves X C D).card = V.card-C.card := card_sdiff_of_subset G.pin
  have hk : C.card ≤ V.card := card_le_card G.pin
  have h₁ := card_le_card sub
  have h₂ := card_le_card hs
  have h₃ := G.budget_s
  unfold S at *
  omega

lemma marked_edge :
    ∃ a b c z y, Inset X C D s s a b c z ∧ z ∈ rest X D ∧ y ∈ active X D ∧ dist a y = s := by
  obtain ⟨a,ha,y,hy,h⟩ := G.at_mark
  obtain ⟨_,z,hz,b,c,F⟩ := mem_filter.mp ha
  exact ⟨a,b,c,z,y,F,rim_sub hz,hy,h⟩

lemma third_lower (H : Third X D s t) : 2*s-D < t := by
  obtain ⟨_,_,_,_,_,F,hz,hy,h⟩ := G.marked_edge
  exact F.top_third H hz hy h

lemma below_third (H : Third X D s t) (hx : x ∈ rest X D) (hy : y ∈ rest X D) :
    dist x y < t :=
  (G.total_odd.width G.toTop hx hy).trans_lt (G.third_lower H)

lemma third_inside (H : Third X D s t) (hx : x ∈ unused X D s) :
    InDisks C t x := fun _ hy => H.unused_le hx (G.sub hy)

lemma third_eq (H : Third X D s t) :
    distMult X t = distMult (active X D) t + betweenCount (unused X D s) C t +
      betweenCount (rim X D s) C t + betweenCount (rim X D s) (leaves X C D) t := by
  have he : distMult (rest X D) t = 0 := empty_mult H.tpos (fun _ hx _ hy =>
    (G.below_third H hx hy).ne)
  have hu : betweenCount (unused X D s) (active X D) t = betweenCount (unused X D s) C t := by
    apply sum_congr rfl
    intro z hz
    congr 1
    ext a
    simp only [mem_shell]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨G.pin h.1,h.2⟩⟩
    exact Classical.byContradiction (fun hn =>
      (G.interior (H.lt.trans H.gap) (G.third_inside H hz) h.1 hn).ne h.2)
  rw [split_mult (active_sub (X:=X) (d:=D)) H.tpos]
  change distMult (active X D) t + distMult (rest X D) t + betweenCount _ (rest X D) t = _
  rw [he,between_comm,between_sum _ _ _ _ rim_sub]
  change _ + (betweenCount (unused X D s) _ _ + _) = _
  rw [hu,between_comm (rim X D s) (active X D),between_sum _ _ _ _ G.pin,
    between_comm C,between_comm (active X D \ C)]
  unfold leaves
  omega

end Wheel
end

section
lemma Inset.half (F : Inset X C D s s a b c z) (H : CloseGap D s t)
    (hy : y ∈ active X D) (h : dist a y ≠ D) :
    2*(s^2-t^2) < s^2-dist z y^2 := by
  have hh := F.clear hy (F.cap _ F.xa _ (active_sub hy) h)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hh,H.close]

lemma Inset.near (F : Inset X C D s s a b c z) (H : CloseGap D s t)
    (hy : y ∈ active X D) (h : dist a y ≠ D) : dist z y < t := by
  apply (sq_lt_sq₀ dist_nonneg H.pos.le).mp
  linarith only [F.half H hy h,(sq_le_sq₀ H.pos.le F.positive.le).mpr H.le]

lemma ArcMix.majority (M : ArcMix a x y z) (hax : dist a x = s) (hay : dist a y = s)
    (haz : dist a z = s) :
    (∀ u, dist x u ≤ s → dist y u ≤ s → s^2-dist x u^2 ≤ 2*(s^2-dist z u^2)) ∨
    (∀ u, dist x u ≤ s → dist y u ≤ s → s^2-dist y u^2 ≤ 2*(s^2-dist z u^2)) := by
  obtain ⟨α,β,hα,hβ,hs,he⟩ := M.deficit hax hay haz
  rcases le_total α β with h|h
  · right
    intro u hx hy
    linarith only [he u,mul_nonneg hα.le (sub_nonneg.mpr (sq_cap hx)),
      mul_nonneg (show 0 ≤ 2*β-1 by linarith only [hs,h]) (sub_nonneg.mpr (sq_cap hy)),
      mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (dist a u))]
  left
  intro u hx hy
  linarith only [he u,mul_nonneg hβ.le (sub_nonneg.mpr (sq_cap hy)),
    mul_nonneg (show 0 ≤ 2*α-1 by linarith only [hs,h]) (sub_nonneg.mpr (sq_cap hx)),
    mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (dist a u))]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma near_fan (H : CloseGap D s t) (hz : InDisks C s z) (ha : a ∈ C) (hza : dist z a = s) :
    ∃ b ∈ C, dist a b = D ∧ ∀ u ∈ active X D, t ≤ dist z u → dist b u = D := by
  obtain ⟨b,c,P⟩ := G.spoke ha
  obtain ⟨x,y,F⟩ := P.wing G.close
  have hz' := (dist_comm _ _).trans hza
  have hh : (∀ u ∈ active X D, s^2-dist x u^2 ≤ 2*(s^2-dist z u^2)) ∨
      (∀ u ∈ active X D, s^2-dist y u^2 ≤ 2*(s^2-dist z u^2)) := by
    by_cases hx : x = z
    · left
      intro u hu
      rw [hx]
      linarith only [sq_cap (G.all_disks G.gap hz _ hu)]
    by_cases hy : y = z
    · right
      intro u hu
      rw [hy]
      linarith only [sq_cap (G.all_disks G.gap hz _ hu)]
    rcases (F.ends hz hz' hx hy).majority F.ax F.ay hz' with h|h
    · exact Or.inl (fun _ hu => h _ (G.all_disks G.gap F.left_disks _ hu)
        (G.all_disks G.gap F.rev.left_disks _ hu))
    exact Or.inr (fun _ hu => h _ (G.all_disks G.gap F.left_disks _ hu)
      (G.all_disks G.gap F.rev.left_disks _ hu))
  have sub {x b} (h : ∃ u, Inset X C D s s b a u x)
      (hm : ∀ u ∈ active X D, s^2-dist x u^2 ≤ 2*(s^2-dist z u^2)) :
      ∀ u ∈ active X D, t ≤ dist z u → dist b u = D := by
    obtain ⟨_,J⟩ := h
    intro u hu hv
    by_contra hn
    linarith only [J.half H hu hn,hm _ hu,(sq_le_sq₀ H.pos.le dist_nonneg).mpr hv]
  exact hh.elim (fun h => ⟨b,P.hb,P.ab,sub F.left h⟩)
    (fun h => ⟨c,P.hc,P.ac,sub F.right h⟩)

lemma joint (H : CloseGap D s t) (h : t ≠ s) (hz : z ∈ rim X D s) :
    (shell C z s).card + (shell C z t).card ≤ 2 := by
  obtain ⟨a,ha,he⟩ := G.dry.contact hz
  obtain ⟨b,hb,_,hh⟩ := G.near_fan H (G.rest_disks (rim_sub hz)) (G.center_sub ha)
    ((dist_comm _ _).trans he)
  have hd : Disjoint (shell C z s) (shell C z t) := by
    exact disjoint_left.mpr (fun _ hx hy => h ((mem_shell.mp hy).2.symm.trans (mem_shell.mp hx).2))
  have sub : shell C z s ∪ shell C z t ⊆ shell C b D := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact mem_shell.mpr ⟨shell_sub h,hh _ (G.pin (shell_sub h))
        (H.le.trans_eq (mem_shell.mp h).2.symm)⟩
    exact mem_shell.mpr ⟨shell_sub h,hh _ (G.pin (shell_sub h)) (mem_shell.mp h).2.ge⟩
  rw [← card_union_of_disjoint hd]
  exact (card_le_card sub).trans_eq (G.count hb)

end Wheel
end

section
lemma two_equal_on_arc (hr : 0 < r) (ht : t ≤ r) (hne : p ≠ a)
    (hx : dist a x = r) (hy : dist a y = r) (hz : dist a z = r)
    (hxy : dist x y ≤ r) (hxz : dist x z ≤ r) (hyz : dist y z ≤ r)
    (hxp : dist x p = t) (hyp : dist y p = t) (hzp : dist z p < t)
    (hu : u ≠ a) (huz : dist z u = r) (hux : dist x u ≤ r) (huy : dist y u ≤ r) :
    x = y := by
  by_contra hn
  have h₁ : x ≠ z := fun e => hzp.ne (e ▸ hxp)
  have h₂ : y ≠ z := fun e => hzp.ne (e ▸ hyp)
  have sub : ArcMix a x z y := by
    refine arc_mix hr hx hz hy hxz hxy ((dist_comm _ _).trans_le hyz)
      h₁ hn h₂.symm ⟨p,hne,?_,?_,?_⟩ ⟨u,hu,?_,?_,?_⟩
    · rw [dist_comm p z,dist_comm p x,hxp];exact hzp.le
    · rw [dist_comm p y,dist_comm p x,hxp,hyp]
    · rw [dist_comm,hxp];exact ht
    · rw [dist_comm u x,dist_comm u z,huz];exact hux
    · rw [dist_comm u y,dist_comm u z,huz];exact huy
    · rw [dist_comm,huz]
  exact (sub.strict hx hz hy hne.symm hxp.le hzp.le ht).ne hyp

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma leaf_contact (H : CloseGap D s t) (hp : p ∈ leaves X C D) (hbp : dist b p = D)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hax : dist x a = s) (hay : dist y a = s)
    (hxp : dist x p = t) (hyp : dist y p = t) : x = y := by
  obtain ⟨u,U⟩ := P.rev.advance
  obtain ⟨z,F⟩ := U.inset P.close
  have hcp : dist c p ≠ D := fun h => P.ne (P.unique (active_sub (leaf_sub hp)) (mem_sdiff.mp hp).2
    P.xb P.xc ((dist_comm _ _).trans hbp) ((dist_comm _ _).trans h))
  have hpa : p ≠ a := fun h => (mem_sdiff.mp hp).2 (h.symm ▸ P.ha)
  exact two_equal_on_arc P.positive H.le hpa ((dist_comm _ _).trans hax)
    ((dist_comm _ _).trans hay) ((dist_comm _ _).trans F.zb)
    (P.disks P.gap (P.rest_disks (rim_sub hx)) (P.rest_disks (rim_sub hy))).le
    (P.disks P.gap (P.rest_disks (rim_sub hx)) F.disks).le
    (P.disks P.gap (P.rest_disks (rim_sub hy)) F.disks).le hxp hyp (F.near H (leaf_sub hp) hcp)
    U.ne.symm F.zc (P.rest_limit (rim_sub hx) U.xc) (P.rest_limit (rim_sub hy) U.xc)

end Spoke

lemma Wheel.leaf_t (G : Wheel X C D s) (H : CloseGap D s t) (hp : p ∈ leaves X C D) :
    (shell (rim X D s) p t).card ≤ 2 := by
  obtain ⟨b,hb,hpb⟩ := G.partner (leaf_sub hp)
  rw [← G.count hb]
  apply relation_bound (fun x a => dist x a = s)
  · intro x hx
    obtain ⟨hx,hpx⟩ := mem_shell.mp hx
    obtain ⟨a,ha,hax⟩ := G.dry.contact hx
    have ha' := G.center_sub ha
    obtain ⟨c,hc,hac,he⟩ := G.near_fan H (G.rest_disks (rim_sub hx)) ha' ((dist_comm _ _).trans hax)
    have hcp := he p (leaf_sub hp) (hpx.ge.trans_eq (dist_comm p x))
    have h := G.unique (active_sub (leaf_sub hp)) (mem_sdiff.mp hp).2 (G.sub hb) (G.sub hc)
      hpb ((dist_comm _ _).trans hcp)
    exact ⟨a,mem_shell.mpr ⟨ha',(dist_comm _ _).trans (h.symm ▸ hac)⟩,(dist_comm _ _).trans hax⟩
  intro x hx y hy a ha h₁ h₂
  obtain ⟨ha,hba⟩ := mem_shell.mp ha
  obtain ⟨c,P⟩ := G.other ha hb ((dist_comm _ _).trans hba)
  exact P.leaf_contact H hp ((dist_comm _ _).trans hpb) (shell_sub hx) (shell_sub hy) h₁ h₂
    ((dist_comm _ _).trans (mem_shell.mp hx).2) ((dist_comm _ _).trans (mem_shell.mp hy).2)
end

section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma near_cost (H : Third X D s t) (h : CloseGap D s t) :
    2*C.card + 2 ≤ distMult (active X D) s + distMult (active X D) t := by
  have h₁ : betweenCount (rim X D s) C s + betweenCount (rim X D s) C t ≤
      (rim X D s).card * 2 := by
    have hh := sum_le_sum (s:=rim X D s) (f:=fun z => (shell C z s).card+(shell C z t).card)
      (g:=fun _ => 2) (fun _ hz => G.joint h H.lt.ne hz)
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,betweenCount] using hh
  have h₂ := bound_between (fun _ hz => G.two_contacts h (G.third_inside H hz))
  have h₃ := bound_between (fun _ hz => G.leaf_t h hz)
  have h₄ := G.rim_degree G.dry
  rw [between_comm] at h₄ h₃
  have h₅ : betweenCount (rim X D s) (centers X D s) s ≤ betweenCount (rim X D s) C s :=
    between_mono_right G.center_sub
  have h₆ := H.many_t
  rw [G.third_eq H] at h₆
  have := G.sizes
  omega

lemma few_leaves : (leaves X C D).card < C.card := by
  have := card_le_card (marks_sub (X:=X) (C:=C) (D:=D) (s:=s))
  have := G.marked
  omega

end Wheel

namespace FanEdge
variable (T : Top X D s)
include T

lemma next_r (F : FanEdge X D r a b x y) (hr : 0 < r)
    (he : e^2 = 1) (ht : 0 < e * turn a b x) : 0 < e * turn a x y := by
  have h := (T.lens F.ha F.hx F.ax).cut_aux (sign_neg he) F.hb F.hy
    (ne_of_length F.ab T.pos).symm F.xb.symm F.ya (ne_of_length F.xy hr).symm
    F.by'.ge (by rw [turn_swap,neg_mul,mul_neg,neg_neg];exact ht.le)
  rwa [neg_mul,neg_lt_zero] at h

lemma improve (F : FanEdge X D r a b x y) (hr : 0 < r)
    (he : e^2 = 1) (ht : 0 < e*turn a b x)
    (hu : u ∈ X) (hau : dist a u = D) (hub : u ≠ b)
    (h : 0 < e*turn a u x) : r < dist u y ∧ dist u y ≤ s := by
  have hm := T.held.monge_dir (mem_pin F.ha F.hx F.ax) (mem_pin' F.ha hu hau)
    (mem_pin' F.ha F.hx F.ax) (mem_pin' F.hb F.hy F.by') h (F.next_r T hr he ht)
  rw [F.ax,hau,F.xy] at hm
  exact ⟨by linarith only [hm],T.cap _ hu _ F.hy (fun hd =>
      T.no_four F.ha F.hy F.hb hu F.ya.symm hub.symm F.ab hau
        ((dist_comm _ _).trans F.by') ((dist_comm _ _).trans hd))⟩

lemma compare_left (F : FanEdge X D r a b x y) (J : FanEdge X D l a b u v)
    (hr : 0 < r) (hl : 0 < l) (hn : x ≠ u) :
    (r < dist u y ∧ dist u y ≤ s) ∨ (l < dist x v ∧ dist x v ≤ s) := by
  have L := T.lens F.ha F.hx F.ax
  have hb := mem_pin' F.ha F.hb F.ab
  have hu := mem_pin' F.ha J.hx J.ax
  obtain ⟨e,he,ht⟩ := dir_of_ne (T.held.general L.left hb L.right
    (ne_of_length F.ab T.pos) L.ne F.xb.symm)
  have hk := L.off he hu (ne_of_length J.ax T.pos).symm hn.symm
  rcases hk.lt_or_gt with h|h
  · exact Or.inl (F.improve T hr he ht J.hx J.ax J.xb (by rwa [turn_swap,mul_neg,neg_pos]))
  exact Or.inr (J.improve T hl he (T.held.trans_dir L.left hb L.right hu ht h)
    F.hx F.ax F.xb h)

end FanEdge
end

section
lemma fan_product {U V d f : ℝ} (hD : 0 < D) (h₁ : 0 ≤ d) (h₂ : 0 ≤ f)
    (hd : d ≤ D) (hf : f ≤ D) (hr : r^2 ≤ D^2)
    (hu : U^2 = d^2*(4*D^2-d^2)) (hv : V^2 = f^2*(4*D^2-f^2))
    (he : U*V = 2*D^2*(D^2-r^2)+d^2*f^2) :
    d*f ≤ D^2-r^2 := by
  have hl : 3*D^2*d^2 ≤ U^2 := by
    linarith only [hu,mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₁ hD.le).mpr hd) (sq_nonneg d)]
  have hk : 3*D^2*f^2 ≤ V^2 := by
    linarith only [hv,mul_le_mul_of_nonneg_left ((sq_le_sq₀ h₂ hD.le).mpr hf) (sq_nonneg f)]
  have hh : 3*D^2*d*f ≤ U*V := by
    apply (sq_le_sq₀ (by positivity) (by rw [he]; have := sub_nonneg.mpr hr; positivity)).mp
    linarith only [mul_le_mul hl hk (by positivity) (sq_nonneg U)]
  have hm : d*f ≤ D^2 := by rw [sq];exact mul_le_mul hd hf h₂ hD.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
  linarith only [hh,he,mul_le_mul_of_nonneg_right hm (mul_nonneg h₁ h₂)]

lemma Bad.product (B : Bad X D) (F : FanEdge X D r a b c y) :
    dist b c * dist a y ≤ D^2-r^2 := by
  have h₁ := along_eq a b c
  have h₂ := along_eq a b y
  have h₃ := along_eq a c y
  rw [F.ab,F.ax] at h₁
  rw [F.ab,F.by'] at h₂
  rw [F.ax,F.xy] at h₃
  have hu := coords a b c
  have hv := coords a b y
  have he := coord_dot a b c y
  have hx : along a b c = D^2-dist b c^2/2 := by linarith only [h₁]
  have hy : along a b y = dist a y^2/2 := by linarith only [h₂]
  rw [F.ab,F.ax,hx] at hu
  rw [F.ab,hy] at hv
  rw [F.ab,hx,hy] at he
  have hl := sq_cap (B.bound _ F.hx _ F.hy)
  rw [F.xy] at hl
  refine fan_product (U:=2*turn a b c) (V:=2*turn a b y) B.pos dist_nonneg dist_nonneg
    (B.bound _ F.hb _ F.hx) (B.bound _ F.ha _ F.hy) hl ?_ ?_ ?_
  · linarith only [hu]
  · linarith only [hv]
  linarith only [he,congrArg (fun w => D^2*w) h₃]

lemma mix_total {S d : ℝ} (hD : 0 < D) (hd : d^2 ≤ D^2) (hS : 1 < S)
    (he : (S*(2*D^2-d^2/2))^2 ≤ D^2*(4*D^2-d^2)) :
    S ≤ 6/5 ∧ 6*D^2*(S-1) ≤ d^2 := by
  have hp : 0 < 4*D^2-d^2 := by linarith only [hd,sq_pos_of_pos hD]
  have hh : S^2*(4*D^2-d^2) ≤ 4*D^2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [he]
  have hl : S^2 ≤ 4/3 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
    linarith only [hh,mul_le_mul_of_nonneg_left hd (sq_nonneg S)]
  have hk : 6*D^2 ≤ (S+1)*(4*D^2-d^2) := by
    linarith only [hd,mul_lt_mul_of_pos_right hS hp]
  exact ⟨by nlinarith only [hl],by linarith only [hh,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hS.le)]⟩
end

section
lemma ArcMix.fan_bounds (M : ArcMix a b c x) (hD : 0 < D)
    (hab : dist a b = D) (hac : dist a c = D) (hax : dist a x = D)
    (hn : b ≠ c) (hbc : dist b c ≤ D) (h : dist b x ≤ dist c x) :
    ∃ α β : ℝ, β ≤ 3/5 ∧ 6*D^2*(α+β-1) ≤ dist b c^2 ∧
      ∀ y, D^2-dist x y^2 = α*(D^2-dist b y^2) + β*(D^2-dist c y^2) +
        (α+β-1)*dist a y^2 := by
  obtain ⟨α,β,_,_,hs,he⟩ := M.deficit hab hac hax
  have h₁ := he b
  have h₂ := he c
  rw [dist_self,dist_comm c b,hab,dist_comm x b] at h₁
  rw [dist_self,hac,dist_comm x c] at h₂
  have hh : β ≤ α := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (dist_pos.mpr hn))
    linarith only [h₁,h₂,sq_cap h]
  have hb := along_eq a x b
  have hc := along_eq a x c
  rw [hax,hab,dist_comm x b] at hb
  rw [hax,hac,dist_comm x c] at hc
  have hl := cone_sq hax hab hac
  have hk : along a x b+along a x c = (α+β)*(2*D^2-dist b c^2/2) := by
    linarith only [h₁,h₂,hb,hc]
  rw [hk] at hl
  obtain ⟨h₃,h₄⟩ := mix_total hD (sq_cap hbc) hs hl
  exact ⟨α,β,by linarith only [hh,h₃],h₄,he⟩

lemma CloseGap.compare (H : CloseGap D s t) (T : Top X D s) :
    23*(D^2-t^2) < 30*(D^2-s^2) := by
  have hk := (sq_lt_sq₀ T.positive.le T.pos.le).mpr T.gap
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [H.close,mul_lt_mul_of_pos_right hk (sub_pos.mpr hk),
    mul_pos (sq_pos_of_pos T.pos) (sub_pos.mpr hk)]

lemma Spoke.large_side (P : Spoke X C D s a b c) (H : CloseGap D s t) (hn : x ∉ C)
    (F : FanEdge X D s a b x y) (J : FanEdge X D t a b c y) :
    dist c x < dist b x := by
  by_contra! h
  obtain ⟨α,β,hβ,hu,he⟩ := (P.mix P.ha P.hb P.hc F.hx hn P.ne F.ab P.ac F.ax).fan_bounds
    P.pos F.ab P.ac F.ax P.ne (P.bc.trans P.gap.le) h
  have ht := he y
  rw [F.xy,F.by',J.xy,sub_self,mul_zero] at ht
  have hh := P.product J
  have hp := (sq_lt_sq₀ H.pos.le P.pos.le).mpr (H.le.trans_lt P.gap)
  have hd : 6*(α+β-1)*dist a y^2 ≤ D^2-t^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    have hl := (sq_le_sq₀ (mul_nonneg dist_nonneg dist_nonneg) (sub_nonneg.mpr hp.le)).mpr hh
    linarith only [hl,mul_le_mul_of_nonneg_right hu (sq_nonneg (dist a y)),
      mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg t)]
  linarith only [ht,hd,H.compare P.toTop,mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hp.le)]

def Extra (X : Finset Pt) (D s t : ℝ) (a b : Pt) : Prop :=
  ∃ x u y, FanEdge X D s a b x y ∧ FanEdge X D t a b u y

lemma Wheel.extra_leaf (G : Wheel X C D s) (H : Third X D s t) (ha : a ∈ C) (hb : b ∈ C)
    (F : FanEdge X D s a b x y) (J : FanEdge X D t a b u y) : x ∈ leaves X C D := by
  have hn : x ≠ u := by
    rintro rfl
    exact H.lt.ne (J.xy.symm.trans F.xy)
  have hx := mem_pin' F.ha F.hx F.ax
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro hk
  obtain ⟨e,he,ht⟩ := dir_of_ne (G.held.general (G.pin ha) (G.pin hb) hx
    (ne_of_length F.ab G.pos) (ne_of_length F.ax G.pos) F.xb.symm)
  have h₁ := F.first G.toTop he ht J.hx J.ax J.xb hn
  have h₂ := G.held.trans_dir (G.pin ha) (G.pin hb) hx (mem_pin' F.ha J.hx J.ax) ht h₁
  have h₃ := G.fan_between F.ha F.hb F.hx J.hx F.ab F.ax J.ax F.xb.symm J.xb hn.symm
    (G.supported_by hb F.ab) (G.supported_by hk F.ax) (sign_neg he)
    (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
  rw [turn_swap,neg_mul,mul_neg,neg_neg] at h₃
  exact h₁.asymm h₃
end

section
def increments (X C : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (shell C a D).filter (Extra X D s t a)

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma singleton_loss (H : Third X D s t) (h : CloseGap D s t)
    (hl : (shell (leaves X C D) a D).card ≤ 1) (E : Extra X D s t a b) :
    ∃ x ∈ shell (leaves X C D) a D, dist c x < dist b x := by
  obtain ⟨x,u,y,F,J⟩ := E
  have hx := P.extra_leaf H P.ha P.hb F J
  have hh := mem_shell.mpr ⟨hx,F.ax⟩
  have hu : u ∈ C := by
    by_contra hn
    have hu : u ∈ leaves X C D := mem_sdiff.mpr ⟨mem_pin' J.ha J.hx J.ax,hn⟩
    have e := card_le_one.mp hl _ hh _ (mem_shell.mpr ⟨hu,J.ax⟩)
    subst u
    exact H.lt.ne (J.xy.symm.trans F.xy)
  obtain rfl := (P.cases hu J.ax).resolve_left J.xb
  exact ⟨x,hh,P.large_side h (mem_sdiff.mp hx).2 F J⟩

end Spoke

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma increment_le (H : Third X D s t) (h : CloseGap D s t) (ha : a ∈ C) :
    (increments X C D s t a).card ≤ (shell (leaves X C D) a D).card := by
  have sub : increments X C D s t a ⊆ shell C a D := filter_subset _ _
  by_cases hl : 2 ≤ (shell (leaves X C D) a D).card
  · exact (card_le_card sub).trans ((G.count ha).le.trans hl)
  have hk : (shell (leaves X C D) a D).card ≤ 1 := by omega
  have hh : (increments X C D s t a).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    by_contra hn
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    have P : Spoke X C D s a b c := ⟨G,ha,shell_sub hb,shell_sub hc,hn,
      (mem_shell.mp hb).2,(mem_shell.mp hc).2⟩
    obtain ⟨x,hx,h₁⟩ := P.singleton_loss H h hk eb
    obtain ⟨y,hy,h₂⟩ := P.rev.singleton_loss H h hk ec
    rw [card_le_one.mp hk _ hx _ hy] at h₁
    exact h₁.asymm h₂
  by_contra! hn
  obtain ⟨b,hb⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hn)
  obtain ⟨hb,x,u,y,F,J⟩ := mem_filter.mp hb
  have hx := G.extra_leaf H ha (shell_sub hb) F J
  have hp := card_pos.mpr (show (shell (leaves X C D) a D).Nonempty from
    ⟨x,mem_shell.mpr ⟨hx,F.ax⟩⟩)
  omega

lemma leaf_count : betweenCount C (leaves X C D) D = (leaves X C D).card := by
  rw [between_comm]
  have h (x) (hx : x ∈ leaves X C D) : (shell C x D).card = 1 := by
    obtain ⟨a,ha,hxa⟩ := G.partner (leaf_sub hx)
    refine le_antisymm ?_ (card_pos.mpr ⟨a,mem_shell.mpr ⟨ha,hxa⟩⟩)
    apply card_le_one.mpr
    intro b hb c hc
    exact G.unique (active_sub (leaf_sub hx)) (mem_sdiff.mp hx).2 (G.sub (shell_sub hb))
      (G.sub (shell_sub hc)) (mem_shell.mp hb).2 (mem_shell.mp hc).2
  unfold betweenCount
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_one]

lemma all_increments (H : Third X D s t) (h : CloseGap D s t) :
    ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card ≤ (leaves X C D).card := by
  rw [← G.leaf_count]
  have hh : ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card =
      ∑ a ∈ C, (increments X C D s t a).card := by
    simp only [links,increments,shell,filter_filter,card_filter,sum_product]
  rw [hh]
  exact sum_le_sum (fun _ ha => G.increment_le H h ha)

end Wheel
end

section
def fanBlock (X : Finset Pt) (D s t : ℝ) (a b : Pt) : Finset (Pt × Pt) :=
  (X ×ˢ X).filter fun p => FanEdge X D s a b p.1 p.2 ∨ FanEdge X D t a b p.1 p.2

def tally (X : Finset Pt) (D s t : ℝ) (a b : Pt) :=
  if Extra X D s t a b then 1 else 0

namespace Third
variable (H : Third X D s t)
include H

lemma compare (F : FanEdge X D t a b x y) (J : FanEdge X D t a b u v) (hn : x ≠ u) :
    FanEdge X D s a b u y ∨ FanEdge X D s a b x v := by
  rcases F.compare_left H.toTop J H.tpos H.tpos hn with h|h
  · exact Or.inl ⟨F.ha,F.hb,J.hx,F.hy,F.ab,J.ax,F.by',H.next J.hx F.hy h.2 h.1,J.xb,F.ya⟩
  exact Or.inr ⟨F.ha,F.hb,F.hx,J.hy,F.ab,F.ax,J.by',H.next F.hx J.hy h.2 h.1,F.xb,J.ya⟩

lemma block_single (hn : ¬ ∃ x y, FanEdge X D s a b x y) :
    (fanBlock X D s t a b).card ≤ 1 := by
  have get {p} (hp : p ∈ fanBlock X D s t a b) : FanEdge X D t a b p.1 p.2 :=
    (mem_filter.mp hp).2.resolve_left (fun h => hn ⟨_,_,h⟩)
  apply card_le_one.mpr
  intro p hp q hq
  apply Prod.ext
  · by_contra h
    exact (H.compare (get hp) (get hq) h).elim (fun F => hn ⟨_,_,F⟩) (fun F => hn ⟨_,_,F⟩)
  by_contra h
  exact (H.compare (get hp).swap (get hq).swap h).elim (fun F => hn ⟨_,_,F.swap⟩)
    (fun F => hn ⟨_,_,F.swap⟩)

lemma block_share (F : FanEdge X D s a b x y) (J : FanEdge X D t a b u v) :
    x = u ∨ y = v := by
  by_cases hn : x = u
  · exact Or.inl hn
  right
  rcases F.compare_left H.toTop J H.positive H.tpos hn with h|h
  · exact (h.1.not_ge h.2).elim
  have K : FanEdge X D s a b x v :=
    ⟨F.ha,F.hb,F.hx,J.hy,F.ab,F.ax,J.by',H.next F.hx J.hy h.2 h.1,F.xb,J.ya⟩
  exact (F.unique H.toTop K).2

lemma single_tally (F : FanEdge X D s a b x y) :
    ((fanBlock X D s t a b).filter fun p => FanEdge X D t a b p.1 y ∧ p.2 = y).card ≤
      tally X D s t a b := by
  unfold tally
  split
  · apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨K,hp⟩ := (mem_filter.mp hp).2
    obtain ⟨J,hq⟩ := (mem_filter.mp hq).2
    refine Prod.ext ?_ (hp.trans hq.symm)
    by_contra hn
    rcases K.compare_left H.toTop J H.tpos H.tpos hn with h|h
    · exact h.1.ne J.xy.symm
    exact h.1.ne K.xy.symm
  rename_i hn
  by_contra! hh
  obtain ⟨_,h⟩ := card_pos.mp hh
  exact hn ⟨_,_,_,F,(mem_filter.mp h).2.1⟩

lemma block_count (a b : Pt) : (fanBlock X D s t a b).card ≤
    1+tally X D s t a b+tally X D s t b a := by
  by_cases he : ∃ x y, FanEdge X D s a b x y
  · obtain ⟨x,y,F⟩ := he
    let A := (fanBlock X D s t a b).filter fun p => FanEdge X D t a b p.1 y ∧ p.2 = y
    let B := (fanBlock X D s t b a).filter fun p => FanEdge X D t b a p.1 x ∧ p.2 = x
    have h : fanBlock X D s t a b ⊆ insert (x,y) (A ∪ B.image Prod.swap) := by
      intro p hp
      rcases (mem_filter.mp hp).2 with J|J
      · exact mem_insert.mpr (Or.inl (Prod.ext (J.unique H.toTop F).1 (J.unique H.toTop F).2))
      apply mem_insert_of_mem
      rcases H.block_share F J with ht|ht
      · apply mem_union_right
        refine mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨J.hy,J.hx⟩,Or.inr J.swap⟩,?_,ht.symm⟩,rfl⟩
        rw [ht];exact J.swap
      apply mem_union_left
      exact mem_filter.mpr ⟨hp,by rw [ht];exact J,ht.symm⟩
    have h₁ : A.card ≤ tally X D s t a b := H.single_tally F
    have h₂ : B.card ≤ tally X D s t b a := H.single_tally F.swap
    have h₃ : (B.image Prod.swap).card ≤ B.card := card_image_le
    have := card_le_card h
    have := card_insert_le (x,y) (A ∪ B.image Prod.swap)
    have := card_union_le A (B.image Prod.swap)
    omega
  have := H.block_single he
  omega

end Third
end

section
lemma reversed_tally :
    (∑ p ∈ links C C D, tally X D s t p.2 p.1) = ∑ p ∈ links C C D, tally X D s t p.1 p.2 := by
  apply sum_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_links.mp hp
    exact mem_links.mpr ⟨h₂,h₁,(dist_comm _ _).trans h₃⟩
  · intro p hp q hq h
    exact congrArg Prod.swap h
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_links.mp hp
    exact ⟨p.swap,mem_links.mpr ⟨h₂,h₁,(dist_comm _ _).trans h₃⟩,rfl⟩
  exact fun _ _ => rfl

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma cover_pair (p : Pt × Pt) (hp : p ∈ links (active X D) (active X D) r)
    (h : r < D) (hl : 2*s-D ≤ r) (hr : 0 < r) :
    ∃ q ∈ links C C D, FanEdge X D r q.1 q.2 p.1 p.2 := by
  obtain ⟨hx,hy,he⟩ := mem_links.mp hp
  obtain ⟨a,ha,b,hb,F⟩ := G.long hx hy (ne_of_length he hr) (he.trans_lt h) (hl.trans_eq he.symm)
  rw [he] at F
  exact ⟨(a,b),mem_links.mpr ⟨ha,hb,F.ab⟩,F⟩

lemma both_count (H : Third X D s t) :
    distMult (active X D) s + distMult (active X D) t ≤ C.card +
      ((links C C D).filter (fun p => Extra X D s t p.1 p.2)).card := by
  let V := active X D
  let f (p : Pt × Pt) := fanBlock X D s t p.1 p.2
  have sub : links V V s ∪ links V V t ⊆ (links C C D).biUnion f := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨q,hq,F⟩ := G.cover_pair p h G.gap (by linarith only [G.gap]) G.positive
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_product.mpr ⟨F.hx,F.hy⟩,Or.inl F⟩⟩
    obtain ⟨q,hq,F⟩ := G.cover_pair p h (H.lt.trans H.gap) (G.third_lower H).le H.tpos
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_product.mpr ⟨F.hx,F.hy⟩,Or.inr F⟩⟩
  have hd : Disjoint (links V V s) (links V V t) :=
    disjoint_left.mpr (fun _ hx hy => H.lt.ne
      ((mem_links.mp hy).2.2.symm.trans (mem_links.mp hx).2.2))
  have hk : (links V V s ∪ links V V t).card ≤
      ∑ p ∈ links C C D, (1+tally X D s t p.1 p.2+tally X D s t p.2 p.1) :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun p _ => H.block_count p.1 p.2)))
  rw [card_union_of_disjoint hd,links_twice _ G.positive,links_twice _ H.tpos,sum_add_distrib,
    sum_add_distrib,reversed_tally,sum_const,smul_eq_mul,mul_one,links_twice _ G.pos,G.circuit] at hk
  rw [card_filter]
  unfold tally V at hk
  omega

theorem separation (H : Third X D s t) :
    s^2*(D^2-s^2) < 4*D^2*(s^2-t^2) := by
  by_contra! h
  have he : CloseGap D s t := ⟨H.tpos,H.lt.le,h⟩
  have := G.both_count H
  have := G.near_cost H he
  have := G.all_increments H he
  have := G.few_leaves
  omega

end Wheel
end

section
lemma Thin.protected (L : Thin D s l) (T : Top X D s) :
    4*D^2*(s^2-(D-l)^2) ≤ s^2*(D^2-s^2) := by
  have hD := T.pos
  have hs := T.positive
  have hl := L.short
  have ht := T.strong_ratio
  have h₁ : 7*D < 10*s := by nlinarith only [hD,hs,ht]
  have h₂ : 3*D*l ≤ 2*(D^2-s^2) := by
    rcases le_total l (D-s) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h hD.le,
        mul_pos (sub_pos.mpr T.gap) (show 0 < 2*s-D by linarith)]
    linarith only [L.linear,mul_le_mul_of_nonneg_right h hl.le,
      mul_lt_mul_of_pos_right h₁ hl,mul_pos hD hl]
  have hp : 0 < 2*D*l+(D^2-s^2+l^2) := by
    linarith only [h₂,sq_nonneg l,mul_pos hD hl]
  have h₃ : 4*D^2*l^2 ≤ (D^2-s^2)*(2*D*l+(D^2-s^2+l^2)) := by
    linarith only [mul_le_mul_of_nonneg_right h₂ hp.le,
      mul_le_mul_of_nonneg_right h₂ (mul_pos hD hl).le,
      mul_nonneg (mul_pos hD hl).le (sq_nonneg l),sq_nonneg (D*l)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left L.zone (sq_nonneg D),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg s)]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma short_gap (H : Third X D s t) (L : Thin D s l) : t < D-l := by
  have hh := G.separation H
  have hk := L.protected G.toTop
  have hp : 0 < D-l := by
    by_contra! h
    have hd := G.pos
    linarith only [L.linear,(sq_le_sq₀ hd.le L.short.le).mpr (show D ≤ l by linarith),
      mul_pos G.positive L.short,sq_nonneg s]
  apply (sq_lt_sq₀ H.tpos.le hp.le).mp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hh,hk]

lemma thin (M : Minimal X l) : Thin D s l := by
  obtain ⟨a,b,c,z,_,F,hz,_,_⟩ := G.marked_edge
  have hn := active_ne_rest (G.pin F.ha) hz
  have hh : Thin D s (dist a z) :=
    ⟨G.positive,G.gap,dist_pos.mpr hn,corner_gap G.positive G.gap F.ne hn F.ab F.ac F.zb F.zc
      F.bc ((dist_comm _ _).trans_le (G.rest_limit hz F.xa))⟩
  exact hh.smaller M.pos (M.le F.xa (rest_sub hz) hn)

lemma minimal_gap (M : Minimal X l) : SmallGap X D s l :=
  ⟨G.toTop,M,(G.thin M).small⟩

end Wheel

namespace Inset
variable (F : Inset X C D s s a b c z)
include F

lemma thin : Thin D s (dist a z) := by
  have hn := (F.out F.gap F.disks F.ha).symm
  exact ⟨F.positive,F.gap,dist_pos.mpr hn,corner_gap F.positive F.gap F.ne hn F.ab F.ac
    F.zb F.zc F.bc (F.disks.rev F.ha)⟩

lemma empty (hz : z ∈ rest X D) (hy : y ∈ active X D)
    (hay : dist a y = D) : y ∈ C := by
  by_contra hn
  obtain ⟨t,H⟩ := F.third_top
  have h := F.interior F.gap F.disks hy hn
  have ht := H.cap_t (rest_sub hz) (active_sub hy) h
  linarith only [F.short_gap H F.thin,ht,hay,dist_triangle a z y]

end Inset

lemma Wheel.no_leaf (G : Wheel X C D s) (ha : a ∈ wheelMarks X C D s)
    (hx : x ∈ leaves X C D) : dist a x ≠ D := by
  obtain ⟨_,z,hz,_,_,F⟩ := mem_filter.mp ha
  exact fun h => (mem_sdiff.mp hx).2 (F.empty (rim_sub hz) (leaf_sub hx) h)
end

section
lemma Thin.slim (H : Thin D s l) (h : 2*D < 3*s) : 2*l < 3*(D-s) := by
  have hs := H.positive
  have hh := H.gap
  by_contra! he
  linarith only [H.linear,mul_le_mul_of_nonneg_left he hs.le,
    mul_lt_mul_of_pos_right h (sub_pos.mpr hh),sq_nonneg l,mul_pos hs (sub_pos.mpr hh)]

lemma Thin.two_contacts (H : Thin D s l) (hf : 2*D < 3*s)
    (hab : dist a b = D) (hax : dist a x = l) (hbx : dist b x = D)
    (hap : dist a p = D) (hbp : dist b p ≤ s) (hxp : dist x p ≤ s) : False := by
  let Q := Real.sqrt (4*D^2-s^2)
  have hh := (sq_lt_sq₀ H.positive.le H.big.le).mpr H.gap
  have hq : Q^2 = 4*D^2-s^2 := Real.sq_sqrt (by linarith only [hh,sq_nonneg D])
  have ha := along_eq a b x
  have hb := along_eq a b p
  have hc := along_eq a x p
  have hd := coords a b x
  have he := coords a b p
  have hg := coord_dot a b x p
  rw [hab,hax,hbx] at ha
  rw [hab,hap] at hb
  rw [hax,hap] at hc
  rw [hab,hax] at hd
  rw [hab,hap] at he
  rw [hab] at hg
  refine two_rays (P := along a x p) (R := turn a b x) (K := turn a b p)
    H.big H.short H.positive H.gap (H.slim hf) hq (Real.sqrt_nonneg _) ?_ ?_ ?_ ?_
  · linarith only [hd,sq_nonneg (along a b x)]
  · have hp : 2*D^2-s^2 ≤ 2*along a b p := by linarith only [hb,sq_cap hbp]
    have hi : 0 ≤ 2*D^2-s^2 := by linarith only [hh,sq_nonneg D]
    linarith only [he,(sq_le_sq₀ hi (hi.trans hp)).mpr hp,congrArg (fun r => s^2*r) hq]
  · have hl : l*Q ≤ D^2-s^2+l^2 := by
      have h' : (l*Q)^2 ≤ (D^2-s^2+l^2)^2 := by rw [mul_pow,hq,mul_comm];exact H.zone
      nlinarith only [h',hh,sq_nonneg l]
    linarith only [hl,hc,sq_cap hxp]
  have hl : along a b p ≤ D^2 := by linarith only [hb,sq_nonneg (dist b p)]
  linarith only [hg,congrArg (fun r => r * along a b p) ha,
    mul_le_mul_of_nonneg_left hl (sq_nonneg l)]

lemma Top.high (T : Top X D s) : 2*D < 3*s := by
  nlinarith only [T.strong_ratio,T.pos,T.positive]

namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma must_close (hx : x ∈ X) (L : Thin D s (dist a x)) : dist x b = s := by
  obtain ⟨t,H⟩ := P.third_top
  have hh := P.short_gap H L
  have hb : t < dist x b := by linarith only [hh,P.ab,dist_triangle a x b]
  by_cases h : dist x b = D
  · have he : dist x c ≠ D :=
      P.no_four P.xa hx P.xb P.xc (dist_pos.mp L.short) P.ne P.ab P.ac h
    exact (L.two_contacts P.high P.ab rfl ((dist_comm _ _).trans h) P.ac P.bc
      (P.cap _ hx _ P.xc he)).elim
  exact H.next hx P.xb (P.cap _ hx _ P.xb h) hb

lemma must_mark (hx : x ∈ X) (L : Thin D s (dist a x)) :
    Inset X C D s s a b c x ∧ x ∈ rest X D := by
  obtain ⟨z,F⟩ := P.inset P.close
  have h : x = z := by
    by_contra hn
    have hh := rhombus hn P.ne (P.must_close hx L) (P.rev.must_close hx L) F.zb F.zc
    have h₁ : dist x z < D := by
      linarith only [dist_triangle x a z,dist_comm x a,F.short,L.slim P.high,P.high,P.pos]
    have hd := (sq_lt_sq₀ dist_nonneg P.pos.le).mpr h₁
    linarith only [hh,hd,sq_cap P.bc,P.strong_ratio,sq_nonneg s]
  subst z
  refine ⟨F,mem_rest.mpr ⟨hx,?_⟩⟩
  intro hv
  obtain ⟨p,hp,he⟩ := P.partner hv
  exact (F.disks _ hp).not_gt (P.gap.trans_eq he.symm)

end Spoke

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma mark_of_short (ha : a ∈ C) (hx : x ∈ X) (L : Thin D s (dist a x)) :
    a ∈ wheelMarks X C D s ∧ x ∈ rest X D := by
  obtain ⟨_,_,P⟩ := G.spoke ha
  obtain ⟨F,h⟩ := P.must_mark hx L
  exact ⟨F.mark h,h⟩

lemma core_far (L : Thin D s l) (ha : a ∈ C) (hx : x ∈ active X D) (hn : a ≠ x) :
    l < dist a x := by
  by_contra! hh
  exact active_out hx (G.mark_of_short ha (active_sub hx) (L.smaller (dist_pos.mpr hn) hh)).2

end Wheel
end

section

def branched (X C : Finset Pt) (D : ℝ) := linked C (leaves X C D) D
lemma branched_sub : branched X C D ⊆ C := linked_sub

lemma between_self (V : Finset Pt) (hr : 0 < r) : betweenCount V V r = 2 * distMult V r :=
  (links_card _ _ _).symm.trans (links_twice _ hr)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma branch_le : (branched X C D).card ≤ (leaves X C D).card := by
  apply relation_bound (fun a b => dist a b = D)
  · exact fun _ ha => (mem_linked.mp ha).2
  intro a ha b hb x hx e f
  exact G.unique (active_sub (leaf_sub hx)) (mem_sdiff.mp hx).2
    (G.sub (branched_sub ha)) (G.sub (branched_sub hb)) ((dist_comm _ _).trans e)
    ((dist_comm _ _).trans f)

lemma nonempty_branch (h : 0 < (leaves X C D).card) : 0 < (branched X C D).card := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨a,ha,e⟩ := G.partner (leaf_sub hx)
  exact card_pos.mpr ⟨a,mem_linked.mpr ⟨ha,x,hx,(dist_comm _ _).trans e⟩⟩

lemma disjoint : Disjoint (wheelMarks X C D s) (branched X C D) := by
  apply disjoint_left.mpr
  intro a ha h
  obtain ⟨_,x,hx,e⟩ := mem_linked.mp h
  exact G.no_leaf ha hx e

lemma branch_mark : (wheelMarks X C D s).card + (branched X C D).card ≤ C.card := by
  rw [← card_union_of_disjoint G.disjoint]
  exact card_le_card (union_subset marks_sub branched_sub)

lemma branch_budget : (leaves X C D).card + (unused X D s).card + (branched X C D).card <
    distMult (active X D) s := by
  have := G.branch_mark
  have := G.budget_s
  omega

lemma inside_split :
    distMult (active X D) s ≤ distMult C s + betweenCount (leaves X C D) (active X D) s := by
  have h : distMult (active X D) s = distMult C s + distMult (leaves X C D) s +
      betweenCount C (leaves X C D) s := split_mult G.pin G.positive
  rw [between_comm,between_sum _ _ _ _ G.pin]
  change _ ≤ _ + (betweenCount (leaves X C D) (leaves X C D) s + _)
  rw [between_self _ G.positive]
  omega

lemma leaf_block (hx : x ∈ leaves X C D) (hy : y ∈ active X D) (h : dist x y = s) :
    ∃ a ∈ branched X C D, ∃ b ∈ C, FanEdge X D s a b x y := by
  obtain ⟨a,ha,b,hb,F⟩ := G.at_second (leaf_sub hx) hy h
  exact ⟨a,mem_linked.mpr ⟨ha,x,hx,F.ax⟩,b,hb,F⟩

lemma block_count : (links (branched X C D) C D).card = 2*(branched X C D).card := by
  rw [links_card,betweenCount,sum_congr rfl (fun _ ha => G.count (branched_sub ha)),
    sum_const,smul_eq_mul,mul_comm]

lemma leaf_budget : betweenCount (leaves X C D) (active X D) s ≤ 2*(branched X C D).card := by
  rw [← G.block_count,links_card]
  exact G.fan_bound (fun _ hx _ hy => G.leaf_block hx hy)

lemma leaf_complete (h : 2*(branched X C D).card ≤ betweenCount (leaves X C D) (active X D) s)
    (ha : a ∈ branched X C D) (hb : b ∈ C) (hx : x ∈ C) (F : FanEdge X D s a b x y) : False := by
  let W := (links (branched X C D) C D).erase (a,b)
  have hk : (links (leaves X C D) (active X D) s).card ≤ W.card := by
    apply relation_bound (fun p q : Pt × Pt => FanEdge X D s q.1 q.2 p.1 p.2)
    · intro p hp
      obtain ⟨hu,hv,he⟩ := mem_links.mp hp
      obtain ⟨c,hc,d,hd,J⟩ := G.leaf_block hu hv he
      refine ⟨(c,d),mem_erase.mpr ⟨?_,mem_links.mpr ⟨hc,hd,J.ab⟩⟩,J⟩
      intro hcd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcd
      exact (mem_sdiff.mp hu).2 ((F.unique G.toTop J).1 ▸ hx)
    intro p _ q _ v _ I J
    exact Prod.ext (I.unique G.toTop J).1 (I.unique G.toTop J).2
  have hp : (a,b) ∈ links (branched X C D) C D := mem_links.mpr ⟨ha,hb,F.ab⟩
  rw [links_card] at hk
  exact (card_erase_lt_of_mem hp).not_ge ((G.block_count.le.trans h).trans hk)

lemma initial : distMult (active X D) s ≤ distMult C s + 2*(branched X C D).card :=
  G.inside_split.trans (Nat.add_le_add_left G.leaf_budget _)

theorem on_core : 0 < distMult C s := by
  have := G.initial
  have := G.branch_le
  have := G.branch_budget
  omega

end Wheel
end
end

section
structure FiveRing (X C : Finset Pt) (D s : ℝ) (a b c d e : Pt) : Prop extends Wheel X C D s where
  ha : a ∈ C
  hb : b ∈ C
  hc : c ∈ C
  hd : d ∈ C
  he : e ∈ C
  ab : dist a b = D
  bc : dist b c = D
  cd : dist c d = D
  de : dist d e = D
  ea : dist e a = D
  number : C.card = 5

variable {X C : Finset Pt} {D s t l r : ℝ} {a b c d e x y z u v : Pt}

namespace FiveRing
variable (P : FiveRing X C D s a b c d e)
include P

lemma rot : FiveRing X C D s b c d e a :=
  ⟨P.toWheel,P.hb,P.hc,P.hd,P.he,P.ha,P.bc,P.cd,P.de,P.ea,P.ab,P.number⟩

lemma rev : FiveRing X C D s a e d c b :=
  ⟨P.toWheel,P.ha,P.he,P.hd,P.hc,P.hb,(dist_comm _ _).trans P.ea,(dist_comm _ _).trans P.de,
    (dist_comm _ _).trans P.cd,(dist_comm _ _).trans P.bc,(dist_comm _ _).trans P.ab,P.number⟩

lemma xa : a ∈ X := P.sub P.ha
lemma xb : b ∈ X := P.sub P.hb
lemma xc : c ∈ X := P.sub P.hc
lemma xd : d ∈ X := P.sub P.hd
lemma xe : e ∈ X := P.sub P.he

lemma ac : dist a c ≤ s :=
  P.cap _ P.xa _ P.xc (P.no_triangle P.xb P.xa P.xc ((dist_comm _ _).trans P.ab) P.bc)

lemma ac_ne : a ≠ c := by
  intro h
  have he : dist c e = D := (dist_comm _ _).trans (h ▸ P.ea)
  exact P.no_triangle P.xc P.xd P.xe P.cd he P.de

lemma ab_ne : a ≠ b := ne_of_length P.ab P.pos

lemma elements : C = {a,b,c,d,e} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨P.ha,insert_subset_iff.mpr
      ⟨P.hb,insert_subset_iff.mpr ⟨P.hc,insert_subset_iff.mpr ⟨P.hd,singleton_subset_iff.mpr P.he⟩⟩⟩⟩
  simp [P.number,P.ab_ne,P.ac_ne,P.rev.ac_ne,P.rev.ab_ne,P.rot.ab_ne,P.rot.ac_ne,
    P.rot.rev.ac_ne,P.rot.rot.ab_ne,P.rot.rot.ac_ne,P.rot.rot.rot.ab_ne]

lemma cover (x : Pt) (hx : x ∈ C) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  simpa [P.elements] using hx

lemma around (hx : x ∈ C) : ∃ p q u v, FiveRing X C D s x p q u v := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,P⟩
  · exact ⟨_,_,_,_,P.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot.rot⟩

lemma short_pair (hx : x ∈ C) (hax : dist a x ≠ D) (hne : a ≠ x) : x = c ∨ x = d := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact (hax P.ab).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hax ((dist_comm _ _).trans P.ea)).elim

lemma no_turn (h : dist a c = s) (k : dist a d = s) : False :=
  P.five_angle P.high.le P.xc P.xd P.xb P.xe P.xa P.cd ((dist_comm _ _).trans P.bc)
    P.de P.ab ((dist_comm _ _).trans P.ea) ((dist_comm _ _).trans h) ((dist_comm _ _).trans k)

lemma one (hx : x ∈ C) : (shell (C) x s).card ≤ 1 := by
  obtain ⟨p,q,u,v,Q⟩ := P.around hx
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  rcases Q.short_pair hy (hxy.trans_lt Q.gap).ne (ne_of_length hxy Q.positive) with rfl|rfl <;>
    rcases Q.short_pair hz (hxz.trans_lt Q.gap).ne (ne_of_length hxz Q.positive) with rfl|rfl
  · rfl
  · exact (Q.no_turn hxy hxz).elim
  · exact (Q.no_turn hxz hxy).elim
  · rfl

lemma at_most_two : distMult C s ≤ 2 := by
  have := (active_matching P.positive (fun _ hx => P.one hx)).trans (card_le_card active_sub)
  have := P.number
  omega

lemma small : (leaves X C D).card + (unused X D s).card ≤ 2 := by
  have := P.number
  have := P.at_most_two
  have := P.initial
  have := P.branch_budget
  have := P.branch_mark
  have := P.marked
  omega

lemma fourteen : X.card ≤ 14 := by
  obtain ⟨t,H⟩ := P.third_top
  have hh := P.number
  have := P.small
  have := P.sizes
  have := card_le_card P.center_sub
  have := P.internal
  by_contra! hn
  have h' := H.inner_eight P.dry (by omega)
    (fun _ hx _ hy => P.below_third H (rim_sub hx) (rim_sub hy))
  omega

end FiveRing
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
def widths (X C : Finset Pt) (D s : ℝ) :=
  (distSet C).filter (fun w => ∃ a ∈ wheelMarks X C D s, ∃ b c, Spoke X C D s a b c ∧ dist b c = w)

lemma Spoke.width (P : Spoke X C D s a b c) (h : a ∈ wheelMarks X C D s) :
    dist b c ∈ widths X C D s :=
  mem_filter.mpr ⟨realize P.hb P.hc P.ne,a,h,b,c,P,rfl⟩

lemma offset_unique {A B : ℝ} (h : 0 < l)
    (ha : (D^2-s^2-l^2)^2 = (4*s^2-A^2)*l^2)
    (hb : (D^2-s^2-l^2)^2 = (4*s^2-B^2)*l^2) (hA : 0 ≤ A) (hB : 0 ≤ B) : A = B := by
  have hh := mul_right_cancel₀ (sq_pos_of_pos h).ne' (ha.symm.trans hb)
  exact (sq_eq_sq₀ hA hB).mp (by linarith only [hh])

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma width_budget : (distSet C).card + (widths X C D s).card ≤ (distSet X).card := by
  let U := distSet X \ distSet C
  have hab : distSet C ⊆ distSet X := by
    intro u hu
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := (mem_distSet_iff _ _).mp hu
    exact realize (G.sub hx) (G.sub hy) hn
  have hh : (widths X C D s).card ≤ U.card := by
    apply relation_bound (fun u l => (D^2-s^2-l^2)^2 = (4*s^2-u^2)*l^2)
    · intro u hu
      obtain ⟨_,a,ha,b,c,P,rfl⟩ := mem_filter.mp hu
      obtain ⟨_,z,hz,_,_,F⟩ := mem_filter.mp ha
      have hn := active_ne_rest (G.pin P.ha) (rim_sub hz)
      obtain ⟨J,_⟩ := P.must_mark (rest_sub (rim_sub hz)) F.thin
      refine ⟨dist a z,mem_sdiff.mpr ⟨realize P.xa (rest_sub (rim_sub hz)) hn,?_⟩,
        corner_sq P.ne hn P.ab P.ac J.zb J.zc⟩
      intro h
      obtain ⟨x,hx,y,hy,hxy,he⟩ := (mem_distSet_iff _ _).mp h
      exact (G.core_far F.thin hx (G.pin hy) hxy).ne' he
    intro a ha b hb l hl f g
    exact offset_unique (pos_of_mem_distSet (mem_sdiff.mp hl).1) f g
      (pos_of_mem_distSet (mem_filter.mp ha).1).le (pos_of_mem_distSet (mem_filter.mp hb).1).le
  unfold U at hh
  rw [card_sdiff_of_subset hab] at hh
  have := card_le_card hab
  omega

lemma width_twice : 2*(widths X C D s).card + 1 ≤ (distSet X).card := by
  obtain ⟨x,hx,y,hy,hxy,_⟩ := G.odd (fun _ => false)
  have hd : D ∈ distSet C := hxy ▸ realize hx hy (ne_of_length hxy G.pos)
  have hu : widths X C D s ⊆ (distSet C).erase D := by
    intro u hu
    obtain ⟨hm,_,_,_,_,P,rfl⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨(P.bc.trans_lt G.gap).ne,hm⟩
  have := (card_le_card hu).trans_lt (card_erase_lt_of_mem hd)
  have := G.width_budget
  omega

end Wheel
end
end

end
end Erdos132.First
