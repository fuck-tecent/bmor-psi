import Mathlib
import Conjectures.Erdos.P132.Finite25
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma dry_tilt_calc {A B H C P Z : ℝ} (hs : 0 < s) (hd : s < D) (hr : 0 < r) (hr' : r ≤ s)
    (ha : A = s^2/2) (hh : D^2 ≤ 2*H) (hp : P = r^2/2)
    (hb : A^2+B^2=s^2*D^2) (hc : H^2+C^2=s^2*D^2)
    (hz : P^2+Z^2=s^2*r^2) (hk : 0 < B*Z) (ht : (B-C)*Z ≤ (H-A)*P) : False := by
  have hd' := hs.trans hd
  have h₀ : A < H := by linarith only [ha,hh,(sq_lt_sq₀ hs.le hd'.le).mpr hd]
  have h₁ : 0 < H+A := by linarith only [ha,h₀,sq_pos_of_pos hs]
  have h₂ : C^2 < B^2 := by
    linarith only [hb,hc,mul_pos (sub_pos.mpr h₀) h₁]
  have h₃ : C*Z ≤ B*Z := le_of_sq_le_sq (by
    rw [mul_pow,mul_pow];exact mul_le_mul_of_nonneg_right h₂.le (sq_nonneg Z)) hk.le
  have h₄ : (H+A)^2*Z^2 ≤ (B+C)^2*P^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr h₀))
    have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀
      (show 0 ≤ (B-C)*Z by linarith only [h₃])
      (show 0 ≤ (H-A)*P by rw [hp];have := sub_pos.mpr h₀;positivity)).mpr ht) (sq_nonneg (B+C))
    rw [← mul_pow,← mul_assoc,show (B+C)*(B-C)=(H-A)*(H+A) by linarith only [hb,hc]] at h
    linarith only [h]
  have h₅ : (H+A)^2+(B+C)^2 ≤ 4*s^2*D^2 := by
    linarith only [hb,hc,sq_nonneg (A-H),sq_nonneg (B-C)]
  have h₆ : (H+A)^2 ≤ (D*r)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < s^2*r^2 by positivity)
    have h := mul_le_mul_of_nonneg_right h₅ (sq_nonneg P)
    have k := congrArg (fun w => (H+A)^2*w) hz
    rw [hp] at h k h₄
    linarith only [h₄,h,k]
  linarith only [le_of_sq_le_sq h₆ (by positivity),mul_le_mul_of_nonneg_left hr' hd'.le,ha,hh,
    sq_pos_of_pos (sub_pos.mpr hd)]

lemma Top.dry_tilt (G : Top X D s) (hua : dist u a = D) (hux : dist u x = D)
    (hub : dist u b = s) (hab : dist a b = D) (hxb : dist x b ≤ s)
    (hzb : dist z b = s) (hza : dist z a ≤ s) (hzx : dist z x ≤ dist z a)
    (hzu : dist z u ≤ s) : False := by
  have h₁ := along_eq u b a
  have h₂ := along_eq u b x
  have h₃ := along_eq u b z
  have h₄ := along_eq u a z
  have h₅ := along_eq u x z
  rw [hub,hua,dist_comm b a,hab] at h₁
  rw [hub,hux,dist_comm b x] at h₂
  rw [hub,dist_comm b z,hzb] at h₃
  rw [hua,dist_comm a z] at h₄
  rw [hux,dist_comm x z] at h₅
  have h₆ := coords u b a
  have h₇ := coords u b x
  have h₈ := coords u b z
  rw [hub,hua] at h₆
  rw [hub,hux] at h₇
  rw [hub] at h₈
  have h₉ := coord_dot u b a z
  have h₁₀ := coord_dot u b x z
  rw [hub,show along u b a=s^2/2 by linarith only [h₁]] at h₉
  rw [hub] at h₁₀
  have hr : 0 < dist u z := by linarith only [dist_triangle u z a,hua,hza,G.gap]
  refine dry_tilt_calc G.positive G.gap hr ((dist_comm _ _).trans_le hzu)
    (by linarith only [h₁]) (by linarith only [h₂,sq_cap hxb]) (by linarith only [h₃])
    h₆ h₇ h₈ ?_ ?_
  · have h : dist u z^2/2 < along u a z := by
      linarith only [h₄,sq_cap hza,(sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap]
    linarith only [h₉,mul_lt_mul_of_pos_left h (sq_pos_of_pos G.positive),
      congrArg (fun w => w*s^2) h₃,mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos G.positive)]
  have h : along u a z ≤ along u x z := by linarith only [h₄,h₅,sq_cap hzx]
  linarith only [h₉,h₁₀,mul_le_mul_of_nonneg_left h (sq_nonneg s),
    congrArg (fun w => w*along u b z) h₁]
end

section
lemma dry_bend_sq {A P Z : ℝ} (hs : 0 < s) (hd : s < D) (hs' : 0.7*D < s)
    (hsq : D^2 < 2*s^2)
    (hp : 0 ≤ P) (hp₁ : s^2*(D-s) ≤ 2*D*P) (hp₂ : 2*P ≤ s^2)
    (ha : (s^2/2)^2 + A^2=s^2*D^2) (hz : D^2*Z^2 ≤ A^2*(D-s)^2) :
    4*D^2*(P^2+Z^2) < s^2*(D^2-s^2+2*P)^2 := by
  have h := sub_pos.mpr hd
  have hd' := hs.trans hd
  have hw := sq_pos_of_pos h
  have hs₀ := sq_pos_of_pos hs
  have h₁ : 1.7*D*(D-s) < D^2-s^2 := by
    linarith only [mul_lt_mul_of_pos_right hs' h]
  have h₂ : 2.89*D^2*(D-s)^2 < (D^2-s^2)^2 := by
    linarith only [(sq_lt_sq₀ (by positivity)
      (sub_nonneg.mpr ((sq_le_sq₀ hs.le hd'.le).mpr hd.le))).mpr h₁]
  have h₃ : 1.7*s^2*(D-s)^2 ≤ 2*(D^2-s^2)*P := by
    linarith only [mul_le_mul_of_nonneg_right hp₁ (show 0 ≤ 1.7*(D-s) by positivity),
      mul_le_mul_of_nonneg_right h₁.le hp]
  have h₄ := sub_pos.mpr ((sq_lt_sq₀ hs.le hd'.le).mpr hd)
  linarith only [hz,congrArg (fun w => w*(D-s)^2) ha,
    mul_lt_mul_of_pos_right h₂ hs₀, mul_le_mul_of_nonneg_right h₃ hs₀.le,
    mul_lt_mul_of_pos_right hsq (mul_pos hs₀ hw),
    mul_nonneg (mul_nonneg h₄.le hp) (sub_nonneg.mpr hp₂),
    mul_pos (sq_pos_of_pos hd') (mul_pos hs₀ hw)]

lemma dry_bend {A P Z : ℝ} (hs : 0 < s) (hd : s < D) (ha : 0 < A)
    (hz : 0 ≤ Z) (hp₁ : s^2*(D-s) ≤ 2*D*P) (hp₂ : 2*P ≤ s^2)
    (ha' : (s^2/2)^2 + A^2=s^2*D^2) (hz' : P^2+Z^2 ≤ 2*s^2*P)
    (h : (s^2/2-P)^2+(A-Z)^2=s^2*s^2) : D^2*Z^2 ≤ A^2*(D-s)^2 := by
  have hd' := hs.trans hd
  have h₀ : Z ≤ A := by
    apply le_of_sq_le_sq _ ha.le
    linarith only [ha',hz',mul_nonneg (sub_nonneg.mpr hp₂)
      (show 0 ≤ 3*s^2-2*P by linarith only [hp₂,sq_nonneg s]),
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs.le hd'.le).mpr hd.le) (sq_nonneg s)]
  have h₁ : D*(s^2/2-P) ≤ s^3/2 := by linarith only [hp₁]
  have h₂ := (sq_le_sq₀ (mul_nonneg hd'.le (by linarith only [hp₂])) (by positivity)).mpr h₁
  have h₃ : s*A ≤ D*(A-Z) := by
    apply le_of_sq_le_sq _ (mul_nonneg hd'.le (sub_nonneg.mpr h₀))
    linarith only [h₂,congrArg (fun w => w*s^2) ha',congrArg (fun w => w*D^2) h]
  rw [← mul_pow,← mul_pow]
  exact (sq_le_sq₀ (by positivity) (mul_nonneg ha.le (sub_pos.mpr hd).le)).mpr
    (by linarith only [h₃])
end

section
lemma Top.dry_slope (G : Top X D s) (hua : dist u a = D) (hux : dist u x = D)
    (hub : dist u b = s) (hab : dist a b = D) (hxb : dist x b ≤ s)
    (hza : dist z a = s) (hzx : dist z x ≤ s) :
    s^2*(D-s) ≤ 2*D*along u b z := by
  have h₁ := along_eq u a b
  have h₂ := along_eq u x b
  have h₃ := along_eq u a z
  have h₄ := along_eq u x z
  rw [hua,hub,hab] at h₁
  rw [hux,hub] at h₂
  rw [hua,dist_comm a z,hza] at h₃
  rw [hux,dist_comm x z] at h₄
  have h₅ := coord_dot u a x b
  have h₆ := coord_dot u a x z
  have h₇ := coord_dot u a b z
  rw [hua] at h₅ h₆ h₇
  have h₈ : D*(D-s) ≤ along u a z := by
    have hh : D-s ≤ dist u z := by linarith only [hua,hza,dist_triangle u z a]
    linarith only [h₃,(sq_le_sq₀ (sub_pos.mpr G.gap).le dist_nonneg).mpr hh]
  have h₉ := along_upper u a x
  rw [hua,hux] at h₉
  have h₁₀ : 0 < turn u a x * turn u a b := by
    have h : s^2 < D^2 := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
    linarith only [h₅,mul_le_mul_of_nonneg_right h₉
      (show 0 ≤ along u a b by linarith only [h₁,sq_nonneg s]),
      mul_lt_mul_of_pos_left (show along u a b < along u x b by
        linarith only [h₁,h₂,h,sq_cap hxb]) (sq_pos_of_pos G.pos)]
  have h₁₁ : 0 ≤ turn u a x * turn u a z := by
    linarith only [h₆,mul_le_mul_of_nonneg_right h₉
      ((mul_pos G.pos (sub_pos.mpr G.gap)).le.trans h₈),
      mul_le_mul_of_nonneg_left (show along u a z ≤ along u x z by
        linarith only [h₃,h₄,sq_cap hzx]) (sq_nonneg D)]
  have h₁₂ : 0 ≤ turn u a b * turn u a z := by
    have h := mul_nonneg h₁₀.le h₁₁
    rw [mul_mul_mul_comm] at h
    exact nonneg_of_mul_nonneg_right h (mul_self_pos.mpr (left_ne_zero_of_mul h₁₀.ne'))
  apply le_of_mul_le_mul_left _ G.pos
  linarith only [h₇,h₁₂,congrArg (fun w => w*along u a z) h₁,
    mul_le_mul_of_nonneg_left h₈ (sq_nonneg s)]

set_option maxHeartbeats 600000 in
lemma Top.dry_down (G : Top X D s) (hua : dist u a = D) (hux : dist u x = D)
    (hub : dist u b = s) (hab : dist a b = D) (hxb : dist x b ≤ s)
    (hxa : dist x a ≤ s) (hza : dist z a = s) (hzx : dist z x ≤ dist z b)
    (hzb : dist z b ≤ s) (hzu : dist z u ≤ dist z b) : False := by
  have hs := G.positive
  have hd := G.pos
  have h := G.gap
  have h' := sub_pos.mpr h
  have h₀ := G.dry_slope hua hux hub hab hxb hza (hzx.trans hzb)
  have hp := nonneg_of_mul_nonneg_right
    ((show 0 ≤ s^2*(D-s) by positivity).trans h₀) (by positivity)
  have h₁ := along_eq u b z
  have h₂ := along_eq u b a
  have h₃ := along_eq u x z
  rw [hub,dist_comm b z] at h₁
  rw [hub,hua,dist_comm b a,hab] at h₂
  rw [hux,dist_comm x z] at h₃
  have hu := (dist_comm _ _).trans_le hzu
  have hp₂ : 2*along u b z ≤ s^2 := by linarith only [h₁,sq_cap hu]
  have hP : D^2-s^2+2*along u b z ≤ 2*along u x z := by linarith only [h₁,h₃,sq_cap hzx]
  have hps := sub_pos.mpr ((sq_lt_sq₀ hs.le hd.le).mpr h)
  have ha : along u b a = s^2/2 := by linarith only [h₂]
  have hk := coords u b a
  rw [ha,hub,hua] at hk
  obtain ⟨e,he,he'⟩ := dir_of_ne (show turn u b a ≠ 0 by
    intro hh
    rw [hh] at hk
    linarith only [hk,mul_pos hps (sq_pos_of_pos hs),pow_pos hs 4])
  have hm := oriented_coords he u b a
  have hn := oriented_coords he u b z
  rw [ha,hub,hua] at hm
  rw [hub] at hn
  by_cases hz : 0 ≤ e*turn u b z
  · have hh := oriented_dist he u b a z
    rw [ha,hub,dist_comm a z,hza] at hh
    have k := dry_bend hs h he' hz h₀ hp₂ hm (by
      linarith only [hn,mul_le_mul_of_nonneg_left (show dist u z^2 ≤ 2*along u b z by
        linarith only [h₁,sq_cap hzb]) (sq_nonneg s)]) hh
    have r := dry_bend_sq hs h
      ((sq_lt_sq₀ (by positivity) hs.le).mp (by linarith only [G.strong_ratio,sq_pos_of_pos hd]))
      G.strong_ratio hp h₀ hp₂ hm k
    have hu' := along_upper u x z
    rw [hux] at hu'
    have h₅ := (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (hP.trans (mul_le_mul_of_nonneg_left hu' (by norm_num)))
    rw [hn] at r
    linarith only [r,mul_le_mul_of_nonneg_left h₅ (sq_nonneg s)]
  have h₄ := coord_dot u b a x
  rw [hub,ha] at h₄
  have h₅ := along_eq u a x
  rw [hua,hux,dist_comm a x] at h₅
  have h₆ := along_upper u b x
  rw [hub,hux] at h₆
  have h₇ : 0 < turn u b a * turn u b x := by
    have hl : s*D < 2*along u a x := by
      linarith only [h₅,hps,sq_cap hxa,mul_pos hd h']
    linarith only [h₄,mul_lt_mul_of_pos_left (h₆.trans_lt hl) (sq_pos_of_pos hs)]
  have hx : 0 < e*turn u b x := by
    apply pos_of_mul_pos_right _ he'.le
    rw [mul_mul_mul_comm,← sq,he,one_mul]
    exact h₇
  have h₈ := mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_ge hz)
  rw [mul_mul_mul_comm,← sq,he,one_mul] at h₈
  have h₉ := coord_dot u b x z
  rw [hub] at h₉
  linarith only [h₈,h₉,mul_le_mul_of_nonneg_right h₆ hp,
    mul_le_mul_of_nonneg_left hP (sq_nonneg s),
    mul_le_mul_of_nonneg_left hp₂ (mul_pos hs h').le,mul_pos (pow_pos hs 2) (mul_pos hd h')]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma bare_inner : innerEnds X D s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y,hy,h⟩ := active_support hx
  exact G.dry x (inner_rest hx) y (inner_rest hy) h

lemma bare_outer : outer X D s = active X D := by
  rw [outer,G.bare_inner,union_empty]

lemma bare_five : (spine X D).card = 5 := by
  rw [G.spine_size,G.hubs_eq_three,G.connected]

lemma bare_isolated : isolatedD X D = 0 := by
  have := G.isolated_lt G.has_hub
  have := G.connected
  omega

lemma long_fan (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hua : dist u a = D)
    (hub : dist u b = D) (hab : s ≤ dist a b) : a ∈ hubs X D := by
  have vu := mem_pin hu ha hua
  have va := mem_pin' hu ha hua
  have vb := mem_pin' hu hb hub
  let H := shell (spine X D) u D
  let A := shell (spine X D) a D
  let B := shell (spine X D) b D
  have sub : spine X D ⊆ H ∪ (A ∪ B) := by
    intro x hx
    by_cases h : x = b
    · subst x
      exact mem_union_left _ (mem_shell.mpr ⟨hx,hub⟩)
    have k := G.triangle_cover vu va vb hua (G.gap.le.trans_eq hub.symm) hab (spine_sub hx) h
    simpa only [H,A,B,mem_union,mem_shell,hx,true_and] using k
  have uu := G.hubs_spine (hub_of hu ha hb (dist_pos.mp (G.positive.trans_le hab)) hua hub)
  have k : 1 ≤ (A ∩ B).card := card_pos.mpr ⟨u,mem_inter.mpr
    ⟨mem_shell.mpr ⟨uu,(dist_comm _ _).trans hua⟩,mem_shell.mpr ⟨uu,(dist_comm _ _).trans hub⟩⟩⟩
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_add_card_inter A B
  have : H.card ≤ 2 := G.spine_two hu
  have : A.card ≤ 2 := G.spine_two ha
  have : B.card ≤ 2 := G.spine_two hb

  have : (spine X D).card = 5 := G.bare_five
  by_contra hn
  have h := G.spine_degree va
  rw [if_neg hn] at h
  change A.card = _ at h
  omega

lemma bare_set (hu : u ∈ hubs X D) (ha : a ∈ hubs X D) (hb : b ∈ hubs X D)
    (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) : hubs X D = {u,a,b} := by
  refine (eq_of_subset_of_card_le (insert_subset hu
    (insert_subset ha (singleton_subset_iff.mpr hb))) ?_).symm
  simp [G.hubs_eq_three,hua,hub,hab]

lemma at_long (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hua : dist u a = D)
    (hab : dist a b = D) (hub : dist u b = s) : hubs X D = {a,u,b} :=
  G.bare_set (hub_of ha hu hb (ne_of_length hub G.positive) ((dist_comm _ _).trans hua) hab)
    (G.long_fan ha hu hb ((dist_comm _ _).trans hua) hab hub.ge)
    (G.long_fan ha hb hu hab ((dist_comm _ _).trans hua) ((dist_comm _ _).trans hub).ge)
    (ne_of_length hua G.pos).symm (ne_of_length hab G.pos) (ne_of_length hub G.positive)

lemma long_tip (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X)
    (hua : dist u a = D) (hab : dist a b = D) (hub : dist u b = s)
    (hux : dist u x = D) (hn : a ≠ x) : x ∈ tipsD X D := by
  have hxb : x ≠ b := by rintro rfl; exact G.gap.ne (hub.symm.trans hux)
  exact mem_sdiff.mpr ⟨mem_pin' hu hx hux,by
    simp [G.at_long hu ha hb hua hab hub,hn.symm,(ne_of_length hux G.pos).symm,hxb]⟩

lemma tip_short (hu : u ∈ X) (ha : a ∈ X) (hx : x ∈ tipsD X D)
    (hua : dist u a = D) (hux : dist u x = D) : dist x a ≤ t :=
  G.cap_t (active_sub (sdiff_subset hx)) ha (lt_of_not_ge fun h =>
    (mem_sdiff.mp hx).2 (G.long_fan hu (active_sub (sdiff_subset hx)) ha hux hua h))

end HighThird

structure BareThree (X : Finset Pt) (D s t : ℝ) (a u v b c : Pt) : Prop
    extends HighThird X D s t where
  M : FanEnds X D s a u v
  L : FanEnds X D s u a b
  R : FanEnds X D s v a c

lemma HighThird.bare_path (G : HighThird X D s t) :
    ∃ a u v b c, BareThree X D s t a u v b c := by
  obtain ⟨a,ha,h⟩ : ∃ a ∈ hubs X D, 1 < (shell (hubs X D) a D).card := by
    by_contra! h
    have k := bound_between h
    rw [between_self _ G.pos] at k
    have := G.hub_edges
    have := G.connected
    have := G.hubs_eq_three
    omega
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp h
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hv,hav⟩ := mem_shell.mp hv
  obtain ⟨b,L⟩ := G.another_end hu (G.hub_visible ha ((dist_comm _ _).trans hau))
  obtain ⟨c,R⟩ := G.another_end hv (G.hub_visible ha ((dist_comm _ _).trans hav))
  exact ⟨a,u,v,b,c,G,⟨G.toTop,ha,G.hub_visible hu hau,G.hub_visible hv hav,hn⟩,L,R⟩
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma back_level (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b)
    (hza : dist z a = s) : dist z b ≤ t :=
  G.cap_t (last_X hz) (active_sub B.right)
    ((G.rest_limit (last_rest hz) (active_sub B.right)).lt_of_ne
      (G.no_both (last_rest hz) (active_sub B.left) (active_sub B.right) (G.base_pin B) hza))

lemma solo_other (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1)
    (ha : a ∈ active X D) (hza : dist z a = s) (hb : b ∈ active X D) (hn : a ≠ b) :
    dist z b ≤ t :=
  G.cap_t (last_X hz) (active_sub hb)
    ((G.rest_limit (last_rest hz) (active_sub hb)).lt_of_ne fun h => hn
      (card_le_one.mp ho _ (mem_shell.mpr ⟨pin_outer ha,hza⟩) _ (mem_shell.mpr ⟨pin_outer hb,h⟩)))

lemma solo_barrier (hz : z ∈ lastLayer X D s)
    (ho : (shell (outer X D s) z s).card ≤ 1) (B : Base (active X D) a b)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (h : dist z a = s ∨ dist z b = s)
    (H : WideRay e z a x b) (hx : x ∈ X) (hu : u ∈ X)
    (hua : dist u a = D) (hux : dist u x = D) (hzx : dist z x ≤ t) : False := by
  have ha := active_sub B.left
  have hb := active_sub B.right
  have hab := G.base_pin B
  have hub : dist u b = s := by
    apply G.next hu hb (G.cap _ hu _ hb fun h =>
      G.no_triangle hu ha hb hua h hab)
    exact lt_of_not_ge fun k => G.tangent_far H hz ha hb hx hu hab hza hzb hzx hux hua k
  have ht := G.long_tip hu ha hb hx hua hab hub hux H.left.bc
  have hxa := (G.tip_short hu ha ht hua hux).trans G.lt.le
  have hxb := G.cap _ hx _ hb fun h' => (ne_of_length hub G.positive) (tipsD_unique ht hu hb
    ((dist_comm _ _).trans hux) h')
  rcases h with h|h
  · have ht := G.solo_other hz ho B.left h (mem_pin hu ha hua) (ne_of_length hua G.pos).symm
    exact G.dry_down hua hux hub hab hxb hxa h (hzx.trans hzb)
      (G.rest_limit (last_rest hz) hb) (ht.trans hzb)
  exact G.dry_tilt hua hux hub hab hxb h (G.rest_limit (last_rest hz) ha)
    (hzx.trans hza) (G.rest_limit (last_rest hz) hu)

lemma solo_opposite (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1)
    (B : Base (active X D) a b) (hza : dist z a = s) : dist z b < t := by
  by_contra! hh
  have hzb := (G.back_level hz B hza).antisymm hh
  have ha := active_sub B.left
  have hb := active_sub B.right
  obtain ⟨e,he,hs⟩ := dir_of_ne (G.not_turned hz ha hb (G.base_pin B) hza hzb)
  apply G.pins_paired.no_side (e:=e) _ B
  refine ⟨G.held,he,B.left,B.right,B.ne,?_⟩
  intro x hx hax hbx
  refine (G.held.spin_or he B.left B.right hx B.ne hax hbx).resolve_right fun k => ?_
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) (active_sub hx) hs k
  have h := G.lt.le.trans_eq hza.symm
  have H := G.wide G.wide_t_sq ha hb h hh he h₁ h₂ hs
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have hux := (dist_comm _ _).trans hxu
  have hzx := G.solo_other hz ho B.left hza hx hax
  by_cases h' : dist u a = D
  · exact G.solo_barrier hz ho B h hh (.inl hza) H (active_sub hx) (active_sub hu) h' hux hzx
  by_cases h'' : dist u b = D
  · exact G.solo_barrier hz ho B.flip hh h (.inr hza) H.rev (active_sub hx) (active_sub hu) h'' hux hzx
  exact G.wide_block H h hh hzx (G.rest_limit (last_rest hz) (active_sub hu)) hux
    (G.cap _ (active_sub hu) _ ha h') (G.cap _ (active_sub hu) _ hb h'')

end HighThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma HighThird.bare_mixed (G : HighThird X D s t)
    (ho : (shell (outer X D s) z s).card ≤ 1) (hd : dist a b ≠ D)
    (hz : z ∈ lastLayer X D s) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hua : dist u a = D) (hub : dist u b = s)
    (hux : dist u x = D) : False := by
  have hd₁ : D-t ≤ dist z u := by linarith only [hux,hzx,dist_triangle u z x,dist_comm z u]
  have hd₂ : dist z u ≤ t := G.cap_t (last_X hz) hu (hzu.lt_of_ne fun h =>
    (G.solo_opposite hz ho (G.pin_base hu ha hua) h).not_ge hza)
  have hn : z ≠ u := dist_pos.mp ((sub_pos.mpr (G.lt.trans G.gap)).trans_le hd₁)
  have hab : dist a b = s := by
    apply G.next ha hb (G.cap _ ha _ hb hd)
    exact lt_of_not_ge fun h => (G.across_gap hd₁).asymm
        (H.mixed hza hzb hzx G.tpos G.lt G.gap hzu hua hub hux h)
  have hax : s-t ≤ dist a x := by
    by_cases k : dist x b = D
    · linarith only [dist_triangle a x b,dist_triangle x a b,dist_comm a x,hab,k,G.height]
    have hv : b ∈ active X D := by
      by_contra h
      exact G.no_both (mem_rest.mpr ⟨hb,h⟩) hu ha hua ((dist_comm _ _).trans hub)
        ((dist_comm _ _).trans hab)
    have h₁ := G.unequal_partners hu ha hx H.left.bc hua hux (pin_outer hv)
      (ne_of_length hub G.positive) hub.le
    have hc := G.cap_t hx hb ((G.cap _ hx _ hb k).lt_of_ne (fun h =>
      h₁ (by rw [dist_comm b a,dist_comm b x,hab,h])))
    linarith only [dist_triangle a x b,hab,hc]
  have hh := ray_below G.tpos H.left.ac hzx (hzu.trans G.gap.le) hux.ge
  have h₁ := le_of_mul_le_mul_left (hh.trans (ray_above G.tpos hza (hzu.trans G.gap.le) hua.le))
    (mul_pos zero_lt_two G.tpos)
  have h₂ := le_of_mul_le_mul_left (hh.trans (ray_above G.tpos hzb (hzu.trans G.gap.le) (hub.le.trans G.gap.le)))
    (mul_pos zero_lt_two G.tpos)
  have h₃ := along_eq u a b
  rw [hua,hub,hab] at h₃
  have F := H.focus h₁ h₂ hn (by linarith only [h₃,sq_nonneg D])
  have hk := along_eq u b z
  rw [hub,dist_comm u z,dist_comm b z] at hk
  have hl := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hd₂)
  have hm := (sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb
  rcases lt_or_ge (D*t) (s^2) with h|h
  · have hh' := G.cast_bound F hua hub hab hux hax (hzx.trans hza) h
    rw [dist_comm u z] at hh'
    linarith only [hh',hk,hl,hm,mul_le_mul_of_nonneg_right hd₁ (sub_pos.mpr G.lt).le,
      mul_le_mul_of_nonneg_right G.height (add_pos G.positive G.tpos).le]
  have hp := F.farther
  rw [rayProj,rayProj,hua,dist_comm u z,div_lt_div_iff₀ G.pos (dist_pos.mpr hn),
    along_commute u b a] at hp
  apply lt_irrefl (D*(t^2))
  linarith only [hp,congrArg (fun v => dist z u*v) h₃,congrArg (fun v => D*v) hk,
    mul_le_mul_of_nonneg_left hl G.pos.le,mul_le_mul_of_nonneg_left hm G.pos.le,
    mul_le_mul_of_nonneg_left h G.pos.le]

lemma HighThird.bare_partner (G : HighThird X D s t)
    (ho : (shell (outer X D s) z s).card ≤ 1) (hd : dist a b ≠ D) (hz : z ∈ lastLayer X D s) (hx : x ∈ X)
    (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hux : dist u x = D) :
    dist u a = D ∧ dist u b = D := by
  have hn : z ≠ u := by rintro rfl;linarith only [hzx,hux,G.lt,G.gap]
  have h₀ := H.support G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux.ge
    (G.bound _ hu _ ha) (G.bound _ hu _ hb)
  by_cases h : dist u a = D
  · refine ⟨h,?_⟩
    by_contra h'
    have k := G.next hu hb (G.cap _ hu _ hb h') h₀.2
    exact G.bare_mixed ho hd hz H ha hb hx hu hza hzb hzx hzu h k hux
  have k := G.next hu ha (G.cap _ hu _ ha h) h₀.1
  by_cases h' : dist u b = D
  · exact (G.bare_mixed ho (fun k => hd ((dist_comm _ _).trans k)) hz H.rev hb ha hx hu hzb hza hzx hzu h' k hux).elim
  exact (G.middle_bound H hza hzb hzx hzu hux k.le (G.cap _ hu _ hb h')).elim
end

section
lemma dry_offset {d : ℝ} (ht : 0 < t) (hd : t < D) (hr : 0 < r) (hk : r ≤ t)
    (hl : d ≤ D) (hd₀ : 0 ≤ d) (he : (D^2+r^2-t^2)^2=(4*D^2-d^2)*r^2) :
    r ≤ 0.58*D ∧ r^2+t^2 < D^2 := by
  have hD := ht.trans hd
  have h₁ := (sq_le_sq₀ hr.le ht.le).mpr hk
  have h₂ := (sq_lt_sq₀ ht.le hD.le).mpr hd
  have h₃ : 1.73*D*r ≤ D^2+r^2-t^2 := by
    apply le_of_sq_le_sq _ (by linarith only [h₂,sq_nonneg r])
    linarith only [he,mul_le_mul_of_nonneg_right ((sq_le_sq₀ hd₀ hD.le).mpr hl) (sq_nonneg r),
      mul_nonneg (sq_nonneg D) (sq_nonneg r)]
  have h₄ : r ≤ 0.58*D := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [h₃,h₁,sq_nonneg D]
  exact ⟨h₄,by linarith only [h₃,mul_le_mul_of_nonneg_right h₄ hr.le,mul_pos hD hr]⟩

lemma dry_half {d : ℝ} (ht : 0 < t) (hd : t < D) (hr : 0 < r) (hk : r ≤ t)
    (hl : d ≤ t) (hd₀ : 0 ≤ d) (he : (D^2+r^2-t^2)^2=(4*D^2-d^2)*r^2)
    (h₀ : 0.58*D < t) : r ≤ D/2 := by
  have hD := ht.trans hd
  have h₁ := (sq_lt_sq₀ ht.le hD.le).mpr hd
  have h₂ := (dry_offset ht hd hr hk (hl.trans hd.le) hd₀ he).1
  by_contra! h
  have h₃ := mul_pos (sub_pos.mpr h)
    (show 0 < 1.08*D - r by linarith only [h₂,hD])
  have aux {m : ℝ} (hm : m^2*D^2 ≤ 4*D^2-d^2) : m*D*r ≤ D^2+r^2-t^2 := by
    apply le_of_sq_le_sq _ (by linarith only [h₁,sq_nonneg r])
    linarith only [he,mul_le_mul_of_nonneg_right hm (sq_nonneg r)]
  rcases le_or_gt t (0.65*D) with hh|hh
  · have k := aux (show 1.88^2*D^2 ≤ 4*D^2-d^2 by
      linarith only [(sq_le_sq₀ hd₀ (by positivity)).mpr (hl.trans hh),sq_nonneg D])
    linarith only [k,h₃,mul_pos hD (sub_pos.mpr h),
      (sq_lt_sq₀ (by positivity) ht.le).mpr h₀,sq_pos_of_pos hD]
  have k := aux (show 1.73^2*D^2 ≤ 4*D^2-d^2 by
    linarith only [(sq_le_sq₀ hd₀ hD.le).mpr (hl.trans hd.le),sq_nonneg D])
  linarith only [k,h₃,mul_pos hD (sub_pos.mpr h),
    (sq_lt_sq₀ (by positivity) ht.le).mpr hh,sq_pos_of_pos hD]

lemma dry_golden {Q d : ℝ} (ht : 0 < t) (hd : t < D) (h : 0.58*D < t)
    (hr : D-t ≤ r) (hr' : r ≤ D/2) (hQ : Q = s^2-t^2) (hs : 0 < s)
    (hd' : D^2-s^2 ≤ 2*s*d) (hd₀ : 0 < d)
    (hu : D*Q < r*t^2) (hu' : t ≤ 0.62*D → D*Q < r*(t^2-0.4*d^2))
    (hl : r^2*(2*t^2-r^2) ≤ Q*(D^2-t^2)) : False := by
  have ha := sub_pos.mpr hd
  have hb := ha.trans_le hr
  have hD := ht.trans hd
  have h₁ := sub_pos.mpr ((sq_lt_sq₀ ht.le hD.le).mpr hd)
  have h₂ : 2*t^2-r^2-r*(D-t)-(D-t)^2 ≥ 0 := by
    have hh : D-t ≤ 0.42*D := by linarith only [h]
    linarith only [(sq_lt_sq₀ (by positivity) ht.le).mpr h,
      (sq_le_sq₀ hb.le (by positivity)).mpr hr',
      mul_le_mul hr' hh ha.le (by positivity),(sq_le_sq₀ ha.le (by positivity)).mpr hh,sq_nonneg D]
  have h₃ : (D-t)*(2*t^2-(D-t)^2) ≤ r*(2*t^2-r^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr) h₂]
  have h₄ : D*((D-t)*(2*t^2-(D-t)^2)) < t^2*(D^2-t^2) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [mul_le_mul_of_nonneg_left hl hD.le,mul_lt_mul_of_pos_right hu h₁,
      mul_le_mul_of_nonneg_left h₃ (mul_pos hD hb).le]
  have h₅ : t ≤ 0.62*D := by
    by_contra! hh
    have k : D^2 < D*t+t^2 := by
      linarith only [mul_lt_mul_of_pos_left hh hD,(sq_lt_sq₀ (by positivity) ht.le).mpr hh,sq_pos_of_pos hD]
    linarith only [h₄,mul_pos (sq_pos_of_pos ha) (sub_pos.mpr k)]
  have h₆ := (sq_le_sq₀ ht.le (by positivity)).mpr h₅
  have h₇ : s < 0.76*D := by
    apply (sq_lt_sq₀ hs.le (by positivity)).mp
    apply lt_of_mul_lt_mul_left _ hD.le
    rw [hQ] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hr' (sq_nonneg t),
      mul_le_mul_of_nonneg_left h₆ hD.le,pow_pos hD 3]
  have h₈ : 0.27*D < d := by
    by_contra! h'
    linarith only [hd',mul_le_mul h₇.le h' hd₀.le (by positivity),
      (sq_lt_sq₀ hs.le (by positivity)).mpr h₇,sq_pos_of_pos hD]
  have h₉ : D*Q < r*(0.925*t^2) := (hu' h₅).trans_le
    (mul_le_mul_of_nonneg_left (by
      linarith only [h₆,(sq_lt_sq₀ (by positivity) hd₀.le).mpr h₈,sq_nonneg D]) hb.le)
  have h₁₀ : D*((D-t)*(2*t^2-(D-t)^2)) < 0.925*t^2*(D^2-t^2) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [mul_le_mul_of_nonneg_left hl hD.le,mul_lt_mul_of_pos_right h₉ h₁,
      mul_le_mul_of_nonneg_left h₃ (mul_pos hD hb).le]
  have h₁₁ := (sq_lt_sq₀ (by positivity) ht.le).mpr h
  have h₁₂ : -(0.084)*D^2 < t^2+D*t-D^2 := by
    linarith only [h₁₁,mul_lt_mul_of_pos_left h hD,sq_pos_of_pos hD]
  have h₁₃ : 0.084*D^2*(D-t) ≤ 0.075*t^2*(D+t) := by
    linarith only [mul_le_mul_of_nonneg_left (show D-t ≤ 0.42*D by linarith only [h]) (sq_nonneg D),
      mul_le_mul h₁₁.le (show 1.58*D ≤ D+t by linarith only [h]) (by positivity) (sq_nonneg t),
      pow_pos hD 3]
  linarith only [h₁₀,mul_lt_mul_of_pos_left h₁₂ (sq_pos_of_pos ha),
    mul_le_mul_of_nonneg_right h₁₃ ha.le]

lemma dry_short_chord {d Q W : ℝ} (ht : 0 < t) (hd : t < D) (hr : 0 < r)
    (hd' : 0 < d) (hw : 0 < W) (he : W^2=(4*D^2-d^2)*r^2)
    (hh : W*Q ≤ r^2*(2*t^2-d^2)) : D*Q < r*t^2 ∧ (t ≤ 0.62*D → D*Q < r*(t^2-0.4*d^2)) := by
  have hD := ht.trans hd
  have hk : 0 ≤ 2*D*r-W := sub_nonneg.mpr (le_of_sq_le_sq
    (by linarith only [he,mul_nonneg (sq_nonneg d) (sq_nonneg r)]) (by positivity))
  have h₁ : 2*D*r*(2*D*r-W) ≤ d^2*r^2 := by
    linarith only [he,mul_nonneg hk hw.le]
  constructor
  · apply lt_of_mul_lt_mul_left _ hw.le
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)*D by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg D),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
      mul_pos (sub_pos.mpr ((sq_lt_sq₀ ht.le hD.le).mpr hd))
        (mul_pos (sq_pos_of_pos hd') (sq_pos_of_pos hr)),
      mul_pos (sq_pos_of_pos hD) (mul_pos (sq_pos_of_pos hd') (sq_pos_of_pos hr))]
  intro hl
  have h₂ := (sq_le_sq₀ ht.le (by positivity)).mpr hl
  apply lt_of_mul_lt_mul_left _ hw.le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)*D by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg D),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg d) (sq_nonneg r)),
    mul_nonneg hk (show 0 ≤ D*r*d^2 by positivity),
    mul_pos (sq_pos_of_pos hD) (mul_pos (sq_pos_of_pos hd') (sq_pos_of_pos hr))]

lemma dry_triple_upper (ht : 0 < t) (hd : t < D) (hac : a ≠ c) (huz : u ≠ z)
    (hua : dist u a = D) (huc : dist u c = D) (hux : dist u x = D)
    (hza : dist z a = t) (hzc : dist z c = t) (hzx : dist z x = s)
    (hxa : dist x a ≤ t) (hxc : dist x c ≤ t) :
    D*(s^2-t^2) < dist z u*t^2 ∧
    (t ≤ 0.62*D → D*(s^2-t^2) < dist z u*(t^2-0.4*dist a c^2)) := by
  have h := corner_sq hac huz.symm hza hzc hua huc
  obtain ⟨h₁,h₂⟩ := diam_side hac huz hua huc hza hzc
  have ha := coord_dot u z a x
  have hc := coord_dot u z c x
  rw [← h₁,dist_comm u z] at hc
  rw [h₂,dist_comm u z] at ha
  have h₃ := along_eq u z a
  have h₄ := along_eq u z x
  have h₅ := along_eq u a x
  have h₆ := along_eq u c x
  rw [dist_comm u z,hua,hza] at h₃
  rw [dist_comm u z,hux,hzx] at h₄
  rw [hua,hux,dist_comm a x] at h₅
  rw [huc,hux,dist_comm c x] at h₆
  have he : (D^2+dist z u^2-t^2)^2 = (4*D^2-dist a c^2)*dist z u^2 := by linarith only [h]
  refine dry_short_chord ht hd (dist_pos.mpr huz.symm) (dist_pos.mpr hac)
    (by linarith only [(sq_lt_sq₀ ht.le (ht.trans hd).le).mpr hd,sq_nonneg (dist z u)]) he ?_
  linarith only [ha,hc,he,congrArg (fun y => y*(D^2+dist z u^2-s^2)) h₃,
    congrArg (fun y => y*along u z a) h₄,congrArg (fun y => y*dist z u^2) h₅,
    congrArg (fun y => y*dist z u^2) h₆,mul_le_mul_of_nonneg_right (sq_cap hxa) (sq_nonneg (dist z u)),
    mul_le_mul_of_nonneg_right (sq_cap hxc) (sq_nonneg (dist z u))]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace HighThird
variable (G : HighThird X D s t)
include G

set_option maxHeartbeats 650000 in
lemma solo_triple (X₁ : Base (active X D) u x) (hzx : dist z x = s) (hz : z ∈ lastLayer X D s)
    (U : Base (active X D) u a) (V : Base (active X D) u c) (B : Base (active X D) a b)
    (hac : a ≠ c) (hza : dist z a = t) (hzb : dist z b = t)
    (hzc : dist z c = t) (hzu : dist z u ≤ t) : False := by
  have hu := active_sub U.left
  have ha := active_sub B.left
  have hb := active_sub B.right
  have hc := active_sub V.right
  have hn := (active_ne_rest U.left (last_rest hz)).symm
  have hua := G.base_pin U

  have hne : u ≠ b := by
    intro hu'
    have h₁ := along_eq z a b
    rw [hza,hzb,G.base_pin B] at h₁
    have h₂ := corner_sq hac hn hza hzc hua (G.base_pin V)
    rw [hu',hzb] at h₂
    have he := mul_le_mul_of_nonneg_right (sq_cap (G.bound _ ha _ hc)) (sq_nonneg t)
    linarith only [h₂,he,mul_lt_mul_of_pos_right (show D^2 < 3*t^2 by
      linarith only [(sq_lt_sq₀ (by have := G.pos;positivity) G.tpos.le).mpr G.t_floor,sq_pos_of_pos G.pos]) (sq_pos_of_pos G.pos)]
  have hcb : dist c b ≤ s := G.cap _ hc _ hb fun k =>
    G.no_four hu hb ha hc hne
      hac hua (G.base_pin V) (G.base_pin B.flip) ((dist_comm _ _).trans k)
  obtain ⟨he,hf⟩ := diam_side hac hn hza hzc hua (G.base_pin V)
  have hk := coord_dot z u a b
  have hm := coord_dot z u c b
  have hf' : turn z u c = -turn z u a := by linarith only [hf]
  rw [← he,hf'] at hm
  have h₁ := along_eq z u a
  have h₂ := along_eq z u b
  have h₃ := along_eq z a b
  have h₄ := along_eq z c b
  rw [hza,hua] at h₁
  rw [hzb] at h₂
  rw [hza,hzb,G.base_pin B] at h₃
  rw [hzc,hzb] at h₄
  have hr := sq_pos_of_pos (dist_pos.mpr hn)
  have heq : (D^2+dist z u^2-t^2)^2=(4*D^2-dist a c^2)*dist z u^2 := by
    linarith only [corner_sq hac hn hza hzc hua (G.base_pin V)]
  have h₀ := dry_offset G.tpos (G.lt.trans G.gap) (dist_pos.mpr hn) hzu (G.bound _ ha _ hc)
    dist_nonneg heq
  have hy : along z u a < 0 := by linarith only [h₀.2,h₁]
  have hv : along z u a < along z a b + along z c b := by
    linarith only [h₁,h₃,h₄,sq_cap hcb,sq_cap hzu,
      (sq_lt_sq₀ (by have := G.positive;positivity) (by have := G.tpos; positivity)).mpr G.tight_t,
      sq_nonneg t]
  have hl : 2*along z u b < dist z u^2 := lt_of_not_ge fun h => by
    linarith only [hk,hm,mul_nonpos_of_nonpos_of_nonneg hy.le
      (show 0 ≤ along z u b-dist z u^2/2 by linarith only [h]),mul_lt_mul_of_pos_left hv hr]
  have hub := G.next hu hb (G.cap _ hu _ hb
    (fun h => G.no_triangle hu ha hb hua h (G.base_pin B)))
    ((sq_lt_sq₀ G.tpos.le dist_nonneg).mp (by linarith only [h₂,hl]))
  have hux := G.base_pin X₁
  have hxa : a ≠ x := by rintro rfl;exact G.lt.ne (hza.symm.trans hzx)
  have hxt := G.long_tip hu ha hb (active_sub X₁.right) hua (G.base_pin B) hub hux hxa
  have hh := dry_triple_upper G.tpos (G.lt.trans G.gap) hac hn.symm hua (G.base_pin V)
    hux hza hzc hzx (G.tip_short hu ha hxt hua hux)
    (G.tip_short hu hc hxt (G.base_pin V) hux)
  rw [hub] at h₂
  have ht := G.long_tip hu ha hb hc hua (G.base_pin B) hub (G.base_pin V) hac
  have ht' := (dist_comm _ _).trans_le (G.tip_short hu ha ht hua (G.base_pin V))
  have hr' := dry_half G.tpos (G.lt.trans G.gap) (dist_pos.mpr hn) hzu ht' dist_nonneg heq G.t_floor
  have hh' : D^2-s^2 ≤ 2*s*dist a c := by
    have h₅ := along_eq u b a
    have h₆ := along_eq u b c
    have h₇ := coords_dist u b a c
    rw [hub,hua,dist_comm b a,G.base_pin B] at h₅
    rw [hub,G.base_pin V,dist_comm b c] at h₆
    rw [hub] at h₇
    have hh' : along u b c - along u b a ≤ s*dist a c :=
      le_of_sq_le_sq (by linarith only [h₇,sq_nonneg (turn u b a-turn u b c)])
        (mul_nonneg G.positive.le dist_nonneg)
    linarith only [h₅,h₆,hh',sq_cap hcb]
  apply dry_golden G.tpos (G.lt.trans G.gap) G.t_floor
    (by linarith only [dist_triangle u z a,dist_comm u z,hza,hua] : D-t ≤ dist z u)
    hr' rfl G.positive hh' (dist_pos.mpr hac) hh.1 hh.2
  linarith only [hk,hm,mul_le_mul_of_nonneg_left (sq_cap hcb) (sq_nonneg (dist z u)),
    congrArg (fun w => w*along z u a) h₂,
    congrArg (fun w => w*(dist z u^2+t^2-s^2)) h₁,
    congrArg (fun w => w*dist z u^2) h₃,congrArg (fun w => w*dist z u^2) h₄]
end HighThird
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma dry_dirs (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hn : a ≠ b) : turn z a b ≠ 0 :=
  cone_ne hza hzb hn ((sq_lt_sq₀ dist_nonneg (by have := G.tpos; positivity)).mp (by
    linarith only [sq_cap (G.bound _ ha _ hb),(sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos;positivity)).mpr G.t_floor.le,sq_pos_of_pos G.tpos]))

lemma dry_arc (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hab : dist a b = D)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) (hn : a ≠ x)
    (h : Spin e z a b) (he : e^2=1) : Spin e z a x := by
  have hd : D^2 < 3*t^2 := by
    linarith only [(sq_lt_sq₀ (by have := G.pos;positivity) G.tpos.le).mpr G.t_floor,sq_pos_of_pos G.pos]
  have h₁ := along_eq z a b
  have h₂ := along_eq z a x
  have h₃ := along_eq z b x
  have h₄ := coords z a b
  have h₅ := coords z a x
  have h₆ := coord_dot z a b x
  rw [hza,hzb,hab] at h₁
  rw [hza,hzx] at h₂
  rw [hzb,hzx] at h₃
  rw [hza,hzb] at h₄
  rw [hza,hzx] at h₅
  rw [hza] at h₆
  have h₇ : 0 < t^2-along z a x := by linarith only [h₂,sq_pos_of_pos (dist_pos.mpr hn)]
  have h₈ : along z a b ≤ along z b x := by
    linarith only [h₁,h₃,sq_cap (G.bound _ hb _ hx)]
  have h₉ : along z a b ≤ along z a x := by
    linarith only [h₁,h₂,sq_cap (G.bound _ ha _ hx)]
  refine (spin_cases he (G.dry_dirs ha hx hza hzx hn)).resolve_right fun k => ?_
  have h' := mul_pos (show 0 < e*turn z a b from h) (show 0 < e*turn z x a from k)
  rw [mul_mul_mul_comm,← sq,he,one_mul,turn_swap z x a,mul_neg] at h'
  have h₁₀ : along z a b * (t^2-along z a x) ≤ turn z a b*turn z a x := by
    linarith only [h₆,mul_le_mul_of_nonneg_left h₈ (sq_nonneg t)]
  have h₁₁ : along z a b < 0 :=
    neg_of_mul_neg_left (h₁₀.trans_lt (neg_pos.mp h')) h₇.le
  have h₁₂ : -2*(turn z a b*turn z a x) ≤ t^2*(t^2-along z a x) := by
    linarith only [h₁₀,mul_nonneg (show 0 ≤ t^2 + 2*along z a b by linarith only [h₁,hd]) h₇.le]
  have h₁₃ : 3*t^4 < 4*turn z a b^2 := by
    linarith only [h₄,mul_pos (show 0 < t^2 + 2*along z a b by linarith only [h₁,hd])
      (show 0 < t^2 - 2*along z a b by linarith only [h₁₁,sq_nonneg t])]
  have h₁₄ : (t^2-along z a x)^2 ≤ 3*turn z a x^2 := by
    linarith only [h₅,mul_nonneg h₇.le (show 0 ≤ t^2+2*along z a x by linarith only [h₁,h₉,hd])]
  linarith only [mul_lt_mul_of_pos_right h₁₃ (sq_pos_of_pos h₇),
    mul_le_mul_of_nonneg_left h₁₄ (sq_nonneg (turn z a b)),
    (sq_le_sq₀ (by linarith only [h']) (mul_nonneg (sq_nonneg t) h₇.le)).mpr h₁₂]

lemma dry_sector (B : Base (active X D) a b) (hx : x ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hax : a ≠ x) (hbx : b ≠ x) (h : Spin e z a b) (he : e^2=1) :
    WideRay e z a x b :=
  G.wide G.wide_t_sq (active_sub B.left) (active_sub B.right) hza.ge hzb.ge he
    (G.dry_arc (active_sub B.left) (active_sub B.right) hx (G.base_pin B) hza hzb hzx hax h he)
    (spin_neg.mp (G.dry_arc (active_sub B.right) (active_sub B.left) hx
      (G.base_pin B.flip) hzb hza hzx hbx h.rev (sign_neg he))) h

end HighThird
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma between_wall (H : WideRay e z a x b)
    (ht : dist z u ≤ t) (hn : z ≠ u) (ha : dist z a = t)
    (hb : dist z b = t) (hx : dist z x = t)
    (hua : dist u a = D) (hub : s ≤ dist u b) (hux : dist u x ≤ s)
    (hax : dist a x ≤ s) (hbx : dist b x ≤ s) : False := by
  have h₀ := G.tpos
  have hd := dist_pos.mpr hn
  have h₁ := ray_below h₀ H.span.ab ha.le (ht.trans (G.lt.trans G.gap).le) hua.ge
  have h₂ := ray_below h₀ H.span.ac hb.le (ht.trans G.lt.le) hub
  have h₃ := ray_above h₀ hx.ge (ht.trans G.lt.le) hux
  have h₄ := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
  have h₅ := (sq_lt_sq₀ h₀.le G.positive.le).mpr G.lt
  have hl : rayProj z u a < rayProj z u x :=
    lt_of_mul_lt_mul_left (show 2*t*rayProj z u a < 2*t*rayProj z u x by
      linarith only [h₁,h₃,h₄]) (by positivity)
  have hr := le_of_mul_le_mul_left (h₂.trans h₃) (show 0 < 2*t by positivity)
  have hp : 0 < rayProj z u x := by
    by_contra! h
    linarith only [H.balance u,mul_lt_mul_of_pos_left hl (mul_pos H.right (dist_pos.mpr H.span.ab)),
      mul_le_mul_of_nonneg_left hr (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b))),
      mul_le_mul_of_nonpos_right H.weights.le h]
  have K : WideRay e z a u b :=
    ⟨H.sign,spin_positive H.sign H.left (G.close_acute ha.ge hx.ge hax) hp hl.le,
      spin_neg.mp (spin_positive H.rev.sign H.rev.left (G.close_acute hb.ge hx.ge hbx) hp hr),
      H.span,H.angle⟩
  have h := K.balance u
  rw [show rayProj z u u = dist z u by
    rw [rayProj,along_last,sq,mul_div_cancel_right₀ _ hd.ne']] at h
  have ha' : 2*rayProj z u a < dist z u := by
    apply lt_of_mul_lt_mul_left _ h₀.le
    linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left ht hd.le]
  have hb' : 2*rayProj z u b < dist z u := by
    apply lt_of_mul_lt_mul_left _ h₀.le
    linarith only [h₂,h₅,mul_le_mul_of_nonneg_left ht hd.le]
  linarith only [h,mul_le_mul_of_nonneg_right K.limit hd.le,
    mul_lt_mul_of_pos_left ha' (mul_pos K.right (dist_pos.mpr K.span.ab)),
    mul_lt_mul_of_pos_left hb' (mul_pos K.left (dist_pos.mpr K.span.ac))]

lemma wall_end (hz : z ∈ unused X D s) (B : Base (active X D) a b)
    (hza : dist z a = t) (hzb : dist z b = t)
    (H : WideRay e z a x b) (hx : x ∈ active X D) (hu : u ∈ active X D)
    (hux : dist u x = D) (hua : dist u a = D) : dist u b = s := by
  have ha := active_sub B.left
  have hb := active_sub B.right
  apply G.next (active_sub hu) hb (G.cap _ (active_sub hu) _ hb
    (fun h => G.no_triangle (active_sub hu) ha hb hua h (G.base_pin B)))
  exact lt_of_not_ge fun h => G.tangent_far H (unused_last hz) ha hb (active_sub hx)
    (active_sub hu) (G.base_pin B) hza.ge hzb.ge (G.unused_le hz (active_sub hx)) hux hua h

lemma wall_choice (hz : z ∈ unused X D s) (B : Base (active X D) a b)
    (hza : dist z a = t) (hzb : dist z b = t)
    (H : WideRay e z a x b) (hx : x ∈ active X D) (hu : u ∈ active X D)
    (hux : dist u x = D) :
    (dist u a = D ∧ dist u b = s) ∨ (dist u b = D ∧ dist u a = s) := by
  by_cases h : dist u a = D
  · exact .inl ⟨h,G.wall_end hz B hza hzb H hx hu hux h⟩
  by_cases k : dist u b = D
  · exact .inr ⟨k,G.wall_end hz B.flip hzb hza H.rev hx hu hux k⟩
  exact (G.wide_block H hza.ge hzb.ge (G.unused_le hz (active_sub hx))
    (G.rest_limit (last_rest (unused_last hz)) (active_sub hu)) hux
    (G.cap _ (active_sub hu) _ (active_sub B.left) h)
    (G.cap _ (active_sub hu) _ (active_sub B.right) k)).elim

lemma unused_edge (hz : z ∈ unused X D s) (B : Base (active X D) a b)
    (hza : dist z a = t) (hzb : dist z b = t)
    (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : False := by
  have ha := active_sub B.left
  have hb := active_sub B.right
  obtain ⟨e,he,hs⟩ := dir_of_ne (G.dry_dirs ha hb hza hzb B.ne)
  have H := G.dry_sector B (last_X hx) hza hzb hzx (outer_ne_last (pin_outer B.left) hx)
    (outer_ne_last (pin_outer B.right) hx) hs he
  have hax := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) ha)
  have hbx := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) hb)
  apply G.pins_paired.no_side (e:=e) _ B
  refine ⟨G.held,he,B.left,B.right,B.ne,?_⟩
  intro y hy hay hby
  refine (G.held.spin_or he B.left B.right hy B.ne hay hby).resolve_right fun k => ?_
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right)
    (last_X (unused_last hz)) (active_sub hy) hs k
  obtain ⟨u,hu,hyu⟩ := active_support hy
  have ht := G.unused_le hz (active_sub hu)
  have hn := (active_ne_rest hu (last_rest (unused_last hz))).symm
  have hux := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub hu))
  rcases G.wall_choice hz B hza hzb (G.wide G.wide_t_sq ha hb hza.ge hzb.ge he h₁ h₂ hs)
    hy hu ((dist_comm _ _).trans hyu) with ⟨h,h'⟩|⟨h,h'⟩
  · exact G.between_wall H ht hn hza hzb hzx h h'.ge hux hax hbx
  exact G.between_wall H.rev ht hn hzb hza hzx h h'.ge hux hbx hax

end HighThird
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma short_triad (H : WideRay e z a x b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hab : dist a b = D) (hax : dist a x = t) :
    dist a b^2+dist x b^2 < 4*t^2 := by
  have h₁ := along_eq z a b
  have h₂ := along_eq z a x
  have h₃ := along_eq z x b
  have h₄ := coords z a b
  have h₅ := coords z a x
  have h₆ := coord_dot z a x b
  rw [hza,hzb,hab] at h₁
  rw [hza,hzx,hax] at h₂
  rw [hzx,hzb] at h₃
  have he : along z a x = t^2/2 := by linarith only [h₂]
  rw [hza,hzb] at h₄
  rw [hza,hzx,he] at h₅
  rw [hza,he] at h₆
  have hp := mul_pos (show 0 < e*turn z a x from H.left) (show 0 < e*turn z a b from H.span)
  rw [mul_mul_mul_comm,← sq,H.sign,one_mul] at hp
  have h : 0 < along z a b + along z x b := by
    apply pos_of_mul_pos_left _ (sq_nonneg t)
    by_contra! hv
    have ha : 2*(turn z a x*turn z a b) ≤ -3*t^2*along z a b := by linarith only [h₆,hv]
    have hn : along z a b < 0 := by
      apply neg_of_mul_neg_left _ (sq_nonneg t)
      linarith only [ha,hp]
    have ht : 0 < 2*along z a b+t^2 := by
      linarith only [h₁,(sq_lt_sq₀ (by have := G.pos;positivity) G.tpos.le).mpr G.t_floor,
        sq_pos_of_pos G.pos]
    have hh := (sq_le_sq₀ (by linarith only [hp]) (by linarith only [ha,hp])).mpr ha
    linarith only [hh,congrArg (fun w => w*turn z a b^2) h₅,congrArg (fun w => w*t^4) h₄,
      mul_pos (mul_pos ht (show 0 < t^2-2*along z a b by linarith only [hn,sq_nonneg t]))
        (pow_pos G.tpos 4)]
  rw [hab]
  linarith only [h,h₁,h₃]

lemma corner_miss (hz : z ∈ unused X D s) (hy : y ∈ lastLayer X D s)
    (ha : a ∈ active X D) (hb : b ∈ active X D) (hx : x ∈ active X D)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hya : dist y a = s) (hyx : dist y x = s)
    (h : dist a b^2 + dist x b^2 < 4*t^2) : False := by
  have hyb : dist y b ≤ t := by
    apply G.cap_t (last_X hy) (active_sub hb)
    refine (G.rest_limit (last_rest hy) (active_sub hb)).lt_of_ne fun h' => ?_
    have k : ({a,b,x} : Finset Pt) ⊆ shell (active X D) y s :=
      insert_subset (mem_shell.mpr ⟨ha,hya⟩) (insert_subset (mem_shell.mpr ⟨hb,h'⟩)
        (singleton_subset_iff.mpr (mem_shell.mpr ⟨hx,hyx⟩)))
    have kk := (card_le_card k).trans (G.rest_two (last_rest hy))
    simp [hab,hax,hbx] at kk
  have hzy : z ≠ y := by rintro rfl;exact G.lt.ne (hza.symm.trans hya)
  have hr := sq_pos_of_pos (dist_pos.mpr hzy)
  have h₀ := G.unused_le hz (last_X hy)
  obtain ⟨he,hf⟩ := diam_side hax hzy hza hzx hya hyx
  have h₁ := coord_dot z y a b
  have h₂ := coord_dot z y x b
  rw [he,hf] at h₁
  have h₃ := along_eq z y x
  have h₄ := along_eq z y b
  have h₅ := along_eq z a b
  have h₆ := along_eq z x b
  rw [hzx,hyx] at h₃
  rw [hzb] at h₄
  rw [hza,hzb] at h₅
  rw [hzx,hzb] at h₆
  have hk : along z y x < 0 := by
    by_contra! hn
    have h' := corner_sq hax hzy hza hzx hya hyx
    have h'' : dist a x^2 < 3*t^2 := by
      linarith only [sq_cap (G.bound _ (active_sub ha) _ (active_sub hx)),
        (sq_lt_sq₀ (by have := G.pos;positivity) G.tpos.le).mpr G.t_floor,sq_pos_of_pos G.pos]
    have hl : (dist z y^2+t^2-s^2)^2 ≤ (dist z y^2)^2 := by
      apply (sq_le_sq₀ (by linarith only [h₃,hn]) hr.le).mpr
      linarith only [(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt]
    linarith only [h',hl,mul_lt_mul_of_pos_right h'' hr,
      mul_le_mul_of_nonneg_left (sq_cap h₀) hr.le]
  have hl : 0 < along z a b+along z x b := by linarith only [h,h₅,h₆]
  have hm : 0 ≤ along z y b := by linarith only [h₄,sq_cap hyb,hr]
  linarith only [h₁,h₂,mul_nonpos_of_nonpos_of_nonneg hk.le hm,mul_pos hr hl]

lemma unused_miss (hz : z ∈ unused X D s) (hy : y ∈ lastLayer X D s)
    (B : Base (active X D) a b) (hx : x ∈ active X D)
    (H : WideRay e z a x b) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = t) (hax : dist a x ≤ t)
    (hya : dist y a = s) (hyx : dist y x = s) : False := by
  have hyn : y ≠ z := by rintro rfl;exact G.lt.ne (hza.symm.trans hya)
  have hl : dist y z < D-t := by
    rcases lt_or_ge (dist y z) (D-s) with h|h
    · linarith only [G.lt,h]
    exact (G.chord_height (active_sub B.left) (active_sub hx) H.left.bc hyn hya hyx hza hzx h
      (G.last_diam hy (unused_last hz))).1
  have he := hax.antisymm (G.short_observers (last_X hy) (last_X (unused_last hz)) hl
    H.left.bc hza hzx hya hyx)
  exact G.corner_miss hz hy B.left B.right hx B.ne H.left.bc H.right.bc.symm hza hzb hzx hya hyx
    (G.short_triad H hza hzb hzx (G.base_pin B) he)

end HighThird
end

section
namespace BareThree
variable (F : BareThree X D s t a u v b c)
include F

lemma flip : BareThree X D s t a v u c b := ⟨F.toHighThird,F.M.rev,F.R,F.L⟩

lemma hub_set : hubs X D = {a,u,v} :=
  F.bare_set F.M.vu F.L.vu F.R.vu F.M.U.ne F.M.V.ne F.M.ne

lemma vb_ne : v ≠ b := by
  rintro rfl
  exact F.gap.not_ge (F.L.uc.symm.trans_le F.M.ac)

lemma hb : b ∈ tipsD X D :=
  mem_sdiff.mpr ⟨F.L.V.right,by
    simp [F.hub_set,F.L.ne.symm,F.L.V.ne.symm,F.vb_ne.symm]⟩

lemma bc_ne : b ≠ c := by
  rintro rfl
  exact F.M.ne (tipsD_unique F.hb F.L.xu F.R.xu ((dist_comm _ _).trans F.L.uc)
    ((dist_comm _ _).trans F.R.uc))

lemma vb_le : dist v b ≤ s :=
  F.cap _ F.R.xu _ F.L.xc (fun h => F.M.ne (tipsD_unique F.hb F.L.xu F.R.xu
    ((dist_comm _ _).trans F.L.uc) ((dist_comm _ _).trans h)))

lemma bc_le : dist b c ≤ s :=
  F.cap _ F.L.xc _ F.R.xc (fun h => (mem_sdiff.mp F.hb).2
    (hub_of F.L.xc F.L.xu F.R.xc F.flip.vb_ne ((dist_comm _ _).trans F.L.uc) h))

lemma ab_t : dist a b ≤ t :=
  (dist_comm _ _).trans_le (F.tip_short F.L.xu F.M.xu F.hb F.L.ua F.L.uc)

lemma pin_set : spine X D = {a,u,v,b,c} := by
  have sub : ({a,u,v,b,c} : Finset Pt) ⊆ spine X D :=
    insert_subset (F.hubs_spine F.M.vu) (insert_subset (F.hubs_spine F.L.vu)
      (insert_subset (F.hubs_spine F.R.vu) (insert_subset (F.visible_spine F.L.xu F.L.hc)
        (singleton_subset_iff.mpr (F.visible_spine F.R.xu F.R.hc)))))
  refine (eq_of_subset_of_card_le sub ?_).symm
  simp [F.bare_five,F.M.U.ne,F.M.V.ne,F.M.ne,F.L.ne,F.R.ne,F.L.V.ne,F.R.V.ne,F.vb_ne,
    F.flip.vb_ne,F.bc_ne]

lemma left_dir : (u,b) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨F.L.vu,F.L.hc⟩,F.hb⟩

lemma ends : terminalDirs X D = {(u,b),(v,c)} := by
  have := F.terminal_count
  have := F.connected
  refine (eq_of_subset_of_card_le (insert_subset F.left_dir
    (singleton_subset_iff.mpr F.flip.left_dir)) ?_).symm
  rw [card_pair (by simp [F.M.ne])]
  omega

lemma jump : ∃ e p q, Jump (outer X D s) e u p b q := by
  obtain ⟨e,S⟩ : ∃ e, Seam (outer X D s) e u b := by
    rcases F.to_seam (by norm_num : (1:ℝ)^2=1) F.left_dir with h|h <;>
      exact ⟨_,mem_seams.mp h⟩
  obtain ⟨p,L⟩ := F.outer_paired.advance S.sign S.left
  exact ⟨e,p,S.next_jump F.outer_paired L⟩

lemma pins_facing (J : Jump (outer X D s) e u p b q) : p = c ∧ q = v := by
  have S := (F.seam_outer F.L.U.left).mp J.seam
  have hp := J.edge.right
  rw [F.bare_outer] at hp
  rcases F.hub_or hp J.finish.toBase F.bare_isolated with k|k
  · have h := F.on_seam J.rev.seam k
    rw [F.ends] at h
    simp [J.edge.ne.symm] at h
    have h₁ := S.last F.L.U F.L.ne
    have h₂ := S.toBase.cross F.M.V S.sign h₁ F.M.ne F.vb_ne.symm
    exact (J.front.skew (h.1.symm ▸ h₂)).elim
  have h := F.on_seam J.rev.swap.seam k
  rw [F.ends] at h
  simp [J.across.ac.symm] at h
  exact ⟨h.2,h.1⟩

lemma skip : ∃ e, Jump (outer X D s) e u c b v := by
  obtain ⟨e,p,q,J⟩ := F.jump
  obtain ⟨rfl,rfl⟩ := F.pins_facing J
  exact ⟨e,J⟩

lemma pin_trap (h : dist v b = s) (k : dist u c = s) : PairedGap D s u v b c :=
  ⟨F.positive,F.gap,F.M.ne,F.L.uc,F.R.uc,k,h,F.M.ac,F.bc_le⟩

lemma pin_cross (h : dist u v = s) (k : dist b c = s) : PairedGap D s u c b v :=
  ⟨F.positive,F.gap,F.flip.vb_ne,F.L.uc,(dist_comm _ _).trans F.R.uc,h,
    (dist_comm _ _).trans k,F.flip.vb_le,(dist_comm _ _).trans_le F.vb_le⟩

end BareThree
end

section
namespace BareThree
variable (F : BareThree X D s t a u v b c)
include F

lemma no_full (h : dist u v = s) (k : dist b c = s) (hv : dist v b = s) (hu : dist u c = s) :
    False := by
  have he := (F.pin_trap hv hu).product
  rw [h,k] at he
  linarith only [he,F.strong_ratio]

lemma pins_budget : distMult (spine X D) s ≤ 3 := by
  have ha : a ∉ ({u,v,b,c} : Finset Pt) := by simp [F.M.U.ne,F.M.V.ne,F.L.ne,F.R.ne]
  have hu : u ∉ ({v,b,c} : Finset Pt) := by simp [F.M.ne,F.L.V.ne,F.flip.vb_ne]
  have hv : v ∉ ({b,c} : Finset Pt) := by simp [F.vb_ne,F.R.V.ne]
  have hb : b ∉ ({c} : Finset Pt) := by simp [F.bc_ne]
  have hc : distMult ({c} : Finset Pt) s = 0 := by
    apply empty_mult F.positive
    simp [F.positive.ne]
  have h₁ := (F.ab_t.trans_lt F.lt).ne
  have h₂ := (F.flip.ab_t.trans_lt F.lt).ne
  rw [F.pin_set,mult_insert_sum ha F.positive,mult_insert_sum hu F.positive,
    mult_insert_sum hv F.positive,mult_insert_sum hb F.positive,hc]
  simp only [sum_insert hu,sum_insert hv,sum_insert hb,sum_singleton,F.M.ua,F.M.uc,F.L.uc,F.R.uc,
    if_neg F.gap.ne.symm,if_neg h₁,if_neg h₂]
  split_ifs <;> first | decide | exact (F.no_full (by assumption) (by assumption)
    (by assumption) (by assumption)).elim

end BareThree

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma bare_lower (he : e^2=1) : (active X D).card + (unused X D s).card + 1 ≤
    distMult (active X D) s + (fixedHubs X D s).card + (openCorners X D s e).card := by
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => G.rest_two (rim_sub (single_sub hz)))
  have hl := point_sum X D s
  have hk := G.split_outer
  rw [G.bare_inner,card_empty] at hl
  have h₀ : betweenCount (active X D) (∅ : Finset Pt) s = 0 := by
    rw [between_comm]
    simp [betweenCount]
  rw [G.bare_inner,h₀,empty_mult G.positive G.dry] at hk
  have := G.cornersY_count he
  have := G.many
  omega

lemma bare_vv : distMult (active X D) s + 2 ≤ (active X D).card := by
  obtain ⟨a,u,v,b,c,F⟩ := G.bare_path
  by_cases k : (active X D).card ≤ 5
  · have he := eq_of_subset_of_card_le (spine_sub (X:=X) (D:=D)) (k.trans_eq G.bare_five.symm)
    rw [← he,G.bare_five]
    have := F.pins_budget
    omega
  have he : (1:ℝ)^2 = 1 := by norm_num
  have := G.hub_edges
  have := G.bare_isolated
  have := G.connected
  have := G.hubs_eq_three
  have := G.vv_limit he
  have := G.open_count he
  omega

lemma corner_floor (he : e^2=1) :
    (unused X D s).card + 3 ≤ (fixedHubs X D s).card + (openCorners X D s e).card := by
  have := G.bare_vv
  have := G.bare_lower he
  omega

end HighThird
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma wall_three (hz : z ∈ unused X D s) (B : Base (active X D) a b)
    (hx : x ∈ active X D) (hu : u ∈ active X D) (H : WideRay e z a x b)
    (hua : dist u a = D) (hub : dist u b = s) (hux : dist u x = D)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) : False := by
  have ha := active_sub B.left
  have hb := active_sub B.right
  have h := G.at_long (active_sub hu) ha hb hua (G.base_pin B) hub
  have hu' : u ∈ hubs X D := by simp [h]
  have ha' : a ∈ hubs X D := by simp [h]
  have hb' : b ∈ hubs X D := by simp [h]
  have hau := (dist_comm _ _).trans hua
  have hv : x ∈ visible X u D := mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub hx,hux⟩,z,
    last_X (unused_last hz),(active_ne_rest hu (last_rest (unused_last hz))).symm,
    fun _ hy => (G.unused_le hz (shell_sub hy)).trans_eq hzx.symm⟩
  obtain ⟨c,R⟩ := G.another_end hb' (G.hub_visible ha' (G.base_pin B.flip))
  have F : BareThree X D s t a u b x c :=
    ⟨G,⟨G.toTop,ha',G.hub_visible hu' hau,G.hub_visible hb' (G.base_pin B),ne_of_length hub G.positive⟩,
      ⟨G.toTop,hu',G.hub_visible ha' hua,hv,H.left.bc⟩,R⟩
  obtain ⟨f,J⟩ := F.skip
  have hm : u ∉ fixedHubs X D s := by
    intro hh
    obtain ⟨_,d,i,y,K⟩ := mem_filter.mp hh
    exact G.unused_miss hz (single_last K.yz) B hx H hza hzb hzx F.ab_t
      (K.end_s F.L.ha) (K.end_s hv)
  have hn : (x,b) ∉ openCorners X D s f := by
    intro hh
    obtain ⟨_,y,hy,K⟩ := mem_filter.mp hh
    apply G.corner_miss hz (single_last hy) hx B.left B.right H.left.bc.symm H.right.bc
      B.ne hzx hza hzb K.za K.zb
    rw [G.base_pin B.flip]
    linarith only [sq_cap ((dist_comm _ _).trans_le F.ab_t),
      (sq_lt_sq₀ (by have := G.pos;positivity) G.tpos.le).mpr G.t_floor,sq_pos_of_pos G.pos]
  have hl := card_lt_card (show fixedHubs X D s ⊂ hubs X D from
    ⟨fixed_sub,fun hh => hm (hh hu')⟩)
  have hl' := card_lt_card (show openCorners X D s f ⊂ openSteps X D s f from
    ⟨openCorners_sub,fun hh => hn (hh (J.swap.mem hx B.right))⟩)
  have hp := card_pos.mpr (show (unused X D s).Nonempty from ⟨z,hz⟩)
  have := G.hubs_eq_three
  have := G.connected
  have := G.open_count J.edge.sign
  have := G.corner_floor J.edge.sign
  omega

lemma unused_three (hz : z ∈ unused X D s) (B : Base (active X D) a b)
    (hx : x ∈ active X D) (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hax : a ≠ x) (hbx : b ≠ x) : False := by
  obtain ⟨e,he,h⟩ := dir_of_ne (G.dry_dirs (active_sub B.left) (active_sub B.right) hza hzb B.ne)
  have H := G.dry_sector B (active_sub hx) hza hzb hzx hax hbx h he
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have hux := (dist_comm _ _).trans hxu
  rcases G.wall_choice hz B hza hzb H hx hu hux with ⟨h,k⟩|⟨h,k⟩
  · exact G.wall_three hz B hx hu H h k hux hza hzb hzx
  exact G.wall_three hz B.flip hx hu H.rev h k hux hzb hza hzx

end HighThird
end
end

end
end Erdos132.First
