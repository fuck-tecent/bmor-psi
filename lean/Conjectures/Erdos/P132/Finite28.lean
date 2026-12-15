import Mathlib
import Conjectures.Erdos.P132.Finite27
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
open Real

section
lemma low_toward (hd : 0 < D) (_hs : 0 < s) (h : s < D)
    (hab : dist a b = D) (haz : dist a z = s) (hbw : dist b w = r) (hr : r ≤ D)
    (ht : turn a b z*turn a b w ≤ 0) : s+r-D ≤ dist z w := by
  have ha := along_upper a b z
  have hb := along_upper b a w
  rw [hab,haz] at ha
  rw [dist_comm b a,hab,hbw] at hb
  have h₁ := coord_dot a b z w
  have h₂ := along_eq a z w
  have h₃ := along_eq b a w
  have h₄ := backward_coords a b w
  rw [hab] at h₁ h₄
  rw [haz] at h₂
  rw [dist_comm b a,hab,hbw] at h₃
  have hh : (s+r-D)^2 ≤ dist z w^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [congrArg (fun u => D^2*u) h₂,congrArg (fun u => D^2*u) h₃,h₁,ht,
      congrArg (fun u => along a b z*u) h₄,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hr)) (sub_nonneg.mpr ha),
      mul_nonneg (mul_pos hd (sub_pos.mpr h)).le (sub_nonneg.mpr hb)]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by rwa [sq_abs]))

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma minimum (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b) : D-s < dist a b := by
  obtain ⟨l,M⟩ := G.minimal
  exact (G.min_gt M).trans_le (M.le ha hb hn)

lemma same_side (hab : dist a b = D) (haz : dist a z = s)
    (hbw : s ≤ dist b w) (hm : dist b w ≤ D) (hzw : dist z w ≤ t) :
    0 < turn a b z*turn a b w := by
  by_contra! h
  have := low_toward G.pos G.positive G.gap hab haz rfl hm h
  linarith only [this,G.low,hbw,hzw]

lemma nonzero (B : Base (active X D) a b) (hz : z ∈ rest X D) (haz : dist a z = s) :
    turn a b z ≠ 0 := by
  intro h
  have h₁ := coords a b z
  have h₂ := along_eq a b z
  rw [G.base_pin B,haz,h] at h₁
  rw [G.base_pin B,haz] at h₂
  have h₃ := G.rest_limit hz (active_sub B.right)
  rw [dist_comm z b] at h₃
  have h₄ := (sq_le_sq₀ dist_nonneg G.positive.le).mpr h₃
  have ht : along a b z = D*s := by
    apply (sq_eq_sq₀ (by linarith only [h₂,h₄,sq_nonneg D]) (mul_pos G.pos G.positive).le).mp
    rw [mul_pow]
    simpa [zero_pow] using h₁
  have h₅ := G.minimum (active_sub B.right) (rest_sub hz) (active_ne_rest B.right hz)
  rw [ht] at h₂
  nlinarith only [h₂,(sq_lt_sq₀ (sub_nonneg.mpr G.gap.le) dist_nonneg).mpr h₅]

lemma tip_at (he : e^2=1) (B : Base (active X D) a b)
    (hz : z ∈ rest X D) (haz : dist a z = s) (h : Spin e a b z) :
    Tip (active X D) e b a := by
  refine ⟨B.flip,he,?_⟩
  intro x F hn
  have hx := G.base_pin F
  have ht : dist z x ≤ t := by
    by_contra! hu
    exact G.no_corner ⟨G.toTop,active_sub B.right,active_sub B.left,active_sub F.right,
      hn.symm,G.base_pin B.flip,hx,hz,(dist_comm ..).trans haz,
      G.next (rest_sub hz) (active_sub F.right) (G.rest_limit hz (active_sub F.right)) hu⟩
  have ho := G.same_side (G.base_pin B) haz (by rw [hx];exact G.gap.le)
    hx.le ht
  rw [mul_comm] at ho
  exact (h.transport he ho).rot

end LowThird
end

section
structure TightLow (X : Finset Pt) (D s t : ℝ) : Prop extends LowThird X D s t where
  tight : isolatedD X D ≤ (unused X D s).card + 1

namespace TightLow
variable (G : TightLow X D s t)
include G

lemma sharp (he : e^2=1) :
    extrasD X D = 0 ∧ missVV X D s e = 0 ∧ missVR X D s e = 0 := by
  have := G.isolation he
  have := G.tight
  omega

lemma pin_size : (active X D).card = 2*components X D + (hubs X D).card := by
  have := (G.sharp (e:=1) (by norm_num)).1
  unfold extrasD at this
  have := G.hub_bound
  omega

lemma full : spine X D = active X D := by
  apply eq_of_subset_of_card_le spine_sub
  rw [G.spine_size,G.pin_size,Nat.add_comm]

lemma degree (ha : a ∈ X) : (shell X a D).card ≤ 2 := by
  have := G.spine_two ha
  rwa [G.full,shell_active ha] at this

lemma clear (he : e^2=1) : insideSteps X D s e = ∅ ∧
    2*(openCorners X D s e).card = (openSteps X D s e).card := by
  have h := G.refined_s he
  rw [G.no_fixed,card_empty] at h
  have := G.tight
  have := G.many
  have := G.corner_limit e
  rw [← card_eq_zero]
  omega

lemma vv (he : e^2=1) :
    distMult (hubs X D) D + (openSteps X D s e).card ≤ distMult (active X D) s := by
  have := (G.sharp he).2.1
  exact Nat.sub_eq_zero_iff_le.mp this

lemma all_open (he : e^2=1) :
    openSteps X D s e ⊆ markedSteps (outer X D s) e s (active X D) (active X D) := by
  apply (eq_of_subset_of_card_le markedSteps_sub _).symm.subset
  change (openSteps X D s e).card ≤ _
  have := G.vv he
  have := G.vv_count he
  have := G.cross_bound e (active X D)
  omega

lemma all_border (he : e^2=1) :
    borderSteps X D s e ⊆ markedSteps (outer X D s) e s (active X D) (innerEnds X D s) := by
  apply (eq_of_subset_of_card_le markedSteps_sub _).symm.subset
  change (borderSteps X D s e).card ≤ _
  have k := (card_le_card (G.vr_cover he)).trans (card_union_le _ _)
  rw [links_card] at k
  have h : (crosses X D s (-e) (innerEnds X D s)).card ≤ (borderSteps X D s e).card := by
    rw [G.border_rev he]
    exact (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  have := G.cross_bound e (innerEnds X D s)
  have hu := (G.sharp he).2.2
  unfold missVR at hu
  omega

lemma marked (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D) :
    dist b p = s := by
  have h : ∃ x y, Jump (outer X D s) e a p x y ∧ dist x p = s := by
    rcases mem_union.mp J.edge.right with hp|hp
    · exact (mem_filter.mp (G.all_open J.edge.sign (J.mem ha hp))).2
    · exact (mem_filter.mp (G.all_border J.edge.sign (J.mem ha hp))).2
  obtain ⟨x,y,K,h⟩ := h
  rw [(J.unique K).1]
  exact h

end TightLow
end

section
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma fan_count : (links (hubs X D) (hubs X D) D).card ≤ (fanLinks X D s).card := by
  have he : (1:ℝ)^2 = 1 := by norm_num
  have h := (card_le_card (G.vv_cover he)).trans (card_union_le _ _)
  rw [links_twice _ G.positive] at h
  rw [links_twice _ G.pos]
  have := card_union_le (crosses X D s 1 (active X D)) (crosses X D s (-1) (active X D))
  have := G.cross_equal 1
  have := G.vv he
  have hu : (crosses X D s 1 (active X D)).card ≤ (openSteps X D s 1).card :=
    (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  omega

lemma fan_exists (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    ∃ x y, FanEdge X D s a b x y := by
  by_contra h
  have h₁ : (a,b) ∈ links (hubs X D) (hubs X D) D := mem_links.mpr ⟨ha,hb,hab⟩
  apply (not_le_of_gt (card_erase_lt_of_mem h₁)) (G.fan_count.trans _)
  apply relation_bound (fun m n => FanEdge X D s n.1 n.2 m.1 m.2)
  · intro m hm
    obtain ⟨u,v,F⟩ := (mem_filter.mp hm).2
    refine ⟨(u,v),mem_erase.mpr ⟨?_,mem_links.mpr ⟨F.hub,F.swap.hub,F.ab⟩⟩,F⟩
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact h ⟨_,_,F⟩
  intro m _ n _ z _ F H
  exact Prod.ext (F.unique G.toTop H).1 (F.unique G.toTop H).2

end TightLow
end

section
def solos (X : Finset Pt) (D s : ℝ) := singleEnd X D s \ cornersY X D s

lemma solo_last : solos X D s ⊆ lastLayer X D s := sdiff_subset.trans single_last

lemma solo_X : solos X D s ⊆ X := solo_last.trans last_X

lemma solo_simple : solos X D s ⊆ simpleRim X D s := by
  intro z hz
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  refine mem_filter.mpr ⟨single_sub h,?_⟩
  have hu : shell X z s ⊆ shell (active X D) z s := by
    intro a ha
    obtain ⟨ha,hza⟩ := mem_shell.mp ha
    exact mem_shell.mpr ⟨last_pin (solo_last hz) ha hza,hza⟩
  exact (card_le_card hu).trans (Nat.le_of_not_gt fun hn => h' (mem_heavy.mpr ⟨h,hn⟩))

lemma solo_owner (hz : z ∈ solos X D s) : ∃ a ∈ active X D, dist a z = s := by
  obtain ⟨a,ha,h⟩ := simple_owner (solo_simple hz)
  exact ⟨a,last_pin (solo_last hz) ha h,(dist_comm ..).trans h⟩

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma solo_le (hz : z ∈ solos X D s) (ha : a ∈ X) (haz : dist a z = s)
    (hp : p ∈ X) (hn : a ≠ p) : dist z p ≤ t := by
  by_contra! h
  exact hn (simple_unique (solo_simple hz) ha hp ((dist_comm ..).trans haz)
    (G.next (solo_X hz) hp (G.rest_limit (last_rest (solo_last hz)) hp) h))

lemma jump_hit (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D)
    (hz : z ∈ rest X D) (haz : dist a z = s) (h : Spin e a b z) (hbp : dist b p = s) :
    dist z p = s := by
  have hp := outer_X J.edge.right
  apply G.next (rest_sub hz) hp (G.rest_limit hz hp)
  exact G.low.trans_le (toward_lower G.pos G.positive G.gap (G.outer_D ha J.start.toBase)
    haz hbp (h.opposed J.front J.edge.sign).le)

end LowThird
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma solo_side (B : Tip (active X D) e a b) (hz : z ∈ solos X D s)
    (haz : dist a z = s) : Spin e a z b := by
  have hr := last_rest (solo_last hz)
  rcases spin_cases B.sign (G.nonzero B.toBase hr haz) with h|h
  · have S : Seam (outer X D s) e a b :=
      (G.seam_outer B.left).mpr ⟨B,G.tip_at B.sign B.toBase hr haz h⟩
    obtain ⟨p,L⟩ := G.outer_paired.advance B.sign S.left
    obtain ⟨q,J⟩ := S.next_jump G.outer_paired L
    exact (G.lt.not_ge ((G.jump_hit J B.left hr haz h (G.marked J B.left)) ▸
      G.solo_le hz (active_sub B.left) haz (outer_X L.right) L.ne)).elim
  · exact h

lemma solo_hub (ha : a ∈ active X D) (hz : z ∈ solos X D s)
    (haz : dist a z = s) : a ∈ hubs X D := by
  by_contra hn
  have hu : a ∈ tipsD X D := mem_sdiff.mpr ⟨ha,hn⟩
  obtain ⟨b,B⟩ := G.pins_paired.pair ha
  have h := G.solo_side (G.tipD_both hu B (e:=1) (by norm_num)) hz haz
  exact h.skew (spin_neg.mp (G.solo_side (G.tipD_both hu B (e:= -1) (by norm_num)) hz haz))

lemma interior (L : FanEnds X D s a b c) (hz : z ∈ solos X D s) (haz : dist a z = s)
    (h : Spin e a b c) (he : e^2 = 1) : Spin e a b z ∧ Spin e a z c :=
  ⟨spin_neg.mp (G.solo_side (L.orient h he).1 hz haz),G.solo_side (L.orient h he).2 hz haz⟩

end TightLow
end

section
lemma spin_bound (hb : Spin e a p b) (hz : Spin e a p z) (k : Spin e a b z)
    (h : 0 ≤ along a p b) :
    dist a b * along a p z ≤ dist a z * along a p b :=
  le_of_not_gt fun hh => k.skew (spin_closer hz hb h hh)

lemma wide_spoke (hab : dist a b = D) (hac : dist a c = D) (hbd : dist b d = D)
    (hbc : dist b c < D) (had : dist a d < D)
    (h : Spin e a b c) (k : Spin e a b d) : Spin e a c d := by
  refine spin_closer h k (inside_along (hbd.trans_le hab.symm.le)) ?_
  have h₁ := along_eq a b d
  have h₂ := along_eq a b c
  rw [hab,hbd] at h₁
  rw [hab,hac] at h₂
  rw [hac]
  have hd := (dist_pos.mpr h.ab).trans_eq hab
  have h₃ := mul_lt_mul_of_pos_left had hd
  have h₄ := (sq_lt_sq₀ dist_nonneg hd.le).mpr hbc
  linarith only [congrArg (fun u => D*u) h₁,
    congrArg (fun u => dist a d*u) h₂,mul_lt_mul_of_pos_left
      (show D * dist a d < 2*D^2 - dist b c^2 by linarith only [h₃,h₄])
      (dist_pos.mpr k.ac)]

lemma scale_spoke (hd : 0 < D) (hs : s < D)
    (hac : dist a c = D) (haz : dist a z = s) (hcd : dist c d = s)
    (had : D-s < dist a d)
    (h : Spin e a z c) (k : Spin e a c d) (u : Spin e a z d) :
    2*s-D ≤ dist z d := by
  have hn : 0 ≤ along a d c := by
    rw [along_commute]
    exact inside_along (by rw [hcd,hac];exact hs.le)
  have h₀ := spin_bound k.rev u.rev h.rev hn
  rw [hac,haz] at h₀
  have h₁ := along_eq a d z
  have h₂ := along_eq a d c
  rw [haz,dist_comm d z] at h₁
  rw [hac,dist_comm d c,hcd] at h₂
  have hu : (2*s-D)^2 ≤ dist z d^2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,h₀,
      mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr
        ((sq_le_sq₀ (sub_nonneg.mpr hs.le) dist_nonneg).mpr had.le))]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by rwa [sq_abs]))
end

section
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma all_visible (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) :
    b ∈ visible X a D := by
  rw [← G.spine_neighbors ha,G.full,shell_active ha]
  exact mem_shell.mpr ⟨hb,hab⟩

lemma fan_solo (L : FanEnds X D s a b c) (hz : z ∈ solos X D s) (haz : dist a z = s)
    (h : Spin e a b c) (he : e^2 = 1) : b ∉ hubs X D := by
  intro hb
  obtain ⟨x,d,F⟩ := G.fan_exists L.vu hb L.ua
  obtain rfl : x = c := (L.cases (G.all_visible F.ha F.hx F.ax)).resolve_left F.xb
  obtain ⟨k,u⟩ := G.interior L hz haz h he
  have H := G.tip_at he L.U (last_rest (solo_last hz)) haz k
  have hd := (H.last (G.pin_base F.hb F.hy F.by') F.ya).rot.rot
  have hf : ShortFan X D t := fun _ _ _ => G.two_fan_short G.two_components
  have htd := G.lt.trans G.gap
  have had := hf F.hb F.ha F.hy (G.base_pin L.U.flip) F.by'
  have hcd := wide_spoke F.ab F.ax F.by'
    ((hf F.ha F.hb F.hx F.ab F.ax).trans_lt htd) (had.trans_lt htd) h hd
  have hzd := G.outer_trans (pin_outer L.U.left) (solo_X hz) F.hx F.hy u hcd
  have h₁ := scale_spoke G.pos G.gap F.ax haz F.xy (G.minimum F.ha F.hy F.ya.symm) u hcd hzd
  exact G.low.not_ge (h₁.trans (G.solo_le hz F.ha haz F.hy F.ya.symm))

lemma solo_centre (ha : a ∈ active X D) (hz : z ∈ solos X D s) (haz : dist a z = s) :
    a ∈ hubs X D \ active (hubs X D) D := by
  have hu := G.solo_hub ha hz haz
  refine mem_sdiff.mpr ⟨hu,?_⟩
  intro h
  obtain ⟨_,b,hb,hab⟩ := mem_active.mp h
  obtain ⟨c,L⟩ := G.another_end hu (G.hub_visible hb hab)
  rcases L.U.held.spin_or (e:=1) (by norm_num) ha L.U.right L.V.right
      L.U.ne L.V.ne L.ne with k|k
  · exact G.fan_solo L hz haz k (by norm_num) hb
  · exact G.fan_solo L hz haz k.rev (by norm_num) hb

lemma few_hubs (hj : components X D = 2) (hm : (solos X D s).Nonempty) :
    (hubs X D).card ≤ 1 := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨a,ha,haz⟩ := solo_owner hz
  have h := G.solo_centre ha hz haz
  have h₁ : (active (hubs X D) D).card < (hubs X D).card :=
    card_lt_card ⟨active_sub,fun hs => (mem_sdiff.mp h).2 (hs (mem_sdiff.mp h).1)⟩
  have := G.hub_edges
  have := G.isolation (e:=1) (by norm_num)
  by_contra! he
  have := G.active_hubs.2 (by omega)
  omega

end TightLow
end

section
lemma shrink_spoke (hd : 0 < D) (hs : 0 < s) (hg : s < D) (ht : 0 < t)
    (hm : D*(D-s) < t^2)
    (hab : dist a b = D) (hac : dist a c = D) (haz : dist a z = s) (hbc : dist b c ≤ t)
    (h : Spin e a b z) (k : Spin e a z c) (u : Spin e a b c)
    (hz : dist b z ≤ s) : dist b z < t := by
  have hn : 0 ≤ along a b z := inside_along (hz.trans (hg.le.trans_eq hab.symm))
  have h₀ := spin_bound h u k hn
  rw [haz,hac] at h₀
  have h₁ := along_eq a b z
  have h₂ := along_eq a b c
  rw [hab,haz] at h₁
  rw [hab,hac] at h₂
  apply (sq_lt_sq₀ dist_nonneg ht.le).mp
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,h₀,
    mul_lt_mul_of_pos_left hm (sub_pos.mpr hg),
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg ht.le).mpr hbc) hs.le]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma solo_half (ha : a ∈ active X D) (hz : z ∈ solos X D s) (haz : dist a z = s) :
    D ≤ 2*t := by
  obtain ⟨b,B⟩ := G.pins_paired.pair ha
  obtain ⟨x,y,F⟩ := G.disjoint_base G.two_components B
  have hx := G.solo_le hz F.ha haz F.hc F.ac
  rw [dist_comm z x] at hx
  linarith only [dist_triangle x z y,F.cd,hx,G.solo_le hz F.ha haz F.hd F.ad]

lemma shrink_range (hh : D ≤ 2*t) : D*(D-s) < t^2 := by
  have h : D-s < D/4 := by linarith only [hh,G.low]
  linarith only [mul_lt_mul_of_pos_left h G.pos,
    (sq_le_sq₀ G.pos.le (by linarith only [G.tpos] : 0 ≤ 2*t)).mpr hh]

end LowThird

namespace TightLow
variable (G : TightLow X D s t)
include G

lemma solo_shrink (L : FanEnds X D s a b c) (hz : z ∈ solos X D s) (haz : dist a z = s)
    (h : Spin e a b c) (he : e^2 = 1) : dist b z < t := by
  obtain ⟨h₁,h₂⟩ := G.interior L hz haz h he
  exact shrink_spoke G.pos G.positive G.gap G.tpos
    (G.shrink_range (G.solo_half L.U.left hz haz)) L.ua L.uc haz
    (G.two_fan_short G.two_components L.xu L.xa L.xc L.ua L.uc) h₁ h₂ h
    ((dist_comm ..).trans_le (G.rest_limit (last_rest (solo_last hz)) L.xa))

end TightLow
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace TightLow
variable (G : TightLow X D s t)
include G

lemma solo_max (hu : (hubs X D).card ≤ 1) (ha : a ∈ hubs X D) :
    (solos X D s).card ≤ (lower X D s t).card := by
  have H (z : Pt) (hz : z ∈ solos X D s) : dist a z = s := by
    obtain ⟨x,hx,hxz⟩ := solo_owner hz
    rwa [card_le_one.mp hu _ (G.solo_hub hx hz hxz) _ ha] at hxz
  have he : (1:ℝ)^2 = 1 := by norm_num
  obtain ⟨b,c,A,B,L⟩ := G.fan_ends ha he
  have h := B.last L.U L.ne
  apply card_le_card_of_injOn (dist b)
  · intro z hz
    have hl := G.solo_shrink L hz (H z hz) h he
    exact mem_erase.mpr ⟨hl.ne,mem_smaller.mpr ⟨(hl.trans G.lt).ne,((hl.trans G.lt).trans G.gap).ne,
      realize L.xa (solo_X hz) (active_ne_rest L.U.right (last_rest (solo_last hz)))⟩⟩
  intro z hz w hw hh
  apply eq_of_radii_on_side L.U.ne ((H z hz).trans (H w hw).symm) hh
  have h₁ : 0 < (1:ℝ)*turn a b z := (G.interior L hz (H z hz) h he).1
  have h₂ : 0 < (1:ℝ)*turn a b w := (G.interior L hw (H w hw) h he).1
  rw [one_mul] at h₁ h₂
  exact (mul_pos h₁ h₂).le

end TightLow
end

section
lemma Dry.empty_inner (h : Dry X D s) : innerEnds X D s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha,b,hb,hab⟩ := mem_active.mp ha
  exact h a ha b hb hab

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma few_corners : (cornersY X D s).card ≤ components X D := by
  have he : (1:ℝ)^2 = 1 := by norm_num
  have h := G.cornersY_count he
  rw [G.no_fixed,card_empty] at h
  have := G.corner_limit 1
  have := G.open_count he
  omega

lemma solo_budget : X.card ≤ (active X D).card + (innerEnds X D s).card +
    components X D + (solos X D s).card + (unused X D s).card := by
  have h : cornersY X D s ⊆ singleEnd X D s := heavy_sub
  have hu : (solos X D s).card + (cornersY X D s).card = (singleEnd X D s).card :=
    card_sdiff_add_card_eq_card h
  have := G.few_corners
  have := point_sum X D s
  omega

lemma two_hub (hj : components X D = 2) (hr : Dry X D s) : (hubs X D).Nonempty := by
  by_contra! hh
  exact G.four_wet (by rw [G.bare_size hh,hj]) hr

lemma two_isolate (hj : components X D = 2) (hh : (hubs X D).Nonempty) :
    isolatedD X D = 1 ∧ (unused X D s).card = 0 ∧ TightLow X D s t := by
  have := G.isolated_lt hh
  have := G.isolation (e:=1) (by norm_num)
  exact ⟨by omega,by omega,G,by omega⟩

lemma dry_two (hj : components X D = 2) (hr : Dry X D s) : 3 ≤ (hubs X D).card := by
  have hh := G.two_hub hj hr
  obtain ⟨_,hu,F⟩ := G.two_isolate hj hh
  have hb := G.solo_budget
  rw [hr.empty_inner,card_empty,F.pin_size,hj,hu] at hb
  have := G.toBad.nine
  by_contra! hn
  have hm : (solos X D s).Nonempty := card_pos.mp (by omega)
  have hl := F.few_hubs hj hm
  obtain ⟨a,ha⟩ := hh
  have := F.solo_max hl ha
  have := G.low_card
  have := G.component_edges
  have := G.hub_bound
  have := G.strict_palette (by omega)
  omega

lemma mixed (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X) (hab : dist a b = D)
    (haz : dist a z = s) : dist b z ≤ t := by
  by_cases h : 3 ≤ components X D
  · exact Broad.mixed ⟨G.toThird,h⟩ ha hb hz hab haz
  by_cases hr : Dry X D s
  · have := G.two_components
    have hj : components X D = 2 := by omega
    have hh := G.dry_two hj hr
    have := (G.two_isolate hj (G.two_hub hj hr)).1
    by_cases hu : 4 ≤ (hubs X D).card
    · exact G.spine_mixed (by rw [G.spine_size];omega) ha hb hz hab haz
    · exact G.six_mixed hj (by omega) (by omega) ha hb hz hab haz
  · exact G.wet_mixed hr ha hb hz hab haz

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma pair_short (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X) (hab : dist a b = D) :
    dist a u ≤ t ∨ dist b u ≤ t := by
  by_cases h : dist a u = D
  · exact .inr (G.two_fan_short G.two_components ha hb hu hab h)
  by_cases k : dist a u ≤ t
  · exact .inl k
  exact .inr (G.mixed ha hb hu hab (G.next ha hu (G.cap _ ha _ hu h) (not_le.mp k)))

lemma length :
    D^2 ≤ s^2+t^2 := by
  obtain ⟨a,b,c,d,F⟩ := G.loose
  have hl := four_le a b c d
  rw [F.ab,F.cd] at hl
  rcases G.pair_short F.ha F.hb F.hc F.ab with h₁|h₁ <;>
    rcases G.pair_short F.ha F.hb F.hd F.ab with h₂|h₂ <;>
      linarith only [hl,sq_cap h₁,sq_cap h₂,sq_cap F.ac_le,sq_cap F.bc_le,
        sq_cap F.ad_le,sq_cap F.bd_le]

lemma support_long (H : MidRay e z a x b) (hz : z ∈ lastLayer X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ outer X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) :
    ∃ u ∈ outer X D s, t < dist a u ∧ t < dist b u := by
  obtain ⟨u,hu,_,h⟩ := G.outer_support hx
  have hc (y : Pt) (hy : y ∈ X) : dist u y ≤ dist x u :=
    (dist_comm ..).trans_le (h _ hy)
  obtain ⟨ha',hb'⟩ := H.support G.tpos hza hzb hzx (outer_ne_last hu hz).symm
    (h _ (last_X hz)) (dist_comm ..).le (hc _ ha) (hc _ hb)
  exact ⟨u,hu,ha'.trans_eq (dist_comm ..),hb'.trans_eq (dist_comm ..)⟩

lemma across_long (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (he : e^2=1) (h : Spin e a b z)
    (hx : x ∈ outer X D s) (k : Spin e a x b) : dist z x = s := by
  apply G.next (last_X hz) (outer_X hx) (G.rest_limit (last_rest hz) (outer_X hx))
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz)
    (outer_X hx) h.rot.rot k
  have ha : 0 ≤ along z a b := by
    have hm := along_eq z a b
    rw [G.base_pin B,hza] at hm
    linarith only [G.length,hm,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]
  have H : MidRay e z a x b := ⟨he,h₁,h₂,h.rot.rot,ha⟩
  obtain ⟨u,hu,ku,kv⟩ := G.support_long H hz (active_sub B.left) (active_sub B.right) hx
    (G.lt.le.trans_eq hza.symm) hzb hn
  exact (G.pair_short (active_sub B.left) (active_sub B.right) (outer_X hu) (G.base_pin B)).elim
    ku.not_ge kv.not_ge

end LowThird
end

section
lemma spin_compare (hb : Spin e a p b) (hz : Spin e a p z) (he : e^2=1)
    (hl : dist a b * along a p z < dist a z * along a p b) :
    Spin e a b z := by
  by_cases ho : 0 ≤ along a p z
  · exact spin_closer hb hz ho hl
  have h₁ := lt_of_not_ge ho
  by_cases hu : 0 ≤ along a p b
  · unfold Spin
    apply pos_of_mul_pos_right _ (sq_nonneg (dist a p))
    linarith only [congrArg (fun y => e*y) (coord_cross a p b z),
      mul_nonneg hu (le_of_lt hz),mul_neg_of_pos_of_neg hb h₁]
  have hh : 0 < turn a p b * turn a b z := by
    have h₂ := coord_dot a b p z
    rw [turn_swap a b p,along_commute a b p] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right (along_upper a b z)
      (neg_nonneg.mpr (lt_of_not_ge hu).le),mul_lt_mul_of_pos_left hl (dist_pos.mpr hb.ac)]
  exact pos_of_mul_pos_right (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact hh)
    (show 0 ≤ e*turn a p b from le_of_lt hb)

lemma spin_radius (hb : Spin e a p b) (hz : Spin e a p z) (he : e^2=1)
    (ha : dist a b = dist a z) (hp : dist p b < dist p z) : Spin e a b z := by
  apply spin_compare hb hz he
  have h := along_eq a p b
  rw [ha] at h ⊢
  apply mul_lt_mul_of_pos_left _ (dist_pos.mpr hz.ac)
  linarith only [h,along_eq a p z,(sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hp]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma marked_short (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D)
    (hz : z ∈ lastLayer X D s) (haz : dist a z = s) (h : Spin e a b z)
    (hbp : dist b p = s) (haq : dist a q = s) : dist z b < t := by
  have hzp := G.jump_hit J ha (last_rest hz) haz h hbp
  have hp := last_pin hz (outer_X J.edge.right) hzp
  have hpq := G.outer_D hp J.finish.toBase
  have hpz := G.outer_trans J.edge.left (outer_X J.edge.right) (outer_X J.start.right)
    (last_X hz) J.front h
  have hzq := spin_radius hpz J.back J.edge.sign (haz.trans haq.symm)
    (by rw [dist_comm p z,hzp,hpq];exact G.gap)
  have h₁ := ray_order (sign_neg J.edge.sign) hzq.rev h.rev J.across.rev (haz.trans haq.symm)
  rw [dist_comm q b] at h₁
  exact h₁.trans_le (G.mixed (active_sub ha) (outer_X J.start.right) (outer_X J.other.right)
    (G.outer_D ha J.start.toBase) haq)

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma dry_of_far (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (he : e^2=1) (h : Spin e a b z) :
    Dry X D s := by
  intro x hx v hv hxv
  have hr := mem_pin hx hv hxv
  obtain ⟨y,F⟩ := G.outer_paired.pair (inner_outer (s:=s) hr)
  have hy := (G.inner_mate hr F).1
  have H := (G.base_outer B.left).mpr B
  have aux (p : Pt) (hp : p ∈ innerEnds X D s) (k : Spin e a p b) : False :=
    active_inner_out (last_pin hz (inner_X hp) (G.across_long B hz hza hzb he h (inner_outer hp) k)) hp
  rcases H.held.spin_or he H.left H.right F.left H.ne (active_ne_inner B.left hr)
      (active_ne_inner B.right hr) with k|k
  · exact aux _ hy (spin_neg.mp (H.cross F (sign_neg he) k.rev (active_ne_inner B.left hy)
      (active_ne_inner B.right hy)))
  exact aux _ hr k

lemma two_of_far (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (he : e^2=1) (h : Spin e a b z) :
    components X D = 2 := by
  have hj := G.two_components
  by_contra hn
  have hj' : 3 ≤ components X D := by omega
  obtain ⟨p,q,P,k,_,_⟩ := G.far_strip hj' B a he
  obtain ⟨u,v,U,w,_,hn⟩ := G.far_strip hj' B p he
  have ha : a ∈ shell (active X D) z s := mem_shell.mpr ⟨B.left,hza⟩
  have hp : p ∈ shell (active X D) z s :=
    mem_shell.mpr ⟨P.left,G.across_long B hz hza hzb he h (pin_outer P.left) k⟩
  have hu : u ∈ shell (active X D) z s :=
    mem_shell.mpr ⟨U.left,G.across_long B hz hza hzb he h (pin_outer U.left) w⟩
  have hh := card_erase_add_one ha
  have := G.rest_two (last_rest hz)
  exact hn (.inl (card_le_one.mp (show ((shell (active X D) z s).erase a).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨k.ab.symm,hp⟩) _ (mem_erase.mpr ⟨w.ab.symm,hu⟩)))

lemma marked_all (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D)
    (hz : z ∈ lastLayer X D s) (haz : dist a z = s) (h : Spin e a b z)
    (B : Base (active X D) a c) (k : Spin e a c z)
    (hbp : dist b p = s) (haq : dist a q = s) : dist z c < t := by
  have hzp := G.jump_hit J ha (last_rest hz) haz h hbp
  have hp := last_pin hz (outer_X J.edge.right) hzp
  have hpq := G.outer_D hp J.finish.toBase
  have hpz := G.outer_trans J.edge.left (outer_X J.edge.right) (outer_X J.start.right)
    (last_X hz) J.front h
  have hzq := spin_radius hpz J.back J.edge.sign (haz.trans haq.symm)
    (by rw [dist_comm p z,hzp,hpq];exact G.gap)
  have hcq := G.outer_trans J.edge.left (active_sub B.right) (last_X hz) (outer_X J.other.right) k hzq
  have h₁ := ray_order (sign_neg J.edge.sign) hzq.rev k.rev hcq.rev (haz.trans haq.symm)
  rw [dist_comm q c] at h₁
  exact h₁.trans_le (G.mixed (active_sub ha) (active_sub B.right) (outer_X J.other.right)
    (G.base_pin B) haq)

lemma facing_short (B : Base (active X D) a b) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (he : e^2=1) (h : Spin e a b z) : dist z b < t := by
  by_contra! hzb
  have hr := G.dry_of_far B hz hza hzb he h
  have hj := G.two_of_far B hz hza hzb he h
  have F := (G.two_isolate hj (G.two_hub hj hr)).2.2
  have haz := (dist_comm a z).trans hza
  obtain ⟨c,K⟩ := G.pins_paired.tip he B.left
  rcases spin_cases he (G.nonzero K.toBase (last_rest hz) haz) with k|k
  · have S : Seam (outer X D s) e a c :=
      (G.seam_outer B.left).mpr ⟨K,G.tip_at he K.toBase (last_rest hz) haz k⟩
    obtain ⟨p,L⟩ := G.outer_paired.advance he S.left
    obtain ⟨q,J⟩ := S.next_jump G.outer_paired L
    exact hzb.not_gt (G.marked_all J B.left hz haz k B h (F.marked J B.left)
      (F.marked J.swap K.right))
  have hm : D*(D-s) < t^2 := by
    linarith only [G.length,mul_pos G.positive (sub_pos.mpr G.gap)]
  rw [dist_comm z b] at hzb
  exact hzb.not_gt (shrink_spoke G.pos G.positive G.gap G.tpos hm (G.base_pin B)
    (G.base_pin K.toBase) haz (G.two_fan_short G.two_components (active_sub B.left)
      (active_sub B.right) (active_sub K.right) (G.base_pin B) (G.base_pin K.toBase)) h k
    (G.outer_trans (pin_outer B.left) (active_sub B.right) (last_X hz) (active_sub K.right) h k)
    ((dist_comm ..).trans_le (G.rest_limit (last_rest hz) (active_sub B.right))))

lemma opposite : OppositeShort X D s t := by
  intro z a b hz B hza
  rcases spin_cases (e:=1) (by norm_num) (G.nonzero B (last_rest hz) ((dist_comm ..).trans hza))
      with h|h
  · exact G.facing_short B hz hza (by norm_num) h
  exact G.facing_short B hz hza (by norm_num) h.rev

end LowThird
end

section
lemma low_convex {A B K : ℝ} (hw : 0 < s) (hl : A ≤ r) (hh : r ≤ B)
    (ha : s*(A^2+K) < l*A) (hb : s*(B^2+K) < l*B) : s*(r^2+K) < l*r := by
  by_cases h : s*(A+B) ≤ l
  · have hu : s*(A+r) ≤ l := by linarith only [h,mul_le_mul_of_nonneg_left hh hw.le]
    linarith only [ha,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl)]
  have hu : l ≤ s*(r+B) := by linarith only [h,mul_le_mul_of_nonneg_left hl hw.le]
  linarith only [hb,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hh)]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma turn_bound : D^2-s^2 < t*s := by
  linarith only [G.length,mul_lt_mul_of_pos_left G.lt G.tpos]

lemma axis_start : 2*((D-t)^2+(D^2-s^2)) < (3*D+s-2*t)*(D-t) := by
  linarith only [mul_lt_mul_of_pos_left G.low (add_pos G.pos G.positive)]

lemma axis_end : s*(t^2+(D^2-s^2)) < D^2*t := by
  linarith only [mul_lt_mul_of_pos_left G.turn_bound (sub_pos.mpr G.lt)]

lemma wide_s (hr : D-t ≤ r) (hr' : r ≤ t) :
    s*(r^2+(D^2-s^2)) < (D^2+s^2-t^2)*r := by
  apply low_convex G.positive hr hr'
  · have h : s*(3*D+s-2*t) ≤ 2*(D^2+s^2-t^2) := by
      linarith only [mul_pos (sub_pos.mpr G.gap) (sub_pos.mpr G.gap),
        mul_pos G.pos (sub_pos.mpr G.gap),mul_pos G.tpos (sub_pos.mpr G.lt)]
    linarith only [mul_lt_mul_of_pos_left G.axis_start G.positive,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (G.lt.trans G.gap).le)]
  linarith only [G.axis_end,mul_lt_mul_of_pos_left ((sq_lt_sq₀ G.tpos.le G.positive.le).mpr
    G.lt) G.tpos]

lemma wide_D (hr : D-t ≤ r) (hr' : r ≤ t) :
    D*(r^2+(D^2-s^2)) < (2*D^2-t^2)*r := by
  apply low_convex G.pos hr hr'
  · have h : D*(3*D+s-2*t) ≤ 2*(2*D^2-t^2) := by
      linarith only [mul_pos G.pos (sub_pos.mpr G.gap),mul_pos G.tpos
        (sub_pos.mpr (G.lt.trans G.gap))]
    linarith only [mul_lt_mul_of_pos_left G.axis_start G.pos,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (G.lt.trans G.gap).le)]
  have h : D^3 < s*(2*D^2-t^2) := by
    have ht : D^2 < s^2+D*s := by
      linarith only [G.strong_ratio,mul_lt_mul_of_pos_right G.gap G.positive]
    linarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr G.gap),
      mul_lt_mul_of_pos_left ((sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt) G.positive]
  apply lt_of_mul_lt_mul_left _ G.positive.le
  linarith only [mul_lt_mul_of_pos_left G.axis_end G.pos,mul_lt_mul_of_pos_left h G.tpos]

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma far_proj (hua : dist u a = D) (hub : dist u b = D ∨ dist u b = s)
    (hza : dist z a = s) (hab : dist a b ≤ t) (hr : D-t ≤ dist u z) (hr' : dist u z ≤ t) :
    dist u b * along u a z < dist u z * along u a b := by
  have h₁ := along_eq u a z
  have h₂ := along_eq u a b
  rw [hua,dist_comm a z,hza] at h₁
  rw [hua] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (sq_cap hab) (dist_nonneg (x:=u) (y:=z))
  rcases hub with h|h
  · rw [h] at h₂ ⊢
    linarith only [G.wide_D hr hr',h₃,congrArg (fun w => D*w) h₁,
      congrArg (fun w => dist u z*w) h₂]
  rw [h] at h₂ ⊢
  linarith only [G.wide_s hr hr',h₃,congrArg (fun w => s*w) h₁,
    congrArg (fun w => dist u z*w) h₂]

lemma no_middle (H : MidRay e z a x b) (hz : z ∈ lastLayer X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) : False := by
  obtain ⟨u,hu,hxu,k⟩ := G.outer_support hx
  have ux := outer_X hu
  have hn := (outer_ne_last hu hz).symm
  have hux := (dist_comm x u).le
  have hzu := k _ (last_X hz)
  have h₀ := ray_below G.tpos H.left.ac hzx hzu hux
  have hc (y : Pt) (hy : y ∈ X) : dist u y ≤ dist x u :=
    (dist_comm ..).trans_le (k _ hy)
  have h₁ := le_of_mul_le_mul_left (h₀.trans (ray_above G.tpos (G.lt.le.trans_eq hza.symm)
    hzu (hc a ha))) (mul_pos zero_lt_two G.tpos)
  have h₂ := le_of_mul_le_mul_left (h₀.trans (ray_above G.tpos hzb hzu (hc b hb)))
    (mul_pos zero_lt_two G.tpos)
  have hua : dist u a = D := by
    by_contra h
    exact H.lower h₁ h₂ (ray_pos hn ((G.cap _ ux _ ha h).trans_eq hza.symm))
  have hub : dist u b = D ∨ dist u b = s :=
    or_iff_not_imp_left.mpr fun h => G.next ux hb (G.cap _ ux _ hb h)
      (lt_of_not_ge fun h => H.rev.lower h₂ h₁ (ray_pos hn (h.trans hzb)))
  have hab : dist a b ≤ t := hub.elim (fun h =>
    G.two_fan_short G.two_components ux ha hb hua h) (fun h => G.mixed ux ha hb hua h)
  have hux' : D ≤ dist x u := hua.symm.trans_le (hc _ ha)
  have hr : D-t ≤ dist u z := by
    linarith only [hux',hzx,dist_triangle x z u,dist_comm z x,dist_comm z u]
  have hr' := (dist_comm u z).trans_le (G.opposite hz (G.pin_base ux ha hua).flip hza).le
  have hu' : 0 ≤ along u a b := inside_along
    (hab.trans ((G.lt.trans G.gap).le.trans_eq hua.symm))
  have h := (H.focus h₁ h₂ hn hu').rev.farther
  have hp : 0 < dist u b := hub.elim (fun g => G.pos.trans_eq g.symm) (fun g => G.positive.trans_eq g.symm)
  rw [rayProj,rayProj,div_lt_div_iff₀ hp (dist_pos.mpr hn.symm)] at h
  linarith only [h,G.far_proj hua hub hza hab hr hr']

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma hit_single (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hza : dist z a = s) :
    z ∈ singleEnd X D s :=
  (last_cases hz).resolve_right fun h => G.lt.not_ge (hza.symm.trans_le (G.unused_le h ha))

lemma join_jump (Z : JoinS X D s e z a p) (hz : z ∈ lastLayer X D s) :
    ∃ b q, Jump (outer X D s) e a p b q := by
  have h := G.hit_single hz Z.ha Z.za
  have hu : z ∉ fixedY X D s := by
    intro hw
    obtain ⟨u,v,w,F⟩ := (mem_filter.mp hw).2
    exact G.no_corner F
  exact (mem_jumps.mp (openCorners_sub (Z.open_corner h hu))).2.2

lemma middle_s (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b)
    (he : e^2 = 1) (h : Spin e z a x) (k : Spin e z x b) (j : Spin e z a b) :
    dist z x = s := by
  have hu : 0 ≤ along z a b := by
    have hh := along_eq z a b
    rw [hza] at hh
    linarith only [hh,sq_cap (G.bound _ ha _ hb),G.length,
      (sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]
  apply G.next (last_X hz) (outer_X hx) (G.rest_limit (last_rest hz) (outer_X hx))
  exact lt_of_not_ge (G.no_middle ⟨he,h,k,j,hu⟩ hz ha hb hx hza hzb)

lemma skipped (hz : z ∈ lastLayer X D s) (ha : a ∈ active X D) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b)
    (he : e^2 = 1) (h : Spin e z a b) (hx : x ∈ outer X D s) (k : Spin e a x b) :
    JoinS X D s e z a x ∧ Spin e z x b := by
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer ha) hb (last_X hz) (outer_X hx) h k
  have hzx := G.middle_s hz (active_sub ha) (outer_X hb) hx hza hzb he h₁ h₂ h
  exact ⟨⟨G.toTop,last_rest hz,ha,last_pin hz (outer_X hx) hzx,hza,hzx,he,h₁⟩,h₂⟩

lemma hit_step (hz : z ∈ lastLayer X D s) (ha : a ∈ active X D) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : t ≤ dist z b)
    (he : e^2 = 1) (h : Spin e z a b) :
    (∃ x, JoinS X D s e z a x ∧ Spin e z x b) ∨ Step (outer X D s) e a b := by
  by_cases k : ∃ x ∈ outer X D s, Spin e a x b
  · obtain ⟨x,hx,k⟩ := k
    exact .inl ⟨x,G.skipped hz ha hb hza hzb he h hx k⟩
  exact .inr ⟨G.outer_held,he,pin_outer ha,hb,h.bc,fun x hx hax hbx =>
    (G.outer_held.spin_or he (pin_outer ha) hb hx h.bc hax hbx).resolve_right
      (fun h => k ⟨x,hx,h⟩)⟩

lemma hit_unique (Z : JoinS X D s e z a b) (hx : x ∈ active X D) (hzx : dist z x = s)
    (hn : x ≠ b) : x = a := by
  have h : b ∈ shell (active X D) z s := mem_shell.mpr ⟨Z.vb,Z.zb⟩
  have hu : ((shell (active X D) z s).erase b).card ≤ 1 := by
    have := G.rest_two Z.hz
    have := card_erase_add_one h
    omega
  exact card_le_one.mp hu _ (mem_erase.mpr ⟨hn,mem_shell.mpr ⟨hx,hzx⟩⟩)
    _ (mem_erase.mpr ⟨Z.ne,mem_shell.mpr ⟨Z.va,Z.za⟩⟩)

end LowThird
end

section
structure LowTap (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends LowThird X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  edge : Step (outer X D s) e a b
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b

lemma LowThird.tap (G : LowThird X D s t)
    (hz : z ∈ singleEnd X D s) (hb : b ∈ outer X D s) (hzb : dist z b = t) :
    ∃ e a, LowTap X D s t e z a b := by
  obtain ⟨a,ha,hza⟩ := G.single_contact hz
  have va := centers_sub ha
  have ax := active_sub va
  have h : dist a b ≤ s := G.cap _ ax _ (outer_X hb)
    fun hd => (G.opposite (single_last hz) (G.pin_base ax (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,k⟩ := dir_of_ne (G.outer_insert (single_last hz) ax hza hb h hn)
  rcases G.hit_step (single_last hz) va hb hza hzb.ge he k with ⟨x,Z,w⟩|L
  · rcases G.hit_step (single_last hz) Z.vb hb Z.zb hzb.ge he w with ⟨p,P,u⟩|L
    · have hp := G.hit_unique Z P.vb P.zb P.ne.symm
      subst p
      exact (Z.front.skew P.front).elim
    exact ⟨e,x,G,single_last hz,Z.vb,L,Z.zb,hzb,w⟩
  exact ⟨e,a,G,single_last hz,va,L,hza,hzb,k⟩

namespace LowTap
variable (F : LowTap X D s t e z a b)
include F

lemma sign : e^2=1 := F.edge.sign
lemma ha : a ∈ outer X D s := F.edge.left
lemma hb : b ∈ outer X D s := F.edge.right
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz
lemma rz : z ∈ rest X D := last_rest F.hz
lemma yz : z ∈ singleEnd X D s := F.hit_single F.hz F.xa F.za
lemma az : dist a z = s := (dist_comm ..).trans F.za
lemma bz : dist b z = t := (dist_comm ..).trans F.zb
lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.opposite F.hz (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma partner (B : Base (active X D) a u) : Spin e a b u :=
  F.edge.side (pin_outer B.right) B.ne (fun h =>
    F.gap.not_ge ((F.base_pin B).symm.trans_le (h ▸ F.ab)))

lemma unique (H : LowTap X D s t f w a b) : z = w := by
  obtain ⟨u,B⟩ := F.pins_paired.pair F.va
  have he := (F.partner B).sign_eq (H.partner B) F.sign H.sign
  subst f
  apply eq_of_radii_on_side F.edge.ne (F.az.trans H.az.symm) (F.bz.trans H.bz.symm)
  have hp := mul_pos F.face.rot H.face.rot
  rw [mul_mul_mul_comm,← sq,F.sign,one_mul] at hp
  exact hp.le

end LowTap
end

section
lemma scale_short (hd : 0 < D) (hs : 0 < s) (hg : s < D) (ht : 0 < t)
    (hau : dist a u = D) (haz : dist a z = s)
    (hab : dist a b ≤ s) (hub : dist u b ≤ t)
    (h : Spin e a b z) (k : Spin e a z u) (w : Spin e a b u)
    (hzb : t ≤ dist z b) (hzb' : dist z b ≤ s) : False := by
  have hp : 0 ≤ along a b z := by
    rw [along_commute]
    exact inside_along (hzb'.trans_eq haz.symm)
  have h₀ := spin_bound h w k hp
  rw [haz,hau] at h₀
  have h₁ := along_eq a b z
  have h₂ := along_eq a b u
  rw [haz,dist_comm b z] at h₁
  rw [hau,dist_comm b u] at h₂
  have h₃ : dist a b^2 ≤ D*s := (sq_cap hab).trans (by nlinarith only [mul_lt_mul_of_pos_right hg hs])
  linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,h₀,
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hg.le),
    mul_le_mul_of_nonneg_left (sq_cap hub) hs.le,
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.le dist_nonneg).mpr hzb) hd.le,
    mul_pos (sub_pos.mpr hg) (sq_pos_of_pos ht)]

namespace LowTap
variable (F : LowTap X D s t e z a b)
include F

lemma outward (B : Base (active X D) a u) (h : Spin e a u z) : dist u b ≤ t := by
  by_contra! ht
  have hs : s ≤ dist u b := le_of_not_gt fun hu =>
    ht.not_ge (F.cap_t (active_sub B.right) F.xb hu)
  exact (h.opposed (F.partner B) F.sign).not_ge (F.same_side (F.base_pin B) F.az hs
    (F.bound _ (active_sub B.right) _ F.xb) F.zb.le).le

lemma inward (B : Base (active X D) a u) (h : Spin e a z u) : s ≤ dist u b := by
  by_contra! ht
  exact scale_short F.pos F.positive F.gap F.tpos (F.base_pin B) F.az F.ab
    (F.cap_t (active_sub B.right) F.xb ht) F.face.rot h (F.partner B) F.zb.ge
    (F.zb.le.trans F.lt.le)

lemma directions (B : Base (active X D) a u) :
    (Spin e a u z ∧ dist u b ≤ t) ∨ (Spin e a z u ∧ s ≤ dist u b) := by
  rcases spin_cases F.sign (F.nonzero B F.rz F.az) with h|h
  · exact .inl ⟨h,F.outward B h⟩
  · exact .inr ⟨h,F.inward B h⟩

lemma near_side (B : Base (active X D) a u) (hub : dist u b ≤ t) : Spin e a u z :=
  ((F.directions B).resolve_right fun h => F.lt.not_ge (h.2.trans hub)).1

lemma far_side (B : Base (active X D) a u) (hub : s ≤ dist u b) : Spin e a z u :=
  ((F.directions B).resolve_left fun h => F.lt.not_ge (hub.trans h.2)).1

lemma far_tip (B : Base (active X D) a u) (hub : s ≤ dist u b) :
    Tip (active X D) (-e) u a :=
  F.tip_at (sign_neg F.sign) B F.rz F.az (spin_neg.mpr (F.far_side B hub))

lemma near_jump (B : Tip (active X D) e a u) (hub : dist u b ≤ t) :
    ∃ q, Jump (outer X D s) e a b u q := by
  have H := F.tip_at F.sign B.toBase F.rz F.az (F.near_side B.toBase hub)
  have S : Seam (outer X D s) e a u := (F.seam_outer B.left).mpr ⟨B,H⟩
  exact S.next_jump F.outer_paired F.edge

end LowTap
end

section
lemma scale_reach (hd : 0 < D) (hs : 0 < s) (hg : s < D) (ht : 0 < t)
    (hau : dist a u = D) (haz : dist a z = s)
    (hab : dist a b ≤ s) (hub : dist u b ≤ t)
    (hzb : t ≤ dist z b) (hzb' : dist z b ≤ s) :
    0 < turn a z b * turn a z u := by
  have h₁ := along_eq a b z
  have h₂ := along_eq a b u
  rw [haz,dist_comm b z] at h₁
  rw [hau,dist_comm b u] at h₂
  have h₃ : dist a b^2 ≤ D*s := (sq_cap hab).trans (by nlinarith only [mul_lt_mul_of_pos_right hg hs])
  have h₀ : D*along a b z < s*along a b u := by
    linarith only [congrArg (fun u => D*u) h₁,congrArg (fun u => s*u) h₂,
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hg.le),
      mul_le_mul_of_nonneg_left (sq_cap hub) hs.le,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.le dist_nonneg).mpr hzb) hd.le,
      mul_pos (sub_pos.mpr hg) (sq_pos_of_pos ht)]
  have hh := coord_dot a z b u
  rw [haz,along_commute a z b] at hh
  have hp : 0 ≤ along a b z := by rw [along_commute];exact inside_along (hzb'.trans_eq haz.symm)
  have hl := along_upper a z u
  rw [haz,hau] at hl
  linarith only [hh,mul_lt_mul_of_pos_left h₀ hs,mul_le_mul_of_nonneg_left hl hp]

structure LowSeat (X : Finset Pt) (D s t : ℝ) (a z : Pt) : Prop extends LowThird X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  za : dist z a = s
  both : ∀ ⦃e : ℝ⦄, e^2=1 → ∃ u, Base (active X D) a u ∧ Spin e a z u

lemma LowThird.seat (G : LowThird X D s t) (hz : z ∈ lastLayer X D s)
    (hza : dist z a = s) (B : Base (active X D) a u) (V : Base (active X D) a v)
    (he : e^2=1) (h : Spin e a z u) (k : Spin e a v z) : LowSeat X D s t a z := by
  refine ⟨G,hz,B.left,hza,?_⟩
  intro f hf
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans he.symm) with rfl|rfl
  · exact ⟨u,B,h⟩
  exact ⟨v,V,k.rev⟩

lemma LowThird.before_tip (G : LowThird X D s t) (U : Tip (active X D) e a u)
    (hz : z ∈ X) (h : Spin e a u z) (B : Base (active X D) a b) : Spin e a b z := by
  by_cases k : b = u
  · rwa [k]
  exact G.outer_trans (pin_outer U.left) (active_sub B.right) (active_sub U.right) hz (U.last B k) h

namespace LowSeat
variable (Z : LowSeat X D s t a z)
include Z

lemma xa : a ∈ X := active_sub Z.va
lemma xz : z ∈ X := last_X Z.hz
lemma yz : z ∈ singleEnd X D s := Z.hit_single Z.hz Z.xa Z.za
lemma az : dist a z = s := (dist_comm ..).trans Z.za
lemma hub : a ∈ hubs X D := by
  obtain ⟨b,B,h⟩ := Z.both (e:=1) (by norm_num)
  obtain ⟨c,C,k⟩ := Z.both (e:= -1) (by norm_num)
  have hn : b ≠ c := by rintro rfl;exact h.skew (spin_neg.mp k)
  exact hub_of Z.xa (active_sub B.right) (active_sub C.right) hn (Z.base_pin B) (Z.base_pin C)

lemma after (K : Tip (active X D) e a u) : Spin e a z u := by
  obtain ⟨b,B,h⟩ := Z.both K.sign
  exact (spin_cases K.sign (Z.nonzero K.toBase (last_rest Z.hz) Z.az)).resolve_left
    (fun k => h.skew (Z.before_tip K Z.xz k B))

lemma only (hx : x ∈ X) (hzx : dist z x = s) : a = x := by
  by_contra hn
  obtain ⟨e,H⟩ := Z.join_s (last_rest Z.hz) Z.va (last_pin Z.hz hx hzx) hn Z.za hzx
  obtain ⟨b,q,J⟩ := Z.join_jump H Z.hz
  exact (Z.after ((Z.tip_outer Z.va).mp J.start)).skew (H.side J)

lemma solo : z ∈ solos X D s := by
  refine mem_sdiff.mpr ⟨Z.yz,fun h => ?_⟩
  obtain ⟨b,c,H⟩ := Z.choose_join h (e:=1) (by norm_num)
  exact H.ne ((Z.only H.ha H.za).symm.trans (Z.only H.hb H.zb))

lemma touch (hw : w ∈ lastLayer X D s) (hzw : dist z w = t) :
    ∃ u, Base (active X D) a u ∧ dist w u = s := by
  by_contra! hn
  have h (u : Pt) (U : Base (active X D) a u) (e : ℝ) (he : e^2=1) (k : Spin e a z u) :
      Spin e a z w := by
    have hwu := Z.cap_t (last_X hw) (active_sub U.right)
      ((Z.rest_limit (last_rest hw) (active_sub U.right)).lt_of_ne (hn u U))
    exact k.transport he (scale_reach Z.pos Z.positive Z.gap Z.tpos (Z.base_pin U) Z.az
      ((dist_comm ..).trans_le (Z.rest_limit (last_rest hw) Z.xa))
      ((dist_comm ..).trans_le hwu) hzw.ge (hzw.le.trans Z.lt.le))
  obtain ⟨b,B,k⟩ := Z.both (e:=1) (by norm_num)
  obtain ⟨c,C,l⟩ := Z.both (e:= -1) (by norm_num)
  exact (h b B 1 (by norm_num) k).skew (spin_neg.mp (h c C (-1) (by norm_num) l))

end LowSeat
end

section
structure LowWing (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) : Prop extends LowThird X D s t where
  edge : Base (active X D) a u
  hz : z ∈ lastLayer X D s
  za : dist z a = s
  sign : e^2=1
  dir : Spin e a z u

namespace LowWing
variable (Z : LowWing X D s t e a u z)
include Z

lemma xa : a ∈ X := active_sub Z.edge.left
lemma xu : u ∈ X := active_sub Z.edge.right
lemma xz : z ∈ X := last_X Z.hz
lemma rz : z ∈ rest X D := last_rest Z.hz
lemma yz : z ∈ singleEnd X D s := Z.hit_single Z.hz Z.xa Z.za
lemma az : dist a z = s := (dist_comm ..).trans Z.za
lemma au : dist a u = D := Z.base_pin Z.edge
lemma ua : dist u a = D := Z.base_pin Z.edge.flip
lemma zu : dist z u < t := Z.opposite Z.hz Z.edge Z.za
lemma uz : dist u z < t := (dist_comm ..).trans_lt Z.zu

lemma tip : Tip (active X D) (-e) u a :=
  Z.tip_at (sign_neg Z.sign) Z.edge Z.rz Z.az Z.dir.rev

lemma mate (B : Base (active X D) u b) (hn : b ≠ a) : dist z b ≤ t := by
  by_contra! ht
  exact Z.no_corner ⟨Z.toTop,Z.xu,Z.xa,active_sub B.right,hn.symm,Z.ua,Z.base_pin B,Z.rz,
    Z.za,Z.next Z.xz (active_sub B.right) (Z.rest_limit Z.rz (active_sub B.right)) ht⟩

lemma other_side (hw : w ∈ X) (huw : s ≤ dist u w) (hzw : dist z w ≤ t) :
    Spin e a w u := by
  apply spin_neg.mp
  have hh := Z.same_side Z.au Z.az huw (Z.bound _ Z.xu _ hw) hzw
  exact Z.dir.rev.transport (sign_neg Z.sign) (by rwa [mul_comm])

lemma other_tip (hw : w ∈ lastLayer X D s) (hwu : dist w u = s) (hzw : dist z w ≤ t) :
    LowWing X D s t (-e) u a w :=
  ⟨Z.toLowThird,Z.edge.flip,hw,hwu,sign_neg Z.sign,
    (Z.other_side (last_X hw) (by rw [dist_comm,hwu]) hzw).rev.rot⟩

lemma wide (hu : u ∈ hubs X D) : D-t ≤ dist u z := by
  have ha : a ∈ visible X u D := (Z.contact hu Z.edge.flip Z.rz Z.za).ha
  obtain ⟨b,h⟩ := Z.another_end hu ha
  have := Z.mate h.V h.ne.symm
  linarith only [this,h.uc,dist_triangle u z b]

end LowWing
end

section
structure LowRod (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) : Prop extends LowThird X D s t where
  edge : Base (active X D) a u
  za : dist z a = s
  sign : e^2=1
  dir : Spin e a z u
  posn : z ∈ lastLayer X D s ∨ Step (outer X D s) e z u

lemma LowWing.rod (Z : LowWing X D s t e a u z) : LowRod X D s t e a u z :=
  ⟨Z.toLowThird,Z.edge,Z.za,Z.sign,Z.dir,.inl Z.hz⟩

lemma LowThird.rod (G : LowThird X D s t)
    (B : Base (active X D) a u) (L : Step (outer X D s) e z u) (hza : dist z a = s) :
    LowRod X D s t e a u z :=
  ⟨G,B,hza,L.sign,(L.side (pin_outer B.left) (ne_of_length hza G.positive) B.ne.symm).rot.rot,.inr L⟩

namespace LowRod
variable (F : LowRod X D s t e a u z)
include F

lemma xa : a ∈ X := active_sub F.edge.left
lemma xu : u ∈ X := active_sub F.edge.right
lemma xz : z ∈ X := F.posn.elim (fun h => last_X h) (fun L => outer_X L.left)
lemma az : dist a z = s := (dist_comm ..).trans F.za
lemma au : dist a u = D := F.base_pin F.edge
lemma ua : dist u a = D := F.base_pin F.edge.flip
lemma uz : dist u z ≤ t := F.mixed F.xa F.xu F.xz F.au F.az
lemma zu : dist z u ≤ t := (dist_comm ..).trans_le F.uz
lemma wing (hz : z ∈ lastLayer X D s) : LowWing X D s t e a u z :=
  ⟨F.toLowThird,F.edge,hz,F.za,F.sign,F.dir⟩
lemma cases : LowWing X D s t e a u z ∨ Step (outer X D s) e z u :=
  F.posn.imp_left (fun h => F.wing h)
lemma front : Spin (-e) u z a := F.dir.rev.rot

lemma dist_diff (K : LowRod X D s t e a u w) (h : dist u z = dist u w) : z = w := by
  apply eq_of_radii_on_side F.edge.ne (F.az.trans K.az.symm) h
  have k := mul_pos F.dir.rev K.dir.rev
  rw [mul_mul_mul_comm,← sq,sign_neg F.sign,one_mul] at k
  exact k.le

lemma other_short (L : Step (outer X D s) e a w) (hwu : dist w u = s) : dist z w ≤ t := by
  by_cases hzw : z = w
  · rw [hzw,dist_self];exact F.tpos.le
  have hw := outer_X L.right
  rcases F.posn with hz|K
  · by_contra! k
    have h := F.next (last_X hz) hw (F.rest_limit (last_rest hz) hw) k
    have vw := last_pin hz hw h
    obtain ⟨f,Z⟩ := F.join_s (last_rest hz) F.edge.left vw L.ne F.za h
    obtain ⟨b,q,J⟩ := F.join_jump Z hz
    have H := L.side (pin_outer F.edge.right) F.edge.ne (ne_of_length hwu F.positive)
    have W := J.edge.side (pin_outer F.edge.right) F.edge.ne (ne_of_length hwu F.positive)
    have he := H.sign_eq W L.sign J.edge.sign
    subst f
    exact F.dir.skew (F.before_tip ((F.tip_outer F.edge.left).mp J.start)
      F.xz (Z.side J) F.edge)
  apply F.cap_t F.xz hw
  have h := F.outer_held.outer_cost K.left K.right L.left L.right F.dir.rot
    (L.side K.left F.dir.ab (Ne.symm hzw)).rot.rot
  rw [F.ua,F.za,dist_comm u w,hwu] at h
  linarith only [h,F.gap]

end LowRod
end

section
lemma LowThird.before_outer (G : LowThird X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hu : u ∈ X) (hw : w ∈ outer X D s)
    (hza : dist z a = s) (hau : dist a u = D) (hzu : dist z u ≤ s)
    (haw : dist a w ≤ s) (he : e^2 = 1) (h : Spin e a z u) (k : Spin e a w u) :
    Spin e a w z := by
  have hn : turn a w z ≠ 0 := by
    rw [turn_cycle,turn_cycle]
    exact G.outer_insert hz ha hza hw haw k.ab
  apply (spin_cases he hn).resolve_right
  intro ht
  have haz := (dist_comm a z).trans hza
  have ha' : 0 ≤ along a z u := inside_along (hzu.trans_eq haz.symm)
  have H : MidRay e a z w u := ⟨he,ht,k,h,ha'⟩
  obtain ⟨q,hq,_,bd⟩ := G.outer_support hw
  have haq : a ≠ q := by
    intro hq'
    subst q
    have := bd u hu
    rw [dist_comm,hau,dist_comm w a] at this
    exact G.gap.not_ge (this.trans haw)
  have up (x : Pt) (hx : x ∈ X) : dist q x ≤ dist w q := (dist_comm ..).trans_le (bd x hx)
  have hk := H.support G.positive haz.ge (G.gap.le.trans_eq hau.symm) haw haq (bd _ ha)
    (dist_comm w q).le (up _ (last_X hz)) (up _ hu)
  exact hk.1.not_ge ((dist_comm ..).trans_le (G.rest_limit (last_rest hz) (outer_X hq)))

namespace LowRod
variable (F : LowRod X D s t e a u z)
include F

lemma short (H : LowRod X D s t (-e) u a w) : dist z w ≤ t := by
  rcases H.posn with hw|L
  · rcases F.posn with hz|K
    · exact F.last_diam hz hw
    exact (dist_comm ..).trans_le (H.other_short K.rev F.za)
  exact F.other_short (by simpa using L.rev) H.za

lemma outer_first (H : LowRod X D s t (-e) u a w) (L : Step (outer X D s) e a w) :
    Spin e a w z := by
  have h : Spin e a w u := spin_neg.mp H.dir.rot.rot
  rcases F.posn with hz|K
  · exact F.before_outer hz F.xa F.xu L.right F.za F.au (F.zu.trans F.lt.le)
      (H.uz.trans F.lt.le) F.sign F.dir h
  exact L.side K.left F.dir.ab (fun hh => by
    subst w
    exact F.lt.not_ge (F.az.symm.trans_le H.uz))

lemma far_first (H : LowRod X D s t (-e) u a w) (hr : D-t ≤ dist a w) :
    Spin e a w z := by
  have h : Spin e a w u := spin_neg.mp H.dir.rot.rot
  exact spin_neg.mp (spin_compare F.dir.rev h.rev (sign_neg F.sign)
    (F.far_proj F.au (.inr F.az) H.za F.uz hr H.uz))

lemma closer (H : LowRod X D s t e a u w) (h : dist u w < dist u z) :
    Spin e a z w :=
  spin_neg.mp (spin_radius H.dir.rev F.dir.rev (sign_neg F.sign) (H.az.trans F.az.symm) h)

end LowRod
end

section
def LowFirst (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) :=
  ∀ ⦃y⦄, LowRod X D s t e a u y → dist u z ≤ dist u y

lemma LowRod.first_unique (F : LowRod X D s t e a u z) (H : LowRod X D s t e a u w)
    (h : LowFirst X D s t e a u z) (k : LowFirst X D s t e a u w) : z = w :=
  F.dist_diff H ((h H).antisymm (k F))

structure LowCross (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowRod X D s t e a u z where
  other : LowRod X D s t (-e) u a w
  zw : dist z w = t

namespace LowCross
variable (K : LowCross X D s t e a u z w)
include K

lemma rev : LowCross X D s t (-e) u a w z :=
  ⟨K.other,by rw [neg_neg];exact K.toLowRod,(dist_comm ..).trans K.zw⟩

lemma wz : dist w z = t := (dist_comm ..).trans K.zw
lemma aw : dist a w ≤ t := K.other.uz
lemma wu : dist w u = s := K.other.za
lemma uw : dist u w = s := K.other.az
lemma xw : w ∈ X := K.other.xz
lemma side : Spin e a w u := spin_neg.mp K.other.dir.rot.rot

lemma first (h : Spin e a w z) : LowFirst X D s t e a u z := by
  intro y F
  by_contra! hn
  have hzy := K.closer F hn
  have hwy := K.outer_trans (pin_outer K.edge.left) K.xw K.xz F.xz h hzy
  have h₁ := ray_order (sign_neg K.sign) hzy.rev h.rev hwy.rev (K.az.trans F.az.symm)
  exact h₁.not_ge ((F.short K.other).trans_eq K.zw.symm)

lemma outer_first' (L : Step (outer X D s) e a w) : LowFirst X D s t e a u z :=
  K.first (K.outer_first K.other L)

lemma wide_first (hr : D-t ≤ dist a w) : LowFirst X D s t e a u z :=
  K.first (K.far_first K.other hr)

lemma second (h : ¬LowFirst X D s t e a u z) :
    LowWing X D s t (-e) u a w ∧ dist a w < D-t ∧ a ∈ tipsD X D := by
  have W : LowWing X D s t (-e) u a w := K.other.cases.resolve_right
    (fun L => h (K.outer_first' (by simpa using L.rev)))
  have hr : dist a w < D-t := lt_of_not_ge fun hr => h (K.wide_first hr)
  exact ⟨W,hr,mem_sdiff.mpr ⟨K.edge.left,fun ha => hr.not_ge (W.wide ha)⟩⟩

lemma small (h : ¬LowFirst X D s t e a u z) : s * dist a w < D^2-s^2 := by
  have hx : dist a w * along a u z ≤ dist a z * along a u w :=
    le_of_not_gt fun ht => h (K.first (spin_neg.mp (spin_compare K.dir.rev K.side.rev
      (sign_neg K.sign) ht)))
  rw [K.az] at hx
  have ha := along_eq a u w
  have hb := along_eq a u z
  rw [K.au,K.uw] at ha
  rw [K.au,K.az] at hb
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (K.aw.trans K.lt.le))
  linarith only [hx,congrArg (fun v => s*v) ha,congrArg (fun v => dist a w*v) hb,
    mul_lt_mul_of_pos_left ((sq_lt_sq₀ dist_nonneg K.positive.le).mpr
      (K.uz.trans_lt K.lt)) (dist_pos.mpr K.side.ab)]

end LowCross
end

section
lemma open_sector_bound (hs : 0 < s) (h : Spin e a z u) (k : Spin e a w u) (h' : ¬Spin e a w z)
    (ha : dist a z = s) (hu : dist a u = D) (hd : s < D)
    (hy : dist a y ≤ s) (hzy : dist z y ≤ s) (huy : dist u y ≤ s) :
    dist a w * dist a y^2 ≤ 2*s * along a y w := by
  have hx : 0 ≤ e*turn a z w := by
    rw [turn_swap,mul_neg,neg_nonneg]
    exact le_of_not_gt h'
  have h₁ := along_eq a y u
  have h₂ := along_eq a y z
  rw [hu,dist_comm y u] at h₁
  rw [ha,dist_comm y z] at h₂
  have hz : s * dist a y^2 ≤ 2*s*along a y z := by
    linarith only [congrArg (fun v => s*v) h₂,mul_le_mul_of_nonneg_left (sq_cap hzy) hs.le]
  have hd' : D * dist a y^2 ≤ 2*s*along a y u := by
    linarith only [congrArg (fun v => s*v) h₁,mul_le_mul_of_nonneg_left (sq_cap huy) hs.le,
      mul_le_mul_of_nonneg_left (sq_cap hy) (sub_nonneg.mpr hd.le),
      mul_nonneg hs.le (mul_nonneg (sub_nonneg.mpr hd.le) (le_trans hs.le hd.le))]
  have h₃ : e*turn a z u * dist a w ≤ e*turn a z w*D + e*turn a w u*s := by
    have hm := spin_dot e a w z w u
    rw [along_last,along_commute a w z] at hm
    have hw := along_upper a z w
    have hw' := along_upper a w u
    rw [ha] at hw
    rw [hu] at hw'
    apply le_of_mul_le_mul_right _ (dist_pos.mpr k.ab)
    linarith only [hm,mul_le_mul_of_nonneg_left hw (le_of_lt k),mul_le_mul_of_nonneg_left hw' hx]
  apply le_of_mul_le_mul_left _ (show 0 < e*turn a z u from h)
  linarith only [mul_le_mul_of_nonneg_left hz (le_of_lt k),mul_le_mul_of_nonneg_left hd' hx,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (dist a y)),congrArg (fun v => 2*s*v) (spin_dot e a y z w u)]

namespace LowCross
variable (K : LowCross X D s t e a u z w)
include K

lemma witness (h : ¬LowFirst X D s t e a u z)
    (hay : dist a y ≤ dist w y) (hzy : dist z y ≤ s) (huy : dist u y ≤ s)
    (hy : t ≤ dist w y) (hy' : dist w y ≤ s) : False := by
  have hm := open_sector_bound K.positive K.dir K.side (fun k => h (K.first k)) K.az K.au
    K.gap (hay.trans hy') hzy huy
  have h₀ := along_eq a y w
  rw [dist_comm y w] at h₀
  have hs : s * dist a w < dist w y^2 := (K.small h).trans_le
    ((show D^2-s^2 ≤ t^2 by linarith only [K.length]).trans ((sq_le_sq₀ K.tpos.le dist_nonneg).mpr hy))
  linarith only [hm,congrArg (fun v => s*v) h₀,mul_lt_mul_of_pos_left hs (dist_pos.mpr K.side.ab),
    mul_le_mul_of_nonneg_left (sq_cap hay) (sub_nonneg.mpr (K.aw.trans K.lt.le))]

lemma solo (h : ¬LowFirst X D s t e a u z) : w ∈ solos X D s := by
  have W := (K.second h).1
  refine mem_sdiff.mpr ⟨W.yz,fun hh => ?_⟩
  obtain ⟨y,hy,hn⟩ := exists_mem_ne (show 1 < (shell (active X D) w s).card from
    (mem_heavy.mp hh).2) u
  obtain ⟨hy,hwy⟩ := mem_shell.mp hy
  have yx := active_sub hy
  have hay := K.cap _ K.xa _ yx (fun hd => K.no_corner ⟨K.toTop,K.xa,K.xu,yx,hn.symm,
    K.au,hd,W.rz,K.wu,hwy⟩)
  have hzy := K.cap _ K.xz _ yx (fun hd => (K.opposite W.hz
    (K.pin_base K.xz yx hd).flip hwy).ne K.wz)
  have huy := K.cap _ K.xu _ yx (fun hd => K.no_both W.rz K.xu yx hd K.wu hwy)
  exact K.witness h (hay.trans_eq hwy.symm) hzy huy (K.lt.le.trans_eq hwy.symm) hwy.le

end LowCross
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma outside_pin (B : Base (active X D) a b) (hu : u ∈ active X D)
    (he : e^2=1) (hh : ¬ Dry X D s ∨ 3 ≤ components X D) :
    ∃ x ∈ outer X D s, u ≠ x ∧ Spin e a x b := by
  rcases hh with hr|hj
  · obtain ⟨x,hx,v,hv,hxv⟩ := G.has_inside hr
    have hk : x ∈ innerEnds X D s := mem_pin hx hv hxv
    obtain ⟨y,F⟩ := G.outer_paired.pair (inner_outer hk)
    have hy := (G.inner_mate hk F).1
    have H := (G.base_outer B.left).mpr B
    rcases H.held.spin_or he H.left H.right F.left H.ne (active_ne_inner B.left hk)
        (active_ne_inner B.right hk) with k|k
    · exact ⟨y,F.right,active_ne_inner hu hy,spin_neg.mp (H.cross F (sign_neg he) k.rev
        (active_ne_inner B.left hy) (active_ne_inner B.right hy))⟩
    exact ⟨x,F.left,active_ne_inner hu hk,k⟩
  obtain ⟨p,q,P,h,_,hn⟩ := G.far_strip hj B u he
  exact ⟨p,pin_outer P.left,fun he => hn (.inl he),h⟩

lemma room_of_solo (hz : z ∈ solos X D s) : ¬ Dry X D s ∨ 3 ≤ components X D := by
  by_contra! k
  have hj := G.two_components
  have hj' : components X D = 2 := by omega
  have F := (G.two_isolate hj' (G.two_hub hj' k.1)).2.2
  have := F.few_hubs hj' ⟨z,hz⟩
  have := G.dry_two hj' k.1
  omega

lemma adjacent_pair (L : Step (outer X D s) e a u) (K : Step (outer X D s) e u b)
    (hu : u ∈ active X D) (hh : ¬ Dry X D s ∨ 3 ≤ components X D) : dist a b ≤ s := by
  apply G.cap _ (outer_X L.left) _ (outer_X K.right)
  intro h
  have B := G.pin_base (outer_X L.left) (outer_X K.right) h
  obtain ⟨x,hx,hn,H⟩ := G.outside_pin B hu L.sign hh
  exact (K.side hx hn H.bc.symm).skew
    (G.outer_held.mid_spin L.left L.right hx K.right (L.side hx H.ab hn) H)

lemma solo_t_pair (hz : z ∈ solos X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t) : dist a b ≤ s := by
  apply G.cap _ ha _ hb
  intro h
  have B := G.pin_base ha hb h
  have hy := (mem_sdiff.mp hz).1
  obtain ⟨e,u,F⟩ := G.tap hy (pin_outer B.left) hza
  obtain ⟨f,v,H⟩ := G.tap hy (pin_outer B.right) hzb
  obtain rfl : v = u := simple_unique (solo_simple hz) H.xa F.xa H.za F.za
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (H.sign.trans F.sign.symm) with rfl|rfl
  · exact B.ne (F.edge.unique H.edge)
  exact G.gap.not_ge (h.symm.trans_le (G.adjacent_pair F.edge.rev H.edge F.va (G.room_of_solo hz)))

end LowThird
end

section
def lowFree (X : Finset Pt) (D s t : ℝ) (u z : Pt) :=
  z ∈ solos X D s ∧ ∀ ⦃x⦄, x ∈ X → dist z x = t → dist x u = s

namespace LowCross
variable (K : LowCross X D s t e a u z w)
include K

lemma free (h : ¬ LowFirst X D s t e a u z) : lowFree X D s t a w := by
  obtain ⟨W,_,ha⟩ := K.second h
  have hw := K.solo h
  refine ⟨hw,?_⟩
  intro y hy hwy
  have huy := K.cap _ K.xu _ hy (fun hd => (K.opposite W.hz (K.pin_base K.xu hy hd) W.za).ne hwy)
  have hzy := K.solo_t_pair hw K.xz hy K.wz hwy
  rw [dist_comm y a]
  apply K.next K.xa hy (K.cap _ K.xa _ hy ?_)
  · exact lt_of_not_ge fun hd => K.witness h (hd.trans_eq hwy.symm) hzy huy hwy.ge
      (hwy.le.trans K.lt.le)
  intro hd
  have hh := tipsD_unique ha hy K.xu hd K.au
  subst y
  exact K.lt.ne (hwy.symm.trans K.wu)

lemma end_only (H : LowCross X D s t e a u x w)
    (h : dist u x < dist u z) : LowFirst X D s t e a u x := by
  intro y Y
  by_contra! hn
  have h₁ := K.closer H.toLowRod h
  have h₂ := H.closer Y hn
  have h₃ := K.closer Y (hn.trans h)
  have ha : 0 ≤ along a z y := by
    have hd := along_eq a z y
    rw [K.az,Y.az] at hd
    linarith only [hd,K.strong_ratio,sq_cap (K.bound _ K.xz _ Y.xz)]
  have M : MidRay e a z x y := ⟨K.sign,h₁,h₂,h₃,ha⟩
  have hz := along_eq a w z
  have hx := along_eq a w x
  have hy := along_eq a w y
  rw [K.az,K.wz] at hz
  rw [H.az,H.wz] at hx
  rw [Y.az,dist_comm w y] at hy
  apply M.lower (u:=w)
  · rw [rayProj,rayProj,K.az,H.az]
    exact div_le_div_of_nonneg_right (by linarith only [hx,hz]) K.positive.le
  · rw [rayProj,rayProj,H.az,Y.az]
    exact div_le_div_of_nonneg_right (by linarith only [hx,hy,sq_cap (Y.short K.other)]) K.positive.le
  rw [rayProj,K.az]
  exact div_pos (by linarith only [hz,sq_nonneg (dist a w),
    (sq_lt_sq₀ K.tpos.le K.positive.le).mpr K.lt]) K.positive

lemma second_unique (H : LowCross X D s t e a u x w)
    (k : ¬LowFirst X D s t e a u z) (h : ¬LowFirst X D s t e a u x) : z = x :=
  K.dist_diff H.toLowRod ((le_of_not_gt fun hh => h (K.end_only H hh)).antisymm
    (le_of_not_gt fun hh => k (H.end_only K hh)))

end LowCross
end

section
structure LowLink (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowWing X D s t e a u z where
  hw : w ∈ lastLayer X D s
  wu : dist w u = s
  zw : dist z w = t

lemma LowThird.link_sign (G : LowThird X D s t)
    (B : Base (active X D) a u) (hz : z ∈ lastLayer X D s) (hw : w ∈ lastLayer X D s)
    (hza : dist z a = s) (hwu : dist w u = s) (hzw : dist z w = t) :
    ∃ e, LowLink X D s t e a u z w := by
  have h := G.nonzero B (last_rest hz) ((dist_comm ..).trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne h
  exact ⟨-e,⟨G,B,hz,hza,sign_neg he,spin_neg.mpr h⟩,hw,hwu,hzw⟩

namespace LowLink
variable (K : LowLink X D s t e a u z w)
include K

lemma rev : LowLink X D s t (-e) u a w z :=
  ⟨K.other_tip K.hw K.wu K.zw.le,K.hz,K.za,(dist_comm ..).trans K.zw⟩

lemma pair : LowCross X D s t e a u z w :=
  ⟨K.rod,K.rev.rod,K.zw⟩

lemma last : Tip (active X D) e a u := by simpa using K.rev.tip

lemma before (B : Base (active X D) a v) (hn : v ≠ u) : Spin e a v z := by
  have hv := K.rev.mate B hn
  have hm : D-t ≤ dist a w := by
    linarith only [hv,K.base_pin B,dist_triangle a w v]
  have h := K.pair.far_first K.rev.rod hm
  rcases spin_cases K.sign (K.nonzero B K.rz K.az) with k|k
  · exact k
  have ht := scale_reach K.pos K.positive K.gap K.tpos (K.base_pin B) K.az
    (K.pair.aw.trans K.lt.le) ((dist_comm ..).trans_le hv) K.zw.ge (K.zw.le.trans K.lt.le)
  exact (h.skew (k.transport K.sign ht)).elim

lemma interior (ha : a ∈ hubs X D) : LowSeat X D s t a z := by
  have hx := (K.contact ha K.edge K.rev.rz K.wu).ha
  obtain ⟨v,L⟩ := K.another_end ha hx
  exact K.seat K.hz K.za K.edge L.V K.sign K.dir (K.before L.V L.ne.symm)

lemma rod_first (ha : a ∈ hubs X D) : LowFirst X D s t e a u z :=
  K.pair.wide_first (K.rev.wide ha)

lemma unique_left (H : LowLink X D s t e a u x y) (ha : a ∈ hubs X D) : z = x :=
  K.rod.first_unique H.rod (K.rod_first ha) (H.rod_first ha)

end LowLink
end

section
structure LowArm (X : Finset Pt) (D s t e : ℝ) (a u z b : Pt) : Prop extends LowTap X D s t e z a b where
  base : Base (active X D) a u
  long : s ≤ dist u b
  sel : (Tip (active X D) e a u ∧ LowSeat X D s t a z) ∨ Tip (active X D) (-e) a u

structure LowLocal (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop extends LowTap X D s t e z a b where
  near : ∃ u q, Jump (outer X D s) e a b u q ∧ dist u b ≤ t

lemma LowTap.select (F : LowTap X D s t e z a b) :
    LowLocal X D s t e a b z ∨ ∃ u, LowArm X D s t e a u z b := by
  obtain ⟨u,U⟩ := F.pins_paired.tip F.sign F.va
  rcases F.directions U.toBase with ⟨_,h⟩|⟨k,h⟩
  · obtain ⟨q,J⟩ := F.near_jump U h
    exact .inl ⟨F,u,q,J,h⟩
  obtain ⟨v,V⟩ := F.pins_paired.tip (sign_neg F.sign) F.va
  rcases F.directions V.toBase with ⟨l,_⟩|⟨_,hh⟩
  · exact .inr ⟨u,F,U.toBase,h,.inl ⟨U,F.seat F.hz F.za U.toBase V.toBase F.sign k l⟩⟩
  exact .inr ⟨v,F,V.toBase,hh,.inr V⟩

namespace LowArm
variable (F : LowArm X D s t e a u z b)
include F

lemma tip : Tip (active X D) (-e) u a := F.far_tip F.base F.long
lemma dir : Spin e a z u := F.far_side F.base F.long
lemma wing : LowWing X D s t e a u z := ⟨F.toLowThird,F.base,F.hz,F.za,F.sign,F.dir⟩
lemma xu : u ∈ X := active_sub F.base.right
lemma au : dist a u = D := F.base_pin F.base

lemma unique_arm (H : LowArm X D s t e a u w x) : z = w ∧ b = x := by
  obtain rfl := F.edge.unique H.edge
  exact ⟨F.unique H.toLowTap,rfl⟩

lemma last_seat (U : Tip (active X D) e a u) (ha : a ∈ hubs X D) :
    LowSeat X D s t a z :=
  (F.sel.resolve_right fun H => (mem_sdiff.mp (F.is_tipD U H)).2 ha).2

lemma shared (h : dist u b = D) :
    Tip (active X D) e a u := by
  have A := (F.base_outer F.va).mpr F.base
  have B := (F.base_outer F.base.right).mpr (F.pin_base F.xu F.xb h)
  exact (F.tip_outer F.va).mp (Base.common_tip F.edge A B.flip)

lemma hub_step (hu : u ∈ hubs X D) : dist u b = D := by
  have H : ¬ Tip (outer X D s) e u a :=
    fun H => (mem_sdiff.mp (F.is_tipD ((F.tip_outer F.base.right).mp H) F.tip)).2 hu
  exact F.outer_D F.base.right ((F.outer_paired.share_unique F.edge
    ((F.base_outer F.va).mpr F.base)).mpr H).flip

lemma value (hu : u ∉ hubs X D) : dist u b = s := by
  refine (F.cap _ F.xu _ F.xb ?_).antisymm F.long
  exact fun h => hu (hub_of F.xu F.xa F.xb F.edge.ne (F.base_pin F.base.flip) h)

lemma cross (h : dist u b = s) : LowCross X D s t e a u z b :=
  ⟨F.wing.rod,F.rod F.base.flip F.edge.rev ((dist_comm ..).trans h),F.zb⟩

end LowArm

namespace LowLocal
variable (F : LowLocal X D s t e a b z)
include F

lemma near_all (B : Base (active X D) a u) : Spin e a u z := by
  obtain ⟨v,q,J,h⟩ := F.near
  have V := (F.tip_outer F.va).mp J.start
  exact F.before_tip V F.xz (F.near_side V.toBase h) B

lemma short (B : Base (active X D) a u) : dist u b ≤ t := F.outward B (F.near_all B)

lemma only (hx : x ∈ X) (hzx : dist z x = s) : a = x := by
  by_contra hn
  obtain ⟨f,Z⟩ := F.join_s F.rz F.va (last_pin F.hz hx hzx) hn F.za hzx
  obtain ⟨p,q,J⟩ := F.join_jump Z F.hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Z.sign.trans F.sign.symm) with rfl|rfl
  · obtain rfl := F.edge.unique J.edge
    exact F.lt.ne (F.zb.symm.trans hzx)
  exact (F.near_all ((F.base_outer F.va).mp J.start.toBase)).skew (spin_neg.mp (Z.side J))

lemma solo : z ∈ solos X D s := by
  refine mem_sdiff.mpr ⟨F.yz,fun hh => ?_⟩
  obtain ⟨p,q,H⟩ := F.choose_join hh (e:=1) (by norm_num)
  exact H.ne ((F.only H.ha H.za).symm.trans (F.only H.hb H.zb))

end LowLocal
end

section
structure LowLeg (X : Finset Pt) (D s t e : ℝ) (a u z : Pt) : Prop extends LowThird X D s t where
  edge : Base (active X D) a u
  kind : (Step (outer X D s) e z u ∧ s ≤ dist z a) ∨
    (LowWing X D s t e a u z ∧ (Tip (active X D) (-e) a u ∨
      (Tip (active X D) e a u ∧ LowSeat X D s t a z)))

namespace LowLeg
variable (F : LowLeg X D s t e a u z)
include F

lemma sign : e^2=1 := F.kind.elim (fun h => h.1.sign) (fun h => h.1.sign)
lemma xa : a ∈ X := active_sub F.edge.left
lemma xu : u ∈ X := active_sub F.edge.right
lemma xz : z ∈ X := F.kind.elim (fun h => outer_X h.1.left) (fun h => h.1.xz)
lemma au : dist a u = D := F.base_pin F.edge
lemma ua : dist u a = D := F.base_pin F.edge.flip
lemma long : s ≤ dist z a := F.kind.elim And.right (fun h => h.1.za.ge)
lemma long' : s ≤ dist a z := F.long.trans_eq (dist_comm ..)

lemma dir : Spin e a z u := by
  rcases F.kind with ⟨L,_⟩|h
  · exact (L.side (pin_outer F.edge.left) (dist_pos.mp (F.positive.trans_le F.long))
      F.edge.ne.symm).rot.rot
  exact h.1.dir

lemma cases : dist z a = D ∨ dist z a = s :=
  or_iff_not_imp_left.mpr fun h => (F.cap _ F.xz _ F.xa h).antisymm F.long

lemma outer_step (hz : z ∈ outer X D s) : Step (outer X D s) e z u :=
  (F.kind.resolve_right fun h => outer_disjoint_last hz h.1.hz).1

lemma inner (hz : z ∈ lastLayer X D s) :
    LowWing X D s t e a u z ∧ (Tip (active X D) (-e) a u ∨
      (Tip (active X D) e a u ∧ LowSeat X D s t a z)) :=
  F.kind.resolve_left fun h => outer_disjoint_last h.1.left hz

lemma large_step (h : dist z a = D) : Step (outer X D s) e z u :=
  F.outer_step (pin_outer (mem_pin F.xz F.xa h))

lemma large (h : dist z a = D) :
    ¬Tip (active X D) (-e) a u ∧ Tip (active X D) (-e) u a := by
  have B := (F.base_outer F.edge.right).mpr F.edge.flip
  have V := (F.base_outer F.edge.left).mpr (F.pin_base F.xz F.xa h).flip
  have L := (F.large_step h).rev
  exact ⟨fun H => (F.outer_paired.share_unique L B).mp V.flip
    ((F.tip_outer F.edge.left).mpr H),(F.tip_outer F.edge.right).mp (Base.common_tip L B V.flip)⟩

lemma not_last (h : ¬Tip (active X D) (-e) u a) :
    Step (outer X D s) e z u ∧ dist z a = s := by
  exact ⟨(F.kind.resolve_right fun k => h k.1.tip).1,F.cases.resolve_left
    fun hd => h (F.large hd).2⟩

lemma small (h : dist z a = s) : LowRod X D s t e a u z :=
  ⟨F.toLowThird,F.edge,h,F.sign,F.dir,F.kind.elim (fun k => .inr k.1) (fun k => .inl k.1.hz)⟩

lemma small_cases (h : dist z a = s) :
    Tip (active X D) (-e) a u ∨ Tip (active X D) e a u ∧ LowSeat X D s t a z := by
  rcases F.kind with ⟨L,_⟩|k
  · apply Or.inl
    by_contra hn
    have B := (F.base_outer F.edge.right).mpr F.edge.flip
    have V := (F.outer_paired.share_unique L.rev B).mpr (fun H =>
      hn ((F.tip_outer F.edge.left).mp H))
    exact F.gap.ne (h.symm.trans ((dist_comm z a).trans (F.outer_D F.edge.left V.flip)))
  exact k.2

lemma no_short (h : Tip (active X D) (-e) a u) : dist z a = s :=
  F.cases.resolve_left fun hd => (F.large hd).1 h

lemma by_seat (h : dist z a = s) (n : ¬Tip (active X D) (-e) a u) :
    Tip (active X D) e a u ∧ LowSeat X D s t a z := (F.small_cases h).resolve_left n

end LowLeg
end

section
namespace LowRod
variable (Z : LowRod X D s t e a u z)
include Z

lemma short_leg (H : LowLeg X D s t (-e) u a w) : dist z w ≤ t := by
  rcases H.cases with h|h
  · have L : Step (outer X D s) e a w := by simpa using (H.large_step h).rev
    rcases Z.cases with W|K
    · exact W.mate (Z.pin_base Z.xu H.xz ((dist_comm ..).trans h)) L.ne.symm
    have hn : w ≠ z := fun he => (Z.lt.trans Z.gap).not_ge (h.symm.trans_le (he.symm ▸ Z.zu))
    apply Z.cap_t Z.xz H.xz
    have hi := Z.outer_held.outer_cost K.left K.right L.left L.right Z.dir.rot
      (L.side K.left Z.dir.ab hn).rot.rot
    rw [Z.ua,Z.za,dist_comm u w,h] at hi
    linarith only [hi]
  exact Z.short (H.small h)

lemma first_leg (H : LowLeg X D s t (-e) u a w) (hzw : dist z w = t)
    (L : Step (outer X D s) e a w) : LowFirst X D s t e a u z := by
  have haw : dist a w ≤ s := by
    apply Z.cap _ Z.xa _ H.xz
    intro h
    exact Z.lt.not_ge (H.long'.trans (Z.two_fan_short Z.two_components Z.xa Z.xu H.xz Z.au h))
  have h : Spin e a w z := by
    rcases Z.posn with hz|K
    · exact Z.before_outer hz Z.xa Z.xu L.right Z.za Z.au (Z.zu.trans Z.lt.le)
        haw Z.sign Z.dir (spin_neg.mp H.dir.rot.rot)
    exact L.side K.left Z.dir.ab (ne_of_length hzw Z.tpos).symm
  intro y F
  by_contra! hn
  have hzy := Z.closer F hn
  have hwy := Z.outer_trans (pin_outer Z.edge.left) H.xz Z.xz F.xz h hzy
  have h₁ := ray_order (sign_neg Z.sign) hzy.rev h.rev hwy.rev (Z.az.trans F.az.symm)
  exact h₁.not_ge ((F.short_leg H).trans_eq hzw.symm)

end LowRod

structure LowRow (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowLeg X D s t e a u z where
  other : LowLeg X D s t (-e) u a w
  value : dist z w = s ∨ dist z w = t

namespace LowRow
variable (K : LowRow X D s t e a u z w)
include K

lemma rev : LowRow X D s t (-e) u a w z :=
  ⟨K.other,by rw [neg_neg];exact K.toLowLeg,by rw [dist_comm];exact K.value⟩

lemma xw : w ∈ X := K.other.xz
lemma lt_value : dist z w ≤ s := K.value.elim (fun h => h.le) (fun h => h.le.trans K.lt.le)
lemma long_value : t ≤ dist z w := K.value.elim (fun h => K.lt.le.trans_eq h.symm) (fun h => h.ge)
lemma small_value (h : dist z a = s) : dist z w = t :=
  ((K.small h).short_leg K.other).antisymm K.long_value

lemma cross (h : dist z a = s) (k : dist w u = s) : LowCross X D s t e a u z w :=
  ⟨K.small h,K.other.small k,K.small_value h⟩

lemma lose (h : dist z a = s) (k : ¬LowFirst X D s t e a u z) :
    dist w u = s ∧ lowFree X D s t a w := by
  have hu : dist w u = s := K.other.cases.resolve_left fun hh =>
    k ((K.small h).first_leg K.other (K.small_value h) (by simpa using (K.other.large_step hh).rev))
  exact ⟨hu,(K.cross h hu).free k⟩

end LowRow
end

section
lemma Frame.low_row (H : Frame (outer X D s) e s t u a z w) (G : LowThird X D s t)
    (B : Base (active X D) a u) : LowRow X D s t e a u z w := by
  refine ⟨⟨G,B,.inl ⟨H.first,?_⟩⟩,⟨G,B.flip,.inl ⟨H.last.rev,?_⟩⟩,H.long⟩
  · rcases H.left with V|k
    · rw [dist_comm,G.outer_D B.left V.flip];exact G.gap.le
    exact k.2.ge
  rcases H.right with V|k
  · rw [dist_comm,G.outer_D B.right V.flip];exact G.gap.le
  exact k.2.ge

lemma LowArm.row (F : LowArm X D s t e a u z w) : LowRow X D s t e a u z w :=
  ⟨⟨F.toLowThird,F.base,.inr ⟨F.wing,F.sel.symm⟩⟩,
    ⟨F.toLowThird,F.base.flip,.inl ⟨F.edge.rev,F.long.trans_eq (dist_comm ..)⟩⟩,.inr F.zb⟩

lemma LowLink.leg (H : LowLink X D s t e a u z w) : LowLeg X D s t e a u z := by
  refine ⟨H.toLowThird,H.edge,.inr ⟨H.toLowWing,?_⟩⟩
  by_cases h : a ∈ hubs X D
  · exact Or.inr ⟨H.last,H.interior h⟩
  exact Or.inl (H.tipD_both (mem_sdiff.mpr ⟨H.edge.left,h⟩) H.edge (sign_neg H.sign))

lemma LowLink.row (H : LowLink X D s t e a u z w) : LowRow X D s t e a u z w :=
  ⟨H.leg,H.rev.leg,.inr H.zw⟩

structure LowEntry (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop
    extends LowRow X D s t e a u z w where
  first : dist z a = s → LowFirst X D s t e a u z
  last : dist w u = s → LowFirst X D s t (-e) u a w

lemma LowRow.entry (K : LowRow X D s t e a u z w)
    (hz : z ∈ outer X D s) (hw : w ∈ outer X D s) :
    LowEntry X D s t e a u z w := by
  refine ⟨K,?_,?_⟩
  · exact fun h => (K.small h).first_leg K.other (K.small_value h)
      (by simpa using (K.other.outer_step hw).rev)
  exact fun h => (K.other.small h).first_leg K.rev.other (K.rev.small_value h) (K.outer_step hz).rev

namespace LowEntry
variable (K : LowEntry X D s t e a u z w)
include K

lemma flip : LowEntry X D s t (-e) u a w z :=
  ⟨K.rev,K.last,by rw [neg_neg];exact K.first⟩

lemma unique_left (H : LowEntry X D s t e a u x y) (h : dist z a = dist x a) :
    z = x := by
  rcases K.cases with k|k
  · exact (K.large_step k).rev.unique (H.large_step (h.symm.trans k)).rev
  have h' := h.symm.trans k
  exact (K.small k).first_unique (H.small h') (K.first k) (H.first h')

lemma unique (H : LowEntry X D s t e a u x y)
    (h : dist z a = dist x a) (k : dist w u = dist y u) : z = x ∧ w = y :=
  ⟨K.unique_left H h,K.flip.unique_left H.flip k⟩

end LowEntry
end

section
lemma LowLeg.seat_last (F : LowLeg X D s t e a u z) (H : LowSeat X D s t a z) :
    Tip (active X D) e a u :=
  ((F.inner H.hz).2.resolve_left fun h => F.dir.skew (spin_neg.mp (H.after h))).1

lemma LowLeg.selected (F : LowLeg X D s t e a u z) (H : LowLeg X D s t e a v z)
    (hz : z ∈ lastLayer X D s) : u = v := by
  by_cases k : LowSeat X D s t a z
  · exact (F.seat_last k).unique (H.seat_last k)
  exact ((F.inner hz).2.resolve_right fun h => k h.2).unique
    ((H.inner hz).2.resolve_right fun h => k h.2)

namespace LowRow
variable (K : LowRow X D s t e a u z w)
include K

lemma wing (hz : z ∈ lastLayer X D s) : LowWing X D s t e a u z := (K.inner hz).1

lemma touched (hz : z ∈ lastLayer X D s) : dist z w = t := K.small_value (K.wing hz).za

lemma arm (hz : z ∈ lastLayer X D s) (hw : w ∈ outer X D s) : LowArm X D s t e a u z w := by
  have Z := K.wing hz
  have L : Step (outer X D s) e a w := by simpa using (K.other.outer_step hw).rev
  have haw : dist a w ≤ s := K.cap _ K.xa _ K.xw fun h => K.lt.not_ge
    (K.other.long'.trans (K.two_fan_short K.two_components K.xa K.xu K.xw K.au h))
  have h := K.before_outer hz K.xa K.xu hw Z.za K.au (Z.zu.le.trans K.lt.le) haw K.sign K.dir
    (spin_neg.mp K.other.dir.rot.rot)
  exact ⟨⟨K.toLowThird,hz,K.edge.left,L,Z.za,K.touched hz,h.rot.rot⟩,
    K.edge,K.other.long',(K.inner hz).2.symm⟩

lemma link (hz : z ∈ lastLayer X D s) (hw : w ∈ lastLayer X D s) : LowLink X D s t e a u z w :=
  ⟨K.wing hz,hw,(K.other.inner hw).1.za,K.touched hz⟩

lemma alone (hz : z ∈ lastLayer X D s) (H : LowLeg X D s t f a v z)
    (hvw : dist w v = s) : u = v := by
  rcases K.other.kind with ⟨L,_⟩|⟨W,_⟩
  · have F := K.arm hz L.left
    have hh := F.far_side H.edge (hvw.ge.trans_eq (dist_comm ..))
    obtain rfl := hh.sign_eq H.dir K.sign H.sign
    exact K.selected H hz
  by_contra hn
  exact K.no_corner ⟨K.toTop,K.xa,K.xu,H.xu,hn,K.au,H.au,W.rz,W.za,hvw⟩

lemma free_end (hz : z ∈ lastLayer X D s) (H : LowLeg X D s t f a v z)
    (hf : lowFree X D s t v z) : u = v :=
  K.alone hz H (hf.2 K.xw (K.touched hz))

end LowRow

structure LowExtra (X : Finset Pt) (D s t e : ℝ) (a u z w : Pt) : Prop extends
    LowRow X D s t e a u z w where
  ws : dist w u = s
  later : ¬ LowFirst X D s t (-e) u a w

def lowSpent (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  ∃ e a u w, LowExtra X D s t e a u z w

namespace LowExtra
variable (P : LowExtra X D s t e a u z w)
include P

lemma free : lowFree X D s t u z := (P.rev.lose P.ws P.later).2
lemma solo : z ∈ solos X D s := P.free.1
lemma hz : z ∈ lastLayer X D s := solo_last P.solo
lemma za : dist z a = s := (P.wing P.hz).za
lemma zw : dist z w = t := P.touched P.hz
lemma paid : lowSpent X D s t z := ⟨e,a,u,w,P⟩

lemma tip_end : u ∈ tipsD X D :=
  ((P.rev.cross P.ws P.za).second P.later).2.2

lemma unique (H : LowExtra X D s t f v p z y) : a = v ∧ u = p ∧ e = f ∧ w = y := by
  obtain rfl := simple_unique (solo_simple P.solo) P.xa H.xa P.za H.za
  obtain rfl := P.free_end P.hz H.toLowLeg H.free
  obtain rfl := P.dir.sign_eq H.dir P.sign H.sign
  exact ⟨rfl,rfl,rfl,(P.rev.cross P.ws P.za).second_unique (H.rev.cross H.ws H.za)
    P.later H.later⟩

end LowExtra
end

section
lemma LowWing.no_rev (Z : LowWing X D s t e a u z) (hz : z ∈ solos X D s)
    (L : LowLeg X D s t e u a x) : False := by
  have ht := Z.solo_le hz Z.xa Z.az L.xz L.dir.bc.symm
  exact L.dir.rot.rot.skew (Z.other_side L.xz L.long' ht)

lemma LowLeg.no_opp (F : LowLeg X D s t e a u z) (Z : LowSeat X D s t a z)
    (L : LowLeg X D s t e u a x) : False :=
  (F.inner Z.hz).1.no_rev Z.solo L

lemma LowRow.not_spent (K : LowRow X D s t e a u z w) (hz : z ∈ lastLayer X D s)
    (hu : u ∈ hubs X D) : ¬lowSpent X D s t z := by
  rintro ⟨f,v,p,y,P⟩
  obtain rfl := simple_unique (solo_simple P.solo) K.xa P.xa (K.wing hz).za P.za
  obtain rfl := K.free_end hz P.toLowLeg P.free
  exact (mem_sdiff.mp P.tip_end).2 hu

lemma LowLink.large_pair (K : LowLink X D s t e a u z w) (H : LowRow X D s t e a u p q)
    (hp : dist p a = D) (hq : dist q u = D) : dist p q = t := by
  apply H.value.resolve_left
  intro h
  have P := H.large_step hp
  have Q : Step (outer X D s) e a q := by simpa using (H.other.large_step hq).rev
  have A := H.pin_base H.xa H.xz ((dist_comm ..).trans hp)
  have U := H.pin_base H.xu H.xw ((dist_comm ..).trans hq)
  have hx := K.before A P.ne
  have hy := Q.side P.left A.ne (ne_of_length h K.positive).symm
  have hz := H.outer_trans Q.left H.xw H.xz K.xz hy hx
  have ht := scale_spoke H.pos H.gap (H.base_pin A) K.az h
    (H.minimum H.xa H.xw Q.ne) hx.rev hy.rev hz.rev
  exact K.low.not_ge (ht.trans (K.mate U Q.ne.symm))

lemma LowRow.no_rectangle (K : LowRow X D s t e a u z w)
    (H : LowRow X D s t e a u p q) (A : LowRow X D s t e a u z q)
    (B : LowRow X D s t e a u p w)
    (hz : dist z a = s) (hw : dist w u = s) (hp : dist p a = D) (hq : dist q u = D) : False := by
  have Z := (K.by_seat hz (H.large hp).1).2
  have W := (K.other.by_seat hw (H.other.large hq).1).2
  have U := K.link Z.hz W.hz
  have vp := mem_pin H.xz H.xa hp
  have vq := mem_pin H.xw H.xu hq
  have hzp := K.opposite Z.hz (H.pin_base H.xz H.xa hp).flip hz
  have hwq := K.opposite W.hz (H.pin_base H.xw H.xu hq).flip hw
  have h₀ := twin_radius (active_ne_rest vp (last_rest Z.hz)).symm
    (active_ne_rest vq (last_rest W.hz)).symm U.zw (A.small_value hz)
    ((dist_comm ..).trans (B.rev.small_value hw)) (U.large_pair H hp hq)
  linarith only [h₀,sq_cap hzp.le,sq_cap hwq.le,sq_pos_of_pos K.tpos]
end

section
def lowSide (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  (X ×ˢ X).filter fun m => LowEntry X D s t e a u m.1 m.2

@[simp] lemma mem_lowSide : o ∈ lowSide X D s t e a u ↔ LowEntry X D s t e a u o.1 o.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.xz,h.xw⟩,h⟩⟩

lemma lowSide_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowSide X D s t (-e) u a = (lowSide X D s t e a u).image Prod.swap := by
  ext m
  rw [mem_swap_image,mem_lowSide,mem_lowSide]
  exact ⟨fun h => by simpa using h.flip,fun h => h.flip⟩

lemma lowSide_rev (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    (lowSide X D s t (-e) u a).card = (lowSide X D s t e a u).card := by
  rw [lowSide_flip,card_image_of_injective _ Prod.swap_injective]

def lowChange (X : Finset Pt) (D s t e : ℝ) (a u : Pt) : Prop :=
  ∃ z w p q, LowEntry X D s t e a u z w ∧ LowEntry X D s t e a u p q ∧
    dist z a = s ∧ dist p a = D

lemma LowEntry.same (K : LowEntry X D s t e a u z w) (H : LowEntry X D s t e a u p q)
    (h : ¬lowChange X D s t e a u) : z = p := by
  apply K.unique_left H
  rcases K.cases with k|k <;> rcases H.cases with g|g
  · exact k.trans g.symm
  · exact (h ⟨p,q,z,w,H,K,g,k⟩).elim
  · exact (h ⟨z,w,p,q,K,H,k,g⟩).elim
  exact k.trans g.symm

lemma lowSide_small (h : ¬lowChange X D s t e a u) :
    (lowSide X D s t e a u).card ≤ 2 := by
  apply (card_le_card_of_injOn (fun m : Pt × Pt => dist m.2 u)
    (t:=({s,D} : Finset ℝ)) ?_ ?_).trans
  · exact (card_insert_le ..).trans (by simp)
  · intro m hm
    simp only [mem_coe,mem_insert,mem_singleton]
    exact (mem_lowSide.mp hm).other.cases.symm
  rintro ⟨z,w⟩ hm ⟨p,q⟩ hn he
  have K := mem_lowSide.mp hm
  have H := mem_lowSide.mp hn
  exact Prod.ext (K.same H h) (K.flip.unique_left H.flip he)

lemma lowSide_single (h : ¬lowChange X D s t e a u) (k : ¬lowChange X D s t (-e) u a) :
    (lowSide X D s t e a u).card ≤ 1 := by
  apply card_le_one.mpr
  intro m hm n hn
  have K := mem_lowSide.mp hm
  have H := mem_lowSide.mp hn
  exact Prod.ext (K.same H h) (K.flip.same H.flip k)

lemma lowChange.seat (h : lowChange X D s t e a u) :
    ∃ z w, LowEntry X D s t e a u z w ∧ LowSeat X D s t a z := by
  obtain ⟨z,w,p,q,K,H,k,g⟩ := h
  exact ⟨z,w,K,(K.by_seat k (H.large g).1).2⟩

lemma lowChange.absent (h : lowChange X D s t e a u) :
    (lowSide X D s t e u a).card = 0 := by
  obtain ⟨z,w,K,Z⟩ := h.seat
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun _ hm => K.no_opp Z (mem_lowSide.mp hm).toLowLeg
end

section
lemma lowSide_three (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    (lowSide X D s t e a u).card ≤ 3 := by
  by_cases h : lowChange X D s t e a u
  case neg => exact (lowSide_small h).trans (by decide)
  by_cases k : lowChange X D s t (-e) u a
  case neg => rw [← lowSide_rev];exact (lowSide_small k).trans (by decide)
  obtain ⟨z,i,p,j,K,H,hz,hp⟩ := h
  obtain ⟨w,x,q,y,F,G,hw,hq⟩ := k
  let E : Finset (Pt × Pt) := {(z,w),(p,q),(z,q),(p,w)}
  have sub : lowSide X D s t e a u ⊆ E := by
    rintro ⟨b,c⟩ hm
    have R : LowEntry X D s t e a u b c := mem_lowSide.mp hm
    have l : b = z ∨ b = p :=
      R.cases.symm.imp (fun h => R.unique_left K (h.trans hz.symm))
        (fun h => R.unique_left H (h.trans hp.symm))
    have r : c = w ∨ c = q :=
      R.other.cases.symm.imp (fun h => R.flip.unique_left F (h.trans hw.symm))
        (fun h => R.flip.unique_left G (h.trans hq.symm))
    rcases l with rfl|rfl <;> rcases r with rfl|rfl <;> simp [E]
  by_contra! hr
  have four : E.card ≤ 4 := by
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    exact (card_insert_le ..).trans (by simp)
  have eq := eq_of_subset_of_card_le sub (four.trans hr)
  have all : ∀ b c, (b,c) ∈ E → LowRow X D s t e a u b c := by
    intro b c h
    rw [← eq] at h
    exact (mem_lowSide.mp h).toLowRow
  exact (all z w (by simp [E])).no_rectangle (all p q (by simp [E]))
    (all z q (by simp [E])) (all p w (by simp [E])) hz hw hp hq

def lowGift (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  ∃ z w, LowEntry X D s t e a u z w ∧ LowSeat X D s t a z ∧ ¬lowSpent X D s t z

lemma lowGift.pos (h : lowGift X D s t e a u) : 0 < (lowSide X D s t e a u).card := by
  obtain ⟨z,w,K,_⟩ := h
  exact card_pos.mpr ⟨(z,w),mem_lowSide.mpr K⟩

lemma lowChange.gift (h : lowChange X D s t e a u) (k : lowChange X D s t (-e) u a) :
    lowGift X D s t e a u := by
  obtain ⟨z,w,K,Z⟩ := h.seat
  obtain ⟨b,c,H,W⟩ := k.seat
  exact ⟨z,w,K,Z,K.not_spent Z.hz W.hub⟩

def lowCost (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  2 * (lowSide X D s t e a u).card - flagN (lowGift X D s t e a u) -
    flagN (lowGift X D s t (-e) u a)

lemma lowCost_rev (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCost X D s t (-e) u a = lowCost X D s t e a u := by
  unfold lowCost
  rw [lowSide_rev,neg_neg]
  omega

lemma lowCost_eq (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    2 * (lowSide X D s t e a u).card = lowCost X D s t e a u +
      flagN (lowGift X D s t e a u) + flagN (lowGift X D s t (-e) u a) := by
  unfold lowCost
  have l : flagN (lowGift X D s t e a u) ≤ (lowSide X D s t e a u).card := by
    unfold flagN
    split
    · exact lowGift.pos (by assumption)
    exact Nat.zero_le _
  have r : flagN (lowGift X D s t (-e) u a) ≤ (lowSide X D s t e a u).card := by
    rw [← lowSide_rev]
    unfold flagN
    split
    · exact lowGift.pos (by assumption)
    exact Nat.zero_le _
  omega
end
end

end
end Erdos132.First
