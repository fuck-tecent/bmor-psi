import Mathlib
import Conjectures.Erdos.P132.Finite08
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
lemma circle_last (ha : 0 < r) (hl : 0 < l) (hax : dist a x = r)
    (haz : dist a z = r) (hay : dist a y = r) (hau : dist a u = r)
    (hzy : dist z y = l) (hzu : dist z u = l)
    (hxz : dist x z ≤ r) (hy : dist x y ≤ dist x z) (hu : dist x u ≤ dist x z) : y = u := by
  by_contra hn
  obtain ⟨he,hf⟩ := diam_side hn (ne_of_length haz ha) hay hau hzy hzu
  have h₁ := coord_dot a z y x
  have h₂ := coord_dot a z u x
  rw [he,hf,haz] at h₁
  rw [haz] at h₂
  have hj := along_eq a z u
  rw [haz,hau,hzu] at hj
  have hk := along_eq a z x
  have hh := along_eq a y x
  have hi := along_eq a u x
  rw [haz,hax,dist_comm z x] at hk
  rw [hay,hax,dist_comm y x] at hh
  rw [hau,hax,dist_comm u x] at hi
  have hp := strict_along (hxz.trans_eq hax.symm) (ne_of_length haz ha)
  rw [show along a x z = along a z x by exact real_inner_comm _ _] at hp
  have h₃ : 2*along a z x ≤ along a y x+along a u x := by
    linarith only [hh,hk,hi,sq_cap hy,sq_cap hu]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg r),
    mul_pos (sq_pos_of_pos hl) hp,congrArg (fun w => w*along a z x) hj]

lemma arc_forest {W : Finset Pt} (hr : 0 < r) (hl : 0 < l) (hw : W.Nonempty)
    (h : ∀ x ∈ W, dist a x = r) (hd : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ r) :
    distMult W l < W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    obtain ⟨x,hx⟩ := hw
    obtain ⟨z,hz,hm⟩ := exists_max_image W (dist x) ⟨x,hx⟩
    rw [mult_add hz hl]
    by_cases hn : (W.erase z).Nonempty
    · have hh := ih _ (erase_ssubset hz) hn
        (fun _ hy => h _ (mem_erase.mp hy).2)
        (fun _ hy _ hu => hd _ (mem_erase.mp hy).2 _ (mem_erase.mp hu).2)
      have he : (shell (W.erase z) z l).card ≤ 1 := by
        apply card_le_one.mpr
        intro y hy u hu
        obtain ⟨hy,hzy⟩ := mem_shell.mp hy
        obtain ⟨hu,hzu⟩ := mem_shell.mp hu
        replace hy := (mem_erase.mp hy).2
        replace hu := (mem_erase.mp hu).2
        exact circle_last hr hl (h _ hx) (h _ hz) (h _ hy) (h _ hu) hzy hzu
          (hd _ hx _ hz) (hm _ hy) (hm _ hu)
      have := card_erase_add_one hz
      omega
    rw [not_nonempty_iff_eq_empty.mp hn,empty_mult hl (by simp)]
    simpa [shell] using card_pos.mpr (show W.Nonempty from ⟨z,hz⟩)

lemma partition_arcs {A W : Finset Pt} (hr : 0 < r) (hl : 0 < l)
    (hd : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ r)
    (hc : ∀ x ∈ W, ∀ y ∈ W, dist x y = l →
      ∃ a ∈ A, dist a x = r ∧ dist a y = r) :
    distMult W l + (linked A W r).card ≤ betweenCount A W r := by
  let f := fun a => links (shell W a r) (shell W a r) l
  have hu : links W W l ⊆ (linked A W r).biUnion f := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,hxy⟩ := mem_links.mp he
    obtain ⟨a,ha,hax,hay⟩ := hc x hx y hy hxy
    exact mem_biUnion.mpr ⟨a,mem_linked.mpr ⟨ha,x,hx,hax⟩,
      mem_links.mpr ⟨mem_shell.mpr ⟨hx,hax⟩,mem_shell.mpr ⟨hy,hay⟩,hxy⟩⟩
  have hh := (card_le_card hu).trans card_biUnion_le
  have hi : (∑ a ∈ linked A W r, (f a).card) + (∑ _ ∈ linked A W r, 2) ≤
      ∑ a ∈ linked A W r, 2*(shell W a r).card := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨_,x,hx,hax⟩ := mem_linked.mp ha
    have hk := arc_forest hr hl (W:=shell W a r) ⟨x,mem_shell.mpr ⟨hx,hax⟩⟩
      (fun _ hy => (mem_shell.mp hy).2)
      (fun _ hy _ hu => hd _ (shell_sub hy) _ (shell_sub hu))
    unfold f
    rw [links_twice _ hl]
    omega
  rw [links_twice _ hl] at hh
  rw [sum_const,smul_eq_mul,← mul_sum] at hi
  rw [between_restrict,betweenCount]
  omega
end

section
def tightMarks (X C : Finset Pt) (D l : ℝ) := linked C (rest X D) l

lemma tight_sub : tightMarks X C D l ⊆ C := linked_sub

lemma SmallGap.shared (S : SmallGap X D s l)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hxa : dist x a = D) (hyb : dist y b = D) (hxy : dist x y = l) :
    dist x b = D ∨ dist y a = D := by
  by_contra! hh
  exact diameter_clash S.separated hxy (S.bound _ ha _ hb) hxa hyb
    (S.cap _ hx _ hb hh.1) (S.cap _ hy _ ha hh.2)

lemma Top.separate_rest (T : Top X D s) (hl : l < D-s) (hx : x ∈ active X D)
    (hy : y ∈ rest X D) : dist x y ≠ l := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp hx
  intro h
  linarith only [hxa,h,hl,T.rest_limit hy ha,dist_triangle x y a]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma tight_in (M : Minimal X l) (ha : a ∈ tightMarks X C D l)
    (P : Spoke X C D s a b c) :
    ∃ z ∈ rim X D s, Inset X C D s s a b c z ∧ dist a z = l := by
  obtain ⟨_,z,hz,e⟩ := mem_linked.mp ha
  obtain ⟨F,_⟩ := P.must_mark (rest_sub hz) (e.symm ▸ G.thin M)
  exact ⟨z,mem_rim.mpr ⟨hz,mem_pin (rest_sub hz) P.xb F.zb⟩,F,e⟩

lemma tight_marked (M : Minimal X l) : tightMarks X C D l ⊆ wheelMarks X C D s := by
  intro a ha
  obtain ⟨_,_,P⟩ := G.spoke (tight_sub ha)
  obtain ⟨_,hz,F,_⟩ := G.tight_in M ha P
  exact F.mark (rim_sub hz)

lemma same_tight (M : Minimal X l) (ha : a ∈ tightMarks X C D l)
    (hb : b ∈ tightMarks X C D l) : opening C D a = opening C D b := by
  obtain ⟨p,q,P⟩ := G.spoke (tight_sub ha)
  obtain ⟨u,v,Q⟩ := G.spoke (tight_sub hb)
  obtain ⟨x,hx,F,ex⟩ := G.tight_in M ha P
  obtain ⟨y,hy,J,ey⟩ := G.tight_in M hb Q
  have h := corner_sq P.ne (ne_of_length ex M.pos) P.ab P.ac F.zb F.zc
  have k := corner_sq Q.ne (ne_of_length ey M.pos) Q.ab Q.ac J.zb J.zc
  rw [ex] at h
  rw [ey] at k
  exact P.angle_eq Q (offset_unique M.pos h k dist_nonneg dist_nonneg)

lemma leaf_minimum (M : Minimal X l) :
    distMult (leaves X C D) l + (branched X C D).card ≤ (leaves X C D).card := by
  rw [← G.leaf_count]
  refine partition_arcs G.pos M.pos
    (fun _ hx _ hy => G.bound _ (active_sub (leaf_sub hx)) _ (active_sub (leaf_sub hy))) ?_
  intro x hx y hy e
  obtain ⟨a,ha,hxa⟩ := G.partner (leaf_sub hx)
  obtain ⟨b,hb,hyb⟩ := G.partner (leaf_sub hy)
  rcases (G.minimal_gap M).shared (G.sub ha) (G.sub hb)
      (active_sub (leaf_sub hx)) (active_sub (leaf_sub hy)) hxa hyb e with h|h
  · exact ⟨b,hb,(dist_comm _ _).trans h,(dist_comm _ _).trans hyb⟩
  exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans h⟩

lemma min_total (M : Minimal X l) :
    X.card < distMult (rest X D) l + (tightMarks X C D l).card +
      (leaves X C D).card + saving X C D s l := by
  have h : X.card < distMult (active X D) l + distMult (rest X D) l +
      betweenCount (active X D) (rest X D) l :=
    (M.many G.toTop).trans_eq (split_mult active_sub M.pos)
  rw [G.short_inside M] at h
  have := G.leaf_minimum M
  unfold saving
  split
  · rw [between_sum _ _ _ _ G.pin,between_restrict C] at h
    have hh : betweenCount (leaves X C D) (rest X D) l ≤ (leaves X C D).card := by
      simpa using bound_between (fun _ hx => (G.minimal_gap M).one (leaf_sub hx))
    have hk : betweenCount (tightMarks X C D l) (rest X D) l ≤ (tightMarks X C D l).card := by
      simpa using bound_between (fun _ hx => (G.minimal_gap M).one (G.pin (tight_sub hx)))
    unfold tightMarks leaves at *
    omega
  rename_i hl
  have he : betweenCount (active X D) (rest X D) l = 0 := by
    apply sum_eq_zero
    intro x hx
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    exact G.separate_rest (lt_of_not_ge hl) hx (shell_sub hy) (mem_shell.mp hy).2
  omega

end Wheel
end

section
lemma along_lower (x a b : Pt) : -(dist x a * dist x b) ≤ along x a b := by
  have h : |along x a b| ≤ dist x a*dist x b :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg dist_nonneg dist_nonneg)).mp
      (by rw [sq_abs,mul_pow];linarith only [coords x a b,sq_nonneg (turn x a b)])
  exact (abs_le.mp h).1

lemma along_upper (x a b : Pt) : along x a b ≤ dist x a * dist x b := by
  exact (le_abs_self _).trans <| (sq_le_sq₀ (abs_nonneg _) (mul_nonneg dist_nonneg dist_nonneg)).mp
    (by rw [sq_abs,mul_pow];linarith only [coords x a b,sq_nonneg (turn x a b)])

lemma along_commute (x a b : Pt) : along x a b = along x b a := real_inner_comm _ _

lemma dot_sign_aux {U V w : ℝ} (hl : 0 < l) (ht : l < t) (hr' : l ≤ r) (hd : D^2 < t^2+r^2-t*l) (ha' : D^2 < t^2+r^2-r*l)
    (hu : l^2 ≤ 2*U) (hu' : U ≤ l*t) (hv : 2*V ≤ l^2+w^2-r^2)
    (hw : w ≤ r) (hw' : r-l ≤ w) :
    2*U*V < l^2*(t^2+w^2-D^2) := by
  have hp := sub_pos.mpr hd
  have ha := mul_pos (sq_pos_of_pos hl) hp
  rcases le_total 0 V with h|h
  · have hs := (sq_le_sq₀ ((sub_nonneg.mpr hr').trans hw') (hl.le.trans hr')).mpr hw
    linarith only [ha,mul_le_mul_of_nonneg_right hu' h,
      mul_le_mul_of_nonneg_left hv (mul_pos hl (hl.trans ht)).le,
      mul_nonneg (mul_pos hl (sub_pos.mpr ht)).le (sub_nonneg.mpr hs)]
  have hs := (sq_le_sq₀ (sub_nonneg.mpr hr') ((sub_nonneg.mpr hr').trans hw')).mpr hw'
  linarith only [mul_le_mul_of_nonpos_right hu h,mul_le_mul_of_nonneg_left hv (sq_nonneg l),
    mul_le_mul_of_nonneg_left hs (sq_nonneg l),
    mul_pos (sq_pos_of_pos hl) (sub_pos.mpr ha')]

lemma contact_dot (hl : 0 < l) (ht : l < t) (hr : l ≤ r)
    (hd : D^2 < t^2+r^2-t*l) (hd' : D^2 < t^2+r^2-r*l)
    (hxy : dist x y = l) (hxp : dist x p = t) (hyp : dist y p ≤ t)
    (hxf : dist x a ≤ r) (hyf : dist y a = r) (hpf : dist p a ≤ D) :
    0 < turn x y p * turn x y a := by
  have h := coord_dot x y p a
  have hp := along_eq x y p
  have hf := along_eq x y a
  have hk := along_eq x p a
  have hh := along_upper x y p
  rw [hxy] at h
  rw [hxy,hxp] at hp hh
  rw [hxy,hyf] at hf
  rw [hxp] at hk
  have hu := dot_sign_aux hl ht hr hd hd'
    (show l^2 ≤ 2*along x y p by linarith only [hp,sq_cap hyp]) hh hf.le hxf
    (show r-l ≤ dist x a by linarith only [dist_triangle y x a,dist_comm y x,hxy,hyf])
  linarith only [h,hu,congrArg (fun v => l^2*v) hk,
    mul_le_mul_of_nonneg_left (sq_cap hpf) (sq_nonneg l)]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real

section
lemma bend_add_signed (he : e^2 = 1) (h : 0 < e*turn x a b)
    (k : 0 < e*turn x b c) (j : 0 < e*turn x a c) :
    bend x a b + bend x b c = bend x a c := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · simp only [one_mul] at *
    exact bend_sum h k j
  rw [neg_one_mul,← turn_swap] at h k j
  rw [bend_rev x a b,bend_rev x b c,bend_rev x a c,add_comm]
  exact bend_sum k h j

lemma angle_pos_signed (he : e^2 = 1) (h : 0 < e*turn x a b) : 0 < bend x a b := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · rw [one_mul] at h
    exact (bend_strict h).1
  rw [neg_one_mul,← turn_swap] at h
  rw [bend_rev];exact (bend_strict h).1

lemma ray_order (he : e^2 = 1) (h : 0 < e*turn x z y)
    (k : 0 < e*turn x y a) (j : 0 < e*turn x z a)
    (hx : dist x y = dist x z) : dist y a < dist z a := by
  have ht := bend_add_signed he h k j
  have hb := cos_lt_cos_of_nonneg_of_le_pi (bend_pos0 x y a) (bend_pi x z a)
    (show bend x y a < bend x z a by linarith only [ht,angle_pos_signed he h])
  have hp : x ≠ z ∧ x ≠ a := by
    rcases (right_ne_zero_of_mul j.ne').lt_or_gt with h|h
    · obtain ⟨h₁,h₂,h₃⟩ := positive_turn_ne (turn_of_neg h)
      exact ⟨h₁.symm,h₃⟩
    obtain ⟨h₁,h₂,_⟩ := positive_turn_ne h
    exact ⟨h₁,h₂⟩
  have hc := bend_cos x y a
  have hd := bend_cos x z a
  have hf := along_eq x y a
  rw [hx] at hc hf
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [hc,hd,hf,along_eq x z a,mul_lt_mul_of_pos_right hb
    (mul_pos (dist_pos.mpr hp.1) (dist_pos.mpr hp.2))]

def rayWeight (x p a y : Pt) (l : ℝ) :=
  2*dist x a*along x p y + l*along x a y

lemma ray_weight_nonneg (hl : 0 < l) (hxy : dist x y = l) (hyp : dist y p ≤ dist x p) :
    0 ≤ rayWeight x p a y l := by
  have h := along_eq x p y
  have k := along_lower x a y
  rw [dist_comm p y,hxy] at h
  rw [hxy] at k
  have hh : l^2 ≤ 2*along x p y := by linarith only [h,sq_cap hyp]
  unfold rayWeight
  linarith only [mul_le_mul_of_nonneg_left hh (dist_nonneg (x:=x) (y:=a)),
    mul_le_mul_of_nonneg_left k hl.le]

lemma ray_weight_pos (hl : 0 < l) (hr : l < r) (hxp : dist x p = t)
    (hpf : dist p a ≤ D) (hx : r-l ≤ dist x a)
    (hd : D^2 < t^2+r^2-r*l) : 0 < rayWeight x p a a l := by
  have hh := along_eq x p a
  rw [hxp] at hh
  have hp := (sub_pos.mpr hr).trans_le hx
  have ht := (sq_le_sq₀ (sub_pos.mpr hr).le hp.le).mpr hx
  unfold rayWeight
  rw [along_last]
  have h : 0 < 2*along x p a + l*dist x a := by
    linarith only [hh,hd,sq_cap hpf,ht,mul_le_mul_of_nonneg_left hx hl.le]
  linarith only [mul_pos hp h]

lemma ray_farther (hl : 0 < l) (he : e^2 = 1) (hxy : dist x y = l)
    (hxz : dist x z = l) (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (hp : 0 < rayWeight x p a a l) (h : 0 < e*turn x z y) (k : 0 < e*turn x y a) :
    dist y a < dist z a := by
  have hd : e*turn x z y * rayWeight x p a a l + e*turn x y a * rayWeight x p a z l =
      e*turn x z a * rayWeight x p a y l := by
    unfold rayWeight
    linear_combination 2*e*dist x a * area_relation x p z y a + e*l * area_relation x a z y a
  have hh := add_pos_of_pos_of_nonneg (mul_pos h hp)
    (mul_nonneg k.le (ray_weight_nonneg (a:=a) hl hxz hzp))
  rw [hd] at hh
  exact ray_order he h k (pos_of_mul_pos_left hh (ray_weight_nonneg hl hxy hyp)) (hxy.trans hxz.symm)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
lemma transfer_sign {u v : ℝ} (he : e^2 = 1) (hu : 0 < e*u) (h : 0 < u*v) : 0 < e*v := by
  apply pos_of_mul_pos_left _ hu.le
  rw [mul_mul_mul_comm,← sq,he,one_mul,mul_comm]
  exact h

lemma signed_product {u v : ℝ} (he : e^2 = 1) (hu : 0 < e*u) (hv : 0 < e*v) : 0 < u*v := by
  have h := mul_pos hu hv
  rwa [mul_mul_mul_comm,← sq,he,one_mul] at h

lemma same_side_ne (hl : 0 < l) (hxy : dist x y = l) (hxz : dist x z = l)
    (hp : 0 < turn x y p * turn x z p) (hn : y ≠ z) : turn x y z ≠ 0 := by
  intro h
  have hh := coords x y z
  rw [hxy,hxz,h] at hh
  have he : along x y z = l^2 ∨ along x y z = -(l^2) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hh])
  rcases he with h'|h'
  · have hh := along_eq x y z
    rw [hxy,hxz,h'] at hh
    linarith only [hh,sq_pos_of_pos (dist_pos.mpr hn)]
  have hk := coord_cross x y z p
  rw [h,hxy,h'] at hk
  have ht : turn x y p = -turn x z p := by
    apply mul_left_cancel₀ (sq_pos_of_pos hl).ne'
    linarith only [hk]
  rw [ht] at hp
  linarith only [hp,sq_nonneg (turn x z p)]

lemma closer_signed (_hl : 0 < l) (hp : dist x p = l) (hq : dist x q = l)
    (_hn : p ≠ q) (he : e^2 = 1) (h : 0 < e*turn x p q)
    (hs : 0 < turn x y p * turn x y q) (hy : dist y p ≤ dist y q) :
    0 < e*turn x y p := by
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl; norm_num at he)
    (left_ne_zero_of_mul hs.ne')).lt_or_gt with h'|h'
  · have hk := transfer_sign (sign_neg he) (show 0 < -e*turn x y p by simpa using h') hs
    rw [neg_mul,← mul_neg,← turn_swap] at hk
    have hj : 0 < e*turn x p y := by rwa [turn_swap,mul_neg,neg_pos]
    have hh := ray_order he h hk hj (hq.trans hp.symm)
    rw [dist_comm q y,dist_comm p y] at hh
    exact (hh.not_ge hy).elim
  exact h'

lemma two_signed {W : Finset Pt} (R : Pt → ℝ → Prop)
    (hex : ∀ y ∈ W, ∃ e, e^2 = 1 ∧ R y e)
    (hu : ∀ y ∈ W, ∀ z ∈ W, ∀ e : ℝ, e^2 = 1 → R y e → R z e → y = z) :
    W.card ≤ 2 := by
  refine le_trans (relation_bound (T:=({(1:ℝ),-1} : Finset ℝ)) R ?_ ?_) card_le_two
  · intro y hy
    obtain ⟨e,he,h⟩ := hex y hy
    exact ⟨e,by simpa using sq_eq_one_iff.mp he,h⟩
  intro y hy z hz e he
  exact hu y hy z hz e (sq_eq_one_iff.mpr (by simpa using he))
end

section
def innerCorners (X C : Finset Pt) (D s t : ℝ) := heavy (unused X D s) C t
def boundaryPts (X C : Finset Pt) (D s t : ℝ) := rim X D s ∪ innerCorners X C D s t

lemma innerCorners_sub : innerCorners X C D s t ⊆ unused X D s := heavy_sub
lemma boundary_sub : boundaryPts X C D s t ⊆ rest X D :=
  union_subset rim_sub (innerCorners_sub.trans unused_sub)

def LowAngle (s t l : ℝ) := s^2-t^2+l^2 ≤ Real.sqrt 3*s*l

lemma Wheel.width_min (G : Wheel X C D s) (M : Minimal X l) : 4*l < 5*(D-s) := by
  obtain ⟨_,_,_,_,_,F,hz,_,_⟩ := G.marked_edge
  obtain ⟨p,q,R,h⟩ := F.radial
  linarith only [R.short,h,M.le F.xa (rest_sub hz) (active_ne_rest (G.pin F.ha) hz)]

lemma Wheel.narrow_min (G : Wheel X C D s) (H : Third X D s t) (M : Minimal X l) :
    l < t := by linarith only [G.three_fifths H,G.width_min M,G.four_fifths,G.pos]

lemma Wheel.no_shared_corner (G : Wheel X C D s) (H : Third X D s t) (M : Minimal X l)
    (low : LowAngle s t l) (hy : y ∈ rest X D) (hx : x ∈ rest X D)
    (hp : p ∈ C) (hq : q ∈ C) (hn : p ≠ q) (hxp : dist x p = t) (hxq : dist x q = t)
    (hyp : dist y p = s) (hyq : dist y q = s) : False := by
  have hxy : x ≠ y := by rintro rfl; exact H.lt.ne (hxp.symm.trans hyp)
  have hh := corner_sq hn hxy hxp hxq hyp hyq
  obtain ⟨_,F⟩ := G.double G.close (G.rest_disks hy) hp hq hn hyp hyq
  have h := F.width_lt.trans (G.close.wide G.toTop)
  have hl := M.le (rest_sub hx) (rest_sub hy) hxy
  have hr : (1.5:ℝ) ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have h₁ : 0 < Real.sqrt 3*s - (dist x y+l) := by
    linarith only [mul_le_mul_of_nonneg_right hr G.positive.le,G.below_third H hx hy,H.lt,
      G.width_min M,G.four_fifths,G.pos]
  have h₂ : s^2-t^2+dist x y^2 ≤ Real.sqrt 3*s*dist x y := by
    unfold LowAngle at low
    linarith only [low,mul_nonneg h₁.le (sub_nonneg.mpr hl)]
  have h₃ := (sq_le_sq₀ (add_nonneg
    (sub_nonneg.mpr ((sq_le_sq₀ H.tpos.le G.positive.le).mpr H.lt.le))
    (sq_nonneg _)) (show 0 ≤ Real.sqrt 3*s*dist x y by have := G.positive;positivity)).mpr h₂
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₃
  linarith only [hh,h₃,mul_lt_mul_of_pos_right ((sq_lt_sq₀ dist_nonneg G.positive.le).mpr h)
    (sq_pos_of_pos (dist_pos.mpr hxy))]

structure TwoLayers (X C : Finset Pt) (D s t l : ℝ) : Prop extends Wheel X C D s where
  H : Third X D s t
  M : Minimal X l
  low : LowAngle s t l
  scale : D^2 < 2*t^2-t*l

namespace TwoLayers
variable (L : TwoLayers X C D s t l)
include L

lemma short : l < t := L.narrow_min L.H L.M

lemma scale_at {w : ℝ} (hr : t ≤ r) (hw : t ≤ w) : D^2 < r^2+w^2-r*l := by
  have h₁ := (sq_le_sq₀ L.H.tpos.le (L.H.tpos.le.trans hw)).mpr hw
  linarith only [L.scale,h₁,mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ r+t-l by linarith only [L.short,L.H.tpos,hr])]

lemma dot {w : ℝ} (hr : t ≤ r) (hw : t ≤ w)
    (hp : p ∈ C) (ha : a ∈ C) (hxy : dist x y = l) (hxp : dist x p = r)
    (hyp : dist y p ≤ r) (hxa : dist x a ≤ w) (hya : dist y a = w) :
    0 < turn x y p * turn x y a :=
  contact_dot L.M.pos (L.short.trans_le hr) (L.short.le.trans hw)
    (L.scale_at hr hw) (by linarith only [L.scale_at hw hr]) hxy hxp hyp hxa hya
    (L.bound _ (L.sub hp) _ (L.sub ha))

end TwoLayers
end

section
namespace TwoLayers
variable (L : TwoLayers X C D s t l)
include L

lemma available (hx : x ∈ rest X D) (hy : y ∈ rest X D) (ha : a ∈ C) (hb : b ∈ C)
    (hn : a ≠ b) (hya : dist y a = t) (hyb : dist y b = t) :
    dist x a ≤ t ∨ dist x b ≤ t := by
  by_contra! hh
  exact L.no_shared_corner L.H L.M L.low hx hy ha hb hn hya hyb
    (L.H.next (rest_sub hx) (L.sub ha) (L.rest_limit hx (L.sub ha)) hh.1)
    (L.H.next (rest_sub hx) (L.sub hb) (L.rest_limit hx (L.sub hb)) hh.2)

lemma dot_both (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hp : p ∈ C)
    (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b)
    (hxp : t ≤ dist x p) (_hx' : InDisks C (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hya : dist y a = t) (hyb : dist y b = t)
    (hxy : dist x y = l) :
    0 < turn x y p * turn x y a := by
  by_cases h : dist x a ≤ t
  · exact L.dot hxp le_rfl hp ha hxy rfl hyp h hya
  have hxa := L.H.next (rest_sub hx) (L.sub ha) (L.rest_limit hx (L.sub ha)) (lt_of_not_ge h)
  have hxb := (L.available hx hy ha hb hn hya hyb).resolve_left h
  have hyx := (dist_comm _ _).trans hxy
  have h₁ := L.dot le_rfl hxp hb hp hyx hyb hxb hyp rfl
  have h₂ := L.dot le_rfl L.H.lt.le hb ha hyx hyb hxb (hya.trans_le L.H.lt.le) hxa
  rw [turn_rev y x b,turn_rev y x p,neg_mul_neg] at h₁
  rw [turn_rev y x b,turn_rev y x a,neg_mul_neg] at h₂
  obtain ⟨e,he,hb'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
  exact signed_product he (transfer_sign he hb' h₁) (transfer_sign he hb' h₂)

lemma point_contact (hy : y ∈ boundaryPts X C D s t) :
    (∃ a ∈ C, dist y a = s) ∨
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ dist y a = t ∧ dist y b = t := by
  rcases mem_union.mp hy with h|h
  · obtain ⟨a,ha,e⟩ := L.dry.contact h
    exact Or.inl ⟨a,L.center_sub ha,(dist_comm _ _).trans e⟩
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (mem_heavy.mp h).2
  exact Or.inr ⟨a,shell_sub ha,b,shell_sub hb,hne,(mem_shell.mp ha).2,(mem_shell.mp hb).2⟩

lemma support_side (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X C D s t) (hp : p ∈ C)
    (hxp : t ≤ dist x p) (hx' : InDisks C (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hxy : dist x y = l) : turn x y p ≠ 0 := by
  rcases L.point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact left_ne_zero_of_mul
      (L.dot hxp L.H.lt.le hp ha hxy rfl hyp (L.rest_limit hx (L.sub ha)) e).ne'
  exact left_ne_zero_of_mul
    (L.dot_both hx (boundary_sub hy) hp ha hb hn hxp hx' hyp hya hyb hxy).ne'

lemma far_contact {w : ℝ} (he : e^2 = 1) (hp : p ∈ C) (ha : a ∈ C)
    (hr : t ≤ dist x p) (hw : t ≤ w) (hya : dist y a = w)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < turn x y p*turn x y a) (h₁ : 0 < e*turn x y p)
    (h₂ : 0 < e*turn x z y) : w < dist z a := by
  have hh := ray_weight_pos L.M.pos (L.short.trans_le hw) rfl (L.bound _ (L.sub hp) _ (L.sub ha))
    (show w-l ≤ dist x a by linarith only [hya,dist_triangle y x a,hxy,dist_comm y x])
    (by linarith only [L.scale_at hw hr])
  exact hya.symm.trans_lt (ray_farther L.M.pos he hxy hxz hyp hzp hh h₂ (transfer_sign he h₁ h))

lemma extreme (he : e^2 = 1) (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X C D s t)
    (hz : z ∈ rest X D) (hp : p ∈ C)
    (hxp : t ≤ dist x p) (hx' : InDisks C (dist x p) x)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h₁ : 0 < e*turn x y p) (h₂ : 0 < e*turn x z y) : False := by
  rcases L.point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact (L.rest_limit hz (L.sub ha)).not_gt
      (L.far_contact he hp ha hxp L.H.lt.le e hxy hxz hyp hzp
        (L.dot hxp L.H.lt.le hp ha hxy rfl hyp (L.rest_limit hx (L.sub ha)) e) h₁ h₂)
  have hu := boundary_sub hy
  have h₃ := L.far_contact he hp ha hxp le_rfl hya hxy hxz hyp hzp
    (L.dot_both hx hu hp ha hb hn hxp hx' hyp hya hyb hxy) h₁ h₂
  have h₄ := L.far_contact he hp hb hxp le_rfl hyb hxy hxz hyp hzp
    (L.dot_both hx hu hp hb ha hn.symm hxp hx' hyp hyb hya hxy) h₁ h₂
  exact (L.available hz hu ha hb hn hya hyb).elim h₃.not_ge h₄.not_ge

end TwoLayers
end

section
namespace TwoLayers
variable (L : TwoLayers X C D s t l)
include L

lemma single_side (he : e^2 = 1) (hx : x ∈ rest X D) (hp : p ∈ C)
    (hxp : t ≤ dist x p) (hx' : InDisks C (dist x p) x)
    (hy : y ∈ shell (boundaryPts X C D s t) x l)
    (hz : z ∈ shell (boundaryPts X C D s t) x l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < e*turn x y p) (k : 0 < e*turn x z p) : y = z := by
  by_contra hn
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have hh := same_side_ne L.M.pos hxy hxz (signed_product he h k) hn
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hh).lt_or_gt with hu|hu
  · exact L.extreme he hx hy (boundary_sub hz) hp hxp hx' hxy hxz hyp hzp h
      (by rwa [turn_swap,mul_neg,neg_pos])
  exact L.extreme he hx hz (boundary_sub hy) hp hxp hx' hxz hxy hzp hyp k hu

lemma first_two {W : Finset Pt} (hx : x ∈ rest X D) (hp : p ∈ C)
    (hxp : t ≤ dist x p) (hx' : InDisks C (dist x p) x)
    (hs : W ⊆ shell (boundaryPts X C D s t) x l)
    (hd : ∀ y ∈ W, dist y p ≤ dist x p) : W.card ≤ 2 := by
  apply two_signed (fun y e => 0 < e*turn x y p)
  · intro y hy
    obtain ⟨hy',hxy⟩ := mem_shell.mp (hs hy)
    exact dir_of_ne (L.support_side hx hy' hp hxp hx' (hd _ hy) hxy)
  intro y hy z hz e he h k
  exact L.single_side he hx hp hxp hx' (hs hy) (hs hz) (hd _ hy) (hd _ hz) h k

lemma rim_two (hx : x ∈ rim X D s) :
    (shell (boundaryPts X C D s t) x l).card ≤ 2 := by
  obtain ⟨p,hp,hpx⟩ := L.dry.contact hx
  have hxp := (dist_comm _ _).trans hpx
  exact L.first_two (rim_sub hx) (L.center_sub hp) (L.H.lt.le.trans_eq hxp.symm)
    (by rw [hxp];exact L.rest_disks (rim_sub hx)) (Subset.refl _)
    (fun _ hy => (L.rest_limit (boundary_sub (shell_sub hy))
      (L.sub (L.center_sub hp))).trans_eq hxp.symm)

lemma side_contacts (hx : x ∈ unused X D s) (hy : y ∈ boundaryPts X C D s t)
    (hp : p ∈ C) (hq : q ∈ C) (hxp : dist x p = t) (hxq : dist x q = t)
    (hyp : dist y p ≤ t) (hxy : dist x y = l) : 0 < turn x y p * turn x y q := by
  have hq' := L.H.unused_le hx (L.sub hq)
  by_cases h : dist y q ≤ t
  · obtain ⟨a,ha,hya⟩ : ∃ a ∈ C, t ≤ dist y a := by
      rcases L.point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,_,_,e,_⟩
      · exact ⟨a,ha,L.H.lt.le.trans_eq e.symm⟩
      exact ⟨a,ha,e.ge⟩
    have hh := (L.H.unused_le hx (L.sub ha)).trans hya
    have h₁ := L.dot le_rfl hya hp ha hxy hxp hyp hh rfl
    have h₂ := L.dot le_rfl hya hq ha hxy hxq h hh rfl
    obtain ⟨e,he,h'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
    exact signed_product he h' (transfer_sign he (transfer_sign he h' h₁) (by rw [mul_comm]; exact h₂))
  have he := L.H.next (rest_sub (boundary_sub hy)) (L.sub hq)
    (L.rest_limit (boundary_sub hy) (L.sub hq)) (lt_of_not_ge h)
  exact L.dot le_rfl L.H.lt.le hp hq hxy hxp hyp (hq'.trans L.H.lt.le) he

lemma nearest_one (hx : x ∈ unused X D s) (hp : p ∈ C) (hq : q ∈ C)
    (hn : p ≠ q) (hxp : dist x p = t) (hxq : dist x q = t) :
    ((shell (boundaryPts X C D s t) x l).filter (fun y => dist y p ≤ dist y q)).card ≤ 1 := by
  have ht : turn x p q ≠ 0 := by
    intro h
    have hh := coords x p q
    have he := along_eq x p q
    rw [hxp,hxq,h] at hh
    rw [hxp,hxq] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along x p q^2 = (t^2)^2 by
      linarith only [hh]) with h|h
    · linarith only [he,h,sq_pos_of_pos (dist_pos.mpr hn)]
    linarith only [he,h,L.scale,sq_cap (L.bound _ (L.sub hp) _ (L.sub hq)),
      mul_pos L.H.tpos L.M.pos,sq_nonneg t]
  obtain ⟨e,he,ht⟩ := dir_of_ne ht
  have get {y : Pt} (hy : y ∈ shell (boundaryPts X C D s t) x l) (h : dist y p ≤ dist y q) :
      dist y p ≤ dist x p ∧ 0 < e*turn x y p := by
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    have hh := L.available (boundary_sub hy) (unused_sub hx) hp hq hn hxp hxq
    have h' : dist y p ≤ t := hh.elim id (fun h' => h.trans h')
    exact ⟨h'.trans_eq hxp.symm,closer_signed L.H.tpos hxp hxq hn he ht
      (L.side_contacts hx hy hp hq hxp hxq h' hxy) h⟩
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact L.single_side he (unused_sub hx) hp hxp.ge (by rw [hxp];exact L.third_inside L.H hx)
    hy hz (get hy hy').1 (get hz hz').1 (get hy hy').2 (get hz hz').2

end TwoLayers
end

section
namespace TwoLayers
variable (L : TwoLayers X C D s t l)
include L

lemma boundary_two (hx : x ∈ boundaryPts X C D s t) :
    (shell (boundaryPts X C D s t) x l).card ≤ 2 := by
  rcases mem_union.mp hx with hx|hx
  · exact L.rim_two hx
  obtain ⟨hu,h⟩ := mem_heavy.mp hx
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp h
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hxq⟩ := mem_shell.mp hq
  let W := shell (boundaryPts X C D s t) x l
  have hh : W ⊆ (W.filter fun y => dist y p ≤ dist y q) ∪ (W.filter fun y => dist y q ≤ dist y p) :=
    fun y hy => mem_union.mpr ((le_total (dist y p) (dist y q)).imp
      (fun h => mem_filter.mpr ⟨hy,h⟩) (fun h => mem_filter.mpr ⟨hy,h⟩))
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    (L.nearest_one hu hp hq hn hxp hxq) (L.nearest_one hu hq hp hn.symm hxq hxp)))

lemma boundary_edges : distMult (boundaryPts X C D s t) l ≤ (boundaryPts X C D s t).card := by
  have := cap_mult L.M.pos (fun _ hx => L.boundary_two hx)
  omega

lemma single_four (hx : x ∈ oneT X C D s t) : (shell (boundaryPts X C D s t) x l).card ≤ 4 := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (shell C x t).card by omega)
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  let W := shell (boundaryPts X C D s t) x l
  have h₁ : (W.filter (fun y => dist y p ≤ t)).card ≤ 2 :=
    L.first_two (unused_sub hx) hp hxp.ge (by rw [hxp];exact L.third_inside L.H hx)
      (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2.trans_eq hxp.symm)
  have h₂ : (W.filter (fun y => ¬ dist y p ≤ t)).card ≤ 2 := by
    apply circles_bound (ne_of_length hxp L.H.tpos) (r:=l) (s:=s)
    · exact fun _ hy => (mem_shell.mp (mem_filter.mp hy).1).2
    intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    have hr := boundary_sub (shell_sub hy)
    exact (dist_comm _ _).trans (L.H.next (rest_sub hr) (L.sub hp)
      (L.rest_limit hr (L.sub hp)) (lt_of_not_ge hh))
  have := card_filter_add_card_filter_not (s:=W) (fun y => dist y p ≤ t)
  change W.card ≤ 4
  omega

end TwoLayers
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real

section
def bearing (x p y : Pt) := if 0 ≤ turn x p y then bend x p y else -bend x p y

lemma bearing_cos (x p y : Pt) :
    cos (bearing x p y)*(dist x p*dist x y) = along x p y := by
  unfold bearing
  split <;> simpa only [cos_neg] using bend_cos x p y

lemma bearing_sin (x p y : Pt) :
    sin (bearing x p y)*(dist x p*dist x y) = turn x p y := by
  unfold bearing
  split
  · rename_i h; exact bend_sin h
  rename_i h
  rw [sin_neg,neg_mul,bend_rev,mul_comm (dist x p),bend_sin (by
    rw [turn_swap];exact neg_nonneg.mpr (le_of_not_ge h)),← turn_swap]

lemma bearing_range (x p y : Pt) : -π ≤ bearing x p y ∧ bearing x p y ≤ π := by
  have h := bend_pos0 x p y
  have k := bend_pi x p y
  unfold bearing
  split <;> constructor <;> linarith only [h,k,pi_pos]

lemma bearing_self (h : x ≠ p) : bearing x p p = 0 := by
  simp [bearing,bend_self h]

lemma bearing_half (h : 0 < along x p y) :
    -(π/2) < bearing x p y ∧ bearing x p y < π/2 := by
  have hc := pos_of_mul_pos_left ((bearing_cos x p y).trans_gt h)
    (mul_nonneg dist_nonneg dist_nonneg)
  have hb : bend x p y < π/2 := by
    by_contra! hh
    have hd := cos_le_cos_of_nonneg_of_le_pi (by positivity) (bend_pi x p y) hh
    rw [cos_pi_div_two] at hd
    unfold bearing at hc
    split at hc
    · exact hc.not_ge hd
    rw [cos_neg] at hc
    exact hc.not_ge hd
  have := bend_pos0 x p y
  unfold bearing
  split <;> constructor <;> linarith only [this,hb]

lemma relative_cos (h : x ≠ p) (y z : Pt) :
    cos (bearing x p z - bearing x p y)*(dist x y*dist x z) = along x y z := by
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr h)).ne'
  have hi := coord_dot x p y z
  rw [← bearing_cos x p y,← bearing_cos x p z,← bearing_sin x p y,← bearing_sin x p z] at hi
  rw [cos_sub]
  linarith only [hi]

lemma relative_sin (h : x ≠ p) (y z : Pt) :
    sin (bearing x p z - bearing x p y)*(dist x y*dist x z) = turn x y z := by
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr h)).ne'
  have hi := coord_cross x p y z
  rw [← bearing_cos x p y,← bearing_cos x p z,← bearing_sin x p y,← bearing_sin x p z] at hi
  rw [sin_sub]
  linarith only [hi]

lemma relative_gap (h : x ≠ p) (hl : 0 < l) (hy : dist x y = l) (hz : dist x z = l)
    (hd : l ≤ dist y z) (he : bearing x p y ≤ bearing x p z) :
    π/3 ≤ bearing x p z - bearing x p y ∧ bearing x p z - bearing x p y ≤ 5*π/3 := by
  have hi := relative_cos h y z
  have hh := along_eq x y z
  rw [hy,hz] at hi hh
  have hu := (sq_le_sq₀ hl.le dist_nonneg).mpr hd
  have ha : cos (bearing x p z - bearing x p y) ≤ cos (π/3) := by
    apply le_of_mul_le_mul_right _ (mul_pos hl hl)
    rw [cos_pi_div_three]
    linarith only [hi,hh,hu]
  constructor
  · by_contra! ht
    exact ha.not_gt (cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.mpr he)
      (by linarith only [pi_pos]) ht)
  by_contra! ht
  have hb := bearing_range x p y
  have hc := bearing_range x p z
  have hk := cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2*π-(bearing x p z - bearing x p y) by linarith only [hb.1,hc.2])
    (show π/3 ≤ π by linarith only [pi_pos]) (by linarith only [ht])
  rw [cos_two_pi_sub] at hk
  exact ha.not_gt hk
end

section
lemma bound_spaced {α : Type*} {W : Finset α} (f : α → ℝ) (hw : W.Nonempty)
    (h : ∀ y ∈ W, ∀ z ∈ W, y ≠ z → f y ≤ f z → r ≤ f z - f y) :
    ∃ y ∈ W, ∃ z ∈ W, W.card*r ≤ f z - f y + r := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    obtain ⟨z,hz,hmax⟩ := exists_max_image W f hw
    by_cases hn : (W.erase z).Nonempty
    · obtain ⟨x,hx,y,hy,he⟩ := ih _ (erase_ssubset hz) hn
        (fun _ ha _ hb => h _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2)
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      refine ⟨x,(mem_erase.mp hx).2,z,hz,?_⟩
      rw [← card_erase_add_one hz]
      push_cast
      linarith only [he,h _ hy _ hz hne (hmax _ hy)]
    exact ⟨z,hz,z,hz,by rw [← card_erase_add_one hz,not_nonempty_iff_eq_empty.mp hn];simp⟩

lemma packed_span {W : Finset Pt} (M : Minimal X l) (h : W.Nonempty) (hp : x ≠ p)
    (hw : W ⊆ shell X x l) :
    ∃ y ∈ W, ∃ z ∈ W, W.card*(π/3) ≤ bearing x p z - bearing x p y + π/3 := by
  refine bound_spaced (bearing x p) h ?_
  intro y hy z hz hn he
  obtain ⟨hy,hxy⟩ := mem_shell.mp (hw hy)
  obtain ⟨hz,hxz⟩ := mem_shell.mp (hw hz)
  exact (relative_gap hp M.pos hxy hxz (M.le hy hz hn) he).1

lemma shell_mono {A B : Finset Pt} (h : A ⊆ B) : shell A x l ⊆ shell B x l :=
  fun _ hy => mem_shell.mpr ⟨h (shell_sub hy),(mem_shell.mp hy).2⟩

lemma Minimal.six (M : Minimal X l) (x : Pt) : (shell X x l).card ≤ 6 := by
  let W := shell X x l
  by_contra! hh
  have hn : W.Nonempty := card_pos.mp (show 0 < (shell X x l).card by omega)
  obtain ⟨p,hp⟩ := id hn
  have hxp := ne_of_length (mem_shell.mp hp).2 M.pos
  obtain ⟨y,hy,z,hz,h⟩ := packed_span M hn hxp (show W ⊆ shell X x l from Subset.refl _)
  have h₁ : 6 < (W.card:ℝ) := by exact_mod_cast hh
  have h₂ := mul_lt_mul_of_pos_right h₁ (show 0 < π/3 by positivity)
  have h₃ : bearing x p y ≤ bearing x p z := by linarith only [h,h₂,pi_pos]
  by_cases hne : y = z
  · rw [hne] at h
    linarith only [h,h₂,pi_pos]
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have h₄ := (relative_gap hxp M.pos hxy hxz (M.le hy hz hne) h₃).2
  linarith only [h,h₂,h₄]

lemma Minimal.half {W : Finset Pt} (M : Minimal X l) (hw : W ⊆ shell X x l)
    (hp : x ≠ p) (h : ∀ y ∈ W, 0 < along x p y) : W.card ≤ 3 := by
  by_contra! hh
  obtain ⟨y,hy,z,hz,he⟩ := packed_span M (card_pos.mp (show 0 < W.card by omega)) hp hw
  have h' : 4 ≤ (W.card:ℝ) := by exact_mod_cast hh
  linarith only [he,(bearing_half (h _ hy)).1,(bearing_half (h _ hz)).2,
    mul_le_mul_of_nonneg_right h' (show 0 ≤ π/3 by positivity)]

lemma Minimal.contact_three {W : Finset Pt} (M : Minimal X l) (hw : W ⊆ X) (hp : x ≠ p)
    (h : ∀ y ∈ W, dist p y ≤ dist x p) : (shell W x l).card ≤ 3 :=
  M.half (shell_mono hw) hp (fun _ hy => strict_along (h _ (shell_sub hy))
    (ne_of_length (mem_shell.mp hy).2 M.pos))
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
lemma erase_short {A W : Finset Pt} (M : Minimal X l) (h : A ⊆ W) (hw : W ⊆ X) :
    distMult W l ≤ distMult (W \ A) l + 6*A.card := by
  have he := split_mult h M.pos
  have hh : betweenCount A W l ≤ A.card*6 :=
    bound_between (fun x _ => (card_le_card (shell_mono hw)).trans (M.six x))
  rw [between_comm,between_sum _ _ _ _ h,between_self _ M.pos,between_comm] at hh
  omega

lemma zero_sub : zeroT X C D s t ⊆ unused X D s := filter_subset _ _
lemma one_sub : oneT X C D s t ⊆ unused X D s := filter_subset _ _

lemma first_sub : oneT X C D s t ⊆ rest X D \ zeroT X C D s t := by
  intro x hx
  refine mem_sdiff.mpr ⟨unused_sub (one_sub hx),fun h => ?_⟩
  exact Nat.one_ne_zero ((mem_filter.mp hx).2.symm.trans (mem_filter.mp h).2)

lemma remainder_eq :
    (rest X D \ zeroT X C D s t) \ oneT X C D s t = boundaryPts X C D s t := by
  ext x
  simp only [boundaryPts,innerCorners,mem_union,mem_heavy,mem_sdiff,zeroT,oneT,mem_filter,unused,
    mem_sdiff]
  by_cases hx : x ∈ rim X D s
  · simp [hx,rim_sub hx]
  by_cases hr : x ∈ rest X D
  · simp only [hx,hr,not_false_eq_true,true_and,false_or]; omega
  simp [hx,hr]

lemma boundary_size :
    (boundaryPts X C D s t).card + (oneT X C D s t).card + (zeroT X C D s t).card =
      (rest X D).card := by
  rw [← remainder_eq,card_sdiff_add_card_eq_card first_sub,
    card_sdiff_add_card_eq_card (zero_sub.trans unused_sub)]

lemma Wheel.rest_card (G : Wheel X C D s) :
    X.card = C.card + (leaves X C D).card + (rest X D).card := by
  have := card_rest X D
  have := card_le_card G.pin
  rw [leaves,card_sdiff_of_subset G.pin]
  omega

namespace TwoLayers
variable (L : TwoLayers X C D s t l)
include L

lemma short_rest_bound :
    distMult (rest X D) l ≤ (rest X D).card + 3*(oneT X C D s t).card +
      (oneT X C D s t).card.choose 2 + 5*(zeroT X C D s t).card := by
  have h := erase_short L.M
    (zero_sub.trans unused_sub : zeroT X C D s t ⊆ rest X D) rest_sub
  have hh := split_mult (first_sub (X:=X) (C:=C) (D:=D) (s:=s) (t:=t)) L.M.pos
  rw [remainder_eq] at hh
  have := L.boundary_edges
  have := bound_between (fun _ hx => L.single_four hx)
  have := mult_all (W:=oneT X C D s t) l
  have := boundary_size (X:=X) (C:=C) (D:=D) (s:=s) (t:=t)
  omega

lemma low_budget :
    C.card < (tightMarks X C D l).card + saving X C D s l +
      3*(oneT X C D s t).card + (oneT X C D s t).card.choose 2 + 5*(zeroT X C D s t).card := by
  have := L.short_rest_bound
  have := L.min_total L.M
  have := L.rest_card
  omega

end TwoLayers
end

section
lemma Thin.radical (L : Thin D s l) : Real.sqrt 3*l ≤ 2*(D-s) := by
  rcases le_total l (D-s) with h|h
  · have hh : Real.sqrt 3 ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh L.short.le,h]
  apply le_of_mul_le_mul_left _ L.positive
  linarith only [L.small,(sq_le_sq₀ (sub_pos.mpr L.gap).le L.short.le).mpr h]

lemma Thin.fraction (L : Thin D s l) : 6*l < 7*(D-s) := by
  linarith only [L.radical,mul_lt_mul_of_pos_right
    (show 12/7 < Real.sqrt 3 by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]) L.short]

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma layer_gap (H : Third X D s t) (L : Thin D s l) : l^2 < s^2-t^2 := by
  have hh := G.four_fifths
  have hp := sub_pos.mpr G.gap
  have hk : 25*D^2*l^2 < s^2*(D^2-s^2)*25/4 := by
    have h₁ : 36*l^2 < 49*(D-s)^2 := by
      linarith only [(sq_lt_sq₀ (by have := L.short; positivity) (by positivity)).mpr L.fraction]
    have h₂ : 9*(D-s)^2 < D^2-s^2 := by linarith only [mul_pos hp (sub_pos.mpr hh)]
    have h₃ : 16*D^2 < 25*s^2 := by
      linarith only [(sq_lt_sq₀ (by have := G.pos; positivity)
        (by have := G.positive; positivity)).mpr hh]
    linarith only [mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos G.pos),
      mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos G.pos),
      mul_lt_mul_of_pos_right h₃
        (sub_pos.mpr ((sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap)),sq_nonneg (D*(D-s))]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hk,G.separation H]

lemma low_offset (H : Third X D s t) (M : Minimal X l) (h : LowAngle s t l)
    (L : Thin D s r) (hl : l ≤ r) : LowAngle s t r := by
  have h₁ := G.layer_gap H L
  unfold LowAngle at h ⊢
  apply le_of_mul_le_mul_left _ M.pos
  linarith only [mul_le_mul_of_nonneg_left h L.short.le,
    mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ s^2-t^2-l*r by linarith only [h₁,mul_le_mul_of_nonneg_right hl L.short.le])]

lemma nine_ratio (hm : 9 ≤ C.card) : 879*D < 1000*s := by
  have h := G.ratio_lower (r:=0.3491) hm (by norm_num) (by norm_num) (by norm_num)
  linarith only [h,G.pos]

lemma good_scale (H : Third X D s t) (M : Minimal X l)
    (hs : 86*D ≤ 100*s) (ht : 3*D ≤ 4*t) : D^2 < 2*t^2-t*l := by
  have hh : 6*l < D := by linarith only [(G.thin M).fraction,hs,G.pos]
  have h₁ : (3*D)^2 ≤ (4*t)^2 :=
    (sq_le_sq₀ (by have := G.pos; positivity) (by have := H.tpos; positivity)).mpr ht
  linarith only [h₁,mul_lt_mul_of_pos_right hh H.tpos,mul_le_mul_of_nonneg_right ht H.tpos.le]

lemma scale_nine (H : Third X D s t) (M : Minimal X l) (hm : 9 ≤ C.card) :
    D^2 < 2*t^2-t*l :=
  G.good_scale H M (by linarith only [G.nine_ratio hm,G.pos])
    (by linarith only [G.nine_ratio hm,G.third_lower H,G.pos])

end Wheel
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

variable {α β γ : ℝ}
open Real

section
def fanChord (D α : ℝ) := 2*D*sin (α/2)

lemma fanChord_sq (D α : ℝ) : fanChord D α ^2 = 2*D^2*(1-cos α) := by
  have h := cos_two_mul (α/2)
  rw [show 2*(α/2) = α by ring] at h
  unfold fanChord
  linarith only [congrArg (fun u => D^2*u) h,congrArg (fun u => D^2*u) (sin_sq_add_cos_sq (α/2))]

lemma Spoke.chord_eq (P : Spoke X C D s a b c) : dist b c = fanChord D (opening C D a) := by
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < opening C D a/2 by linarith only [P.angle_pos])
    (by linarith only [P.narrow,pi_pos])
  apply (sq_eq_sq₀ dist_nonneg (show 0 ≤ fanChord D (opening C D a) by
    unfold fanChord; have := P.pos;positivity)).mp
  rw [P.chord,fanChord_sq]

structure Pattern (X C : Finset Pt) (D s t l α β : ℝ) : Prop extends Wheel X C D s where
  H : Third X D s t
  M : Minimal X l
  endAngle : ∀ a ∈ arcEnds X C D s t, opening C D a = α
  centerAngle : ∀ a ∈ fullArcs X C D s t, opening C D a = β

lemma Wheel.full_two (G : Wheel X C D s) (H : Third X D s t) :
    2 ≤ (fullArcs X C D s t).card := by
  obtain ⟨l,M⟩ := G.minimal
  have := G.joint_budget H M
  omega

lemma Wheel.pattern (G : Wheel X C D s) (H : Third X D s t) (M : Minimal X l) :
    ∃ α β, Pattern X C D s t l α β := by
  obtain ⟨a,ha,_,_,_⟩ := one_lt_card.mp (G.full_two H)
  obtain ⟨b,_,P⟩ := G.spoke (full_sub ha)
  exact ⟨opening C D b,opening C D a,G,H,M,fun _ hx => G.same_ends H hx (P.end_mem ha),
    fun _ hx => G.same_centers H hx ha⟩

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma full : (fullArcs X C D s t).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (P.full_two P.H))

lemma ends : (arcEnds X C D s t).Nonempty := by
  obtain ⟨a,ha⟩ := P.full
  obtain ⟨b,_,Q⟩ := P.spoke (full_sub ha)
  exact ⟨b,Q.end_mem ha⟩

lemma left : 0 < α ∧ α < π/3 := by
  obtain ⟨a,ha⟩ := P.ends
  rw [← P.endAngle a ha]
  exact P.angle_bound (end_sub ha)

lemma right : 0 < β ∧ β < π/3 := by
  obtain ⟨a,ha⟩ := P.full
  rw [← P.centerAngle a ha]
  exact P.angle_bound (full_sub ha)

lemma relation : D^2*deficit α β = D^2-s^2 := by
  obtain ⟨a,ha⟩ := P.full
  obtain ⟨b,_,Q⟩ := P.spoke (full_sub ha)
  rw [← P.endAngle b (Q.end_mem ha),← P.centerAngle a ha,deficit_symm]
  exact Q.full_deficit P.H ha

lemma profile : ArcProfile D s t (fanChord D α) := by
  obtain ⟨a,ha⟩ := P.ends
  obtain ⟨b,c,Q⟩ := P.spoke (end_sub ha)
  rw [← P.endAngle a ha,← Q.chord_eq]
  exact Q.end_profile P.H ha

lemma marked (ha : a ∈ arcEnds X C D s t) (Q : Spoke X C D s a b c) :
    ∃ z ∈ rim X D s, Inset X C D s s a b c z := by
  obtain ⟨_,z,hz,_,_,F⟩ := mem_filter.mp (P.ends_marked P.H ha)
  exact ⟨z,hz,(Q.must_mark (rim_subset hz) F.thin).1⟩

lemma offset {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    Thin D s (p-q) ∧ l ≤ p-q := by
  obtain ⟨a,ha⟩ := P.ends
  obtain ⟨b,c,Q⟩ := P.spoke (end_sub ha)
  obtain ⟨z,hz,F⟩ := P.marked ha Q
  obtain ⟨u,v,S,e⟩ := F.radial
  rw [Q.chord_eq,P.endAngle a ha] at S
  have hp := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  have hq := (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)
  rw [← hp,← hq,← e]
  exact ⟨F.thin,P.M.le Q.xa (rim_subset hz) (active_ne_rest (P.pin Q.ha) (rim_sub hz))⟩

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma relation_sin :
    D^2-s^2+(fanChord D α)^2 = 2*D*fanChord D α*sin (α/2+β) := by
  have h := P.relation
  rw [deficit_sin] at h
  rw [fanChord_sq,fanChord]
  linarith only [h]

lemma radial_formula {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    p = D*cos (α/2) := by
  have hh := cos_pos_of_mem_Ioo (show α/2 ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [P.left.1,pi_pos],by linarith only [P.left.2,pi_pos]⟩)
  apply (sq_eq_sq₀ R.hp (mul_pos R.pos hh).le).mp
  rw [R.outer,fanChord]
  linarith only [congrArg (fun u => D^2*u) (sin_sq_add_cos_sq (α/2))]

lemma formula {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    D^2-2*s^2+t^2 = 2*(p-q)*fanChord D α*sin (α+β) := by
  obtain ⟨hh,u,v,g,S,hg,he,hf⟩ := P.profile
  have hp := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  have hq := (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)
  subst u v
  have hc := cos_pos_of_mem_Ioo (show α/2+β ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [P.left.1,P.right.1,pi_pos],by linarith only [P.left.2,P.right.2]⟩)
  have eg : g = D*fanChord D α*cos (α/2+β) := by
    apply (sq_eq_sq₀ hg.le (mul_pos (mul_pos R.pos hh) hc).le).mp
    rw [he,P.relation_sin]
    linarith only [congrArg (fun u => D^2*(fanChord D α)^2*u) (sin_sq_add_cos_sq (α/2+β))]
  rw [P.relation_sin,eg] at hf
  apply mul_left_cancel₀ (sq_pos_of_pos R.pos).ne'
  rw [hf,P.radial_formula R,show α+β=α/2+(α/2+β) by ring,sin_add (α/2) (α/2+β),fanChord]
  ring

lemma equal_ratio (he : α = β) : s = D*(2*cos α-1) := by
  have h := P.relation
  rw [← he,deficit,← two_mul α,cos_two_mul] at h
  have hc := cos_lt_cos_of_nonneg_of_le_pi P.left.1.le
    (show π/3 ≤ π by linarith only [pi_pos]) P.left.2
  rw [cos_pi_div_three] at hc
  apply (sq_eq_sq₀ P.positive.le (mul_pos P.pos (by linarith only [hc])).le).mp
  linarith only [h]

lemma low_cos (h : LowAngle s t l) :
    2*(D*cos (α/2) - fanChord D α*sin (α+β)) ≤ Real.sqrt 3*s := by
  obtain ⟨_,p,q,_,R,_,_⟩ := P.profile
  have ht := P.low_offset P.H P.M h (P.offset R).1 (P.offset R).2
  unfold LowAngle at ht
  apply le_of_mul_le_mul_right _ R.diff
  rw [← P.radial_formula R]
  linarith only [R.peak,ht,P.formula R]

lemma low_equal (h : LowAngle s t l) (he : α = β) : π/9 ≤ α := by
  have ht := P.low_cos h
  have hc : D*cos (α/2) - fanChord D α*sin (α+β) = s*cos (3*α/2) := by
    rw [← he,P.equal_ratio he,fanChord]
    have hh := two_mul_sin_mul_sin (α/2) (α+α)
    have hk := two_mul_cos_mul_cos α (3*α/2)
    rw [show α/2-(α+α)=-(3*α/2) by ring,cos_neg] at hh
    rw [show α-3*α/2=-(α/2) by ring,cos_neg,show α+3*α/2=α/2+(α+α) by ring] at hk
    linarith only [congrArg (fun u => D*u) hh,congrArg (fun u => D*u) hk]
  rw [hc] at ht
  by_contra! hl
  have h' := cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ 3*α/2 by linarith only [P.left.1])
    (show π/6 ≤ π by linarith only [pi_pos]) (by linarith only [hl])
  rw [cos_pi_div_six] at h'
  linarith only [ht,mul_lt_mul_of_pos_left h' P.positive]

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real

section
lemma cross_estimate {u v m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h : along a b c^2 + u^2 = m^2)
    (h' : along a b d^2 + v^2 = n^2)
    (hc : 0.985*m ≤ along a b c)
    (hd : 0.94*n ≤ along a b d) :
    0.8665*m*n ≤ along a b c*along a b d + u*v := by
  have hu : |u| ≤ 0.173*m := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith only [h,(sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.985*m).trans hc)).mpr hc,
      sq_nonneg m]
  have hv : |v| ≤ 0.342*n := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith only [h',(sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.94*n).trans hd)).mpr hd,
      sq_nonneg n]
  have hh := mul_le_mul hu hv (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hh
  linarith only [(abs_le.mp hh).1,mul_nonneg hm hn,
    mul_le_mul hc hd (by positivity) ((by positivity : 0 ≤ 0.985*m).trans hc)]

lemma Inset.low_chord (F : Inset X C D s s a b c z)
    (h : LowAngle s t (dist a z)) (had : dist a d = s)
    (hbd : dist b d = dist b c) (hzd : dist z d = t) : 0.34*D < dist b c := by
  by_contra! hh
  obtain ⟨p,q,R,he⟩ := F.radial
  have hD := F.pos
  have hs := F.positive
  have hl := F.thin.short
  have hp : 0.985*D ≤ p := by
    apply (sq_le_sq₀ (by positivity) R.hp).mp
    linarith only [R.outer,sq_cap hh,sq_nonneg D]
  have h₁ : 0.985*(D*dist a z) ≤ along a b z := by
    have hk := along_eq a b z
    rw [F.ab,dist_comm b z,F.zb,he] at hk
    rw [he]
    linarith only [hk,R.peak,mul_le_mul_of_nonneg_right hp R.diff.le]
  have h₂ : 0.94*(D*s) ≤ along a b d := by
    have hk := along_eq a b d
    rw [F.ab,had,hbd] at hk
    linarith only [hk,sq_cap hh,sq_nonneg (s-0.94*D),sq_nonneg D]
  have hc := coords a b z
  have hd := coords a b d
  rw [F.ab,← mul_pow] at hc
  rw [F.ab,had,← mul_pow] at hd
  have hi := cross_estimate (m:=D*dist a z) (n:=D*s) (by positivity) (by positivity) hc hd h₁ h₂
  rw [coord_dot,F.ab] at hi
  have hu := along_eq a z d
  rw [had,hzd] at hu
  have hw : Real.sqrt 3 < 1.733 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold LowAngle at h
  have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hw hs) hl
  linarith only [hi,mul_lt_mul_of_pos_left (h.trans_lt ht) (sq_pos_of_pos hD),
    congrArg (fun u => D^2*u) hu]

lemma Pattern.large_end {α β : ℝ} (P : Pattern X C D s t l α β) (h : LowAngle s t l) :
    0.34 < α := by
  obtain ⟨a,ha⟩ := P.full
  obtain ⟨b,c,F⟩ := P.spoke (full_sub ha)
  obtain ⟨d,Q⟩ := F.advance
  obtain ⟨u,R⟩ := F.rev.advance
  obtain ⟨hcd,z,hz,J,hzd⟩ := F.full_end P.H ha Q R
  have hh := P.low_offset P.H P.M h J.thin (P.M.le F.xc (rim_subset hz)
    (active_ne_rest (P.pin F.hc) (rim_sub hz)))
  have ht := J.low_chord hh hcd (F.full_chords P.H ha Q R) hzd
  rw [R.chord_eq,P.endAngle _ (F.rev.end_mem ha),fanChord] at ht
  apply lt_of_mul_lt_mul_left _ P.pos.le
  linarith only [ht,mul_le_mul_of_nonneg_left
    (Real.sin_le (show 0 ≤ α/2 by linarith only [P.left.1])) P.pos.le]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
namespace Spoke
variable (P : Spoke X C D s a b c)
include P

lemma rim_split (hz : InDisks C s z) (haz : dist a z = s) :
    bend a b z + bend a c z = opening C D a := by
  obtain ⟨e,he,ht⟩ := dir_of_ne (P.held_core.general P.ha P.hb P.hc
    (ne_of_length P.ab P.pos) (ne_of_length P.ac P.pos) P.ne)
  have hu := P.rev.rim_side (sign_neg he) (by rwa [turn_swap,neg_mul,mul_neg,neg_neg]) hz haz P.gap
  rw [turn_swap,neg_mul,mul_neg,neg_neg] at hu
  rw [P.angle,bend_rev a c z]
  exact bend_add_signed he (P.rim_side he ht hz haz P.gap) hu ht

lemma solo_less (H : Third X D s t) (hx : x ∈ solo X C D s) (hax : dist a x = s)
    (hd : d ∈ C) (_hbd : dist b d = D) (had : a ≠ d) : dist x d ≤ t := by
  apply H.cap_t (rim_subset (solo_sub hx)) (P.sub hd)
  exact lt_of_le_of_ne (P.rest_limit (rim_sub (solo_sub hx)) (P.sub hd)) (fun h =>
    had (solo_only hx P.ha hd ((dist_comm _ _).trans hax) h))

lemma no_solo (H : Third X D s t) (Q : Spoke X C D s b a d)
    (F : Inset X C D s s c a u z) (hzd : dist z d = t)
    (hx : x ∈ solo X C D s) (hax : dist a x = s) : False := by
  have dx := P.rest_disks (rim_sub (solo_sub hx))
  have haz := (dist_comm _ _).trans F.zb
  have h₁ := P.closer dx hax F.disks haz Q.xc Q.ac Q.ne
    ((P.solo_less H hx hax Q.hc Q.ac Q.ne).trans_eq hzd.symm)
  have h₂ := P.rev.closer dx hax F.disks haz F.xc F.ac F.ne ((dx _ F.hc).trans_eq F.zc.symm)
  exact F.solo_ne hx (P.same F.disks haz dx hax
    (by linarith only [h₁,h₂,P.rim_split dx hax,P.rim_split F.disks haz]))

lemma occupied_end (H : Third X D s t) (hh : z ∈ heavy (rim X D s) C s)
    (hz : (z,y) ∈ slot X D s t a b) :
    ∃ v, Inset X C D s s c a v z := by
  obtain ⟨⟨hr,haz⟩,⟨_,hby⟩,hzy⟩ := mem_slot.mp hz
  obtain ⟨p,_,_,_,F⟩ := P.choice hh
  have hp := (F.eq_iff P.ha).mp ((dist_comm _ _).trans haz)
  rcases P.cases F.ha ((dist_comm _ _).trans hp) with rfl|rfl
  · linarith only [P.short_gap H F.thin,dist_triangle p z y,hby,hzy]
  obtain ⟨v,Q⟩ := P.rev.advance
  exact ⟨v,(Q.must_mark (rim_subset hr) F.thin).1⟩

lemma occupied_target (H : Third X D s t) (Q : Spoke X C D s b a d)
    (hb : b ∈ fullArcs X C D s t) (hz : (z,y) ∈ slot X D s t a b) : y = d := by
  obtain ⟨⟨_,haz⟩,⟨hy,hby⟩,hzy⟩ := mem_slot.mp hz
  have hn : y ≠ a := by rintro rfl;exact H.lt.ne (hzy.symm.trans ((dist_comm _ _).trans haz))
  exact (Q.cases (Q.full_clear H hb hy hby) hby).resolve_left hn

lemma occupied_solo (H : Third X D s t) (Q : Spoke X C D s b a d)
    (hb : b ∈ fullArcs X C D s t) (hz : (z,y) ∈ slot X D s t a b)
    (hx : x ∈ solo X C D s) (hax : dist a x = s) : z ∈ solo X C D s := by
  obtain rfl := P.occupied_target H Q hb hz
  apply mem_sdiff.mpr
  refine ⟨(mem_slot.mp hz).1.1,fun h => ?_⟩
  obtain ⟨_,F⟩ := P.occupied_end H h hz
  exact P.no_solo H Q F (mem_slot.mp hz).2.2 hx hax

end Spoke
end

section
lemma midpoint_sum_eq (h : 0 < s) (ha : dist a z = s) (had : dist a d = r)
    (hau : dist a u = r) (hdu : d ≠ u) (hzd : dist z d = t) (hzu : dist z u = t)
    (hab : dist a b = D) (hbd : dist b d = D) (hbu : dist b u = s) :
    2*along a z b*(s^2-t^2+r^2) = s^2*(D^2-s^2+2*r^2) := by
  obtain ⟨he,hf⟩ := diam_side hdu (ne_of_length ha h) had hau hzd hzu
  have h₁ := coord_dot a z b d
  have h₂ := coord_dot a z b u
  have h₃ := along_eq a z u
  have h₄ := along_eq a b d
  have h₅ := along_eq a b u
  rw [he,hf,ha] at h₁
  rw [ha] at h₂
  rw [ha,hau,hzu] at h₃
  rw [hab,had,hbd] at h₄
  rw [hab,hau,hbu] at h₅
  linarith only [h₁,h₂,congrArg (fun w => along a z b*w) h₃,congrArg (fun w => s^2*w) h₄,
    congrArg (fun w => s^2*w) h₅]

lemma midpoint_equation {k : ℝ} (hp : 0 < s) (ht : 0 < t) (ht' : t < s) (hk : 0 ≤ k)
    (ha : dist a z = s) (had : dist a d = r) (hau : dist a u = r) (hdu : d ≠ u)
    (hzd : dist z d = t) (hzu : dist z u = t) (hab : dist a b = D) (hac : dist a c = D)
    (hbc : b ≠ c) (hbd : dist b d = D) (hbu : dist b u = s)
    (hcd : dist c d = s) (hcu : dist c u = D) (he : k^2 = D^2-dist b c^2/4) :
    2*k*(s^2-t^2+r^2) ≤ s*(D^2-s^2+2*r^2) ∨ D^2 ≤ s^2 := by
  by_cases hx : D^2 ≤ s^2
  · exact Or.inr hx
  left
  have h₁ := midpoint_sum_eq hp ha had hau hdu hzd hzu hab hbd hbu
  have h₂ := midpoint_sum_eq hp ha hau had hdu.symm hzu hzd hac hcu hcd
  have hh : 0 < s^2-t^2+r^2 := add_pos_of_pos_of_nonneg
    (sub_pos.mpr ((sq_lt_sq₀ ht.le hp.le).mpr ht')) (sq_nonneg _)
  have hi := mul_right_cancel₀ hh.ne' (h₁.trans h₂.symm)
  have hz : dist z b = dist z c := by
    have hf := along_eq a z b
    have hg := along_eq a z c
    rw [hab] at hf
    rw [hac] at hg
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [hf,hg,hi])
  have hf := symmetric_chord hbc (ne_of_length ha hp) hab hac rfl hz.symm
  have hg := coords a z b
  rw [ha] at hf
  rw [ha,hab] at hg
  have hn : 0 < 2*along a z b := pos_of_mul_pos_left (h₁.trans_gt
    (mul_pos (sq_pos_of_pos hp) (by linarith only [lt_of_not_ge hx,sq_nonneg r]))) hh.le
  have hv : along a z b = s*k := by
    apply (sq_eq_sq₀ (by linarith only [hn]) (mul_nonneg hp.le hk)).mp
    rw [mul_pow,he]
    linarith only [hg,hf]
  rw [hv] at h₁
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁]

lemma midpoint_upper {k f : ℝ} (h : 0 < D) (hp : 0 < s) (hs : s < D)
    (hk : 0.95*D ≤ k) (he : k^2 = D^2-f^2/4)
    (hh : f*r ≤ D^2-s^2) (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hu : 2*k*(s^2-t^2+r^2) ≤ s*(D^2-s^2+2*r^2)) :
    50*(s^2-t^2) ≤ 27*(D^2-s^2) := by
  have ha := sub_pos.mpr ((sq_lt_sq₀ hp.le h.le).mpr hs)
  have hk' : 0 < k := by linarith only [hk,h]
  apply le_of_mul_le_mul_left _ hk'
  rcases le_total s k with hm|hm
  · linarith only [hu,mul_le_mul_of_nonneg_right hm (sq_nonneg r),
      mul_le_mul_of_nonneg_right hm ha.le,mul_pos hk' ha]
  have h₁ := (sq_le_sq₀ (mul_nonneg hf hr) ha.le).mpr hh
  have h₂ : 4*r^2 ≤ D^2-s^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [h₁,mul_le_mul_of_nonneg_right ((sq_le_sq₀ hk'.le hp.le).mpr hm) (sq_nonneg r),
      congrArg (fun x => x*r^2) he]
  linarith only [hu,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_right hk ha.le,mul_lt_mul_of_pos_right hs ha,mul_pos h ha]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma short_chord (ha : 5*α ≤ π) : fanChord D α ≤ 0.623*D := by
  have hx := cos_lower P.left.1.le (show α ≤ 0.629 by linarith only [ha,pi_lt_d20])
    (by norm_num)
  apply (sq_le_sq₀ P.profile.1.le (by have := P.pos;positivity)).mp
  rw [fanChord_sq]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg D),sq_nonneg D]

lemma midpoint_radius {p q : ℝ} (R : Radial D s s (fanChord D α) p q) (ha : 5*α ≤ π) :
    0.95*D ≤ p := by
  apply (sq_le_sq₀ (by have := P.pos;positivity) R.hp).mp
  have h := (sq_le_sq₀ P.profile.1.le (by have := P.pos;positivity)).mpr (P.short_chord ha)
  linarith only [R.outer,h,sq_nonneg D]

lemma medium_gap (hm : 9 ≤ C.card) (ha : 5*α ≤ π) (hh : α+β ≤ 0.701) :
    27*(D^2-s^2) < 50*(s^2-t^2) := by
  obtain ⟨hf,p,q,g,R,_,_⟩ := P.profile
  have hD := P.pos
  have hs := P.positive
  have h₁ := P.midpoint_radius R ha
  have h₂ : 0.82*D ≤ q := by
    have hk : 0.879*D ≤ s := by linarith only [P.nine_ratio hm]
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [R.inner,(sq_le_sq₀ (by positivity) hs.le).mpr hk,sq_nonneg D,
      (sq_le_sq₀ hf.le (by positivity)).mpr (P.short_chord ha)]
  have ht : sin (α+β) ≤ 0.65 := by
    have hu := cos_lower (by linarith only [P.left.1,P.right.1]) hh (by norm_num)
    have hx := (sq_le_sq₀ (by norm_num) ((by norm_num : 0 ≤ 2*(1-(0.701:ℝ)^2/8)^2-1).trans hu)).mpr hu
    nlinarith only [hx,sin_sq_add_cos_sq (α+β)]
  have h₃ : 100*fanChord D α*sin (α+β) < 23*(p+q) := by
    linarith only [h₁,h₂,hD,P.short_chord ha,mul_le_mul_of_nonneg_left ht hf.le]
  linarith only [P.formula R,R.outer,R.inner,mul_lt_mul_of_pos_right h₃ R.diff]

lemma no_middle (hm : 9 ≤ C.card) (ha : 5*α ≤ π) (hh : α+β ≤ 0.701)
    (Q : Spoke X C D s a b c) (F : Spoke X C D s b a d) (J : Spoke X C D s c a u)
    (he : opening C D a = α) (hcd : dist c d = s) (hbu : dist b u = s)
    (hu : dist a u = dist a d) (haz : dist a z = s) (hzd : dist z d = t) (hzu : dist z u = t) :
    False := by
  obtain ⟨_,p,q,_,R,_,_⟩ := P.profile
  have hn : d ≠ u := by rintro rfl;exact P.gap.ne (hcd.symm.trans J.ac)
  have hw : dist b c = fanChord D α := by rw [Q.chord_eq,he]
  have hf := Q.opposite F
  rw [hcd] at hf
  have hi := P.product hf
  rw [hw] at hi
  have ho := R.outer
  rw [← hw] at ho
  have ht := midpoint_equation P.positive P.H.tpos P.H.lt R.hp haz rfl hu hn hzd hzu Q.ab Q.ac
    Q.ne F.ac hbu hcd J.ac ho
  exact (P.medium_gap hm ha hh).not_ge (midpoint_upper P.pos P.positive P.gap
    (P.midpoint_radius R ha) R.outer hi dist_nonneg P.profile.1.le
    (ht.resolve_right ((sq_lt_sq₀ P.positive.le P.pos.le).mpr P.gap).not_ge))

end Pattern
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma side_s (Q : Spoke X C D s a b c) (F : Spoke X C D s b a d)
    (hb : b ∈ fullArcs X C D s t) : dist c d = s := by
  obtain ⟨v,J⟩ := F.rev.advance
  exact (dist_comm _ _).trans (F.full_end P.H hb Q J).1

lemma full_chord_eq (F : Spoke X C D s b a d) (J : Spoke X C D s c a u)
    (hb : b ∈ fullArcs X C D s t) (hc : c ∈ fullArcs X C D s t) :
    dist a d = dist a u := by
  rw [F.chord_eq,J.chord_eq,P.centerAngle b hb,P.centerAngle c hc]

lemma side_solo (hn : α ≠ β) (Q : Spoke X C D s a b c) (F : Spoke X C D s b a d)
    (hb : b ∈ fullArcs X C D s t) (hc : c ∈ fullArcs X C D s t)
    (hz : (z,y) ∈ slot X D s t a b) : z ∈ solo X C D s ∧ y = d := by
  have he := Q.occupied_target P.H F hb hz
  subst y
  refine ⟨mem_sdiff.mpr ⟨(mem_slot.mp hz).1.1,fun h => ?_⟩,rfl⟩
  obtain ⟨u,J⟩ := Q.occupied_end P.H h hz
  have hh := J.profile (P.side_s Q F hb) (P.full_chord_eq F J.toSpoke hb hc)
    (mem_slot.mp hz).2.2 (Q.near_sides F J.toSpoke)
  have h' := Q.end_profile P.H (F.end_mem hb)
  exact hn (((P.endAngle a (F.end_mem hb)).symm.trans
    (Q.angle_eq J.toSpoke (h'.unique hh))).trans (P.centerAngle c hc))

lemma middle_loss (hn : α ≠ β) (hm : 9 ≤ C.card) (ha : 5*α ≤ π) (hh : α+β ≤ 0.701)
    (Q : Spoke X C D s a b c) (hb : b ∈ fullArcs X C D s t) (hc : c ∈ fullArcs X C D s t) :
    a ∈ lostArcs X C D s t := by
  refine mem_filter.mpr ⟨Q.ha,?_⟩
  by_contra! h
  obtain ⟨w,hw⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  obtain ⟨hw,⟨v,y⟩,hv⟩ := mem_filter.mp hw
  have hp : 0 < (shell (solo X C D s) a s).card := by
    refine card_pos.mpr ⟨v,mem_shell.mpr ⟨?_,(mem_slot.mp hv).1.2⟩⟩
    rcases Q.cases (shell_sub hw) (mem_shell.mp hw).2 with rfl|rfl
    · obtain ⟨_,F⟩ := Q.advance
      exact (P.side_solo hn Q F hb hc hv).1
    obtain ⟨_,F⟩ := Q.rev.advance
    exact (P.side_solo hn Q.rev F hc hb hv).1
  have hl := P.filled_le Q.ha t
  have he : filled X C D s t a = shell C a D :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [Q.count Q.ha];omega)
  obtain ⟨d,F⟩ := Q.advance
  obtain ⟨u,J⟩ := Q.rev.advance
  obtain ⟨⟨z,k⟩,hz⟩ := (mem_filter.mp
    (show b ∈ filled X C D s t a by rw [he,Q.list];simp)).2
  obtain ⟨⟨x,j⟩,hx⟩ := (mem_filter.mp
    (show c ∈ filled X C D s t a by rw [he,Q.list];simp)).2
  obtain ⟨hs,rfl⟩ := P.side_solo hn Q F hb hc hz
  obtain ⟨ht,rfl⟩ := P.side_solo hn Q.rev J hc hb hx
  have hj : z = x := card_le_one.mp (show (shell (solo X C D s) a s).card ≤ 1 by omega)
    _ (mem_shell.mpr ⟨hs,(mem_slot.mp hz).1.2⟩) _ (mem_shell.mpr ⟨ht,(mem_slot.mp hx).1.2⟩)
  subst x
  exact P.no_middle hm ha hh Q F J (P.endAngle a (F.end_mem hb))
    (P.side_s Q F hb) (P.side_s Q.rev J hc) (P.full_chord_eq F J hb hc).symm
    (mem_slot.mp hz).1.2 (mem_slot.mp hz).2.2 (mem_slot.mp hx).2.2

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
namespace Wheel
variable (G : Wheel X C D s)
include G

variable {A B : Finset Pt}

lemma forward_D {p : ℕ → Pt} (W : Walk C p) (i : ℕ) :
    dist (p i) (p (i+1+C.card/2)) = D := by
  have hm := G.seven
  have h := W.forward i (j:=1+C.card/2) (by omega) (by omega)
  rw [add_assoc]
  exact (G.diam_iff (W.mem _) (W.mem _) h.1).mpr (Or.inr (by rw [h.2];omega))

lemma step_all (h : A ⊆ C) (ha : A.Nonempty)
    (hc : ∀ a ∈ A, ∀ b ∈ C, dist a b = D → ∀ c ∈ C, dist c b = D → c ∈ A) :
    A = C := by
  refine Subset.antisymm h ?_
  obtain ⟨x,hx⟩ := ha
  obtain ⟨p,W,he⟩ := G.held_core.walk G.two_vertices (h hx)
  have h₁ (i : ℕ) : p i ∈ A := by
    induction i with
    | zero => rwa [he]
    | succ i ih =>
      exact hc _ ih _ (W.mem _) (G.forward_D W i) _ (W.mem _) (G.step_D W (i+1))
  intro y hy
  obtain ⟨j,_,_,rfl⟩ := W.onto 0 hy
  exact h₁ j

lemma two_links (h : A ⊆ C) : betweenCount A C D = 2*A.card := by
  rw [betweenCount,sum_congr rfl (fun _ hx => G.count (h hx)),sum_const,smul_eq_mul,mul_comm]

lemma link_double (h : A ⊆ C) : betweenCount (linked C A D) A D = 2*A.card := by
  rw [← between_restrict,between_comm,G.two_links h]

lemma bigger (h : A ⊆ C) (ha : A.Nonempty) (hn : A ≠ C) :
    A.card < (linked C A D).card := by
  by_contra! hh
  have hi : betweenCount (linked C A D) (C \ A) D = 0 := by
    have hl := G.two_links (linked_sub : linked C A D ⊆ C)
    rw [between_comm,between_sum _ _ _ _ h,between_comm A,G.link_double h,
      between_comm] at hl
    omega
  apply hn
  refine G.step_all h ha ?_
  intro x hx y hy e z hz f
  by_contra h'
  have hu : y ∈ linked C A D := mem_linked.mpr ⟨hy,x,hx,(dist_comm _ _).trans e⟩
  have hm : (y,z) ∈ links (linked C A D) (C \ A) D :=
    mem_links.mpr ⟨hu,mem_sdiff.mpr ⟨hz,h'⟩,(dist_comm _ _).trans f⟩
  rw [← links_card] at hi
  rw [card_eq_zero.mp hi] at hm
  simp at hm

lemma crowded (h : A ⊆ C) (hB : B ⊆ C)
    (hh : ∀ a b c, Spoke X C D s a b c → b ∈ A → c ∈ A → a ∈ B) :
    2*A.card ≤ (linked C A D).card + B.card := by
  rw [← G.link_double h,betweenCount,
    show (linked C A D).card = ∑ _ ∈ linked C A D, (1:ℕ) by simp,
    show B.card = ∑ a ∈ C, if a ∈ B then (1:ℕ) else 0 by
      rw [← card_filter];congr;ext;simp;exact fun h' => hB h']
  have hu : (∑ a ∈ linked C A D, if a ∈ B then (1:ℕ) else 0) ≤
      ∑ a ∈ C, if a ∈ B then 1 else 0 := sum_le_sum_of_subset linked_sub
  apply le_trans _ (Nat.add_le_add_left hu _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have hi := card_le_card (shell_mono (x:=a) (l:=D) h)
  rw [G.count (linked_sub ha)] at hi
  split
  · exact hi
  rename_i hn
  by_contra! hc
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp hc
  obtain ⟨hb,e⟩ := mem_shell.mp hb
  obtain ⟨hc,f⟩ := mem_shell.mp hc
  exact hn (hh a b c ⟨G,linked_sub ha,h hb,h hc,ne,e,f⟩ hb hc)

end Wheel
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

variable {A B : Finset Pt} {α β γ : ℝ}
open Real

section
lemma apart_sum (ha : A ⊆ C) (hb : B ⊆ C) (hd : Disjoint A B) :
    A.card+B.card ≤ C.card := by
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset ha hb)

lemma Wheel.angle_sub (G : Wheel X C D s) (h : A ⊆ C) : ∑ x ∈ A, opening C D x ≤ π := by
  rw [← G.angle_sum]
  exact sum_le_sum_of_subset_of_nonneg h (fun x hx _ => (G.angle_bound hx).1.le)

lemma angle_const (h : ∀ a ∈ A, opening C D a = α) :
    ∑ x ∈ A, opening C D x = A.card*α := by rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma apart (hn : α ≠ β) : Disjoint (arcEnds X C D s t) (fullArcs X C D s t) :=
  disjoint_left.mpr fun x hx hy => hn ((P.endAngle x hx).symm.trans (P.centerAngle x hy))

lemma distinct_size (hn : α ≠ β) :
    (arcEnds X C D s t).card + (fullArcs X C D s t).card ≤ C.card :=
  apart_sum end_sub full_sub (P.apart hn)

lemma expand (hn : α ≠ β) :
    (fullArcs X C D s t).card < (arcEnds X C D s t).card := by
  have hp := card_pos.mpr P.ends
  have := P.distinct_size hn
  exact P.bigger full_sub P.full (by intro he;rw [he] at this;omega)

lemma end_sum : (arcEnds X C D s t).card*α ≤ π := by
  rw [← angle_const P.endAngle]
  exact P.angle_sub end_sub

lemma total_angle (hn : α ≠ β) :
    (arcEnds X C D s t).card*α + (fullArcs X C D s t).card*β ≤ π := by
  rw [← angle_const P.endAngle,← angle_const P.centerAngle,← sum_union (P.apart hn)]
  exact P.angle_sub (union_subset end_sub full_sub)

lemma tight_case :
    (arcEnds X C D s t).card+(tightMarks X C D l).card ≤ C.card ∨
    ∀ a ∈ tightMarks X C D l, opening C D a = α := by
  by_cases h : Disjoint (arcEnds X C D s t) (tightMarks X C D l)
  · exact Or.inl (apart_sum end_sub tight_sub h)
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp h
  exact Or.inr (fun x hx => (P.same_tight P.M hx hb).trans (P.endAngle a ha))

lemma tight_size (hn : α ≠ β) :
    (fullArcs X C D s t).card + (tightMarks X C D l).card ≤ C.card := by
  rcases P.tight_case with h|h
  · have := P.expand hn;omega
  exact apart_sum full_sub tight_sub (disjoint_left.mpr (fun x hx hy =>
    hn ((h x hy).symm.trans (P.centerAngle x hx))))

lemma at_most_nine (h : LowAngle s t l) (ha : A ⊆ C) (he : ∀ a ∈ A, opening C D a = α) :
    A.card ≤ 9 := by
  have hh := P.angle_sub ha
  rw [angle_const he] at hh
  by_contra! ht
  have h₁ : 10 ≤ (A.card:ℝ) := by exact_mod_cast ht
  linarith only [P.large_end h,hh,pi_lt_d20,mul_le_mul_of_nonneg_right h₁ P.left.1.le]

lemma arc_losses (h : LowAngle s t l) (hn : α ≠ β) (hm : 9 ≤ C.card)
    (h₄ : 4 ≤ (fullArcs X C D s t).card) :
    2*(fullArcs X C D s t).card ≤ (arcEnds X C D s t).card + (lostArcs X C D s t).card := by
  have h₅ : 5 ≤ ((arcEnds X C D s t).card:ℝ) := by exact_mod_cast (show 5 ≤ (arcEnds X C D s t).card by have := P.expand hn;omega)
  have h₆ : 4 ≤ ((fullArcs X C D s t).card:ℝ) := by exact_mod_cast h₄
  have he := mul_le_mul_of_nonneg_right h₅ P.left.1.le
  have hl := mul_le_mul_of_nonneg_right h₆ P.right.1.le
  have ha : 5*α ≤ π := he.trans P.end_sum
  have hh : α+β ≤ 0.701 := by linarith only [P.total_angle hn,he,hl,P.large_end h,pi_lt_d20]
  exact P.crowded full_sub lost_sub (fun _ _ _ => P.middle_loss hn hm ha hh)

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real
variable {α β : ℝ}

section
lemma deficit_upper (ha : 0 ≤ α) (hb : 0 ≤ β) (hb' : β ≤ π) : deficit α β ≤ 2*α*β := by
  have h := mul_le_mul (Real.sin_le ha) (Real.sin_le hb) (sin_nonneg_of_nonneg_of_le_pi hb hb') ha
  rw [deficit,cos_add]
  linarith only [h,mul_nonneg (sub_nonneg.mpr (cos_le_one α)) (sub_nonneg.mpr (cos_le_one β))]

lemma deficit_equal (D α : ℝ) :
    D^2*deficit α α = 2*cos α * fanChord D α^2 := by
  rw [deficit,← two_mul α,cos_two_mul,fanChord_sq]
  ring

lemma Pattern.broad {α β : ℝ} (P : Pattern X C D s t l α β) (h : LowAngle s t l) :
    0.34*D < fanChord D α := by
  obtain ⟨a,ha⟩ := P.full
  obtain ⟨b,c,F⟩ := P.spoke (full_sub ha)
  obtain ⟨d,Q⟩ := F.advance
  obtain ⟨u,R⟩ := F.rev.advance
  obtain ⟨hcd,z,hz,J,hzd⟩ := F.full_end P.H ha Q R
  have hh := P.low_offset P.H P.M h J.thin (P.M.le F.xc (rim_subset hz)
    (active_ne_rest (P.pin F.hc) (rim_sub hz)))
  have ht := J.low_chord hh hcd (F.full_chords P.H ha Q R) hzd
  rw [R.chord_eq,P.endAngle _ (F.rev.end_mem ha)] at ht
  exact ht

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma smaller_gap : s^2-t^2 < D^2-s^2 := by
  obtain ⟨hh,p,q,_,R,_⟩ := P.profile
  have hs := sin_pos_of_pos_of_lt_pi (add_pos P.left.1 P.right.1)
    (by linarith only [P.left.2,P.right.2,pi_pos])
  linarith only [P.formula R,mul_pos (mul_pos R.diff hh) hs]

lemma wide_fan (h : LowAngle s t l) (hn : α ≠ β)
    (hp : 8 ≤ (arcEnds X C D s t).card) (hk : 4 ≤ (fullArcs X C D s t).card) :
    D^2-t^2 < D^2*deficit α α := by
  have h₁ : 8 ≤ ((arcEnds X C D s t).card:ℝ) := by exact_mod_cast hp
  have h₂ : 4 ≤ ((fullArcs X C D s t).card:ℝ) := by exact_mod_cast hk
  have h₃ := mul_le_mul_of_nonneg_right h₁ P.left.1.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ P.right.1.le
  have ha : α ≤ 0.393 := by linarith only [h₃,P.end_sum,pi_lt_d20]
  have hb : β ≤ 0.106 := by linarith only [h₃,h₄,P.total_angle hn,pi_lt_d20,P.large_end h]
  have ht := mul_le_mul ha hb P.right.1.le (by norm_num)
  have hc : 0.9 ≤ cos α := by
    linarith only [cos_lower P.left.1.le ha (by norm_num)]
  have he : deficit α β ≤ 0.085 := by
    linarith only [ht,deficit_upper P.left.1.le P.right.1.le
      (by linarith only [P.right.2,pi_pos])]
  rw [deficit_equal]
  linarith only [P.relation,P.smaller_gap,mul_le_mul_of_nonneg_left he (sq_nonneg D),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (fanChord D α)),sq_nonneg D,
    (sq_lt_sq₀ (by have := P.pos;positivity) P.profile.1.le).mpr (P.broad h)]

lemma fan_missing (ha : a ∈ arcEnds X C D s t) (hb : b ∈ arcEnds X C D s t)
    (hab : dist a b = D) (h : D^2-t^2 < D^2*deficit α α) :
    fanBlock X D s t a b = ∅ := by
  have any {x y : Pt} {r} (F : FanEdge X D r a b x y) (hr : t ≤ r) (hh : 0 < r) : False := by
    have hx : x ∈ C := by
      by_contra hn
      exact P.no_leaf (P.ends_marked P.H ha) (mem_sdiff.mpr ⟨mem_pin' F.ha F.hx F.ax,hn⟩) F.ax
    have hy : y ∈ C := by
      by_contra hn
      exact P.no_leaf (P.ends_marked P.H hb) (mem_sdiff.mpr ⟨mem_pin' F.hb F.hy F.by',hn⟩) F.by'
    have Q : Spoke X C D s a b x := ⟨P.toWheel,end_sub ha,end_sub hb,hx,F.xb.symm,hab,F.ax⟩
    have J : Spoke X C D s b a y :=
      ⟨P.toWheel,end_sub hb,end_sub ha,hy,F.ya.symm,(dist_comm _ _).trans hab,F.by'⟩
    have hf := Q.deficit_eq J
    rw [P.endAngle _ ha,P.endAngle _ hb,F.xy] at hf
    linarith only [h,hf,(sq_le_sq₀ P.H.tpos.le hh.le).mpr hr]
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y⟩ hp
  rcases (mem_filter.mp hp).2 with h|h
  · exact any h P.H.lt.le P.positive
  exact any h le_rfl P.H.tpos

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

variable {α β : ℝ}
open Real

section
lemma low_arithmetic {m k p a i j w ρ g : ℕ} (_hk : 2 ≤ k) (_hp : k < p) (hp' : p ≤ 9)
    (ht : k+a ≤ m) (_hc : p+k ≤ m)
    (hl : m < a+ρ+3*i+i.choose 2+5*j) (hb : 2+w+ρ+i+2*j+g ≤ k)
    (he : 4 ≤ k → 2*k ≤ p+g) :
    4 ≤ k ∧ 8 ≤ p ∧ w = 0 ∧ m ≤ a + 6 := by
  have hw : w+ρ+i+2*j ≤ 2 := by
    by_cases h : 4 ≤ k
    · specialize he h; omega
    omega
  have hj : i ≤ 2 := by omega
  have hu : w+ρ+i+2*j ≤ 1 → ρ+3*i+i.choose 2+5*j ≤ 3 := by
    intro h
    interval_cases i <;> norm_num [Nat.choose] <;> omega
  have hv : ρ+3*i+i.choose 2+5*j ≤ 7 := by
    interval_cases i <;> norm_num [Nat.choose] <;> omega
  have h : 4 ≤ k := by
    by_contra! h
    specialize hu (by omega)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> norm_num [Nat.choose] at hl <;> omega
  specialize he h
  have hi : 2 ≤ ρ+i+2*j := by
    by_contra! hj'
    have h₀ : ρ+3*i+i.choose 2+5*j ≤ 3 := by
      interval_cases i <;> norm_num [Nat.choose] <;> omega
    omega
  omega

lemma Wheel.independent {A : Finset Pt} (G : Wheel X C D s) (ha : A ⊆ C) (hn : A.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ D) : 2*A.card < C.card := by
  have he : A ≠ C := by
    intro hi
    obtain ⟨a,hx⟩ := hn
    obtain ⟨b,_,P⟩ := G.spoke (ha hx)
    exact h _ hx _ (hi.symm ▸ P.hb) P.ab
  have hd : Disjoint A (linked C A D) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,y,hy,e⟩ := mem_linked.mp hy
    exact h _ hx _ hy e
  have := apart_sum ha linked_sub hd
  have := G.bigger ha hn he
  omega

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

theorem low_unequal (h : LowAngle s t l) (hn : α ≠ β)
    (hs : D^2 < 2*t^2-t*l) : False := by
  have L : TwoLayers X C D s t l := ⟨P.toWheel,P.H,P.M,h,hs⟩
  have he : 4 ≤ (fullArcs X C D s t).card →
      2*(fullArcs X C D s t).card ≤ (arcEnds X C D s t).card + (lostArcs X C D s t).card := by
    intro h'
    have := P.distinct_size hn
    have := P.expand hn
    exact P.arc_losses h hn (by omega) h'
  obtain ⟨hk,hp,hw,hm⟩ := low_arithmetic (P.full_two P.H) (P.expand hn)
    (P.at_most_nine h end_sub P.endAngle) (P.tight_size hn) (P.distinct_size hn)
    L.low_budget (P.joint_budget P.H P.M) he
  have hi : 2*(arcEnds X C D s t).card < C.card := by
    apply P.independent end_sub P.ends
    intro x hx y hy e
    have hu := P.fan_missing hx hy e (P.wide_fan h hn hp hk)
    rw [missingBlock, if_pos ⟨x,end_sub hx,y,end_sub hy,e,hu⟩] at hw
    contradiction
  rcases P.tight_case with h'|h'
  · omega
  have := P.at_most_nine h tight_sub h'
  omega

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real
variable {α β : ℝ}

section
def EqualAngles (C : Finset Pt) (D α : ℝ) := ∀ x ∈ C, opening C D x = α

lemma Wheel.angle_rigid (G : Wheel X C D s) (ha : a ∈ C) (hb : b ∈ C) (hab : dist a b = D)
    (hr : D+s = 2*D*cos α) (h : opening C D a + opening C D b = 2*α) :
    opening C D a = α := by
  obtain ⟨_,F⟩ := G.other ha hb hab
  obtain ⟨_,J⟩ := F.advance
  have hh := F.length J
  rw [h,cos_two_mul] at hh
  have h₁ := cos_add_cos (opening C D a) (opening C D b)
  rw [h,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₁
  have hp := G.pos
  have hs := G.positive
  have h₂ : 0 < cos α := pos_of_mul_pos_right (hr.symm.trans_gt (by positivity)) (by positivity)
  have h₃ : 1 ≤ cos ((opening C D a - opening C D b)/2) := by
    apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hp) h₂)
    have hk := congrArg (fun u => (u-D)^2) hr
    linarith only [hk,hh,congrArg (fun u => D^2*u) h₁,sq_cap (F.diagonal J)]
  have h₄ : |(opening C D a - opening C D b)/2| = 0 := by
    apply injOn_cos
    · exact ⟨abs_nonneg _,abs_le.mpr (by
        constructor <;> linarith only [F.angle_pos,J.angle_pos,F.narrow,J.narrow,pi_pos])⟩
    · exact ⟨le_rfl,pi_pos.le⟩
    rw [cos_abs,cos_zero]
    exact le_antisymm (cos_le_one _) h₃
  linarith only [h,abs_eq_zero.mp h₄]

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma equal_le (he : α = β) : C.card*α ≤ π := by
  have h : α ≤ π/C.card := by
    by_contra! h
    have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (show α ≤ π by linarith only [P.left.2,pi_pos]) h
    linarith only [mul_lt_mul_of_pos_left hc P.pos,P.ratio,P.equal_ratio he]
  rw [mul_comm]
  exact (le_div_iff₀ (show 0 < (C.card:ℝ) by
    exact_mod_cast (show 0 < C.card by have := P.seven;omega))).mp h

lemma at_equality (he : α = β) (hs : π ≤ C.card*α) : EqualAngles C D α := by
  have hr : D+s = 2*D*cos α := by linarith only [P.equal_ratio he]
  intro a ha
  obtain ⟨p,A,hp⟩ := P.held_core.walk P.two_vertices ha
  let k := C.card/2
  have h₁ : ∑ i ∈ range C.card, opening C D (p i) = π :=
    (A.sum_function _).symm.trans P.angle_sum
  have h₂ : ∑ i ∈ range C.card, opening C D (p (i+k)) = π :=
    (roll (fun i => opening C D (p i)) (fun i => by rw [A.period i]) k).trans h₁
  have h₃ (i : ℕ) : 2*α ≤ opening C D (p i) + opening C D (p (i+k)) := by
    by_contra! h
    have ht := cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ (opening C D (p i)+opening C D (p (i+k)))/2 by
        linarith only [(P.angle_bound (A.mem i)).1,(P.angle_bound (A.mem (i+k))).1])
      (show α ≤ π by linarith only [P.left.2,pi_pos]) (by linarith only [h])
    have h₄ := P.ratio_at (A.mem i) (A.mem (i+k)) (P.step_D A i)
    linarith only [mul_lt_mul_of_pos_left ht P.pos,h₄,hr]
  rw [← hp]
  apply P.angle_rigid (A.mem 0) (A.mem (0+k)) (P.step_D A 0) hr
  apply le_antisymm _ (h₃ 0)
  by_contra! hu
  have hh : ∑ _i ∈ range C.card, 2*α <
      ∑ i ∈ range C.card, (opening C D (p i)+opening C D (p (i+k))) :=
    sum_lt_sum (fun i _ => h₃ i) ⟨0,mem_range.mpr (by have := P.seven;omega),hu⟩
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,h₁,h₂] at hh
  linarith only [hh,hs]

lemma regular_of_low (h : LowAngle s t l) (he : α = β) (hm : 9 ≤ C.card) :
    EqualAngles C D α :=
  P.at_equality he (by
    have hn : 9 ≤ (C.card:ℝ) := by exact_mod_cast hm
    linarith only [P.low_equal h he,mul_le_mul_of_nonneg_right hn P.left.1.le])

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

variable {α β h : ℝ}

section
lemma ArcProfile.third_unique (A : ArcProfile D s t h) (B : ArcProfile D s r h)
    (ht : 0 ≤ t) (hr : 0 ≤ r) : t = r := by
  obtain ⟨_,p,q,g,R,hg,he,hf⟩ := A
  obtain ⟨_,u,v,k,S,hk,he',hf'⟩ := B
  have hp := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  have hq := (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)
  have hj := (sq_eq_sq₀ hk.le hg.le).mp (he'.trans he.symm)
  subst u v k
  have hh := mul_left_cancel₀ (sq_pos_of_pos R.pos).ne' (hf.trans hf'.symm)
  exact (sq_eq_sq₀ ht hr).mp (by linarith only [hh])

structure RegularRing (X C : Finset Pt) (D s t l α : ℝ) : Prop
    extends Pattern X C D s t l α α where
  common : EqualAngles C D α

namespace RegularRing
variable (R : RegularRing X C D s t l α)
include R

lemma side (P : Spoke X C D s a b c) (Q : Spoke X C D s b a d) : dist c d = s := by
  have he := P.deficit_eq Q
  rw [R.common _ P.ha,R.common _ P.hb,R.relation] at he
  exact (sq_eq_sq₀ dist_nonneg R.positive.le).mp (by linarith only [he])

lemma clear (ha : a ∈ C) (hx : x ∈ X) (hax : dist a x = D) : x ∈ C := by
  obtain ⟨_,_,P⟩ := R.spoke ha
  obtain ⟨_,Q⟩ := P.advance
  exact P.saturated Q (R.side P Q) hx hax

lemma all : active X D = C := by
  apply Subset.antisymm _ R.pin
  intro x hx
  obtain ⟨_,ha,e⟩ := R.partner hx
  exact R.clear ha (active_sub hx) ((dist_comm _ _).trans e)

lemma no_leaves : (leaves X C D).card = 0 := by simp [leaves,R.all]

lemma internal_zero : distMult (active X D) t = 0 := by
  apply empty_mult R.H.tpos
  intro x hx y hy h
  obtain ⟨⟨a,b⟩,hab,F⟩ := R.cover_pair (x,y) (mem_links.mpr ⟨hx,hy,h⟩) (R.H.lt.trans R.gap)
    (R.third_lower R.H).le R.H.tpos
  obtain ⟨ha,hb,e⟩ := mem_links.mp hab
  rw [R.all] at hx hy
  have P : Spoke X C D s a b x := ⟨R.toWheel,ha,hb,hx,F.xb.symm,e,F.ax⟩
  have Q : Spoke X C D s b a y := ⟨R.toWheel,hb,ha,hy,F.ya.symm,(dist_comm _ _).trans e,F.by'⟩
  exact R.H.lt.ne (h.symm.trans (R.side P Q))

lemma distance_t (P : Spoke X C D s a b c) (Q : Spoke X C D s b a d)
    (F : Inset X C D s s c a u z) : dist z d = t := by
  have hh : dist a d = dist a u := by
    rw [Q.chord_eq,F.chord_eq,R.common _ Q.ha,R.common _ F.ha]
  have h := F.profile (R.side P Q) hh rfl (P.near_sides Q F.toSpoke)
  rw [F.chord_eq,R.common _ F.ha] at h
  exact h.third_unique R.profile dist_nonneg R.H.tpos.le

lemma all_rim : rim X D s = heavy (rim X D s) C s := by
  apply Subset.antisymm _ heavy_sub
  intro x hx
  by_contra h
  obtain ⟨a,ha,hax⟩ := R.dry.contact hx
  obtain ⟨_,_,P⟩ := R.spoke (R.center_sub ha)
  obtain ⟨_,Q⟩ := P.advance
  obtain ⟨_,J⟩ := P.rev.advance
  obtain ⟨_,F⟩ := J.inset R.close
  exact P.no_solo R.H Q F (R.distance_t P Q F) (mem_sdiff.mpr ⟨hx,h⟩) hax

lemma rim_t (hx : x ∈ rim X D s) : (shell (active X D) x t).card ≤ 2 := by
  obtain ⟨a,ha,_,_,F⟩ := R.choice (R.all_rim ▸ hx)
  refine (card_le_card ?_).trans (R.two R.positive R.gap (R.pin (marks_sub ha)))
  intro y hy
  obtain ⟨hy,he⟩ := mem_shell.mp hy
  exact mem_shell.mpr ⟨hy,F.second_of_third R.H (rim_sub hx) hy he⟩

end RegularRing
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
lemma Nested.unique (F : Nested X C D s t a b c x) (J : Nested X C D s t a p q y) : x = y := by
  obtain ⟨r₁,s₁,k,R,hk,hx,_⟩ := F.metric
  obtain ⟨r₂,s₂,j,S,hj,hy,_⟩ := J.metric
  have he : blend b c (1/2) = blend p q (1/2) ∧ dist b c = dist p q := by
    rcases F.cases J.hb J.ab with h|h <;> rcases F.cases J.hc J.ac with h'|h'
    · exact (J.ne (h.trans h'.symm)).elim
    · rw [h,h'];exact ⟨rfl,rfl⟩
    · rw [h,h'];exact ⟨mid_flip _ _,dist_comm _ _⟩
    exact (J.ne (h.trans h'.symm)).elim
  rw [← he.2] at S
  have hp := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  have hq := (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)
  subst r₂ s₂
  rw [hx,hy,he.1,mul_right_cancel₀ R.positive.ne' (hk.trans hj.symm)]

def innerMarks (X C : Finset Pt) (D s t : ℝ) :=
  C.filter fun a => ∃ z ∈ unused X D s, ∃ b c, Nested X C D s t a b c z

lemma innerMarks_sub : innerMarks X C D s t ⊆ C := filter_subset _ _

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma inner_choice (H : Third X D s t) (hx : x ∈ innerCorners X C D s t) :
    ∃ a ∈ innerMarks X C D s t, ∃ b c, Nested X C D s t a b c x := by
  obtain ⟨hx,h⟩ := mem_heavy.mp hx
  obtain ⟨b,hb,c,hc,hn⟩ := one_lt_card.mp h
  obtain ⟨a,F⟩ := G.twice (G.third_lower H).le H.lt.le (G.third_inside H hx)
    (shell_sub hb) (shell_sub hc) hn (mem_shell.mp hb).2 (mem_shell.mp hc).2
  exact ⟨a,mem_filter.mpr ⟨F.ha,x,hx,b,c,F⟩,b,c,F⟩

lemma inner_le (H : Third X D s t) :
    (innerCorners X C D s t).card ≤ (innerMarks X C D s t).card := by
  apply relation_bound (fun x a => ∃ b c, Nested X C D s t a b c x)
    (fun _ hx => G.inner_choice H hx)
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,J⟩
  exact F.unique J

end Wheel

namespace RegularRing
variable {α : ℝ} (R : RegularRing X C D s t l α)
include R

lemma overlap : ∃ a b c z x, Inset X C D s s a b c z ∧ z ∈ rim X D s ∧
    x ∈ unused X D s ∧ Nested X C D s t a b c x := by
  have hu := two_between (fun _ hx => R.unused_two R.H hx)
  change _ ≤ _ + (innerCorners X C D s t).card at hu
  have hm : (rim X D s).card ≤ (wheelMarks X C D s).card := by
    exact (congrArg card R.all_rim).le.trans R.heavy_le
  have ht := R.H.many_t
  rw [R.third_count R.H,R.internal_zero] at ht
  have hw := bound_between (fun _ hx => R.rim_t hx)
  have hi := R.inner_le R.H
  have hn : ¬Disjoint (innerMarks X C D s t) (wheelMarks X C D s) := by
    intro h
    have := apart_sum innerMarks_sub marks_sub h
    have := R.sizes
    omega
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hn
  obtain ⟨_,z,hz,_,_,F⟩ := mem_filter.mp hb
  obtain ⟨_,x,hx,b,c,J⟩ := mem_filter.mp ha
  exact ⟨a,b,c,z,x,(J.must_mark (rim_subset hz) F.thin).1,hz,hx,J⟩

theorem high_only : ¬ LowAngle s t l := by
  intro h
  obtain ⟨_,_,_,_,_,F,hz,hx,J⟩ := R.overlap
  exact R.no_shared_corner R.H R.M h (rim_sub hz) (unused_sub hx) F.hb F.hc F.ne
    J.zb J.zc F.zb F.zc

end RegularRing

theorem Pattern.high_nine {α β : ℝ} (P : Pattern X C D s t l α β) (hm : 9 ≤ C.card) :
    ¬ LowAngle s t l := by
  intro h
  by_cases he : α = β
  · subst β
    exact RegularRing.high_only (show RegularRing X C D s t l α from
      ⟨P,P.regular_of_low h rfl hm⟩) h
  exact P.low_unequal h he (P.scale_nine P.H P.M hm)
end

section
structure HighAngle (X C : Finset Pt) (D s t l : ℝ) : Prop extends Wheel X C D s where
  H : Third X D s t
  M : Minimal X l
  high_q : ¬ LowAngle s t l

namespace HighAngle
variable (K : HighAngle X C D s t l)
include K

lemma strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2 := lt_of_not_ge K.high_q

lemma wide : l*D < s^2-t^2 := by
  have hh : D+l < Real.sqrt 3*s := by
    have hs : 1.7 ≤ Real.sqrt 3 := by
      nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [K.four_fifths,K.pos,(K.thin K.M).fraction,
      mul_le_mul_of_nonneg_right hs K.positive.le]
  linarith only [K.strict_q,mul_lt_mul_of_pos_right hh K.M.pos]

lemma projection (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t) :
    Real.sqrt 3*s*l < 2*along x y a ∧ 2*|turn x y a| < l*s := by
  have h := along_eq x y a
  have hh := coords x y a
  rw [hxy,hxa] at h hh
  have h₁ : Real.sqrt 3*s*l < 2*along x y a := by linarith only [K.strict_q,sq_cap hya,h]
  have hl := K.M.pos
  have hs := K.positive
  have he := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ Real.sqrt 3*s*l).trans h₁.le)).mpr h₁
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
  refine ⟨h₁,(sq_lt_sq₀ (by positivity) (by positivity)).mp ?_⟩
  rw [mul_pow,sq_abs]
  linarith only [he,hh]

lemma sharp (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ 2*s-D) : False := by
  have h₁ := (K.projection hxy hxa hya).2
  have hh := along_eq x y b
  rw [hxy,hxb,hyb] at hh
  have hh' := along_upper x y a
  rw [hxy,hxa] at hh'
  have ht : |turn x y b| ≤ l*s := by
    have h := coords x y b
    rw [hxy,hxb] at h
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg K.M.pos.le K.positive.le)).mp
    rw [sq_abs,mul_pow]
    linarith only [h,sq_nonneg (along x y b)]
  have h₂ := mul_le_mul h₁.le ht (abs_nonneg _) (mul_nonneg K.M.pos.le K.positive.le)
  rw [mul_assoc,← abs_mul] at h₂
  have hc := coord_dot x y a b
  rw [hxy] at hc
  have h₃ : 2*along x a b ≤ l*s + s^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos K.M.pos)
    linarith only [hc,h₂,le_abs_self (turn x y a*turn x y b),
      mul_le_mul_of_nonneg_left hh' (sq_nonneg l),congrArg (fun w => along x y a*w) hh]
  have h₄ := along_eq x a b
  rw [hxa,hxb] at h₄
  linarith only [h₃,h₄,sq_cap hab,mul_lt_mul_of_pos_left (K.thin K.M).fraction K.positive,
    mul_pos (sub_pos.mpr K.gap) (sub_pos.mpr K.four_fifths),sq_pos_of_pos (sub_pos.mpr K.gap)]

lemma rim_one (hx : x ∈ rim X D s) :
    (shell (unused X D s) x l).card ≤ 1 := by
  obtain ⟨a,ha,hax⟩ := K.dry.contact hx
  apply card_le_one.mpr
  intro y hy z hz
  by_contra hn
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have hxa := (dist_comm _ _).trans hax
  have h₁ := (K.projection hxy hxa (K.H.unused_le hy (K.sub (K.center_sub ha)))).1
  have h₂ := (K.projection hxz hxa (K.H.unused_le hz (K.sub (K.center_sub ha)))).1
  rw [along_commute] at h₁ h₂
  have hl := K.M.pos
  have hs := K.positive
  have he : Real.sqrt 3*s*l < along x a y+along x a z := by linarith only [h₁,h₂]
  have he' := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ Real.sqrt 3*s*l).trans he.le)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he'
  have hh := (sq_le_sq₀ hl.le dist_nonneg).mpr (K.M.le (rest_sub (unused_sub hy))
    (rest_sub (unused_sub hz)) hn)
  linarith only [he',cone_sq hxa hxy hxz,mul_le_mul_of_nonneg_left hh (sq_nonneg s)]

end HighAngle
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma acute : α+β < π/2 := by
  by_contra! h
  have ha : π/6 < α := by linarith only [h,P.right.2]
  have hb : π/6 < β := by linarith only [h,P.left.2]
  have hp : π/6 ≤ π/3 := by linarith only [pi_pos]
  have h₁ := deficit_strict (show 0 < π/6 by positivity) hp
    (show 0 ≤ π/6 by positivity) P.left.2.le ha
  rw [deficit_symm _ α] at h₁
  have h₂ := deficit_strict P.left.1 P.left.2.le (show 0 ≤ π/6 by positivity) P.right.2.le hb
  have hd := h₁.trans h₂
  rw [deficit,show π/6+π/6 = π/3 by ring,cos_pi_div_three,cos_pi_div_six] at hd
  have h₃ : 0.4 < deficit α β := by
    have hh : 1.7 < Real.sqrt 3 := by
      nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hd,hh]
  have hs := (sq_lt_sq₀ (by have := P.pos;positivity)
    (by have := P.positive;positivity)).mpr P.four_fifths
  linarith only [P.relation,mul_lt_mul_of_pos_left h₃ (sq_pos_of_pos P.pos),hs,sq_nonneg D]

lemma core_gt {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    p-q < fanChord D α := by
  obtain ⟨a,ha⟩ := P.ends
  obtain ⟨b,c,Q⟩ := P.spoke (end_sub ha)
  have h := P.core_far (P.offset R).1 Q.hb (P.pin Q.hc) Q.ne
  rwa [Q.chord_eq,P.endAngle a ha] at h

lemma strong_gap {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    2*(p-q)^2 < D^2-2*s^2+t^2 := by
  have he : 2*p*fanChord D α*sin (α+β) =
      D^2-s^2+(fanChord D α)^2+(fanChord D α)^2*cos (α+β) := by
    rw [P.relation_sin,P.radial_formula R,fanChord,
      show α/2+β=(α+β)-α/2 by ring,sin_sub]
    ring
  have hh := cos_pos_of_mem_Ioo (show α+β ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [P.left.1,P.right.1,pi_pos],P.acute⟩)
  have hk := (sq_lt_sq₀ R.diff.le P.profile.1.le).mpr (P.core_gt R)
  have hl : p-q < fanChord D α*sin (α+β) := by
    apply lt_of_mul_lt_mul_left _ R.hp
    linarith only [R.peak,hk,he,mul_nonneg (sq_nonneg (fanChord D α)) hh.le]
  linarith only [P.formula R,mul_lt_mul_of_pos_left hl R.diff]

lemma thin_gap : 2*l^2 < D^2-2*s^2+t^2 := by
  obtain ⟨_,p,q,_,R,_⟩ := P.profile
  linarith only [P.strong_gap R,(sq_le_sq₀ P.M.pos.le R.diff.le).mpr (P.offset R).2]

lemma separated_marks : Disjoint (tightMarks X C D l) (innerMarks X C D s t) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨_,x,hx,b,c,J⟩ := mem_filter.mp hb
  obtain ⟨z,hz,F,he⟩ := P.tight_in P.M ha J.toSpoke
  have hn : z ≠ x := by
    rintro rfl
    exact (mem_sdiff.mp hx).2 hz
  have h₁ := corner_sq F.ne (ne_of_length he P.M.pos) F.ab F.ac F.zb F.zc
  have h₂ := corner_sq F.ne hn F.zb F.zc J.zb J.zc
  rw [he] at h₁
  have h₃ := P.M.le (rim_subset hz) (rest_sub (unused_sub hx)) hn
  have hw := P.below_third P.H (rim_sub hz) (unused_sub hx)
  have hl := (P.layer_gap P.H (P.thin P.M))
  have h₄ : 0 < s^2-t^2+dist z x^2 := by linarith only [hl,sq_nonneg l,sq_nonneg (dist z x)]
  have hu : (s^2-t^2+dist z x^2)*l < (D^2-s^2-l^2)*dist z x := by
    have h₅ : 0 < D^2-s^2-l^2-l*(dist z x+l) := by
      have h₆ : 2*l < 0.7*s := by linarith only [(P.thin P.M).fraction,P.four_fifths,P.pos]
      linarith only [(P.thin P.M).linear,mul_lt_mul_of_pos_left h₆ P.M.pos,
        mul_lt_mul_of_pos_left (hw.trans P.H.lt) P.M.pos,sq_nonneg l,mul_pos P.M.pos P.positive]
    linarith only [mul_lt_mul_of_pos_left P.thin_gap P.M.pos,mul_nonneg (sub_nonneg.mpr h₃) h₅.le]
  have ht := (sq_lt_sq₀ (mul_pos h₄ P.M.pos).le ((mul_pos h₄ P.M.pos).le.trans hu.le)).mpr hu
  rw [mul_pow,mul_pow (D^2-s^2-l^2),h₁] at ht
  have hh : (s^2-t^2+dist z x^2)^2 = (4*t^2-dist b c^2+4*(s^2-t^2))*dist z x^2 := by
    linarith only [h₂]
  rw [hh] at ht
  linarith only [ht]

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
namespace HighAngle
variable (K : HighAngle X C D s t l)
include K

lemma identical (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l)
    (ha : a ∈ C) (hxa : dist x a = s) : dist y a = s := by
  by_contra hn
  have hya := K.H.cap_t (rim_subset hy) (K.sub ha)
    (lt_of_le_of_ne (K.rest_limit (rim_sub hy) (K.sub ha)) hn)
  obtain ⟨b,hb,hby⟩ := K.dry.contact hy
  replace hb := K.center_sub hb
  have hyb := (dist_comm _ _).trans hby
  have hne : a ≠ b := by rintro rfl; exact hn hyb
  by_cases hxb : dist x b = s
  · obtain ⟨_,F⟩ := K.double K.close (K.rest_disks (rim_sub hx)) ha hb hne hxa hxb
    exact K.sharp hxy hxa hya hxb hyb F.width_lt.le
  have hh := K.H.cap_t (rim_subset hx) (K.sub hb)
    (lt_of_le_of_ne (K.rest_limit (rim_sub hx) (K.sub hb)) hxb)
  have h₁ := along_eq x y a
  have h₂ := along_eq x y b
  rw [hxy,hxa] at h₁
  rw [hxy,hyb] at h₂
  have h₃ : l*dist a b < along x y a-along x y b := by
    linarith only [h₁,h₂,sq_cap hya,sq_cap hh,K.wide,
      mul_le_mul_of_nonneg_left (K.bound _ (K.sub ha) _ (K.sub hb)) K.M.pos.le]
  have he := coords_dist x y a b
  rw [hxy,← mul_pow] at he
  have hl := mul_nonneg K.M.pos.le (dist_nonneg (x:=a) (y:=b))
  linarith only [he,(sq_lt_sq₀ hl (hl.trans h₃.le)).mpr h₃,sq_nonneg (turn x y a-turn x y b)]

lemma no_inset (F : Inset X C D s s a b c x) (hx : x ∈ rim X D s)
    (hy : y ∈ rim X D s) : dist x y ≠ l := by
  intro hxy
  obtain ⟨p,J⟩ := K.double K.close (K.rest_disks (rim_sub hy)) F.hb F.hc F.ne
    (K.identical hx hy hxy F.hb F.zb) (K.identical hx hy hxy F.hc F.zc)
  by_cases h : a = p
  · subst p;exact (ne_of_length hxy K.M.pos) (F.unique J)
  exact K.no_four F.xa J.xa F.xb F.xc h F.ne F.ab F.ac J.ab J.ac

lemma solo_edge (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    x ∈ solo X C D s := by
  apply mem_sdiff.mpr
  refine ⟨hx,fun h => ?_⟩
  obtain ⟨_,_,_,_,F⟩ := K.choice h
  exact K.no_inset F hx hy hxy

lemma rim_forest :
    distMult (rim X D s) l + (singles X C D s).card ≤ (solo X C D s).card := by
  have he : distMult (rim X D s) l = distMult (solo X C D s) l := by
    have ha : active (rim X D s) l = active (solo X C D s) l := by
      ext x
      rw [mem_active,mem_active]
      exact ⟨fun ⟨hx,y,hy,h⟩ => ⟨K.solo_edge hx hy h,y,
        K.solo_edge hy hx ((dist_comm _ _).trans h),h⟩,fun ⟨hx,y,hy,h⟩ =>
        ⟨solo_sub hx,y,solo_sub hy,h⟩⟩
    rw [← active_eq,ha,active_eq]
  rw [he,← K.solo_count]
  refine partition_arcs K.positive K.M.pos (fun _ hx _ hy =>
    K.rest_limit (rim_sub (solo_sub hx)) (rim_subset (solo_sub hy))) ?_
  intro x hx y hy hxy
  obtain ⟨a,ha,e⟩ := K.dry.contact (solo_sub hx)
  exact ⟨a,K.center_sub ha,e,(dist_comm _ _).trans (K.identical
    (solo_sub hx) (solo_sub hy) hxy (K.center_sub ha) ((dist_comm _ _).trans e))⟩

end HighAngle
end

section
def endRim (X C : Finset Pt) (D s t : ℝ) :=
  (rim X D s).filter (fun x => ∃ a ∈ arcEnds X C D s t, ∃ b c, Inset X C D s s a b c x)

def exposedU (X C : Finset Pt) (D s t : ℝ) := linked (unused X D s) C t

lemma endRim_sub : endRim X C D s t ⊆ rim X D s := filter_subset _ _
lemma exposed_sub : exposedU X C D s t ⊆ unused X D s := linked_sub
lemma unused_subset : unused X D s ⊆ X := unused_sub.trans rest_sub

lemma Inset.same_vertex (F : Inset X C D s s a b c x) (J : Inset X C D s s p u v x) :
    a = p := by
  by_contra h
  exact F.no_four F.xa J.xa F.xb F.xc h F.ne F.ab F.ac
    ((J.eq_iff F.hb).mp F.zb) ((J.eq_iff F.hc).mp F.zc)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma endRim_size (H : Third X D s t) :
    (endRim X C D s t).card = (arcEnds X C D s t).card := by
  apply le_antisymm
  · apply relation_bound (fun x a => ∃ b c, Inset X C D s s a b c x)
      (fun _ hx => (mem_filter.mp hx).2)
    rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,J⟩
    exact F.unique J
  apply relation_bound (fun a x => ∃ b c, Inset X C D s s a b c x)
  · intro a ha
    obtain ⟨_,x,hx,b,c,F⟩ := mem_filter.mp (G.ends_marked H ha)
    exact ⟨x,mem_filter.mpr ⟨hx,a,ha,b,c,F⟩,b,c,F⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,J⟩
  exact F.same_vertex J

lemma unused_bound (H : Third X D s t) :
    betweenCount (unused X D s) C t ≤
      (exposedU X C D s t).card + (innerMarks X C D s t).card := by
  have h := two_between (W:=exposedU X C D s t) (fun _ hx => G.unused_two H (exposed_sub hx))
  rw [between_restrict]
  refine h.trans (Nat.add_le_add_left ((card_le_card ?_).trans (G.inner_le H)) _)
  intro x hx
  exact mem_heavy.mpr ⟨exposed_sub (mem_heavy.mp hx).1,(mem_heavy.mp hx).2⟩

lemma degree_exposed (H : Third X D s t) (M : Minimal X l) (hx : x ∈ exposedU X C D s t) :
    (shell (unused X D s) x l).card ≤ 3 := by
  obtain ⟨_,p,hp,e⟩ := mem_linked.mp hx
  apply M.contact_three unused_subset (ne_of_length e H.tpos)
  intro y hy
  rw [e,dist_comm]
  exact H.unused_le hy (G.sub hp)

end Wheel
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

namespace HighAngle
variable (K : HighAngle X C D s t l)
include K

lemma short_u (_hx : x ∈ unused X D s) : (shell (unused X D s) x l).card +
    3*(if x ∈ exposedU X C D s t then 1 else 0) ≤ 6 := by
  split
  · rename_i hh; have := K.degree_exposed K.H K.M hh;omega
  simpa using (card_le_card (shell_mono (unused_subset : unused X D s ⊆ X))).trans (K.M.six x)

lemma budget_u :
    2*distMult (unused X D s) l + 3*(exposedU X C D s t).card ≤ 6*(unused X D s).card := by
  have hh := sum_le_sum (s:=unused X D s) (fun _ hx => K.short_u hx)
  rw [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr exposed_sub,
    sum_const,smul_eq_mul] at hh
  rw [← between_self _ K.M.pos]
  unfold betweenCount
  omega

end HighAngle
end

section
namespace HighAngle
variable (K : HighAngle X C D s t l)
include K

lemma short_rim_le {A : Finset Pt} (hA : A ⊆ rim X D s) :
    betweenCount A (unused X D s) l ≤ A.card := by
  simpa using bound_between (A:=A) (fun _ hx => K.rim_one (hA hx))

lemma short_rim_split {A : Finset Pt} (hA : A ⊆ rim X D s) :
    betweenCount (rim X D s) (unused X D s) l + A.card ≤
      (rim X D s).card + betweenCount A (unused X D s) l := by
  rw [between_sum _ _ _ _ hA]
  have := K.short_rim_le (sdiff_subset : rim X D s \ A ⊆ rim X D s)
  have := card_sdiff_add_card_eq_card hA
  omega

lemma short_total :
    X.card + (singles X C D s).card + (arcEnds X C D s t).card <
      (solo X C D s).card + (rim X D s).card +
      betweenCount (endRim X C D s t) (unused X D s) l + distMult (unused X D s) l +
      (tightMarks X C D l).card + (leaves X C D).card + saving X C D s l := by
  have h := K.min_total K.M
  rw [split_mult (rim_sub (s:=s)) K.M.pos] at h
  have := K.rim_forest
  have := K.short_rim_split (endRim_sub (X:=X) (C:=C) (D:=D) (s:=s) (t:=t))
  have := K.endRim_size K.H
  unfold unused at *
  omega

end HighAngle
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma high_budget (h : ¬ LowAngle s t l) :
    (arcEnds X C D s t).card + 3 + 3*(unused X D s).card ≤
    (fullArcs X C D s t).card + betweenCount (endRim X C D s t) (unused X D s) l +
    (exposedU X C D s t).card + distMult (unused X D s) l := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  have := K.short_total
  have := P.unused_bound P.H
  have := apart_sum tight_sub innerMarks_sub P.separated_marks
  have := P.third_count P.H
  have := P.slot_busy P.H
  have := P.total_cost P.H P.M
  have := P.both_count P.H
  have := P.H.many_t
  have := P.sizes
  have := P.many
  have := P.edges
  have := solo_add (X:=X) (C:=C) (D:=D) (s:=s)
  omega

end Pattern
end

section
lemma Inset.height {p q : ℝ} (F : Inset X C D s s a b c z)
    (R : Radial D s s (dist b c) p q) : dist a z = p-q := by
  obtain ⟨u,v,S,e⟩ := F.radial
  rw [e,(sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm),
    (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)]

lemma parallel_heights {p q v : ℝ} (F : Inset X C D s s a b c z)
    (J : Nested X C D s t a b c x) (R : Radial D s s (dist b c) p q)
    (S : Radial D s t (dist b c) p v) (ht : t < s) : dist z x = q-v := by
  obtain ⟨u,w,_,H,_,_,hx,_⟩ := J.metric
  have hp := (sq_eq_sq₀ H.hp R.hp).mp (H.outer.trans R.outer.symm)
  have hw := (sq_eq_sq₀ H.hq S.hq).mp (H.inner.trans S.inner.symm)
  rw [hp,hw] at hx
  obtain ⟨k,hk,he⟩ := F.coefficient R (F.height R)
  have hb := along_eq a b x
  have hc := along_eq a c x
  have hz := along_eq a z x
  rw [F.ab,hx,dist_comm b x,J.zb] at hb
  rw [F.ac,hx,dist_comm c x,J.zc] at hc
  rw [hx,F.height R,he] at hz
  rw [show along a b x + along a c x = 2*p*(p-v) by
    linarith only [hb,hc,S.outer,S.inner]] at hz
  have hv : v ≤ q := (sq_le_sq₀ S.hq R.hq).mp (by
    linarith only [S.inner,R.inner,(sq_lt_sq₀ S.rp.le S.mid.le).mpr ht])
  apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hv)).mp
  linarith only [hz,congrArg (fun r => r*(p-v)) hk]

lemma equality_heights {p q v : ℝ} (F : Inset X C D s s a b c z)
    (R : Radial D s s (dist b c) p q) (S : Radial D s t (dist b c) p v)
    (h₁ : dist x b ≤ t) (h₂ : dist x c ≤ t) (h : dist z x ≤ q-v) :
    dist x b = t ∧ dist x c = t := by
  let w := blend b c (1/2)
  have hz : dist z w = q :=
    (sq_eq_sq₀ dist_nonneg R.hq).mp ((midpoint_sq F.zb F.zc).trans R.inner.symm)
  have ha : v ≤ dist x w := by linarith only [hz,h,dist_triangle z x w]
  have hb : dist x w ^2 = (dist x b^2+dist x c^2)/2 - dist b c^2/4 := by
    simp only [dist_sq_pt,w,blend,mkPt_zero,mkPt_one]
    ring
  have he := (sq_le_sq₀ S.hq dist_nonneg).mpr ha
  constructor <;> apply (sq_eq_sq₀ dist_nonneg S.rp.le).mp <;>
    linarith only [sq_cap h₁,sq_cap h₂,hb,he,S.inner]
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma height_gap {p q v : ℝ} (R : Radial D s s (fanChord D α) p q)
    (S : Radial D s t (fanChord D α) p v) : q-v < p-q := by
  by_contra! hh
  have h : v ≤ 2*q-p := by linarith only [hh]
  linarith only [(sq_le_sq₀ S.hq (S.hq.trans h)).mpr h,P.strong_gap R,
    R.inner,R.outer,S.inner]

end Pattern
end

section
lemma Inset.contact_list (F : Inset X C D s s a b c z)
    (H : Third X D s t) (hx : x ∈ unused X D s) (h₁ : dist x b = t) (h₂ : dist x c = t) :
    shell C x t = shell C a D := by
  rw [F.list]
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨mem_shell.mpr ⟨F.hb,h₁⟩,
      singleton_subset_iff.mpr (mem_shell.mpr ⟨F.hc,h₂⟩)⟩
  rw [card_pair F.ne]
  exact F.unused_two H hx

def matched (X C : Finset Pt) (D s t : ℝ) (x z : Pt) :=
  ∃ a b c, Inset X C D s s a b c z ∧ shell C x t = shell C a D

lemma matched_exposed (h : matched X C D s t x z) (hx : x ∈ unused X D s) :
    x ∈ exposedU X C D s t := by
  obtain ⟨a,b,c,F,he⟩ := h
  have hb : b ∈ shell C x t := by rw [he,F.list];simp
  exact mem_linked.mpr ⟨hx,b,F.hb,(mem_shell.mp hb).2⟩

lemma matched_unique (h : matched X C D s t x z) (h' : matched X C D s t x y) :
    z = y := by
  obtain ⟨a,b,c,F,he⟩ := h
  obtain ⟨p,u,v,J,hf⟩ := h'
  have h₁ : b ∈ shell C p D := by rw [← hf,he,F.list];simp
  have h₂ : c ∈ shell C p D := by rw [← hf,he,F.list];simp
  by_cases ha : a = p
  · subst p;exact F.unique J
  exact (F.no_four F.xa J.xa F.xb F.xc ha F.ne F.ab F.ac
    (mem_shell.mp h₁).2 (mem_shell.mp h₂).2).elim

lemma matched_count {W : Finset Pt}
    (h : ∀ x ∈ unused X D s, ∀ z ∈ W, dist z x = l → matched X C D s t x z) :
    betweenCount W (unused X D s) l ≤ (exposedU X C D s t).card := by
  rw [between_comm,between_restrict]
  have hs : linked (unused X D s) W l ⊆ exposedU X C D s t := by
    intro x hx
    obtain ⟨hx,z,hz,e⟩ := mem_linked.mp hx
    exact matched_exposed (h _ hx _ hz ((dist_comm _ _).trans e)) hx
  refine le_trans ?_ (card_le_card hs)
  have hu (x) (hx : x ∈ linked (unused X D s) W l) : (shell W x l).card ≤ 1 := by
    refine card_le_one.mpr fun z hz y hy => ?_
    exact matched_unique (h _ (linked_sub hx) _ (shell_sub hz)
      ((dist_comm _ _).trans (mem_shell.mp hz).2))
      (h _ (linked_sub hx) _ (shell_sub hy) ((dist_comm _ _).trans (mem_shell.mp hy).2))
  simpa using bound_between hu

lemma Inset.matched_of_le {p q v : ℝ} (F : Inset X C D s s a b c z)
    (H : Third X D s t) (R : Radial D s s (dist b c) p q)
    (S : Radial D s t (dist b c) p v)
    (hx : x ∈ unused X D s) (h : dist z x ≤ q-v) : matched X C D s t x z := by
  obtain ⟨e,f⟩ := equality_heights F R S (H.unused_le hx F.xb) (H.unused_le hx F.xc) h
  exact ⟨a,b,c,F,F.contact_list H hx e f⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma overlap_bound (F : Inset X C D s s a b c z) (hz : z ∈ rim X D s)
    (hx : x ∈ unused X D s) (J : Nested X C D s t a b c x)
    (ha : opening C D a = α) :
    ∃ p q v : ℝ, Radial D s s (fanChord D α) p q ∧ Radial D s t (fanChord D α) p v ∧
      l ≤ q-v ∧ l < p-q := by
  obtain ⟨p,q,R,_⟩ := F.radial
  obtain ⟨w,v,_,S,_⟩ := J.metric
  have h := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  subst w
  have he := parallel_heights F J R S P.H.lt
  have hh : z ≠ x := by rintro rfl;exact (mem_sdiff.mp hx).2 hz
  have hl := (P.M.le (rim_subset hz) (unused_subset hx) hh).trans_eq he
  rw [F.chord_eq,ha] at R S
  exact ⟨p,q,v,R,S,hl,hl.trans_lt (P.height_gap R S)⟩

end Pattern
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α : ℝ}
open Real

namespace RegularRing
variable (R : RegularRing X C D s t l α)
include R

lemma match_all :
    (tightMarks X C D l).card = 0 ∧
      betweenCount (rim X D s) (unused X D s) l ≤ (exposedU X C D s t).card := by
  obtain ⟨a,b,c,z,x,F,hz,hx,J⟩ := R.overlap
  obtain ⟨p,q,v,S,T,h,hl⟩ := R.overlap_bound F hz hx J (R.common _ F.ha)
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨_,_,Q⟩ := R.spoke (tight_sub hy)
    obtain ⟨_,_,I,he⟩ := R.tight_in R.M hy Q
    rw [← R.common _ Q.ha,← Q.chord_eq] at S
    exact hl.ne (he.symm.trans (I.height S))
  apply matched_count
  intro u hu y hy e
  obtain ⟨_,_,_,_,I⟩ := R.choice (R.all_rim ▸ hy)
  rw [← R.common _ I.ha,← I.chord_eq] at S T
  exact I.matched_of_le R.H S T hu (e.le.trans h)

theorem impossible : False := by
  have K : HighAngle X C D s t l := ⟨R.toWheel,R.H,R.M,R.high_only⟩
  have h := R.min_total R.M
  rw [split_mult (rim_sub (s:=s)) R.M.pos] at h
  obtain ⟨ht,hb⟩ := R.match_all
  have hs : saving X C D s l = 0 := by simp [saving,R.no_leaves]
  have he : (solo X C D s).card = 0 := by
    have := solo_add (X:=X) (C:=C) (D:=D) (s:=s)
    rw [← R.all_rim] at this
    omega
  have h₁ := card_le_card (marks_sub (X:=X) (C:=C) (D:=D) (s:=s))
  have h₂ := R.heavy_le
  rw [← R.all_rim] at h₂
  have h₃ := R.edges
  rw [← R.all_rim] at h₃
  have := R.many
  have := R.internal
  have := R.sizes
  have := K.rim_forest
  have := K.budget_u
  unfold unused at *
  omega

end RegularRing
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

open Real

section
def ahead (x p y : Pt) := if 0 ≤ bearing x p y then bearing x p y else bearing x p y + 2*π

lemma ahead_range (x p y : Pt) : 0 ≤ ahead x p y ∧ ahead x p y ≤ 2*π := by
  have h := bearing_range x p y
  unfold ahead
  split <;> constructor <;> linarith [h.1,h.2,pi_pos]

lemma ahead_cos (x p y : Pt) : cos (ahead x p y) = cos (bearing x p y) := by
  unfold ahead
  split <;> simp only [cos_add_two_pi]

lemma ahead_sin (x p y : Pt) : sin (ahead x p y) = sin (bearing x p y) := by
  unfold ahead
  split <;> simp only [sin_add_two_pi]

lemma ahead_pair (hp : x ≠ p) (hy : dist x y = l) (hz : dist x z = l) :
    2*cos (ahead x p z-ahead x p y)*l^2 = 2*l^2-dist y z^2 := by
  have h := relative_cos hp y z
  have he := along_eq x y z
  rw [hy,hz,cos_sub] at h
  rw [hy,hz] at he
  rw [cos_sub,ahead_cos,ahead_cos,ahead_sin,ahead_sin]
  linarith only [h,he]

lemma ahead_gap (hp : x ≠ p) (hl : 0 < l) (hy : dist x y = l) (hz : dist x z = l)
    (hd : l ≤ dist y z) (he : ahead x p y ≤ ahead x p z) :
    π/3 ≤ ahead x p z-ahead x p y ∧ ahead x p z-ahead x p y ≤ 5*π/3 := by
  have hc : cos (ahead x p z-ahead x p y) ≤ cos (π/3) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
    rw [cos_pi_div_three]
    linarith only [ahead_pair hp hy hz,(sq_le_sq₀ hl.le dist_nonneg).mpr hd]
  constructor
  · by_contra! ht
    exact hc.not_gt (cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.mpr he)
      (by linarith only [pi_pos]) ht)
  by_contra! ht
  have hh := cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2*π-(ahead x p z-ahead x p y) by
      linarith only [(ahead_range x p z).2,(ahead_range x p y).1])
    (show π/3 ≤ π by linarith only [pi_pos]) (by linarith only [ht])
  rw [cos_two_pi_sub] at hh
  exact hc.not_gt hh

lemma Minimal.hexagon {U : Finset Pt} (M : Minimal X l) (hs : U ⊆ X)
    (hp : p ∈ shell U x l) (h : (shell U x l).card = 6) :
    2 ≤ (shell U p l ∩ shell U x l).card := by
  let A := (shell U x l).erase p
  have ha : A.card = 5 := by have := card_erase_add_one hp; unfold A;omega
  have hxp := (mem_shell.mp hp).2
  have hn := ne_of_length hxp M.pos
  have hh : ahead x p p = 0 := by simp [ahead,bearing_self hn]
  have gap (y) (hy : y ∈ shell U x l) (z) (hz : z ∈ shell U x l) (hne : y ≠ z)
      (he : ahead x p y ≤ ahead x p z) :=
    ahead_gap hn M.pos (mem_shell.mp hy).2 (mem_shell.mp hz).2
      (M.le (hs (shell_sub hy)) (hs (shell_sub hz)) hne) he
  obtain ⟨y,hy,z,hz,he⟩ := bound_spaced (r:=π/3) (ahead x p)
    (card_pos.mp (show 0 < A.card by omega))
    (fun _ hy _ hz hn he => (gap _ (mem_erase.mp hy).2 _ (mem_erase.mp hz).2 hn he).1)
  rw [ha] at he
  push_cast at he
  obtain ⟨hny,hy⟩ := mem_erase.mp hy
  obtain ⟨hnz,hz⟩ := mem_erase.mp hz
  have h₁ := (gap _ hp _ hy hny.symm (by rw [hh];exact (ahead_range _ _ _).1)).1
  have h₂ := (gap _ hp _ hz hnz.symm (by rw [hh];exact (ahead_range _ _ _).1)).2
  have ht : y ≠ z := by rintro rfl; linarith only [he,pi_pos]
  have hu := ahead_pair hn hxp (mem_shell.mp hy).2
  have hv := ahead_pair hn hxp (mem_shell.mp hz).2
  rw [show ahead x p y-ahead x p p = π/3 by linarith only [he,h₁,h₂],cos_pi_div_three] at hu
  rw [show ahead x p z-ahead x p p = 2*π-π/3 by linarith only [he,h₁,h₂],
    cos_two_pi_sub,cos_pi_div_three] at hv
  exact one_lt_card.mpr ⟨y,mem_inter.mpr ⟨mem_shell.mpr ⟨shell_sub hy,
      (sq_eq_sq₀ dist_nonneg M.pos.le).mp (by linarith only [hu])⟩,hy⟩,
    z,mem_inter.mpr ⟨mem_shell.mpr ⟨shell_sub hz,
      (sq_eq_sq₀ dist_nonneg M.pos.le).mp (by linarith only [hv])⟩,hz⟩,ht⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {U A : Finset Pt}

section
namespace Minimal
variable (M : Minimal X l)
include M

lemma degree (h : U ⊆ X) (x : Pt) : (shell U x l).card ≤ 6 :=
  (card_le_card (shell_mono h)).trans (M.six x)

lemma all_common (h : U ⊆ X) (hd : (shell U x l).card ≤ 3)
    (hx : x ∈ U) (hy : y ∈ shell U x l) (he : (shell U y l).card = 6)
    (hz : z ∈ shell U x l) (hn : z ≠ y) : dist y z = l := by
  have hh := M.hexagon h (mem_shell.mpr ⟨hx,(dist_comm _ _).trans (mem_shell.mp hy).2⟩) he
  have hm : shell U x l ∩ shell U y l = (shell U x l).erase y := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_inter.mp hp
      exact mem_erase.mpr ⟨(ne_of_length (mem_shell.mp hp').2 M.pos).symm,hp⟩
    have := card_erase_add_one hy
    omega
  exact (mem_shell.mp (mem_inter.mp (hm.symm ▸ mem_erase.mpr ⟨hn,hz⟩)).2).2

lemma two_spare (h : U ⊆ X) (hd : (shell U x l).card = 3) (hx : x ∈ U) :
    2 ≤ ((shell U x l).filter fun y => (shell U y l).card < 6).card := by
  let f (y : Pt) := (shell U y l).card < 6
  have hs : ((shell U x l).filter (fun y => ¬ f y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra hn
    obtain ⟨hy,hey⟩ := mem_filter.mp hy
    obtain ⟨hz,hez⟩ := mem_filter.mp hz
    have hu {z} := M.all_common (z:=z) h hd.le hx hy (le_antisymm (M.degree h _) (le_of_not_gt hey))
    have hv {w} := M.all_common (z:=w) h hd.le hx hz (le_antisymm (M.degree h _) (le_of_not_gt hez))
    obtain ⟨w,hw,hout⟩ := exists_mem_notMem_of_card_lt_card
      (show ({y,z} : Finset Pt).card < (shell U x l).card by rw [card_pair hn,hd];decide)
    have hnw : w ≠ y ∧ w ≠ z := by simpa using hout
    have hxy := (mem_shell.mp hy).2
    have hxz := (mem_shell.mp hz).2
    have hxw := (mem_shell.mp hw).2
    have hh := rhombus (ne_of_length hxy M.pos) hnw.2.symm hxz hxw
      (hu hz (Ne.symm hn)) (hu hw hnw.1)
    rw [hxy,hv hw hnw.2] at hh
    linarith only [hh,sq_pos_of_pos M.pos]
  have hh := card_filter_add_card_filter_not (s:=shell U x l) f
  change 2 ≤ ((shell U x l).filter f).card
  omega

end Minimal
end

section
namespace Minimal
variable (M : Minimal X l)
include M

lemma many_spare (h : U ⊆ X) (hd : 2 ≤ (shell U x l).card)
    (he : (shell U x l).card ≤ 3) (hx : x ∈ U) :
    2 ≤ ((shell U x l).filter fun y => (shell U y l).card < 6).card := by
  rcases he.eq_or_lt with he|he
  · exact M.two_spare h he hx
  refine hd.trans (card_le_card fun y hy => mem_filter.mpr ⟨hy,?_⟩)
  by_contra! ht
  have hf := M.hexagon h (mem_shell.mpr ⟨hx,(dist_comm _ _).trans (mem_shell.mp hy).2⟩)
    (le_antisymm (M.degree h y) ht)
  have hg : shell U x l ∩ shell U y l ⊆ (shell U x l).erase y := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_inter.mp hp
    exact mem_erase.mpr ⟨(ne_of_length (mem_shell.mp hp').2 M.pos).symm,hp⟩
  have := card_le_card hg
  have := card_erase_add_one hy
  omega

lemma any_three (h : U ⊆ X) (hu : U.Nonempty) :
    ∃ x ∈ U, (shell U x l).card ≤ 3 := by
  obtain ⟨p,hp⟩ := id hu
  obtain ⟨x,hx,he⟩ := exists_max_image U (dist p) hu
  refine ⟨x,hx,?_⟩
  by_cases hn : x = p
  · have ha : shell U p l = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have hh := he _ (shell_sub hy)
      rw [hn,dist_self,(mem_shell.mp hy).2] at hh
      exact M.pos.not_ge hh
    simp [hn,ha]
  exact M.contact_three h hn (by rw [dist_comm x p];exact he)

end Minimal

def debt (U Z : Finset Pt) (l : ℝ) (x : Pt) : ℕ :=
  6 - (shell U x l).card - 2*(if x ∈ Z then 1 else 0)

def spare (U : Finset Pt) (l : ℝ) := U.filter fun x => (shell U x l).card < 6

lemma spare_sub : spare U l ⊆ U := filter_subset _ _

lemma spare_two (M : Minimal X l) (h : U ⊆ X) (hd : 2 ≤ (shell U x l).card)
    (he : (shell U x l).card ≤ 3) (hx : x ∈ U) : 2 ≤ (shell (spare U l) x l).card := by
  apply (M.many_spare h hd he hx).trans (card_le_card ?_)
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_shell.mpr ⟨mem_filter.mpr ⟨shell_sub hy,he⟩,(mem_shell.mp hy).2⟩

lemma sum_lower (f : Pt → ℕ) (h : A ⊆ U) (hh : ∀ x ∈ A, 1 ≤ f x) :
    A.card ≤ ∑ x ∈ U, f x := by
  have he := sum_le_sum hh
  rw [sum_const,smul_eq_mul,mul_one] at he
  exact he.trans (sum_le_sum_of_subset h)
end
end

section
structure Net (X U Z : Finset Pt) (l : ℝ) : Prop where
  M : Minimal X l
  sub : U ⊆ X
  inside : Z ⊆ U
  three : ∀ x ∈ Z, (shell U x l).card ≤ 3

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {U Z A : Finset Pt}

namespace Net
variable (N : Net X U Z l)
include N

lemma positive (hx : x ∈ spare U l) : 1 ≤ debt U Z l x := by
  have := (mem_filter.mp hx).2
  unfold debt
  split
  · rename_i h;have := N.three x h;omega
  omega

lemma total : (∑ x ∈ U, debt U Z l x) + 2*distMult U l + 2*Z.card = 6*U.card := by
  have he (x) (_hx : x ∈ U) :
      debt U Z l x + (shell U x l).card + 2*(if x ∈ Z then 1 else 0) = 6 := by
    unfold debt
    split
    · rename_i h;have := N.three x h;omega
    have := N.M.degree N.sub x;omega
  have hh := sum_congr rfl he
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr N.inside,sum_const,smul_eq_mul] at hh
  rw [← between_self _ N.M.pos]
  unfold betweenCount
  omega

lemma minimum (hu : U.Nonempty) : 2*distMult U l + 2*Z.card + 4 ≤ 6*U.card := by
  obtain ⟨x,hx,he⟩ := N.M.any_three N.sub hu
  have hh := N.total
  have h₁ : (shell (spare U l) x l).card ≤ ∑ y ∈ U.erase x, debt U Z l y := by
    apply sum_lower _ _ (fun _ hy => N.positive (shell_sub hy))
    intro y hy
    exact mem_erase.mpr ⟨(ne_of_length (mem_shell.mp hy).2 N.M.pos).symm,
      spare_sub (shell_sub hy)⟩
  rw [← add_sum_erase _ _ hx] at hh
  have h₂ : 3 ≤ debt U Z l x + (shell (spare U l) x l).card := by
    by_cases ht : 2 ≤ (shell U x l).card
    · have := spare_two N.M N.sub ht he hx
      have := N.positive (mem_filter.mpr ⟨hx,show (shell U x l).card < 6 by omega⟩)
      omega
    unfold debt
    split <;> omega
  omega

end Net

lemma Wheel.net (G : Wheel X C D s) (H : Third X D s t) (M : Minimal X l) :
    Net X (unused X D s) (exposedU X C D s t) l :=
  ⟨M,unused_subset,exposed_sub,fun _ hx => G.degree_exposed H M hx⟩
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {U Z A : Finset Pt}

section
namespace Net
variable (N : Net X U Z l)
include N

lemma some_debt (ha : A ⊆ U) (hs : ∀ x ∈ A, (shell U x l).card ≤ 4) :
    A.card ≤ ∑ x ∈ U, debt U Z l x :=
  sum_lower _ ha (fun _ hx => N.positive (mem_filter.mpr ⟨ha hx, (hs _ hx).trans_lt (by decide)⟩))

lemma independent_debt {k : ℕ} (hk : 2 ≤ k) (ha : A ⊆ U)
    (hs : ∀ x ∈ A, (shell U x l).card ≤ 4)
    (hi : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ l)
    (hb : ∀ y ∈ spare U l, (shell A y l).card ≤ k) :
    (k+2)*A.card ≤ k*(∑ x ∈ U, debt U Z l x) := by
  let B := spare U l \ A
  have h' (x) (hx : x ∈ A) : k+2 ≤ k*debt U Z l x + (shell B x l).card := by
    by_cases hd : 2 ≤ debt U Z l x
    · have := Nat.mul_le_mul_left k hd;omega
    have h := hs _ hx
    have he : (shell U x l).card = 3 := by
      unfold debt at hd
      split at hd
      · rename_i hh;have := N.three x hh;omega
      omega
    have he' : shell (spare U l) x l ⊆ shell B x l := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_shell.mp hy
      exact mem_shell.mpr ⟨mem_sdiff.mpr ⟨hy,fun h => hi _ hx _ h e⟩,e⟩
    have hg := (spare_two N.M N.sub (by omega) he.le (ha hx)).trans (card_le_card he')
    have hf := N.positive (mem_filter.mpr ⟨ha hx,show (shell U x l).card < 6 by omega⟩)
    have := Nat.mul_le_mul_left k hf
    omega
  have h₁ : (k+2)*A.card ≤ k*(∑ x ∈ A, debt U Z l x) + betweenCount A B l := by
    have hh := sum_le_sum h'
    rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,mul_comm A.card] at hh
    exact hh
  have h₂ : betweenCount A B l ≤ k*(∑ x ∈ U \ A, debt U Z l x) := by
    rw [between_comm]
    have hb' : B ⊆ U \ A := sdiff_subset_sdiff spare_sub (Subset.refl _)
    have ht := sum_lower (debt U Z l) hb' (fun _ hy => N.positive (mem_sdiff.mp hy).1)
    rw [mul_comm]
    exact (bound_between (A:=B) (fun _ hy => hb _ (mem_sdiff.mp hy).1)).trans
      (Nat.mul_le_mul_right _ ht)
  rw [← sum_sdiff ha, mul_add, add_comm (k*_)]
  exact h₁.trans (Nat.add_le_add_left h₂ _)

end Net

lemma Minimal.outer_four (M : Minimal X l) (h : U ⊆ X) (hz : z ∈ X) (ho : z ∉ U)
    (he : dist z x = l) (hs : (shell U z l).card ≤ 1) : (shell U x l).card ≤ 4 := by
  have hi : insert z U ⊆ X := insert_subset_iff.mpr ⟨hz,h⟩
  have hj : insert z (shell U x l) ⊆ shell (insert z U) x l :=
    insert_subset_iff.mpr ⟨mem_shell.mpr ⟨mem_insert_self _ _,(dist_comm _ _).trans he⟩,
      shell_mono (subset_insert _ _)⟩
  have h₁ := card_le_card hj
  rw [card_insert_of_notMem (fun hh => ho (shell_sub hh))] at h₁
  have h₂ := M.degree hi x
  by_contra! hh
  have h₃ := M.hexagon hi (hj (mem_insert_self _ _)) (by omega)
  have h₄ : shell (insert z U) z l ⊆ shell U z l := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_shell.mp hy
    exact mem_shell.mpr ⟨(mem_insert.mp hy).resolve_left (ne_of_length e M.pos).symm,e⟩
  have := (card_le_card (inter_subset_left.trans h₄ :
    shell (insert z U) z l ∩ shell (insert z U) x l ⊆ _)).trans hs
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β : ℝ}

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma not_regular : ¬ EqualAngles C D α := by
  intro hc
  obtain ⟨x,hx⟩ := P.full
  have h := (hc _ (full_sub hx)).symm.trans (P.centerAngle _ hx)
  subst β
  exact RegularRing.impossible (show RegularRing X C D s t l α from ⟨P,hc⟩)

lemma proper : arcEnds X C D s t ≠ C := by
  intro h
  exact P.not_regular (fun x hx => P.endAngle _ (h.symm ▸ hx))

lemma grows : (fullArcs X C D s t).card < (arcEnds X C D s t).card := by
  refine P.bigger full_sub P.full (fun he => ?_)
  apply P.proper
  apply Subset.antisymm end_sub
  intro a ha
  obtain ⟨b,c,F⟩ := P.spoke ha
  exact mem_linked.mpr ⟨ha,b,he.symm ▸ F.hb,F.ab⟩

lemma high_many (h : ¬ LowAngle s t l) :
    5 ≤ (fullArcs X C D s t).card ∧ 6 ≤ (arcEnds X C D s t).card := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  have he := P.high_budget h
  have hb := P.grows
  have hi := K.short_rim_le (endRim_sub (C:=C) (t:=t))
  rw [P.endRim_size P.H] at hi
  have hn : (unused X D s).Nonempty := by
    by_contra hu
    have hh := not_nonempty_iff_eq_empty.mp hu
    have hv := K.budget_u
    have hl : betweenCount (endRim X C D s t) (unused X D s) l = 0 := by
      rw [between_comm,hh];simp [betweenCount]
    rw [hh,card_empty] at hv
    rw [hl,hh,card_empty] at he
    omega
  have := (P.net P.H P.M).minimum hn
  omega

end Pattern
end
end

end
end Erdos132.First
