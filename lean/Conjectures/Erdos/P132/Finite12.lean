import Mathlib
import Conjectures.Erdos.P132.Finite11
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
lemma equi_side (hs : 0 < s) (hab : dist a b = s) (hac : dist a c = s)
    (h : Spin e a b c) (hxa : dist a x ≤ s) (hyb : dist b y ≤ s) (hyc : dist c y ≤ s)
    (hxy : s < dist x y) : 0 ≤ e*turn x b c := by
  by_contra! he
  have F : DiskCap a s e b c x := ⟨hs,hab,hac,hxa,h,by
    rw [Spin,turn_rev,mul_neg,neg_pos];exact he⟩
  have hn : a ≠ y := by rintro rfl; exact hxy.not_ge ((dist_comm _ _).trans_le hxa)
  have hk := F.below hn ((dist_comm _ _).trans_le hyb) ((dist_comm _ _).trans_le hyc)
  exact hxy.not_ge ((dist_comm _ _).trans_lt hk).le

lemma triangle_diameter (E : Equi a b c s)
    (hxa : dist a x ≤ s) (hxb : dist b x ≤ s) (hxc : dist c x ≤ s)
    (hya : dist a y ≤ s) (hyb : dist b y ≤ s) (hyc : dist c y ≤ s) : dist x y ≤ s := by
  by_contra! h
  obtain ⟨e,_,hh⟩ := dir_of_ne (cone_ne E.ab E.ac E.bc_ne (by linarith only [E.pos,E.bc]))
  have ht : Spin e a b c := hh
  have ha := equi_side E.pos E.ab E.ac ht hxa hyb hyc h
  have hb := equi_side E.pos E.bc ((dist_comm _ _).trans E.ab) ht.rot hxb hyc hya h
  have hc := equi_side E.pos ((dist_comm _ _).trans E.ac) ((dist_comm _ _).trans E.bc)
    ht.rot.rot hxc hya hyb h
  have hd := spin_dot e x y a b c
  have he := spin_areas e x a b c
  rw [turn_swap x a c,mul_neg] at hd he
  have hk : 0 < e*turn x a b + e*turn x b c + e*turn x c a := by linarith only [he,hh]
  have bound (z : Pt) (hz : dist z y ≤ s) :
      dist x y^2-s^2 ≤ 2*along x y z := by
    rw [dist_comm] at hz
    linarith only [along_eq x y z,sq_cap hz,sq_nonneg (dist x z)]
  linarith only [hd,mul_le_mul_of_nonneg_left (bound _ hya) ha,
    mul_le_mul_of_nonneg_left (bound _ hyb) hb,mul_le_mul_of_nonneg_left (bound _ hyc) hc,
    mul_pos hk (sub_pos.mpr ((sq_lt_sq₀ E.pos.le dist_nonneg).mpr h))]

lemma Broad.centers_le (G : Broad X D s t) (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b ≤ t := by
  apply G.cap_t ha hb
  apply lt_of_le_of_ne (G.cap _ ha _ hb (fun h => G.no_both hz ha hb h hza hzb))
  intro he
  obtain ⟨p,q,S,hp,hq⟩ := G.untouched G.width a b (by norm_num : (1:ℝ)^2=1)
  have h₁ := G.not_hit S ha hp
  have h₂ := G.not_hit S hb hq
  exact G.gap.not_ge ((G.base_pin S.toBase).symm.trans_le
    (triangle_diameter ⟨G.positive,hza,hzb,he⟩ (G.rest_limit hz (active_sub S.left))
      h₁.1 h₂.1 (G.rest_limit hz (active_sub S.right)) h₁.2 h₂.2))

lemma RimGap.short_one (K : RimGap X D s t l) (G : Broad X D s t)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := K.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := K.next (rim_subset hy) ha (K.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => K.sharp hxy hxa h hxb hyb (G.centers_le (rim_sub hx) ha hb hxa hxb)))
    exact hn (K.long_unique K.strong_ratio (rim_subset hx) (rim_subset hy) ha hb
      (ne_of_length hxy K.M.pos) ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans e)
        ((dist_comm _ _).trans hxb) ((dist_comm _ _).trans hyb))
  exact card_le_one.mpr (fun a ha c hc => (h a ha).trans (h c hc).symm)
end

section
structure NarrowRim (X : Finset Pt) (D s t l : ℝ) : Prop extends LowSmall X D s t l where
  margin : Real.sqrt 3*t*l+l^2 < s^2-t^2

lemma LowSmall.extra (G : LowSmall X D s t l) :
    Real.sqrt 3*t*(D-s)+(D-s)^2 < s^2-t^2 := by
  have hd : Real.sqrt 3 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [G.shift,mul_lt_mul_of_pos_right hd (mul_pos G.tpos (sub_pos.mpr G.gap)),
    mul_lt_mul_of_pos_right G.low (sub_pos.mpr G.gap)]

lemma LowSmall.mark_margin (G : LowSmall X D s t l) (F : FixedCorner X D s a b c z) :
    NarrowRim X D s t l := by
  have he := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hb := G.broad.shared F.xb F.xc F.xa F.ab F.ac
  have h₁ : (Real.sqrt 3*t+2*(D-s))^2 < 4*s^2-dist b c^2 := by
    linarith only [G.extra,sq_cap hb,congrArg (fun u => u*t^2)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have h₂ : (Real.sqrt 3*t+2*(D-s))*dist a z < D^2-s^2-dist a z^2 := by
    have hp := G.tpos
    have hk := sub_pos.mpr G.gap
    have hl := dist_pos.mpr F.az
    have hu : 0 ≤ D^2-s^2-dist a z^2 := by
      linarith only [F.thin.linear,mul_pos G.positive hl]
    apply (sq_lt_sq₀ (by positivity) hu).mp
    rw [mul_pow,he]
    exact mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hl)
  have h₃ : D-s ≤ dist a z := by linarith only [F.ab,F.zb,dist_triangle a z b]
  have h₄ := G.M.le F.xa F.xz F.az
  exact ⟨G,by linarith only [G.shift,h₂,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr G.gap.le),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg (Real.sqrt_nonneg 3) G.tpos.le),
    (sq_le_sq₀ G.M.pos.le dist_nonneg).mpr h₄]⟩

namespace NarrowRim
variable (N : NarrowRim X D s t l)
include N

lemma separation : t+0.866*l < s := by
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hl := N.M.pos
  have hp := N.tpos
  apply (sq_lt_sq₀ (by positivity) N.positive.le).mp
  linarith only [N.margin,mul_le_mul_of_nonneg_right ht (mul_pos hp hl).le,sq_nonneg l]

lemma length : 0.709*D < s-l ∧ l < 0.221*(s-l) := by
  have := N.component_lower N.broad.width
  constructor <;> linarith only [this,N.L.fraction,N.pos]

lemma large : 0.97*t ≤ s-l := by linarith only [N.separation,N.length.2,N.tpos]

lemma distinct (hx : x ∈ unused X D s) (hy : y ∈ X) (hz : z ∈ X) (hp : p ∈ X)
    (hxy : dist x y = l) (hxz : dist x z = l) (hyp : dist y p = s) (hzp : dist z p = s) :
    y = z := by
  by_contra hn
  have hh := along_eq x p y
  have hk := along_eq x p z
  rw [hxy,dist_comm p y,hyp] at hh
  rw [hxz,dist_comm p z,hzp] at hk
  have h := N.unused_le hx hp
  have he : Real.sqrt 3*t*l < -(along x p y+along x p z) := by
    linarith only [hh,hk,N.margin,sq_cap h]
  have hl := N.M.pos
  have ht := N.tpos
  have hi := (sq_lt_sq₀ (by positivity) (le_trans (by positivity) he.le)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),neg_sq] at hi
  have hu := (sq_le_sq₀ hl.le dist_nonneg).mpr (N.M.le hy hz hn)
  linarith only [hi,cone_sq (b:=p) rfl hxy hxz,mul_le_mul_of_nonneg_left hu (sq_nonneg (dist x p)),
    mul_le_mul_of_nonneg_right (sq_cap h) (sq_nonneg l)]

end NarrowRim
end

section
lemma turn_far (h : |along x p q| ≤ 0.65*dist x p*dist x q) :
    0.755*dist x p*dist x q ≤ |turn x p q| := by
  have hp : 0 ≤ dist x p := dist_nonneg
  have hq : 0 ≤ dist x q := dist_nonneg
  apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
  have ht := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
  rw [sq_abs] at ht ⊢
  linarith only [coords x p q,ht,sq_nonneg (dist x p*dist x q)]

lemma large_angles (hp : x ≠ p) (hq : x ≠ q) (hy : x ≠ y)
    (hpq : |along x p q| ≤ 0.65*dist x p*dist x q)
    (hpy : |along x p y| ≤ 0.65*dist x p*dist x y)
    (hqy : -(0.14*dist x q*dist x y) ≤ along x q y) :
    0 < turn x p q*turn x p y := by
  by_contra! hn
  have h₁ := mul_le_mul (turn_far hpq) (turn_far hpy)
    (by have := dist_pos.mpr hp;have := dist_pos.mpr hy;positivity) (abs_nonneg _)
  rw [← abs_mul,abs_of_nonpos hn] at h₁
  have h₂ := mul_le_mul hpq hpy (abs_nonneg _) ((abs_nonneg _).trans hpq)
  rw [← abs_mul] at h₂
  linarith only [coord_dot x p q y,h₁,h₂,le_abs_self (along x p q*along x p y),
    mul_le_mul_of_nonneg_left hqy (sq_nonneg (dist x p)),
    mul_pos (sq_pos_of_pos (dist_pos.mpr hp)) (mul_pos (dist_pos.mpr hq) (dist_pos.mpr hy))]

namespace NarrowRim
variable (N : NarrowRim X D s t l)
include N

lemma lower_cos (hxp : s-l ≤ dist x p) (hyp : dist y p ≤ t)
    (hxy : l ≤ dist x y) : -(0.14*dist x p*dist x y) ≤ along x p y := by
  have ht := N.tpos
  have ha := N.large.trans hxp
  have hb : t-dist x p ≤ 0.134*dist x y := by linarith only [hxp,N.separation,hxy]
  have hh := along_eq x p y
  rw [dist_comm p y] at hh
  linarith only [hh,sq_cap hyp,sq_nonneg (dist x p-t),sq_nonneg (dist x y),
    mul_le_mul_of_nonneg_left hb ht.le,mul_le_mul_of_nonneg_right ha (N.M.pos.le.trans hxy),
    mul_pos ht (N.M.pos.trans_le hxy)]

lemma near_cos (hxp : s-l ≤ dist x p) (hxp' : dist x p ≤ t)
    (hyp : s-l ≤ dist y p) (hyp' : dist y p ≤ t)
    (hxy : l ≤ dist x y) (hxy' : dist x y ≤ t) :
    |along x p y| ≤ 0.65*dist x p*dist x y := by
  have ha := N.large.trans hxp
  have hb : dist x p-dist y p ≤ 0.134*dist x y := by linarith only [hxp',hyp,N.separation,hxy]
  have hh := along_eq x p y
  rw [dist_comm p y] at hh
  have hp : 0 ≤ dist x p := dist_nonneg
  have hy : 0 ≤ dist x y := dist_nonneg
  apply abs_le.mpr
  constructor
  · linarith only [N.lower_cos hxp hyp' hxy,mul_nonneg hp hy]
  linarith only [hh,sq_nonneg (dist x p-dist y p),mul_le_mul_of_nonneg_left hb hp,
    mul_le_mul_of_nonneg_right ha hy,mul_le_mul_of_nonneg_right hxy' hy,
    mul_nonneg hp hy]

lemma far_cos (hxp : s-l ≤ dist x p) (hxp' : dist x p ≤ t)
    (hxq : s-l ≤ dist x q) (hxq' : dist x q ≤ t)
    (hpq : 0.866*t ≤ dist p q) (hpq' : dist p q ≤ D) :
    |along x p q| ≤ 0.65*dist x p*dist x q := by
  have ha := N.large.trans hxp
  have hb := N.large.trans hxq
  have ht := N.tpos
  have hx := N.length.1.trans_le hxp
  have hy := N.length.1.trans_le hxq
  have hd := N.pos
  have he : 0 ≤ along x p q := by
    linarith only [along_eq x p q,sq_cap hpq',
      (sq_lt_sq₀ (by positivity) dist_nonneg).mpr hx,(sq_lt_sq₀ (by positivity) dist_nonneg).mpr hy,
      sq_nonneg D]
  have h₁ : |dist x p-dist x q| ≤ 0.03*t :=
    abs_le.mpr ⟨by linarith only [ha,hxq'],by linarith only [hb,hxp']⟩
  have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h₁
  rw [sq_abs] at h₂
  rw [abs_of_nonneg he]
  linarith only [along_eq x p q,h₂,mul_le_mul hxp' hxq' dist_nonneg ht.le,
    (sq_le_sq₀ (by positivity) dist_nonneg).mpr hpq,sq_nonneg t]

end NarrowRim
end

section
def simpleRim (X : Finset Pt) (D s : ℝ) :=
  (rim X D s).filter fun w => (shell X w s).card ≤ 1

def rimOwners (X : Finset Pt) (D s : ℝ) := linked X (simpleRim X D s) s

def multiU (X : Finset Pt) (D s l : ℝ) := heavy (unused X D s) (simpleRim X D s) l

lemma simple_sub : simpleRim X D s ⊆ rim X D s := filter_subset _ _
lemma simple_X : simpleRim X D s ⊆ X := simple_sub.trans rim_subset
lemma multi_sub : multiU X D s l ⊆ unused X D s := heavy_sub
lemma multi_X : multiU X D s l ⊆ X := multi_sub.trans unused_subset

lemma simple_owner (hw : w ∈ simpleRim X D s) : ∃ p ∈ X, dist w p = s :=
  (mem_active.mp (mem_rim.mp (simple_sub hw)).2).2

lemma simple_unique (hw : w ∈ simpleRim X D s) (hp : p ∈ X) (hq : q ∈ X)
    (hwp : dist w p = s) (hwq : dist w q = s) : p = q :=
  card_le_one.mp (mem_filter.mp hw).2 _ (mem_shell.mpr ⟨hp,hwp⟩) _ (mem_shell.mpr ⟨hq,hwq⟩)

lemma LowSmall.simple_bound (G : LowSmall X D s t l) :
    distMult (rim X D s) l + (rimOwners X D s).card ≤ (simpleRim X D s).card := by
  have hh : links (rim X D s) (rim X D s) l ⊆ links (simpleRim X D s) (simpleRim X D s) l := by
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact mem_links.mpr ⟨mem_filter.mpr ⟨ha,G.rimGap.short_one G.broad ha hb h⟩,
      mem_filter.mpr ⟨hb,G.rimGap.short_one G.broad hb ha ((dist_comm _ _).trans h)⟩,h⟩
  have he := card_le_card hh
  rw [links_twice _ G.M.pos,links_twice _ G.M.pos] at he
  have h : distMult (simpleRim X D s) l + (rimOwners X D s).card ≤
      betweenCount X (simpleRim X D s) s := by
    apply partition_arcs G.positive G.M.pos
    · exact fun _ hx _ hy => G.rest_limit (rim_sub (simple_sub hx)) (simple_X hy)
    intro x hx y hy hxy
    obtain ⟨a,ha,hxa,hya⟩ := G.rimGap.rim_common (simple_sub hx) (simple_sub hy) hxy
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans hya⟩
  rw [between_comm] at h
  have hi : betweenCount (simpleRim X D s) X s ≤ (simpleRim X D s).card * 1 :=
    bound_between (fun _ hx => (mem_filter.mp hx).2)
  omega

lemma LowSmall.multi_required (G : LowSmall X D s t l) :
    2*(rimOwners X D s).card + 6 ≤ betweenCount (multiU X D s l) (simpleRim X D s) l := by
  have hh (x) (hx : x ∈ unused X D s) :
      (shell (unused X D s) x l).card + 2*(shell (simpleRim X D s) x l).card ≤
        6 + (if x ∈ multiU X D s l then (shell (simpleRim X D s) x l).card else 0) := by
    split
    · have h : Disjoint (unused X D s) (simpleRim X D s) :=
        disjoint_left.mpr (fun _ hu hw => (mem_sdiff.mp hu).2 (simple_sub hw))
      have he := G.M.degree (union_subset (show unused X D s ⊆ X from unused_subset)
        (show simpleRim X D s ⊆ X from simple_X)) x
      unfold shell at *
      rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))] at he
      omega
    rename_i hn
    have hv : (shell (simpleRim X D s) x l).card < 2 :=
      lt_of_not_ge (fun h => hn (mem_heavy.mpr ⟨hx,h⟩))
    by_cases he : (shell (simpleRim X D s) x l).Nonempty
    · obtain ⟨w,hw⟩ := he
      obtain ⟨hw,e⟩ := mem_shell.mp hw
      have := G.M.outer_four unused_subset (simple_X hw)
        (fun hu => (mem_sdiff.mp hu).2 (simple_sub hw)) ((dist_comm _ _).trans e)
        (G.rimGap.rim_one (simple_sub hw))
      omega
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    have := G.M.degree (show unused X D s ⊆ X from unused_subset) x
    omega
  have h := sum_le_sum (s:=unused X D s) hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr multi_sub] at h
  have hm := G.rest_min
  rw [split_rest X D s G.M.pos,between_comm,between_sum _ _ (simpleRim X D s) _ simple_sub,
    between_comm (simpleRim X D s)] at hm
  have k := bound_between (A:=rim X D s \ simpleRim X D s)
    (fun _ hw => G.rimGap.rim_one (mem_sdiff.mp hw).1)
  have hl : (rim X D s \ simpleRim X D s).card + (simpleRim X D s).card =
      (rim X D s).card := card_sdiff_add_card_eq_card simple_sub
  have he := between_self (unused X D s) G.M.pos
  have hi := G.simple_bound
  unfold betweenCount at *
  omega
end

section
structure SupportPath (X : Finset Pt) (D s l : ℝ) (x w p : Pt) : Prop where
  hx : x ∈ multiU X D s l
  hw : w ∈ simpleRim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

namespace SupportPath
variable (P : SupportPath X D s l x w p)
include P

lemma xu : x ∈ unused X D s := multi_sub P.hx
lemma xx : x ∈ X := multi_X P.hx
lemma wx : w ∈ X := simple_X P.hw
lemma owner : p ∈ rimOwners X D s := mem_linked.mpr ⟨P.hp,w,P.hw,(dist_comm _ _).trans P.wp⟩

lemma lower : s-l ≤ dist x p := by
  linarith only [P.xw,P.wp,dist_triangle w x p,dist_comm w x]

lemma upper (H : Third X D s t) : dist x p ≤ t := H.unused_le P.xu P.hp

lemma other : ∃ z q, SupportPath X D s l x z q ∧ w ≠ z := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp
    (show 1 < (shell (simpleRim X D s) x l).card from (mem_heavy.mp P.hx).2)
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ shell (simpleRim X D s) x l, w ≠ z := by
    by_cases h : w = a
    · exact ⟨b,hb,h ▸ hn⟩
    exact ⟨a,ha,h⟩
  obtain ⟨q,hq,hzq⟩ := simple_owner (shell_sub hz)
  exact ⟨z,q,⟨P.hx,shell_sub hz,hq,(mem_shell.mp hz).2,hzq⟩,hn⟩

lemma length (N : NarrowRim X D s t l) (Q : SupportPath X D s l x z q) (hn : w ≠ z) :
    0.866*t ≤ dist p q := by
  have hpq : p ≠ q := by
    rintro rfl
    exact hn (N.distinct P.xu P.wx Q.wx P.hp P.xw Q.xw P.wp Q.wp)
  have hwq := N.cap_t P.wx Q.hp
    ((N.rest_limit (rim_sub (simple_sub P.hw)) Q.hp).lt_of_ne
      (fun he => hpq (simple_unique P.hw P.hp Q.hp P.wp he)))
  have hzp := N.cap_t Q.wx P.hp
    ((N.rest_limit (rim_sub (simple_sub Q.hw)) P.hp).lt_of_ne
      (fun he => hpq (simple_unique Q.hw P.hp Q.hp he Q.wp)))
  have h := cross_product_lower rfl P.wp Q.wp hwq hzp
  have hh : dist w z ≤ 2*l := by linarith only [P.xw,Q.xw,dist_triangle w x z,dist_comm w x]
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  apply le_of_mul_le_mul_right _ N.M.pos
  linarith only [h,N.margin,mul_le_mul_of_nonneg_right hh (dist_nonneg (x:=p) (y:=q)),
    mul_le_mul_of_nonneg_right ht (mul_pos N.tpos N.M.pos).le,sq_nonneg l]

lemma orientation (N : NarrowRim X D s t l) :
    ∃ e : ℝ, e^2 = 1 ∧ ∀ y v, SupportPath X D s l y v p → x ≠ y → Spin e x p y := by
  obtain ⟨z,q,Q,hn⟩ := P.other
  have hp : 0 < dist x p := lt_of_lt_of_le (by have := N.tpos;positivity) (N.large.trans P.lower)
  have hq : 0 < dist x q := lt_of_lt_of_le (by have := N.tpos;positivity) (N.large.trans Q.lower)
  have hh := N.far_cos P.lower (P.upper N.toThird) Q.lower (Q.upper N.toThird)
    (P.length N Q hn) (N.bound _ P.hp _ Q.hp)
  have ht := turn_far hh
  obtain ⟨e,he,h⟩ := dir_of_ne (abs_pos.mp (lt_of_lt_of_le (by positivity) ht))
  refine ⟨e,he,?_⟩
  intro y v R hxy
  have h₁ := N.M.le P.xx R.xx hxy
  have h₂ := N.unused_le P.xu R.xx
  have h₃ := N.near_cos P.lower (P.upper N.toThird) R.lower (R.upper N.toThird) h₁ h₂
  have h₄ := N.lower_cos Q.lower (N.unused_le R.xu Q.hp) h₁
  exact transfer_sign he h (large_angles (dist_pos.mp hp) (dist_pos.mp hq) hxy hh h₃ h₄)

end SupportPath

def supportLinks (X : Finset Pt) (D s l : ℝ) (p : Pt) :=
  (links (multiU X D s l) (simpleRim X D s) l).filter fun m => SupportPath X D s l m.1 m.2 p

lemma NarrowRim.support_two (N : NarrowRim X D s t l) (p : Pt) :
    (supportLinks X D s l p).card ≤ 2 := by
  have h : (supportLinks X D s l p).card ≤ ({1,-1} : Finset ℝ).card := by
    apply relation_bound (fun m e => ∀ y v, SupportPath X D s l y v p → m.1 ≠ y → Spin e m.1 p y)
    · intro m hm
      obtain ⟨e,he,h⟩ := (show SupportPath X D s l m.1 m.2 p from (mem_filter.mp hm).2).orientation N
      exact ⟨e,by simpa using sq_eq_one_iff.mp he,h⟩
    intro m hm n hn e _ h k
    have P : SupportPath X D s l m.1 m.2 p := (mem_filter.mp hm).2
    have Q : SupportPath X D s l n.1 n.2 p := (mem_filter.mp hn).2
    have hh : m.1 = n.1 := by
      by_contra hne
      exact (h _ _ Q hne).skew (k _ _ P (Ne.symm hne)).rot.rot
    exact Prod.ext hh (N.distinct P.xu P.wx Q.wx P.hp P.xw (hh ▸ Q.xw) P.wp Q.wp)
  exact h.trans card_le_two
end

section
theorem NarrowRim.impossible (N : NarrowRim X D s t l) : False := by
  have hs : links (multiU X D s l) (simpleRim X D s) l ⊆
      (rimOwners X D s).biUnion (supportLinks X D s l) := by
    intro m hm
    obtain ⟨hx,hw,h⟩ := mem_links.mp hm
    obtain ⟨p,hp,hwp⟩ := simple_owner hw
    have P : SupportPath X D s l m.1 m.2 p := ⟨hx,hw,hp,h,hwp⟩
    exact mem_biUnion.mpr ⟨p,P.owner,mem_filter.mpr ⟨hm,P⟩⟩
  have hh := ((card_le_card hs).trans card_biUnion_le).trans
    (sum_le_sum (fun p _ => N.support_two p))
  rw [links_card,sum_const,smul_eq_mul] at hh
  have := N.multi_required
  omega

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma no_fixed : fixedHubs X D s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨b,c,z,F⟩ := (mem_filter.mp ha).2
  obtain ⟨l,M⟩ := G.minimal
  have K : LowSmall X D s t l := ⟨G,M,F.thin.smaller M.pos (M.le F.xa F.xz F.az)⟩
  exact (K.mark_margin F).impossible

lemma no_corner (F : FixedCorner X D s a b c z) : False := by
  have := F.marked
  rw [G.no_fixed] at this
  exact notMem_empty _ this

lemma largest_gap (M : Minimal X l) (L : Thin D s l) :
    s^2-t^2 ≤ Real.sqrt 3*t*l+l^2 := by
  exact le_of_not_gt fun hm => NarrowRim.impossible ⟨⟨G,M,L⟩,hm⟩

lemma min_gt (M : Minimal X l) : D-s < l := by
  by_contra! h
  have ht : Real.sqrt 3 ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hm := (sq_le_sq₀ M.pos.le (sub_nonneg.mpr G.gap.le)).mpr h
  have L : Thin D s l := ⟨G.positive,G.gap,M.pos,by
    linarith only [hm,mul_le_mul_of_nonneg_left h G.positive.le,
      mul_le_mul_of_nonneg_right ht (mul_pos G.positive M.pos).le]⟩
  have K : LowSmall X D s t l := ⟨G,M,L⟩
  linarith only [G.largest_gap M L,K.extra,hm,mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.sqrt_nonneg 3) G.tpos.le)]

lemma isolation (he : e^2=1) :
    (unused X D s).card + extrasD X D + missVV X D s e + missVR X D s e < isolatedD X D := by
  have h := G.savings he
  rw [G.no_fixed,card_empty] at h
  have := G.many
  omega

lemma has_isolated : 1 ≤ isolatedD X D := by
  have := G.isolation (by norm_num : (1:ℝ)^2=1)
  omega

lemma two_components : 2 ≤ components X D := by
  by_cases h : (hubs X D).Nonempty
  · exact lt_of_le_of_lt G.has_isolated (G.isolated_lt h)
  have hn : tipsD X D = active X D := by simp [tipsD,not_nonempty_iff_eq_empty.mp h]
  have he := G.ends_count
  rw [not_nonempty_iff_eq_empty.mp h,hn,show betweenCount ∅ (active X D) D = 0 by
    simp [betweenCount]] at he
  have := G.isolated_bound
  have := G.endpoints
  omega

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma thin_bound (M : Minimal X l) (L : Thin D s l) :
    D^2-s^2 < l^2+(Real.sqrt 3*t+2*(D-s))*l := by
  have K : LowSmall X D s t l := ⟨G,M,L⟩
  linarith only [G.largest_gap M L,K.shift,
    mul_lt_mul_of_pos_left (G.min_gt M) (sub_pos.mpr G.gap)]

lemma separation (M : Minimal X l) :
    D^2-s^2 < l^2+Real.sqrt (4*s^2-t^2)*l := by
  have ht := G.tpos
  have hg := sub_pos.mpr G.gap
  have hs := G.positive
  have hr := (sq_lt_sq₀ ht.le hs.le).mpr G.lt
  have he := Real.sq_sqrt (show 0 ≤ 4*s^2-t^2 by linarith only [hr,sq_nonneg s])
  by_cases h : l^2+Real.sqrt 3*s*l ≤ D^2-s^2
  · have L : Thin D s l := ⟨hs,G.gap,M.pos,h⟩
    have K : LowSmall X D s t l := ⟨G,M,L⟩
    have hb : Real.sqrt 3*t+2*(D-s) < Real.sqrt (4*s^2-t^2) := by
      apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      linarith only [he,K.extra,congrArg (fun u => u*t^2)
        (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
    exact (G.thin_bound M L).trans (by gcongr; exact M.pos)
  have hb : Real.sqrt 3*s < Real.sqrt (4*s^2-t^2) := by
    apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [he,hr]
  linarith only [lt_of_not_ge h,mul_lt_mul_of_pos_right hb M.pos]

end LowThird
end

section

structure Past (C : Finset Pt) (e : ℝ) (a x : Pt) : Prop where
  sign : e^2=1
  right : x ∈ C
  no : ¬ Base C a x
  witness : ∃ u, Base C a u ∧ Spin e a u x

namespace Past
variable (F : Past C e a x)
include F

lemma left : a ∈ C := F.witness.choose_spec.1.left
lemma ne : a ≠ x := F.witness.choose_spec.2.ac

lemma across (B : Base C x q) : Spin e x a q := by
  obtain ⟨u,H,h⟩ := F.witness
  by_cases hu : u = q
  · subst u; exact h.rot.rot
  have hh := spin_neg.mp (H.cross B (sign_neg F.sign) h.rev (by rintro rfl;exact F.no B.flip) hu)
  exact (H.held.spin H.left B.right H.right F.right hh h).rot.rot

lemma rev (P : Paired C) : Past C (-e) x a := by
  obtain ⟨q,B⟩ := P.pair F.right
  exact ⟨sign_neg F.sign,F.left,fun h => F.no h.flip,q,B,(F.across B).rev⟩

lemma before (K : Step C e b x) : Spin e a b x := by
  apply (K.side F.left _ F.ne.symm).rot.rot
  rintro rfl
  obtain ⟨u,B,h⟩ := F.witness
  exact K.skip B.right h

lemma rank (P : Paired C) (K : Step C e b x) :
    Base C a b ∨ (Past C e a b ∧ dist a x < dist a b) ∨
      ∃ u, Base C a u ∧ dist a u = dist a b := by
  by_cases h : Base C a b
  · exact .inl h
  obtain ⟨u,B,h₁⟩ := F.witness
  have h₂ := F.before K
  have hu : u ≠ b := by rintro rfl; exact h B
  have h₃ := (P.held.spin_or F.sign F.left B.right K.left B.ne h₂.ab hu).resolve_right
    (fun hh => K.skip B.right (P.held.mid_spin F.left K.left B.right K.right hh h₁))
  rcases (B.left_le K.left).eq_or_lt with he|hl
  · exact .inr (.inr ⟨u,B,he.symm⟩)
  exact .inr (.inl ⟨⟨F.sign,K.left,h,u,B,h₃⟩,
    (P.toMutual.incline_dir F.left B.right K.left F.right h₃ h₂ ⟨u,B.right,hl⟩).resolve_left
      hl.not_gt⟩)

lemma earlier (K : Step C e b x) (h : ¬ Base C a b) : Past C e a b := by
  obtain ⟨u,B,h₁⟩ := F.witness
  have h₂ := F.before K
  have hu : u ≠ b := by rintro rfl; exact h B
  exact ⟨F.sign,K.left,h,u,B,(K.held.spin_or F.sign F.left B.right K.left B.ne h₂.ab hu).resolve_right
    (fun hh => K.skip B.right (K.held.mid_spin F.left K.left B.right K.right hh h₁))⟩

end Past

lemma Paired.orient (P : Paired C) (ha : a ∈ C) (hx : x ∈ C) (hn : a ≠ x)
    (h : ¬ Base C a x) (he : e^2=1) : Past C e a x ∨ Past C e x a := by
  obtain ⟨u,B⟩ := P.pair ha
  have hu : u ≠ x := by rintro rfl; exact h B
  rcases P.held.spin_or he ha B.right hx B.ne hn hu with h₁|h₁
  · exact .inl ⟨he,hx,h,u,B,h₁⟩
  have F : Past C (-e) a x := ⟨sign_neg he,hx,h,u,B,h₁.rev⟩
  exact .inr (by simpa using F.rev P)

lemma Paired.retreat (P : Paired C) (he : e^2=1) (hx : x ∈ C) : ∃ b, Step C e b x := by
  obtain ⟨b,K⟩ := P.advance (sign_neg he) hx
  exact ⟨b,by simpa using K.rev⟩
end

section
namespace Top
variable (T : Top X D s)
include T

lemma outer_inner_base (ha : a ∈ innerEnds X D s) (hb : b ∈ innerEnds X D s)
    (h : dist a b = s) : Base (outer X D s) a b :=
  ⟨T.outer_held,inner_outer ha,inner_outer hb,ne_of_length h T.positive,
    fun _ hx => (T.rest_limit (inner_rest ha) (outer_X hx)).trans_eq h.symm,
    fun _ hx => (T.rest_limit (inner_rest hb) (outer_X hx)).trans_eq h.symm⟩

lemma nonbase_s (F : Past (outer X D s) e a x) (h : dist a x = s) :
    a ∈ active X D ∨ x ∈ active X D := by
  rcases mem_union.mp F.left with ha|ha
  · exact .inl ha
  exact .inr ((mem_union.mp F.right).resolve_right fun hx => F.no (T.outer_inner_base ha hx h))

lemma pin_window (ha : a ∈ active X D) (F : Past (outer X D s) e a x)
    (L : Step (outer X D s) e a p) (K : Step (outer X D s) e b x) (h : dist a x = s) :
    Base (outer X D s) a b ∧ Base (outer X D s) p x := by
  obtain ⟨u,B,ht⟩ := F.witness
  obtain ⟨c,G,Q⟩ := T.follow_dir ha F.right h B F.sign ht
  have hc := Q.rev.unique K.rev
  subst c
  refine ⟨G.toBase,?_⟩
  by_cases H : Tip (outer X D s) e b a
  · obtain ⟨q,J⟩ := Seam.next_jump ⟨G,H⟩ T.outer_paired L
    have hq := J.other.unique K
    subst q;exact J.finish.toBase
  have A := T.follow_fan ha h G.toBase K L (G.toBase.flip.after T.outer_paired L H)
  exact T.bar_base T.outer_held outer_X L.right K.right A.by'

lemma window_s (F : Past (outer X D s) e a x)
    (L : Step (outer X D s) e a p) (K : Step (outer X D s) e b x) (h : dist a x = s) :
    Base (outer X D s) a b ∧ Base (outer X D s) p x := by
  rcases T.nonbase_s F h with ha|hx
  · exact T.pin_window ha F L K h
  obtain ⟨B,H⟩ := T.pin_window hx (F.rev T.outer_paired) K.rev L.rev ((dist_comm _ _).trans h)
  exact ⟨H.flip,B.flip⟩

end Top

namespace Third
variable (G : Third X D s t)
include G

lemma toward_base (F : Past (outer X D s) e a x) (K : Step (outer X D s) e b x)
    (h : t ≤ dist a x) (hn : ¬ Base (outer X D s) a b) : dist a b = s := by
  have hu := G.cap _ (outer_X F.left) _ (outer_X K.left) fun hd =>
    hn (G.bar_base G.outer_held outer_X F.left K.left hd)
  apply G.next (outer_X F.left) (outer_X K.left) hu
  rcases (F.rank G.outer_paired K).resolve_left hn with ⟨_,hh⟩|⟨u,B,hu⟩
  · exact h.trans_lt hh
  rw [← hu]
  rcases mem_union.mp F.left with ha|ha
  · exact G.lt.trans (G.gap.trans_eq (G.outer_D ha B).symm)
  exact G.lt.trans_eq (G.inner_mate ha B).2.symm

lemma toward_edge (F : Past (outer X D s) e a x) (L : Step (outer X D s) e a p)
    (K : Step (outer X D s) e b x) (h : t ≤ dist a x) (hn : ¬ Base (outer X D s) a b) :
    Base (outer X D s) p b := by
  obtain ⟨u,Q⟩ := G.outer_paired.retreat F.sign K.left
  exact (G.window_s (F.earlier K hn) L Q (G.toward_base F K h hn)).2

end Third
end

section
lemma Paired.cross_next (P : Paired C) (L : Step C e a p) (K : Step C e b x)
    (B : Base C a b) (h₁ : ¬ Base C a x) (h₂ : ¬ Base C p b) : Jump C e a p b x := by
  have F : Tip C e a b := by
    by_contra h
    exact h₁ (B.after P K h)
  rcases F.next_case P L with F'|⟨q,J⟩
  · exact (h₂ F'.toBase).elim
  have hq := J.other.unique K
  exact hq ▸ J

def FrameWing (C : Finset Pt) (e s : ℝ) (a b : Pt) :=
  Base C a b ∨ Past C e a b ∧ dist a b = s

structure Frame (C : Finset Pt) (e s t : ℝ) (p b a x : Pt) : Prop where
  base : Base C p b
  first : Step C e a p
  last : Step C e b x
  left : FrameWing C e s a b
  right : FrameWing C (-e) s x p
  long : dist a x = s ∨ dist a x = t

lemma Frame.rev (H : Frame C e s t p b a x) : Frame C (-e) s t b p x a :=
  ⟨H.base.flip,H.last.rev,H.first.rev,H.right,by simpa using H.left,by rw [dist_comm];exact H.long⟩

lemma Frame.unique (H : Frame C e s t p b a x) (F : Frame C e s t p b u v) :
    a=u ∧ x=v := ⟨H.first.rev.unique F.first.rev,H.last.unique F.last⟩

namespace Third
variable (G : Third X D s t)
include G

lemma wing (F : Past (outer X D s) e a x) (K : Step (outer X D s) e b x) (h : t ≤ dist a x) :
    FrameWing (outer X D s) e s a b := by
  by_cases H : Base (outer X D s) a b
  · exact .inl H
  exact .inr ⟨F.earlier K H,G.toward_base F K h H⟩

lemma frame (F : Past (outer X D s) e a x) (h : dist a x = s ∨ dist a x = t) :
    (∃ p b, Jump (outer X D s) e a p b x) ∨
    ∃ p b, Frame (outer X D s) e s t p b a x := by
  obtain ⟨p,L⟩ := G.outer_paired.advance F.sign F.left
  obtain ⟨b,K⟩ := G.outer_paired.retreat F.sign F.right
  have ht : t ≤ dist a x := h.elim (fun h => G.lt.le.trans_eq h.symm) (fun h => h.ge)
  by_cases B : Base (outer X D s) p b
  · exact .inr ⟨p,b,B,L,K,G.wing F K ht,G.wing (F.rev G.outer_paired) L.rev
      (by rw [dist_comm];exact ht),h⟩
  have H : Base (outer X D s) a b := by
    by_contra hn
    exact B (G.toward_edge F L K ht hn)
  exact .inl ⟨p,b,G.outer_paired.cross_next L K H F.no B⟩

end Third
end

section
def longPairs (C : Finset Pt) (s t : ℝ) := links C C s ∪ links C C t

@[simp] lemma mem_longPairs : o ∈ longPairs C s t ↔
    o.1 ∈ C ∧ o.2 ∈ C ∧ (dist o.1 o.2 = s ∨ dist o.1 o.2 = t) := by
  simp only [longPairs,mem_union,mem_links];tauto

lemma long_count (C : Finset Pt) (hs : 0 < s) (ht : 0 < t) (hl : t < s) :
    (longPairs C s t).card = 2*distMult C s+2*distMult C t := by
  have h : Disjoint (links C C s) (links C C t) := disjoint_left.mpr fun _ h k =>
    hl.ne ((mem_links.mp k).2.2.symm.trans (mem_links.mp h).2.2)
  rw [longPairs,card_union_of_disjoint h,links_twice C hs,links_twice C ht]

def framePairs (C : Finset Pt) (e s t : ℝ) :=
  (longPairs C s t).filter fun o => ∃ p b, Frame C e s t p b o.1 o.2

def frameBases (C : Finset Pt) (e s t : ℝ) :=
  (bases C).filter fun o => ∃ a x, Frame C e s t o.1 o.2 a x

@[simp] lemma mem_frameBases : o ∈ frameBases C e s t ↔ ∃ a x, Frame C e s t o.1 o.2 a x :=
  ⟨fun h => (mem_filter.mp h).2,by rintro ⟨a,x,F⟩;exact mem_filter.mpr ⟨mem_bases.mpr F.base,a,x,F⟩⟩

lemma frame_count (C : Finset Pt) (e s t : ℝ) :
    (framePairs C e s t).card ≤ (frameBases C e s t).card := by
  apply relation_bound (fun m n => Frame C e s t n.1 n.2 m.1 m.2)
  · intro m hm
    obtain ⟨p,b,F⟩ := (mem_filter.mp hm).2
    exact ⟨(p,b),mem_frameBases.mpr ⟨m.1,m.2,F⟩,F⟩
  intro m _ n _ k _ H F
  exact Prod.ext (H.unique F).1 (H.unique F).2

def jumpPairs (C : Finset Pt) (e s t : ℝ) :=
  (longPairs C s t).filter fun o => ∃ p b, Jump C e o.1 p b o.2

def shortJumps (C : Finset Pt) (e t : ℝ) :=
  (jumps C e C C).filter fun o => ∃ b x, Jump C e o.1 o.2 b x ∧ dist o.1 x < t

lemma jump_count (C : Finset Pt) (e : ℝ) (hl : t < s) :
    (jumpPairs C e s t).card + (shortJumps C e t).card ≤ (jumps C e C C).card := by
  have hs : shortJumps C e t ⊆ jumps C e C C := filter_subset _ _
  rw [← Nat.le_sub_iff_add_le (card_le_card hs),← card_sdiff_of_subset hs]
  apply relation_bound (fun m n => m.1=n.1 ∧ ∃ b, Jump C e m.1 n.2 b m.2)
  · intro m hm
    obtain ⟨hu,p,b,J⟩ := mem_filter.mp hm
    refine ⟨(m.1,p),mem_sdiff.mpr ⟨J.mem J.edge.left J.edge.right,?_⟩,rfl,b,J⟩
    intro h
    obtain ⟨v,x,G,h⟩ := (mem_filter.mp h).2
    have hx := (J.unique G).2
    change dist m.1 x < t at h
    rw [← hx] at h
    rcases (mem_longPairs.mp hu).2.2 with h'|h' <;> linarith only [h,h',hl]
  rintro m _ n _ k _ ⟨h,b,J⟩ ⟨g,v,K⟩
  have h₁ := h.trans g.symm
  rw [h₁] at J
  exact Prod.ext h₁ (J.unique K).2
end

section
namespace Third
variable (G : Third X D s t)
include G

lemma outer_cases (ha : a ∈ outer X D s) (hx : x ∈ outer X D s)
    (h : dist a x = s ∨ dist a x = t) (he : e^2=1) :
    (a,x) ∈ links (innerEnds X D s) (innerEnds X D s) s ∨
    (a,x) ∈ framePairs (outer X D s) e s t ∪ jumpPairs (outer X D s) e s t ∨
    (x,a) ∈ framePairs (outer X D s) e s t ∪ jumpPairs (outer X D s) e s t := by
  by_cases B : Base (outer X D s) a x
  · rcases mem_union.mp ha with hv|hr
    · have hh := G.outer_D hv B
      rcases h with k|k <;> linarith only [hh,k,G.gap,G.lt]
    exact .inl (mem_links.mpr ⟨hr,G.inner_mate hr B⟩)
  have hh {a x : Pt} (F : Past (outer X D s) e a x) (h : dist a x = s ∨ dist a x = t) :
      (a,x) ∈ framePairs (outer X D s) e s t ∪ jumpPairs (outer X D s) e s t := by
    have hm : (a,x) ∈ longPairs (outer X D s) s t := mem_longPairs.mpr ⟨F.left,F.right,h⟩
    rcases G.frame F h with j|f
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,j⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hm,f⟩)
  have hn : a ≠ x := h.elim (fun k => ne_of_length k G.positive) (fun k => ne_of_length k G.tpos)
  exact .inr ((G.outer_paired.orient ha hx hn B he).imp (fun F => hh F h)
    (fun F => hh F (by rw [dist_comm];exact h)))

lemma long_outer (he : e^2=1) :
    distMult (outer X D s) s + distMult (outer X D s) t +
      (shortJumps (outer X D s) e t).card + distMult (rest X D) s ≤
    2*components X D + 2*(innerEnds X D s).card +
      (frameBases (outer X D s) e s t).card := by
  let C := outer X D s
  let A := framePairs C e s t ∪ jumpPairs C e s t
  have hs : longPairs C s t ⊆ links (innerEnds X D s) (innerEnds X D s) s ∪ (A ∪ A.image Prod.swap) := by
    rintro ⟨a,x⟩ h
    obtain ⟨ha,hx,h⟩ := mem_longPairs.mp h
    rcases G.outer_cases ha hx h he with b|u|v
    · exact mem_union_left _ b
    · exact mem_union_right _ (mem_union_left _ u)
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(x,a),v,rfl⟩))
  have k := (card_le_card hs).trans (card_union_le _ _)
  rw [long_count C G.positive G.tpos G.lt,links_twice _ G.positive,
    show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _] at k
  have hu := (card_union_le A (A.image Prod.swap)).trans (Nat.add_le_add_left card_image_le A.card)
  have hs' : C ∩ exposedSides C e = exposedSides C e := inter_eq_right.mpr fun x hx =>
    (mem_exposed.mp hx).choose_spec.left
  have hh := jump_count C e G.lt
  rw [jumps_count G.outer_paired,hs',exposed_size] at hh
  have z := G.outer_count he
  rw [G.component_count he] at z
  have hA : A.card ≤ (frameBases C e s t).card + (jumpPairs C e s t).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (frame_count C e s t) _)
  unfold C at *
  omega

end Third
end

section
lemma Paired.step_miss (P : Paired C) (B : Base C a b) (L : Step C e b x)
    (hn : ¬ Base C a x) : Tip C e a b := by
  by_contra h
  exact hn (B.after P L h)

lemma Frame.step_left (H : Frame C e s t p b a x) (P : Paired C) :
    Spin e a p b := by simpa using (P.skip_base H.first.rev H.base).flip

lemma Frame.step_right (H : Frame C e s t p b a x) (P : Paired C) :
    Spin e p b x := (P.skip_base H.last H.base.flip).rot.rot

namespace Top
variable (T : Top X D s)
include T

lemma inner_wing (hb : b ∈ innerEnds X D s)
    (H : Frame (outer X D s) e s t p b a x)
    (hn : ¬ Base (outer X D s) a b) :
    a ∈ active X D ∧ dist a b = s ∧ ∃ y, Jump (outer X D s) e a p y b := by
  obtain ⟨F,h⟩ := H.left.resolve_left hn
  have ha := (T.nonbase_s F h).resolve_right (fun hv => active_inner_out hv hb)
  obtain ⟨y,K⟩ := T.outer_paired.retreat F.sign F.right
  have A := (T.window_s F H.first K h).1
  have hp := (T.inner_mate hb H.base.flip).1
  exact ⟨ha,h,y,T.outer_paired.cross_next H.first K A hn fun B =>
    active_inner_out (T.pin_partner (T.pin_partner ha A) B.flip) hp⟩

lemma twin_wing (hp : p ∈ innerEnds X D s) (hb : b ∈ innerEnds X D s)
    (H : Frame (outer X D s) e s t p b a x)
    (F : Frame (outer X D s) e s t b p y z) :
    a ∈ active X D ∧ dist a b = s ∧ Jump (outer X D s) e a p y b := by
  have mk : ¬ Base (outer X D s) a b := by
    intro B
    have h₁ : ¬Tip (outer X D s) (-e) b p :=
      (T.outer_paired.share_unique H.first.rev H.base).mp B
    have h₂ := (H.base.peer_tips H.first.rev.sign).resolve_right h₁
    have h₃ := mt (T.outer_paired.share_unique F.first.rev H.base.flip).mp
      (not_not.mpr h₂)
    obtain ⟨_,_,u,J⟩ := T.inner_wing hp F h₃
    exact h₁ J.finish
  obtain ⟨ha,h,u,J⟩ := T.inner_wing hb H mk
  have hu := J.other.rev.unique F.first.rev
  exact ⟨ha,h,hu ▸ J⟩

end Top
end

section
structure DoubleGap (X : Finset Pt) (D s t e : ℝ) (p b a y z x : Pt) : Prop where
  hp : p ∈ innerEnds X D s
  hb : b ∈ innerEnds X D s
  ha : a ∈ active X D
  hz : z ∈ active X D
  J : Jump (outer X D s) e a p y b
  K : Jump (outer X D s) e p z b x
  ab : dist a b = s
  yp : dist y p = s
  zb : dist z b = s
  xp : dist x p = s
  ax : dist a x = t
  yz : dist y z = t

namespace Third
variable (G : Third X D s t)
include G

lemma second_frame (ha : a ∈ active X D) (J : Jump (outer X D s) e a p y b)
    (H : Frame (outer X D s) e s t p b a x) : dist a x = t := by
  refine H.long.resolve_left fun h => ?_
  have hax := ne_of_length h G.positive
  have h₁ := (H.last.side J.edge.left J.across.ac.symm hax.symm).rot.rot
  have h₂ := G.outer_held.spin J.edge.left J.start.right J.other.right H.last.right J.across h₁
  exact H.last.ne ((G.follow_tip ha H.last.right h J.start h₂).unique J.other).symm

lemma double_gap (hp : p ∈ innerEnds X D s) (hb : b ∈ innerEnds X D s)
    (H : Frame (outer X D s) e s t p b a x)
    (F : Frame (outer X D s) e s t b p y z) : DoubleGap X D s t e p b a y z x := by
  obtain ⟨ha,h₁,J⟩ := G.twin_wing hp hb H F
  obtain ⟨hy,h₂,_⟩ := G.twin_wing hb hp F H
  obtain ⟨hz,h₃,K⟩ := G.twin_wing hp hb F.rev H.rev
  obtain ⟨hx,h₄,_⟩ := G.twin_wing hb hp H.rev F.rev
  exact ⟨hp,hb,ha,hz,J,by simpa using K.rev,h₁,h₂,h₃,h₄,G.second_frame ha J H,
    G.second_frame hy J.swap F⟩

end Third

namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x)
include H
lemma swap (G : Top X D s) : DoubleGap X D s t e b p y a x z :=
  ⟨H.hb,H.hp,G.pin_partner H.ha H.J.start.toBase,G.pin_partner H.hz H.K.finish.toBase,
    H.J.swap,H.K.swap,H.yp,H.ab,H.xp,H.zb,H.yz,H.ax⟩
lemma rev : DoubleGap X D s t (-e) p b z x a y :=
  ⟨H.hp,H.hb,H.hz,H.ha,H.K.rev,H.J.rev,H.zb,H.xp,H.ab,H.yp,
    (dist_comm _ _).trans H.yz,(dist_comm _ _).trans H.ax⟩
lemma ay (G : Top X D s) : dist a y = D := G.outer_D H.ha H.J.start.toBase
lemma zx (G : Top X D s) : dist z x = D := G.outer_D H.hz H.K.finish.toBase
lemma pb (G : Top X D s) : dist p b = s := (G.inner_mate H.hp H.K.start.toBase).2
lemma az : a ≠ z := by
  rintro rfl
  exact H.K.front.skew H.J.back.rot
lemma yx (G : Top X D s) : y ≠ x := (H.swap G).az
end DoubleGap
end

section
lemma equal_cross_axis (haz : dist a z ≤ D) (hyx : dist y x ≤ D)
    (ht : 0 < t) (hd : t < D) (hn : a ≠ z)
    (hay : dist a y = D) (hzx : dist z x = D) (hax : dist a x = t) (hzy : dist z y = t)
    (hp : dist y p = dist x p) : dist a p = dist z p := by
  have H := along_eq a z y
  have K := along_eq a z x
  have Hy := coords a z y
  have Kx := coords a z x
  rw [hay,hzy] at H
  rw [hax,hzx] at K
  rw [hay] at Hy
  rw [hax] at Kx
  have he : along a z y+along a z x=dist a z^2 := by linarith only [H,K]
  have hf : along a z y-along a z x=D^2-t^2 := by linarith only [H,K]
  have hh : turn a z y^2 = turn a z x^2 := by
    linarith only [Hy,Kx,congrArg (fun u => (along a z y-along a z x)*u) he,
      congrArg (fun u => u*dist a z^2) hf]
  have hl : turn a z y = turn a z x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh|hh
    · exact hh
    have h := coords_dist a z y x
    rw [hh] at h Hy
    have hh' : 0 < dist a z^2 * (2*D^2+2*t^2-dist a z^2-dist y x^2) :=
      mul_pos (sq_pos_of_pos (dist_pos.mpr hn)) (by linarith only [sq_cap haz,sq_cap hyx,sq_pos_of_pos ht])
    linarith only [h,Hy,Kx,congrArg (fun u : ℝ => u^2) he,hh']
  have h₁ := coords_dist a z y p
  have h₂ := coords_dist a z x p
  rw [hl,hp] at h₁
  have h : (along a z y-along a z x)*(along a z y+along a z x-2*along a z p)=0 := by
    linarith only [h₁,h₂]
  rw [he,hf] at h
  have h' := (mul_eq_zero.mp h).resolve_left (sub_pos.mpr ((sq_lt_sq₀ ht.le (ht.trans hd).le).mpr hd)).ne'
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [along_eq a z p,h']

lemma DoubleGap.reflect (H : DoubleGap X D s t e p b a y z x) (G : Third X D s t) :
    dist a p = dist z p :=
  equal_cross_axis (G.bound _ (active_sub H.ha) _ (active_sub H.hz))
    (G.bound _ (outer_X H.J.other.left) _ (outer_X H.K.other.right)) G.tpos
    (G.lt.trans G.gap) H.az (H.ay G.toTop) (H.zx G.toTop) H.ax ((dist_comm _ _).trans H.yz)
    (H.yp.trans H.xp.symm)
end

section
lemma gap_product_axis {W U V M N P Z : ℝ}
    (hw : 0 < W) (h₁ : 4*M^2 = U*(4*W-U)) (h₂ : 4*N^2 = V*(4*W-V))
    (h₃ : 2*W*P=U*V-4*M*N) (h₄ : W*Z = U*V) :
    P^2 = Z*(4*W-U-V+P) := by
  apply mul_left_cancel₀ (show 4*W^2 ≠ 0 by positivity)
  have he : (2*W*P-U*V)^2 = (U*(4*W-U))*(V*(4*W-V)) := by
    rw [h₃,← h₁,← h₂]
    ring
  linarith only [he,congrArg (fun w => 4*W*w*(4*W-U-V+P)) h₄]

namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : Third X D s t)
include H G

lemma turn_eq : turn p b y = -turn p b x := by
  have h := (H.swap G.toTop).reflect G
  have hy : dist p y = dist p x := (dist_comm _ _).trans
    (H.yp.trans (H.xp.symm.trans (dist_comm _ _)))
  have he : along p b y = along p b x := by
    rw [dist_comm y b,dist_comm x b] at h
    have hh := along_eq p b y
    rw [hy,h] at hh
    linarith only [hh,along_eq p b x]
  have hu := coords p b y
  rw [hy,he] at hu
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn p b y^2=turn p b x^2 by
    linarith only [hu,coords p b x])).resolve_left fun ht =>
      H.yx G.toTop (coord_inj H.K.start.ne he ht)

lemma metric :
    s^2*(D^2+t^2-2*s^2) = dist a p^2*dist y b^2 ∧
    (D^2-s^2)^2 = (D^2+t^2-2*s^2)*(4*s^2-dist a p^2-dist y b^2+(D^2-s^2)) := by
  have h := H.pb G.toTop
  have hu : 2*along p b a = dist a p^2 := by
    have hh := along_eq p b a
    rw [h,dist_comm p a,dist_comm b a,H.ab] at hh
    linarith only [hh]
  have hv : 2*along p b y = 2*s^2-dist y b^2 := by
    have hh := along_eq p b y
    rw [h,dist_comm p y,dist_comm b y,H.yp] at hh
    linarith only [hh]
  have hx : 2*along p b x = 2*s^2-dist y b^2 := by
    have hh := along_eq p b x
    rw [h,dist_comm p x,dist_comm b x,H.xp,← (H.swap G.toTop).reflect G] at hh
    linarith only [hh]
  have h₁ : 4*turn p b a^2 = dist a p^2*(4*s^2-dist a p^2) := by
    have hh := coords p b a
    rw [h,dist_comm p a] at hh
    linarith only [hh,congrArg (fun u : ℝ => u^2) hu]
  have h₂ : 4*turn p b y^2 = dist y b^2*(4*s^2-dist y b^2) := by
    have hh := coords p b y
    rw [h,dist_comm p y,H.yp] at hh
    linarith only [hh,congrArg (fun u : ℝ => u^2) hv]
  have k := coords_dist p b a y
  have l' := coords_dist p b a x
  rw [h,H.ay G.toTop] at k
  rw [h,H.ax,show turn p b x = -turn p b y by rw [H.turn_eq G,neg_neg]] at l'
  have h₃ : 2*s^2*(D^2-s^2) = dist a p^2*dist y b^2-4*turn p b a*turn p b y := by
    linarith only [k,h₁,h₂,congrArg (fun u : ℝ => u^2) (congrArg₂ (· - ·) hu hv)]
  have h₄ : s^2*(D^2+t^2-2*s^2) = dist a p^2*dist y b^2 := by
    linarith only [l',h₁,h₂,h₃,congrArg (fun u : ℝ => u^2) (congrArg₂ (· - ·) hu hx)]
  exact ⟨h₄,gap_product_axis (sq_pos_of_pos G.positive) h₁ h₂ h₃ h₄⟩

end DoubleGap
end

section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : Third X D s t)
include H G

lemma positive : 0 < D^2+t^2-2*s^2 := by
  apply pos_of_mul_pos_right _ (sq_nonneg s)
  rw [(H.metric G).1]
  exact mul_pos (sq_pos_of_pos (dist_pos.mpr H.J.edge.ne)) (sq_pos_of_pos (dist_pos.mpr H.J.other.ne))

lemma low : t < 2*s-D := by
  obtain ⟨hu,hv⟩ := H.metric G
  have h₁ := sq_cap (G.rest_limit (inner_rest H.hp) (active_sub H.ha))
  have h₂ := sq_cap (G.rest_limit (inner_rest H.hb) (outer_X H.J.other.left))
  rw [dist_comm] at h₁ h₂
  have he : dist a p^2+dist y b^2 ≤ s^2+(D^2+t^2-2*s^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.positive)
    linarith only [hu,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hl : 3*s^2 < 4*s^2-dist a p^2-dist y b^2+(D^2-s^2) := by
    linarith only [he,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt]
  have hf : (D+s)^2 < 6*s^2 := by
    have h : 2*D < 3*s := G.high
    linarith only [G.strong_ratio,mul_lt_mul_of_pos_right h G.positive]
  have h₃ : 0 < 2*s-D := by linarith only [G.high,G.positive]
  apply (sq_lt_sq₀ G.tpos.le h₃.le).mp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*s^2 by positivity)
  linarith only [hv,mul_lt_mul_of_pos_left hl (H.positive G),
    mul_lt_mul_of_pos_right hf (sq_pos_of_pos (sub_pos.mpr G.gap))]

end DoubleGap
end

section
def innerFrames (X : Finset Pt) (D s t e : ℝ) :=
  links (innerEnds X D s) (innerEnds X D s) s ∩ frameBases (outer X D s) e s t

def pinFrames (X : Finset Pt) (D s t e : ℝ) :=
  bases (active X D) ∩ frameBases (outer X D s) e s t

def doubleFrames (X : Finset Pt) (D s t e : ℝ) :=
  innerFrames X D s t e ∩ (innerFrames X D s t e).image Prod.swap

def vacantFrames (X : Finset Pt) (D s t e : ℝ) :=
  links (innerEnds X D s) (innerEnds X D s) s \
    (innerFrames X D s t e ∪ (innerFrames X D s t e).image Prod.swap)

lemma innerFrames_sub : innerFrames X D s t e ⊆ links (innerEnds X D s) (innerEnds X D s) s :=
  inter_subset_left

@[simp] lemma mem_swap_image {S : Finset (Pt × Pt)} : o ∈ S.image Prod.swap ↔ o.swap ∈ S := by
  constructor
  · rintro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simpa using hz
  exact fun h => mem_image.mpr ⟨o.swap,h,Prod.swap_swap _⟩

lemma innerFrames_swap :
    (innerFrames X D s t e).image Prod.swap ⊆ links (innerEnds X D s) (innerEnds X D s) s := by
  intro o ho
  obtain ⟨h,k,l⟩ := mem_links.mp (innerFrames_sub (mem_swap_image.mp ho))
  exact mem_links.mpr ⟨k,h,(dist_comm _ _).trans l⟩

namespace Third
variable (G : Third X D s t)
include G

lemma frame_sum (e : ℝ) :
    2*(innerFrames X D s t e).card + (vacantFrames X D s t e).card =
    2*distMult (rest X D) s + (doubleFrames X D s t e).card := by
  have h := card_union_add_card_inter (innerFrames X D s t e) ((innerFrames X D s t e).image Prod.swap)
  rw [card_image_of_injective _ Prod.swap_injective] at h
  unfold vacantFrames doubleFrames
  rw [card_sdiff_of_subset (union_subset innerFrames_sub innerFrames_swap),
    links_twice _ G.positive,show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _]
  have u := card_le_card (union_subset (innerFrames_sub (X:=X) (D:=D) (s:=s) (t:=t) (e:=e))
    (innerFrames_swap (e:=e) (t:=t)))
  rw [links_twice _ G.positive,show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _] at u
  omega

lemma double_of_mem (h : o ∈ doubleFrames X D s t e) :
    ∃ a y z x, DoubleGap X D s t e o.1 o.2 a y z x := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp h
  obtain ⟨hp,hb,_⟩ := mem_links.mp (innerFrames_sub h₁)
  obtain ⟨a,x,H⟩ := mem_frameBases.mp (mem_inter.mp h₁).2
  obtain ⟨y,z,F⟩ := mem_frameBases.mp (mem_inter.mp (mem_swap_image.mp h₂)).2
  exact ⟨a,y,z,x,G.double_gap hp hb H F⟩

lemma no_double (h : 2*s-D ≤ t) (e : ℝ) : doubleFrames X D s t e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro o ho
  obtain ⟨a,y,z,x,H⟩ := G.double_of_mem ho
  exact h.not_gt (H.low G)

lemma outer_budget (he : e^2 = 1) :
    2*(distMult (outer X D s) s + distMult (outer X D s) t +
      (shortJumps (outer X D s) e t).card) + (vacantFrames X D s t e).card ≤
    4*components X D + 4*(innerEnds X D s).card + 2*(pinFrames X D s t e).card +
      (doubleFrames X D s t e).card := by
  have h : frameBases (outer X D s) e s t ⊆ pinFrames X D s t e ∪ innerFrames X D s t e := by
    intro o ho
    have hb := (mem_filter.mp ho).1
    rw [G.outer_bases] at hb
    exact (mem_union.mp hb).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h,ho⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨h,ho⟩))
  have := (card_le_card h).trans (card_union_le _ _)
  have := G.frame_sum e
  have := G.long_outer he
  omega

end Third
end

section
namespace Jump
variable (J : Jump C e p z b x)
include J

lemma blocks (h : dist p x ≠ s) (F : Frame C e s t p b a y) : False := by
  have hy := F.last.unique J.other
  subst y
  rcases F.right with B|⟨_,k⟩
  · exact J.swap.not_bp B.flip
  exact h ((dist_comm _ _).trans k)

lemma obstruct (h : dist p x ≠ s) (k : dist b z ≠ s) (he : f^2=1) :
    (p,b) ∉ frameBases C f s t ∧ (b,p) ∉ frameBases C f s t := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (he.trans J.edge.sign.symm) with rfl|rfl
  · constructor
    · intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.blocks h F
    intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.swap.blocks k F
  constructor
  · intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.swap.blocks k (by simpa using F.rev)
  intro u; obtain ⟨_,_,F⟩ := mem_frameBases.mp u; exact J.blocks h (by simpa using F.rev)

end Jump

def silentSteps (X : Finset Pt) (D s e : ℝ) :=
  (jumps (outer X D s) e (innerEnds X D s) (outer X D s)).filter fun o =>
    ∃ b x, Jump (outer X D s) e o.1 o.2 b x ∧ dist o.1 x ≠ s ∧ dist b o.2 ≠ s

namespace Third
variable (G : Third X D s t)
include G

lemma silent_count (e : ℝ) (hf : f^2=1) :
    (silentSteps X D s e).card ≤ (vacantFrames X D s t f).card := by
  apply relation_bound fun m n => m.1=n.1 ∧ Step (outer X D s) e m.1 m.2
  · intro m hm
    obtain ⟨h,b,x,J,k,l⟩ := mem_filter.mp hm
    have hp := (mem_jumps.mp h).1
    obtain ⟨h₁,h₂⟩ := J.obstruct (t:=t) k l hf
    refine ⟨(m.1,b),mem_sdiff.mpr ⟨mem_links.mpr ⟨hp,G.inner_mate hp J.start.toBase⟩,?_⟩,
      rfl,J.edge⟩
    intro u
    exact (mem_union.mp u).elim (fun u => h₁ (mem_inter.mp u).2)
      (fun u => h₂ (mem_inter.mp (mem_swap_image.mp u)).2)
  rintro m _ n _ k _ ⟨h,H⟩ ⟨h',F⟩
  have hn := h.trans h'.symm
  rw [hn] at H
  exact Prod.ext hn (H.unique F)

lemma inside_silent (e : ℝ) : insideSteps X D s e ⊆ silentSteps X D s e := by
  intro m hm
  obtain ⟨hp,hz,b,x,J⟩ := mem_jumps.mp hm
  have hb := (G.inner_mate hp J.start.toBase).1
  have hx := (G.inner_mate hz J.finish.toBase).1
  exact mem_filter.mpr ⟨J.mem hp (inner_outer hz),b,x,J,
    fun h => J.swap.not_bp (G.outer_inner_base hp hx h),
    fun h => J.not_bp (G.outer_inner_base hb hz h)⟩

lemma inside_vacant (he : e^2=1) :
    (insideSteps X D s e).card ≤ (vacantFrames X D s t e).card :=
  (card_le_card (G.inside_silent e)).trans (G.silent_count e he)

end Third
end

section
structure HighThird (X : Finset Pt) (D s t : ℝ) : Prop extends Third X D s t where
  height : 2*s-D ≤ t

lemma Frame.monge (H : Frame C e s t p b a x) (P : Paired C) (hn : a ≠ x) :
    dist a x + dist p b < dist a b + dist p x := by
  have ht := H.step_left P
  have hu := (H.last.side H.first.left ht.ac.symm hn.symm).rot.rot
  exact P.held.outer_cost H.first.left H.first.right H.last.left H.last.right ht hu

lemma HighThird.paid (G : HighThird X D s t) (hp : p ∈ active X D)
    (H : Frame (outer X D s) e s t p b a x) :
    Base (outer X D s) a b ∨ Base (outer X D s) x p := by
  by_contra! h
  have h₁ := (H.left.resolve_left h.1).2
  have h₂ := (H.right.resolve_left h.2).2
  rw [dist_comm] at h₂
  have hx : t ≤ dist a x := H.long.elim (fun h => G.lt.le.trans_eq h.symm) (fun h => h.ge)
  have hn := dist_pos.mp (G.tpos.trans_le hx)
  linarith only [G.height,hx,H.monge G.outer_paired hn,h₁,h₂,G.outer_D hp H.base]

def extensions (C : Finset Pt) (e : ℝ) := bases C \ tips C e

@[simp] lemma mem_extensions : o ∈ extensions C e ↔ Base C o.1 o.2 ∧ ¬ Tip C e o.1 o.2 := by
  simp [extensions]

def continuations (C : Finset Pt) (e : ℝ) :=
  extensions C e ∩ (extensions C (-e)).image Prod.swap

@[simp] lemma mem_cont : o ∈ continuations C e ↔
    Base C o.1 o.2 ∧ ¬Tip C e o.1 o.2 ∧ ¬Tip C (-e) o.2 o.1 := by
  rw [continuations,mem_inter,mem_extensions,mem_swap_image,mem_extensions]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1.flip,h.2.2⟩⟩

lemma HighThird.frame_cover (G : HighThird X D s t) (e : ℝ) :
    pinFrames X D s t e ⊆ extensions (active X D) e ∪ (extensions (active X D) (-e)).image Prod.swap := by
  rintro ⟨p,b⟩ h
  obtain ⟨h,k⟩ := mem_inter.mp h
  have B := mem_bases.mp h
  obtain ⟨a,x,H⟩ := mem_frameBases.mp k
  rcases G.paid B.left H with F|F
  · exact mem_union_right _ (mem_swap_image.mpr (mem_extensions.mpr ⟨B.flip,fun h =>
      (G.outer_paired.share_unique H.first.rev H.base).mp F ((G.tip_outer B.right).mpr h)⟩))
  exact mem_union_left _ (mem_extensions.mpr ⟨B,fun h =>
    (G.outer_paired.share_unique H.last H.base.flip).mp F ((G.tip_outer B.left).mpr h)⟩)

lemma Top.extension_count (T : Top X D s) (he : e^2=1) :
    (extensions (active X D) e).card + 2*components X D = (active X D).card := by
  have h : tips (active X D) e ⊆ bases (active X D) :=
    fun _ k => mem_bases.mpr (mem_tips.mp k).toBase
  have k : (extensions (active X D) e).card + (tips (active X D) e).card =
      (bases (active X D)).card := card_sdiff_add_card_eq_card h
  rw [T.pins_paired.tips he,T.pin_edges,links_twice _ T.pos,active_eq] at k
  have := T.component_edges
  omega
end

section
namespace Top
variable (T : Top X D s)
include T

lemma is_tipD (H : Tip (active X D) e a b) (F : Tip (active X D) (-e) a b) :
    a ∈ tipsD X D := by
  have all {x} (hx : x ∈ X) (hax : dist a x = D) : x=b := by
    by_contra h
    have B := T.pin_base (active_sub H.left) hx hax
    exact (H.last B h).skew (spin_neg.mp (F.last B h))
  refine mem_sdiff.mpr ⟨H.left,fun h => ?_⟩
  obtain ⟨u,hu,v,hv,hn,hau,hav⟩ := hub_pair h
  exact hn ((all hu hau).trans (all hv hav).symm)

lemma tipD_both (ha : a ∈ tipsD X D) (B : Base (active X D) a b) (he : e^2=1) :
    Tip (active X D) e a b :=
  ⟨B,he,fun _ H hn => (hn (tipsD_unique ha (active_sub H.right) (active_sub B.right)
    (T.base_pin H) (T.base_pin B))).elim⟩

lemma hub_cont (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (h : dist a b = D)
    (he : e^2=1) :
    (a,b) ∈ continuations (active X D) e ∨ (b,a) ∈ continuations (active X D) e := by
  have B := T.pin_base (hubs_X ha) (hubs_X hb) h
  have hu (x : Tip (active X D) e a b) (y : Tip (active X D) (-e) a b) : False :=
    (mem_sdiff.mp (T.is_tipD x y)).2 ha
  have hv (x : Tip (active X D) e b a) (y : Tip (active X D) (-e) b a) : False :=
    (mem_sdiff.mp (T.is_tipD x y)).2 hb
  rcases B.peer_tips he with F|F
  · have H := (B.peer_tips (sign_neg he)).resolve_left (hu F)
    exact .inr (mem_cont.mpr ⟨B.flip,fun K => hv K H,hu F⟩)
  have H := (B.peer_tips (sign_neg he)).resolve_right (hv F)
  exact .inl (mem_cont.mpr ⟨B,fun K => hu K H,hv F⟩)

lemma extension_hub (he : e^2=1) (h : o ∈ extensions (active X D) e) :
    o.1 ∈ hubs X D := by
  obtain ⟨B,F⟩ := mem_extensions.mp h
  by_contra k
  exact F (T.tipD_both (mem_sdiff.mpr ⟨B.left,k⟩) B he)

lemma cont_hubs (he : e^2=1) (h : o ∈ continuations (active X D) e) :
    o ∈ links (hubs X D) (hubs X D) D := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp h
  exact mem_links.mpr ⟨T.extension_hub he h₁,T.extension_hub (sign_neg he) (mem_swap_image.mp h₂),
    T.base_pin (mem_cont.mp h).1⟩

lemma cont_count (he : e^2=1) :
    (continuations (active X D) e).card = distMult (hubs X D) D := by
  let C := continuations (active X D) e
  have h : C ∪ C.image Prod.swap = links (hubs X D) (hubs X D) D := by
    ext ⟨a,b⟩
    rw [mem_union,mem_swap_image]
    constructor
    · rintro (h|h)
      · exact T.cont_hubs he h
      obtain ⟨hb,ha,hab⟩ := mem_links.mp (T.cont_hubs he h)
      exact mem_links.mpr ⟨ha,hb,(dist_comm _ _).trans hab⟩
    intro h
    obtain ⟨ha,hb,k⟩ := mem_links.mp h
    exact T.hub_cont ha hb k he
  have hd : Disjoint C (C.image Prod.swap) := by
    apply disjoint_left.mpr
    intro m hm hk
    obtain ⟨B,h₁,_⟩ := mem_cont.mp hm
    exact (mem_cont.mp (mem_swap_image.mp hk)).2.1 ((B.peer_tips he).resolve_left h₁)
  apply_fun Finset.card at h
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,
    links_twice _ T.pos] at h
  unfold C at h
  omega

end Top

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma frame_limit (he : e^2=1) :
    (pinFrames X D s t e).card + isolatedD X D ≤ distMult X D + extrasD X D := by
  have h := card_union_add_card_inter (extensions (active X D) e)
    ((extensions (active X D) (-e)).image Prod.swap)
  rw [card_image_of_injective _ Prod.swap_injective] at h
  have k := G.cont_count he
  unfold continuations at k
  have := card_le_card (G.frame_cover e)
  have := G.extension_count he
  have := G.extension_count (sign_neg he)
  have := G.component_edges
  have := G.hub_edges
  unfold extrasD
  omega

lemma outer_high (he : e^2=1) :
    2*(distMult (outer X D s) s + distMult (outer X D s) t +
      (shortJumps (outer X D s) e t).card + components X D + (hubs X D).card + isolatedD X D) +
      (vacantFrames X D s t e).card ≤ 4*(outer X D s).card := by
  have h := G.outer_budget he
  rw [G.no_double G.height,card_empty] at h
  have k := G.frame_limit he
  have := G.component_edges
  have := G.hub_bound
  unfold extrasD at k
  rw [outer_card]
  omega

end HighThird
end

section

structure MidRay (e : ℝ) (z a x b : Pt) : Prop where
  sign : e^2=1
  left : Spin e z a x
  right : Spin e z x b
  span : Spin e z a b
  acute : 0 ≤ along z a b

lemma Spin.strict_along (h : Spin e z a b) :
    along z a b < dist z a * dist z b := by
  have ht : turn z a b ≠ 0 := fun ht => by simp [Spin,ht] at h
  exact lt_of_le_of_ne (along_upper z a b) (fun he => by
    have hh := coords z a b
    rw [he,mul_pow] at hh
    linarith only [hh,sq_pos_of_ne_zero ht])

def rayProj (z u a : Pt) := along z u a / dist z a

lemma rayProj_eq (hz : z ≠ a) : dist z a * rayProj z u a = along z u a :=
  mul_div_cancel₀ _ (dist_pos.mpr hz).ne'

namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma rev : MidRay (-e) z b x a :=
  ⟨sign_neg H.sign,H.right.rev,H.left.rev,H.span.rev,by rw [along_commute];exact H.acute⟩

lemma weights :
    e*turn z a b*dist z x < e*turn z a x*dist z b + e*turn z x b*dist z a := by
  have h := spin_dot e z x a x b
  rw [along_last,along_commute z x a] at h
  apply lt_of_mul_lt_mul_right _ (dist_nonneg (x:=z) (y:=x))
  linarith only [h,mul_lt_mul_of_pos_left H.right.strict_along (show 0 < e*turn z a x from H.left),
    mul_lt_mul_of_pos_left H.left.strict_along (show 0 < e*turn z x b from H.right)]

lemma weight_lt : e*turn z a x*dist z b < e*turn z a b*dist z x := by
  have h := spin_dot e z b a x b
  rw [along_last,along_commute z b a,along_commute z b x] at h
  apply lt_of_mul_lt_mul_right _ (dist_nonneg (x:=z) (y:=b))
  linarith only [h,mul_nonneg (le_of_lt H.right) H.acute,
    mul_lt_mul_of_pos_left H.right.strict_along (show 0 < e*turn z a b from H.span)]

lemma balance (u : Pt) :
    e*turn z a x*dist z b*rayProj z u b + e*turn z x b*dist z a*rayProj z u a =
      e*turn z a b*dist z x*rayProj z u x := by
  rw [mul_assoc _ (dist z b),mul_assoc _ (dist z a),mul_assoc _ (dist z x),
    rayProj_eq H.span.ac,rayProj_eq H.span.ab,rayProj_eq H.left.ac]
  exact spin_dot e z u a x b

lemma lower (h₁ : rayProj z u x ≤ rayProj z u a) (h₂ : rayProj z u x ≤ rayProj z u b)
    (h : 0 < rayProj z u a) : False := by
  have hp := mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)
  have hq := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
  rcases le_or_gt (rayProj z u x) 0 with hl|hl
  · linarith only [H.balance u,mul_le_mul_of_nonneg_left h₂ hq.le,
      mul_le_mul_of_nonpos_right H.weight_lt.le hl,mul_pos hp h]
  linarith only [H.balance u,mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ hq.le,mul_lt_mul_of_pos_right H.weights hl]

end MidRay
end

section
lemma ray_above (ht : 0 < t) (ha : t ≤ dist z a) (hd : dist z u ≤ r) (hua : dist u a ≤ r) :
    dist z u^2 + t^2 - r^2 ≤ 2*t*rayProj z u a := by
  have hp := ht.trans_le ha
  apply le_of_mul_le_mul_left _ hp
  have he := rayProj_eq (u:=u) (dist_pos.mp hp)
  linarith only [congrArg (fun v => 2*t*v) he,
    congrArg (fun v => t*v) (along_eq z u a),mul_le_mul_of_nonneg_left (sq_cap hua) ht.le,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (sq_cap hd)),
    mul_nonneg (sub_nonneg.mpr ha) (mul_pos ht hp).le]

lemma ray_below (ht : 0 < t) (ha : z ≠ a) (h : dist z a ≤ t)
    (hd : dist z u ≤ r) (hua : r ≤ dist u a) :
    2*t*rayProj z u a ≤ dist z u^2 + t^2 - r^2 := by
  have hp := dist_pos.mpr ha
  apply le_of_mul_le_mul_left _ hp
  have he := rayProj_eq (u:=u) ha
  linarith only [congrArg (fun v => 2*t*v) he,
    congrArg (fun v => t*v) (along_eq z u a),mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (dist_nonneg.trans hd) dist_nonneg).mpr hua) ht.le,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (sq_cap hd)),
    mul_nonneg (sub_nonneg.mpr h) (mul_pos ht hp).le]

lemma ray_pos (ha : z ≠ u) (h : dist u a ≤ dist z a) : 0 < rayProj z u a := by
  have hn : z ≠ a := by
    rintro rfl
    rw [dist_self,dist_comm u z] at h
    exact (dist_pos.mpr ha).not_ge h
  apply div_pos _ (dist_pos.mpr hn)
  linarith only [along_eq z u a,sq_cap h,sq_pos_of_pos (dist_pos.mpr ha)]

lemma MidRay.support (H : MidRay e z a x b) (ht : 0 < t)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t)
    (hn : z ≠ u) (hd : dist z u ≤ r) (hux : r ≤ dist u x)
    (hua : dist u a ≤ r) (hub : dist u b ≤ r) : t < dist u a ∧ t < dist u b := by
  have he := ray_below ht H.left.ac hx hd hux
  have h₁ := le_of_mul_le_mul_left (he.trans (ray_above ht ha hd hua)) (by positivity : 0 < 2*t)
  have h₂ := le_of_mul_le_mul_left (he.trans (ray_above ht hb hd hub)) (by positivity : 0 < 2*t)
  exact ⟨lt_of_not_ge fun h => H.lower h₁ h₂ (ray_pos hn (h.trans ha)),
    lt_of_not_ge fun h => H.rev.lower h₂ h₁ (ray_pos hn (h.trans hb))⟩

lemma MidRay.circle (H : MidRay e z a x b) (_ht : 0 < t)
    (ha : dist z a = t) (hb : dist z b = t) (hx : dist z x = t)
    (hn : z ≠ u) (_hd : dist z u ≤ r) (hux : dist u x = r)
    (hua : dist u a = r) (hub : dist u b = r) : False := by
  have hh : ({a,x,b} : Finset Pt).card ≤ 2 :=
    circles_bound hn (fun y hy => by
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> assumption)
      (fun y hy => by
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl <;> assumption) (r:=t) (s:=r)
  have := H.left.bc
  have h' := H.span.bc
  have h'' := H.right.bc
  simp [this,h',h''] at hh
end

section
lemma ray_acute (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hab : dist a b^2 ≤ 2*t^2)
    (ht : 0 < t) : 0 ≤ along z a b := by
  linarith only [along_eq z a b,hab,(sq_le_sq₀ ht.le dist_nonneg).mpr ha,
    (sq_le_sq₀ ht.le dist_nonneg).mpr hb]

lemma MidRay.of (he : e^2=1) (h : Spin e z a x) (h' : Spin e z x b)
    (ha : 0 ≤ along z a x) (hb : 0 ≤ along z a b) : MidRay e z a x b := by
  have hi := spin_dot e z a a x b
  rw [along_last] at hi
  have hp : 0 < e*turn z a b*along z a x := hi ▸ add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h) hb)

      (mul_pos h' (sq_pos_of_pos (dist_pos.mpr h.ab)))
  exact ⟨he,h,h',pos_of_mul_pos_left hp ha,hb⟩

lemma middle_three (hab : turn z a b ≠ 0) (hac : turn z a c ≠ 0) (hbc : turn z b c ≠ 0)
    (ab : 0 ≤ along z a b) (ac : 0 ≤ along z a c) (bc : 0 ≤ along z b c) :
    ∃ e, MidRay e z a b c ∨ MidRay e z b c a ∨ MidRay e z c a b := by
  obtain ⟨e,he,h⟩ := dir_of_ne hab
  have h₁ : Spin e z a c ∨ Spin e z c a := by
    rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hac).lt_or_gt with k|k
    · exact Or.inr (by rwa [Spin,turn_swap,mul_neg,neg_pos])
    exact Or.inl k
  have h₂ : Spin e z b c ∨ Spin e z c b := by
    rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hbc).lt_or_gt with k|k
    · exact Or.inr (by rwa [Spin,turn_swap,mul_neg,neg_pos])
    exact Or.inl k
  rcases h₂ with k|k
  · exact ⟨e,.inl (MidRay.of he h k ab ac)⟩
  rcases h₁ with hl|hl
  · exact ⟨-e,.inr (.inl (MidRay.of he hl k ac ab).rev)⟩
  rw [along_commute z a c] at ac
  rw [along_commute z b c] at bc
  exact ⟨e,.inr (.inr (MidRay.of he hl h ac bc))⟩

lemma rays_two (ht : 0 < t) (h : ∀ a ∈ C, dist z a = t)
    (hh : ∀ a ∈ C, ∀ b ∈ C, dist a b^2 ≤ 2*t^2)
    (no : ∀ ⦃a⦄, a ∈ C → ∀ ⦃x⦄, x ∈ C → ∀ ⦃b⦄, b ∈ C → ∀ ⦃e⦄, MidRay e z a x b → False) :
    C.card ≤ 2 := by
  by_contra! hu
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three hu
  have sep {a b} (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b) : turn z a b ≠ 0 :=
    cone_ne (h _ ha) (h _ hb) hn ((sq_lt_sq₀ dist_nonneg (by positivity)).mp
      (by linarith only [hh _ ha _ hb,sq_pos_of_pos ht]))
  have dot {a b} (ha : a ∈ C) (hb : b ∈ C) : 0 ≤ along z a b :=
    ray_acute (h _ ha).ge (h _ hb).ge (hh _ ha _ hb) ht
  obtain ⟨e,H|H|H⟩ := middle_three (sep ha hb ab) (sep ha hc ac) (sep hb hc bc)
    (dot ha hb) (dot ha hc) (dot hb hc)
  · exact no ha hb hc H
  · exact no hb hc ha H
  exact no hc ha hb H
end

section
lemma spin_negative (he : e^2=1) (h : Spin e z a x)
    (hp : rayProj z u a < 0) (hx : rayProj z u x ≤ rayProj z u a) :
    Spin e z u a := by
  have ha := dist_pos.mpr h.ab
  have heq := rayProj_eq (u:=u) h.ab
  have heq' := rayProj_eq (u:=u) h.ac
  have hh : along z a u < 0 := by
    rw [along_commute,← heq];exact mul_neg_of_pos_of_neg ha hp
  have h₁ : dist z a * along z u x ≤ dist z x * along z a u := by
    rw [along_commute z a u,← heq,← heq']
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le (dist_nonneg (x:=z) (y:=x)))]
  have ht : turn z a u * turn z a x < 0 := by
    linarith only [coord_dot z a u x,mul_le_mul_of_nonneg_left h₁ ha.le,
      mul_lt_mul_of_neg_left h.strict_along hh]
  unfold Spin
  rw [turn_swap,mul_neg,neg_pos]
  exact neg_of_mul_neg_left (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact ht) (show 0 ≤ e*turn z a x from le_of_lt h)

namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma negative (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b)
    (hu : z ≠ u) : rayProj z u a < 0 := by
  have h₁ := not_lt.mp (fun h => H.lower ha hb h)
  refine h₁.lt_of_ne ?_
  intro he
  have hx : rayProj z u x = 0 := by
    apply (ha.trans_eq he).antisymm
    have h := H.balance u
    rw [he,mul_zero] at h
    by_contra! k
    have hp := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
    linarith only [h,mul_lt_mul_of_neg_right H.weight_lt k,mul_le_mul_of_nonneg_left hb hp.le]
  have h : along z a u = 0 := by rw [along_commute,← rayProj_eq H.span.ab,he,mul_zero]
  have hh := coord_dot z a u x
  rw [h,← rayProj_eq (u:=u) H.left.ac,hx] at hh
  have ht : turn z a u = 0 :=
    (mul_eq_zero.mp (show turn z a u * turn z a x = 0 by linarith only [hh])).resolve_right
      (fun k => by have hi := H.left;simp [Spin,k] at hi)
  have hm := coords z a u
  rw [h,ht] at hm
  linarith only [hm,mul_pos (sq_pos_of_pos (dist_pos.mpr H.span.ab)) (sq_pos_of_pos (dist_pos.mpr hu))]

lemma focus (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b)
    (hu : z ≠ u) (hh : 0 ≤ along u a b) : MidRay e u a z b := by
  have h₁ := (spin_negative H.sign H.left (H.negative ha hb hu) ha).rot
  have h₂ := spin_neg.mp (spin_negative H.rev.sign H.rev.left (H.rev.negative hb ha hu) hb).rot
  have h₃ : 0 < e*turn u a b := by
    linarith only [spin_areas e u a z b,show 0 < e*turn u a z from h₁,show 0 < e*turn u z b from h₂,
      show 0 < e*turn z a b from H.span,congrArg (fun w => e*w) (turn_rev a z b)]
  exact ⟨H.sign,h₁,h₂,h₃,hh⟩

end MidRay
end

section
namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma weights_sq :
    (e*turn z a x*dist z b + e*turn z x b*dist z a)^2 ≤ 2*(e*turn z a b*dist z x)^2 := by
  have h₁ := spin_dot e z a a x b
  have h₂ := spin_dot e z b a x b
  have h₃ := spin_dot e z x a x b
  rw [along_last] at h₁
  rw [along_last,along_commute z b a] at h₂
  rw [along_last,along_commute z x a,along_commute z x b] at h₃
  have hp : 0 ≤ (e*turn z a x)*(e*turn z x b)*along z a b :=
    mul_nonneg (mul_nonneg (le_of_lt H.left) (le_of_lt H.right)) H.acute
  linarith only [congrArg (fun u => u*(e*turn z x b)) h₁,
    congrArg (fun u => u*(e*turn z a x)) h₂,congrArg (fun u => u*(e*turn z a b)) h₃,
    sq_nonneg (e*turn z a x*dist z b-e*turn z x b*dist z a),hp]

lemma weight_limit :
    2*(e*turn z a x*dist z b + e*turn z x b*dist z a) ≤ 3*(e*turn z a b*dist z x) := by
  have hu : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [H.weights_sq,sq_nonneg (e*turn z a b*dist z x)]

lemma offset (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t) (ht : 0 < t)
    (hu : z ≠ u) (hz : dist z u ≤ s) (hs : s < D)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) (hux : D ≤ dist u x) :
    2*D^2+t^2+dist z u^2 ≤ 3*s^2 := by
  have h₁ := ray_above ht ha hz hua
  have h₂ := ray_above ht hb hz hub
  have h₃ := ray_below ht H.left.ac hx (hz.trans hs.le) hux
  have ha' := le_of_mul_le_mul_left ((ray_below ht H.left.ac hx hz (hs.le.trans hux)).trans h₁)
    (by positivity : 0 < 2*t)
  have hb' := le_of_mul_le_mul_left ((ray_below ht H.left.ac hx hz (hs.le.trans hux)).trans h₂)
    (by positivity : 0 < 2*t)
  have hn : dist z u^2+t^2-s^2 ≤ 0 :=
    h₁.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (H.negative ha' hb' hu).le)
  have hp : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonpos_right H.weight_limit hn,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b))),
    mul_le_mul_of_nonneg_left h₃ hp.le,congrArg (fun v => t*v) (H.balance u)]

end MidRay
end

section
lemma MidRay.farther (H : MidRay e u a z b) :
    rayProj u b a < rayProj u b z := by
  have ha := dist_pos.mpr H.span.ab
  have hb := dist_pos.mpr H.span.ac
  have hz := dist_pos.mpr H.left.ac
  have h : rayProj u b b = dist u b := by
    unfold rayProj
    rw [along_last,sq,mul_div_cancel_right₀ _ hb.ne']
  have hl : rayProj u b z < rayProj u b b := by
    rw [h,rayProj,div_lt_iff₀ hz,along_commute,mul_comm (dist u b)]
    exact H.right.strict_along
  exact lt_of_not_ge fun k => H.rev.lower hl.le k (by rw [h];exact hb)

lemma MidRay.mixed (H : MidRay e z a x b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t) (ht : 0 < t)
    (hl : t < s) (hs : s < D) (hz : dist z u ≤ s) (hua : dist u a = D)
    (hub : dist u b = s) (hux : dist u x = D) (hab : dist a b ≤ t) :
    D*dist z u < s^2-t^2 := by
  have hd := (ht.trans hl).trans hs
  have hu : z ≠ u := by rintro rfl; linarith only [hx,hux,hl,hs]
  have hh := ray_below ht H.left.ac hx (hz.trans hs.le) hux.ge
  have h₁ := le_of_mul_le_mul_left (hh.trans (ray_above ht ha (hz.trans hs.le) hua.le))
    (by positivity : 0 < 2*t)
  have h₂ := le_of_mul_le_mul_left (hh.trans (ray_above ht hb (hz.trans hs.le) (hub.le.trans hs.le)))
    (by positivity : 0 < 2*t)
  have h : 0 ≤ along u a b := by
    have hk := along_eq u a b
    rw [hua,hub] at hk
    linarith only [hk,sq_cap hab,(sq_lt_sq₀ ht.le (ht.trans hl).le).mpr hl,sq_nonneg D]
  have hp := (H.focus h₁ h₂ hu h).farther
  rw [rayProj,rayProj,hua,dist_comm u z,div_lt_div_iff₀ hd (dist_pos.mpr hu)] at hp
  have hk := along_eq u b a
  have hk' := along_eq u b z
  rw [hua,hub,dist_comm b a] at hk
  rw [hub,dist_comm u z,dist_comm b z] at hk'
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hz.trans hs.le))
  linarith only [hp,congrArg (fun v => dist z u*v) hk,congrArg (fun v => D*v) hk',
    mul_le_mul_of_nonneg_left (sq_cap hab) (dist_nonneg (x:=z) (y:=u)),
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.le dist_nonneg).mpr hb) hd.le]

lemma MidRay.circle_spin (H : MidRay e z a x b) (hua : dist u a = D)
    (hux : dist u x = D) (hzu : dist z u < D) (hax : 0 ≤ along z a x) : Spin e u a x := by
  have hn := along_eq a x u
  rw [dist_comm a u,dist_comm x u,hua,hux] at hn
  have he := along_eq a u z
  rw [dist_comm a u,hua,dist_comm u z,dist_comm a z] at he
  have hk := along_eq a x z
  rw [dist_comm a z,dist_comm x z] at hk
  have hp : turn a x u * turn a x z > 0 := by
    have hg : along a x z < 2*along a u z := by
      linarith only [he,hk,hax,along_eq z a x,(sq_lt_sq₀ dist_nonneg (dist_nonneg.trans hzu.le)).mpr hzu]
    linarith only [coord_dot a x u z,congrArg (fun w => w*along a x z) hn,
      mul_lt_mul_of_pos_left hg (sq_pos_of_pos (dist_pos.mpr H.left.bc))]
  rw [Spin,turn_cycle u]
  exact pos_of_mul_pos_left (by rw [mul_mul_mul_comm,← sq,H.sign,one_mul];exact hp)
    (le_of_lt H.left.rot)
end

section

structure HighRay (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t where
  major : 3*D^2 ≤ 4*s^2
  wideD : D^2 ≤ 2*t^2
  mixed : ∀ ⦃a b z⦄, a ∈ X → b ∈ X → z ∈ X → dist a b = D → dist a z = s → dist b z ≤ t

lemma HighThird.rays (H : HighThird X D s t) (h : 3 ≤ components X D) :
    HighRay X D s t :=
  ⟨H,H.component_ratio h,(H.component_t h H.height).le,fun _ _ _ => Broad.mixed ⟨H.toThird,h⟩⟩

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma across_gap (hd : D-t ≤ r) : s^2-t^2 < D*r := by
  linarith only [mul_le_mul_of_nonneg_left G.height G.pos.le,
    mul_lt_mul_of_pos_right G.gap (sub_pos.mpr G.lt),
    mul_lt_mul_of_pos_right (G.lt.trans G.gap) (sub_pos.mpr G.lt),mul_le_mul_of_nonneg_left hd G.pos.le]

lemma middle_bound (H : MidRay e z a x b) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (hx : dist z x ≤ t) (hz : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) : False := by
  have hn : z ≠ u := by rintro rfl;linarith only [hx,hux,G.lt,G.gap]
  have hh := H.offset ha hb hx G.tpos hn hz G.gap hua hub hux.ge
  have hf : (2*s)^2 ≤ (D+t)^2 := (sq_le_sq₀ (by have := G.positive;positivity)
    (by have := G.pos;have := G.tpos;positivity)).mpr (by linarith only [G.height])
  linarith only [hh,hf,sq_nonneg (dist z u),sq_pos_of_pos (sub_pos.mpr (G.lt.trans G.gap)),
    (sq_lt_sq₀ G.tpos.le G.pos.le).mpr (G.lt.trans G.gap)]

end HighThird

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma shared (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hua : dist u a = D) (hub : dist u b = D) : dist a b ≤ t := by
  have hn := G.no_triangle hu ha hb hua hub
  apply G.cap_t ha hb
  apply (G.cap _ ha _ hb hn).lt_of_ne
  intro h
  have hk := G.mixed ha hu hb ((dist_comm _ _).trans hua) h
  exact (G.lt.trans G.gap).not_ge (hub.symm.trans_le hk)

lemma middle_partner (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hux : dist u x = D) :
    dist u a = D ∧ dist u b = D := by
  have hn : z ≠ u := by rintro rfl;linarith only [hzx,hux,G.lt,G.gap]
  have h₀ := H.support G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux.ge
    (G.bound _ hu _ ha) (G.bound _ hu _ hb)
  have hd := G.across_gap (show D-t ≤ dist z u by
    linarith only [hux,hzx,dist_triangle u z x,dist_comm z u])
  by_cases h : dist u a = D
  · refine ⟨h,?_⟩
    by_contra h'
    have k := G.next hu hb (G.cap _ hu _ hb h') h₀.2
    exact hd.asymm (H.mixed hza hzb hzx G.tpos G.lt G.gap hzu h k hux (G.mixed hu ha hb h k))
  have k := G.next hu ha (G.cap _ hu _ ha h) h₀.1
  by_cases h' : dist u b = D
  · exact (hd.asymm (H.rev.mixed hzb hza hzx G.tpos G.lt G.gap hzu h' k hux (G.mixed hu hb ha h' k))).elim
  exact (G.middle_bound H hza hzb hzx hzu hux k.le (G.cap _ hu _ hb h')).elim

end HighRay
end

section
def lastLayer (X : Finset Pt) (D s : ℝ) := rest X D \ innerEnds X D s

lemma last_rest : lastLayer X D s ⊆ rest X D := sdiff_subset
lemma last_X : lastLayer X D s ⊆ X := last_rest.trans rest_sub
lemma single_last : singleEnd X D s ⊆ lastLayer X D s :=
  sdiff_subset_sdiff rim_sub (Subset.refl _)
lemma unused_last : unused X D s ⊆ lastLayer X D s :=
  sdiff_subset_sdiff (Subset.refl _) inner_sub

lemma last_cases (hz : z ∈ lastLayer X D s) : z ∈ singleEnd X D s ∨ z ∈ unused X D s := by
  by_cases h : z ∈ rim X D s
  · exact .inl (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hz).2⟩)
  exact .inr (mem_sdiff.mpr ⟨last_rest hz,h⟩)

lemma outer_last (X : Finset Pt) (D s : ℝ) : X \ outer X D s = lastLayer X D s := by
  ext a; simp [lastLayer,rest,outer,and_assoc]

lemma last_card (X : Finset Pt) (D s : ℝ) :
    (lastLayer X D s).card + (outer X D s).card = X.card := by
  rw [← outer_last]
  exact card_sdiff_add_card_eq_card outer_X

lemma last_union (X : Finset Pt) (D s : ℝ) :
    lastLayer X D s = singleEnd X D s ∪ unused X D s :=
  Subset.antisymm (fun _ h => mem_union.mpr (last_cases h)) (union_subset single_last unused_last)

lemma last_parts (X : Finset Pt) (D s : ℝ) :
    (lastLayer X D s).card = (singleEnd X D s).card + (unused X D s).card := by
  rw [last_union,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (single_sub h)

namespace Third
variable (G : Third X D s t)
include G

lemma last_limit (hz : z ∈ lastLayer X D s) (hx : x ∈ rest X D) : dist z x ≤ t :=
  (last_cases hz).elim (fun h => G.single_le h hx) (fun h => G.unused_le h (rest_sub hx))

lemma last_diam (hz : z ∈ lastLayer X D s) (hx : x ∈ lastLayer X D s) : dist z x ≤ t :=
  G.last_limit hz (last_rest hx)

omit G in
lemma last_split (hr : 0 < r) :
    distMult X r = distMult (outer X D s) r + distMult (lastLayer X D s) r +
      betweenCount (lastLayer X D s) (outer X D s) r := by
  rw [split_mult (outer_X (D:=D) (s:=s)) hr,outer_last,between_comm]

lemma last_mult : distMult (lastLayer X D s) t ≤ (lastLayer X D s).card :=
  (mult_bound G.tpos (fun _ hx _ hy => G.last_diam hx hy)).trans (card_le_card active_sub)

lemma last_zero : distMult (lastLayer X D s) s = 0 := by
  have h : links (lastLayer X D s) (lastLayer X D s) s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact G.lt.not_ge (h.symm.trans_le (G.last_diam ha hb))
  have := links_twice (lastLayer X D s) G.positive
  rw [h,card_empty] at this
  omega

end Third
end

section
lemma Third.inner_focus (G : Third X D s t) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ innerEnds X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) :
    ∃ u ∈ innerEnds X D s, dist u x = s ∧ dist u a = s ∧ dist u b = s := by
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have hn : z ≠ u := by rintro rfl; exact (mem_sdiff.mp hz).2 hu
  have hua := G.rest_limit (inner_rest hu) ha
  have hub := G.rest_limit (inner_rest hu) hb
  have hux := (dist_comm u x).trans hxu
  have hh := H.support G.tpos hza hzb (G.last_limit hz (inner_rest hx)) hn
    (G.rest_limit (last_rest hz) (inner_X hu)) hux.ge hua hub
  exact ⟨u,hu,hux,G.next (inner_X hu) ha hua hh.1,G.next (inner_X hu) hb hub hh.2⟩

lemma Third.inner_three (G : Third X D s t) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ innerEnds X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  obtain ⟨u,hu,hux,hua,hub⟩ := G.inner_focus H ha hb hz hx hza.ge hzb.ge
  exact H.circle G.tpos hza hzb hzx (fun h => (mem_sdiff.mp hz).2 (h ▸ hu))
    (G.rest_limit (last_rest hz) (inner_X hu)) hux hua hub

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma no_middle (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X)
    (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨u,hu,hxu⟩ := active_support h
    have hn : z ≠ u := by rintro rfl;exact (mem_sdiff.mp (last_rest hz)).2 hu
    have hux := (dist_comm u x).trans hxu
    have hzu := G.rest_limit (last_rest hz) (active_sub hu)
    have hh := G.middle_partner H ha hb (active_sub hu) hza.ge hzb.ge hzx.le hzu hux
    exact H.circle G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux hh.1 hh.2
  exact G.inner_three H ha hb hz h hza hzx hzb

lemma outer_t (hz : z ∈ lastLayer X D s) : (shell (outer X D s) z t).card ≤ 2 := by
  apply rays_two G.tpos (fun _ h => (mem_shell.mp h).2)
    (fun _ h _ k => (sq_cap (G.bound _ (outer_X (shell_sub h)) _ (outer_X (shell_sub k)))).trans G.wideD)
  intro a ha x hx b hb e H
  exact G.no_middle H (outer_X (shell_sub ha)) (outer_X (shell_sub hb)) hz (shell_sub hx)
    (mem_shell.mp ha).2 (mem_shell.mp hx).2 (mem_shell.mp hb).2

end HighRay
end

section
lemma spin_positive (he : e^2=1) (h : Spin e z a x) (hh : 0 ≤ along z a x)
    (hp : 0 < rayProj z u x) (ha : rayProj z u a ≤ rayProj z u x) :
    Spin e z a u := by
  have hl : 0 < dist z a * rayProj z u x := mul_pos (dist_pos.mpr h.ab) hp
  have hk : along z a u ≤ dist z a * rayProj z u x := by
    rw [along_commute,← rayProj_eq h.ab]
    exact mul_le_mul_of_nonneg_left ha dist_nonneg
  have ht : 0 < turn z a u * turn z a x := by
    have hd := coord_dot z a u x
    rw [← rayProj_eq (u:=u) h.ac] at hd
    linarith only [hd,mul_le_mul_of_nonneg_right hk hh,mul_lt_mul_of_pos_left h.strict_along hl]
  exact pos_of_mul_pos_left (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact ht) (le_of_lt h)

namespace MidRay
variable (H : MidRay e z a x b)
include H

lemma small_angle : 0 < along z a x := by
  have h := spin_dot e z a a x b
  rw [along_last] at h
  have hh : 0 < e*turn z a b*along z a x :=
    h ▸ add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt H.left) H.acute)
      (mul_pos H.right (sq_pos_of_pos (dist_pos.mpr H.span.ab)))
  exact pos_of_mul_pos_right hh (le_of_lt H.span)

lemma positive_peak (ha : rayProj z u a ≤ rayProj z u x) (hb : rayProj z u b ≤ rayProj z u x)
    (hu : z ≠ u) : 0 < rayProj z u x := by
  have hp := mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)
  have hq := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
  by_contra! h
  have he : rayProj z u x = 0 := by
    refine h.eq_or_lt.resolve_right fun h => ?_
    linarith only [H.balance u,mul_le_mul_of_nonneg_left ha hp.le,
      mul_le_mul_of_nonneg_left hb hq.le,mul_lt_mul_of_neg_right H.weights h]
  have h₁ : rayProj z u a = 0 := by
    refine (ha.trans_eq he).eq_or_lt.resolve_right fun h => ?_
    linarith only [H.balance u,mul_nonpos_of_nonneg_of_nonpos hq.le (hb.trans_eq he),
      mul_neg_of_pos_of_neg hp h,congrArg (fun v => e*turn z a b*dist z x*v) he]
  have h₂ : rayProj z u b = 0 := by
    refine (hb.trans_eq he).eq_or_lt.resolve_right fun h => ?_
    linarith only [H.balance u,mul_nonpos_of_nonneg_of_nonpos hp.le (ha.trans_eq he),
      mul_neg_of_pos_of_neg hq h,congrArg (fun v => e*turn z a b*dist z x*v) he]
  exact (H.negative (he.trans h₁.symm).le (he.trans h₂.symm).le hu).ne h₁

lemma peak (ha : rayProj z u a ≤ rayProj z u x) (hb : rayProj z u b ≤ rayProj z u x)
    (hu : z ≠ u) : MidRay e z a u b := by
  have hp := H.positive_peak ha hb hu
  exact ⟨H.sign,spin_positive H.sign H.left H.small_angle.le hp ha,
    spin_neg.mp (spin_positive H.rev.sign H.rev.left H.rev.small_angle.le hp hb),H.span,H.acute⟩

end MidRay
end

section
lemma MidRay.peak_bound (H : MidRay e z a u b)
    (ha : rayProj z u a ≤ r) (hb : rayProj z u b ≤ r) (hr : 0 ≤ r) :
    2*dist z u ≤ 3*r := by
  have h := H.balance u
  have hp := dist_pos.mpr H.left.ac
  rw [show rayProj z u u = dist z u by
    rw [rayProj,along_last,sq,mul_div_cancel_right₀ _ hp.ne']] at h
  apply le_of_mul_le_mul_left _ (show 0 < e*turn z a b*dist z u from mul_pos H.span hp)
  linarith only [h,mul_le_mul_of_nonneg_right H.weight_limit hr,
    mul_le_mul_of_nonneg_left ha (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b)))]

lemma MidRay.barrier (H : MidRay e z a x b)
    (ht : 0 < t) (ha : dist z a ≤ t) (hb : dist z b ≤ t) (hx : t ≤ dist z x)
    (hu : z ≠ u) (hd : dist z u ≤ r) (h₀ : 3*dist z u < 4*t) (hr : t ≤ r)
    (hua : r ≤ dist u a) (hub : r ≤ dist u b) : r < dist u x := by
  by_contra! hn
  have h₁ := ray_below ht H.span.ab ha hd hua
  have h₂ := ray_below ht H.span.ac hb hd hub
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (h₁.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (h₂.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  have h := hp.peak_bound (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₁]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₂])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr hu)]

lemma HighRay.four_t (H : HighRay X D s t) : 3*s < 4*t := by
  have hf : 6*D < 7*s := by nlinarith only [H.major,H.pos,H.positive]
  linarith only [H.height,hf,H.pos]
end

section
lemma outer_disjoint_last (ha : a ∈ outer X D s) (hb : a ∈ lastLayer X D s) : False := by
  rw [← outer_last] at hb
  exact (mem_sdiff.mp hb).2 ha

lemma outer_ne_last (ha : a ∈ outer X D s) (hb : b ∈ lastLayer X D s) : a ≠ b :=
  fun h => outer_disjoint_last (h ▸ ha) hb

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma acute (ha : a ∈ X) (hb : b ∈ X) (hza : t ≤ dist z a) (hzb : t ≤ dist z b) :
    0 ≤ along z a b :=
  ray_acute hza hzb ((sq_cap (G.bound _ ha _ hb)).trans G.wideD) G.tpos

lemma two_dirs (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hn : a ≠ b) : turn z a b ≠ 0 :=
  cone_ne hza hzb hn ((sq_lt_sq₀ dist_nonneg (by have := G.tpos; positivity)).mp (by
    linarith only [sq_cap (G.bound _ ha _ hb),G.wideD,sq_pos_of_pos G.tpos]))

lemma bracket (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    ∃ e, MidRay e z a x b := by
  have aa := outer_X ha
  have bb := outer_X hb
  have xx := last_X hx
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs aa xx hza hzx (outer_ne_last ha hx))
    (G.two_dirs aa bb hza hzb hn) (G.two_dirs xx bb hzx hzb (outer_ne_last hb hx).symm)
    (G.acute aa xx hza.ge hzx.ge) (G.acute aa bb hza.ge hzb.ge) (G.acute xx bb hzx.ge hzb.ge)
  · exact ⟨e,H⟩
  · exact (G.no_middle H xx aa hz hb hzx hzb hza).elim
  exact (G.no_middle H bb xx hz ha hzb hza hzx).elim

lemma between_ne (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hne : z ≠ y) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_diam hz hy
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge hne hl (by linarith only [hl,G.tpos])
    le_rfl hya hyb).not_ge (G.last_diam hy hx)

end HighRay

structure ThirdMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends HighRay X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1
  extra : ∃ x ∈ lastLayer X D s, dist z x = t
end

section
namespace HighRay
variable (G : HighRay X D s t)
include G

lemma clear_s (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.rest_limit (last_rest hz) (outer_X hu)
  have hu' := G.rest_limit (last_rest hx) (outer_X hu)
  rw [dist_comm] at hu'
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last hu hz).symm hl
    (by linarith only [hl,G.four_t]) G.lt.le hua hub).not_ge hu'

lemma clear_t (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) (hub : t ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_limit hz (inner_rest hu)
  have hu' := G.last_limit hx (inner_rest hu)
  rw [dist_comm] at hu'
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last (inner_outer hu) hz).symm hl
    (by linarith only [hl,G.tpos]) le_rfl hua hub).not_ge hu'

lemma outer_focus (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) :
    ∃ u ∈ outer X D s, s ≤ dist u a ∧ s ≤ dist u b := by
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    obtain ⟨hua,hub⟩ := G.middle_partner H ha hb (active_sub hu) hza hzb hzx
      (G.rest_limit (last_rest hz) (active_sub hu)) ((dist_comm _ _).trans hxu)
    exact ⟨u,pin_outer hu,G.gap.le.trans_eq hua.symm,G.gap.le.trans_eq hub.symm⟩
  obtain ⟨u,hu,_,hua,hub⟩ := G.inner_focus H ha hb hz hr hza hzb
  exact ⟨u,inner_outer hu,hua.ge,hub.ge⟩

end HighRay

lemma Top.base_s (T : Top X D s) (B : Base (outer X D s) a b) : s ≤ dist a b := by
  rcases mem_union.mp B.left with ha|ha
  · exact T.gap.le.trans_eq (T.outer_D ha B).symm
  exact (T.inner_mate ha B).2.ge

namespace ThirdMark
variable (H : ThirdMark X D s t e z a b)
include H

lemma rev : ThirdMark X D s t (-e) z b a :=
  ⟨H.toHighRay,H.hz,H.hb,H.ha,H.zb,H.za,H.face.rev,sign_neg H.sign,H.extra⟩

lemma clean (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact H.clear_s (unused_last H.hz) H.ha H.hb hx H.face.bc H.za H.zb h hu hua hub

lemma step : Step (outer X D s) e a b := by
  refine ⟨H.outer_held,H.sign,H.ha,H.hb,H.face.bc,?_⟩
  intro x hx hax hbx
  apply (H.outer_held.spin_or H.sign H.ha H.hb hx H.face.bc hax hbx).resolve_right
  intro h
  have hl := H.unused_le H.hz (outer_X hx)
  have F : DiskCap z t e a b x := ⟨H.tpos,H.za,H.zb,hl,H.face,h⟩
  have G : MidRay e z a x b := ⟨H.sign,F.left,F.right,H.face,
    H.acute (outer_X H.ha) (outer_X H.hb) H.za.ge H.zb.ge⟩
  obtain ⟨u,hu,hua,hub⟩ := H.outer_focus G (outer_X H.ha) (outer_X H.hb) (unused_last H.hz)
    hx H.za.ge H.zb.ge hl
  exact H.clean hu hua hub

lemma jump : ∃ p q, Jump (outer X D s) e a b p q := by
  rcases H.outer_paired.shared H.step with ⟨p,A,B⟩|h
  · exact (H.clean A.right (H.base_s A.toBase.flip) (H.base_s B.toBase.flip)).elim
  exact h

lemma short (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) : dist u b < t := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact lt_of_not_ge fun h' =>
    H.clear_t (unused_last H.hz) H.ha H.hb hx H.face.bc H.za H.zb h hu hua h'

lemma unique (hy : y ∈ lastLayer X D s) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    z = y := by
  obtain ⟨x,hx,h⟩ := H.extra
  by_contra hn
  exact H.between_ne (unused_last H.hz) H.ha H.hb hx H.face.bc H.za H.zb h hy hn hya hyb

end ThirdMark
end

section
lemma signed_trans (h : Spin e a b c) (k : Spin e a c d) (hb : 0 < along a u b)
    (hc : 0 < along a u c) (hd : 0 < along a u d) : Spin e a b d :=
  pos_of_mul_pos_left ((spin_dot e a u b c d) ▸ add_pos (mul_pos h hd) (mul_pos k hb)) hc.le

namespace Top
variable (T : Top X D s)
include T

lemma outer_support (ha : a ∈ outer X D s) :
    ∃ u ∈ outer X D s, a ≠ u ∧ ∀ z ∈ X, dist z u ≤ dist a u := by
  rcases mem_union.mp ha with hv|hr
  · obtain ⟨u,hu,h⟩ := active_support hv
    exact ⟨u,pin_outer hu,ne_of_length h T.pos,fun z hz => (T.bound z hz u (active_sub hu)).trans_eq h.symm⟩
  obtain ⟨u,hu,h⟩ := active_support hr
  exact ⟨u,inner_outer hu,ne_of_length h T.positive,fun z hz =>
    (dist_comm _ _).trans_le ((T.rest_limit (inner_rest hu) hz).trans_eq h.symm)⟩

lemma outer_trans (ha : a ∈ outer X D s) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : Spin e a b c) (k : Spin e a c d) : Spin e a b d := by
  obtain ⟨u,_,_,hu⟩ := T.outer_support ha
  exact signed_trans h k
    (strict_along ((dist_comm _ _).trans_le (hu _ hb)) h.ab)
    (strict_along ((dist_comm _ _).trans_le (hu _ hc)) h.ac)
    (strict_along ((dist_comm _ _).trans_le (hu _ hd)) k.ac)

lemma arc_split (ha : a ∈ outer X D s) (hb : b ∈ outer X D s) (hz : z ∈ X) (hx : x ∈ X)
    (h : Spin e z a b) (k : Spin e a x b) : Spin e z a x ∧ Spin e z x b := by
  exact ⟨(T.outer_trans ha hx (outer_X hb) hz k h.rot).rot.rot,
    (T.outer_trans hb hz (outer_X ha) hx h.rot.rot k.rot.rot).rot⟩

lemma insert_supported (hz : z ∈ lastLayer X D s) (_ha : a ∈ X) (hza : dist z a = s) :
    Held (insert z ((outer X D s).filter fun x => dist x a ≤ s)) := by
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · refine ⟨a,fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl|h
    · exact le_rfl
    exact (mem_filter.mp h).2.trans_eq hza.symm
  obtain ⟨v,_,_,hv⟩ := T.outer_support (mem_filter.mp hu).1
  refine ⟨v,fun x hx => hv _ ?_⟩
  rcases mem_insert.mp hx with rfl|h
  · exact last_X hz
  exact outer_X (mem_filter.mp h).1

lemma outer_insert (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hza : dist z a = s)
    (hb : b ∈ outer X D s) (hab : dist a b ≤ s) (hn : a ≠ b) : turn z a b ≠ 0 := by
  have h₀ := T.positive
  have va := pin_outer (D:=D) (s:=s) (show a ∈ active X D from by
    by_contra h
    exact (mem_sdiff.mp hz).2 (mem_pin (last_rest hz) (mem_sdiff.mpr ⟨ha,h⟩) hza))
  have H := T.insert_supported hz ha hza
  exact H.general (mem_insert_self _ _) (mem_insert_of_mem (mem_filter.mpr
    ⟨va,by rw [dist_self];exact h₀.le⟩)) (mem_insert_of_mem (mem_filter.mpr
    ⟨hb,(dist_comm _ _).trans_le hab⟩)) (ne_of_length hza h₀) (outer_ne_last hb hz).symm hn

end Top
end

section
lemma last_pin (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hza : dist z a = s) :
    a ∈ active X D := by
  by_contra h
  exact (mem_sdiff.mp hz).2 (mem_pin (last_rest hz) (mem_sdiff.mpr ⟨ha,h⟩) hza)

lemma Third.rim_short (G : Third X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ innerEnds X D s) (hza : dist z a = s) (hab : dist a b ≤ s)
    (H : MidRay e z a x b) (hzb : t ≤ dist z b) : False := by
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have F := G.insert_supported hz (outer_X ha) hza
  have hz' : z ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) := mem_insert_self _ _
  have ha' : a ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨ha,by rw [dist_self];exact G.positive.le⟩)
  have hb' : b ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨hb,(dist_comm _ _).trans_le hab⟩)
  have hx' : x ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨inner_outer hx,G.rest_limit (inner_rest hx) (outer_X ha)⟩)
  have hu' : u ∈ insert z ((outer X D s).filter fun x => dist x a ≤ s) :=
    mem_insert_of_mem (mem_filter.mpr ⟨inner_outer hu,G.rest_limit (inner_rest hu) (outer_X ha)⟩)
  have hzx := G.last_limit hz (inner_rest hx)
  rcases F.spin_or H.sign hz' hx' hu' H.left.ac (outer_ne_last (inner_outer hu) hz).symm
      (ne_of_length hxu G.positive) with h|h
  · have hh := F.monge_dir hz' ha' hx' hu' H.left h
    rw [dist_comm a u] at hh
    linarith only [hh,hza,hxu,hzx,G.rest_limit (inner_rest hu) (outer_X ha),G.lt]
  have hh := F.monge_dir hz' hb' hx' hu' H.right.rev h.rev
  rw [dist_comm b u] at hh
  linarith only [hh,hxu,hzx,hzb,G.rest_limit (inner_rest hu) (outer_X hb)]

lemma HighThird.not_turned (G : HighThird X D s t) (_hz : z ∈ lastLayer X D s) (_ha : a ∈ X)
    (_hb : b ∈ X) (hab : dist a b = D) (hza : dist z a = s) (hzb : dist z b = t) :
    turn z a b ≠ 0 := by
  intro h
  have hh := coords z a b
  have hl := along_eq z a b
  rw [hza,hzb,h] at hh
  rw [hza,hzb,hab] at hl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along z a b^2 = (s*t)^2 by
    rw [mul_pow];linarith only [hh]) with h|h
  · have hd : s-t < D := by linarith only [G.tpos,G.gap]
    linarith only [hl,h,(sq_lt_sq₀ (sub_nonneg.mpr G.lt.le) G.pos.le).mpr hd]
  have ht : D < s+t := by
    linarith only [G.high,G.height,G.pos]
  linarith only [hl,h,(sq_lt_sq₀ G.pos.le (G.pos.le.trans ht.le)).mpr ht]
end

section
structure HighField (X : Finset Pt) (D s t : ℝ) : Prop extends HighRay X D s t where
  space : ∀ ⦃a b e⦄, Base (active X D) a b → e^2=1 →
    ∀ y, ∃ x ∈ active X D, Spin e a x b ∧ x ≠ y

lemma HighThird.field (G : HighThird X D s t) (h : 3 ≤ components X D) :
    HighField X D s t := by
  refine ⟨G.rays h,?_⟩
  intro a b e B he y
  obtain ⟨x,_,S,h,_,hy⟩ := G.far_strip h B y he
  exact ⟨x,S.left,h,fun h => hy (.inl h.symm)⟩

namespace HighField
variable (G : HighField X D s t)
include G

lemma spare (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b) (hza : dist z a = s)
    (he : e^2=1) : ∃ x ∈ active X D, Spin e a x b ∧ dist z x ≤ t := by
  obtain ⟨u,hu,h₁,_⟩ := G.space B he a
  by_cases h : dist z u ≤ t
  · exact ⟨u,hu,h₁,h⟩
  have hzu := G.next (last_X hz) (active_sub hu) (G.rest_limit (last_rest hz) (active_sub hu))
    (lt_of_not_ge h)
  obtain ⟨x,hx,h₂,hn⟩ := G.space B he u
  refine ⟨x,hx,h₂,?_⟩
  by_contra! h'
  have hzx := G.next (last_X hz) (active_sub hx) (G.rest_limit (last_rest hz) (active_sub hx)) h'
  have hh : ({a,x,u} : Finset Pt) ⊆ shell (active X D) z s := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_shell.mpr ⟨B.left,hza⟩,mem_shell.mpr ⟨hx,hzx⟩,mem_shell.mpr ⟨hu,hzu⟩⟩
  have hi := (card_le_card hh).trans (G.rest_two (last_rest hz))
  simp [hn,h₁.ab,h₂.ab] at hi

lemma s_other (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b) (hza : dist z a = s) :
    dist z b < t := by
  have hb := G.mixed (active_sub B.left) (active_sub B.right) (last_X hz) (G.base_pin B)
    ((dist_comm _ _).trans hza)
  rw [dist_comm] at hb
  refine hb.lt_of_ne fun h => ?_
  obtain ⟨e,he,h₁⟩ := dir_of_ne
    (G.not_turned hz (active_sub B.left) (active_sub B.right) (G.base_pin B) hza h)
  obtain ⟨x,hx,h₂,hx'⟩ := G.spare hz B hza he
  obtain ⟨h₃,h₄⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) (active_sub hx) h₁ h₂
  have F : MidRay e z a x b := ⟨he,h₃,h₄,h₁,
    G.acute (active_sub B.left) (active_sub B.right) (G.lt.le.trans_eq hza.symm) h.ge⟩
  obtain ⟨u,hu,hxu⟩ := active_support hx
  obtain ⟨hua,hub⟩ := G.middle_partner F (active_sub B.left) (active_sub B.right) (active_sub hu)
    (G.lt.le.trans_eq hza.symm) h.ge hx' (G.rest_limit (last_rest hz) (active_sub hu))
    ((dist_comm _ _).trans hxu)
  exact G.no_triangle (active_sub hu) (active_sub B.left) (active_sub B.right) hua hub (G.base_pin B)

end HighField
end

section

structure Reach (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends HighField X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  hb : b ∈ outer X D s
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1

lemma HighField.reach (G : HighField X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) :
    ∃ e, Reach X D s t e z a b := by
  have h : dist a b ≤ s := by
    apply G.cap _ ha _ (outer_X hb)
    intro hd
    exact (G.s_other hz (G.pin_base ha (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne (G.outer_insert hz ha hza hb h hn)
  exact ⟨e,G,hz,last_pin hz ha hza,hb,hza,hzb,h,he⟩

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma ha : a ∈ outer X D s := pin_outer F.va
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz

lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.s_other F.hz (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma middle (hx : x ∈ outer X D s) (h : Spin e a x b) : MidRay e z a x b := by
  obtain ⟨h₁,h₂⟩ := F.arc_split F.ha F.hb F.xz (outer_X hx) F.face h
  exact ⟨F.sign,h₁,h₂,F.face,F.acute F.xa F.xb (F.lt.le.trans_eq F.za.symm) F.zb.ge⟩

lemma sweep (hx : x ∈ outer X D s) (h : Spin e a x b) (hxs : dist z x ≠ s) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u x ∧ Base (active X D) u b := by
  have H := F.middle hx h
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    have hux := (dist_comm _ _).trans hxu
    have ht := F.cap_t F.xz (outer_X hx)
      ((F.rest_limit (last_rest F.hz) (outer_X hx)).lt_of_ne hxs)
    obtain ⟨hua,hub⟩ := F.middle_partner H F.xa F.xb (active_sub hu)
      (F.lt.le.trans_eq F.za.symm) F.zb.ge ht (F.rest_limit (last_rest F.hz) (active_sub hu)) hux
    exact ⟨u,F.pin_base (active_sub hu) F.xa hua,F.pin_base (active_sub hu) (outer_X hx) hux,
      F.pin_base (active_sub hu) F.xb hub⟩
  exact (F.rim_short F.hz F.ha F.hb hr F.za F.ab H F.zb.ge).elim

lemma step_or_fan (hn : ∀ x ∈ outer X D s, Spin e a x b → dist z x ≠ s) :
    Step (outer X D s) e a b ∨ ∃ u, Base (active X D) u a ∧ Base (active X D) u b := by
  by_cases k : ∃ x ∈ outer X D s, Spin e a x b
  · obtain ⟨x,hx,h⟩ := k
    obtain ⟨u,A,_,B⟩ := F.sweep hx h (hn x hx h)
    exact .inr ⟨u,A,B⟩
  exact .inl ⟨F.outer_held,F.sign,F.ha,F.hb,F.face.bc,fun x hx hax hbx =>
    (F.outer_held.spin_or F.sign F.ha F.hb hx F.face.bc hax hbx).resolve_right
      (fun h => k ⟨x,hx,h⟩)⟩

lemma choice (hn : ∀ x ∈ outer X D s, Spin e a x b → dist z x ≠ s) :
    (∃ p q, Jump (outer X D s) e a b p q) ∨
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b := by
  rcases F.step_or_fan hn with L|h
  · rcases F.outer_paired.shared L with ⟨u,A,B⟩|k
    · have U := (F.base_outer F.va).mp A.toBase
      exact .inr ⟨u,U.flip,(F.base_outer U.right).mp B.toBase.flip⟩
    exact .inl k
  exact .inr h

end Reach
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma s_cast (hza : dist z a = s) (hua : dist u a = D)  :
    2*t*rayProj z u a ≤ dist z u^2 + t^2 - s^2 := by
  have hn : z ≠ a := dist_pos.mp (G.positive.trans_eq hza.symm)
  have h₀ : D-s ≤ dist z u := by
    linarith only [dist_triangle u z a,dist_comm z u,hza,hua]
  have h₁ := (sq_le_sq₀ (sub_pos.mpr G.gap).le dist_nonneg).mpr h₀
  have h₃ := rayProj_eq (u:=u) hn
  have h₄ := along_eq z u a
  rw [hza] at h₃
  rw [hza,hua] at h₄
  have ht := G.tpos
  have hs := G.positive
  have hD := G.pos
  apply le_of_mul_le_mul_left _ (show 0 < s by positivity)
  linarith only [congrArg (fun v => t*v) h₃,congrArg (fun v => t*v) h₄,
    mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr G.lt).le,
    mul_nonneg (show 0 ≤ s*(D+t) by positivity) (show 0 ≤ t+D-2*s by linarith only [G.height])]

lemma s_proj (hza : dist z a = s) (hua : dist u a = D) (hzb : t ≤ dist z b)
    (hub : dist u b ≤ s) (hzu : dist z u ≤ s) :
    rayProj z u a ≤ rayProj z u b :=
  le_of_mul_le_mul_left ((G.s_cast hza hua).trans (ray_above G.tpos hzb hzu hub))
    (mul_pos zero_lt_two G.tpos)

lemma s_center (H : MidRay e z b a c) (hu : u ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hua : dist u a = D) (hzb : t ≤ dist z b) (hzc : t ≤ dist z c)
    (hub : dist u b ≤ s) (huc : dist u c ≤ s) (hzu : dist z u ≤ s) :
    dist u b = s ∧ dist z b < s := by
  have hn : z ≠ u := by rintro rfl;exact G.gap.ne (hza.symm.trans hua)
  have h := H.negative (G.s_proj hza hua hzb hub hzu) (G.s_proj hza hua hzc huc hzu) hn
  have k : dist z b < dist u b := lt_of_not_ge fun h' => h.asymm (ray_pos hn h')
  exact ⟨G.next hu hb hub (hzb.trans_lt k),k.trans_le hub⟩

end HighThird
end

section
lemma MidRay.no_peak (H : MidRay e z a u b) (ht : 0 < t) (h₀ : 3*dist z u < 4*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2) : False := by
  have h := H.peak_bound (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [ha]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hb])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr H.left.ac)]

lemma MidRay.force (H : MidRay e z a x b) (ht : 0 < t) (h₀ : 3*dist z u < 4*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2 + t^2 - r^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2 + t^2 - r^2)
    (hx : t ≤ dist z x) (hu : z ≠ u) (hd : dist z u ≤ r) (hr : t ≤ r) :
    r < dist u x := by
  by_contra! hn
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (ha.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (hb.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  exact hp.no_peak ht h₀ (by linarith only [ha,hf]) (by linarith only [hb,hf])

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma locked (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : t ≤ dist y b) : z = y := by
  by_contra hn
  have hl := F.last_diam F.hz hy
  have h₁ := ray_below F.positive F.face.ab F.za.le (hl.trans F.lt.le) hya.ge
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hyb
  have hk : 2*t*rayProj z y a ≤ dist z y^2 + t^2 - t^2 := by
    by_cases h : rayProj z y a ≤ 0
    · linarith only [mul_nonpos_of_nonneg_of_nonpos F.tpos.le h,sq_nonneg (dist z y)]
    linarith only [h₁,mul_le_mul_of_nonneg_right F.lt.le (le_of_not_ge h)]
  exact (H.force F.tpos (by linarith only [hl,F.tpos]) hk h₂ hzx.ge hn hl le_rfl).not_ge
    (F.last_diam hy hx)

lemma escape (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) : dist u b < s := by
  have hl := F.rest_limit (last_rest F.hz) (active_sub B.left)
  by_contra! h
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl h
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  have he := H.force F.tpos (by linarith only [hl,F.four_t]) h₁ h₂ hzx.ge hn hl F.lt.le
  rw [dist_comm] at he
  exact he.not_ge (F.rest_limit (last_rest hx) (active_sub B.left))

lemma inner_s (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) : dist u x = s := by
  have hl := (F.s_other F.hz B.flip F.za).le
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hub
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  refine F.next (active_sub B.left) (last_X hx) ((dist_comm _ _).trans_le
    (F.rest_limit (last_rest hx) (active_sub B.left))) (H.force F.tpos
    (by linarith only [hl,F.tpos]) ?_ h₂ hzx.ge hn hl le_rfl)
  linarith only [h₁,(sq_le_sq₀ F.tpos.le F.positive.le).mpr F.lt.le]

end Reach
end

section
lemma HighThird.collapse (G : HighThird X D s t) (hza : dist z a = s)
    (hzx : dist z x = t) (hua : dist u a = D) (hux : dist u x ≤ s)
    (h : turn z a x = 0) (ha : 0 ≤ along z a x) :
    dist z u = D-s ∧ D+t = 2*s := by
  have hs := G.positive
  have ht := G.tpos
  have hd := G.pos
  have he := coords z a x
  rw [h,hza,hzx] at he
  have hk : along z a x = s*t := (sq_eq_sq₀ ha (by positivity)).mp (by
    rw [mul_pow];linarith only [he])
  have hp := coord_dot z a x u
  rw [hk,h,hza] at hp
  have hp' : t*along z a u = s*along z x u :=
    mul_left_cancel₀ hs.ne' (by linarith only [hp] : s*(t*along z a u)=s*(s*along z x u))
  have h₁ := along_eq z a u
  have h₂ := along_eq z x u
  rw [hza,dist_comm a u,hua] at h₁
  rw [hzx,dist_comm x u] at h₂
  have hl : D-s ≤ dist z u := by linarith only [dist_triangle u z a,dist_comm z u,hza,hua]
  have hh : 0 ≤ D+t-2*s := by linarith only [G.height]
  have h₀ : (s-t)*(dist z u^2-(D-s)^2)+s*(D+t)*(D+t-2*s) ≤ 0 := by
    linarith only [hp',congrArg (fun v => t*v) h₁,congrArg (fun v => s*v) h₂,
      mul_le_mul_of_nonneg_left (sq_cap hux) hs.le]
  have hn := sub_nonneg.mpr ((sq_le_sq₀ (sub_pos.mpr G.gap).le dist_nonneg).mpr hl)
  have hf := sub_pos.mpr G.lt
  have hg : 0 < s*(D+t) := by positivity
  constructor
  · apply le_antisymm _ hl
    by_contra! h'
    have hk := sub_pos.mpr ((sq_lt_sq₀ (sub_pos.mpr G.gap).le dist_nonneg).mpr h')
    exact h₀.not_gt (add_pos_of_pos_of_nonneg (mul_pos hf hk) (mul_nonneg hg.le hh))
  by_contra h'
  exact h₀.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg hf.le hn)
    (mul_pos hg (lt_of_le_of_ne hh (Ne.symm (sub_ne_zero.mpr h')))))

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma side (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : turn z a x ≠ 0 := by
  intro h
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have hua := (dist_comm _ _).trans hau
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub hu))
  obtain ⟨hd,he⟩ := F.collapse F.za hzx hua hux h
    (F.acute F.xa (last_X hx) (F.lt.le.trans_eq F.za.symm) hzx.ge)
  have h₁ := along_eq z a u
  rw [F.za,hd,hau] at h₁
  have h₂ : along z a u = -s*(D-s) := by linarith only [h₁]
  have h₃ := coords z a u
  rw [F.za,hd,h₂] at h₃
  have h₄ : turn z a u = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h₃]
  have h₅ := coord_dot z a u b
  rw [h₂,h₄,F.za] at h₅
  have hp : along z u b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos F.positive)
    rw [← h₅,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr F.positive.le) (sub_pos.mpr F.gap).le)
      (F.acute F.xa F.xb (F.lt.le.trans_eq F.za.symm) F.zb.ge)
  have hq : t < dist u b := by
    apply (sq_lt_sq₀ F.tpos.le dist_nonneg).mp
    have hr := along_eq z u b
    rw [F.zb,hd] at hr
    linarith only [hr,hp,sq_pos_of_pos (sub_pos.mpr F.gap)]
  have hb : turn u b z ≠ 0 := by
    intro h'
    have hi := coord_cross z a u b
    rw [h₂,h₄,turn_cycle z u b,h'] at hi
    have hf : turn z a b = 0 := (mul_eq_zero.mp
      (show -s*(D-s)*turn z a b = 0 by linarith only [hi])).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr F.positive.ne') (sub_pos.mpr F.gap).ne')
    have := F.face
    simp [Spin,hf] at this
  have hn : dist u b < s := by
    linarith only [strict_triangle hb,hd,he,F.zb,dist_comm z u]
  exact hq.not_ge (F.cap_t (active_sub hu) F.xb hn)

end Reach
end

section
lemma spin_cases (he : e^2=1) (h : turn z a b ≠ 0) : Spin e z a b ∨ Spin e z b a := by
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) h).lt_or_gt with k|k
  · exact Or.inr (by rwa [Spin,turn_swap,mul_neg,neg_pos])
  exact Or.inl k

lemma Spin.sign_eq (h : Spin e z a b) (k : Spin f z a b) (he : e^2=1) (hf : f^2=1) :
    e = f := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hf.symm) with g|g
  · exact g
  subst e
  exact (k.skew (spin_neg.mp h)).elim

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma partner (B : Base (active X D) a u) : Spin e a b u := by
  have hn : b ≠ u := by rintro rfl;exact F.gap.not_ge ((F.base_pin B).symm.trans_le F.ab)
  refine (F.outer_held.spin_or F.sign F.ha F.hb (pin_outer B.right) F.face.bc B.ne hn).resolve_right ?_
  intro h
  obtain ⟨v,A,H,_⟩ := F.sweep (pin_outer B.right) h ((F.s_other F.hz B F.za).trans F.lt).ne
  exact F.no_triangle (active_sub A.left) F.xa (active_sub B.right)
    (F.base_pin A) (F.base_pin H) (F.base_pin B)

lemma unique (H : Reach X D s t f y a b) : z = y := by
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have B := F.pin_base F.xa (active_sub hu) hau
  have he := (F.partner B).sign_eq (H.partner B) F.sign H.sign
  subst f
  refine eq_of_radii_on_side F.face.bc
    (by rw [dist_comm a z,dist_comm a y,F.za,H.za])
    (by rw [dist_comm b z,dist_comm b y,F.zb,H.zb]) ?_
  have hp := mul_pos F.face.rot H.face.rot
  rw [mul_mul_mul_comm,← sq,F.sign,one_mul] at hp
  exact hp.le

lemma za' : t ≤ dist z a := F.lt.le.trans_eq F.za.symm

lemma inside (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z x b := by
  refine (spin_cases F.sign (F.two_dirs (last_X hx) F.xb hzx F.zb
    (outer_ne_last F.hb hx).symm)).resolve_right ?_
  intro h
  have H := MidRay.of F.sign F.face h (F.acute F.xa F.xb F.za' F.zb.ge)
    (F.acute F.xa (last_X hx) F.za' hzx.ge)
  rcases mem_union.mp F.hb with hv|hr
  · obtain ⟨u,hu,hbu⟩ := active_support hv
    have hux := (F.middle_partner H F.xa (last_X hx) (active_sub hu) F.za' hzx.ge F.zb.le
      (F.rest_limit (last_rest F.hz) (active_sub hu)) ((dist_comm _ _).trans hbu)).2
    exact (mem_sdiff.mp (last_rest hx)).2 (mem_pin' (active_sub hu) (last_X hx) hux)
  obtain ⟨u,hu,_,_,hux⟩ := F.inner_focus H F.xa (last_X hx) F.hz hr F.za' hzx.ge
  exact F.lt.not_ge (hux.symm.trans_le ((dist_comm _ _).trans_le (F.last_limit hx (inner_rest hu))))

lemma division (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z a x b ∨ MidRay e z x a b := by
  have h := F.inside hx hzx
  rcases spin_cases F.sign (F.side hx hzx) with k|k
  · exact .inl ⟨F.sign,k,h,F.face,F.acute F.xa F.xb F.za' F.zb.ge⟩
  exact .inr ⟨F.sign,k,F.face,h,F.acute (last_X hx) F.xb hzx.ge F.zb.ge⟩

lemma outside (H : MidRay e z x a b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : dist u x = s ∧ dist u b = s := by
  have hu := active_sub B.left
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) hu)
  have hl := F.rest_limit (last_rest F.hz) hu
  exact ⟨(F.s_center H hu (last_X hx) F.za (F.base_pin B) hzx.ge F.zb.ge hux hub hl).1,
    (F.s_center H.rev hu F.xb F.za (F.base_pin B) F.zb.ge hzx.ge hub hux hl).1⟩

end Reach
end

section
namespace HighRay
variable (G : HighRay X D s t)
include G

omit G in
lemma three_eq (hz : z ∈ lastLayer X D s) (hu : u ∈ active X D)
    (hxa : x ≠ a) (hxb : x ≠ b)
    (hzx : dist z x = t) (hza : dist z a = t) (hzb : dist z b = t)
    (hux : dist u x = s) (hua : dist u a = s) (hub : dist u b = s) : a = b := by
  have hh : ({x,a,b} : Finset Pt).card ≤ 2 :=
    circles_bound (active_ne_rest hu (last_rest hz)).symm (fun y hy => by
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> assumption)
      (fun y hy => by
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl <;> assumption) (r:=t) (s:=s)
  by_contra hn
  simp [hxa,hxb,hn] at hh

lemma shadow (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hy : y ∈ lastLayer X D s) (hza : dist z a = s)
    (hzx : dist z x = t) (hzy : dist z y = t)
    (B : Base (active X D) u a) (huy : dist u y = s)
    (hl : Spin e z a x) (hr : Spin e z x y) (he : e^2=1) : False := by
  have hd := G.lt.le.trans_eq hza.symm
  have H := MidRay.of he hl hr (G.acute ha (last_X hx) hd hzx.ge) (G.acute ha (last_X hy) hd hzy.ge)
  have hzu := G.rest_limit (last_rest hz) (active_sub B.left)
  have hn := (active_ne_rest B.left (last_rest hz)).symm
  have h₁ := G.s_cast hza (G.base_pin B)
  have h₂ := ray_below G.tpos H.span.ac hzy.le hzu huy.ge
  exact (H.force G.tpos (by linarith only [G.four_t,hzu]) h₁ h₂ hzx.ge hn hzu G.lt.le).not_ge
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end HighRay

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma shape (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) (hub' : dist u b ≤ s) :
    dist u x = s ∧ (dist u b < s → Spin e z a x) := by
  rcases F.division hx hzx with H|H
  · exact ⟨F.inner_s H hx hzx B hub,fun _ => H.left⟩
  obtain ⟨h,h'⟩ := F.outside H hx hzx B hub'
  exact ⟨h,fun h'' => (h''.ne h').elim⟩

lemma leaf (B : Base (active X D) u a) (hub : t ≤ dist u b) (hub' : dist u b ≤ s) :
    (shell (lastLayer X D s) z t).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  obtain ⟨hux,h₁⟩ := F.shape hx hzx B hub hub'
  obtain ⟨huy,h₂⟩ := F.shape hy hzy B hub hub'
  rcases hub'.eq_or_lt with h|h
  · exact HighRay.three_eq F.hz B.left (outer_ne_last F.hb hx) (outer_ne_last F.hb hy)
      F.zb hzx hzy h hux huy
  by_contra hn
  rcases spin_cases F.sign (F.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact F.shadow F.hz F.xa hx hy F.za hzx hzy B huy (h₁ h) k F.sign
  exact F.shadow F.hz F.xa hy hx F.za hzy hzx B hux (h₂ h) k F.sign

end Reach
end

section
lemma rim_equation (hab : a ≠ b) (huz : u ≠ z)
    (hua : dist u a = s) (hub : dist u b = s) (hza : dist z a = t) (hzb : dist z b = t) :
    (4*s^2-dist a b^2)*dist u z^2 = (dist u z^2+s^2-t^2)^2 := by
  have h₁ := symmetric_chord hab huz hua hub hza hzb
  have h₂ := coords u z a
  have h₃ := along_eq u z a
  rw [hua,hza] at h₃
  rw [hua] at h₂
  rw [← h₃]
  linarith only [h₁,h₂]

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma spread_ratio (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hua : dist u a = s) (hub : dist u b = s) (hza : dist z a = t) (hzb : dist z b = t)
    (hl : D-s ≤ dist u z) (hh : dist u z ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hd := G.pos
  have hs := G.positive
  have h₀ := sub_pos.mpr G.gap
  have h₁ := rim_equation hab (dist_pos.mp (h₀.trans_le hl)) hua hub hza hzb
  have h₂ : (4*D/3)^2 ≤ 4*s^2-dist a b^2 := by
    linarith only [G.major,sq_cap (G.bound _ ha _ hb),sq_nonneg D]
  have h₃ : 4*D/3*dist u z ≤ dist u z^2+s^2-t^2 := by
    apply (sq_le_sq₀ (by positivity)
      (by linarith only [sq_nonneg (dist u z),(sq_le_sq₀ G.tpos.le hs.le).mpr G.lt.le])).mp
    rw [mul_pow,← h₁]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  have h₄ : 3*D < 5*s := by nlinarith only [G.major,hd,hs]
  linarith only [h₃,mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ s+D/3-dist u z by linarith only [hh,hd]),
    mul_pos h₀ (sub_pos.mpr h₄)]

end HighRay

lemma Reach.ratio (F : Reach X D s t e z a b) (hx : x ∈ X)
    (hxz : dist z x = t) (h : MidRay e z x a b)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hu := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hu
  have hd := F.base_pin B
  have h₁ := (F.s_center h hu hx F.za hd hxz.ge F.zb.ge hux hub hl).1
  have h₂ := (F.s_center h.rev hu F.xb F.za hd F.zb.ge hxz.ge hub hux hl).1
  refine F.spread_ratio hx F.xb h.span.bc h₁ h₂ hxz F.zb ?_ ((dist_comm _ _).trans_le hl)
  linarith only [dist_triangle u z a,F.za,hd]
end

section
structure Ruler (a b : Pt) where
  u : Pt → ℝ
  v : Pt → ℝ
  left : u a = -(dist a b/2)
  right : u b = dist a b/2
  start : v a = 0
  finish : v b = 0
  metric : ∀ x y, dist x y^2 = (u x-u y)^2+(v x-v y)^2

def ruler (hn : a ≠ b) : Ruler a b where
  u x := along a b x / dist a b - dist a b/2
  v x := turn a b x / dist a b
  left := by simp [along_first]
  right := by
    rw [along_last,sq,mul_div_cancel_right₀ _ (dist_pos.mpr hn).ne']
    ring
  start := by simp [turn_first]
  finish := by simp [turn_last]
  metric x y := by
    have hd := (dist_pos.mpr hn).ne'
    field_simp
    linarith only [coords_dist a b x y]

namespace Ruler
variable (F : Ruler a b)
include F

lemma difference (x : Pt) : dist a x^2-dist b x^2=2*dist a b*F.u x := by
  rw [F.metric,F.metric b,F.left,F.start,F.right,F.finish]
  ring

lemma midpoint (hn : a ≠ b) (h : dist z a = dist z b) : F.u z = 0 := by
  have hd := F.difference z
  rw [dist_comm a z,dist_comm b z,h,sub_self] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (mul_pos zero_lt_two (dist_pos.mpr hn)).ne'

end Ruler

lemma wide_sum {X H : ℝ} (hx : 0 < X) (hh : 0 < H)
    (hp : 3*s^2 ≤ 4*X^2) (hq : 3*s^2 ≤ 4*H^2) : 3*s^2 ≤ (X+H)^2 := by
  rcases le_total X H with h|h
  · linarith only [hp,(sq_le_sq₀ (by positivity : 0 ≤ 2*X) (by positivity : 0 ≤ X+H)).mpr
      (by linarith only [h])]
  linarith only [hq,(sq_le_sq₀ (by positivity : 0 ≤ 2*H) (by positivity : 0 ≤ X+H)).mpr
    (by linarith only [h])]

lemma double_base {w h H y Y : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hw' : 2*w ≤ s) (hh' : 2*h ≤ s)
    (hy : 0 < y) (hY : 0 < Y) (hH : 0 < H)
    (he : H^2+(w-h)^2 = s^2) (hy' : y^2+w^2=s^2) (hY' : Y^2+h^2=s^2)
    (hd : 4*w*h = D^2-s^2) :
    12*(s^2-(y+Y-H)^2) ≤ 7*(D^2-s^2) := by
  have hs : 0 < s := by linarith only [hw,hw']
  have hl : 4*(w-h)^2 ≤ s^2 := by
    linarith only [mul_nonneg (show 0 ≤ s-2*(w-h) by linarith only [hw',hh])
      (show 0 ≤ s+2*(w-h) by linarith only [hh',hw])]
  have hH' : 3*s^2 ≤ 4*H^2 := by linarith only [he,hl]
  have h₁ := wide_sum hy hH (by linarith only [hy',
    (sq_le_sq₀ (by positivity : 0 ≤ 2*w) hs.le).mpr hw']) hH'
  have h₂ := wide_sum hY hH (by linarith only [hY',
    (sq_le_sq₀ (by positivity : 0 ≤ 2*h) hs.le).mpr hh']) hH'
  have h₃ : 3*s^2 ≤ (y+H)*(Y+H) := by
    rcases le_total y Y with h|h
    · linarith only [h₁,mul_nonneg (add_pos hy hH).le (sub_nonneg.mpr h)]
    linarith only [h₂,mul_nonneg (add_pos hY hH).le (sub_nonneg.mpr h)]
  have h₄ : 6*(y-H)*(Y-H) ≥ -(w*h) := by
    apply le_of_mul_le_mul_right _ (show 0 < (y+H)*(Y+H) by positivity)
    have ha : (y-H)*(y+H) = h*(h-2*w) := by linarith only [he,hy']
    have hb : (Y-H)*(Y+H) = w*(w-2*h) := by linarith only [he,hY']
    linarith only [congrArg (fun k => 6*k) (congrArg₂ (· * ·) ha hb),
      mul_nonneg (mul_pos hw hh).le (show 0 ≤ (y+H)*(Y+H) + 6*(w*h-2*(w-h)^2) by
        linarith only [h₃,mul_pos hw hh,hl])]
  linarith only [h₄,he,hy',hY',hd]
end

end
end
end Erdos132.First
