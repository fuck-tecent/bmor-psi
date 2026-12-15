import Mathlib
import Conjectures.Erdos.P132.Finite29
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
lemma lowReserve_le_cash (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowReserve X D s t e a u ≤ lowCash X D s t e a u := by
  unfold lowCash
  omega

lemma lowClaim.end_pay (H : lowClaim X D s t e a u) (h : lowChange X D s t e a u) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u := by
  apply h.one.trans
  by_contra! k
  obtain ⟨_,_,_,_,_,_,K⟩ := H.loss h k
  rw [lowCash,flagN_of K.premium] at k
  omega

lemma lowClaim.pay (H : lowClaim X D s t e a u) (G : LowThird X D s t) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u := by
  by_cases h : lowChange X D s t e a u
  · exact H.end_pay h
  by_cases k : lowChange X D s t e u a
  · rw [← lowCash_swap,← lowCharge_swap G]
    exact (H.swap G).end_pay k
  exact (lowCharge_le ..).trans ((H.enough h k G).trans (lowReserve_le_cash ..))

lemma lowDouble.pay (H : lowDouble X D s t e a u) (G : LowThird X D s t) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u :=
  (lowCharge_le ..).trans ((H.reserve G).trans (lowReserve_le_cash ..))

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma pay_ticket (e : ℝ) (a u : Pt) :
    lowCharge X D s t e a u ≤ lowCash X D s t e a u := by
  rcases Nat.eq_zero_or_pos (lowCharge X D s t e a u) with h|h
  · exact h.le.trans (Nat.zero_le _)
  rcases lowCharge_cases h with k|k|k|k
  · exact k.pay G
  · rw [← lowCharge_flip,← lowCash_flip]
    exact k.pay G
  · exact k.pay G
  rw [← lowCharge_flip,← lowCash_flip]
  exact k.pay G

lemma margin_exact (e : ℝ) (a u : Pt) :
    lowMargin X D s t e a u + lowTicket X D s t e a u + lowTicket X D s t (-e) a u =
      lowCash X D s t e a u := by
  rw [add_assoc]
  exact Nat.sub_add_cancel (G.pay_ticket e a u)

lemma after_ends (he : e^2 = 1) :
    8 + (∑ m ∈ bases (active X D), lowMargin X D s t e m.1 m.2) ≤
      2*lowOddBill X D s t := by
  have h := G.after_mirrors he G.room
  have k := G.cash_sum e
  simp only [← G.margin_exact,sum_add_distrib] at k
  unfold lowTickets at h
  omega

lemma odd_required : 4 ≤ lowOddBill X D s t := by
  have := G.after_ends (e:=1) (by norm_num)
  omega

lemma odd_exists : (lowOdd X D s t).Nonempty := by
  by_contra! h
  have := G.odd_required
  simp [lowOddBill,h] at this

lemma some_unused : (unused X D s).Nonempty :=
  G.odd_exists.mono (filter_subset ..)

lemma two_isolated : 2 ≤ isolatedD X D := by
  have := G.isolation (e:=1) (by norm_num)
  have := card_pos.mpr G.some_unused
  omega

end LowThird
end

section
lemma low_arc_weight {U V W K N M T : ℝ} (hU : 0 < U) (hV : 0 < V)
    (_hW : 0 < W) (ht : 0 < T) (hk : 2*K ≥ T) (hn : N < T) (hm : M < T)
    (h₁ : V*K+U*T=W*N) (h₂ : V*T+U*K=W*M) (h₃ : V*M+U*N=W*T) :
    W < V+U ∧ U*W ≤ W^2-V^2 := by
  have h : W < V+U := by
    apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [h₃,mul_lt_mul_of_pos_left hm hV,mul_lt_mul_of_pos_left hn hU]
  refine ⟨h,le_of_mul_le_mul_right ?_ ht⟩
  have k : (V^2+U^2)*T+2*U*V*K = W^2*T := by
    linarith only [congrArg (fun x => U*x) h₁,congrArg (fun x => V*x) h₂,
      congrArg (fun x => W*x) h₃]
  linarith only [k,mul_le_mul_of_nonneg_left hk (mul_pos hU hV).le,
    mul_lt_mul_of_pos_left h (mul_pos hU ht)]

lemma MidRay.arc_weight (H : MidRay e z p x q) (ht : 0 < t) (hp : dist z p = t)
    (hx : dist z x = t) (hq : dist z q = t) (k : dist p q ≤ t) :
    e*turn z p q < e*turn z p x+e*turn z x q ∧
    e*turn z x q*(e*turn z p q) ≤ (e*turn z p q)^2-(e*turn z p x)^2 := by
  have h₁ := spin_dot e z p p x q
  have h₂ := spin_dot e z q p x q
  have h₃ := spin_dot e z x p x q
  rw [along_last,hp] at h₁
  rw [along_last,hq,along_commute z q p,along_commute z q x] at h₂
  rw [along_last,hx,along_commute z x p] at h₃
  apply low_arc_weight H.right H.left H.span (sq_pos_of_pos ht) _ _ _ h₁ h₂ h₃
  · have := along_eq z p q
    rw [hp,hq] at this
    linarith only [this,sq_cap k]
  · have := along_eq z p x
    rw [hp,hx] at this
    linarith only [this,sq_pos_of_pos (dist_pos.mpr H.left.bc)]
  have := along_eq z x q
  rw [hx,hq] at this
  linarith only [this,sq_pos_of_pos (dist_pos.mpr H.right.bc)]

lemma low_arc_project {U V W B A L J : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hw : 0 < W) (h : W < V+U) (k : U*W ≤ W^2-V^2)
    (h₁ : V*A+U*L=W*B) (h₂ : V*B+U*J=W*A) (h₃ : B < A) (h₄ : B ≤ L) :
    J ≤ 0 := by
  have hb : B < 0 := by
    by_contra! hn
    linarith only [h₁,mul_lt_mul_of_pos_left h₃ hv,mul_le_mul_of_nonneg_left h₄ hu.le,
      mul_le_mul_of_nonneg_right h.le hn]
  apply le_of_mul_le_mul_left _ (mul_pos hv hu)
  linarith only [congrArg (fun x => W*x) h₁,congrArg (fun x => V*x) h₂,
    mul_le_mul_of_nonneg_left h₄ (mul_pos hw hu).le,mul_le_mul_of_nonpos_right k hb.le]

lemma PairedGap.equal_axis (J : PairedGap D s x q a u) (k : dist z x = dist z q) :
    dist z a = dist z u := by
  let F := ruler J.ne
  obtain ⟨_,h₁,h₂,_⟩ := J.coordinates F
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [F.metric z a,F.metric z u,F.midpoint J.ne k,h₁,h₂]
  ring
end

section
lemma MidRay.arc_block (H : MidRay e z p x q) (ht : 0 < t) (hp : dist z p = t)
    (hx : dist z x = t) (hq : dist z q = t) (k : dist p q ≤ t)
    (J : PairedGap D s x q a u) (hap : dist a p ≤ D) (hzu : z ≠ u) : t < dist u p := by
  have ha := J.equal_axis (hx.trans hq.symm)
  have h₁ := along_eq z a x
  have h₂ := along_eq z a q
  have h₃ := along_eq z u x
  have h₄ := along_eq z u q
  have h₅ := along_eq z a p
  rw [dist_comm a x,J.ap,hx,ha] at h₁
  rw [dist_comm a q,J.bp,hq,ha] at h₂
  rw [dist_comm u x,J.aq,hx] at h₃
  rw [dist_comm u q,J.bq,hq] at h₄
  rw [hp,ha] at h₅
  have h₆ := spin_dot e z u p x q
  rw [show along z u q = along z a x by linarith only [h₁,h₄],
    show along z u x = along z a q by linarith only [h₂,h₃]] at h₆
  obtain ⟨h,l⟩ := H.arc_weight ht hp hx hq k
  have h₇ : along z a x < along z a q := by
    linarith only [h₁,h₂,(sq_lt_sq₀ J.pos.le (J.pos.trans J.gap).le).mpr J.gap]
  have h₈ : along z a x ≤ along z a p := by linarith only [h₁,h₅,sq_cap hap]
  have h₉ := low_arc_project H.right H.left H.span h l (spin_dot e z a p x q) h₆ h₇ h₈
  have h₀ := along_eq z u p
  rw [hp] at h₀
  exact (sq_lt_sq₀ ht.le dist_nonneg).mp (by
    linarith only [h₀,h₉,sq_pos_of_pos (dist_pos.mpr hzu)])

lemma LowThird.arc_block (G : LowThird X D s t) (H : MidRay e z p x q)
    (hz : z ∈ unused X D s) (hp : p ∈ X) (hx : x ∈ X) (hq : q ∈ X)
    (ha : a ∈ X) (hu : u ∈ X)
    (hzp : dist z p = t) (hzx : dist z x = t) (hzq : dist z q = t)
    (hpq : dist p q ≤ t)
    (hax : dist a x = D) (haq : dist a q = s)
    (hux : dist u x = s) (huq : dist u q = D) : t < dist u p := by
  have h : PairedGap D s x q a u :=
    ⟨G.positive,G.gap,H.right.bc,(dist_comm ..).trans hax,(dist_comm ..).trans huq,
      (dist_comm ..).trans hux,(dist_comm ..).trans haq,
      (G.mixed ha hx hq hax haq).trans G.lt.le,G.cap _ ha _ hu (fun k =>
        G.lt.not_ge (hux.symm.trans_le (G.two_fan_short G.two_components ha hu hx k hax)))⟩
  exact H.arc_block G.tpos hzp hzx hzq hpq h (G.bound _ ha _ hp)
    (active_ne_rest (mem_pin hu hq huq) (last_rest (unused_last hz))).symm
end

section
def LowTriangle (X : Finset Pt) (s : ℝ) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Equi a b c s

lemma Top.low_no_triangle (T : Top X D s) (hj : 4 ≤ components X D) : ¬LowTriangle X s := by
  rintro ⟨a,ha,b,hb,c,hc,E⟩
  let V := active X D
  have he : (1:ℝ)^2=1 := by norm_num
  have h : (touched V 1 a ∪ touched V 1 b ∪ touched V 1 c).card < 2*components X D := by
    have h₁ := T.pins_paired.touched_two he a
    have h₂ := T.pins_paired.touched_two he b
    have h₃ := T.pins_paired.touched_two he c
    exact (card_union_le _ _).trans_lt (lt_of_le_of_lt
      (Nat.add_le_add (card_union_le _ _) h₃) (by unfold V;omega))
  obtain ⟨p,q,F,hn⟩ := T.extra_seam he h
  have h₁ := T.not_hit F ha (fun k => hn (mem_union_left _ (mem_union_left _ (mem_touched F k))))
  have h₂ := T.not_hit F hb (fun k => hn (mem_union_left _ (mem_union_right _ (mem_touched F k))))
  have h₃ := T.not_hit F hc (fun k => hn (mem_union_right _ (mem_touched F k)))
  exact T.gap.not_ge ((T.base_pin F.toBase).symm.trans_le
    (triangle_diameter E h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2))

structure LowWide (X : Finset Pt) (D s t : ℝ) : Prop extends LowThird X D s t where
  wide : D^2 ≤ 2*t^2
  free : ¬LowTriangle X s

lemma LowThird.wide_of_four (G : LowThird X D s t) (hj : 4 ≤ components X D) :
    LowWide X D s t := ⟨G,G.four_width hj,G.low_no_triangle hj⟩

structure LowArc (X : Finset Pt) (D s t e : ℝ) (z p x q : Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  hp : p ∈ X
  hx : x ∈ outer X D s
  hq : q ∈ X
  zp : dist z p = t
  zx : dist z x = t
  zq : dist z q = t
  ray : MidRay e z p x q

namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma rev : LowArc X D s t (-e) z q x p :=
  ⟨H.toLowThird,H.hz,H.hq,H.hx,H.hp,H.zq,H.zx,H.zp,H.ray.rev⟩
lemma sign : e^2=1 := H.ray.sign
lemma tz : z ∈ lastLayer X D s := unused_last H.hz
lemma hz' : z ∈ X := last_X H.tz
lemma hx' : x ∈ X := outer_X H.hx
lemma vx : x ∈ active X D := (mem_union.mp H.hx).resolve_right
  (fun k => H.inner_three H.ray H.hp H.hq H.tz k H.zp H.zx H.zq)

lemma unique (hy : y ∈ unused X D s) (hyx : dist y x = t) : z = y := by
  by_contra hn
  have h := H.ray.support H.tpos H.zp.ge H.zq.ge H.zx.le hn
    (H.unused_le H.hz (last_X (unused_last hy))) hyx.ge
    (H.unused_le hy H.hp) (H.unused_le hy H.hq)
  exact h.1.not_ge (H.unused_le hy H.hp)

lemma first_long (B : Base (active X D) x a) : s ≤ dist a p := by
  have ha := active_sub B.right
  have hu := H.bound a ha
  have h := H.ray.support H.tpos H.zp.ge H.zq.ge H.zx.le
    (active_ne_rest B.right (last_rest H.tz)).symm (H.bound _ H.hz' _ ha)
    (H.base_pin B.flip).ge (hu _ H.hp) (hu _ H.hq)
  exact le_of_not_gt fun k => h.1.not_ge (H.cap_t ha H.hp k)

lemma last_long (B : Base (active X D) x a) : s ≤ dist a q := H.rev.first_long B

lemma first_class (B : Base (active X D) x a) : dist a p = D ∨ dist a p = s :=
  or_iff_not_imp_left.mpr fun h => (H.cap _ (active_sub B.right) _ H.hp h).antisymm
    (H.first_long B)

lemma alt (B : Base (active X D) x a) (h : dist a q = D) : dist a p = s :=
  (H.first_class B).resolve_left fun k =>
    H.ray.circle H.tpos H.zp H.zq H.zx (active_ne_rest B.right (last_rest H.tz)).symm
      (H.bound _ H.hz' _ (active_sub B.right)) (H.base_pin B.flip) k h

end LowArc
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma short (hf : ¬LowTriangle X s) : dist p q ≤ t := by
  obtain ⟨a,B⟩ := H.pins_paired.pair H.vx
  have ha := active_sub B.right
  rcases H.first_class B with h|h
  · exact H.mixed ha H.hp H.hq h (H.rev.alt B h)
  rcases H.rev.first_class B with k|k
  · exact (dist_comm ..).trans_le (H.mixed ha H.hq H.hp k h)
  exact H.cap_t H.hp H.hq ((H.cap _ H.hp _ H.hq (fun f =>
    H.lt.not_ge (((dist_comm ..).trans k).symm.trans_le
      (H.mixed H.hp H.hq ha f ((dist_comm ..).trans h))))).lt_of_ne fun g =>
        hf ⟨a,ha,p,H.hp,q,H.hq,H.positive,h,k,g⟩)

lemma middle_s (hu : u ∈ X) (hux : dist u x = s) : dist u p = D ∨ dist u q = D := by
  have hn : z ≠ u := by
    rintro rfl
    exact H.lt.ne (H.zx.symm.trans hux)
  by_contra! k
  have hp := H.cap _ hu _ H.hp k.1
  have hq := H.cap _ hu _ H.hq k.2
  have hh := (H.unused_le H.hz hu).trans H.lt.le
  have hk := H.ray.support H.tpos H.zp.ge H.zq.ge H.zx.le hn hh hux.ge hp hq
  exact H.ray.circle H.tpos H.zp H.zq H.zx hn hh hux (H.next hu H.hp hp hk.1)
    (H.next hu H.hq hq hk.2)

lemma small_rest (hu : u ∈ rest X D) : dist u x ≤ t := by
  apply H.cap_t (rest_sub hu) H.hx'
  apply (H.rest_limit hu H.hx').lt_of_ne
  intro k
  exact (H.middle_s (rest_sub hu) k).elim
    (fun h => active_out (mem_pin (rest_sub hu) H.hp h) hu)
    (fun h => active_out (mem_pin (rest_sub hu) H.hq h) hu)

lemma no_y (hu : u ∈ X) (hux : dist u x = s) : u ∈ active X D :=
  (H.middle_s hu hux).elim (mem_pin hu H.hp) (mem_pin hu H.hq)

lemma middle_barrier (hu : u ∈ X) (hn : z ≠ u) (hup : s ≤ dist u p)
    (huq : s ≤ dist u q) : s < dist u x := by
  have h := H.unused_le H.hz hu
  exact H.ray.barrier H.tpos H.zp.le H.zq.le H.zx.ge hn (h.trans H.lt.le)
    (by linarith only [h,H.tpos]) H.lt.le hup huq

lemma other_small (hu : u ∈ X) (hux : dist u x = s) (huq : dist u q = D) :
    dist u p ≤ t := by
  by_contra! k
  have hn := (active_ne_rest (mem_pin hu H.hq huq) (last_rest H.tz)).symm
  exact hux.le.not_gt (H.middle_barrier hu hn (le_of_not_gt fun l =>
    k.not_ge (H.cap_t hu H.hp l)) (H.gap.le.trans_eq huq.symm))

lemma pulled (hs : dist p q ≤ t) (hu : u ∈ X) (hux : dist u x = s)
    (huq : dist u q = D) (B : Base (active X D) x a) : dist a q = D :=
  (H.rev.first_class B).resolve_right fun l =>
    (H.arc_block H.ray H.hz H.hp H.hx' H.hq (active_sub B.right) hu H.zp H.zx H.zq
      hs (H.base_pin B.flip) l hux huq).not_ge (H.other_small hu hux huq)

lemma visible_left (B : Base (active X D) x a) : x ∈ visible X a D :=
  mem_visible.mpr ⟨mem_shell.mpr ⟨H.hx',H.base_pin B.flip⟩,z,H.hz',
    (active_ne_rest B.right (last_rest H.tz)).symm,
    fun _ h => (H.unused_le H.hz (shell_sub h)).trans_eq H.zx.symm⟩

lemma visible_right (B : Base (active X D) x a) (h : dist a q = D) : q ∈ visible X a D :=
  mem_visible.mpr ⟨mem_shell.mpr ⟨H.hq,h⟩,z,H.hz',(active_ne_rest B.right (last_rest H.tz)).symm,
    fun _ k => (H.unused_le H.hz (shell_sub k)).trans_eq H.zq.symm⟩

lemma s_mate (B : Base (active X D) x a) : ∃ y ∈ X, dist y a = s := by
  rcases H.first_class B with h|h
  · exact ⟨q,H.hq,(dist_comm ..).trans (H.rev.alt B h)⟩
  exact ⟨p,H.hp,(dist_comm ..).trans h⟩

end LowArc
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma low_arc_side (h : Spin e z p x) (he : e^2=1) (hp : dist z p = t) (hx : dist z x = t)
    (k : 0 ≤ along z p x) (hu : dist z u ≤ t) (hup : t < dist u p) (hux : t < dist u x) :
    Spin e u p x := by
  have ht := dist_nonneg.trans_eq hp
  have ha := along_eq p x z
  have hb := along_eq p u z
  have hc := along_eq p x u
  have hd := along_eq z p x
  rw [dist_comm p z,dist_comm x z,hp,hx] at ha
  rw [dist_comm p u,dist_comm p z,dist_comm u z,hp] at hb
  rw [dist_comm p u,dist_comm x u] at hc
  rw [hp,hx] at hd
  have hg : along p x u < 2*along p u z := by
    linarith only [hb,hc,hd,k,sq_cap hu,(sq_lt_sq₀ ht dist_nonneg).mpr hup,
      (sq_lt_sq₀ ht dist_nonneg).mpr hux]
  have hl : 0 < turn p x u * turn p x z := by
    linarith only [coord_dot p x u z,congrArg (fun y => along p x u*y) ha,
      mul_lt_mul_of_pos_left hg (sq_pos_of_pos (dist_pos.mpr h.bc))]
  rw [Spin,turn_cycle u]
  exact pos_of_mul_pos_left (by rw [mul_mul_mul_comm,← sq,he,one_mul];exact hl) (le_of_lt h.rot)

structure LowPull (X : Finset Pt) (D s t e : ℝ) (z p x q a u : Pt) : Prop
    extends LowArc X D s t e z p x q where
  edge : Base (active X D) x a
  hu : u ∈ X
  ux : dist u x = s
  uq : dist u q = D
  short_outer : dist p q ≤ t

namespace LowPull
variable (F : LowPull X D s t e z p x q a u)
include F

lemma xa : dist x a = D := F.base_pin F.edge
lemma ax : dist a x = D := F.base_pin F.edge.flip
lemma ha : a ∈ X := active_sub F.edge.right
lemma aq : dist a q = D := F.pulled F.short_outer F.hu F.ux F.uq F.edge
lemma ap : dist a p = s := F.alt F.edge F.aq
lemma qa : dist q a = D := (dist_comm ..).trans F.aq
lemma vq : q ∈ active X D := mem_pin F.hq F.ha F.qa

lemma leaf : x ∈ tipsD X D := by
  apply mem_sdiff.mpr
  refine ⟨F.vx,fun k => ?_⟩
  obtain ⟨b,c,B,K,L⟩ := F.fan_ends k F.sign
  exact F.no_four F.hx' F.hq L.xa L.xc F.ray.right.bc L.ne L.ua L.uc
    ((dist_comm ..).trans (F.pulled F.short_outer F.hu F.ux F.uq B.toBase))
    ((dist_comm ..).trans (F.pulled F.short_outer F.hu F.ux F.uq K.toBase))

lemma fan : FanEnds X D s a x q :=
  ⟨F.toTop,hub_of F.ha F.hx' F.hq F.ray.right.bc F.ax F.aq,
    F.visible_left F.edge,F.visible_right F.edge F.aq,F.ray.right.bc⟩

lemma right : Spin e a x q := by
  have h := F.two_fan_short F.two_components F.ha F.hx' F.hq F.ax F.aq
  exact low_arc_side F.ray.right F.sign F.zx F.zq
    (ray_acute F.zx.ge F.zq.ge (by linarith only [sq_cap h,sq_nonneg t]) F.tpos)
    (F.unused_le F.hz F.ha) ((F.lt.trans F.gap).trans_eq F.ax.symm)
    ((F.lt.trans F.gap).trans_eq F.aq.symm)

lemma left : Spin e a p x := by
  have h := F.mixed F.ha F.hx' F.hp F.ax F.ap
  have h' : dist p x ≤ t := (dist_comm ..).trans_le h
  exact low_arc_side F.ray.left F.sign F.zp F.zx
    (ray_acute F.zp.ge F.zx.ge (by linarith only [sq_cap h',sq_nonneg t]) F.tpos)
    (F.unused_le F.hz F.ha) (F.lt.trans_eq F.ap.symm)
    ((F.lt.trans F.gap).trans_eq F.ax.symm)

lemma first : Tip (active X D) (-e) a x := (F.fan.orient F.right F.sign).1
lemma last : ¬Tip (active X D) e a x :=
  fun K => (mem_sdiff.mp (F.is_tipD K F.first)).2 F.fan.vu

end LowPull
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowPull
variable (F : LowPull X D s t e z p x q a u)
include F

lemma point (L : LowLeg X D s t f x a w) : dist w x = s :=
  L.no_short (F.tipD_both F.leaf F.edge (sign_neg L.sign))

lemma force (L : LowLeg X D s t f x a w) : dist w q = D := by
  apply (F.middle_s L.xz (F.point L)).resolve_left
  intro h
  have k := F.rev.pulled ((dist_comm ..).trans_le F.short_outer) L.xz (F.point L) h F.edge
  exact F.gap.ne (F.ap.symm.trans k)

lemma dir (L : LowLeg X D s t f x a w) : f = -e := by
  have B := F.pin_base L.xz F.hq (F.force L)
  have h := (F.edge.cross B L.sign L.dir F.ray.right.bc F.right.ac).flip
  exact neg_eq_iff_eq_neg.mp (h.sign_eq F.right (sign_neg L.sign) F.sign)

lemma absent : (lowSide X D s t e x a).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro m hm
  have h := F.dir (mem_lowSide.mp hm).toLowLeg
  exact F.last (by rw [h];exact F.first)

lemma single : (lowSide X D s t e a x).card ≤ 1 := by
  exact lowSide_single
    (fun ⟨_,_,_,_,_,K,_,h⟩ => (K.large h).1 F.first)
    (fun ⟨_,_,_,_,_,K,_,h⟩ => F.gap.ne ((F.point K.toLowLeg).symm.trans h))

lemma cash : 2 ≤ lowCash X D s t e x a := by
  apply le_trans _ (lowReserve_le_cash ..)
  have := F.single
  have := F.absent
  have := lowCost_eq X D s t e x a
  have := lowCost_eq X D s t e a x
  have := lowReserve_eq X D s t e x a
  omega

lemma no_ticket : lowTicket X D s t e x a = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  exact F.last ((F.tip_outer F.edge.right).mp (lowTicket.seam h).opp)

lemma no_claim (hp : p ∈ outer X D s) : ¬lowClaim X D s t (-e) x a := by
  rintro ⟨i,j,J,_,_,hai,_⟩
  have hn : i ≠ p := by
    rintro rfl
    exact F.lt.not_ge (F.ap.symm.trans_le hai)
  have h₁ := spin_neg.mp (J.edge.side hp F.ray.left.bc.symm hn)
  have h₂ := F.outer_held.mid_spin F.hx J.other.left hp J.edge.right F.left.rot.rot h₁
  have h₃ := (spin_neg.mp J.front).rot
  have hi : dist a i < dist a x := hai.trans_lt ((F.lt.trans F.gap).trans_eq F.ax.symm)
  have k := F.outer_mutual.incline_dir J.other.left hp J.edge.right F.hx h₂ h₃
    ⟨x,F.hx,hi⟩
  exact F.lt.not_ge (F.ap.symm.trans_le ((k.resolve_right hi.asymm).le.trans hai))

lemma no_double : ¬lowDouble X D s t (-e) x a := by
  rintro ⟨_,_,_,_,_,K⟩
  exact F.lt.not_ge (K.ab.symm.trans_le ((dist_comm ..).trans_le (F.small_rest (inner_rest K.hb))))

lemma margin_one : 1 ≤ lowMargin X D s t e x a := by
  rw [lowMargin,lowCharge,F.no_ticket]
  have := lowTicket_le X D s t (-e) x a
  have := F.cash
  omega

lemma margin_two (hp : p ∈ outer X D s) : 2 ≤ lowMargin X D s t e x a := by
  rw [lowMargin,lowCharge,F.no_ticket,lowTicket,flagN_off (F.no_claim hp),flagN_off F.no_double]
  simpa using F.cash

end LowPull
end

section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma no_twins (B : Base (active X D) x a) (L : Base (active X D) x b)
    (h : a ≠ b) (k : dist a p = s) (l : dist b p = s) : False := by
  have ha := active_sub B.right
  have hb := active_sub L.right
  have hx := H.base_pin B
  have hy := H.base_pin L
  have nk := (dist_comm ..).trans k
  have nl := (dist_comm ..).trans l
  have hxp := H.ray.left.bc.symm
  have he := corner_sq h hxp hx hy nk nl
  have ht := H.two_fan_short H.two_components H.hx' ha hb hx hy
  have hs := (sq_lt_sq₀ H.positive.le H.pos.le).mpr H.gap
  have hpx := sq_pos_of_pos (dist_pos.mpr H.ray.left.bc)
  have h₁ : 0 < D^2-s^2-dist p x^2 := by
    rw [dist_comm p x]
    by_contra! hn
    have hm : (D^2-s^2-dist x p^2)^2 ≤ (dist x p^2)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hs.le)
        (show 0 ≤ 2*dist x p^2-(D^2-s^2) by linarith only [hn,sq_nonneg (dist x p)])]
    have hu : dist x p^2 < 4*s^2-dist a b^2 := by
      linarith only [sq_cap (H.bound _ H.hx' _ H.hp),H.strong_ratio,
        sq_cap (ht.trans H.lt.le),sq_nonneg s]
    linarith only [he,hm,mul_lt_mul_of_pos_right hu (sq_pos_of_pos (dist_pos.mpr hxp))]
  have inner (y : Pt) (hy : y ∈ X) (hn : p ≠ y) : 0 < along p y z := by
    rw [along_commute]
    exact strict_along ((H.unused_le H.hz hy).trans_eq (H.zp.symm.trans (dist_comm ..))) hn
  have h₂ := equal_projection h H.ray.left.bc nk nl hx hy z
  linarith only [h₂,mul_pos h₁ (inner x H.hx' H.ray.left.bc),
    mul_pos hpx (add_pos (inner a ha (ne_of_length nk H.positive))
      (inner b hb (ne_of_length nl H.positive)))]

lemma side_cases (B : Base (active X D) x a) (L : Base (active X D) x b)
    (n : a ≠ b) :
    (dist a p = D ∧ dist b q = D) ∨ (dist a q = D ∧ dist b p = D) := by
  have hi : ¬(dist a p = D ∧ dist b p = D) := fun h =>
    H.no_four H.hx' H.hp (active_sub B.right) (active_sub L.right)
      H.ray.left.bc.symm n (H.base_pin B) (H.base_pin L) ((dist_comm ..).trans h.1)
        ((dist_comm ..).trans h.2)
  rcases H.first_class B with h|h
  · have k := (H.first_class L).resolve_left fun k => hi ⟨h,k⟩
    exact .inl ⟨h,(H.rev.first_class L).resolve_right (H.rev.no_twins B L n (H.rev.alt B h))⟩
  have k := (H.first_class L).resolve_right (H.no_twins B L n h)
  exact .inr ⟨(H.rev.first_class B).resolve_right
    (H.rev.no_twins L B n.symm (H.rev.alt L k)),k⟩

lemma no_shared (B : Base (active X D) x a) (L : Base (active X D) x b)
    (n : a ≠ b) (h : dist a p = D) (k : dist b p = D) : False :=
  H.no_four H.hx' H.hp (active_sub B.right) (active_sub L.right)
    H.ray.left.bc.symm n (H.base_pin B) (H.base_pin L)
    ((dist_comm ..).trans h) ((dist_comm ..).trans k)

lemma partners (B : Base (active X D) x a) (L : Base (active X D) x b)
    (V : Base (active X D) x v) (n : a ≠ b) (m : a ≠ v) : b = v := by
  by_contra hv
  rcases H.side_cases B L n with ⟨i,j⟩|⟨i,j⟩ <;>
    rcases H.side_cases B V m with ⟨k,l⟩|⟨k,l⟩
  · exact H.rev.no_shared L V hv j l
  · exact H.gap.ne ((H.alt B k).symm.trans i)
  · exact H.gap.ne ((H.alt B i).symm.trans k)
  exact H.no_shared L V hv j l

lemma hub_mate (hx : x ∈ hubs X D) (B : Base (active X D) x a) : a ∈ hubs X D := by
  obtain ⟨b,c,P,Q,L⟩ := H.fan_ends hx H.sign
  have k : dist a p = D ∨ dist a q = D := by
    by_cases h : a = b
    · exact (H.side_cases B Q.toBase (h ▸ L.ne)).imp And.left And.left
    exact (H.side_cases B P.toBase h).imp And.left And.left
  exact k.elim (hub_of (active_sub B.right) H.hx' H.hp H.ray.left.bc.symm (H.base_pin B.flip))
    (hub_of (active_sub B.right) H.hx' H.hq H.ray.right.bc (H.base_pin B.flip))

end LowArc
end

section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

lemma opposite_mate (B : Base (active X D) x a) (L : Base (active X D) x b)
    (n : a ≠ b) :
    ∃ y, FanEnds X D s a y x ∧ dist y b = s := by
  rcases H.side_cases B L n with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨p,⟨H.toTop,hub_of (active_sub B.right) H.hp H.hx' H.ray.left.bc h (H.base_pin B.flip),
      H.rev.visible_right B h,H.visible_left B,H.ray.left.bc⟩,(dist_comm ..).trans (H.alt L k)⟩
  exact ⟨q,⟨H.toTop,hub_of (active_sub B.right) H.hq H.hx' H.ray.right.bc.symm h (H.base_pin B.flip),
    H.visible_right B h,H.visible_left B,H.ray.right.bc.symm⟩,(dist_comm ..).trans (H.rev.alt L k)⟩

lemma no_seated (K : LowEntry X D s t f a x y b) (Z : LowSeat X D s t a y)
    (h : dist b x = D) : False := by
  have B := K.edge.flip
  have L := H.pin_base H.hx' K.xw ((dist_comm ..).trans h)
  have kn : a ≠ b := K.other.dir.bc.symm
  obtain ⟨w,F,hwb⟩ := H.opposite_mate B L kn
  have ht := K.seat_last Z
  have hr := ht.last F.U F.ne
  have h₁ := Z.after (F.orient hr K.sign).1
  have h₂ := wide_spoke K.au F.ua (H.base_pin L)
    ((H.two_fan_short H.two_components K.xa H.hx' F.xa K.au F.ua).trans_lt
      (H.lt.trans H.gap))
    ((H.two_fan_short H.two_components H.hx' K.xa K.xw K.ua (H.base_pin L)).trans_lt
      (H.lt.trans H.gap)) hr.rev K.other.dir.rot.rot
  have h₃ := H.outer_trans (pin_outer B.right) Z.xz F.xa K.xw h₁ h₂
  have hi := scale_spoke H.pos H.gap F.ua Z.az hwb (H.minimum K.xa K.xw kn) h₁ h₂ h₃
  exact H.low.not_ge (hi.trans (Z.solo_le Z.solo Z.xa Z.az K.xw kn))

lemma changed (h : lowChange X D s t f a x) : ∃ u ∈ X, dist u x = s := by
  obtain ⟨y,u,K,Z⟩ := h.seat
  exact ⟨u,K.xw,K.other.cases.resolve_left (H.no_seated K Z)⟩

lemma quiet_single (hn : ¬∃ u ∈ X, dist u x = s) (f : ℝ) (a : Pt) :
    (lowSide X D s t f x a).card ≤ 1 := by
  apply lowSide_single _ (fun k => hn (H.changed k))
  rintro ⟨_,_,_,_,K,_,h,_⟩
  exact hn ⟨_,K.xz,h⟩

lemma quiet_zero (hn : ¬∃ u ∈ X, dist u x = s) (f : ℝ) (a : Pt) :
    (lowSide X D s t f x a).card = 0 ∨ (lowSide X D s t f a x).card = 0 := by
  by_contra! k
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero k.1)
  obtain ⟨n,hn'⟩ := card_pos.mp (Nat.pos_of_ne_zero k.2)
  have K := mem_lowSide.mp hm
  have L := (mem_lowSide.mp hn').flip
  have h₁ := K.cases.resolve_right (fun hi => hn ⟨_,K.xz,hi⟩)
  have h₂ := L.cases.resolve_right (fun hi => hn ⟨_,L.xz,hi⟩)
  have B := K.pin_base K.xa K.xz ((dist_comm ..).trans h₁)
  have U := L.pin_base L.xa L.xz ((dist_comm ..).trans h₂)
  have heq := H.partners K.edge B U K.dir.bc.symm L.dir.bc.symm
  exact K.dir.skew (by rw [heq];exact spin_neg.mp L.dir)

lemma quiet_reserve (hn : ¬∃ u ∈ X, dist u x = s) (f : ℝ) (a : Pt) :
    2 ≤ lowReserve X D s t f x a := by
  have hl := H.quiet_single hn f a
  have hr := H.quiet_single hn (-f) a
  rw [lowSide_rev] at hr
  have := lowReserve_eq X D s t f x a
  have := lowCost_eq X D s t f x a
  have := lowCost_eq X D s t f a x
  rcases H.quiet_zero hn f a with h|h <;> omega

end LowArc
end

section
namespace LowArc
variable (H : LowArc X D s t e z p x q)
include H

omit H in
lemma quiet_leaf (hn : ¬∃ u ∈ X, dist u x = s) (hx : x ∈ tipsD X D) (f : ℝ) (a : Pt) :
    (lowSide X D s t f x a).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro m hm
  have K := mem_lowSide.mp hm
  exact hn ⟨_,K.xz,K.no_short (K.tipD_both hx K.edge (sign_neg K.sign))⟩

lemma no_pay_hub (hx : x ∈ hubs X D) (B : Base (active X D) x a) (f : ℝ) :
    lowTicket X D s t f x a = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  have l := H.seam_leaf ((H.seam_outer H.vx).mp (lowTicket.seam k)) hx
  exact (mem_sdiff.mp l).2 (H.hub_mate hx B)

lemma quiet_margin (hn : ¬∃ u ∈ X, dist u x = s) (B : Base (active X D) x a) (f : ℝ) :
    2 ≤ lowMargin X D s t f x a := by
  have hc := lowReserve_le_cash X D s t f x a
  by_cases hx : x ∈ hubs X D
  · rw [lowMargin,lowCharge,H.no_pay_hub hx B,H.no_pay_hub hx B]
    have := H.quiet_reserve hn f a
    omega
  have hx' : x ∈ tipsD X D := mem_sdiff.mpr ⟨H.vx,hx⟩
  have hl := quiet_leaf (t:=t) hn hx' f a
  have hr := quiet_leaf (t:=t) hn hx' (-f) a
  rw [lowSide_rev] at hr
  have := lowReserve_eq X D s t f x a
  have := lowCost_eq X D s t f x a
  have := lowCost_eq X D s t f a x
  have := lowCharge_le X D s t f x a
  unfold lowMargin
  omega

lemma pull_either (hs : dist p q ≤ t) (B : Base (active X D) x a) (hu : u ∈ X)
    (h : dist u x = s) :
    LowPull X D s t e z p x q a u ∨ LowPull X D s t (-e) z q x p a u :=
  (H.middle_s hu h).symm.imp (fun k => ⟨H,B,hu,h,k,hs⟩)
    (fun k => ⟨H.rev,B,hu,h,k,(dist_comm ..).trans_le hs⟩)

lemma hub_quiet (hs : dist p q ≤ t) (h : x ∈ hubs X D) : ¬∃ u ∈ X, dist u x = s := by
  rintro ⟨u,hu,hux⟩
  obtain ⟨a,B⟩ := H.pins_paired.pair H.vx
  rcases H.pull_either hs B hu hux with F|F <;> exact (mem_sdiff.mp F.leaf).2 h

lemma margin_one (hs : dist p q ≤ t) (B : Base (active X D) x a) (hf : f^2=1) :
    1 ≤ lowMargin X D s t f x a := by
  by_cases h : ∃ u ∈ X, dist u x = s
  case neg => exact le_trans (by decide : 1 ≤ 2) (H.quiet_margin h B f)
  obtain ⟨u,hu,hux⟩ := h
  have k : 1 ≤ lowMargin X D s t e x a := by
    rcases H.pull_either hs B hu hux with F|F
    · exact F.margin_one
    rw [← lowMargin_flip]; exact F.margin_one
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans H.sign.symm) with rfl|rfl
  · exact k
  rw [lowMargin_flip];exact k

lemma margin_two (hs : dist p q ≤ t) (B : Base (active X D) x a) (hf : f^2=1)
    (hp : p ∈ outer X D s) (hq : q ∈ outer X D s) :
    2 ≤ lowMargin X D s t f x a := by
  by_cases h : ∃ u ∈ X, dist u x = s
  case neg => exact H.quiet_margin h B f
  obtain ⟨u,hu,hux⟩ := h
  have k : 2 ≤ lowMargin X D s t e x a := by
    rcases H.pull_either hs B hu hux with F|F
    · exact F.margin_two hp
    rw [← lowMargin_flip];exact F.margin_two hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans H.sign.symm) with rfl|rfl
  · exact k
  rw [lowMargin_flip];exact k

end LowArc
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def lowMid (X : Finset Pt) (D s t : ℝ) (z x : Pt) :=
  ∃ e p q, LowArc X D s t e z p x q

def lowBoth (X : Finset Pt) (D s t : ℝ) (z x : Pt) :=
  ∃ e p q, LowArc X D s t e z p x q ∧ p ∈ outer X D s ∧ q ∈ outer X D s

lemma LowArc.mid (H : LowArc X D s t e z p x q) : lowMid X D s t z x :=
  ⟨_,_,_,H⟩

lemma lowMid.pos (h : lowMid X D s t z x) : x ∈ active X D := by
  obtain ⟨_,_,_,H⟩ := h
  exact H.vx

lemma lowMid.hit (h : lowMid X D s t z x) : x ∈ lowOut X D s t z := by
  obtain ⟨_,_,_,H⟩ := h
  exact mem_lowOut.mpr ⟨H.hx,H.zx,H.unmet H.hz x⟩

lemma lowMid.only (h : lowMid X D s t z x) (k : lowMid X D s t y x) : z = y := by
  obtain ⟨_,_,_,H⟩ := h
  obtain ⟨_,_,_,K⟩ := k
  exact H.unique K.hz K.zx

lemma lowBoth.mid (h : lowBoth X D s t z x) : lowMid X D s t z x := by
  obtain ⟨_,_,_,H,_⟩ := h
  exact H.mid

lemma lowMid.extreme (h : lowMid X D s t z x) : lowExtreme X D s t z := by
  obtain ⟨_,_,_,H⟩ := h
  intro w hw hz a ha b hb e J
  have ht (v : Pt) (hv : v ∈ lastLayer X D s) : dist x v ≤ t :=
    (dist_comm ..).trans_le (H.small_rest (last_rest hv))
  have k := J.support H.tpos (mem_lowRest.mp ha).2.1.ge (mem_lowRest.mp hb).2.1.ge
    (mem_lowRest.mp hz).2.1.le (outer_ne_last H.hx hw).symm (H.small_rest (last_rest hw))
    ((dist_comm ..).trans H.zx).ge (ht _ (lowRest_sub ha)) (ht _ (lowRest_sub hb))
  exact k.1.not_ge (ht _ (lowRest_sub ha))

lemma lowMid.apart (hf : ¬LowTriangle X s) (B : Base (active X D) x a)
    (h : lowMid X D s t z x) (k : lowMid X D s t y a) : False := by
  obtain ⟨_,_,_,H⟩ := h
  obtain ⟨_,_,_,K⟩ := k
  obtain ⟨u,hu,hua⟩ := H.s_mate B
  obtain ⟨v,hv,hvx⟩ := K.s_mate B.flip
  have ha : a ∉ hubs X D := fun i => K.hub_quiet (K.short hf) i ⟨u,hu,hua⟩
  rcases H.pull_either (H.short hf) B hv hvx with F|F <;> exact ha F.fan.vu

lemma lowMid.one (hf : ¬LowTriangle X s) (B : Base (active X D) x a)
    (h : lowMid X D s t z x) (he : e^2=1) : 1 ≤ lowMargin X D s t e x a := by
  obtain ⟨_,_,_,H⟩ := h
  exact H.margin_one (H.short hf) B he

lemma lowBoth.two (hf : ¬LowTriangle X s) (B : Base (active X D) x a)
    (h : lowBoth X D s t z x) (he : e^2=1) : 2 ≤ lowMargin X D s t e x a := by
  obtain ⟨_,_,_,H,hp,hq⟩ := h
  exact H.margin_two (H.short hf) B he hp hq

lemma LowThird.odd_two (_G : LowThird X D s t) (hz : z ∈ lowOdd X D s t) :
    2 ≤ (lowOut X D s t z).card := by
  have h := (mem_filter.mp hz).2.1.trans_le (lowDue_le ..)
  rw [lowNeed,flagN_of (odd_unused hz)] at h
  have := lowShare_le X D s t z
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma acute (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t) :
    0 ≤ along z a b :=
  ray_acute hza.ge hzb.ge ((sq_cap (G.bound _ ha _ hb)).trans G.wide) G.tpos

lemma rays_ne (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hne : a ≠ b) : turn z a b ≠ 0 := by
  have h := (sq_cap (G.bound _ ha _ hb)).trans G.wide
  exact cone_ne hza hzb hne ((sq_lt_sq₀ dist_nonneg (by have := G.tpos;positivity)).mp
    (by linarith only [h,sq_pos_of_pos G.tpos]))

lemma triad (ha : a ∈ X) (hx : x ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : a ≠ x) (hab : a ≠ b) (hxb : x ≠ b) :
    ∃ e, MidRay e z a x b ∨ MidRay e z x b a ∨ MidRay e z b a x :=
  middle_three (G.rays_ne ha hx hza hzx hax) (G.rays_ne ha hb hza hzb hab)
    (G.rays_ne hx hb hzx hzb hxb) (G.acute ha hx hza hzx) (G.acute ha hb hza hzb)
    (G.acute hx hb hzx hzb)

lemma core_size (hz : z ∈ unused X D s) :
    (lowOut X D s t z).card ≤ ((lowOut X D s t z).filter (lowBoth X D s t z)).card + 2 := by
  let R := lowOut X D s t z
  have h : (R.filter fun x => ¬lowBoth X D s t z x).card ≤ 2 := by
    apply rays_two G.tpos (fun _ k => (mem_lowOut.mp (mem_filter.mp k).1).2.1)
      (fun _ k _ l => (sq_cap (G.bound _ (outer_X (lowOut_sub (mem_filter.mp k).1)) _
        (outer_X (lowOut_sub (mem_filter.mp l).1)))).trans G.wide)
    intro a ha x hx b hb e K
    obtain ⟨ha,za,_⟩ := mem_lowOut.mp (mem_filter.mp ha).1
    obtain ⟨hb,zb,_⟩ := mem_lowOut.mp (mem_filter.mp hb).1
    obtain ⟨hx',zx,_⟩ := mem_lowOut.mp (mem_filter.mp hx).1
    exact (mem_filter.mp hx).2 ⟨e,a,b,⟨G.toLowThird,hz,outer_X ha,hx',outer_X hb,za,zx,zb,K⟩,
      ha,hb⟩
  have k := card_filter_add_card_filter_not (s:=R) (lowBoth X D s t z)
  unfold R at h k
  omega

lemma inner_clean (hz : z ∈ unused X D s) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hw : w ∈ lowRest X D s t z)
    (H : MidRay e z a w b)
    (hu : u ∈ active X D) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  have h := G.unused_le hz (active_sub hu)
  have k := H.barrier G.tpos (mem_lowOut.mp ha).2.1.le (mem_lowOut.mp hb).2.1.le
    (mem_lowRest.mp hw).2.1.ge (active_ne_rest hu (last_rest (unused_last hz))).symm
    (h.trans G.lt.le) (by linarith only [h,G.tpos]) G.lt.le hua hub
  exact k.not_ge ((dist_comm ..).trans_le (G.rest_limit (last_rest (lowRest_sub hw))
    (active_sub hu)))

lemma outer_mid (hz : z ∈ unused X D s) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hp : p ∈ X) (hzp : dist z p = t)
    (H : MidRay e z a b p) : LowArc X D s t e z a b p :=
  ⟨G.toLowThird,hz,outer_X (lowOut_sub ha),lowOut_sub hb,hp,
    (mem_lowOut.mp ha).2.1,(mem_lowOut.mp hb).2.1,hzp,H⟩

end LowWide
end

section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma without_middle (hz : z ∈ lowOdd X D s t) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hw : w ∈ lowRest X D s t z)
    (H : MidRay e z a w b) : False := by
  have uz := odd_unused hz
  have ha' := lowOut_sub ha
  have hb' := lowOut_sub hb
  have za := (mem_lowOut.mp ha).2.1
  have zb := (mem_lowOut.mp hb).2.1
  have k := fun ⦃u : Pt⦄ => G.inner_clean uz ha hb hw H (u:=u)
  have aux (x : Pt) (hx : x ∈ X) (zx : dist z x = t) (ax : a ≠ x) (bx : b ≠ x) :
      MidRay e z a x b := by
    obtain ⟨f,F|F|F⟩ := G.triad (outer_X ha') hx (outer_X hb') za zx zb ax H.span.bc bx.symm
    · obtain rfl := H.span.sign_eq F.span H.sign F.sign
      exact F
    · have L := G.outer_mid uz ha hb hx zx F.rev
      obtain ⟨u,B⟩ := G.pins_paired.pair L.vx
      exact (k B.right (L.first_long B) (G.gap.le.trans_eq (G.base_pin B.flip).symm)).elim
    have L := G.outer_mid uz hb ha hx zx F
    obtain ⟨u,B⟩ := G.pins_paired.pair L.vx
    exact (k B.right (G.gap.le.trans_eq (G.base_pin B.flip).symm) (L.first_long B)).elim
  apply (mem_filter.mp hz).2.2
  refine ⟨?_,e,a,b,G.toLowThird,uz,ha',hb',za,zb,⟨w,hw⟩,fun x hx =>
    aux _ (last_X (lowRest_sub hx)) (mem_lowRest.mp hx).2.1
      (outer_ne_last ha' (lowRest_sub hx)) (outer_ne_last hb' (lowRest_sub hx))⟩
  have sub : lowOut X D s t z ⊆ ({a,b} : Finset Pt) := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    by_contra! hn
    have hp := outer_X (lowOut_sub hx)
    have hzp := (mem_lowOut.mp hx).2.1
    have L := G.outer_mid uz ha hx (outer_X hb') zb (aux x hp hzp hn.1.symm hn.2.symm)
    obtain ⟨u,B⟩ := G.pins_paired.pair L.vx
    exact k B.right (L.first_long B) (L.last_long B)
  exact (card_le_card sub).trans card_le_two

lemma beyond (hz : z ∈ lowOdd X D s t) (ha : a ∈ lowOut X D s t z)
    (hb : b ∈ lowOut X D s t z) (hw : w ∈ lowRest X D s t z)
    (hn : a ≠ b) (h : ¬lowMid X D s t z a) :
    ∃ e, LowArc X D s t e z a b w := by
  have ya := lowOut_sub ha
  have yb := lowOut_sub hb
  have yw := lowRest_sub hw
  have zw := (mem_lowRest.mp hw).2.1
  have m := odd_unused hz
  obtain ⟨f,F|F|F⟩ := G.triad (outer_X ya) (outer_X yb) (last_X yw)
    (mem_lowOut.mp ha).2.1 (mem_lowOut.mp hb).2.1 zw hn (outer_ne_last ya yw)
      (outer_ne_last yb yw)
  · exact ⟨f,G.outer_mid m ha hb (last_X yw) zw F⟩
  · exact (G.without_middle hz hb ha hw F).elim
  exact (h (G.outer_mid m hb ha (last_X yw) zw F.rev).mid).elim

end LowWide
end

section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma one_rest (hz : z ∈ lowOdd X D s t) (ha : a ∈ lowOut X D s t z)
    (h : ¬lowMid X D s t z a) : (lowRest X D s t z).card ≤ 1 := by
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (G.odd_two hz) a
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hn
  obtain ⟨e,F⟩ := G.beyond hz ha hb hx hba.symm h
  obtain ⟨f,L⟩ := G.beyond hz ha hb hy hba.symm h
  obtain rfl := F.ray.left.sign_eq L.ray.left F.sign L.sign
  obtain ⟨u,B⟩ := G.pins_paired.pair F.vx
  have hu := active_sub B.right
  have hnz := (active_ne_rest B.right (last_rest F.tz)).symm
  have hm := G.unused_le F.hz hu
  have hxu : dist u x ≤ s := (dist_comm ..).trans_le
    (G.rest_limit (last_rest (lowRest_sub hx)) hu)
  have hyu : dist u y ≤ s := (dist_comm ..).trans_le
    (G.rest_limit (last_rest (lowRest_sub hy)) hu)
  have ub := G.gap.le.trans_eq (G.base_pin B.flip).symm
  obtain ⟨g,K|K|K⟩ := G.triad F.hx' F.hq L.hq F.zx F.zq L.zq
    F.ray.right.bc L.ray.right.bc hn
  · exact (K.barrier G.tpos F.zx.le L.zq.le F.zq.ge hnz (hm.trans G.lt.le)
      (by linarith only [hm,G.tpos]) G.lt.le ub (L.last_long B)).not_ge hxu
  · exact (K.barrier G.tpos F.zq.le F.zx.le L.zq.ge hnz (hm.trans G.lt.le)
      (by linarith only [hm,G.tpos]) G.lt.le (F.last_long B) ub).not_ge hyu
  obtain rfl := F.ray.right.sign_eq K.right F.sign K.sign
  exact L.ray.right.skew K.left

lemma mid_size (hz : z ∈ lowOdd X D s t) :
    (lowOut X D s t z).card + lowShare X D s t z ≤
      ((lowOut X D s t z).filter (lowMid X D s t z)).card + 2 := by
  let R := lowOut X D s t z
  let P := lowMid X D s t z
  by_cases h : (lowRest X D s t z).Nonempty
  case neg =>
    rw [lowShare_empty (not_nonempty_iff_eq_empty.mp h),add_zero]
    exact (G.core_size (odd_unused hz)).trans
      (Nat.add_le_add_right (card_le_card (show (R.filter (lowBoth X D s t z)) ⊆ R.filter P from
          fun _ k => mem_filter.mpr ⟨(mem_filter.mp k).1,(mem_filter.mp k).2.mid⟩)) _)
  obtain ⟨w,hw⟩ := h
  have k := card_filter_add_card_filter_not (s:=R) P
  change R.card + lowShare X D s t z ≤ (R.filter P).card + 2
  by_cases hn : (R.filter fun a => ¬P a).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at k
    have := lowShare_le X D s t z
    omega
  obtain ⟨a,ha⟩ := hn
  obtain ⟨ha,nh⟩ := mem_filter.mp ha
  have l : (R.filter fun a => ¬P a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hne
    obtain ⟨hi,ni⟩ := mem_filter.mp hi
    obtain ⟨hj,nj⟩ := mem_filter.mp hj
    obtain ⟨_,J⟩ := G.beyond hz hi hj hw hne ni
    exact nj J.mid
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (G.odd_two hz) a
  obtain ⟨_,J⟩ := G.beyond hz ha hb hw hba.symm nh
  have := G.one_rest hz ha nh
  rw [lowShare,if_pos J.mid.extreme]
  omega

end LowWide
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def lowValue (X : Finset Pt) (D s t : ℝ) (z x : Pt) :=
  flagN (lowMid X D s t z x) + flagN (lowBoth X D s t z x)

def lowGain (X : Finset Pt) (D s t : ℝ) (x : Pt) :=
  ∑ z ∈ lowOdd X D s t, lowValue X D s t z x

lemma lowValue_off (h : ¬lowMid X D s t z x) : lowValue X D s t z x = 0 := by
  rw [lowValue,flagN_off h,flagN_off (show ¬lowBoth X D s t z x from fun k => h k.mid), add_zero]

lemma lowGain_off (h : ¬∃ z ∈ lowOdd X D s t, lowMid X D s t z x) :
    lowGain X D s t x = 0 :=
  sum_eq_zero fun z hz => lowValue_off fun k => h ⟨z,hz,k⟩

lemma lowGain_on (hz : z ∈ lowOdd X D s t) (h : lowMid X D s t z x) :
    lowGain X D s t x = lowValue X D s t z x :=
  sum_eq_single_of_mem z hz fun _ _ hn => lowValue_off fun k => hn (k.only h)

lemma LowWide.value_bound (G : LowWide X D s t) (hz : z ∈ lowOdd X D s t) :
    lowDue X D s t z ≤ ∑ x ∈ active X D, lowValue X D s t z x := by
  have h₁ := G.mid_size hz
  have h₂ := G.core_size (odd_unused hz)
  have h₃ : ((lowOut X D s t z).filter (lowMid X D s t z)).card ≤
      ((active X D).filter (lowMid X D s t z)).card :=
    card_le_card fun _ k => mem_filter.mpr ⟨(mem_filter.mp k).2.pos,(mem_filter.mp k).2⟩
  have h₄ : ((lowOut X D s t z).filter (lowBoth X D s t z)).card ≤
      ((active X D).filter (lowBoth X D s t z)).card :=
    card_le_card fun _ k => mem_filter.mpr ⟨(mem_filter.mp k).2.mid.pos,(mem_filter.mp k).2⟩
  apply (lowDue_le ..).trans
  unfold lowValue
  rw [sum_add_distrib,flags_card,flags_card,lowNeed,flagN_of (odd_unused hz)]
  omega

lemma LowWide.gain_sum (G : LowWide X D s t) :
    lowOddBill X D s t ≤ ∑ x ∈ active X D, lowGain X D s t x := by
  unfold lowGain
  rw [sum_comm]
  exact sum_le_sum fun _ h => G.value_bound h

lemma LowThird.fst_sum (G : LowThird X D s t) (g : Pt → ℕ) :
    (∑ x ∈ active X D, g x) ≤ ∑ m ∈ bases (active X D), g m.1 := by
  rw [bases,sum_filter,sum_product]
  apply sum_le_sum
  intro a ha
  obtain ⟨b,B⟩ := G.pins_paired.pair ha
  exact le_trans (by rw [if_pos B]) (single_le_sum
    (f:=fun u => if Base (active X D) a u then g a else 0) (fun _ _ => Nat.zero_le _) B.right)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowWide
variable (G : LowWide X D s t)
include G

lemma gain_one (B : Base (active X D) x a) (he : e^2 = 1) :
    lowGain X D s t x ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowMid X D s t z x
  case neg =>
    rw [lowGain_off h]
    exact Nat.zero_le _
  obtain ⟨z,hz,H⟩ := h
  rw [lowGain_on hz H, lowValue, flagN_of H]
  by_cases k : lowBoth X D s t z x
  · rw [flagN_of k]
    exact k.two G.free B he
  rw [flagN_off k,add_zero]
  exact H.one G.free B he

lemma gains (B : Base (active X D) x a) (he : e^2 = 1) :
    lowGain X D s t x + lowGain X D s t a ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowMid X D s t z x
  case neg =>
    rw [lowGain_off h, zero_add, lowMargin_swap G.toLowThird e a x]
    exact G.gain_one B.flip he
  obtain ⟨z,_,H⟩ := h
  have k : ¬∃ y ∈ lowOdd X D s t, lowMid X D s t y a := by
    rintro ⟨y,_,K⟩
    exact lowMid.apart G.free B H K
  rw [lowGain_off k,add_zero]
  exact G.gain_one B he

lemma impossible : False := by
  have he : (1:ℝ)^2=1 := by norm_num
  let g := lowGain X D s t
  have k : (∑ m ∈ bases (active X D), (g m.1 + g m.2)) ≤
      ∑ m ∈ bases (active X D), lowMargin X D s t 1 m.1 m.2 :=
    sum_le_sum fun _ h => G.gains (mem_bases.mp h) he
  have u : (∑ m ∈ bases (active X D), g m.2) = ∑ m ∈ bases (active X D), g m.1 :=
    bases_swap (active X D) (fun m => g m.1)
  rw [sum_add_distrib,u] at k
  have h := G.gain_sum.trans (G.fst_sum g)
  have := G.after_ends he
  omega

end LowWide

lemma LowThird.three_or_less (G : LowThird X D s t) : components X D ≤ 3 :=
  Nat.le_of_not_gt fun h => (G.wide_of_four h).impossible
end

section
namespace PairedGap
variable (J : PairedGap D s a b p q)
include J

lemma circle_four (hza : dist z a = t) (hzp : dist z p = t)
    (hzb : dist z b ≤ t) (hzq : dist z q ≤ t) :
    dist z b = t ∧ dist z q = t := by
  let F := ruler J.ne
  obtain ⟨hp,hq,kv,_⟩ := J.coordinates F
  have k₁ := F.difference z
  have k₂ := F.metric z p
  have k₃ := F.metric z q
  rw [dist_comm a z,dist_comm b z,hza] at k₁
  rw [hq,kv] at k₃
  rw [hzp] at k₂
  have hp' := dist_pos.mpr J.ne
  have h₁ : 0 ≤ F.u z :=
    nonneg_of_mul_nonneg_right (by linarith only [k₁,sq_cap hzb] :
      0 ≤ 2*dist a b*F.u z) (by positivity)
  have k₄ : F.u z = 0 := h₁.eq_or_lt.elim Eq.symm fun h =>
    (show False by linarith only [k₂,k₃,sq_cap hzq,mul_pos h hp]).elim
  rw [k₄] at k₁ k₂ k₃
  exact ⟨(sq_eq_sq₀ dist_nonneg (dist_nonneg.trans hzb)).mp (by linarith only [k₁]),
    (sq_eq_sq₀ dist_nonneg (dist_nonneg.trans hzb)).mp (by linarith only [k₂,k₃])⟩

lemma circle_identity (hza : dist z a = t) (hzp : dist z p = t)
    (hzb : dist z b = t) :
    (4*t^2-D^2)*s^2=t^2*(dist a b-dist p q)^2 := by
  let F := ruler J.ne
  obtain ⟨_,_,_,k,h,hv,_⟩ := J.coordinates F
  have ha := F.metric z a
  have hb := F.metric z p
  have hu := F.midpoint J.ne (hza.trans hzb.symm)
  rw [hu,F.left,F.start,hza] at ha
  rw [hu,hzp] at hb
  rw [← h]
  have he : 2*F.v z*F.v p = F.v p^2+F.u p^2-(dist a b/2)^2 := by
    linarith only [ha,hb]
  have hd : D^2=(dist a b/2+F.u p)^2+F.v p^2 := by linarith only [hv,k]
  rw [hd,← hv]
  linarith only [congrArg (fun a : ℝ => a^2) he,congrArg (fun u => 4*(F.v p)^2*u) ha]

end PairedGap
end

section
lemma PairedGap.circle_large (J : PairedGap D s a b p q)
    (hza : dist z a = t) (hzp : dist z p = t) (hzb : dist z b = t)
    (h : t < s) (hab : dist a b ≤ t) (hpq : dist p q ≤ t) :
    11*t^2 < 3*D^2 := by
  have he := J.circle_identity hza hzp hzb
  have hp := sq_pos_of_pos J.pos
  have ht : 0 < t := (dist_pos.mpr J.ne).trans_le hab
  have h₁ : (dist a b-dist p q)^2 ≤ t^2 - dist a b * dist p q := by
    rcases le_total (dist a b) (dist p q) with k|k
    · linarith only [sq_cap hpq,mul_le_mul_of_nonneg_left k (dist_nonneg (x:=a) (y:=b))]
    linarith only [sq_cap hab,mul_le_mul_of_nonneg_right k (dist_nonneg (x:=p) (y:=q))]
  have h₂ : (dist a b-dist p q)^2 < s^2 := by
    linarith only [h₁,(sq_lt_sq₀ ht.le J.pos.le).mpr h,
      mul_nonneg (dist_nonneg (x:=a) (y:=b)) (dist_nonneg (x:=p) (y:=q))]
  have h₃ : 3*t^2 < D^2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [he,mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos ht)]
  have h₄ : 3*(dist a b-dist p q)^2 < s^2 := by
    linarith only [h₁,h₃,J.product,
      mul_nonneg (dist_nonneg (x:=a) (y:=b)) (dist_nonneg (x:=p) (y:=q))]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,mul_lt_mul_of_pos_left h₄ (sq_pos_of_pos ht)]

lemma LowThird.circle_short (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (hab : dist a b = D) (hza : dist z a = t) (hzb : dist z b = t)
    (h : 11*t^2 < 3*D^2) (hxa : dist x a ≤ t) (hxb : dist x b ≤ t)
    (hy : y ∈ X) : dist x y < s := by
  have k := four_le a b z x
  rw [hab,dist_comm a z,dist_comm b z,hza,hzb,dist_comm a x,dist_comm b x] at k
  have h₁ : 3 * dist x z^2 < t^2 := by
    rw [dist_comm x z]
    linarith only [k,sq_cap hxa,sq_cap hxb,h]
  have h₂ : dist x z + t < s := by
    apply (sq_lt_sq₀ (add_nonneg dist_nonneg G.tpos.le) G.positive.le).mp
    linarith only [sq_nonneg (2*dist x z-t),h₁,G.length,h,sq_nonneg t]
  exact (dist_triangle x z y).trans_lt
    ((add_le_add le_rfl (G.unused_le hz hy)).trans_lt h₂)
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

omit G in
lemma bare_tip (hh : hubs X D = ∅) (ha : a ∈ active X D) : a ∈ tipsD X D :=
  mem_sdiff.mpr ⟨ha,by simp [hh]⟩

lemma hits_edge (hz : z ∈ unused X D s) (B : Base (active X D) a b)
    (hza : dist z a = t) (hzb : dist z b = t) (h : 11*t^2 < 3*D^2)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : s ≤ dist x y) :
    s ≤ dist x a ∨ s ≤ dist x b := by
  by_contra! k
  exact hxy.not_gt (G.circle_short hz (G.base_pin B) hza hzb h
    (G.cap_t hx (active_sub B.left) k.1) (G.cap_t hx (active_sub B.right) k.2) hy)

lemma rim_meets (hh : hubs X D = ∅) (hj : 3 ≤ components X D)
    (hz : z ∈ unused X D s) (h : 11*t^2 < 3*D^2)
    (k : ∀ x ∈ active X D, dist z x = t) (hw : w ∈ rim X D s) : False := by
  let V := active X D
  let E := shell V w s
  have sub : E ⊆ V := shell_sub
  have hE : E.card ≤ 2 := G.rest_two (rim_sub hw)
  obtain ⟨y,hy,hwy⟩ := active_support (mem_rim.mp hw).2
  have h₁ : distMult (V \ E) D = 0 := by
    apply empty_mult G.pos
    intro a ha b hb hab
    obtain ⟨ha,na⟩ := mem_sdiff.mp ha
    obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
    rcases G.hits_edge hz (G.pin_base (active_sub ha) (active_sub hb) hab) (k _ ha) (k _ hb)
        h (rim_subset hw) (active_sub hy) hwy.ge with l|l
    · exact na (mem_shell.mpr ⟨ha,(G.rest_limit (rim_sub hw) (active_sub ha)).antisymm l⟩)
    exact nb (mem_shell.mpr ⟨hb,(G.rest_limit (rim_sub hw) (active_sub hb)).antisymm l⟩)
  have h₂ : betweenCount E V D = E.card := by
    calc
      _ = ∑ _ ∈ E, 1 := sum_congr rfl fun _ ha => by
        unfold V
        rw [shell_active (active_sub (sub ha)),tipsD_one (bare_tip hh (sub ha))]
      _ = E.card := by simp
  have h₃ := between_sum V E E D sub
  rw [between_comm V E,between_comm (V \ E) E,between_self _ G.pos] at h₃
  have h₄ := split_mult sub G.pos
  unfold V at h₁ h₂ h₃ h₄
  rw [active_eq] at h₄
  have := G.bare_size hh
  have := G.component_edges
  omega

end LowThird
end

section
structure LowDiameter (X : Finset Pt) (D s t : ℝ) (z a b : Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  A : Base (active X D) a b
  za : dist z a = t
  zb : dist z b = t

namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma rev : LowDiameter X D s t z b a := ⟨F.toLowThird,F.hz,F.A.flip,F.zb,F.za⟩
lemma ha : a ∈ X := active_sub F.A.left
lemma hb : b ∈ X := active_sub F.A.right
lemma ab : dist a b = D := F.base_pin F.A
lemma ba : dist b a = D := F.base_pin F.A.flip

lemma gap_pair (B : Base (active X D) p q) (haq : dist a q = s)
    (hbp : dist b p = s) : PairedGap D s a p b q := by
  have hp := active_sub B.left
  have hq := active_sub B.right
  exact ⟨F.positive,F.gap,fun k => F.gap.ne (hbp.symm.trans (k ▸ F.ba)),F.ab,
    F.base_pin B,haq,(dist_comm ..).trans hbp,
    (F.mixed F.hb F.ha hp F.ba hbp).trans F.lt.le,
    (F.mixed F.ha F.hb hq F.ab haq).trans F.lt.le⟩

lemma sync (B : Base (active X D) p q) (haq : dist a q = s)
    (hbp : dist b p = s) : LowDiameter X D s t z p q := by
  obtain ⟨h,k⟩ := (F.gap_pair B haq hbp).circle_four F.za F.zb
    (F.unused_le F.hz (active_sub B.left)) (F.unused_le F.hz (active_sub B.right))
  exact ⟨F.toLowThird,F.hz,B,h,k⟩

lemma wide_circle (B : Base (active X D) p q) (haq : dist a q = s)
    (hbp : dist b p = s) : 11*t^2 < 3*D^2 :=
  (F.gap_pair B haq hbp).circle_large F.za F.zb (F.sync B haq hbp).za F.lt
    (F.mixed F.hb F.ha (active_sub B.left) F.ba hbp)
    (F.mixed F.ha F.hb (active_sub B.right) F.ab haq)

lemma access (h : 11*t^2 < 3*D^2) (hx : x ∈ outer X D s) :
    s ≤ dist a x ∨ s ≤ dist b x := by
  rw [dist_comm a x,dist_comm b x]
  rcases mem_union.mp hx with k|k
  · obtain ⟨y,hy,hxy⟩ := active_support k
    exact F.hits_edge F.hz F.A F.za F.zb h (active_sub k) (active_sub hy)
      (F.gap.le.trans_eq hxy.symm)
  obtain ⟨y,hy,hxy⟩ := active_support k
  exact F.hits_edge F.hz F.A F.za F.zb h (inner_X k) (inner_X hy) hxy.ge

end LowDiameter
end

section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma sides (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D)
    (hx : x ∈ outer X D s) (ka : x ≠ a) (kb : x ≠ b) :
    dist a x = s ∨ dist b x = s :=
  (F.access h hx).imp
    (fun k => (F.cap _ F.ha _ (outer_X hx)
      (fun g => kb (tipsD_unique ha (outer_X hx) F.hb g F.ab))).antisymm k)
    (fun k => (F.cap _ F.hb _ (outer_X hx)
      (fun g => ka (tipsD_unique hb (outer_X hx) F.ha g F.ba))).antisymm k)

lemma six (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D) :
    (outer X D s).card ≤ 6 := by
  let C := outer X D s
  have sub : C ⊆ {a,b} ∪ shell C a s ∪ shell C b s := by
    intro x hx
    simp only [mem_union,mem_insert,mem_singleton,mem_shell]
    by_cases ka : x = a
    · exact .inl (.inl (.inl ka))
    by_cases kb : x = b
    · exact .inl (.inl (.inr kb))
    exact (F.sides h ha hb hx ka kb).elim (fun k => .inl (.inr ⟨hx,k⟩))
      (fun k => .inr ⟨hx,k⟩)
  apply (card_le_card sub).trans
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add card_le_two (F.outer_s F.A.left)))
    (F.outer_s F.A.right))

lemma all_pin (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D)
    (hx : x ∈ active X D) : dist z x = t := by
  obtain ⟨y,B⟩ := F.pins_paired.pair hx
  by_cases ka : x = a
  · rw [ka,F.za]
  by_cases kb : x = b
  · rw [kb,F.zb]
  have ia : y ≠ a := by
    rintro rfl
    exact kb (tipsD_unique ha (active_sub hx) F.hb (F.base_pin B.flip) F.ab)
  have ib : y ≠ b := by
    rintro rfl
    exact ka (tipsD_unique hb (active_sub hx) F.ha (F.base_pin B.flip) F.ba)
  have h₁ := F.sides h ha hb (pin_outer hx) ka kb
  have h₂ := F.sides h ha hb (pin_outer B.right) ia ib
  have aux {w : Pt} (hw : w ∈ X) (p : dist w x = s) (q : dist w y = s) : False :=
    F.lt.not_ge (((dist_comm ..).trans q).symm.trans_le
      (F.mixed (active_sub hx) (active_sub B.right) hw (F.base_pin B) ((dist_comm ..).trans p)))
  rcases h₁ with k|k
  · exact (F.sync B.flip k (h₂.resolve_left (aux F.ha k))).zb
  exact (F.sync B (h₂.resolve_right (aux F.hb k)) k).za

end LowDiameter
end

section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma narrow_impossible (h : 11*t^2 < 3*D^2) (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D) :
    False := by
  have h₁ := F.six h ha hb
  rw [outer_card] at h₁
  have h₂ := F.hub_bound
  have h₃ := F.two_components
  have h₄ : 3 ≤ components X D := F.room.resolve_right (by omega)
  have hh : hubs X D = ∅ := card_eq_zero.mp (by omega)
  have hr : rim X D s = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hw => F.rim_meets hh h₄ F.hz h (fun _ hx => F.all_pin h ha hb hx) hw
  have h₅ := card_le_card (show singleEnd X D s ⊆ rim X D s from single_sub)
  rw [hr,card_empty] at h₅
  have := F.unused_lt
  have := point_sum X D s
  have := F.toBad.nine
  omega

lemma no_gap (ha : a ∈ tipsD X D) (hb : b ∈ tipsD X D)
    (B : Base (active X D) p q) (haq : dist a q = s) (hbp : dist b p = s) : False :=
  F.narrow_impossible (F.wide_circle B haq hbp) ha hb

lemma no_next (hp : p ∈ tipsD X D) (hq : q ∈ tipsD X D)
    (B : Base (active X D) p q) (haq : dist a q = s) (hbp : dist b p = s) : False :=
  (F.sync B haq hbp).no_gap hp hq F.A ((dist_comm ..).trans hbp) ((dist_comm ..).trans haq)

lemma no_step (G : TightLow X D s t) (J : Jump (outer X D s) e a p b q)
    (hp : p ∈ tipsD X D) (hq : q ∈ tipsD X D) : False :=
  F.no_next hp hq ((F.base_outer (tipsD_sub hp)).mp J.finish.toBase)
    (G.marked J.swap F.A.right) (G.marked J F.A.left)

end LowDiameter
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
structure LowIsle (X : Finset Pt) (D : ℝ) (p q : Pt) : Prop
    extends Base (active X D) p q where
  hp : p ∈ tipsD X D
  hq : q ∈ tipsD X D

def lowApart (a b p q : Pt) := a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q

lemma lowApart.swap (h : lowApart a b p q) : lowApart b a p q :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
lemma lowApart.flip (h : lowApart a b p q) : lowApart a b q p :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
lemma lowApart.rev (h : lowApart a b p q) : lowApart p q a b :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

lemma LowIsle.rev (F : LowIsle X D p q) : LowIsle X D q p :=
  ⟨F.toBase.flip,F.hq,F.hp⟩

lemma LowThird.other_isle (G : LowThird X D s t) (B : Base (active X D) a b) :
    ∃ p q, LowIsle X D p q ∧ lowApart a b p q := by
  let E := links (tipsD X D) (tipsD X D) D
  have h : ¬ E ⊆ {(a,b),(b,a)} := by
    intro sub
    have k : E.card ≤ 2 := (card_le_card sub).trans card_le_two
    unfold E at k
    rw [links_twice _ G.pos] at k
    have := G.two_isolated
    unfold isolatedD at this
    omega
  obtain ⟨⟨p,q⟩,hm,hn⟩ := not_subset.mp h
  obtain ⟨hp,hq,hpq⟩ := mem_links.mp hm
  change p ∈ tipsD X D at hp
  change q ∈ tipsD X D at hq
  change dist p q = D at hpq
  have hx := active_sub (tipsD_sub hp)
  have hy := active_sub (tipsD_sub hq)
  have hqp := (dist_comm q p).trans hpq
  refine ⟨p,q,⟨G.pin_base hx hy hpq,hp,hq⟩,?_,?_,?_,?_⟩
  · intro e
    subst p
    exact hn (mem_insert.mpr (.inl (Prod.ext rfl (tipsD_unique hp hy (active_sub B.right)
      hpq (G.base_pin B)))))
  · intro e
    subst q
    exact hn (mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext
      (tipsD_unique hq hx (active_sub B.right) hqp (G.base_pin B)) rfl))))
  · intro e
    subst p
    exact hn (mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext rfl
      (tipsD_unique hp hy (active_sub B.left) hpq (G.base_pin B.flip))))))
  intro e
  subst q
  exact hn (mem_insert.mpr (.inl (Prod.ext (tipsD_unique hq hx (active_sub B.left)
    hqp (G.base_pin B.flip)) rfl)))

lemma LowThird.tight_or_bare (G : LowThird X D s t) :
    TightLow X D s t ∨ (hubs X D = ∅ ∧ components X D = 3 ∧ (unused X D s).card = 1) := by
  by_cases h : isolatedD X D ≤ (unused X D s).card + 1
  · exact .inl ⟨G,h⟩
  have := G.isolated_bound
  have := G.three_or_less
  have := card_pos.mpr G.some_unused
  exact .inr ⟨not_nonempty_iff_eq_empty.mp fun k => by have := G.isolated_lt k;omega,
    by omega,by omega⟩
end

section
def lowFront (X : Finset Pt) (D s : ℝ) (a c p q : Pt) : Prop :=
  ∃ e, Jump (outer X D s) e a p c q ∨ Jump (outer X D s) e a q c p

lemma lowFront.swap (H : lowFront X D s a c p q) : lowFront X D s c a p q := by
  obtain ⟨e,J⟩ := H
  exact ⟨e,J.symm.imp Jump.swap Jump.swap⟩

lemma lowFront.flip (H : lowFront X D s a c p q) : lowFront X D s a c q p := by
  obtain ⟨e,J⟩ := H
  exact ⟨e,J.symm⟩

lemma lowFront.edge (H : lowFront X D s a c p q) (G : Top X D s)
    (ha : a ∈ active X D) : Base (active X D) a c := by
  obtain ⟨_,J|J⟩ := H <;> exact (G.base_outer ha).mp J.start.toBase

lemma lowFront.leaf (H : lowFront X D s a c p q) (G : Top X D s)
    (ha : a ∈ hubs X D) : c ∈ tipsD X D := by
  obtain ⟨_,J|J⟩ := H <;> exact G.seam_leaf ((G.seam_outer (hubs_pin ha)).mp J.seam) ha

lemma lowFront.unique (H : lowFront X D s a c p q) (K : lowFront X D s a c x y)
    (G : Top X D s) (ha : a ∈ hubs X D) (h : lowApart p q x y) : False := by
  obtain ⟨_,J|J⟩ := H <;> obtain ⟨_,L|L⟩ := K
  · exact h.1 (G.matched_jump L ha J).1
  · exact h.2.1 (G.matched_jump L ha J).1
  · exact h.2.2.1 (G.matched_jump L ha J).1
  exact h.2.2.2 (G.matched_jump L ha J).1

lemma LowDiameter.no_front (F : LowDiameter X D s t z a b) (G : TightLow X D s t)
    (L : LowIsle X D p q) (H : lowFront X D s a b p q) : False := by
  obtain ⟨_,J|J⟩ := H
  · exact F.no_step G J L.hp L.hq
  exact F.no_step G J L.hq L.hp

lemma Top.isle_jump (G : Top X D s) (K : LowIsle X D p q)
    (ha : a ∈ active X D) (hap : dist a p = s) :
    ∃ c, lowFront X D s a c p q := by
  rcases G.outer_cover K.left (pin_outer ha) ((dist_comm ..).trans hap) with
    ⟨u,v,F⟩|⟨e,b,c,J⟩
  · have hb := tipsD_unique K.hp F.ha (active_sub K.right) ((dist_comm ..).trans F.ax)
      (G.base_pin K.toBase)
    subst u
    exact (F.xb (tipsD_unique K.hq F.hx F.hb F.ax F.ab)).elim
  have kb : b = q := tipsD_unique K.hp (outer_X J.edge.left) (active_sub K.right)
    (G.outer_D K.left J.start.toBase.flip) (G.base_pin K.toBase)
  subst b
  exact ⟨c,-e,.inr J.rev⟩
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

lemma to_isle (L : LowIsle X D p q) (ha : a ∈ active X D) (_h₁ : a ≠ p) (h₂ : a ≠ q)
    (hn : ¬∃ c, lowFront X D s a c p q) : dist a p ≤ t := by
  apply G.cap_t (active_sub ha) (active_sub L.left)
  apply lt_of_le_of_ne
  · exact G.cap _ (active_sub ha) _ (active_sub L.left) fun k =>
      h₂ (tipsD_unique L.hp (active_sub ha) (active_sub L.right)
        ((dist_comm ..).trans k) (G.base_pin L.toBase))
  exact fun h => hn (G.isle_jump L ha h)

lemma thin_front (h : 2*t^2 < D^2) (B : Base (active X D) a b)
    (L : LowIsle X D p q) (k : lowApart a b p q) :
    (∃ c, lowFront X D s a c p q) ∨ (∃ c, lowFront X D s b c p q) := by
  by_contra! hn
  have hl : ¬∃ c, lowFront X D s a c p q := fun ⟨c,F⟩ => hn.1 c F
  have hr : ¬∃ c, lowFront X D s b c p q := fun ⟨c,F⟩ => hn.2 c F
  have h₁ := G.to_isle L B.left k.1 k.2.1 hl
  have h₂ := G.to_isle L.rev B.left k.2.1 k.1 (fun ⟨c,F⟩ => hl ⟨c,F.flip⟩)
  have h₃ := G.to_isle L B.right k.2.2.1 k.2.2.2 hr
  have h₄ := G.to_isle L.rev B.right k.2.2.2 k.2.2.1 (fun ⟨c,F⟩ => hr ⟨c,F.flip⟩)
  have k₁ := four_le a b p q
  rw [G.base_pin B,G.base_pin L.toBase] at k₁
  linarith only [h,k₁,sq_cap h₁,sq_cap h₂,sq_cap h₃,sq_cap h₄]

lemma front_leaf (h : 2*t^2 < D^2) (B : Base (active X D) a b) (hb : b ∈ tipsD X D)
    (L : LowIsle X D p q) (k : lowApart a b p q) :
    ∃ c, lowFront X D s a c p q := by
  rcases G.thin_front h B L k with g|⟨c,g⟩
  · exact g
  have E := g.edge G.toTop B.right
  have hc := tipsD_unique hb (active_sub E.right) (active_sub B.left)
    (G.base_pin E) (G.base_pin B.flip)
  subst c
  exact ⟨b,g.swap⟩

end LowThird
end

section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma hub_away (ha : a ∈ hubs X D) (K : LowIsle X D p q) :
    lowApart a b p q := by
  have hl : a ≠ p := fun h => (mem_sdiff.mp K.hp).2 (h ▸ ha)
  have hr : a ≠ q := fun h => (mem_sdiff.mp K.hq).2 (h ▸ ha)
  refine ⟨hl,hr,?_,?_⟩
  · intro h
    subst p
    exact hr (tipsD_unique K.hp F.ha (active_sub K.right) F.ba (F.base_pin K.toBase))
  intro h
  subst q
  exact hl (tipsD_unique K.hq F.ha (active_sub K.left) F.ba (F.base_pin K.toBase.flip))

lemma no_hub_front (h : 2*t^2 < D^2) (G : TightLow X D s t) (L : LowIsle X D p q)
    (H : lowFront X D s a c p q) : False := by
  have hn : b ≠ c := fun k => F.no_front G L (k ▸ H)
  have B := H.edge F.toTop F.A.left
  have ha := hub_of F.ha F.hb (active_sub B.right) hn F.ab (F.base_pin B)
  have hc := H.leaf F.toTop ha
  obtain ⟨x,y,K,l⟩ := F.other_isle L.toBase
  have k₁ := F.hub_away ha K
  have k₂ : lowApart a c x y := by
    refine ⟨k₁.1,k₁.2.1,?_,?_⟩
    · intro he
      subst x
      exact k₁.2.1 (tipsD_unique K.hp F.ha (active_sub K.right)
        (F.base_pin B.flip) (F.base_pin K.toBase))
    intro he
    subst y
    exact k₁.1 (tipsD_unique K.hq F.ha (active_sub K.left)
      (F.base_pin B.flip) (F.base_pin K.toBase.flip))
  obtain ⟨d,P⟩ := F.front_leaf h B hc K k₂
  have E := P.edge F.toTop F.A.left
  have hcd : c ≠ d := fun k => H.unique (k.symm ▸ P) F.toTop ha l
  have hbd : b ≠ d := fun k => F.no_front G K (k ▸ P)
  have h₁ : b ∈ shell X a D := mem_shell.mpr ⟨F.hb,F.ab⟩
  have h₂ : c ∈ shell X a D := mem_shell.mpr ⟨active_sub B.right,F.base_pin B⟩
  have h₃ : d ∈ shell X a D := mem_shell.mpr ⟨active_sub E.right,F.base_pin E⟩
  have := card_erase_add_one h₁
  have hl := G.degree F.ha
  exact hcd (card_le_one.mp (show ((shell X a D).erase b).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨hn.symm,h₂⟩) _ (mem_erase.mpr ⟨hbd.symm,h₃⟩))

lemma no_tight (h : 2*t^2 < D^2) (G : TightLow X D s t) : False := by
  obtain ⟨p,q,K,k⟩ := F.other_isle F.A
  rcases F.thin_front h F.A K k with ⟨c,H⟩|⟨c,H⟩
  · exact F.no_hub_front h G K H
  exact F.rev.no_hub_front h G K H

end LowDiameter
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma miss_le (he : e^2=1) : missVV X D s e + missVR X D s e ≤ 1 := by
  have := G.isolation he
  have := G.isolated_bound
  have := G.three_or_less
  have := card_pos.mpr G.some_unused
  omega

lemma unmarked (he : e^2=1) (hB : B = active X D ∨ B = innerEnds X D s) :
    (jumps (outer X D s) e (active X D) B \
      markedSteps (outer X D s) e s (active X D) B).card ≤ 1 := by
  have h := G.miss_le he
  unfold missVV missVR at h
  rw [card_sdiff_of_subset markedSteps_sub]
  have l := G.cross_bound e B
  rcases hB with rfl|rfl
  · have := G.vv_count he
    unfold openSteps at h
    omega
  have k := (card_le_card (G.vr_cover he)).trans (card_union_le _ _)
  rw [links_card] at k
  have hh : (crosses X D s (-e) (innerEnds X D s)).card ≤ (borderSteps X D s e).card := by
    rw [G.border_rev he]
    exact (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  unfold borderSteps at h hh
  omega

lemma mark_pair (J : Jump (outer X D s) e a p b q) (K : Jump (outer X D s) e x u y v)
    (ha : a ∈ active X D) (hx : x ∈ active X D) (hp : p ∈ B) (hu : u ∈ B)
    (hB : B = active X D ∨ B = innerEnds X D s) (hn : a ≠ x) :
    dist b p = s ∨ dist y u = s := by
  by_contra! h
  have aux {a b p q : Pt} (L : Jump (outer X D s) e a p b q)
      (h₁ : a ∈ active X D) (h₂ : p ∈ B) (h : dist b p ≠ s) :
      (a,p) ∈ jumps (outer X D s) e (active X D) B \
        markedSteps (outer X D s) e s (active X D) B := by
    refine mem_sdiff.mpr ⟨L.mem h₁ h₂,fun k => ?_⟩
    obtain ⟨m,n,H,hm⟩ := (mem_filter.mp k).2
    exact h (by rw [(L.unique H).1];exact hm)
  exact hn (congrArg Prod.fst (card_le_one.mp (G.unmarked J.edge.sign hB)
    _ (aux J ha hp h.1) _ (aux K hx hu h.2)))

lemma has_mark (J : Jump (outer X D s) e a p b q) (ha : a ∈ active X D) :
    dist b p = s ∨ dist a q = s := by
  have hb := G.pin_partner ha J.start.toBase
  rcases mem_union.mp J.edge.right with hp|hp
  · exact G.mark_pair J J.swap ha hb hp (G.pin_partner hp J.finish.toBase)
      (.inl rfl) J.start.ne
  exact G.mark_pair J J.swap ha hb hp (G.inner_mate hp J.finish.toBase).1
    (.inr rfl) J.start.ne

end LowThird
end

section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma two_steps (J : Jump (outer X D s) e a p b q) (K : Jump (outer X D s) f a x b y)
    (L : LowIsle X D p q) (M : LowIsle X D x y)
    (h : lowApart a b x y) (k : lowApart p q x y) : False := by
  have hf : f = -e := (eq_or_eq_neg_of_sq_eq_sq _ _
    (K.edge.sign.trans J.edge.sign.symm)).resolve_left fun g =>
      k.1 (J.edge.unique (by rw [← g];exact K.edge))
  have R : Jump (outer X D s) e x a y b := by
    subst f
    simpa using K.rev
  have r₁ := F.mark_pair J R F.A.left M.left L.left F.A.left (.inl rfl) h.1
  have r₂ := F.mark_pair J R.swap F.A.left M.right L.left F.A.right (.inl rfl) h.2.1
  have r₃ := F.mark_pair J.swap R F.A.right M.left L.right F.A.left (.inl rfl) h.2.2.1
  have r₄ := F.mark_pair J.swap R.swap F.A.right M.right L.right F.A.right (.inl rfl) h.2.2.2
  have aux (h₁ : dist y a = s) (h₂ : dist x b = s) : False :=
    F.no_next M.hp M.hq M.toBase ((dist_comm ..).trans h₁) ((dist_comm ..).trans h₂)
  exact F.no_next L.hp L.hq L.toBase
    (Classical.byContradiction fun g => aux (r₃.resolve_left g) (r₄.resolve_left g))
    (Classical.byContradiction fun g => aux (r₁.resolve_left g) (r₂.resolve_left g))

lemma two_fronts (H : lowFront X D s a b p q) (U : lowFront X D s a b x y)
    (L : LowIsle X D p q) (M : LowIsle X D x y)
    (h : lowApart a b x y) (k : lowApart p q x y) : False := by
  obtain ⟨_,J|J⟩ := H <;> obtain ⟨_,K|K⟩ := U
  · exact F.two_steps J K L M h k
  · exact F.two_steps J K L M.rev h.flip k.flip
  · exact F.two_steps J K L.rev M h k.swap
  exact F.two_steps J K L.rev M.rev h.flip k.swap.flip

lemma bare_front (h : 2*t^2 < D^2) (hh : hubs X D = ∅)
    (L : LowIsle X D p q) (k : lowApart a b p q) :
    lowFront X D s a b p q := by
  obtain ⟨c,H⟩ := F.front_leaf h F.A (LowThird.bare_tip hh F.A.right) L k
  have B := H.edge F.toTop F.A.left
  obtain rfl := tipsD_unique (LowThird.bare_tip hh F.A.left) F.hb (active_sub B.right)
    F.ab (F.base_pin B)
  exact H

end LowDiameter
end

section
namespace LowDiameter
variable (F : LowDiameter X D s t z a b)
include F

lemma no_narrow (h : 2*t^2 < D^2) : False := by
  rcases F.tight_or_bare with G|⟨hh,hj,_⟩
  · exact F.no_tight h G
  obtain ⟨p,q,L,k⟩ := F.other_isle F.A
  obtain ⟨x,y,S,k₁,k₂⟩ := F.untouched hj.ge a p (by norm_num : (1:ℝ)^2=1)
  have M : LowIsle X D x y :=
    ⟨S.toBase,LowThird.bare_tip hh S.left,LowThird.bare_tip hh S.right⟩
  have l : lowApart a b x y := F.A.no_hit S k₁
  exact F.two_fronts (F.bare_front h hh L k) (F.bare_front h hh M l) L M l
    (L.toBase.no_hit S k₂)

lemma impossible : False := by
  have k : dist a b^2 ≤ 2*t^2 := by rw [F.ab];exact le_of_not_gt F.no_narrow
  have hl := ray_acute F.za.ge F.zb.ge k F.tpos
  have ht : dist a b < 2*t :=
    (sq_lt_sq₀ dist_nonneg (by have := F.tpos;positivity)).mp
      (by linarith only [k,sq_pos_of_pos F.tpos])
  obtain ⟨e,he,hs⟩ := dir_of_ne (cone_ne F.za F.zb F.A.ne ht)
  obtain ⟨x,y,H,h⟩ := F.free_side F.two_components F.A he
  have hz := unused_last F.hz
  obtain ⟨h₁,h₂⟩ := F.arc_split (pin_outer F.A.left) (pin_outer F.A.right) (last_X hz) H.hc hs h
  obtain ⟨u,hu,ku,kv⟩ := F.support_long (show MidRay e z a x b from ⟨he,h₁,h₂,hs,hl⟩)
    hz F.ha F.hb (pin_outer H.cV) F.za.ge F.zb.ge (F.unused_le F.hz H.hc)
  exact (F.pair_short F.ha F.hb (outer_X hu) F.ab).elim ku.not_ge kv.not_ge

end LowDiameter

lemma LowThird.neighbors_le (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t) :
    dist a b ≤ s :=
  G.cap _ ha _ hb fun k => (show LowDiameter X D s t z a b from
    ⟨G,hz,G.pin_base ha hb k,hza,hzb⟩).impossible
end

section
lemma spoke_turn (ht : 0 < t) (hza : dist z a = t) (hzb : dist z b = t) (hn : a ≠ b)
    (hab : dist a b ≤ t) : turn z a b ≠ 0 :=
  cone_ne hza hzb hn (by linarith only [hab,ht])

lemma spoke_along (ht : 0 < t) (hza : dist z a = t) (hzb : dist z b = t)
    (hab : dist a b ≤ t) : 0 < along z a b :=
  long_along hza hzb (by linarith only [sq_cap hab,sq_pos_of_pos ht])

lemma spoke_chain (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : dist a x ≤ t) (hxb : dist x b ≤ t) (l : Spin e z a x) (r : Spin e z x b) :
    Spin e z a b := by
  have k := spin_dot e z x a x b
  rw [along_last,along_commute z x a] at k
  exact pos_of_mul_pos_left (k ▸ add_pos (mul_pos l (spoke_along ht hzx hzb hxb))
    (mul_pos r (spoke_along ht hza hzx hax))) (sq_nonneg _)

lemma spoke_short (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hxa : dist x a ≤ t) (hxb : dist x b ≤ t)
    (he : e^2=1) (l : Spin e z x a) (r : Spin e z x b) : dist a b ≤ t := by
  by_contra! k
  have c : turn z a b ≠ 0 := by
    intro h
    have k₂ := along_eq z a b
    have k₃ := coord_dot z a x b
    rw [h,mul_zero,hza,along_commute z a x] at k₃
    have ni : 0 < along z a b := pos_of_mul_pos_right
      (by linarith only [k₃,mul_pos (sq_pos_of_pos ht) (spoke_along ht hzx hzb hxb)] :
        0 < along z x a*along z a b) (spoke_along ht hzx hza hxa).le
    exact cone_ne hza hzb (dist_pos.mp (ht.trans k)) (by
      apply (sq_lt_sq₀ dist_nonneg (by positivity)).mp
      rw [hza,hzb] at k₂
      linarith only [k₂,ni,sq_pos_of_pos ht]) h
  rcases spin_cases he c with i|i
  · exact k.not_ge ((ray_order he l i r (hza.trans hzx.symm)).le.trans hxb)
  exact k.not_ge (((dist_comm ..).trans_lt
    (ray_order he r i l (hzb.trans hzx.symm))).le.trans hxa)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma spoke_next (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : dist a x ≤ t) (hxb : dist x b ≤ t) (hnb : x ≠ b) (hab : t < dist a b)
    (he : e^2=1) (l : Spin e z a x) : Spin e z x b :=
  (spin_cases he (spoke_turn ht hzx hzb hnb hxb)).resolve_right fun r =>
    hab.not_ge (spoke_short ht hza hzx hzb ((dist_comm ..).trans_le hax) hxb
      (sign_neg he) l.rev r.rev)

lemma spoke_four (ht : 0 < t) (hza : dist z a = t) (hzx : dist z x = t)
    (hzb : dist z b = t) (hzy : dist z y = t)
    (hax : dist a x ≤ t) (hxb : dist x b ≤ t)
    (hby : dist b y ≤ t) (hya : dist y a ≤ t)
    (k₁ : a ≠ x) (k₂ : x ≠ b) (k₃ : b ≠ y) (k₄ : y ≠ a) (hab : t < dist a b) :
    dist x y ≤ t := by
  by_contra! h
  obtain ⟨e,he,l⟩ := dir_of_ne (spoke_turn ht hza hzx k₁ hax)
  have m := spoke_next ht hza hzx hzb hax hxb k₂ hab he l
  have n := spoke_next ht hzx hzb hzy hxb hby k₃ h he m
  have r := spoke_next ht hzb hzy hza hby hya k₄ (hab.trans_eq (dist_comm ..)) he n
  exact (spoke_chain ht hza hzx hzb hax hxb l m).skew
    (spoke_chain ht hzb hzy hza hby hya n r)

lemma spoke_three (ht : 0 < t) (hzx : dist z x = t) (hza : dist z a = t)
    (hzb : dist z b = t) (hzc : dist z c = t)
    (hxa : dist x a ≤ t) (hxb : dist x b ≤ t) (hxc : dist x c ≤ t)
    (k₁ : x ≠ a) (k₂ : x ≠ b) (k₃ : x ≠ c) :
    dist a b ≤ t ∨ dist a c ≤ t ∨ dist b c ≤ t := by
  by_contra! h
  obtain ⟨e,he,l⟩ := dir_of_ne (spoke_turn ht hzx hza k₁ hxa)
  have g := (dist_comm a x).trans_le hxa
  have r := spoke_next ht hza hzx hzb g hxb k₂ h.1 (sign_neg he) (Spin.rev l)
  have u := spoke_next ht hza hzx hzc g hxc k₃ h.2.1 (sign_neg he) (Spin.rev l)
  exact h.2.2.not_ge (spoke_short ht hzb hzx hzc hxb hxc (sign_neg he) r u)
end

section
lemma spoke_path (ht : 0 < t) (hzx : dist z x = t) (hza : dist z a = t)
    (hzb : dist z b = t) (hzy : dist z y = t)
    (hxa : dist x a = s) (hxb : dist x b = s) (hay : dist a y = s)
    (hab : a ≠ b) (hxy : x ≠ y) (k : dist x y ≤ t)
    (hby : dist b y ≤ s) :
    t < dist b y ∧ dist b y < s := by
  have h₁ := equal_projection hab (ne_of_length hzx ht).symm hxa hxb hza hzb y
  have h₂ := along_eq x z y
  have h₃ := along_eq x a y
  have h₄ := along_eq x b y
  rw [dist_comm x z,hzx] at h₁ h₂
  rw [hzy] at h₂
  rw [hxa,hay] at h₃
  rw [hxb] at h₄
  have he : (s^2-2*t^2)*dist x y^2 = t^2*(s^2-dist b y^2) := by
    linarith only [h₁,congrArg (fun c => s^2*c) h₂,congrArg (fun c => t^2*c) h₃,
      congrArg (fun c => t^2*c) h₄]
  have hp := sq_pos_of_pos (dist_pos.mpr hxy)
  have hh : 0 ≤ s^2-2*t^2 := nonneg_of_mul_nonneg_left
    (he.symm ▸ mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (sq_cap hby))) hp
  have hu := sq_pos_of_pos ht
  constructor
  · by_contra! h
    linarith only [he,mul_le_mul_of_nonneg_left (sq_cap k) hh,
      mul_le_mul_of_nonneg_left (sq_cap h) hu.le,mul_pos hu hu]
  apply hby.lt_of_ne
  intro h
  rw [h,sub_self,mul_zero] at he
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')
  have h₅ := corner_sq hxy (ne_of_length hza ht).symm ((dist_comm ..).trans hxa)
    hay hzx hzy
  rw [dist_comm a z,hza,hq] at h₅
  linarith only [h₅,mul_le_mul_of_nonneg_right (sq_cap k) hu.le,mul_pos hu hu]
end

section
structure LowSparse (X : Finset Pt) (D s t : ℝ) (z : Pt) (C : Finset Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  sub : C ⊆ X
  touch : ∀ ⦃x⦄, x ∈ C → dist z x = t
  few : ∀ ⦃a x b⦄, a ∈ C → x ∈ C → b ∈ C → a ≠ x → a ≠ b → x ≠ b →
    dist a x ≤ t → dist a b ≤ t → dist x b ≤ t → False

namespace LowSparse
variable (P : LowSparse X D s t z C)
include P

lemma pair (hx : x ∈ C) (hy : y ∈ C) : dist x y = s ∨ dist x y ≤ t := by
  rcases (P.neighbors_le P.hz (P.sub hx) (P.sub hy) (P.touch hx) (P.touch hy)).eq_or_lt with h|h
  · exact .inl h
  exact .inr (P.cap_t (P.sub hx) (P.sub hy) h)

lemma no_triple (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : dist x a = s) (hxb : dist x b = s) (hxc : dist x c = s) : False := by
  have h : (shell C x s).card ≤ 2 :=
    circles_bound (ne_of_length (P.touch hx) P.tpos)
      (fun _ k => P.touch (shell_sub k)) (fun _ k => (mem_shell.mp k).2)
  have hu := mem_shell.mpr (show a ∈ C ∧ dist x a = s from ⟨ha,hxa⟩)
  have := card_erase_add_one hu
  exact hbc (card_le_one.mp (show ((shell C x s).erase a).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨hab.symm,mem_shell.mpr ⟨hb,hxb⟩⟩)
    _ (mem_erase.mpr ⟨hac.symm,mem_shell.mpr ⟨hc,hxc⟩⟩))

lemma far_short (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hy : y ∈ C)
    (hab : a ≠ b) (hxy : x ≠ y) (hxa : dist x a = s) (hxb : dist x b = s)
    (k : dist x y ≤ t) : dist y a ≤ t := by
  apply (P.pair hy ha).resolve_left
  intro g
  have h := spoke_path P.tpos (P.touch hx) (P.touch ha) (P.touch hb) (P.touch hy)
    hxa hxb ((dist_comm ..).trans g) hab hxy k
    (P.neighbors_le P.hz (P.sub hb) (P.sub hy) (P.touch hb) (P.touch hy))
  exact h.1.not_ge (P.cap_t (P.sub hb) (P.sub hy) h.2)

lemma short_three (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (k₁ : x ≠ a) (k₂ : x ≠ b) (k₃ : x ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : dist x a ≤ t) (hxb : dist x b ≤ t) (hxc : dist x c ≤ t) : False := by
  rcases spoke_three P.tpos (P.touch hx) (P.touch ha) (P.touch hb) (P.touch hc)
      hxa hxb hxc k₁ k₂ k₃ with k|k|k
  · exact P.few hx ha hb k₁ k₂ hab hxa hxb k
  · exact P.few hx ha hc k₁ k₃ hac hxa hxc k
  exact P.few hx hb hc k₂ k₃ hbc hxb hxc k

end LowSparse
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowSparse
variable (P : LowSparse X D s t z C)
include P

omit P in
lemma fourth (h : 3 < C.card) (a b c : Pt) : ∃ x ∈ C, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have hn : ¬C ⊆ ({a,b,c} : Finset Pt) := fun k =>
    h.not_ge ((card_le_card k).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))
  obtain ⟨x,hx,k⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at k
  exact ⟨_,hx,k⟩

lemma alone (h : 3 < C.card) (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) (hxa : dist x a = s) : dist x b ≤ t := by
  apply (P.pair hx hb).resolve_left
  intro hxb
  obtain ⟨y,hy,k₁,k₂,k₃⟩ := fourth h x a b
  have k := (P.pair hx hy).resolve_left
    (P.no_triple hx ha hb hy hab k₂.symm k₃.symm hxa hxb)
  exact P.short_three hy hx ha hb k₁ k₂ k₃ (ne_of_length hxa P.positive)
    (ne_of_length hxb P.positive) hab ((dist_comm ..).trans_le k)
    (P.far_short hx ha hb hy hab k₁.symm hxa hxb k)
    (P.far_short hx hb ha hy hab.symm k₁.symm hxb hxa k)

lemma no_long (h : 3 < C.card) (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ t := by
  apply (P.pair hx hy).resolve_left
  intro l
  obtain ⟨a,ha,ax,ay,_⟩ := fourth h x y x
  obtain ⟨b,hb,bx,by',ba⟩ := fourth h x y a
  have hxa := P.alone h hx hy ha ay.symm l
  have hxb := P.alone h hx hy hb by'.symm l
  have hya := P.alone h hy hx ha ax.symm ((dist_comm ..).trans l)
  have hyb := P.alone h hy hx hb bx.symm ((dist_comm ..).trans l)
  have k := spoke_four P.tpos (P.touch hx) (P.touch ha) (P.touch hy) (P.touch hb)
    hxa ((dist_comm ..).trans_le hya) hyb ((dist_comm ..).trans_le hxb)
    ax.symm ay by'.symm bx (P.lt.trans_eq l.symm)
  exact P.few hx ha hb ax.symm bx.symm ba.symm hxa hxb k

lemma limit : C.card ≤ 3 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three (show 2 < C.card by omega)
  exact P.few ha hb hc ab ac bc (P.no_long h ha hb) (P.no_long h ha hc) (P.no_long h hb hc)

end LowSparse
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma residual_slot (hy : y ∈ singleEnd X D s) (hz : z ∈ unused X D s)
    (h : z ∈ lowRest X D s t y) :
    ∃ e a b u v, LowSlot X D s t e a b u v y := by
  obtain ⟨a,ha,hya⟩ := G.single_contact hy
  have va := linked_sub ha
  have yr := last_rest (single_last hy)
  have hay := (dist_comm a y).trans hya
  have hn : ¬LowSeat X D s t a y := by
    intro Z
    obtain ⟨u,U,l⟩ := Z.touch (unused_last hz) (mem_lowRest.mp h).2.1
    exact G.lt.not_ge (l.symm.trans_le (G.unused_le hz (active_sub U.right)))
  obtain ⟨p,P⟩ := G.pins_paired.pair va
  obtain ⟨e,he,k⟩ := dir_of_ne (G.nonzero P yr hay)
  obtain ⟨u,B⟩ := G.pins_paired.tip he va
  have r := (spin_cases he (G.nonzero B.toBase yr hay)).resolve_right
    fun g => hn (G.seat (single_last hy) hya B.toBase P he g k)
  have S : Seam (outer X D s) e a u := (G.seam_outer va).mpr ⟨B,G.tip_at he B.toBase yr hay r⟩
  obtain ⟨b,L⟩ := G.outer_paired.advance he S.left
  obtain ⟨v,J⟩ := S.next_jump G.outer_paired L
  exact ⟨e,a,b,u,v,G,J,single_last hy,va,hya,r⟩

lemma unused_residual (hz : z ∈ unused X D s) (hy : y ∈ lowRest X D s t z) :
    y ∈ unused X D s := by
  apply (last_cases (lowRest_sub hy)).resolve_left
  intro h
  have l := lowRest_rev (unused_last hz) hy
  obtain ⟨e,a,b,u,v,F⟩ := G.residual_slot h hz l
  rcases G.has_mark F.jump F.va with k|k
  · have hv := G.jump_hit F.jump F.va F.rz F.az F.side k
    have hu := (F.opposite_slot hv).marked_hit ((dist_comm ..).trans k) l
    exact G.lt.not_ge (hu.symm.trans_le (G.unused_le hz F.xu))
  exact G.lt.not_ge ((F.marked_hit k l).symm.trans_le (G.unused_le hz F.xv))

lemma residual_size (hz : z ∈ unused X D s) :
    (lowRest X D s t z).card + 1 ≤ (unused X D s).card := by
  have h : lowRest X D s t z ⊆ (unused X D s).erase z := fun _ hy =>
    mem_erase.mpr ⟨(ne_of_length (mem_lowRest.mp hy).2.1 G.tpos).symm,G.unused_residual hz hy⟩
  have := card_le_card h
  have := card_erase_add_one hz
  omega

lemma share_residual (hz : z ∈ unused X D s) :
    lowShare X D s t z + 1 ≤ (unused X D s).card := by
  have h : lowExtreme X D s t z := by
    intro x hx h a ha b hb e M
    have k := G.residual_size (G.unused_residual hz (lowRest_rev hx h))
    have := G.unused_lt
    have := G.three_or_less
    exact M.left.bc (card_le_one.mp (show (lowRest X D s t x).card ≤ 1 by omega)
      _ ha _ h)
  rw [lowShare,if_pos h]
  exact le_trans (Nat.succ_le_succ (min_le_right ..)) (G.residual_size hz)

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def lowFund (X : Finset Pt) (D s t : ℝ) (z x : Pt) : Prop :=
  ∃ e p q, LowArc X D s t e z p x q ∧ p ∈ outer X D s ∧ q ∈ outer X D s ∧ dist p q ≤ t

def lowLeft (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (lowOut X D s t z).filter fun x => ¬lowFund X D s t z x

def lowCovered (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  ((active X D).filter (lowFund X D s t z)).card

lemma lowFund.mid (h : lowFund X D s t z x) : lowMid X D s t z x := by
  obtain ⟨_,_,_,H,_⟩ := h
  exact H.mid

lemma lowFund.cost (h : lowFund X D s t z x) (B : Base (active X D) x a) (he : e^2=1) :
    2 ≤ lowMargin X D s t e x a := by
  obtain ⟨_,_,_,H,hp,hq,k⟩ := h
  exact H.margin_two k B he hp hq

lemma lowFund.apart (B : Base (active X D) x a) (h : lowFund X D s t z x)
    (k : lowFund X D s t y a) : False := by
  obtain ⟨_,_,_,H,_,_,hh⟩ := h
  obtain ⟨_,_,_,K,_,_,hk⟩ := k
  obtain ⟨u,hu,hua⟩ := H.s_mate B
  obtain ⟨v,hv,hvx⟩ := K.s_mate B.flip
  have ha : a ∉ hubs X D := fun i => K.hub_quiet hk i ⟨u,hu,hua⟩
  rcases H.pull_either hh B hv hvx with F|F <;> exact ha F.fan.vu

lemma lowLeft_out : lowLeft X D s t z ⊆ lowOut X D s t z := filter_subset ..

lemma LowThird.on_left (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (ha : a ∈ lowLeft X D s t z) (hx : x ∈ lowLeft X D s t z)
    (hb : b ∈ lowLeft X D s t z) (M : MidRay e z a x b) (hab : dist a b ≤ t) : False := by
  obtain ⟨ha,za,_⟩ := mem_lowOut.mp (lowLeft_out ha)
  obtain ⟨hb,zb,_⟩ := mem_lowOut.mp (lowLeft_out hb)
  obtain ⟨hx',zx,_⟩ := mem_lowOut.mp (lowLeft_out hx)
  exact (mem_filter.mp hx).2 ⟨e,a,b,⟨G,hz,outer_X ha,hx',outer_X hb,za,zx,zb,M⟩,ha,hb,hab⟩

lemma LowThird.left_sparse (G : LowThird X D s t) (hz : z ∈ unused X D s) :
    LowSparse X D s t z (lowLeft X D s t z) := by
  have h {x : Pt} (hx : x ∈ lowLeft X D s t z) : dist z x = t :=
    (mem_lowOut.mp (lowLeft_out hx)).2.1
  refine ⟨G,hz,lowLeft_out.trans (lowOut_sub.trans outer_X),fun _ hx => h hx,?_⟩
  intro a x b ha hx hb ax ab xb k l m
  have sep {a b} (ha : a ∈ lowLeft X D s t z) (hb : b ∈ lowLeft X D s t z)
      (k : dist a b ≤ t) := (spoke_along G.tpos (h ha) (h hb) k).le
  obtain ⟨e,H|H|H⟩ := middle_three (spoke_turn G.tpos (h ha) (h hx) ax k)
    (spoke_turn G.tpos (h ha) (h hb) ab l) (spoke_turn G.tpos (h hx) (h hb) xb m)
    (sep ha hx k) (sep ha hb l) (sep hx hb m)
  · exact G.on_left hz ha hx hb H l
  · exact G.on_left hz hx hb ha H ((dist_comm ..).trans_le k)
  exact G.on_left hz hb ha hx H ((dist_comm ..).trans_le m)

lemma low_uncovered (X : Finset Pt) (D s t : ℝ) (z : Pt) :
    (lowOut X D s t z).card ≤ lowCovered X D s t z + (lowLeft X D s t z).card := by
  have k := card_filter_add_card_filter_not (s:=lowOut X D s t z) (lowFund X D s t z)
  exact k.ge.trans (Nat.add_le_add_right (card_le_card fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).2.mid.pos,(mem_filter.mp h).2⟩) _)
end

section
def lowService (X : Finset Pt) (D s t : ℝ) (x : Pt) :=
  ∑ z ∈ lowOdd X D s t, 2*flagN (lowFund X D s t z x)

lemma lowService_off (h : ¬∃ z ∈ lowOdd X D s t, lowFund X D s t z x) :
    lowService X D s t x = 0 := by
  apply sum_eq_zero
  intro z hz
  rw [flagN_off (show ¬lowFund X D s t z x from fun k => h ⟨_,hz,k⟩),mul_zero]

lemma lowService_bound (B : Base (active X D) x a) (he : e^2=1) :
    lowService X D s t x ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowFund X D s t z x
  case neg =>
    rw [lowService_off h]
    exact Nat.zero_le _
  obtain ⟨z,hz,H⟩ := h
  unfold lowService
  rw [sum_eq_single_of_mem z hz,flagN_of H,mul_one]
  · exact H.cost B he
  intro y _ hn
  rw [flagN_off (show ¬lowFund X D s t y x from fun k => hn (k.mid.only H.mid)),mul_zero]

lemma lowServices (G : LowThird X D s t) (B : Base (active X D) x a) (he : e^2=1) :
    lowService X D s t x + lowService X D s t a ≤ lowMargin X D s t e x a := by
  by_cases h : ∃ z ∈ lowOdd X D s t, lowFund X D s t z x
  case neg =>
    rw [lowService_off h,zero_add,lowMargin_swap G e a x]
    exact lowService_bound B.flip he
  obtain ⟨_,_,H⟩ := h
  have k : ¬∃ z ∈ lowOdd X D s t, lowFund X D s t z a := by
    rintro ⟨_,_,K⟩
    exact lowFund.apart B H K
  rw [lowService_off k,add_zero]
  exact lowService_bound B he

lemma lowService_sum (X : Finset Pt) (D s t : ℝ) :
    (∑ x ∈ active X D, lowService X D s t x) =
      ∑ z ∈ lowOdd X D s t, 2*lowCovered X D s t z := by
  unfold lowService
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← mul_sum,flags_card,lowCovered]

lemma LowThird.short_bill (G : LowThird X D s t) :
    4 + (∑ z ∈ lowOdd X D s t, 2*lowCovered X D s t z) ≤ lowOddBill X D s t := by
  have he : (1:ℝ)^2=1 := by norm_num
  let g := lowService X D s t
  have k : (∑ m ∈ bases (active X D), (g m.1 + g m.2)) ≤
      ∑ m ∈ bases (active X D), lowMargin X D s t 1 m.1 m.2 :=
    sum_le_sum fun _ h => lowServices G (mem_bases.mp h) he
  have u : (∑ m ∈ bases (active X D), g m.2) = ∑ m ∈ bases (active X D), g m.1 :=
    bases_swap (active X D) (fun m => g m.1)
  rw [sum_add_distrib,u] at k
  have h := G.fst_sum g
  rw [← lowService_sum]
  unfold g at h k
  have := G.after_ends he
  omega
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

lemma at_most_two : (unused X D s).card ≤ 2 := by
  have := G.three_or_less
  have := G.unused_lt
  omega

lemma odd_cap (hz : z ∈ lowOdd X D s t) :
    lowDue X D s t z ≤ 2*lowCovered X D s t z + 3 := by
  have h := G.share_residual (odd_unused hz)
  have k := (G.left_sparse (odd_unused hz)).limit
  have := G.at_most_two
  have := low_uncovered X D s t z
  apply (lowDue_le ..).trans
  rw [lowNeed,flagN_of (odd_unused hz)]
  omega

lemma odd_sum {c : ℕ} (h : ∀ z ∈ lowOdd X D s t,
    lowDue X D s t z ≤ 2*lowCovered X D s t z + c) :
    4 ≤ (lowOdd X D s t).card*c := by
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at k
  have h₁ := G.short_bill
  unfold lowOddBill at h₁
  omega

lemma unused_two : (unused X D s).card = 2 := by
  have := G.odd_sum (c:=3) (fun _ hz => G.odd_cap hz)
  have := card_le_card (show lowOdd X D s t ⊆ unused X D s from odd_unused)
  have := G.at_most_two
  omega

lemma left_three : ∃ z ∈ unused X D s, 3 ≤ (lowLeft X D s t z).card := by
  by_contra! hn
  have h := G.odd_sum (c:=1) (by
    intro z hz
    have := hn z (odd_unused hz)
    have := G.share_residual (odd_unused hz)
    have := G.at_most_two
    have := low_uncovered X D s t z
    apply (lowDue_le ..).trans
    rw [lowNeed,flagN_of (odd_unused hz)]
    omega)
  have := card_le_card (show lowOdd X D s t ⊆ unused X D s from odd_unused)
  have := G.at_most_two
  omega

lemma exactly_three : components X D = 3 := by
  have := G.unused_two
  have := G.unused_lt
  have := G.three_or_less
  omega

lemma no_hubs : hubs X D = ∅ := by
  by_contra! h
  have := G.unused_two
  have := G.isolation (e:=1) (by norm_num)
  have := G.isolated_lt h
  have := G.exactly_three
  omega

lemma saturated : TightLow X D s t :=
  ⟨G,by rw [G.unused_two];exact G.isolated_bound.trans G.three_or_less⟩

lemma six_pins : (active X D).card = 6 := by
  rw [G.bare_size G.no_hubs,G.exactly_three]

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma isle_of (B : Base (active X D) a b) : LowIsle X D a b :=
  ⟨B,bare_tip G.no_hubs B.left,bare_tip G.no_hubs B.right⟩

lemma off_isle (B : Base (active X D) a b) (hx : x ∈ X) (h : x ≠ b) :
    dist x a ≤ s :=
  G.cap _ hx _ (active_sub B.left) fun k =>
    h (tipsD_unique (G.isle_of B).hp hx (active_sub B.right)
      ((dist_comm ..).trans k) (G.base_pin B))

lemma triangle_touch (B : Base (active X D) a b)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (E : Equi x y z s) :
    (x = a ∨ x = b) ∨ (y = a ∨ y = b) ∨ (z = a ∨ z = b) := by
  by_contra! hn
  have h := triangle_diameter E (G.off_isle B hx hn.1.2)
    (G.off_isle B hy hn.2.1.2) (G.off_isle B hz hn.2.2.2)
    (G.off_isle B.flip hx hn.1.1) (G.off_isle B.flip hy hn.2.1.1)
    (G.off_isle B.flip hz hn.2.2.1)
  exact G.gap.not_ge ((G.base_pin B).symm.trans_le h)

lemma missing_front (B : Base (active X D) a b) (hn : ¬lowFront X D s a b p q) :
    ¬∃ c, lowFront X D s a c p q := by
  rintro ⟨c,F⟩
  have K := F.edge G.toTop B.left
  obtain rfl : c = b := tipsD_unique (G.isle_of B).hp (active_sub K.right)
    (active_sub B.right) (G.base_pin K) (G.base_pin B)
  exact hn F

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma full_jump (B : Base (active X D) a b) (L : LowIsle X D p q)
    (k : lowApart a b p q) : lowFront X D s a b p q := by
  by_contra hn
  have hl := G.missing_front B hn
  have hr := G.missing_front B.flip (p:=p) (q:=q) fun F => hn F.swap
  have hw : D^2 ≤ 2*t^2 :=
    le_of_not_gt fun h => hl (G.front_leaf h B (G.isle_of B).hq L k)
  have ht : LowTriangle X s := by
    by_contra h
    exact (show LowWide X D s t from ⟨G,hw,h⟩).impossible
  obtain ⟨x,hx,y,hy,z,hz,E⟩ := ht
  have sep : ∀ {u v : Pt}, (u = a ∨ u = b) → (v = p ∨ v = q) → u ≠ v ∧ dist u v ≠ s := by
    rintro u v (rfl|rfl) (rfl|rfl)
    · exact ⟨k.1,fun h => hl (G.isle_jump L B.left h)⟩
    · exact ⟨k.2.1,fun h => let ⟨c,F⟩ := G.isle_jump L.rev B.left h; hl ⟨c,F.flip⟩⟩
    · exact ⟨k.2.2.1,fun h => hr (G.isle_jump L B.right h)⟩
    exact ⟨k.2.2.2,fun h => let ⟨c,F⟩ := G.isle_jump L.rev B.right h; hr ⟨c,F.flip⟩⟩
  rcases G.triangle_touch B hx hy hz E with h|h|h <;>
    rcases G.triangle_touch L.toBase hx hy hz E with g|g|g
  · exact (sep h g).1 rfl
  · exact (sep h g).2 E.ab
  · exact (sep h g).2 E.ac
  · exact (sep h g).2 ((dist_comm ..).trans E.ab)
  · exact (sep h g).1 rfl
  · exact (sep h g).2 E.bc
  · exact (sep h g).2 ((dist_comm ..).trans E.ac)
  · exact (sep h g).2 ((dist_comm ..).trans E.bc)
  exact (sep h g).1 rfl

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma other_mark (B : Base (active X D) a b) (L : LowIsle X D x y)
    (k : lowApart a b x y) :
    ∃ w ∈ shell (outer X D s) b s, w ∈ active X D ∧ (w = x ∨ w = y) := by
  obtain ⟨_,J|J⟩ := G.full_jump B L k
  · exact ⟨x,mem_shell.mpr ⟨J.edge.right,G.saturated.marked J B.left⟩,L.left,.inl rfl⟩
  exact ⟨y,mem_shell.mpr ⟨J.edge.right,G.saturated.marked J B.left⟩,L.right,.inr rfl⟩

lemma no_inner : Dry X D s := by
  by_contra hr
  obtain ⟨a,p,b,q,J,ha,hp⟩ := G.wet_jump hr
  have B := (G.base_outer ha).mp J.start.toBase
  obtain ⟨x,y,L,k⟩ := G.other_isle B
  obtain ⟨u,v,S,k₁,k₂⟩ := G.untouched G.exactly_three.ge a x (by norm_num : (1:ℝ)^2=1)
  have h : lowApart x y u v := L.toBase.no_hit S k₂
  obtain ⟨c,hc,hc',hc''⟩ := G.other_mark B L k
  obtain ⟨d,hd,hd',hd''⟩ := G.other_mark B (G.isle_of S.toBase) (B.no_hit S k₁)
  have h₁ := G.outer_s B.right
  have h₂ := card_erase_add_one (show p ∈ shell (outer X D s) b s from
    mem_shell.mpr ⟨J.edge.right,G.saturated.marked J ha⟩)
  have he : c = d := card_le_one.mp
    (show ((shell (outer X D s) b s).erase p).card ≤ 1 by omega)
    _ (mem_erase.mpr ⟨active_ne_inner hc' hp,hc⟩)
    _ (mem_erase.mpr ⟨active_ne_inner hd' hp,hd⟩)
  rcases hc'' with rfl|rfl <;> rcases hd'' with rfl|rfl
  · exact h.1 he
  · exact h.2.1 he
  · exact h.2.2.1 he
  exact h.2.2.2 he

lemma outer_pins : outer X D s = active X D := by
  rw [outer,G.no_inner.empty_inner,union_empty]

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

variable {g : ℝ}

section
lemma Jump.no_three (J : Jump C e x y a b) (K : Jump C f x w a c)
    (L : Jump C g y w b c) : False := by
  have h := J.edge.side K.edge.right K.edge.ne L.edge.ne
  have h₂ := K.edge.side J.edge.right J.edge.ne L.edge.ne.symm
  have h₃ := L.edge.side J.edge.left J.edge.ne.symm K.edge.ne.symm
  obtain rfl := h.rot.sign_eq h₃ J.edge.sign L.edge.sign
  obtain rfl := h.rev.sign_eq h₂ (sign_neg J.edge.sign) K.edge.sign
  exact (J.edge.over L.edge J.start.right J.start.ne K.front.bc J.front.bc).skew
    (spin_neg.mp K.front)

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma separate (B : Base (active X D) x a) (K : Base (active X D) y b)
    (h : x ≠ y) (hxy : dist x y ≤ s) : lowApart x a y b := by
  refine ⟨h,?_,?_,?_⟩
  · rintro rfl
    exact G.gap.not_ge ((G.base_pin K.flip).symm.trans_le hxy)
  · rintro rfl
    exact G.gap.not_ge ((G.base_pin B).symm.trans_le hxy)
  rintro rfl
  exact h (tipsD_unique (G.isle_of B).hq (active_sub B.left) (active_sub K.left)
    (G.base_pin B.flip) (G.base_pin K.flip))

lemma parallel_marks (B : Base (active X D) x a) (K : Base (active X D) y b)
    (J : Jump (outer X D s) e x y a b) : PairedGap D s x y a b :=
  ⟨G.positive,G.gap,J.edge.ne,G.base_pin B,G.base_pin K,
    G.saturated.marked J.swap B.right,(dist_comm ..).trans (G.saturated.marked J B.left),
    G.off_isle K (active_sub B.left) J.back.ac,
    G.off_isle K.flip (active_sub B.right) J.front.bc.symm⟩

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma Equi.low_sum (E : Equi a b c s) (z : Pt) :
    s^2 ≤ dist z a^2 + dist z b^2 + dist z c^2 := by
  have h := E.coordinates z
  rw [dist_comm a z,dist_comm b z,dist_comm c z] at h
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos E.pos)
  rw [← h]
  unfold quad
  linarith only [sq_nonneg (dist z a^2-dist z b^2),sq_nonneg (dist z b^2-dist z c^2),
    sq_nonneg (dist z c^2-dist z a^2)]

lemma Equi.low_radius (E : Equi x y w s)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t) : 3*t^2 = s^2 := by
  have h := E.coordinates z
  rw [dist_comm x z,dist_comm y z,dist_comm w z,hx,hy,hw] at h
  apply mul_left_cancel₀ (sq_pos_of_pos E.pos).ne'
  unfold quad at h
  linarith only [h]

lemma Equi.low_mirror (E : Equi x y c s) (F : Equi a b w s)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t)
    (ha : dist z a = dist z c) (hb : dist z b = dist z c) : dist z a ^ 2 = t^2 := by
  have h := E.coordinates z
  have k := F.coordinates z
  rw [dist_comm x z,dist_comm y z,dist_comm c z,hx,hy] at h
  rw [dist_comm a z,dist_comm b z,dist_comm w z,ha,hb,hw] at k
  rw [ha]
  apply mul_left_cancel₀ (sq_pos_of_pos E.pos).ne'
  unfold quad at h k
  linarith only [h,k]

lemma LowThird.mate_strict (G : LowThird X D s t) (hz : z ∈ unused X D s)
    (B : Base (active X D) x a) (hx : dist z x = t) : dist z a ^ 2 < t^2 := by
  apply (sq_lt_sq₀ dist_nonneg G.tpos.le).mpr
  apply lt_of_le_of_ne (G.unused_le hz (active_sub B.right))
  exact fun h => G.gap.not_ge ((G.base_pin B).symm.trans_le
    (G.neighbors_le hz (active_sub B.left) (active_sub B.right) hx h))
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

variable {g : ℝ}

lemma equal_three (hz : z ∈ unused X D s)
    (B : Base (active X D) x a) (K : Base (active X D) y b) (L : Base (active X D) w c)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t)
    (J : Jump (outer X D s) e x b a y) (M : Jump (outer X D s) f x c a w)
    (N : Jump (outer X D s) g y c b w) : False := by
  have T := G.saturated
  have E : Equi x y w s :=
    ⟨G.positive,T.marked J.swap B.right,T.marked M.swap B.right,T.marked N.swap K.right⟩
  have F : Equi a b c s :=
    ⟨G.positive,T.marked J B.left,T.marked M B.left,T.marked N K.left⟩
  linarith only [E.low_radius hx hy hw,F.low_sum z,G.mate_strict hz B hx,
    G.mate_strict hz K hy,G.mate_strict hz L hw]

lemma equal_one (hz : z ∈ unused X D s)
    (B : Base (active X D) x a) (K : Base (active X D) y b) (L : Base (active X D) w c)
    (hx : dist z x = t) (hy : dist z y = t) (hw : dist z w = t)
    (J : Jump (outer X D s) e x b a y) (M : Jump (outer X D s) f x w a c)
    (N : Jump (outer X D s) g y w b c) : False := by
  have T := G.saturated
  have E : Equi x y c s :=
    ⟨G.positive,T.marked J.swap B.right,T.marked M.swap B.right,T.marked N.swap K.right⟩
  have F : Equi a b w s :=
    ⟨G.positive,T.marked J B.left,T.marked M B.left,T.marked N K.left⟩
  have ha := (G.parallel_marks B L M).equal_axis (hx.trans hw.symm)
  have hb := (G.parallel_marks K L N).equal_axis (hy.trans hw.symm)
  exact (G.mate_strict hz B hx).ne (E.low_mirror F hx hy hw ha hb)

end LowThird
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma left_base (h : x ∈ lowLeft X D s t z) :
    dist z x = t ∧ ∃ a, Base (active X D) x a := by
  obtain ⟨hx,hzx,_⟩ := mem_lowOut.mp (lowLeft_out h)
  rw [G.outer_pins] at hx
  exact ⟨hzx,G.pins_paired.pair hx⟩

lemma impossible : False := by
  obtain ⟨z,hz,hs⟩ := G.left_three
  obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩ := choose_three hs
  obtain ⟨rx,a,B⟩ := G.left_base hx
  obtain ⟨ry,b,K⟩ := G.left_base hy
  obtain ⟨rw',c,L⟩ := G.left_base hw
  have xx := active_sub B.left
  have yy := active_sub K.left
  have ww := active_sub L.left
  have H := G.full_jump B (G.isle_of K)
    (G.separate B K hxy (G.neighbors_le hz xx yy rx ry))
  have P := G.full_jump B (G.isle_of L)
    (G.separate B L hxw (G.neighbors_le hz xx ww rx rw'))
  have Q := G.full_jump K (G.isle_of L)
    (G.separate K L hyw (G.neighbors_le hz yy ww ry rw'))
  rcases H with ⟨e,J|J⟩ <;> rcases P with ⟨f,M|M⟩ <;> rcases Q with ⟨g,N|N⟩
  · exact J.no_three M N
  · exact G.equal_one hz K L B ry rw' rx N J.rev M.rev
  · exact G.equal_one hz B L K rx rw' ry M J N.rev
  · exact J.no_three M N
  · exact G.equal_one hz B K L rx ry rw' J M N
  · exact J.no_three M N.swap
  · exact J.no_three M N.swap
  exact G.equal_three hz B K L rx ry rw' J M N

end LowThird
end
end

section

theorem erdos132_first :
    ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
      2 ≤ (OMA.S_erdos_132.rareDistances A).card :=
  first_of_no_low fun _ _ _ _ G => G.impossible
end

end

end Erdos132.First
