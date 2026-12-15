import Mathlib
import Conjectures.Erdos.P132.Finite15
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
namespace Way
variable (F : Way X D s t a b c z y)
include F

lemma seam : ∃ e, Seam (outer X D s) e a b := by
  obtain ⟨e,he,h⟩ := dir_of_ne (F.held.general F.va F.vc F.vb F.ends.V.ne F.ends.U.ne F.ne.symm)
  exact ⟨e,(F.seam_outer F.va).mpr
    ⟨(F.ends.rev.orient h he).2,F.tipD_both F.leaf F.ends.U.flip he⟩⟩

lemma aim (S : Seam (outer X D s) e a b) : Spin e a c b :=
  ((F.seam_outer F.va).mp S).last F.ends.V F.ne.symm

lemma y_after (S : Seam (outer X D s) e a b) (hy : y ∈ outer X D s) :
    Step (outer X D s) e b y := by
  apply F.follow_tip F.va hy F.ay S.toTip
  have h := F.aim S
  have hn : b ≠ y := fun r => F.gap.ne (F.ay.symm.trans (r ▸ F.ab))
  apply (F.outer_held.spin_or S.sign S.left S.right hy S.ne
    (ne_of_length F.ay F.positive) hn).resolve_right
  intro H
  obtain ⟨d,T,L⟩ := F.follow_dir F.va hy F.ay S.toBase (sign_neg S.sign) H.rev
  obtain rfl := ((F.ends.rev.orient h S.sign).1).unique ((F.tip_outer F.va).mp T)
  have hc := (L.side S.left F.ends.V.ne.symm (ne_of_length F.ay F.positive).symm).rot.rot
  have hh : Spin (-e) a y b := closer_signed F.pos F.ab F.ac F.ne (sign_neg S.sign) h.rev
    (signed_product S.sign H (spin_neg.mp hc)) (by rw [dist_comm y b,dist_comm y c];exact F.near)
  exact H.rev.skew hh

lemma w_after (S : Seam (outer X D s) e a b) (W : FanSeat X D s t a b w)
    (hw : w ∈ outer X D s) : Step (outer X D s) e a w :=
  F.follow_tip F.vb hw W.az S.opp
    (Spin.transport (F.aim S).rot.rot S.sign (W.linked_turn F.xc F.ac F.ne))

lemma other_t (G : HighField X D s t) (W : FanSeat X D s t a b w) : dist w c = t := by
  obtain ⟨x,hx,hax,hwx⟩ := W.exists_t
  rcases G.no_extra F.toFixedCorner hx hax with rfl|rfl
  · exact (G.lt.ne (hwx.symm.trans W.za)).elim
  exact hwx

end Way
end

section
def inSlot (X : Finset Pt) (D s : ℝ) (z a b : Pt) : Prop :=
  z ∈ lastLayer X D s ∧ dist z a = s ∧ dist z b = s

lemma inSlot.flip (h : inSlot X D s z a b) : inSlot X D s z b a := ⟨h.1,h.2.2,h.2.1⟩

def HasSlot (X : Finset Pt) (D s : ℝ) (a b : Pt) := ∃ z, inSlot X D s z a b

lemma slot_flip : HasSlot X D s b a ↔ HasSlot X D s a b :=
  ⟨fun ⟨z,h⟩ => ⟨z,h.flip⟩,fun ⟨z,h⟩ => ⟨z,h.flip⟩⟩

lemma outer_or_last (D s : ℝ) (hx : x ∈ X) : x ∈ outer X D s ∨ x ∈ lastLayer X D s := by
  by_cases h : x ∈ outer X D s
  · exact Or.inl h
  right
  rw [← outer_last]
  exact mem_sdiff.mpr ⟨hx,h⟩

namespace Way
variable (F : Way X D s t a b c z y) (G : HighRay X D s t)
  (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
include F G W J

lemma places :
    (y = q ∧ w = p) ∨ (y = q ∧ inSlot X D s w b q) ∨
    (w = p ∧ inSlot X D s y a p) := by
  have h := F.apart G W
  rcases outer_or_last D s F.hy with hy|hy
  · obtain rfl := (F.y_after J.seam hy).unique J.other
    rcases outer_or_last D s W.xz with hw|hw
    · exact Or.inl ⟨rfl,(F.w_after J.seam W hw).unique J.edge⟩
    exact Or.inr (Or.inl ⟨rfl,hw,W.za,G.next W.xz F.hy (G.rest_limit (last_rest hw) F.hy) h⟩)
  rcases outer_or_last D s W.xz with hw|hw
  · obtain rfl := (F.w_after J.seam W hw).unique J.edge
    exact Or.inr (Or.inr ⟨rfl,hy,(dist_comm _ _).trans F.ay,
      G.next F.hy W.xz (G.rest_limit (last_rest hy) W.xz) (h.trans_eq (dist_comm _ _))⟩)
  exact (h.not_ge (G.last_diam hw hy)).elim

lemma sides : (dist a q = s ∧ dist b p = s) ∨
    (dist a q = s ∧ HasSlot X D s b q) ∨ (dist b p = s ∧ HasSlot X D s a p) := by
  rcases F.places G W J with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl ⟨F.ay,W.az⟩
  · exact Or.inr (Or.inl ⟨F.ay,w,h⟩)
  exact Or.inr (Or.inr ⟨W.az,y,h⟩)

lemma out (hy : y ∈ outer X D s) : y = q ∧ dist a q = s ∧
    (w = p ∨ inSlot X D s w b q) := by
  obtain rfl := (F.y_after J.seam hy).unique J.other
  refine ⟨rfl,F.ay,?_⟩
  rcases F.places G W J with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h
  exact (outer_disjoint_last hy h.1).elim

end Way

def wayCost (X : Finset Pt) (D s t : ℝ) (a b : Pt) :=
  flagN ((a,b) ∈ clashes X X D s t) + flagN ((a,b) ∈ clashes X (outer X D s) D s t)

def endCost (X : Finset Pt) (D s t : ℝ) (a b : Pt) :=
  wayCost X D s t a b + wayCost X D s t b a

lemma endCost_swap (X : Finset Pt) (D s t : ℝ) (a b : Pt) :
    endCost X D s t a b = endCost X D s t b a := Nat.add_comm _ _

lemma clash_witness (h : (a,b) ∈ clashes X A D s t) :
    ∃ c z y w, Way X D s t a b c z y ∧ FanSeat X D s t a b w ∧ y ∈ A := by
  obtain ⟨h,k⟩ := mem_inter.mp h
  obtain ⟨w,W⟩ := (mem_filter.mp h).2
  obtain ⟨c,z,y,F,hy⟩ := (mem_filter.mp k).2
  exact ⟨c,z,y,w,F,W,hy⟩

lemma pos_way (h : 0 < wayCost X D s t a b) : (a,b) ∈ clashes X X D s t := by
  by_contra hn
  rw [wayCost,flagN_off hn,flagN_off (fun k => hn (clash_le outer_X k))] at h
  exact lt_irrefl _ h

lemma pos_way_full (h : 2 ≤ wayCost X D s t a b) : (a,b) ∈ clashes X (outer X D s) D s t := by
  by_contra hn
  rw [wayCost,flagN_off hn] at h
  have := flagN_le ((a,b) ∈ clashes X X D s t)
  omega

lemma wayCost_cap (X : Finset Pt) (D s t : ℝ) (a b : Pt) : wayCost X D s t a b ≤ 2 :=
  Nat.add_le_add (flagN_le _) (flagN_le _)

lemma wayCost_only (h : 0 < wayCost X D s t a b) : wayCost X D s t b a = 0 := by
  by_contra! hn
  obtain ⟨_,_,_,_,F,_,_⟩ := clash_witness (pos_way h)
  obtain ⟨_,_,_,_,H,_,_⟩ := clash_witness (pos_way (Nat.pos_of_ne_zero hn))
  exact (mem_sdiff.mp F.leaf).2 H.hub

lemma endCost_cap (X : Finset Pt) (D s t : ℝ) (a b : Pt) : endCost X D s t a b ≤ 2 := by
  rw [endCost]
  have := wayCost_cap X D s t a b
  have := wayCost_cap X D s t b a
  by_cases h : 0 < wayCost X D s t a b
  · rw [wayCost_only h];omega
  omega
end

section
lemma links_one (h : ∀ x ∈ A, ∃ y ∈ B, dist x y = D) :
    A.card ≤ betweenCount A B D := by
  suffices (∑ _x ∈ A, 1) ≤ betweenCount A B D by simpa
  apply sum_le_sum
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  exact card_pos.mpr ⟨y,mem_shell.mpr ⟨hy,hxy⟩⟩

lemma links_sharp (h : ∀ x ∈ A, ∃ y ∈ B, dist x y = D)
    (k : betweenCount A B D ≤ A.card) (ha : a ∈ A) : (shell B a D).card ≤ 1 := by
  have hl := links_one (A:=A.erase a) (B:=B) (D:=D) (fun x hx => h x (mem_of_mem_erase hx))
  change (∑ x ∈ A, (shell B x D).card) ≤ A.card at k
  rw [← add_sum_erase A _ ha] at k
  rw [card_erase_of_mem ha] at hl
  unfold betweenCount at hl
  omega

lemma mult_nonzero (hd : 0 < D) (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = D) :
    0 < distMult A D := by
  have hk : 0 < (links A A D).card := card_pos.mpr ⟨(a,b),mem_links.mpr ⟨ha,hb,hab⟩⟩
  rw [links_twice _ hd] at hk
  omega

def attached (X C : Finset Pt) (D : ℝ) := linked (active X D) C D
def outsideRoots (X C : Finset Pt) (D : ℝ) := (active X D \ attached X C D) \ C

structure RootCover (X C : Finset Pt) (D : ℝ) : Prop extends Bad X D where
  sub : C ⊆ X
  size_le : C.card ≤ components X D
  free : ∀ ⦃a b⦄, a ∈ C → b ∈ C → dist a b ≠ D
  cover : ∀ ⦃a b⦄, a ∈ X → b ∈ X → dist a b = D → a ∈ attached X C D ∨ b ∈ attached X C D

lemma attached_sub : attached X C D ⊆ active X D := linked_sub
lemma outside_sub : outsideRoots X C D ⊆ active X D := sdiff_subset.trans sdiff_subset

namespace RootCover
variable (L : RootCover X C D)
include L

lemma disjoint (ha : a ∈ C) : a ∉ attached X C D := by
  intro h
  obtain ⟨_,b,hb,hab⟩ := mem_linked.mp h
  exact L.free ha hb hab

lemma neighbor (ha : a ∈ attached X C D) :
    ∃ b ∈ ((active X D \ attached X C D) ∩ C), dist a b = D := by
  obtain ⟨ha,b,hb,hab⟩ := mem_linked.mp ha
  exact ⟨b,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_pin' (active_sub ha) (L.sub hb) hab,L.disjoint hb⟩,hb⟩,hab⟩

lemma nearby (ha : a ∈ outsideRoots X C D) : ∃ b ∈ attached X C D, dist a b = D := by
  obtain ⟨b,hb,hab⟩ := active_support (outside_sub ha)
  exact ⟨b,(L.cover (active_sub (outside_sub ha)) (active_sub hb) hab).resolve_left
    (mem_sdiff.mp (mem_sdiff.mp ha).1).2,hab⟩

lemma count : C.card = components X D ∧ C ⊆ active X D ∧ distMult (attached X C D) D = 0 ∧
    betweenCount (attached X C D) C D ≤ (attached X C D).card ∧
    betweenCount (outsideRoots X C D) (attached X C D) D ≤ (outsideRoots X C D).card := by
  let V := active X D
  let S := attached X C D
  let R := (V \ S) ∩ C
  let U := outsideRoots X C D
  have hs : S ⊆ V := attached_sub
  have hr : R ⊆ V \ S := inter_subset_left
  have hr' : R ⊆ C := inter_subset_right
  have hu : (V \ S) \ R = U := by
    change (V \ S) \ ((V \ S) ∩ C) = (V \ S) \ C
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  have h₁ : S.card ≤ betweenCount S R D := links_one (fun _ ha => L.neighbor ha)
  have h₂ : U.card ≤ betweenCount U S D := links_one (fun _ ha => L.nearby ha)
  have h₃ := split_mult hs L.pos
  rw [between_comm,between_sum _ _ R _ hr,hu,between_comm R] at h₃
  have h₄ := card_sdiff_add_card_eq_card hs
  have h₅ := card_sdiff_add_card_eq_card hr
  rw [hu] at h₅
  have h₆ : components X D + distMult V D = V.card := by
    rw [active_eq];exact L.component_edges
  have h₇ := card_le_card hr'
  have h₈ := L.size_le
  have he : R = C := eq_of_subset_of_card_le hr' (by omega)
  refine ⟨by omega,he ▸ hr.trans sdiff_subset,show distMult S D = 0 by omega,?_,
    show betweenCount U S D ≤ U.card by omega⟩
  change betweenCount S C D ≤ S.card
  rw [← he]
  omega

lemma separate (ha : a ∈ attached X C D) (hb : b ∈ attached X C D) : dist a b ≠ D := by
  intro h
  exact (mult_nonzero L.pos ha hb h).ne' L.count.2.2.1

lemma one_root (ha : a ∈ attached X C D) (hx : x ∈ C) (hy : y ∈ C)
    (hax : dist a x = D) (hay : dist a y = D) : x = y := by
  have h : ∀ a ∈ attached X C D, ∃ x ∈ C, dist a x = D := fun _ h => (mem_linked.mp h).2
  exact card_le_one.mp (links_sharp h L.count.2.2.2.1 ha) x (mem_shell.mpr ⟨hx,hax⟩)
    y (mem_shell.mpr ⟨hy,hay⟩)

lemma loose (ha : a ∈ active X D) (h : a ∉ attached X C D) (k : a ∉ C) : a ∈ tipsD X D := by
  have hu : a ∈ outsideRoots X C D := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,h⟩,k⟩
  have hc := links_sharp (fun _ h => L.nearby h) L.count.2.2.2.2 hu
  have hsub : shell X a D ⊆ shell (attached X C D) a D := by
    intro b hb
    obtain ⟨hb,hab⟩ := mem_shell.mp hb
    exact mem_shell.mpr ⟨(L.cover (active_sub ha) hb hab).resolve_left h,hab⟩
  exact mem_sdiff.mpr ⟨ha,fun hh => by
    have := (mem_heavy.mp hh).2
    have := (card_le_card hsub).trans hc
    omega⟩

lemma hub_in (ha : a ∈ attached X C D) (hb : b ∈ hubs X D) (hab : dist a b = D) : b ∈ C := by
  by_contra h
  exact (mem_sdiff.mp (L.loose (hubs_pin hb) (fun k => L.separate ha k hab) h)).2 hb

lemma two (ha : a ∈ X) (hx : x ∈ hubs X D) (hy : y ∈ hubs X D)
    (hn : x ≠ y) (hax : dist a x = D) (hay : dist a y = D) : a ∈ C := by
  have hh := hub_of ha (hubs_X hx) (hubs_X hy) hn hax hay
  by_contra h
  have hu : a ∈ attached X C D := by
    by_contra k
    exact (mem_sdiff.mp (L.loose (hubs_pin hh) k h)).2 hh
  exact hn (L.one_root hu (L.hub_in hu hx hax) (L.hub_in hu hy hay) hax hay)

end RootCover
end

section
lemma WeakField.shared_far (G : WeakField X D s t l) (hx : x ∈ X) (hy : y ∈ rest X D)
    (hn : p ≠ q) (hyp : dist y p = t) (hyq : dist y q = t)
    (hxp : dist x p = s) (hxq : dist x q = s) : t ≤ dist p q := by
  by_contra! hd
  have he : x ≠ y := by rintro rfl;exact G.lt.ne (hyp.symm.trans hxp)
  have hm := G.M.le hx (rest_sub hy) he
  have hw := (dist_comm x y).trans_le (G.rest_limit hy hx)
  have h := corner_sq hn he hxp hxq hyp hyq
  have h₀ := G.M.pos
  have h₁ := G.positive
  have h₂ := G.tpos
  have hr : 0 ≤ 4*s^2-t^2 := by linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg s]
  have hs : 1.5*s ≤ Real.sqrt (4*s^2-t^2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hr]
    linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg s]
  have hu : s^2-t^2+l^2 ≤ Real.sqrt (4*s^2-t^2)*l := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr]
    exact weak_chord h₂ h₀ G.lt G.lengths G.weak
  have hk : s^2-t^2+dist x y^2 ≤ Real.sqrt (4*s^2-t^2)*dist x y := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ Real.sqrt (4*s^2-t^2)-(dist x y+l) by linarith only [hs,hw,G.short])]
  have hp' : 0 ≤ s^2-t^2+dist x y^2 := by
    linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg (dist x y)]
  have hh := (sq_le_sq₀ hp' (by positivity)).mpr hk
  rw [mul_pow,Real.sq_sqrt hr] at hh
  linarith only [h,hh,mul_lt_mul_of_pos_right ((sq_lt_sq₀ dist_nonneg h₂.le).mpr hd)
    (sq_pos_of_pos (dist_pos.mpr he))]

lemma HighThird.q_limit (G : HighThird X D s t) :
    s^2-t^2 < D^2-s^2 := by
  have hh : 0 < 2*s-D := by linarith only [G.high,G.pos]
  linarith only [sq_pos_of_pos (sub_pos.mpr G.gap),(sq_le_sq₀ hh.le G.tpos.le).mpr G.height]

lemma HighRay.chord_small (G : HighRay X D s t) (hd : 0 < r) (hl : r ≤ s)
    (hp : dist x b ≤ s) (h : (s^2-t^2-r^2)^2=(4*t^2-dist x b^2)*r^2) :
    r < D-t := by
  have hh : (1.5*D*r)^2 ≤ (s^2-t^2+r^2)^2 := by
    linarith only [h,mul_le_mul_of_nonneg_right G.major (sq_nonneg r),
      mul_le_mul_of_nonneg_right (sq_cap hp) (sq_nonneg r)]
  have h₁ : 1.5*D*r ≤ s^2-t^2+r^2 := (sq_le_sq₀
      (by have := G.pos;positivity) (by
        linarith only [(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg r])).mp hh
  have h₂ : r < D := hl.trans_lt G.gap
  have h₃ : r < 0.5*D := by
    apply lt_of_mul_lt_mul_left _ G.pos.le
    linarith only [h₁,mul_lt_mul_of_pos_right h₂ hd,G.q_limit,G.major]
  by_contra! h₄
  linarith only [h₁,mul_lt_mul_of_pos_right h₃ hd,G.across_gap h₄]

structure CenterMark (X : Finset Pt) (D s t e : ℝ) (z a b p x : Pt) : Prop
    extends BandMark X D s t e z a b where
  key : Base (active X D) p a
  hx : x ∈ X
  hzx : dist z x = t
  axis : MidRay e z x a b
  px : dist p x = s
  pb : dist p b = s

namespace BandMark
variable (F : BandMark X D s t e z a b)
include F

lemma center_or (J : Jump (outer X D s) e a b p q) :
    (dist p b < s ∧ ¬HasSlot X D s a b) ∨ ∃ x, CenterMark X D s t e z a b p x := by
  have B := F.pin J
  have H := F.cap_edge J
  rcases F.second with h|⟨x,hx,hzx,M,k⟩
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    rcases F.division hx hzx with M|M
    · refine Or.inl ⟨F.escape M hx hzx B,?_⟩
      rintro ⟨y,hy,hya,hyb⟩
      have := F.locked M hx hzx hy hya (F.lt.le.trans_eq hyb.symm)
      subst y
      exact F.lt.ne (F.zb.symm.trans hyb)
    obtain ⟨u,v⟩ := F.outside M hx hzx B H
    exact Or.inr ⟨x,F,B,last_X hx,hzx,M,u,v⟩
  have hp := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hp
  exact Or.inr ⟨x,F,B,hx,hzx,M,(F.s_center M hp hx F.za (F.base_pin B)
    hzx.ge F.zb.ge (k _ _ J) H hl).1,(F.s_center M.rev hp F.xb F.za (F.base_pin B)
    F.zb.ge hzx.ge H (k _ _ J) hl).1⟩

end BandMark
end

section
namespace CenterMark
variable (F : CenterMark X D s t e z a b p x)
include F

lemma xp : p ∈ X := active_sub F.key.left
lemma pa : dist p a = D := F.base_pin F.key
lemma neq : x ≠ b := F.axis.span.bc

lemma large : 7*(D^2-s^2) < 12*(s^2-t^2) :=
  F.ratio F.hx F.hzx F.axis F.key F.pb.le F.px.le

lemma cap_xb : dist x b ≤ s := by
  apply F.cap _ F.hx _ F.xb
  intro h
  have hh := F.mixed F.hx F.xb F.xp h ((dist_comm _ _).trans F.px)
  exact F.lt.not_ge (F.pb.symm.trans_le ((dist_comm _ _).trans_le hh))

lemma roots (G : WeakField X D s t l) (hj : 3 ≤ components X D) :
    RootCover X {p,x,b} D := by
  have h := G.shared_far F.xp (last_rest F.hz) F.neq F.hzx F.zb F.px F.pb
  have hsub : ({p,x,b} : Finset Pt) ⊆ X := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.xp,F.hx,F.xb⟩
  refine ⟨F.toBad,hsub,card_le_three.trans hj,?_,?_⟩
  · intro u v hu hv
    have h₁ := F.px
    have h₂ := F.pb
    have h₃ := F.cap_xb
    have h₄ := F.pos
    have h₅ := F.gap
    simp only [mem_insert,mem_singleton] at hu hv
    have h₆ := dist_comm p x
    have h₇ := dist_comm p b
    have h₈ := dist_comm x b
    have h₉ := dist_self p
    have h₁₀ := dist_self x
    have h₁₁ := dist_self b
    rcases hu with h|h|h <;> rcases hv with k|k|k <;> rw [h,k] <;> linarith
  intro u v hu hv huv
  have left (c : Pt) (hc : c ∈ ({p,x,b} : Finset Pt)) (hcu : dist c u = D) :
      u ∈ attached X {p,x,b} D :=
    mem_linked.mpr ⟨mem_pin hu hv huv,c,hc,(dist_comm _ _).trans hcu⟩
  have right (c : Pt) (hc : c ∈ ({p,x,b} : Finset Pt)) (hcv : dist c v = D) :
      v ∈ attached X {p,x,b} D :=
    mem_linked.mpr ⟨mem_pin' hu hv huv,c,hc,(dist_comm _ _).trans hcv⟩
  rcases F.cover F.xp F.hx F.xb F.px F.pb h hu hv huv with k|k|k|k|k|k
  · exact Or.inl (left _ (by simp) k)
  · exact Or.inr (right _ (by simp) k)
  · exact Or.inl (left _ (by simp) k)
  · exact Or.inr (right _ (by simp) k)
  · exact Or.inl (left _ (by simp) k)
  exact Or.inr (right _ (by simp) k)

lemma a_tip (G : WeakField X D s t l) (hj : 3 ≤ components X D) : a ∈ tipsD X D := by
  have R := F.roots G hj
  have ha : a ∈ attached X {p,x,b} D :=
    mem_linked.mpr ⟨F.va,p,by simp,(dist_comm _ _).trans F.pa⟩
  refine mem_sdiff.mpr ⟨F.va,fun h => ?_⟩
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < (shell X a D).card from (mem_heavy.mp h).2) p
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  have cap (c : Pt) (hc : c ∈ ({p,x,b} : Finset Pt)) : dist u c ≤ s :=
    F.cap _ hu _ (R.sub hc) fun e =>
      R.separate ha (mem_linked.mpr ⟨mem_pin' F.xa hu hau,c,hc,e⟩) hau
  have hub := (F.s_center F.axis.rev hu F.xb F.za ((dist_comm _ _).trans hau)
    F.zb.ge F.hzx.ge (cap b (by simp)) (cap x (by simp))
    (F.rest_limit (last_rest F.hz) hu)).1
  have hab := F.mixed F.xp F.xa F.xb F.pa F.pb
  exact F.unequal_partners F.xa hu F.xp hn hau (F.base_pin F.key.flip)
    F.hb F.face.bc (hab.trans F.lt.le) (by rw [dist_comm b u,dist_comm b p,hub,F.pb])

lemma p_tip (h : z ∉ fixedY X D s) : p ∈ tipsD X D := by
  have hne := active_ne_rest F.key.left (last_rest F.hz)
  have h₁ := (dist_comm _ _).trans_le (F.rest_limit (last_rest F.hz) F.xp)
  have hk := F.chord_small (dist_pos.mpr hne) h₁ F.cap_xb
    (corner_sq F.neq hne F.px F.pb F.hzx F.zb)
  refine mem_sdiff.mpr ⟨F.key.left,fun hh => ?_⟩
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < (shell X p D).card from (mem_heavy.mp hh).2) a
  obtain ⟨hu,hpu⟩ := mem_shell.mp hu
  have hzu := F.next F.xz hu (F.rest_limit (last_rest F.hz) hu)
    (by linarith only [hk,hpu,dist_triangle p z u])
  obtain ⟨f,K⟩ := F.join_s (last_rest F.hz) F.va (mem_pin' F.xp hu hpu) hn.symm F.za hzu
  have H := K.fixed F.key (F.pin_base F.xp hu hpu)
  exact h (mem_filter.mpr ⟨K.corners H.yz,p,a,u,H⟩)

end CenterMark
end

section
lemma Top.seam_leaf (T : Top X D s) (S : Seam (active X D) e a b) (ha : a ∈ hubs X D) :
    b ∈ tipsD X D := by
  rcases S.toBase.peer_tips (sign_neg S.sign) with h|h
  · exact ((mem_sdiff.mp (T.is_tipD S.toTip h)).2 ha).elim
  exact T.is_tipD S.opp h

lemma HighField.isolated_short (G : HighField X D s t) (hp : p ∈ tipsD X D)
    (ha : a ∈ tipsD X D) (hpa : dist p a = D) (hpx : dist p x = s) :
    x ∉ claims X D s t := by
  intro h
  obtain ⟨u,v,L,_,_,hu,hv⟩ := G.claim_pair h
  have hx := hubs_pin L.vu
  rcases G.outer_cover hx (pin_outer (tipsD_sub hp)) ((dist_comm _ _).trans hpx)
    with ⟨c,d,F⟩|⟨e,c,q,J⟩
  · have haa := active_sub (tipsD_sub ha)
    have hpp := active_sub (tipsD_sub hp)
    obtain rfl := tipsD_unique hp haa F.hb hpa ((dist_comm _ _).trans F.by')
    exact F.ya (tipsD_unique ha hpp F.ha ((dist_comm _ _).trans hpa) ((dist_comm _ _).trans F.ab))
  have S := (G.seam_outer hx).mp J.swap.seam
  have hc := G.seam_leaf S L.vu
  obtain ⟨d,K⟩ := G.pins_paired.tip (sign_neg S.sign) hx
  have ht := G.tip_visible S.toTip K
  exact (mem_sdiff.mp hc).2 ((L.cases ht).elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv))

structure CenterLoss (X : Finset Pt) (D s t : ℝ) : Prop where
  three : components X D = 3
  some : 0 < isolatedD X D
  empty : (claims X D s t).card = 0
  large : 7*(D^2-s^2) < 12*(s^2-t^2)

lemma CenterMark.loss (F : CenterMark X D s t e z a b p x)
    (G : WeakField X D s t l) (hj : 3 ≤ components X D) (h : z ∉ fixedY X D s) :
    CenterLoss X D s t := by
  have R := F.roots G hj
  have hp := F.p_tip h
  have ha := F.a_tip G hj
  refine ⟨le_antisymm (R.count.1.ge.trans card_le_three) hj,mult_nonzero G.pos hp ha F.pa,
    card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy => ?_),F.large⟩
  obtain ⟨u,v,L,_,_,hu,hv⟩ := G.claim_pair hy
  have hr := R.two L.xu hu hv L.ne L.ua L.uc
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with h|h|h
  · exact (mem_sdiff.mp hp).2 (h ▸ L.vu)
  · exact G.isolated_short hp ha F.pa F.px (h ▸ hy)
  exact G.isolated_short hp ha F.pa F.pb (h ▸ hy)

lemma BandMark.split_cost (F : BandMark X D s t e z a b) (G : WeakField X D s t l)
    (hj : 3 ≤ components X D) (h : z ∉ fixedY X D s) (J : Jump (outer X D s) e a b p q) :
    (dist p b < s ∧ ¬HasSlot X D s a b) ∨
    (dist p b = s ∧ b ∈ active X D ∧ a ∈ tipsD X D ∧ p ∈ tipsD X D ∧ CenterLoss X D s t) := by
  rcases F.center_or J with k|⟨x,H⟩
  · exact Or.inl k
  exact Or.inr ⟨H.pb,(H.roots G hj).count.2.1 (by simp),H.a_tip G hj,H.p_tip h,H.loss G hj h⟩
end

section
def cutWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if BandMark X D s t e z a b ∧ z ∉ fixedY X D s then forkCost X D s t z else 0

def cutSum (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, cutWeight X D s t e a b z

def cleanJump (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  thirdWeight X D s t e a b z + openWeight X D s t e a b z +
    cutWeight X D s t e a b z + cutWeight X D s t (-e) b a z

def slotCost (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, cleanJump X D s t e a b z

lemma cutSum_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    cutSum X D s t e a b ≤ bandSum X D s t e a b := by
  apply sum_le_sum
  intro z _
  unfold cutWeight bandWeight
  split
  · next h => rw [if_pos h.1]
  exact Nat.zero_le _

lemma cutSum_pos (h : 0 < cutSum X D s t e a b) :
    ∃ z, BandMark X D s t e z a b ∧ z ∉ fixedY X D s := by
  by_contra hn
  exact h.ne' (sum_eq_zero fun z _ => if_neg (fun hz => hn ⟨z,hz⟩))

lemma clean_eq (hz : z ∉ fixedY X D s) (t e : ℝ) (a b : Pt) :
    cleanJump X D s t e a b z = jumpWeight X D s t e a b z := by
  simp only [cleanJump,jumpWeight,cutWeight,bandWeight,hz,not_false_eq_true,and_true]

lemma slotCost_le (J : Jump (outer X D s) e a b p q) :
    slotCost X D s t e a b ≤ flagN (a ∈ active X D) + flagN (b ∈ active X D) +
      flagN (dist p b < t) + flagN (dist q a < t) := by
  apply le_trans _ (jumpWeight_bound J)
  simp only [slotCost,cleanJump,jumpWeight,sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (cutSum_le _ _ _ _ _ _ _))
    (cutSum_le _ _ _ _ _ _ _)

lemma slotCost_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    slotCost X D s t (-e) b a = slotCost X D s t e a b := by
  refine sum_congr rfl fun z _ => ?_
  have h := jumpWeight_rev X D s t e a b z
  simp only [jumpWeight,neg_neg] at h
  simp only [cleanJump,neg_neg]
  omega

def pairedSlots (X : Finset Pt) (D s t : ℝ) (a p b q : Pt) : Prop :=
  ∃ z w, inSlot X D s z a p ∧ inSlot X D s w b q ∧ dist z w = t

lemma pairedSlots.swap (H : pairedSlots X D s t a p b q) :
    pairedSlots X D s t b q a p := by
  obtain ⟨z,w,h,k,r⟩ := H
  exact ⟨w,z,k,h,(dist_comm _ _).trans r⟩

lemma pairedSlots.rev (H : pairedSlots X D s t a p b q) :
    pairedSlots X D s t p a q b := by
  obtain ⟨z,w,h,k,r⟩ := H
  exact ⟨z,w,h.flip,k.flip,r⟩

lemma pairedSlots.ratio (H : pairedSlots X D s t a p b q) (B : PairedGap D s a p b q)
    (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) :
    12*(s^2-t^2) ≤ 7*(D^2-s^2) := by
  obtain ⟨z,w,h,k,r⟩ := H
  rw [← r]
  exact B.ratio h.2.1 h.2.2 (T.rest_limit (last_rest h.1) hb) k.2.1 k.2.2
    (T.rest_limit (last_rest k.1) ha)

lemma HighRay.paid_slot (G : HighRay X D s t) (J : Jump (outer X D s) e a p b q)
    (h : dist b p = s) :
    slotCost X D s t e a p ≤ flagN (HasSlot X D s a p) +
      cutSum X D s t e a p + cutSum X D s t (-e) p a ∧
    (dist a q = s → 0 < (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z) →
      pairedSlots X D s t a p b q) ∧
    slotCost X D s t e a p = (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z) +
      cutSum X D s t e a p + cutSum X D s t (-e) p a := by
  have hk := (thirdSum_cases X D s t e a p).resolve_right (by
    rintro ⟨z,H,_⟩
    exact H.clean J.start.right (G.base_s J.start.toBase.flip) h.ge)
  simp only [slotCost,cleanJump,sum_add_distrib,hk,zero_add,cutSum]
  rcases openSum_cases X D s t e a p with k|⟨z,⟨hz,Z,ht⟩,k⟩
  · rw [k]
    exact ⟨by omega,fun _ h => (lt_irrefl _ h).elim,trivial⟩
  have F : SlotInner X D s t e z a p b q := ⟨G,hz,Z,J⟩
  have hs : inSlot X D s z a p := ⟨hz,Z.za,Z.zb⟩
  have hl : nodes X D s t z ≤ 1 := (min_le_right _ _).trans (F.leaf h)
  rw [k,flagN_of (show HasSlot X D s a p from ⟨z,hs⟩)]
  refine ⟨by omega,fun h' _ => ?_,trivial⟩
  obtain ⟨w,hw,hzw⟩ := tDegree_pos.mp ht
  exact ⟨z,w,hs,⟨hw,(dist_comm _ _).trans (F.hit hw hzw h),
    (dist_comm _ _).trans (F.rev.hit hw hzw ((dist_comm _ _).trans h'))⟩,hzw⟩
end

section
def RedEnd (X : Finset Pt) (D s t : ℝ) (a b : Pt) : Prop :=
  a ∈ tipsD X D ∧ b ∈ tipsD X D ∧ CenterLoss X D s t

lemma RedEnd.swap (H : RedEnd X D s t a b) : RedEnd X D s t b a := ⟨H.2.1,H.1,H.2.2⟩

lemma RedEnd.no_way (H : RedEnd X D s t a b) : wayCost X D s t a b = 0 := by
  by_contra! h
  obtain ⟨_,_,_,_,L,_,_⟩ := clash_witness (pos_way (Nat.pos_of_ne_zero h))
  exact (mem_sdiff.mp H.1).2 L.hub

lemma RedEnd.no_end (H : RedEnd X D s t a b) : endCost X D s t a b = 0 := by
  rw [endCost,H.no_way,H.swap.no_way]

lemma red_swap (X : Finset Pt) (D s t : ℝ) (a b : Pt) :
    flagN (RedEnd X D s t b a) = flagN (RedEnd X D s t a b) :=
  le_antisymm (flagN_mono RedEnd.swap) (flagN_mono RedEnd.swap)

def NoMarker (X : Finset Pt) (D s t : ℝ) :=
  ∀ ⦃e z a b p x⦄, CenterMark X D s t e z a b p x → z ∈ fixedY X D s

def MarkerLimit (X : Finset Pt) (D s t : ℝ) :=
  3 ≤ components X D ∨ NoMarker X D s t

lemma BandMark.split_bound (F : BandMark X D s t e z a b) (G : WeakField X D s t l)
    (hj : MarkerLimit X D s t) (h : z ∉ fixedY X D s) (J : Jump (outer X D s) e a b p q) :
    (dist p b < s ∧ ¬HasSlot X D s a b) ∨
    (dist p b = s ∧ b ∈ active X D ∧ a ∈ tipsD X D ∧ p ∈ tipsD X D ∧ CenterLoss X D s t) := by
  rcases hj with k|k
  · exact F.split_cost G k h J
  exact Or.inl ((F.center_or J).resolve_right fun ⟨_,H⟩ => h (k H))

namespace WeakField
variable (G : WeakField X D s t l) (hj : MarkerLimit X D s t)
include G hj

lemma cut_red (J : Jump (outer X D s) e a p b q) (h : dist b p = s) :
    cutSum X D s t e a p ≤ flagN (RedEnd X D s t a b) := by
  rcases eq_or_ne (cutSum X D s t e a p) 0 with k|k
  · rw [k];exact Nat.zero_le _
  obtain ⟨z,F,hz⟩ := cutSum_pos (Nat.pos_of_ne_zero k)
  obtain ⟨_,_,ha,hb,L⟩ := (F.split_bound G hj hz J).resolve_left (fun k => k.1.ne h)
  rw [flagN_of (show RedEnd X D s t a b from ⟨ha,hb,L⟩)]
  refine (cutSum_le _ _ _ _ _ _ _).trans ((bandSum_limit J).trans ?_)
  rw [flagN_of (tipsD_sub ha),flagN_off (not_lt.mpr (G.lt.le.trans_eq h.symm))]

lemma cut_non (J : Jump (outer X D s) e a p b q) (h : dist b p ≠ s)
    (hs : HasSlot X D s a p) : cutSum X D s t e a p = 0 := by
  by_contra! hn
  obtain ⟨z,F,hz⟩ := cutSum_pos (Nat.pos_of_ne_zero hn)
  exact ((F.split_bound G hj hz J).resolve_right (fun k => h k.1)).2 hs

lemma single_slot (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s) :
    slotCost X D s t e a p ≤ 1 + flagN (RedEnd X D s t a b) +
      flagN (dist a q < t ∧ ¬HasSlot X D s a p) := by
  have H := (G.paid_slot J h).1
  have hh := G.cut_red hj J h
  by_cases hs : HasSlot X D s a p
  · rw [flagN_of hs,G.cut_non hj J.rev (by rwa [dist_comm]) (slot_flip.mpr hs)] at H
    omega
  rw [flagN_off hs] at H
  have hc := (cutSum_le X D s t (-e) p a).trans (bandSum_limit J.rev)
  rw [dist_comm q a] at hc
  have h₁ := flagN_le (p ∈ active X D)
  have h₂ := flagN_mono (P:=dist a q < t) (fun hk => And.intro hk hs)
  omega

lemma double_slot (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    slotCost X D s t e a p ≤ flagN (RedEnd X D s t a b) + flagN (RedEnd X D s t p q) +
      flagN (pairedSlots X D s t a p b q ∧ ¬CenterLoss X D s t) := by
  obtain ⟨H,L,E⟩ := G.paid_slot J h
  have h₁ := G.cut_red hj J h
  have h₂ := G.cut_red hj J.rev ((dist_comm _ _).trans k)
  by_cases hm : 0 < (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z)
  · have hh := L k hm
    have hn : ¬ CenterLoss X D s t := by
      intro hc
      obtain ⟨z,⟨hz,Z,ht⟩,_⟩ := (openSum_cases X D s t e a p).resolve_left hm.ne'
      obtain ⟨w,hw,hzw⟩ := tDegree_pos.mp ht
      have F : SlotInner X D s t e z a p b q := ⟨G.toHighRay,hz,Z,J⟩
      exact hc.large.not_ge (F.squeeze h ((dist_comm _ _).trans k) hw hzw)
    rw [flagN_of (And.intro hh hn)]
    have := flagN_le (HasSlot X D s a p)
    omega
  omega

end WeakField
end

section
lemma inSlot.pins (h : inSlot X D s z a p) (ha : a ∈ X) (hp : p ∈ X) :
    a ∈ active X D ∧ p ∈ active X D :=
  ⟨last_pin h.1 ha h.2.1,last_pin h.1 hp h.2.2⟩

lemma inSlot.joined (h : inSlot X D s z a p) (G : HighRay X D s t)
    (J : Jump (outer X D s) e a p b q) : SlotInner X D s t e z a p b q := by
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  obtain ⟨va,vp⟩ := h.pins ha hp
  obtain ⟨f,H⟩ := G.join_s (last_rest h.1) va vp J.edge.ne h.2.1 h.2.2
  have hy : z ∈ singleEnd X D s := mem_sdiff.mpr
    ⟨mem_rim.mpr ⟨last_rest h.1,mem_pin (last_X h.1) ha h.2.1⟩,(mem_sdiff.mp h.1).2⟩
  have L := (H.outer_or_fan hy).resolve_left (by
    rintro ⟨u,U,V⟩
    have B := (G.base_outer va).mpr U.flip
    have K := (G.base_outer vp).mpr V.flip
    have hh := J.start.unique (Base.common_tip J.edge B K)
    exact J.not_bp (hh.symm ▸ K.flip))
  have hf := (L.side J.start.right J.start.ne J.front.bc).sign_eq J.front L.sign J.edge.sign
  subst f
  exact ⟨G,h.1,H,J⟩

lemma Way.outer_eq (F : Way X D s t a b c z y) (G : HighRay X D s t)
    (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
    (h : dist a q = s) : y = q := by
  rcases F.places G W J with ⟨k,_⟩|⟨k,_⟩|⟨_,k⟩
  · exact k
  · exact k
  have hh := (k.joined G J).rev.hit (single_last F.yz) ((dist_comm _ _).trans F.zy)
    ((dist_comm _ _).trans h)
  exact ((F.away (outer_X J.other.right) h.le).ne ((dist_comm _ _).trans hh)).elim

lemma cost_split {m n : ℕ} (h : 0 < m+n) : 0 < m ∨ 0 < n := by omega

lemma endCost_pins (h : 0 < endCost X D s t a b) : a ∈ active X D ∧ b ∈ active X D := by
  rw [endCost] at h
  rcases cost_split h with h|h
  · obtain ⟨_,_,_,_,F,_,_⟩ := clash_witness (pos_way h)
    exact ⟨F.va,F.vb⟩
  obtain ⟨_,_,_,_,F,_,_⟩ := clash_witness (pos_way h)
  exact ⟨F.vb,F.va⟩

lemma HighRay.with_end (G : HighRay X D s t)
    (J : Jump (outer X D s) e a p b q) (h : 0 < endCost X D s t a b) :
    (dist a q = s ∧ dist b p = s) ∨
    (dist a q = s ∧ HasSlot X D s b q) ∨ (dist b p = s ∧ HasSlot X D s a p) := by
  rw [endCost] at h
  rcases cost_split h with h|h
  · obtain ⟨_,_,_,_,F,W,_⟩ := clash_witness (pos_way h)
    exact F.sides G W J
  obtain ⟨_,_,_,_,F,W,_⟩ := clash_witness (pos_way h)
  rcases F.sides G W J.swap with k|k|k
  · exact Or.inl k.symm
  · exact Or.inr (Or.inr k)
  exact Or.inr (Or.inl k)

lemma HighRay.one_side (G : HighRay X D s t)
    (J : Jump (outer X D s) e a p b q) (k : dist a q ≠ s) (hc : 0 < endCost X D s t a b) :
    dist b p = s ∧ HasSlot X D s a p :=
  ((G.with_end J hc).resolve_left (fun h => k h.1)).resolve_left (fun h => k h.1)

lemma HighRay.single_pins (G : HighRay X D s t) (J : Jump (outer X D s) e a p b q)
    (k : dist a q ≠ s) (hc : 0 < endCost X D s t a b + endCost X D s t p q) :
    a ∈ active X D ∧ b ∈ active X D ∧ p ∈ active X D ∧ q ∈ active X D := by
  rcases cost_split hc with h|h
  · obtain ⟨_,z,H⟩ := G.one_side J k h
    obtain ⟨va,vp⟩ := H.pins (outer_X J.edge.left) (outer_X J.edge.right)
    exact ⟨va,G.pin_partner va J.start.toBase,vp,G.pin_partner vp J.finish.toBase⟩
  rw [endCost_swap] at h
  obtain ⟨_,z,H⟩ := G.one_side J.rev.swap (by rwa [dist_comm]) h
  obtain ⟨vq,vb⟩ := H.pins (outer_X J.other.right) (outer_X J.other.left)
  exact ⟨G.pin_partner vb J.end_left.toBase,vb,G.pin_partner vq J.end_right.toBase,vq⟩
end
end

section
variable {D s t P Q H k x y U V Z W : ℝ}

section

structure SkewHeight (D s t P Q H k x y : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hg : s < D
  p : P = D^2-s^2
  q : Q = s^2-t^2
  lo : P ≤ 2*Q
  hi : Q ≤ P
  pos : 0 < H
  left : 0 ≤ x
  right : 0 ≤ y
  side : 8*H*k = Q
  level : H^2+(x+y)^2 = D^2
  cross : 8*x*y = 2*P+Q+8*k^2
  small : 4*(x^2+k^2) ≤ t^2
  small' : 4*(y^2+k^2) ≤ t^2

namespace SkewHeight
variable (F : SkewHeight D s t P Q H k x y)
include F

lemma rev : SkewHeight D s t P Q H k y x :=
  ⟨F.hs,F.ht,F.hg,F.p,F.q,F.lo,F.hi,F.pos,F.right,F.left,F.side,
    by rw [add_comm y x];exact F.level,by linarith only [F.cross],F.small',F.small⟩

lemma pd : 0 < D := F.hs.trans F.hg

lemma pp : 0 < P := F.p.symm ▸ sub_pos.mpr ((sq_lt_sq₀ F.hs.le F.pd.le).mpr F.hg)

lemma qp : 0 < Q := by linarith only [F.pp,F.lo]

lemma kp : 0 < k := pos_of_mul_pos_right (F.side.symm ▸ F.qp) (by have := F.pos;positivity)

lemma xp : 0 < x := pos_of_mul_pos_left
  (show 0 < x*y by linarith only [F.cross,F.pp,F.qp,sq_nonneg k]) F.right

lemma xt : 2*x ≤ t := (sq_le_sq₀ (by have := F.left;positivity) F.ht.le).mp
  (by linarith only [F.small,sq_nonneg k])

lemma ts : t^2 ≤ s^2 := by linarith only [F.qp,F.q]

lemma k_first : 64*k^2 ≤ Q := by
  have h : Q ≤ H^2 := by
    linarith only [F.level,F.q,F.p,F.pp,(sq_le_sq₀ (add_nonneg F.left F.right) F.ht.le).mpr
      (show x+y ≤ t by linarith only [F.xt,F.rev.xt])]
  apply le_of_mul_le_mul_left _ F.qp
  linarith only [congrArg (fun r => r^2) F.side,mul_le_mul_of_nonneg_right h (sq_nonneg k)]

lemma span : 2*t*(x+y) ≤ D^2 := by
  linarith only [F.cross,F.q,F.p,F.k_first,F.qp,
    mul_nonneg (sub_nonneg.mpr F.xt) (sub_nonneg.mpr F.rev.xt)]

lemma half : D^2 ≤ 2*H^2 := by
  linarith only [F.level,F.span,mul_nonneg (show 0 ≤ t-(x+y) by linarith only [F.xt,F.rev.xt])
    (add_nonneg F.left F.right)]

lemma height : 2*s^2 ≤ 3*H^2 := by
  by_cases hM : 3*D^2 ≤ 4*s^2
  case neg => linarith only [hM,F.half]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.ht)
  have h := (sq_le_sq₀ (mul_nonneg (by have := F.ht;positivity) (add_nonneg F.left F.right))
    (sq_nonneg D)).mpr F.span
  have k₀ : 4*P ≤ D^2 := by linarith only [hM,F.p]
  have k₁ : 3*D^4 ≤ (4*D^2+8*P)*t^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr k₀)
      (show 0 ≤ D^2+4*P by have := F.pp;positivity),
      mul_nonneg (show 0 ≤ 4*D^2+8*P by have := F.pp;positivity)
        (show 0 ≤ t^2-(D^2-2*P) by linarith only [F.p,F.q,F.hi])]
  linarith only [k₁,h,congrArg (fun m => t^2*m) F.level,congrArg (fun m => t^2*m) F.p]

lemma k_small : 112*k^2 ≤ P := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.pd)
  have hh : 7*Q ≤ 2*D^2 := by
    linarith only [F.hi,F.p,F.q,F.cross,F.small,F.small',sq_nonneg (x-y),sq_nonneg k]
  linarith only [mul_le_mul_of_nonneg_right F.half (sq_nonneg k),
    congrArg (fun m => m^2) F.side,mul_le_mul_of_nonneg_right hh F.qp.le,
    mul_le_mul_of_nonneg_left F.hi (sq_nonneg D)]

lemma tilt : 18*k^2 ≤ x^2 := by
  have h : 3*H*k ≤ x*y := by linarith only [F.side,F.cross,F.hi,sq_nonneg k]
  have k₁ := (sq_le_sq₀ (by have := F.pos;have := F.kp;positivity)
    (mul_nonneg F.left F.right)).mpr h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.pd)
  linarith only [k₁,mul_le_mul_of_nonneg_right F.half (sq_nonneg k),
    mul_le_mul_of_nonneg_left (show 4*y^2 ≤ D^2 by
      linarith only [F.small',F.p,F.q,F.pp,F.qp,sq_nonneg k]) (sq_nonneg x)]

end SkewHeight
end

section
structure SkewCap (s H k x y U Z : ℝ) : Prop where
  axis : x^2*Z^2 = k^2*U^2
  radius : U^2+Z^2+x^2+k^2 = s^2
  side : (U-H)^2+Z^2+y^2+k^2 ≤ s^2

namespace SkewHeight
variable (F : SkewHeight D s t P Q H k x y)
    (A : SkewCap s H k x y U Z) (B : SkewCap s H k y x V W)
include F A

lemma vertical : 1.64*s ≤ U+H := by
  have h : 0 < H*U := by
    linarith only [F.height,A.radius,A.side,F.small,F.ts,sq_nonneg y,sq_nonneg k,sq_pos_of_pos F.hs]
  have hu : 0 < U := pos_of_mul_pos_right h F.pos.le
  have h₁ : 18*Z^2 ≤ s^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.kp)
    linarith only [mul_le_mul_of_nonneg_right F.tilt (sq_nonneg Z),A.axis,
      mul_le_mul_of_nonneg_left (show U^2 ≤ s^2 by
        linarith only [A.radius,sq_nonneg x,sq_nonneg k,sq_nonneg Z]) (sq_nonneg k)]
  have h₂ : 0.83*s ≤ U := (sq_le_sq₀ (by have := F.hs;positivity) hu.le).mp (by
    linarith only [h₁,A.radius,F.small,F.ts,sq_nonneg s])
  have h₃ : 0.81*s ≤ H := (sq_le_sq₀ (by have := F.hs;positivity) F.pos.le).mp (by
    linarith only [F.height,sq_nonneg s])
  linarith only [h₂,h₃]

include B

lemma cross_cap : -2*(Z*W) ≤ 0.375*(Q-0.4*P) := by
  have h₁ : U^2 ≤ s^2 := by linarith only [A.radius,sq_nonneg x,sq_nonneg k,sq_nonneg Z]
  have h₂ : V^2 ≤ s^2 := by linarith only [B.radius,sq_nonneg y,sq_nonneg k,sq_nonneg W]
  have h₃ : -(x*y)*(Z*W) ≤ k^2*s^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [congrArg (fun m => m*(y^2*W^2)) A.axis,
      congrArg (fun m => k^2*U^2*m) B.axis,
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (sq_nonneg V) (sq_nonneg s)) (sq_nonneg (k^2))]
  have h₄ : Q^2 ≤ (2*P+Q)*(Q-0.4*P) := by
    linarith only [mul_le_mul_of_nonneg_left F.lo F.pp.le]
  apply le_of_mul_le_mul_left _ (mul_pos F.xp F.rev.xp)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right F.height (sq_nonneg k),
    congrArg (fun m => m^2) F.side,congrArg (fun m => (Q-0.4*P)*m) F.cross,
    mul_nonneg (sq_nonneg k) (show 0 ≤ Q-0.4*P by linarith only [F.lo,F.pp])]

lemma cap_ordered (h : H ≤ U) (h' : V ≤ H) :
    2*(U-H)*(H-V) ≤ 0.08*P := by
  have h₁ : (U-H)*(1.64*s) ≤ y^2 := by
    linarith only [A.radius,F.level,F.p,F.cross,F.hi,F.k_small,F.pp,sq_nonneg Z,
      mul_le_mul_of_nonneg_left (F.vertical A) (sub_nonneg.mpr h)]
  have h₂ : (H-V)*(1.64*s) ≤ 0.375*P+W^2 := by
    linarith only [B.radius,F.level,F.p,F.cross,F.lo,sq_nonneg x,sq_nonneg k,
      mul_le_mul_of_nonneg_left (F.rev.vertical B) (sub_nonneg.mpr h')]
  have hk := mul_le_mul h₁ h₂ (mul_nonneg (sub_nonneg.mpr h')
    (by have := F.hs;positivity)) (sq_nonneg y)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 1.64*s by have := F.hs;positivity))
  linarith only [hk,B.axis,mul_le_mul_of_nonneg_left
      (show 4*y^2 ≤ s^2 by linarith only [F.small',F.ts,sq_nonneg k]) F.pp.le,
    mul_le_mul_of_nonneg_left (show V^2 ≤ s^2 by
      linarith only [B.radius,sq_nonneg W,sq_nonneg y,sq_nonneg k]) (sq_nonneg k),
    mul_le_mul_of_nonneg_right F.k_small (sq_nonneg s),mul_nonneg F.pp.le (sq_nonneg s)]

lemma cap_prod : 2*(U-H)*(H-V) ≤ 0.08*P := by
  have h : 0 ≤ 0.08*P := by have := F.pp;positivity
  rcases le_total U H with hu|hu <;> rcases le_total V H with hv|hv
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hu] : 2*(U-H) ≤ 0) (sub_nonneg.mpr hv)) h
  · linarith only [F.rev.cap_ordered B A hv hu]
  · exact F.cap_ordered A B hu hv
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hu] : 0 ≤ 2*(U-H)) (sub_nonpos.mpr hv)) h

lemma separation : t^2 < (U+V-H)^2+(Z+W)^2 := by
  linarith only [A.radius,B.radius,F.p,F.q,F.level,F.cross,F.cap_prod A B,F.cross_cap A B,F.lo,F.pp]

end SkewHeight
end

section
lemma HighThird.skew_frame {X : Finset Pt} (G : HighThird X D s t) (hl : D^2-s^2 ≤ 2*(s^2-t^2))
    (h : 0 < H) (h₀ : 0 ≤ x) (h₁ : H^2+(x+y)^2 = D^2)
    (h₂ : (H+2*k)^2+(x-y)^2 = s^2) (h₃ : (H-2*k)^2+(x-y)^2 = t^2)
    (h₄ : 4*(x^2+k^2) ≤ t^2) (h₅ : 4*(y^2+k^2) ≤ t^2) :
    SkewHeight D s t (D^2-s^2) (s^2-t^2) H k x y := by
  have hp := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
  have hq := (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt
  have hxy : 0 < x*y := by linarith only [h₁,h₂,h₃,hp,hq,sq_nonneg k]
  exact ⟨G.positive,G.tpos,G.gap,rfl,rfl,hl,G.q_limit.le,h,h₀,
    (pos_of_mul_pos_right hxy h₀).le,by linarith only [h₂,h₃],h₁,
    by linarith only [h₁,h₂,h₃],h₄,h₅⟩

lemma skew_wing (h₁ : (U+k)^2+(Z+x)^2 = s^2)
    (h₂ : (U-k)^2+(Z-x)^2 = s^2)
    (h₃ : (U-H+k)^2+(Z-y)^2 ≤ s^2) (h₄ : (U-H-k)^2+(Z+y)^2 ≤ s^2) :
    SkewCap s H k x y U Z := by
  have h : x*Z = -(k*U) := by linarith only [h₁,h₂]
  refine ⟨by rw [← mul_pow,h,neg_sq,mul_pow],by linarith only [h₁,h₂],
    by linarith only [h₃,h₄]⟩

lemma skew_bars (h : 0 < H) {r : ℝ} (ha : (H+r+k)^2+(x+y)^2 = D^2)
    (hb : (H-r-k)^2+(x+y)^2 = D^2) : r = -k := by
  apply mul_left_cancel₀ h.ne'
  linarith only [ha,hb]

section
variable {a b c d m n : Pt}

lemma Ruler.middle_pair (F : Ruler m n) (a b : Pt) :
    F.u a+F.u b=2*F.u (blend a b (1/2)) ∧ F.v a+F.v b=2*F.v (blend a b (1/2)) := by
  let w := blend a b (1/2)
  have hx : dist a w = (1/2:ℝ)*dist a b := blend_length _ _ (by norm_num)
  have hy : dist w b = (1/2:ℝ)*dist a b := by
    have hh : dist a w+dist w b=dist a b := blend_sum _ _ (by norm_num) (by norm_num)
    linarith only [hh,hx]
  have h₁ := F.metric a w
  have h₂ := F.metric w b
  rw [hx] at h₁
  rw [hy] at h₂
  have hh : (F.u a+F.u b-2*F.u w)^2+(F.v a+F.v b-2*F.v w)^2 = 0 := by
    linarith only [h₁,h₂,F.metric a b]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [hh,sq_nonneg (F.u a+F.u b-2*F.u w),sq_nonneg (F.v a+F.v b-2*F.v w)])),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [hh,sq_nonneg (F.u a+F.u b-2*F.u w),sq_nonneg (F.v a+F.v b-2*F.v w)]))⟩

lemma mids_apart (h : t < D) (hab : dist a b ≤ t) (hcd : dist c d ≤ t)
    (hac : dist a c = D) : blend a b (1/2) ≠ blend c d (1/2) := by
  intro e
  have h₁ := blend_length a b (show (0:ℝ) ≤ 1/2 by norm_num)
  have h₂ := dist_triangle a (blend a b (1/2)) c
  rw [e,dist_comm (blend c d (1/2)) c] at h₂
  rw [e] at h₁
  linarith only [h,h₁,h₂,hab,hcd,hac,blend_length c d (show (0:ℝ) ≤ 1/2 by norm_num)]

end
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
set_option maxHeartbeats 600000 in
lemma HighThird.skew_avoid (G : HighThird X D s t) (hl : D^2-s^2 ≤ 2*(s^2-t^2))
    (ha : a ∈ X) (hp : p ∈ X) (hb : b ∈ X) (hq : q ∈ X)
    (hab : dist a b = D) (hpq : dist p q = D)
    (haq : dist a q = s) (hbp : dist b p = t)
    (hap : dist a p ≤ t) (hbq : dist b q ≤ t)
    (L : inSlot X D s z a p) (R : inSlot X D s w b q) : False := by
  have hn := mids_apart (G.lt.trans G.gap) hap hbq hab
  obtain ⟨F,hx⟩ := positive_axis hn p
  let H := dist (blend a p (1/2)) (blend b q (1/2))
  let k := F.u p + H/2
  let r := F.u b - H/2
  let x := F.v p
  let y := F.v b
  have hH : 0 < H := dist_pos.mpr hn
  obtain ⟨hu,hv⟩ := F.middle_pair a p
  obtain ⟨hu',hv'⟩ := F.middle_pair b q
  rw [F.left] at hu
  rw [F.right] at hu'
  rw [F.start] at hv
  rw [F.finish] at hv'
  have ua : F.u a = -H/2-k := by unfold k H;linarith only [hu]
  have up : F.u p = -H/2+k := by unfold k;ring
  have ub : F.u b = H/2+r := by unfold r;ring
  have uq : F.u q = H/2-r := by unfold r H;linarith only [hu']
  have va : F.v a = -x := by unfold x;linarith only [hv]
  have vq : F.v q = -y := by unfold y;linarith only [hv']
  have vb : F.v b = y := rfl
  have vp : F.v p = x := rfl
  have h₁ := F.metric a b
  have h₂ := F.metric p q
  rw [hab,ua,ub,va,vb] at h₁
  rw [hpq,up,uq,vp,vq] at h₂
  have hr : r = -k := skew_bars (x:=x) (y:=y) (D:=D) hH
    (by linarith only [h₁]) (by linarith only [h₂])
  rw [hr] at h₁ ub uq
  have h₃ := F.metric a q
  have h₄ := F.metric b p
  have h₅ := F.metric a p
  have h₆ := F.metric b q
  rw [haq,ua,uq,va,vq] at h₃
  rw [hbp,ub,up,vb,vp] at h₄
  rw [ua,up,va,vp] at h₅
  rw [ub,uq,vb,vq] at h₆
  have S := G.skew_frame hl (k:=k) (x:=x) (y:=y) hH hx (by linarith only [h₁])
    (by linarith only [h₃]) (by linarith only [h₄]) (by linarith only [h₅,sq_cap hap])
    (by linarith only [h₆,sq_cap hbq])
  let U := F.u z + H/2
  let V := H/2 - F.u w
  have A : SkewCap s H k x y U (F.v z) := by
    have h₁ := F.metric z a
    have h₂ := F.metric z p
    have h₃ := F.metric z b
    have h₄ := F.metric z q
    rw [L.2.1,ua,va] at h₁
    rw [L.2.2,up,vp] at h₂
    rw [ub,vb] at h₃
    rw [uq,vq] at h₄
    apply skew_wing <;> unfold U
    · linarith only [h₁]
    · linarith only [h₂]
    · linarith only [h₃,sq_cap (G.rest_limit (last_rest L.1) hb)]
    linarith only [h₄,sq_cap (G.rest_limit (last_rest L.1) hq)]
  have B : SkewCap s H k y x V (F.v w) := by
    have h₁ := F.metric w q
    have h₂ := F.metric w b
    have h₃ := F.metric w p
    have h₄ := F.metric w a
    rw [R.2.2,uq,vq] at h₁
    rw [R.2.1,ub,vb] at h₂
    rw [up,vp] at h₃
    rw [ua,va] at h₄
    apply skew_wing <;> unfold V
    · linarith only [h₁]
    · linarith only [h₂]
    · linarith only [h₃,sq_cap (G.rest_limit (last_rest R.1) hp)]
    linarith only [h₄,sq_cap (G.rest_limit (last_rest R.1) ha)]
  have B' : SkewCap s H k y x V (-F.v w) :=
    ⟨by rw [neg_sq];exact B.axis,by rw [neg_sq];exact B.radius,by rw [neg_sq];exact B.side⟩
  have hsep := S.separation A B'
  unfold U V at hsep
  linarith only [hsep,F.metric z w,sq_cap (G.last_diam L.1 R.1)]

lemma WeakField.skew_short (G : WeakField X D s t l) (J : Jump (outer X D s) e a p b q)
    (h : dist b p = s) (k : dist a q ≠ s)
    (H : HasSlot X D s a p) (K : HasSlot X D s b q) : dist a q < t := by
  obtain ⟨z,L⟩ := H
  obtain ⟨w,R⟩ := K
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hb := outer_X J.other.left
  have hq := outer_X J.other.right
  have hab := G.outer_D (L.pins ha hp).1 J.start.toBase
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have ht := G.cap_t ha hq (lt_of_le_of_ne (G.jump_cap J.swap) k)
  exact lt_of_le_of_ne ht (fun eq => G.skew_avoid G.half_gap.le hb hq ha hp
    ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hpq) h eq
    (G.sparse (last_rest R.1) hb hq R.2.1 R.2.2).le
    (G.sparse (last_rest L.1) ha hp L.2.1 L.2.2).le R L)
end

section
def redCredit (X : Finset Pt) (D s t : ℝ) (a b p q : Pt) : ℕ :=
  flagN (RedEnd X D s t a b ∧ 0 < endCost X D s t p q)

structure DoubleWay (X : Finset Pt) (D s t : ℝ) (a p b q : Pt) : Prop where
  bp : dist b p = s
  aq : dist a q = s
  pair : pairedSlots X D s t a p b q
  first : 0 < endCost X D s t a b
  last : 0 < endCost X D s t p q
  nonred : ¬CenterLoss X D s t

lemma DoubleWay.swap (H : DoubleWay X D s t a p b q) : DoubleWay X D s t b q a p :=
  ⟨H.aq,H.bp,H.pair.swap,by rw [endCost_swap];exact H.first,by rw [endCost_swap];exact H.last,
    H.nonred⟩

lemma DoubleWay.rev (H : DoubleWay X D s t a p b q) : DoubleWay X D s t p a q b :=
  ⟨(dist_comm _ _).trans H.aq,(dist_comm _ _).trans H.bp,H.pair.rev,H.last,H.first,H.nonred⟩

lemma redCredit_swap (X : Finset Pt) (D s t : ℝ) (a b p q : Pt) :
    redCredit X D s t b a q p = redCredit X D s t a b p q := by
  unfold redCredit
  rw [endCost_swap X D s t q]
  have h : RedEnd X D s t b a ↔ RedEnd X D s t a b := ⟨RedEnd.swap,RedEnd.swap⟩
  rw [h]

lemma double_swap (X : Finset Pt) (D s t : ℝ) (a p b q : Pt) :
    flagN (DoubleWay X D s t b q a p) = flagN (DoubleWay X D s t a p b q) :=
  le_antisymm (flagN_mono DoubleWay.swap) (flagN_mono DoubleWay.swap)

def GapPaid (X : Finset Pt) (D s t e : ℝ) (a p b q : Pt) : Prop :=
  slotCost X D s t e a p + slotCost X D s t e b q +
    endCost X D s t a b + endCost X D s t p q ≤
  flagN (a ∈ active X D) + flagN (p ∈ active X D) + flagN (b ∈ active X D) + flagN (q ∈ active X D) +
    2*flagN (dist b p < t) + 2*flagN (dist a q < t) +
    redCredit X D s t a b p q + redCredit X D s t p q a b +
    2*flagN (DoubleWay X D s t a p b q)

lemma GapPaid.swap (H : GapPaid X D s t e a p b q) : GapPaid X D s t e b q a p := by
  unfold GapPaid at *
  rw [endCost_swap X D s t b,endCost_swap X D s t q,redCredit_swap,redCredit_swap X D s t p q,
    double_swap]
  omega

lemma no_ends_paid (J : Jump (outer X D s) e a p b q)
    (h : endCost X D s t a b + endCost X D s t p q = 0) :
    GapPaid X D s t e a p b q := by
  have h₁ := slotCost_le (t:=t) J
  have h₂ := slotCost_le (t:=t) J.swap
  rw [dist_comm q a] at h₁
  rw [dist_comm p b] at h₂
  unfold GapPaid;omega

lemma redCredit_ge (h : 0 < endCost X D s t a b + endCost X D s t p q) :
    flagN (RedEnd X D s t a b) ≤ redCredit X D s t a b p q := by
  apply flagN_mono
  intro L
  exact ⟨L,by have := L.no_end;omega⟩

lemma redCost_le (X : Finset Pt) (D s t : ℝ) (a b : Pt) :
    2*flagN (RedEnd X D s t a b) + endCost X D s t a b ≤ 2 := by
  by_cases h : RedEnd X D s t a b
  · rw [flagN_of h,h.no_end]
  rw [flagN_off h,Nat.mul_zero,Nat.zero_add]
  exact endCost_cap X D s t a b

lemma WeakField.one_paid (G : WeakField X D s t l) (hj : MarkerLimit X D s t)
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s)
    (hc : 0 < endCost X D s t a b + endCost X D s t p q) :
    GapPaid X D s t e a p b q := by
  obtain ⟨ha,hb,hp,hq⟩ := G.single_pins J k hc
  have h₁ := G.single_slot hj J h k
  have h₂ := G.single_slot hj J.rev.swap ((dist_comm _ _).trans h) (by rwa [dist_comm])
  rw [slotCost_rev,red_swap X D s t p q,dist_comm q a,slot_flip] at h₂
  have h₃ := redCredit_ge hc
  rw [add_comm] at hc
  have h₄ := redCredit_ge hc
  unfold GapPaid
  rw [flagN_of ha,flagN_of hb,flagN_of hp,flagN_of hq]
  have h₅ := endCost_cap X D s t a b
  have h₆ := endCost_cap X D s t p q
  have h₇ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s a p => h.1)
  have h₈ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s b q => h.1)
  by_cases H : 0 < endCost X D s t a b
  · by_cases K : 0 < endCost X D s t p q
    · have L := (G.one_side J k H).2
      rw [endCost_swap] at K
      have R := slot_flip.mp (G.one_side J.rev.swap (by rwa [dist_comm]) K).2
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s a p => u.2 L)] at h₁
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s b q => u.2 R)] at h₂
      rw [flagN_of (G.skew_short J h k L R)]
      omega
    omega
  omega
end

section
lemma end_cap_pins (X : Finset Pt) (D s t : ℝ) (a b : Pt) :
    2*flagN (RedEnd X D s t a b) + endCost X D s t a b ≤
      flagN (a ∈ active X D)+flagN (b ∈ active X D) := by
  by_cases h : RedEnd X D s t a b
  · rw [flagN_of (tipsD_sub h.1),flagN_of (tipsD_sub h.2.1)]
    exact redCost_le _ _ _ _ _ _
  have hh := endCost_cap X D s t a b
  rw [flagN_off h]
  by_cases k : 0 < endCost X D s t a b
  · rw [flagN_of (endCost_pins k).1,flagN_of (endCost_pins k).2]
    omega
  omega

lemma WeakField.double_paid (G : WeakField X D s t l) (hj : MarkerLimit X D s t)
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    GapPaid X D s t e a p b q := by
  have h₁ := G.double_slot hj J h k
  have h₂ := G.double_slot hj J.swap k h
  have hr : pairedSlots X D s t b q a p ↔ pairedSlots X D s t a p b q :=
    ⟨pairedSlots.swap,pairedSlots.swap⟩
  rw [red_swap X D s t a b,red_swap X D s t p q,hr] at h₂
  have h₃ := end_cap_pins X D s t a b
  have h₄ := end_cap_pins X D s t p q
  unfold GapPaid
  by_cases K : pairedSlots X D s t a p b q ∧ ¬CenterLoss X D s t
  · rw [flagN_of K] at h₁ h₂
    by_cases hh : 0 < endCost X D s t a b ∧ 0 < endCost X D s t p q
    · rw [flagN_of (show DoubleWay X D s t a p b q from ⟨h,k,K.1,hh.1,hh.2,K.2⟩)]
      omega
    obtain ⟨z,w,L,R,_⟩ := K.1
    obtain ⟨ha,hp⟩ := L.pins (outer_X J.edge.left) (outer_X J.edge.right)
    obtain ⟨hb,hq⟩ := R.pins (outer_X J.other.left) (outer_X J.other.right)
    have hn (u v : Pt) : ¬RedEnd X D s t u v := fun H => K.2 H.2.2
    rw [flagN_off (hn a b),flagN_off (hn p q)] at h₁ h₂
    rw [flagN_of ha,flagN_of hp,flagN_of hb,flagN_of hq]
    have := endCost_cap X D s t a b
    have := endCost_cap X D s t p q
    omega
  rw [flagN_off K] at h₁ h₂
  omega

lemma WeakField.gap_paid (G : WeakField X D s t l) (hj : MarkerLimit X D s t)
    (J : Jump (outer X D s) e a p b q) : GapPaid X D s t e a p b q := by
  rcases eq_or_ne (endCost X D s t a b + endCost X D s t p q) 0 with hh|hh
  · exact no_ends_paid J hh
  have hc := Nat.pos_of_ne_zero hh
  by_cases h : dist b p = s
  · by_cases k : dist a q = s
    · exact G.double_paid hj J h k
    exact G.one_paid hj J h k hc
  have k : dist a q = s := by
    rcases cost_split hc with L|L
    · rcases G.with_end J L with R|R|R
      · exact R.1
      · exact R.1
      exact (h R.1).elim
    have h' : dist p b ≠ s := by rwa [dist_comm]
    exact (dist_comm _ _).trans (G.one_side J.rev h' L).1
  rw [endCost_swap X D s t a b,endCost_swap X D s t p q] at hc
  exact (G.one_paid hj J.swap k h hc).swap
end

section
def mates (C : Finset Pt) (e : ℝ) (m : Pt × Pt) :=
  (facing C e m.1,facing C (-e) m.2)

lemma mates_eq (J : Jump C e a p b q) : mates C e (a,p) = (b,q) :=
  Prod.ext (facing_eq J.start) (facing_eq J.finish)

lemma mate_jump (ho : o ∈ allJumps X D s e) :
    Jump (outer X D s) e o.1 o.2 (mates (outer X D s) e o).1 (mates (outer X D s) e o).2 := by
  obtain ⟨_,_,b,q,J⟩ := mem_jumps.mp ho
  rw [show mates (outer X D s) e o = (b,q) from mates_eq J]
  exact J

lemma sum_mates (X : Finset Pt) (D s e : ℝ) (f : Pt × Pt → ℕ) :
    (∑ m ∈ allJumps X D s e, f (mates (outer X D s) e m)) =
      ∑ m ∈ allJumps X D s e, f m := by
  have h (m : Pt × Pt) (hm : m ∈ allJumps X D s e) :
      mates (outer X D s) e m ∈ allJumps X D s e ∧
      mates (outer X D s) e (mates (outer X D s) e m) = m := by
    have J := mate_jump hm
    exact ⟨J.swap.mem J.other.left J.other.right,mates_eq J.swap⟩
  apply sum_bij (fun m _ => mates (outer X D s) e m)
  · exact fun m hm => (h m hm).1
  · intro m hm n hn he
    exact (h m hm).2.symm.trans ((congrArg (mates (outer X D s) e) he).trans (h n hn).2)
  · exact fun m hm => ⟨_,(h m hm).1,(h m hm).2⟩
  exact fun _ _ => rfl

lemma rev_jump_sum (X : Finset Pt) (D s e : ℝ) (f : Pt × Pt → ℕ) :
    (∑ m ∈ allJumps X D s e, f m.swap) = ∑ m ∈ allJumps X D s (-e), f m := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [h,sum_image (Prod.swap_injective.injOn)]

lemma Top.edge_sum (T : Top X D s) (e : ℝ) (f : Pt → Pt → ℕ) :
    (∑ m ∈ allJumps X D s e, f m.1 (facing (outer X D s) e m.1)) =
      ∑ m ∈ seams (outer X D s) e, f m.1 m.2 := by
  apply sum_bij (fun m _ => (m.1,facing (outer X D s) e m.1))
  · intro m hm
    exact mem_seams.mpr (mate_jump hm).seam
  · intro m hm n hn k
    apply jumps_fst hm hn
    have hh := congrArg Prod.fst k
    exact hh
  · rintro ⟨a,b⟩ h
    have S : Seam (outer X D s) e a b := mem_seams.mp h
    obtain ⟨p,L⟩ := T.outer_paired.advance S.sign S.left
    obtain ⟨q,J⟩ := S.next_jump T.outer_paired L
    exact ⟨(a,p),J.mem L.left L.right,Prod.ext rfl (facing_eq S.toTip)⟩
  exact fun _ _ => rfl

lemma Top.both_sum (T : Top X D s) (e : ℝ) (f : Pt → Pt → ℕ) :
    (∑ m ∈ allJumps X D s e,
      (f m.1 (facing (outer X D s) e m.1) + f m.2 (facing (outer X D s) (-e) m.2))) =
      (∑ m ∈ seams (outer X D s) e, f m.1 m.2) +
      ∑ m ∈ seams (outer X D s) (-e), f m.1 m.2 := by
  rw [sum_add_distrib,T.edge_sum,← T.edge_sum (-e)]
  exact congrArg (_ + ·) (rev_jump_sum X D s e (fun m => f m.1 (facing (outer X D s) (-e) m.1)))

lemma seam_flip_sum (C : Finset Pt) (e : ℝ) (f : Pt → Pt → ℕ) :
    (∑ m ∈ seams C e, f m.2 m.1) = ∑ m ∈ seams C e, f m.1 m.2 := by
  apply sum_bij (fun m _ => m.swap)
  · exact fun _ h => mem_seams.mpr (mem_seams.mp h).swap
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · exact fun m h => ⟨m.swap,mem_seams.mpr (mem_seams.mp h).swap,rfl⟩
  exact fun _ _ => rfl
end

section
lemma Top.to_seam (T : Top X D s) (he : e^2=1) (ho : o ∈ terminalDirs X D) :
    o ∈ seams (outer X D s) e ∨ o ∈ seams (outer X D s) (-e) := by
  obtain ⟨hu,hv⟩ := mem_terminalDirs.mp ho
  obtain ⟨hh,ha⟩ := mem_fanDirs.mp hu
  obtain ⟨a,b,F,K,L⟩ := T.fan_ends hh he
  rcases L.cases ha with h|h
  · have H : Tip (active X D) (-e) o.1 o.2 := h.symm ▸ F
    exact Or.inr (mem_seams.mpr ((T.seam_outer H.left).mpr
      ⟨H,T.tipD_both hv H.toBase.flip H.sign⟩))
  have H : Tip (active X D) e o.1 o.2 := h.symm ▸ K
  exact Or.inl (mem_seams.mpr ((T.seam_outer H.left).mpr
    ⟨H,T.tipD_both hv H.toBase.flip H.sign⟩))

lemma Top.one_seam (T : Top X D s) (ho : o ∈ terminalDirs X D)
    (h : o ∈ seams (outer X D s) e) (k : o ∈ seams (outer X D s) (-e)) : False := by
  have hh := (mem_fanDirs.mp (mem_terminalDirs.mp ho).1).1
  have ha := hubs_pin hh
  exact (mem_sdiff.mp (T.is_tipD ((T.seam_outer ha).mp (mem_seams.mp h)).toTip
    ((T.seam_outer ha).mp (mem_seams.mp k)).toTip)).2 hh

lemma Top.seams_cover (T : Top X D s) (he : e^2=1) {W : Finset (Pt × Pt)}
    (h : W ⊆ terminalDirs X D) :
    (∑ m ∈ seams (outer X D s) e, flagN (m ∈ W)) +
      (∑ m ∈ seams (outer X D s) (-e), flagN (m ∈ W)) = W.card := by
  let C := outer X D s
  have hu : (seams C e).filter (· ∈ W) ∪ (seams C (-e)).filter (· ∈ W) = W := by
    ext o
    simp only [mem_union,mem_filter]
    exact ⟨fun hh => hh.elim And.right And.right,fun k =>
      (T.to_seam he (h k)).imp (fun u => ⟨u,k⟩) (fun u => ⟨u,k⟩)⟩
  have hd : Disjoint ((seams C e).filter (· ∈ W)) ((seams C (-e)).filter (· ∈ W)) :=
    disjoint_left.mpr fun _ k r => T.one_seam (h (mem_filter.mp k).2) (mem_filter.mp k).1
      (mem_filter.mp r).1
  rw [flags_card,flags_card,← card_union_of_disjoint hd,hu]

def payEnds (X : Finset Pt) (D s t e : ℝ) (m : Pt × Pt) :=
  endCost X D s t m.1 (facing (outer X D s) e m.1) +
    endCost X D s t m.2 (facing (outer X D s) (-e) m.2)

lemma Top.end_total (T : Top X D s) (he : e^2=1) (t : ℝ) :
    (∑ m ∈ allJumps X D s e, payEnds X D s t e m) =
      2*((clashes X X D s t).card + (clashes X (outer X D s) D s t).card) := by
  unfold payEnds
  rw [T.both_sum e (endCost X D s t)]
  unfold endCost
  rw [sum_add_distrib,sum_add_distrib (s:=seams _ (-e)),seam_flip_sum _ _ (wayCost X D s t),
    seam_flip_sum _ (-e) (wayCost X D s t)]
  unfold wayCost
  simp only [sum_add_distrib,Prod.mk.eta]
  have := T.seams_cover he (clashes_sub (X:=X) (A:=X) (D:=D) (s:=s) (t:=t))
  have := T.seams_cover he (clashes_sub (X:=X) (A:=outer X D s) (D:=D) (s:=s) (t:=t))
  omega

def terminalFee (X : Finset Pt) (D : ℝ) (a b : Pt) :=
  flagN ((a,b) ∈ terminalDirs X D) + flagN ((b,a) ∈ terminalDirs X D)

lemma terminalFee_pos (h : 0 < endCost X D s t a b) : 1 ≤ terminalFee X D a b := by
  unfold endCost at h
  unfold terminalFee
  rcases cost_split h with h|h
  · rw [flagN_of (clashes_sub (pos_way h))]
    omega
  rw [flagN_of (clashes_sub (pos_way h))]
  omega

lemma Top.terminal_fee_sum (T : Top X D s) (he : e^2=1) :
    (∑ m ∈ seams (outer X D s) e, terminalFee X D m.1 m.2) +
      (∑ m ∈ seams (outer X D s) (-e), terminalFee X D m.1 m.2) = 2*(terminalDirs X D).card := by
  unfold terminalFee
  rw [sum_add_distrib,sum_add_distrib (s:=seams _ (-e)),
    seam_flip_sum _ e (fun a b => flagN ((a,b) ∈ terminalDirs X D)),
    seam_flip_sum _ (-e) (fun a b => flagN ((a,b) ∈ terminalDirs X D))]
  simp only [Prod.mk.eta]
  have := T.seams_cover he (Subset.refl (terminalDirs X D))
  omega
end

section
def payRed (X : Finset Pt) (D s t e : ℝ) (m : Pt × Pt) :=
  redCredit X D s t m.1 (facing (outer X D s) e m.1) m.2 (facing (outer X D s) (-e) m.2) +
    redCredit X D s t m.2 (facing (outer X D s) (-e) m.2) m.1 (facing (outer X D s) e m.1)

def redTotal (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ allJumps X D s e, payRed X D s t e m

lemma isolated_seam (X : Finset Pt) (D s e : ℝ) (T : Top X D s) :
    (∑ m ∈ seams (outer X D s) e, flagN (m ∈ links (tipsD X D) (tipsD X D) D)) ≤
      2*isolatedD X D := by
  rw [flags_card,isolatedD,← links_twice _ T.pos]
  exact card_le_card (fun _ h => (mem_filter.mp h).2)

lemma Top.red_isolated (T : Top X D s) (e t : ℝ) :
    redTotal X D s t e ≤ 4*isolatedD X D := by
  let f := fun a b => flagN ((a,b) ∈ links (tipsD X D) (tipsD X D) D)
  have aux {a b p q : Pt} (B : Base (outer X D s) a b) :
      redCredit X D s t a b p q ≤ f a b :=
    flagN_mono fun h => mem_links.mpr ⟨h.1.1,h.1.2.1,T.outer_D (tipsD_sub h.1.1) B⟩
  have h : redTotal X D s t e ≤
      ∑ m ∈ allJumps X D s e, (f m.1 (facing (outer X D s) e m.1) +
        f m.2 (facing (outer X D s) (-e) m.2)) := by
    apply sum_le_sum
    intro m hm
    have J := mate_jump hm
    exact Nat.add_le_add (aux J.start.toBase) (aux J.finish.toBase)
  rw [T.both_sum] at h
  simp only [f,Prod.mk.eta] at h
  have := isolated_seam _ _ _ e T
  have := isolated_seam _ _ _ (-e) T
  omega

lemma redCredit_terminal (X : Finset Pt) (D s t : ℝ) (a b p q : Pt) :
    redCredit X D s t a b p q ≤ terminalFee X D p q := by
  unfold redCredit flagN
  split
  · next h => exact terminalFee_pos h.2
  exact Nat.zero_le _

lemma Top.red_terminal (T : Top X D s) (he : e^2=1) (t : ℝ) :
    redTotal X D s t e ≤ 2*(terminalDirs X D).card := by
  rw [← T.terminal_fee_sum he,← T.both_sum e (terminalFee X D)]
  apply sum_le_sum
  intro m _
  unfold payRed
  rw [add_comm]
  exact Nat.add_le_add (redCredit_terminal _ _ _ _ _ _ _ _) (redCredit_terminal _ _ _ _ _ _ _ _)

lemma no_red (h : ¬CenterLoss X D s t) (e : ℝ) : redTotal X D s t e = 0 := by
  refine sum_eq_zero fun m _ => ?_
  have aux (a b p q : Pt) : redCredit X D s t a b p q = 0 := flagN_off fun k => h k.1.2.2
  rw [payRed,aux,aux,Nat.add_zero]

lemma Top.red_max (T : Top X D s) (he : e^2=1) (t : ℝ) : redTotal X D s t e ≤ 4 := by
  by_cases h : CenterLoss X D s t
  · have := T.red_terminal he t
    have := T.red_isolated e t
    have := T.terminal_count
    have := h.three
    omega
  rw [no_red h]
  decide
end

section
def dualAt (X : Finset Pt) (D s t e : ℝ) (m : Pt × Pt) :=
  DoubleWay X D s t m.1 m.2 (facing (outer X D s) e m.1) (facing (outer X D s) (-e) m.2)

def dualJumps (X : Finset Pt) (D s t e : ℝ) :=
  (allJumps X D s e).filter (dualAt X D s t e)

lemma dual_mem (J : Jump (outer X D s) e a p b q) :
    (a,p) ∈ dualJumps X D s t e ↔ DoubleWay X D s t a p b q := by
  rw [dualJumps,mem_filter,and_iff_right (show (a,p) ∈ allJumps X D s e from J.mem J.edge.left J.edge.right)]
  change DoubleWay X D s t a p (facing _ _ a) (facing _ _ p) ↔ _
  rw [facing_eq J.start,facing_eq J.finish]

def cleanTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, cleanJump X D s t e m.1 m.2 z

def jumpBase (X : Finset Pt) (D s t e : ℝ) (m : Pt × Pt) :=
  flagN (m.1 ∈ active X D)+flagN (m.2 ∈ active X D)+
    2*flagN (dist m.1 (facing (outer X D s) (-e) m.2) < t)

lemma Top.jumpBase_sum (T : Top X D s) (he : e^2=1) (t : ℝ) :
    (∑ m ∈ allJumps X D s e, jumpBase X D s t e m) ≤
      4*components X D+2*(shortJumps (outer X D s) e t).card := by
  unfold jumpBase
  rw [sum_add_distrib,sum_add_distrib,(T.jump_sides he).1,(T.jump_sides he).2,
    ← mul_sum,flags_card,← Nat.add_mul]
  refine Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro m hm
  obtain ⟨hm,k⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm,_,_,mate_jump hm,k⟩

lemma Top.sum_slots (X : Finset Pt) (D s t e : ℝ) :
    (∑ m ∈ allJumps X D s e, slotCost X D s t e m.1 m.2) =
      ∑ z ∈ lastLayer X D s, cleanTotal X D s t e z := sum_comm

namespace WeakField
variable (G : WeakField X D s t l) (hj : MarkerLimit X D s t)
include G hj

lemma total_gaps (he : e^2=1) :
    2*((∑ z ∈ lastLayer X D s, cleanTotal X D s t e z) +
      ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*components X D+2*(shortJumps (outer X D s) e t).card) +
      redTotal X D s t e + 2*(dualJumps X D s t e).card := by
  let f := fun m : Pt × Pt => slotCost X D s t e m.1 m.2
  let g := jumpBase X D s t e
  let m' := mates (outer X D s) e
  have h : ∀ m ∈ allJumps X D s e, f m + f (m' m) + payEnds X D s t e m ≤
      g m + g (m' m) + payRed X D s t e m + 2*flagN (dualAt X D s t e m) := by
    rintro ⟨a,p⟩ hm
    obtain ⟨_,_,b,q,J⟩ := mem_jumps.mp hm
    have F : Jump (outer X D s) e a p b q := J
    have H := G.gap_paid hj F
    have h' := facing_eq F.end_right
    simp only [f,g,m',jumpBase,payEnds,payRed,dualAt,mates_eq F,
      facing_eq F.start,facing_eq F.finish,h']
    unfold GapPaid at H
    omega
  have hk := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    G.end_total he,← mul_sum,flags_card] at hk
  unfold m' at hk
  rw [sum_mates _ _ _ _ f,sum_mates _ _ _ _ g] at hk
  change (∑ m ∈ allJumps X D s e, f m) + (∑ m ∈ allJumps X D s e, f m) + _ ≤
    (∑ m ∈ allJumps X D s e, g m) + (∑ m ∈ allJumps X D s e, g m) +
      redTotal X D s t e + 2*(dualJumps X D s t e).card at hk
  have hf : (∑ m ∈ allJumps X D s e, f m) = ∑ z ∈ lastLayer X D s, cleanTotal X D s t e z :=
    Top.sum_slots _ _ _ _ _
  have hg : (∑ m ∈ allJumps X D s e, g m) ≤ 4*components X D+2*(shortJumps (outer X D s) e t).card :=
    G.jumpBase_sum he t
  omega

end WeakField
end

section
def insideSlack (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (shell (hubs X D) a D).card + 2*flagN (2 ≤ (claimants X D s t a).card) -
    (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a)

def hubRemainder (X : Finset Pt) (D s t : ℝ) :=
  ∑ a ∈ hubs X D, insideSlack X D s t a

lemma HighField.inside_plus (G : HighField X D s t) (ha : a ∈ hubs X D) :
    (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) + insideSlack X D s t a ≤
      (shell (hubs X D) a D).card + 2 * flagN (2 ≤ (claimants X D s t a).card) := by
  have := G.inside_price ha
  unfold insideSlack
  omega

lemma HighField.seat_save (G : HighField X D s t) :
    (∑ o ∈ fanDirs X D, (basePrice X D s t o + 2 * flagN (EchoSeat X D s t o.1 o.2))) + hubRemainder X D s t ≤
      2*(distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card) := by
  rw [sum_add_distrib,← mul_sum,flags_card,G.fanDirs_split,sum_union (fanDirs_disjoint X D),
    ← G.fanDirs_split]
  have t₁ : (∑ o ∈ terminalDirs X D, basePrice X D s t o) = 2*(occupied X D s t).card := by
    rw [occupied,← flags_card,mul_sum]
    exact sum_congr rfl fun o ho => if_pos (mem_terminalDirs.mp ho).2
  have t₂ : (∑ o ∈ links (hubs X D) (hubs X D) D, basePrice X D s t o) + hubRemainder X D s t ≤
      2*distMult (hubs X D) D + 2*(claims X D s t).card := by
    have h := sum_le_sum (fun a ha => G.inside_plus (a:=a) ha)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,flags_card] at h
    rw [sum_links_right,← between_self _ G.pos]
    apply le_trans _ h
    refine Nat.add_le_add (le_of_eq (sum_congr rfl fun a ha => sum_congr rfl fun _ _ =>
      if_neg (fun h => (mem_sdiff.mp h).2 ha))) le_rfl
  unfold echoes
  omega

lemma HighField.arm_save (G : HighField X D s t) (he : e^2=1) :
    2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) + hubRemainder X D s t ≤
      2*(2*distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card + (rises X D s t).card) := by
  have k (o : Pt × Pt) (_ : o ∈ fanDirs X D) :
      (∑ z ∈ singleEnd X D s, seatPrice X D s t z o) + 2*flagN (o ∈ outerUsed X D s t) ≤
        basePrice X D s t o + 2*flagN (EchoSeat X D s t o.1 o.2) := by
    by_cases h : o ∈ outerUsed X D s t
    · obtain ⟨ht,h'⟩ := mem_filter.mp h
      have hh := G.outer_seat (o:=o) h'
      obtain ⟨y,_,K⟩ := h'
      rw [hh,flagN_of h,basePrice,if_pos (mem_terminalDirs.mp ht).2,
        flagN_of (show SeatUsed X D s t o.1 o.2 from ⟨y,K⟩)]
      omega
    rw [flagN_off h,mul_zero,add_zero]
    exact G.seat_price o
  have hh := sum_le_sum k
  have hh' : (fanDirs X D).filter (fun o => o ∈ outerUsed X D s t) = outerUsed X D s t := by
    ext o
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_terminalDirs.mp (mem_filter.mp h).1).1)
  rw [sum_add_distrib,← mul_sum,flags_card,hh',sum_comm] at hh
  have h₁ := G.arm_total he
  unfold seatSum
  have h₂ : (∑ o ∈ fanDirs X D, (basePrice X D s t o + 2 * flagN (EchoSeat X D s t o.1 o.2))) + hubRemainder X D s t ≤
      2*(distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card) := by
    exact G.seat_save
  omega
end

section
def layerPrice (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  if z ∈ singleEnd X D s then seatSum X D s t z +
    if z ∈ fixedY X D s then
      (debts X X D s t z).card + (debts X (outer X D s) D s t z).card
    else 0
  else 0

def layerSlack (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  4 + cleanTotal X D s t e z + layerPrice X D s t z -
    (demand X D s t z + rebates X D s t z)

def layerRemainder (X : Finset Pt) (D s t e : ℝ) :=
  ∑ z ∈ lastLayer X D s, layerSlack X D s t e z

lemma layerPrice_ge (hz : z ∈ singleEnd X D s) (t : ℝ) :
    seatSum X D s t z ≤ layerPrice X D s t z := by
  rw [layerPrice,if_pos hz]
  exact Nat.le_add_right _ _

lemma cleanTotal_eq (h : z ∉ fixedY X D s) (t e : ℝ) :
    cleanTotal X D s t e z = bandTotal X D s t e z :=
  sum_congr rfl fun _ _ => clean_eq h _ _ _ _

namespace HighField
variable (G : HighField X D s t)
include G

lemma local_price (he : e^2=1) (hz : z ∈ lastLayer X D s) :
    demand X D s t z + rebates X D s t z + layerSlack X D s t e z ≤
      4 + cleanTotal X D s t e z + layerPrice X D s t z := by
  suffices demand X D s t z + rebates X D s t z ≤
      4 + cleanTotal X D s t e z + layerPrice X D s t z by
    unfold layerSlack
    omega
  by_cases h : z ∈ fixedY X D s
  · have hk := fixedY_sub h
    have hy := heavy_sub hk
    have hh := G.seat_cover hk
    have := G.last_outer hz
    have := debts_split X D s t z
    rw [layerPrice,if_pos hy,if_pos h,single_charge hy,nodes,tDegree]
    unfold unmet at *
    unfold debts at *
    omega
  rw [cleanTotal_eq h,layerPrice]
  split
  · next k =>
      have := G.unfixed_pay k he h
      unfold carry at *
      omega
  next k =>
    rw [add_zero]
    exact G.unused_share ((last_cases hz).resolve_left k) he

lemma price_total :
    (∑ z ∈ lastLayer X D s, layerPrice X D s t z) ≤
      (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
      (2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) := by
  have h₁ : (singleEnd X D s).filter (fun z => z ∈ fixedY X D s) = fixedY X D s := by
    ext z
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => heavy_sub (fixedY_sub h)
  have h₂ : (lastLayer X D s).filter (fun z => z ∈ singleEnd X D s) = singleEnd X D s := by
    ext z
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => single_last h
  unfold layerPrice
  rw [← sum_filter,h₂,sum_add_distrib,← sum_filter,h₁,sum_add_distrib]
  have := G.debt_total (Subset.refl X)
  have := G.debt_total (show outer X D s ⊆ X from outer_X)
  omega

end HighField
end

section
namespace WeakField

variable (G : WeakField X D s t l) (hj : MarkerLimit X D s t)
include G hj

set_option maxHeartbeats 600000 in
lemma raw_improved (he : e^2=1) :
    2*(2*(distMult X s + distMult X t) + 4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + layerRemainder X D s t e +
        ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
        2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) +
      redTotal X D s t e + 2*(dualJumps X D s t e).card := by
  have k := sum_le_sum (fun _ hz => G.local_price he hz)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.total_gaps hj he
  have := G.price_total
  unfold layerRemainder
  omega

set_option maxHeartbeats 600000 in
lemma raw_weak (he : e^2=1) :
    2*(4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        layerRemainder X D s t e + hubRemainder X D s t) ≤
      4*(claims X D s t).card + redTotal X D s t e + 2*(dualJumps X D s t e).card := by
  have := G.raw_improved hj he
  have := G.arm_save he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  have := G.many
  have := G.many_t
  omega

lemma no_center : ¬CenterLoss X D s t := by
  intro h
  have he : (1:ℝ)^2 = 1 := by norm_num
  have H := G.raw_weak hj he
  have hn : dualJumps X D s t 1 = ∅ := eq_empty_of_forall_notMem fun _ hm =>
    (mem_filter.mp hm).2.nonred h
  rw [hn,card_empty,h.empty] at H
  have := G.red_max he t
  omega

lemma improved (he : e^2=1) :
    4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        layerRemainder X D s t e + hubRemainder X D s t ≤
      2*(claims X D s t).card + (dualJumps X D s t e).card := by
  have h := G.raw_weak hj he
  rw [no_red (G.no_center hj)] at h
  omega

end WeakField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma Spin.opposed (h : Spin e a b x) (k : Spin e a y b) (he : e^2=1) :
    turn a b x*turn a b y < 0 := by
  have H := signed_product he h k
  rwa [turn_swap a y b,mul_neg,neg_pos] at H

namespace Way
variable (F : Way X D s t a b c z y) (G : HighField X D s t)
  (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
include F G J

lemma seat_in (h : dist a q = s) (v : Pt) (L : inSlot X D s v b q)
    (M : FanSeat X D s t a b p) : False := by
  have K := L.joined G.toHighRay J.swap
  have C := G.contact F.hub F.ends.U (last_rest L.1) L.2.1
  have hc : dist v c ≤ t := by
    refine G.cap_t C.xz F.xc (lt_of_le_of_ne (G.rest_limit (last_rest L.1) F.xc) ?_)
    intro hvc
    have hvz := G.long_unique G.strong_ratio F.xb F.xc C.xz F.xz F.ne L.2.1 hvc F.zb F.zc
    exact (F.away K.joined.hb h.le).ne (hvz ▸ L.2.2)
  have hv := M.closer C F.xc F.ac F.ne (hc.trans_eq (F.other_t G M).symm)
  have h₁ := bend_add_signed J.edge.sign J.swap.front J.swap.across J.swap.back
  have h₂ := bend_add_signed J.edge.sign J.swap.front (K.joined.side J.swap) K.joined.front.rot
  have hh := cos_le_cos_of_nonneg_of_le_pi (bend_pos0 b q p) (bend_pi b q v)
    (by linarith only [h₁,h₂,hv])
  have h₃ := bend_cos b q p
  have h₄ := bend_cos b q v
  have h₅ := along_eq b q p
  have h₆ := along_eq b q v
  have hpq := G.outer_D K.joined.vb J.end_right.toBase
  rw [M.az] at h₃ h₅
  rw [C.az] at h₄ h₆
  rw [hpq] at h₅
  rw [dist_comm q v,L.2.2] at h₆
  linarith only [h₃,h₄,h₅,h₆,(sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap,
    mul_le_mul_of_nonneg_right hh (mul_nonneg (dist_nonneg (x:=b) (y:=q)) G.positive.le)]

include W

lemma center_length (h : dist a q = s) (H : HasSlot X D s b q) :
    dist b q = dist b c ∧ dist z q = t ∧ turn b a c * turn b a q < 0 := by
  have hy := F.outer_eq G.toHighRay W J h
  subst y
  have hw : inSlot X D s w b q := ((F.out G.toHighRay W J J.other.right).2.2).resolve_left
    (fun k => F.seat_in G J h H.choose H.choose_spec (k ▸ W))
  have hm := G.mixed F.xa F.xc F.hy F.ac h
  have hn : c ≠ q := fun k => G.gap.ne (h.symm.trans (k ▸ F.ac))
  have hk := equal_cross_axis (hm.trans G.lt.le) (G.rest_limit F.hz W.xz)
    G.tpos G.lt hn ((dist_comm _ _).trans F.zc) ((dist_comm _ _).trans hw.2.2)
    ((dist_comm _ _).trans (F.other_t G W)) ((dist_comm _ _).trans F.zy)
    (F.zb.trans W.za.symm)
  exact ⟨by rw [dist_comm b q,dist_comm b c,hk],F.zy,
    (F.aim J.seam).rot.rot.opposed J.across.rot J.edge.sign⟩

end Way
end
end

section
variable {D s t h g p q r P : ℝ}

section
lemma chord_ceiling (hd : 0 < D) (hs : 0.866*D ≤ s) (hh : 0 < h) (hh' : h ≤ s)
    (hr : 0 < r) (hg : 0 < g) (hP : P = D^2-s^2) (h₀ : 0 < P)
    (hk : 2*p*r = P+r^2) (he : g^2 = D^2*h^2-(P+h^2)^2/4)
    (hf : 2*(p*r*(P+h^2)+r*h*g) ≤ D^2*P) (hpr : 2*D*r ≥ P) :
    h ≤ 2*s-D := by
  by_contra! hx
  have hx' : 0.73*D ≤ h := by linarith only [hx,hs,hd]
  have hl : 0.7*D^2 ≤ P+h^2 := by
    have h₁ : 0.866*D ≤ s := hs
    have h₂ := mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ 3*s+3*0.866*D-4*D by linarith only [hs,hd])
    linarith only [h₂,hP,sq_nonneg D,(sq_le_sq₀ (by linarith only [hs,hd]) hh.le).mpr hx.le]
  have hu : P+h^2 ≤ D^2 := by linarith only [hP,(sq_le_sq₀ hh.le (hh.le.trans hh')).mpr hh']
  have hhg : 0.5*D^2 ≤ g := by
    apply (sq_le_sq₀ (by positivity) hg.le).mp
    linarith only [he,(sq_le_sq₀ (by positivity) (sq_nonneg D)).mpr hu,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) hh.le).mpr hx') (sq_nonneg D),
      sq_nonneg (D^2)]
  have h₁ := mul_le_mul hl (show P ≤ 2*p*r by linarith only [hk,sq_nonneg r]) h₀.le
    (by positivity : 0 ≤ P+h^2)
  have h₂ := mul_le_mul hhg (show 0.73*P ≤ 2*r*h by
    linarith only [hpr,mul_le_mul_of_nonneg_left hx' hr.le]) (by positivity : 0 ≤ 0.73*P)
    hg.le
  linarith only [hf,h₁,h₂,mul_pos (sq_pos_of_pos hd) h₀]

namespace ArcProfile
variable (A : ArcProfile D s t h)
include A

lemma big_squared (hr : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    (5/12)*D^2-0.8*(D^2-s^2) ≤ h^2 := by
  obtain ⟨hh,p,q,g,R,hg,he,hf⟩ := A
  have h₀ := sub_pos.mpr ((sq_lt_sq₀ R.mid.le R.pos.le).mpr R.gap)
  have hp := R.positive
  have hq := R.hq
  have h₁ : g ≤ p*h := by
    apply (sq_le_sq₀ hg.le (by positivity)).mp
    rw [mul_pow,R.outer]
    linarith only [he,mul_pos h₀ (sq_pos_of_pos hh),sq_nonneg (D^2-s^2)]
  have h₂ : D^2*(D^2-2*s^2+t^2) ≤ p*(p-q)*((D^2-s^2)+2*h^2) := by
    linarith only [hf,mul_le_mul_of_nonneg_left h₁ (mul_pos R.diff hh).le]
  have h₃ : D^2 ≤ 4*p^2/3 := by
    linarith only [R.outer,R.chord,(sq_le_sq₀ R.low_pos.le R.pos.le).mpr
      (show 2*s-D ≤ D by linarith only [R.gap])]
  have h₄ : 3*D^2*(p-q) ≤ 4*p*(D^2-s^2) := by
    linarith only [mul_le_mul_of_nonneg_right h₃ R.diff.le,
      mul_nonneg (mul_nonneg hp.le hq) R.diff.le,congrArg (fun r => p*r) R.outer,
      congrArg (fun r => p*r) R.inner]
  have h₅ : 5*D^2*(p+q) ≤ 12*p*(D^2-s^2+2*h^2) := by
    apply le_of_mul_le_mul_left _ h₀
    have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 5*(D^2-s^2) ≤ 12*(D^2-2*s^2+t^2) by linarith only [hr]) (sq_nonneg D))
      (add_nonneg hp.le hq)
    linarith only [hh',mul_le_mul_of_nonneg_right h₂ (add_nonneg hp.le hq),
      congrArg (fun r => p*(D^2-s^2+2*h^2)*r) R.outer,
      congrArg (fun r => p*(D^2-s^2+2*h^2)*r) R.inner]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₄,h₅,mul_pos hp h₀]

end ArcProfile
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma height_param :
    ∃ p : ℝ, 0 < p ∧ dist a z ≤ p ∧ p^2 = D^2-dist b c^2/4 ∧
      2*p*dist a z = D^2-s^2+dist a z^2 ∧ p*dist a z = along a b z := by
  let p := along a b z / dist a z
  have hr := dist_pos.mpr F.az
  have hp : p*dist a z = along a b z := div_mul_cancel₀ _ hr.ne'
  have h₁ := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have h₂ : 2*p*dist a z = D^2-s^2+dist a z^2 := by linarith only [F.proj_b,hp]
  have hu : dist a z ≤ p := le_of_mul_le_mul_right
    (show dist a z * dist a z ≤ p*dist a z by linarith only [h₂,F.gap_sq]) hr
  refine ⟨p,hr.trans_le hu,hu,?_,h₂,hp⟩
  apply mul_right_cancel₀ (sq_pos_of_pos hr).ne'
  linarith only [h₁,congrArg (fun r => r^2) h₂]

lemma profile_aux {p : ℝ} (hp : 0 < p) (ho : p^2 = D^2-dist b c^2/4)
    (hay : dist a y = s) (hby : dist b y = dist b c)
    (ht : turn b a c * turn b a y < 0) :
    ∃ g : ℝ, 0 < g ∧ g^2 = D^2*dist b c^2-(D^2-s^2+dist b c^2)^2/4 ∧
      D^2*(D^2-s^2+dist c y^2/2) =
        p^2*(D^2-s^2+dist b c^2)+p*dist b c*g := by
  have hd := dist_pos.mpr F.ne
  have hba := (dist_comm _ _).trans F.ab
  have h₁ : along b a c = dist b c^2/2 := by
    have h := along_eq b a c
    rw [hba,F.ac] at h
    linarith only [h]
  have h₂ : along b a y = (D^2-s^2+dist b c^2)/2 := by
    have h := along_eq b a y
    rw [hba,hay,hby] at h
    linarith only [h]
  have h₃ : |turn b a c| = p*dist b c := by
    have h := coords b a c
    rw [h₁,hba] at h
    apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg hp.le hd.le)).mp
    rw [sq_abs,mul_pow,ho]
    linarith only [h]
  refine ⟨|turn b a y|,abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt ht)),?_,?_⟩
  · have h := coords b a y
    rw [h₂,hba,hby] at h
    rw [sq_abs]
    linarith only [h]
  have h₄ := coord_dot b a c y
  rw [hba,h₁,h₂] at h₄
  have h₅ := along_eq b c y
  rw [hby] at h₅
  rw [← h₃,← abs_mul,abs_of_neg ht,ho]
  linarith only [h₄,congrArg (fun x => D^2*x) h₅]

lemma forest_profile (G : HighField X D s t) (hay : dist a y = s)
    (hby : dist b y = dist b c) (hzy : dist z y = t) (ht : turn b a c * turn b a y < 0) :
    ArcProfile D s t (dist b c) := by
  obtain ⟨p,hp,hp',ho,he,hp₁⟩ := F.height_param
  obtain ⟨g,hg,hg',he'⟩ := F.profile_aux hp ho hay hby ht
  have hr := dist_pos.mpr F.az
  have h₁ := along_eq a z y
  have h₂ := along_eq a b y
  have h₃ := along_eq a c y
  rw [hay,hzy] at h₁
  rw [F.ab,hay,hby] at h₂
  rw [F.ac,hay] at h₃
  have h₄ : 2*p*along a z y = dist a z*(along a b y+along a c y) := by
    apply mul_left_cancel₀ hr.ne'
    have h₅ := F.proj_both y
    rw [← hp₁] at h₅
    linarith only [h₅]
  have hu : p*(D^2-2*s^2+t^2) = dist a z*(D^2-s^2+dist c y^2/2) := by
    linarith only [congrArg (fun r => p*r) h₁,h₄,congrArg (fun r => dist a z*r) h₂,
      congrArg (fun r => dist a z*r) h₃,congrArg (fun r => dist a z*r) ho,
      congrArg (fun r => p*r) he]
  have hf : D^2*(D^2-2*s^2+t^2) =
      p*dist a z*(D^2-s^2+dist b c^2)+dist a z*dist b c*g := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [congrArg (fun r => D^2*r) hu,congrArg (fun r => dist a z*r) he']
  have hc := chord_ceiling G.pos G.lower (dist_pos.mpr F.ne) F.cap_bc hr hg rfl
    (sub_pos.mpr ((sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap)) he hg'
    (by linarith only [hf,mul_le_mul_of_nonneg_left G.half_gap.le (sq_nonneg D)])
    (by linarith only [he,F.axial,hp₁,sq_nonneg (dist a z)])
  have R : Radial D s s (dist b c) p (p-dist a z) :=
    ⟨G.pos,by linarith only [G.lower,G.pos],G.gap,by linarith only [G.gap],le_rfl,
      sq_cap hc,hp.le,sub_nonneg.mpr hp',ho,by linarith only [ho,he]⟩
  exact ⟨dist_pos.mpr F.ne,p,p-dist a z,g,R,hg,hg',by rwa [sub_sub_cancel]⟩

end FixedCorner
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
structure FullClaim (X : Finset Pt) (D s t : ℝ) (a u v b c z w : Pt) : Prop
    extends FanEnds X D s a u v where
  marked : a ∈ claims X D s t
  L : FixedCorner X D s u a b z
  R : FixedCorner X D s v a c w
  M : FanSeat X D s t v a z
  N : FanSeat X D s t u a w

lemma HighField.full_claim (G : HighField X D s t) (h : a ∈ claims X D s t) :
    ∃ u v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨u,v,A,h₁,h₂,_⟩ := G.claim_pair h
  obtain ⟨b,z,L,M⟩ := A.forward G h₂
  obtain ⟨c,w,R,N⟩ := A.rev.forward G h₁
  exact ⟨u,v,b,c,z,w,A,h,L,R,M,N⟩

namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : HighField X D s t)
include F

lemma swap : FullClaim X D s t a v u c b w z :=
  ⟨F.rev,F.marked,F.R,F.L,F.N,F.M⟩

include G

lemma zc : dist z c = t := by
  obtain ⟨x,hx,hvx,hzx⟩ := F.M.exists_t
  rcases G.no_extra F.R hx hvx with rfl|rfl
  · exact (G.lt.ne (hzx.symm.trans F.L.zb)).elim
  exact hzx

lemma uc' : dist u c = s :=
  F.L.forward G F.M F.ne F.R.xc F.R.ac (F.zc G)

lemma edge : FanEdge X D s a u v b :=
  ⟨F.xu,F.xa,F.xc,F.L.xc,F.ua,F.uc,F.L.ac,F.swap.uc' G,F.ne.symm,F.L.ne.symm⟩

lemma chords : dist a c = dist a b := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  have hn : b ≠ c := fun h => G.lt.ne ((F.zc G).symm.trans (h ▸ F.L.zc))
  have h := equal_cross_axis hbc (G.rest_limit F.L.hz F.R.xz)
    G.tpos G.lt hn ((dist_comm _ _).trans F.L.zc) ((dist_comm _ _).trans F.R.zc)
    ((dist_comm _ _).trans (F.swap.zc G)) ((dist_comm _ _).trans (F.zc G))
    (F.L.zb.trans F.R.zb.symm)
  rw [dist_comm a c,dist_comm a b,h]

lemma profile : ArcProfile D s t (dist a b) := by
  have H := F.edge G
  have K := F.swap.edge G
  obtain ⟨e,he,h,k⟩ := H.orientation G.toTop
  have hh := K.next_r G.toTop G.positive (sign_neg he)
    (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
  apply F.L.forest_profile G (F.uc' G) (F.chords G) (F.zc G)
  exact Spin.opposed k (spin_neg.mp hh) he

lemma equation : D^2*deficit (fanAngle (active X D) a) (fanAngle (active X D) u) = D^2-s^2 := by
  have h := (F.edge G).length G.toTop
  rw [F.angle,F.L.ends.angle,deficit]
  linarith only [h]

lemma clear : ∀ x ∈ X, dist a x = D → x = u ∨ x = v := by
  intro x hx h
  by_cases k : x ∈ visible X a D
  · exact F.cases k
  have hh := mem_middleD.mpr (show x ∈ X ∧ dist a x = D ∧ x ∉ visible X a D from ⟨hx,h,k⟩)
  rw [(G.claim_clear F.marked).1] at hh
  exact (notMem_empty _ hh).elim

lemma adjacent (h : Spin e a u v) (he : e^2=1) : Step (active X D) e u v := by
  obtain ⟨p,L⟩ := F.pins_paired.advance he F.U.right
  have B := F.U.after F.pins_paired L (fun K => F.ne (K.unique (F.orient h he).2))
  obtain rfl := (F.clear G p (active_sub B.right) (F.base_pin B)).resolve_left L.ne.symm
  exact L

end FullClaim
end

section
def profileHubs (X : Finset Pt) (D s t : ℝ) :=
  (hubs X D).filter fun a => ∃ b c z, FixedCorner X D s a b c z ∧ ArcProfile D s t (dist b c)

lemma profile_sub : profileHubs X D s t ⊆ hubs X D := filter_subset _ _

lemma FullClaim.left_profile (F : FullClaim X D s t a u v b c z w)
    (G : HighField X D s t) : u ∈ profileHubs X D s t :=
  mem_filter.mpr ⟨F.L.hub,a,b,z,F.L,F.profile G⟩

def broadWidth (D s : ℝ) := 0.64*D-0.4*√(D^2-s^2)

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma slant : 2*√(D^2-s^2) ≤ D := by
  apply (sq_le_sq₀ (by positivity) G.pos.le).mp
  rw [mul_pow,sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le))]
  linarith only [G.major]

lemma broad_pos : 0 < broadWidth D s := by
  unfold broadWidth;linarith only [G.pos,G.slant]

lemma broad_le (R : ArcProfile D s t r) (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    broadWidth D s ≤ r := by
  apply (sq_le_sq₀ G.broad_pos.le R.1.le).mp
  have hh := sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le))
  unfold broadWidth
  linarith only [R.big_squared h,hh,
    mul_le_mul_of_nonneg_right G.slant (sqrt_nonneg (D^2-s^2)),sq_nonneg D,sq_nonneg (√(D^2-s^2))]

lemma profile_width (ha : a ∈ profileHubs X D s t) (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    broadWidth D s ≤ widthD X D a := by
  obtain ⟨_,b,c,z,F,R⟩ := mem_filter.mp ha
  exact (G.broad_le R h).trans F.ends.chord

end HighRay

namespace DoubleWay
variable (H : DoubleWay X D s t a p b q) (G : HighField X D s t)
  (J : Jump (outer X D s) e a p b q)
include H G J

lemma trapezoid : PairedGap D s a p b q := by
  obtain ⟨z,_,L,_⟩ := H.pair
  exact (L.joined G.toHighRay J).paired H.bp ((dist_comm _ _).trans H.aq)

lemma ratio : 12*(s^2-t^2) ≤ 7*(D^2-s^2) :=
  H.pair.ratio (H.trapezoid G J) G.toTop (outer_X J.edge.left) (outer_X J.other.left)

lemma side_width (h : 0 < wayCost X D s t a b) :
    a ∈ profileHubs X D s t ∧ broadWidth D s ≤ dist b q := by
  obtain ⟨c,z,y,w,F,W,_⟩ := clash_witness (pos_way h)
  obtain ⟨_,v,_,hv,_⟩ := H.pair
  obtain ⟨h₁,h₂,h₃⟩ := F.center_length G W J H.aq ⟨v,hv⟩
  have R := F.forest_profile G H.aq h₁ h₂ h₃
  exact ⟨mem_filter.mpr ⟨F.hub,b,c,z,F.toFixedCorner,R⟩,h₁.symm ▸ G.broad_le R (H.ratio G J)⟩

lemma has_profile : ∃ x ∈ profileHubs X D s t, x = a ∨ x = b := by
  have h := H.first
  unfold endCost at h
  rcases cost_split h with k|k
  · exact ⟨a,(H.side_width G J k).1,.inl rfl⟩
  exact ⟨b,(H.swap.side_width G J.swap k).1,.inr rfl⟩

lemma two : 2 ≤ (profileHubs X D s t).card := by
  obtain ⟨x,hx,h⟩ := H.has_profile G J
  obtain ⟨y,hy,k⟩ := H.rev.has_profile G J.rev
  refine one_lt_card.mpr ⟨x,hx,y,hy,?_⟩
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · exact J.edge.ne
  · exact J.across.ac
  · exact J.front.bc.symm
  exact J.other.ne

end DoubleWay

lemma HighRay.width_minimum (G : HighRay X D s t)
    (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    (profileHubs X D s t).card * broadWidth D s ≤ ∑ a ∈ hubs X D, widthD X D a := by
  have h₁ := sum_le_sum fun _ ha => G.profile_width ha h
  rw [sum_const,nsmul_eq_mul] at h₁
  exact h₁.trans (sum_le_sum_of_subset_of_nonneg profile_sub (fun a _ _ => widthD_nonneg a G.pos))
end

section
lemma Step.restrict (L : Step C e a p) (h : A ⊆ C) (H : Held A)
    (ha : a ∈ A) (hp : p ∈ A) : Step A e a p :=
  ⟨H,L.sign,ha,hp,L.ne,fun _ hx => L.side (h hx)⟩

lemma Top.pin_jump (T : Top X D s) (J : Jump (outer X D s) e a p b q)
    (ha : a ∈ active X D) (hp : p ∈ active X D) : Jump (active X D) e a p b q :=
  ⟨T.pins_paired,J.edge.restrict pin_outer T.held ha hp,(T.tip_outer ha).mp J.start,
    (T.tip_outer hp).mp J.finish,J.diff⟩

lemma Jump.cross_width (J : Jump C 1 a p b q) (hd : 0 < D) (hs : s^2 ≤ D^2) (hab : dist a b = D)
    (hpq : dist p q = D) (h : dist b p = s) (k : dist a q = s) :
    dist a p ≤ D*separationAngle C a ∧ dist b q ≤ D*separationAngle C a := by
  have h₁ := along_eq a b q
  have h₂ := along_eq a p b
  rw [hab,k] at h₁
  rw [hab,dist_comm p b,h] at h₂
  have h₃ : dist a p^2+dist b q^2 ≤ (D*separationAngle C a)^2 := by
    linarith only [J.gap_cos hab hpq,h₁,h₂,
      hs,
      mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=separationAngle C a))
        (sq_nonneg D)]
  have h₄ := mul_nonneg hd.le J.gap_positive
  exact ⟨le_of_sq_le_sq (by linarith only [h₃,sq_nonneg (dist b q)]) h₄,
    le_of_sq_le_sq (by linarith only [h₃,sq_nonneg (dist a p)]) h₄⟩

namespace DoubleWay
variable (H : DoubleWay X D s t a p b q) (G : HighField X D s t)
  (J : Jump (outer X D s) e a p b q) (hj : 3 ≤ components X D)
include H G

lemma restrict (J : Jump (outer X D s) e a p b q) :
    Jump (active X D) e a p b q :=
  G.pin_jump J (endCost_pins H.first).1 (endCost_pins H.last).1

lemma wide (J : Jump (outer X D s) 1 a p b q) :
    broadWidth D s ≤ D*separationAngle (active X D) a := by
  have K := H.restrict G J
  have h := K.cross_width G.pos ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le) (G.base_pin K.start.toBase) (G.base_pin K.finish.toBase) H.bp H.aq
  have hh := H.first
  unfold endCost at hh
  rcases cost_split hh with k|k
  · exact (H.side_width G J k).2.trans h.2
  exact (H.swap.side_width G J.swap k).2.trans h.1

include J hj

lemma strict_width : √(D^2-s^2) < broadWidth D s := by
  have h₁ : (2:ℝ) ≤ (profileHubs X D s t).card := by exact_mod_cast H.two G J
  have h₂ : (3:ℝ) ≤ components X D := by exact_mod_cast hj
  have h₃ := (mul_le_mul_of_nonneg_right h₁ G.broad_pos.le).trans (G.width_minimum (H.ratio G J))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (D^2-s^2))
  unfold broadWidth at *
  linarith only [h₃,h₄,G.span,mul_lt_mul_of_pos_right pi_lt_d20 G.pos,G.pos]

lemma same_end (h : 0 < wayCost X D s t a b) : 0 < wayCost X D s t p q := by
  have k := H.last
  unfold endCost at k
  rcases cost_split k with k|k
  · exact k
  have h₁ := (H.side_width G J h).2
  have h₂ := (H.rev.swap.side_width G J.rev.swap k).2
  rw [dist_comm p a] at h₂
  have hl := H.strict_width G J hj
  have hh := mul_lt_mul (hl.trans_le h₂) (hl.trans_le h₁).le
    (sqrt_pos.mpr (sub_pos.mpr ((sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap))) dist_nonneg
  rw [← sq,sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le)),
    (H.trapezoid G J).product] at hh
  exact (lt_irrefl _ hh).elim

end DoubleWay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def insideNext (C A : Finset Pt) := A.filter (fun a => around C 1 a ∈ A)

def commonNext (C A : Finset Pt) :=
  (insideNext C A).filter (fun a => ∃ u, Base C u a ∧ Base C u (around C 1 a))

lemma mem_insideNext (F : Step C 1 a b) (ha : a ∈ A) (hb : b ∈ A) :
    a ∈ insideNext C A := mem_filter.mpr ⟨ha,by rwa [around_eq F]⟩

lemma Jump.no_common (J : Jump C 1 a p b q) : a ∉ commonNext C A := by
  intro h
  obtain ⟨_,u,B,K⟩ := mem_filter.mp h
  rw [around_eq J.edge] at K
  have he := J.start.unique (Base.common_tip J.edge B.flip K.flip)
  exact J.not_bp (he.symm ▸ K)

lemma Held.inside_strict (H : Held C) (ha : A.Nonempty) (h : A ⊆ C)
    (hk : A.card < C.card) : (insideNext C A).card < A.card := by
  by_contra! hh
  have he := eq_of_subset_of_card_le (show insideNext C A ⊆ A from filter_subset _ _) hh
  obtain ⟨x,hx⟩ := ha
  have h₀ := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  obtain ⟨p,W,hp⟩ := H.walk (by omega) (h hx)
  have h₁ : ∀ n : ℕ, p n ∈ A := by
    intro n
    induction n with
    | zero => rwa [hp]
    | succ i ih =>
      have hi := (mem_filter.mp (show p i ∈ insideNext C A from he.symm ▸ ih)).2
      rwa [around_eq (W.cyclic_step i)] at hi
  apply hk.not_ge
  apply card_le_card
  intro y hy
  obtain ⟨i,_,_,rfl⟩ := W.onto 0 hy
  exact h₁ i

lemma Top.hub_step_limit (T : Top X D s) (h : A ⊆ hubs X D) (k : A.Nonempty) :
    (insideNext (active X D) A).card < A.card :=
  T.held.inside_strict k (h.trans hubs_pin) (by
    have := T.hub_bound
    have := T.positive_components
    have := card_le_card h
    omega)

def claimEnds (X : Finset Pt) (D s t : ℝ) :=
  linked (hubs X D) (claims X D s t) D

lemma claimEnds_sub : claimEnds X D s t ⊆ hubs X D := linked_sub

lemma FullClaim.left_end (F : FullClaim X D s t a u v b c z w) :
    u ∈ claimEnds X D s t :=
  mem_linked.mpr ⟨F.L.hub,a,F.marked,F.L.ab⟩

namespace HighField
variable (G : HighField X D s t)
include G

lemma claim_ends (h : a ∈ claims X D s t) (hu : u ∈ X) (hau : dist a u = D) :
    ∃ v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨i,j,b,c,z,w,F⟩ := G.full_claim h
  rcases F.clear G _ hu hau with rfl|rfl
  · exact ⟨_,_,_,_,_,F⟩
  exact ⟨_,_,_,_,_,F.swap⟩

lemma profiled : claimEnds X D s t ⊆ profileHubs X D s t := by
  intro u hu
  obtain ⟨hu,a,h,hua⟩ := mem_linked.mp hu
  obtain ⟨v,b,c,z,w,F⟩ := G.claim_ends h (hubs_X hu) ((dist_comm _ _).trans hua)
  exact F.left_profile G

lemma claims_next (hA : claimEnds X D s t ⊆ A) :
    (claims X D s t).card ≤ (commonNext (active X D) A).card := by
  let V := active X D
  apply relation_bound (fun a u => Base V a u ∧ Base V a (around V 1 u))
  · intro a ha
    obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
    have he : (1:ℝ)^2=1 := by norm_num
    rcases G.held.spin_or he F.U.left F.U.right F.V.right F.U.ne F.V.ne F.ne with h|h
    · have L := F.adjacent G h he
      have hh : Base V a u ∧ Base V a (around V 1 u) :=
        ⟨F.U,by rw [around_eq L];exact F.V⟩
      exact ⟨u,mem_filter.mpr ⟨mem_insideNext L (hA F.left_end) (hA F.swap.left_end),a,hh⟩,hh⟩
    have L := F.swap.adjacent G h he
    have hh : Base V a v ∧ Base V a (around V 1 v) :=
      ⟨F.V,by rw [around_eq L];exact F.U⟩
    exact ⟨v,mem_filter.mpr ⟨mem_insideNext L (hA F.swap.left_end) (hA F.left_end),a,hh⟩,hh⟩
  intro a _ b _ u _ h k
  exact G.common_unique h.1 h.2 k.1 k.2
    (G.pins_paired.step_around (by norm_num : (1:ℝ)^2=1) h.1.right).ne

lemma more_ends (ha : (claims X D s t).Nonempty) :
    (claims X D s t).card < (claimEnds X D s t).card := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨_,_,_,_,_,_,F⟩ := G.full_claim h
  exact (G.claims_next (Subset.refl _)).trans_lt ((card_le_card (filter_subset _ _)).trans_lt
    (G.hub_step_limit claimEnds_sub ⟨_,F.left_end⟩))

end HighField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
def dualLead (X : Finset Pt) (D s t : ℝ) :=
  (dualJumps X D s t 1).filter (fun m => 0 < wayCost X D s t m.1 (facing (outer X D s) 1 m.1))

lemma dual_sub : dualJumps X D s t e ⊆ allJumps X D s e := filter_subset _ _

lemma dual_witness (h : (a,p) ∈ dualJumps X D s t e) :
    ∃ b q, Jump (outer X D s) e a p b q ∧ DoubleWay X D s t a p b q := by
  have J := mate_jump (dual_sub h)
  exact ⟨_,_,J,(mem_filter.mp h).2⟩

lemma dualLead_mem (J : Jump (outer X D s) 1 a p b q) :
    (a,p) ∈ dualLead X D s t ↔ DoubleWay X D s t a p b q ∧ 0 < wayCost X D s t a b := by
  rw [dualLead,mem_filter,dual_mem J]
  change _ ∧ 0 < wayCost X D s t a (facing _ _ a) ↔ _
  rw [facing_eq J.start]

lemma dual_both (X : Finset Pt) (D s t : ℝ) :
    (dualJumps X D s t 1).card = 2*(dualLead X D s t).card := by
  let E := dualLead X D s t
  let U := dualJumps X D s t 1
  have k : E ⊆ U := filter_subset _ _
  have h₁ : E.card ≤ (U \ E).card := by
    apply relation_bound (fun m n => Jump (outer X D s) 1 m.1 m.2 n.1 n.2)
    · rintro ⟨a,p⟩ h
      obtain ⟨b,q,J,H⟩ := dual_witness (k h)
      have hh := wayCost_only ((dualLead_mem J).mp h).2
      exact ⟨(b,q),mem_sdiff.mpr ⟨(dual_mem J.swap).mpr H.swap,
        fun r => ((dualLead_mem J.swap).mp r).2.ne' hh⟩,J⟩
    intro m _ n _ _ _ A B
    exact Prod.ext (A.swap.unique B.swap).1 (A.swap.unique B.swap).2
  have h₂ : (U \ E).card ≤ E.card := by
    apply relation_bound (fun m n => Jump (outer X D s) 1 m.1 m.2 n.1 n.2)
    · rintro ⟨a,p⟩ h
      obtain ⟨h,hn⟩ := mem_sdiff.mp h
      obtain ⟨b,q,J,H⟩ := dual_witness h
      have hc := H.first
      rw [endCost] at hc
      have ht := (cost_split hc).resolve_left (fun w => hn ((dualLead_mem J).mpr ⟨H,w⟩))
      exact ⟨(b,q),(dualLead_mem J.swap).mpr ⟨H.swap,ht⟩,J⟩
    intro m _ n _ _ _ A B
    exact Prod.ext (A.swap.unique B.swap).1 (A.swap.unique B.swap).2
  have h₃ := card_sdiff_add_card_eq_card k
  change U.card = 2*E.card
  omega

namespace HighField
variable (G : HighField X D s t) (hj : 3 ≤ components X D)
include G hj

lemma dual_bound :
    (dualLead X D s t).card ≤
      (insideNext (active X D) (profileHubs X D s t) \ commonNext (active X D) (profileHubs X D s t)).card := by
  apply relation_bound (fun m a => m.1 = a)
  · rintro ⟨a,p⟩ h
    obtain ⟨b,q,J,H⟩ := dual_witness (mem_filter.mp h).1
    have ha := ((dualLead_mem J).mp h).2
    have hp := H.same_end G J hj ha
    have K := H.restrict G J
    exact ⟨a,mem_sdiff.mpr ⟨mem_insideNext K.edge (H.side_width G J ha).1
      (H.rev.side_width G J.rev hp).1,K.no_common⟩,rfl⟩
  intro m hm n hn _ _ h k
  exact jumps_fst (dual_sub (mem_filter.mp hm).1) (dual_sub (mem_filter.mp hn).1) (h.trans k.symm)

lemma joint_limit (h : (dualJumps X D s t 1).Nonempty) :
    (claims X D s t).card + (dualLead X D s t).card < (profileHubs X D s t).card := by
  obtain ⟨⟨a,p⟩,h⟩ := h
  obtain ⟨b,q,J,H⟩ := dual_witness h
  have hn := card_pos.mp (show 0 < (profileHubs X D s t).card by
    have := H.two G J
    omega)
  have := G.hub_step_limit profile_sub hn
  have := G.dual_bound hj
  have := G.claims_next G.profiled
  have h₀ := card_sdiff_add_card_eq_card (show commonNext (active X D) (profileHubs X D s t) ⊆
    insideNext (active X D) (profileHubs X D s t) from filter_subset _ _)
  omega

end HighField
end

section
def wideSeams (X : Finset Pt) (D s : ℝ) :=
  (seams (active X D) 1).filter (fun m => broadWidth D s ≤ D*separationAngle (active X D) m.1)

namespace HighField
variable (G : HighField X D s t)
include G

lemma dual_wide : (dualJumps X D s t 1).card ≤ (wideSeams X D s).card := by
  apply relation_bound (fun m n => m.1 = n.1)
  · rintro ⟨a,p⟩ h
    obtain ⟨b,q,J,H⟩ := dual_witness h
    exact ⟨(a,b),mem_filter.mpr ⟨mem_seams.mpr (H.restrict G J).seam,H.wide G J⟩,rfl⟩
  intro m hm n hn _ _ h k
  exact jumps_fst (dual_sub hm) (dual_sub hn) (h.trans k.symm)

lemma partial_span (hj : 3 ≤ components X D) {k : ℕ} (hk : k ≤ 4)
    (hl : k ≤ (dualJumps X D s t 1).card) :
    2*(∑ a ∈ hubs X D, widthD X D a) + k*broadWidth D s + 4*√(D^2-s^2) ≤ 2*π*D := by
  obtain ⟨W,hW,hk'⟩ := exists_subset_card_eq (hl.trans G.dual_wide)
  have hs : W ⊆ seams (active X D) 1 := hW.trans (filter_subset _ _)
  let f : Pt × Pt → ℝ := fun m => D*separationAngle (active X D) m.1
  have h₁ : ∀ m ∈ W, broadWidth D s ≤ f m :=
    fun _ hm => (mem_filter.mp (hW hm)).2
  have h₂ : ∀ m ∈ seams (active X D) 1 \ W, 2*√(D^2-s^2) ≤ f m :=
    fun _ hm => G.seam_width (mem_seams.mp (mem_sdiff.mp hm).1)
  have h₃ := sum_le_sum h₁
  have h₄ := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul,hk'] at h₃
  rw [sum_const,nsmul_eq_mul] at h₄
  have h₅ := card_sdiff_add_card_eq_card hs
  rw [G.component_count (by norm_num : (1:ℝ)^2=1),hk'] at h₅
  have h₆ : (2:ℝ) ≤ (seams (active X D) 1 \ W).card := by
    exact_mod_cast (show 2 ≤ (seams (active X D) 1 \ W).card by omega)
  have h₇ := sum_sdiff hs (f:=f)
  have h₈ : k*broadWidth D s + 4*√(D^2-s^2) ≤ ∑ m ∈ seams (active X D) 1, f m := by
    linarith only [h₃,h₄,h₇,mul_le_mul_of_nonneg_right h₆ (sqrt_nonneg (D^2-s^2))]
  have hu := sum_le_sum_of_subset_of_nonneg (show hubs X D ⊆ active X D from hubs_pin)
    (f:=widthD X D) (fun a _ _ => widthD_nonneg a G.pos)
  unfold widthD at hu ⊢
  unfold f at h₈
  rw [← mul_sum,← mul_sum] at hu
  rw [← mul_sum] at h₈
  rw [← mul_sum]
  linarith only [hu,h₈,congrArg (fun r => D*r) G.pins_paired.full_turn]

lemma no_five_wide (hj : 3 ≤ components X D) (h : (dualJumps X D s t 1).Nonempty)
    {k : ℕ} (hk : k ≤ 4) (hl : k ≤ (dualJumps X D s t 1).card) :
    2*(profileHubs X D s t).card+k < 10 := by
  obtain ⟨⟨a,p⟩,h⟩ := h
  obtain ⟨b,q,J,H⟩ := dual_witness h
  by_contra! hn
  have hn' : (10:ℝ) ≤ 2*(profileHubs X D s t).card + k := by exact_mod_cast hn
  have h' := mul_le_mul_of_nonneg_right hn' G.broad_pos.le
  have hp := G.width_minimum (H.ratio G J)
  have hw := G.partial_span hj hk hl
  unfold broadWidth at h' hp hw
  linarith only [h',hp,hw,G.pos,mul_lt_mul_of_pos_right pi_lt_d20 G.pos]

lemma dual_limit (hj : 3 ≤ components X D) (h : (dualJumps X D s t 1).Nonempty) :
    (dualJumps X D s t 1).card = 2 ∧ (claims X D s t).card ≤ 1 := by
  have hh := card_pos.mpr h
  have := dual_both X D s t
  have := G.joint_limit hj h
  have := G.no_five_wide hj h (show 2 ≤ 4 by decide) (by omega)
  have hk : (dualJumps X D s t 1).card < 4 := by
    by_contra! hk
    have := G.no_five_wide hj h le_rfl hk
    omega
  omega

end HighField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace HighSmall
variable (G : HighSmall X D s t l)
include G

lemma echo_far (H : Echo X D s t a b c z x) (hm : (middleD X D a).card ≤ 1)
    (hb : b ∈ closeLeaves X D l) : False := by
  obtain ⟨u,hu,hbu⟩ := active_support hb
  have hv : u ∈ active X D := active_sub hu
  have hau := (dist_comm a u).trans (G.same (active_sub hb) hv hbu H.ends.xu
    ((dist_comm b a).trans H.ends.ua))
  have hzu : dist z u = t := by
    by_cases hn : u = x
    · exact hn.symm ▸ H.zx
    rw [H.ends.third H.hx hm (active_sub hv) hau (ne_of_length hbu G.M.pos).symm hn,H.zc]
  have hi : 2 * (along a z u - along a z b) = s^2-t^2 := by
    have h := along_eq a z u
    have k := along_eq a z b
    rw [hau,hzu] at h
    rw [H.ends.ua,H.zb] at k
    linarith
  have hq : along a z u - along a z b ≤ dist a z*l := by
    apply le_of_sq_le_sq _ (mul_nonneg dist_nonneg G.M.pos.le)
    rw [mul_pow,← hbu,dist_comm b u,← coords_dist]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hp := mul_lt_mul_of_pos_right H.small G.M.pos
  have hr := mul_lt_mul_of_pos_left G.width (sub_pos.mpr G.gap)
  linarith only [hr,hp,hi,hq,G.reserve_scale,mul_pos G.pos (sub_pos.mpr G.gap)]

lemma echo_leaf (ha : a ∈ hubs X D) (hm : (middleD X D a).card ≤ 1)
    (he : 2 ≤ (fanEchoes X D s t a).card) : leafSurplus (closeLeaves X D l) D a = 0 := by
  have h : fanEchoes X D s t a = visible X a D :=
    eq_of_subset_of_card_le (filter_subset _ _) ((G.ends_card ha).trans_le he)
  have hh : shell (closeLeaves X D l) a D ⊆ middleD X D a := by
    intro b hb
    obtain ⟨hb',hab⟩ := mem_shell.mp hb
    refine mem_middleD.mpr ⟨active_sub (active_sub hb'),hab,fun hv => ?_⟩
    obtain ⟨c,L⟩ := G.another_end ha hv
    obtain ⟨z,x,H⟩ := L.echo G.toHighRay hm (mem_filter.mp (show b ∈ fanEchoes X D s t a by
      rw [h];exact hv)).2
    exact G.echo_far H hm hb'
  exact Nat.sub_eq_zero_of_le ((card_le_card hh).trans hm)

end HighSmall
end

section
def nearTips (X : Finset Pt) (D l : ℝ) := linked (tipsD X D) (rest X D) l

def savedHubs (X : Finset Pt) (D l : ℝ) :=
  (hubs X D).filter fun a =>
    middleD X D a = ∅ ∧ (shell (hubs X D) a D).Nonempty ∧ a ∉ nearHubs X D l

structure TinyStar (X : Finset Pt) (D s l : ℝ) (a b c z w y : Pt) : Prop
    extends FixedCorner X D s a b c z where
  db : b ∈ tipsD X D
  dc : c ∈ tipsD X D
  al : dist a z = l
  bc : dist b c = l
  hw : w ∈ rest X D
  hy : y ∈ rest X D
  bw : dist b w = l
  cy : dist c y = l

lemma TinyStar.rev (H : TinyStar X D s l a b c z w y) : TinyStar X D s l a c b z y w :=
  ⟨H.swap,H.dc,H.db,H.al,(dist_comm _ _).trans H.bc,H.hy,H.hw,H.cy,H.bw⟩

def starExceptions (X : Finset Pt) (D s l : ℝ) :=
  (hubs X D).filter fun a => ∃ b c z w y, TinyStar X D s l a b c z w y

lemma nearTips_sub : nearTips X D l ⊆ tipsD X D := linked_sub

namespace HighSmall
variable (G : HighSmall X D s t l)
include G

lemma near_empty (ha : a ∈ nearHubs X D l) : middleD X D a = ∅ := by
  obtain ⟨hu,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends hu (show (1:ℝ)^2=1 by norm_num)
  exact G.fixed_empty (G.shortest_corner L hz haz)

lemma star_exception (ha : a ∈ nearHubs X D l)
    (hn : 2 ≤ (shell (nearTips X D l) a D).card)
    (hc : 2 ≤ (shell (closeLeaves X D l) a D).card) : a ∈ starExceptions X D s l := by
  obtain ⟨hu,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends hu (show (1:ℝ)^2=1 by norm_num)
  have F := G.shortest_corner L hz haz
  have hr : (shell X a D).card ≤ 2 := by
    rw [← G.ends_card hu]
    apply card_le_card
    intro x hx
    by_contra h
    have hm : x ∈ middleD X D a := mem_sdiff.mpr ⟨hx,h⟩
    rw [G.fixed_empty F] at hm
    exact notMem_empty _ hm
  have h₁ : shell (nearTips X D l) a D = shell X a D :=
    eq_of_subset_of_card_le (shell_mono (nearTips_sub.trans (tipsD_sub.trans active_sub))) (hr.trans hn)
  have h₂ : shell (closeLeaves X D l) a D = shell X a D :=
    eq_of_subset_of_card_le (shell_mono (active_sub.trans active_sub)) (hr.trans hc)
  have hb : b ∈ shell X a D := visible_sub L.ha
  obtain ⟨hb',w,hw,hbw⟩ := mem_linked.mp (shell_sub (h₁.symm ▸ hb) : b ∈ nearTips X D l)
  obtain ⟨hc',y,hy,hcy⟩ := mem_linked.mp (shell_sub (show c ∈ shell (nearTips X D l) a D by
    rw [h₁];exact visible_sub L.hc))
  have hb'' : b ∈ closeLeaves X D l := shell_sub (show b ∈ shell (closeLeaves X D l) a D by
    rw [h₂];exact hb)
  obtain ⟨u,hu',hbu⟩ := active_support hb''
  have hau := (dist_comm a u).trans (G.same F.vb (active_sub hu') hbu F.xa ((dist_comm b a).trans F.ab))
  have huc := (G.no_extra F (active_sub (active_sub hu')) hau).resolve_left (ne_of_length hbu G.M.pos).symm
  exact mem_filter.mpr ⟨hu,b,c,z,w,y,F,hb',hc',haz,huc ▸ hbu,hw,hy,hbw,hcy⟩

lemma hub_charge (ha : a ∈ hubs X D) :
    leafSurplus (closeLeaves X D l) D a + (shell (nearTips X D l) a D).card +
      (if a ∈ nearHubs X D l then 1 else 0) + (if a ∈ savedHubs X D l then 1 else 0) +
      (fanRises X D s t a).card + (fanEchoes X D s t a).card ≤
      1 + (shell (tipsD X D) a D).card + 2*(middleD X D a).card +
        (if a ∈ starExceptions X D s l then 1 else 0) := by
  have := G.leaf_count ha
  have := G.fan_cost ha
  have h₁ := card_le_card (shell_mono (x:=a) (l:=D) G.close_tips)
  have h₂ := card_le_card (shell_mono (x:=a) (l:=D) (nearTips_sub (X:=X) (D:=D) (l:=l)))
  have h₃ := card_le_card (rises_hub (X:=X) (D:=D) (s:=s) (t:=t) (a:=a))
  have h₄ : (fanEchoes X D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.ends_card ha)
  by_cases hs : a ∈ savedHubs X D l
  · obtain ⟨_,hm,hk,hn⟩ := mem_filter.mp hs
    have := card_pos.mpr hk
    have := card_eq_zero.mpr hm
    rw [if_pos hs,if_neg hn]
    unfold leafSurplus
    omega
  rw [if_neg hs]
  by_cases hn : a ∈ nearHubs X D l
  · have := card_eq_zero.mpr (G.near_empty hn)
    rw [if_pos hn]
    have h : 2 ≤ (shell (nearTips X D l) a D).card → 2 ≤ (shell (closeLeaves X D l) a D).card →
        a ∈ starExceptions X D s l := G.star_exception hn
    unfold leafSurplus
    split
    · omega
    · rename_i hk
      by_cases hq : 2 ≤ (shell (nearTips X D l) a D).card
      · have := mt (h hq) hk
        omega
      omega
  rw [if_neg hn]
  by_cases hm : (middleD X D a).card ≤ 1 ∧ 2 ≤ (fanEchoes X D s t a).card
  · rw [G.echo_leaf ha hm.1 hm.2]
    omega
  unfold leafSurplus
  omega

end HighSmall
end

section
lemma sum_flag {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (∑ a ∈ B, if a ∈ A then 1 else 0) = A.card := by
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

lemma Bad.tips_close (G : Bad X D) (h : A ⊆ tipsD X D) :
    A.card ≤ 2*isolatedD X D + betweenCount (hubs X D) A D := by
  have ha : betweenCount (active X D) A D = A.card := by
    rw [between_comm]
    have hh : betweenCount A (active X D) D = ∑ _x ∈ A, 1 := by
      apply sum_congr rfl
      intro x hx
      rw [shell_active (active_sub (tipsD_sub (h hx))),tipsD_one (h hx)]
    rw [hh];simp
  rw [← ha,between_sum _ _ _ _ hubs_pin]
  exact Nat.add_le_add_right ((between_mono_right (V:=tipsD X D) h).trans_eq
    (between_self _ G.pos)) _

namespace HighSmall
variable (G : HighSmall X D s t l)
include G

lemma star_total :
    leafSum X (closeLeaves X D l) D + (nearTips X D l).card + (nearHubs X D l).card +
      (savedHubs X D l).card ≤
      (active X D).card + lostMiddle X D s t + (starExceptions X D s l).card := by
  have h := sum_le_sum fun a ha => G.hub_charge (a:=a) ha
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,G.middle_total] at h
  have h₁ : (rises X D s t).card = ∑ a ∈ hubs X D, (fanRises X D s t a).card := by
    simp only [rises,fanRises,card_filter,sum_fanDirs]
  have h₂ : (echoes X D s t).card = ∑ a ∈ hubs X D, (fanEchoes X D s t a).card := by
    simp only [echoes,fanEchoes,card_filter,sum_fanDirs]
  rw [← h₁,← h₂,sum_flag (show nearHubs X D l ⊆ hubs X D from linked_sub),
    sum_flag (show savedHubs X D l ⊆ hubs X D from filter_subset _ _),
    sum_flag (show starExceptions X D s l ⊆ hubs X D from filter_subset _ _)] at h
  have := G.echo_total
  have := G.few_extras
  have := G.ends_count
  have := G.tips_close (nearTips_sub (X:=X) (D:=D) (l:=l))
  have hi : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  unfold leafSum betweenCount at *
  omega

lemma star_need :
    (rest X D).card + (savedHubs X D l).card <
      distMult (rest X D) l + lostMiddle X D s t + (starExceptions X D s l).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    between_sum _ _ _ _ hubs_pin,G.smallGap.rest_count hubs_pin,
    ← show tipsD X D = active X D \ hubs X D from rfl,G.smallGap.rest_count tipsD_sub] at h
  have := card_rest X D
  have := G.leaf_min
  have := G.star_total
  unfold nearHubs nearTips at *
  omega

end HighSmall
end

section
namespace TinyStar
variable (H : TinyStar X D s l a b c z w y)
include H

lemma lp : 0 < l := (dist_pos.mpr H.ne).trans_eq H.bc

lemma ba : dist b a = D := (dist_comm _ _).trans H.ab

lemma wa (G : HighSmall X D s t l) : dist w a = s := G.forced H.xa H.hw H.ba H.bw

lemma key (G : HighSmall X D s t l) : 2*along b a w = D^2+l^2-s^2 := by
  have k := along_eq b a w
  rwa [H.ba,H.bw,dist_comm a w,H.wa G] at k

lemma square (G : HighSmall X D s t l) : along b a w^2 + l^4/4 = D^2*l^2 := by
  have k := corner_sq H.ne H.az H.ab H.ac H.zb H.zc
  rw [H.bc,H.al] at k
  linarith only [k,congrArg (fun r : ℝ => r^2) (H.key G)]

lemma strong (G : HighSmall X D s t l) : 0.99*D*l ≤ along b a w := by
  have hp : 0 ≤ along b a w := by
    linarith only [H.key G,sq_nonneg l,(sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap]
  apply le_of_sq_le_sq _ hp
  have h := (sq_lt_sq₀ H.lp.le (show 0 ≤ 0.157*D by linarith only [G.pos])).mpr G.width
  linarith only [H.square G,mul_lt_mul_of_pos_right h (sq_pos_of_pos H.lp),
    mul_pos (sq_pos_of_pos G.pos) (sq_pos_of_pos H.lp)]

lemma turn_half (G : HighSmall X D s t l) : turn b a w^2 = (l^2/2)^2 := by
  have h := coords b a w
  rw [H.ba,H.bw] at h
  linarith only [H.square G,h]

lemma acute (G : HighSmall X D s t l) : 0 ≤ along b c w := by
  have hc : along b a c = l^2/2 := by
    have h := along_eq b a c
    rw [H.ba,H.bc,H.ac] at h
    linarith
  have ht : turn b a c^2 = along b a w^2 := by
    have h := coords b a c
    rw [H.ba,H.bc,hc] at h
    linarith only [H.square G,h]
  have hi : -(l^2/2*along b a w) ≤ turn b a c*turn b a w := by
    rw [neg_le]
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity)
      ((show 0 ≤ 0.99*D*l by have := G.pos;have := H.lp; positivity).trans (H.strong G)))
    rw [neg_sq,mul_pow,mul_pow,ht,H.turn_half G,mul_comm]
  have h := coord_dot b a c w
  rw [hc,H.ba] at h
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos G.pos)
  linarith only [hi,h]

lemma shrink (G : HighSmall X D s t l) (hx : x ∈ X) (hwx : t ≤ dist w x) :
    dist w x < dist b x := by
  have hp : 0.57*D < dist b x := by
    linarith only [G.lower_t,G.width,H.bw,hwx,dist_triangle w b x,dist_comm b w,G.pos]
  have hh : dist b x^2 ≤ 2*along b a x := by
    have h := along_eq b a x
    rw [H.ba] at h
    linarith only [h,sq_cap (G.bound _ H.xa _ hx)]
  have hu : -(l^2/2*(D*dist b x)) ≤ turn b a w*turn b a x := by
    rw [neg_le]
    have := G.pos
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq,mul_pow,mul_pow,H.turn_half G]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h := coords b a x
    rw [H.ba] at h
    rw [mul_pow]
    linarith only [h,sq_nonneg (along b a x)]
  have E := coord_dot b a w x
  rw [H.ba] at E
  have h₁ := mul_le_mul (H.strong G) hh (sq_nonneg _)
    ((show 0 ≤ 0.99*D*l by have := G.pos;have := H.lp;positivity).trans (H.strong G))
  have h₂ : D*l < 0.99*dist b x^2-l*dist b x := by
    have := mul_lt_mul_of_pos_right G.width (show 0 < D+dist b x from add_pos_of_pos_of_nonneg G.pos dist_nonneg)
    linarith only [this,mul_pos (sub_pos.mpr hp)
      (show 0 < 0.99*dist b x+0.4073*D by linarith only [G.pos,dist_nonneg (x:=b) (y:=x)]),
      sq_pos_of_pos G.pos]
  have hw : l^2 < 2*along b w x := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    linarith only [h₁,hu,E,mul_lt_mul_of_pos_left h₂ (mul_pos G.pos H.lp)]
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  have hk := along_eq b w x
  rw [H.bw] at hk
  linarith only [hk,hw]

lemma near_center (G : WeakField X D s t l) : dist w z < t := by
  have h : along b a z = D^2 - along b a w := by
    have hh := along_eq b a z
    rw [H.ba,H.al,dist_comm b z,H.zb] at hh
    linarith only [hh,H.key G.toHighSmall]
  have ht : turn b a z^2 = l^4/4 := by
    have hk := coords b a z
    rw [H.ba,dist_comm b z,H.zb,h] at hk
    linarith only [hk,H.square G.toHighSmall,
      congrArg (fun u : ℝ => D^2*u) (H.key G.toHighSmall)]
  have hw : along b a w-l^2 ≤ along b w z := by
    have k := coord_dot b a w z
    rw [H.ba,h] at k
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.pos)
    linarith only [H.square G.toHighSmall,H.turn_half G.toHighSmall,ht,k,
      sq_nonneg (turn b a w + turn b a z)]
  have hk : s^2-t^2+l^2 < 2*(along b a w-l^2) := by
    have hl : l^2 < t^2 := (sq_lt_sq₀ H.lp.le G.tpos.le).mpr G.lengths
    have he : 0 ≤ 2*(along b a w-l^2) := by
      linarith only [H.strong G.toHighSmall,mul_lt_mul_of_pos_right G.width H.lp,mul_pos G.pos H.lp]
    apply (sq_lt_sq₀ _ he).mp
    · linarith only [weak_chord G.tpos H.lp G.lt G.lengths G.weak,
        mul_lt_mul_of_pos_right hl (sq_pos_of_pos H.lp),H.square G.toHighSmall,
        congrArg (fun u : ℝ => l^2*u) (H.key G.toHighSmall)]
    linarith only [sq_nonneg l,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt]
  have k := along_eq b w z
  rw [H.bw,dist_comm b z,H.zb] at k
  apply (sq_lt_sq₀ dist_nonneg G.tpos.le).mp
  linarith only [k,hw,hk]

lemma far_point (G : WeakField X D s t l) (hx : x ∈ X) (hn : x ≠ a)
    (hwx : t ≤ dist w x) : dist b x = s ∧ dist w x = t ∧ dist c x ≤ t := by
  have hb := G.cap _ H.xb _ hx (fun h => hn (tipsD_unique H.db hx H.xa h H.ba))
  have hc := G.cap _ H.xc _ hx (fun h => hn (tipsD_unique H.dc hx H.xa h H.rev.ba))
  have h := H.shrink G.toHighSmall hx hwx
  have hs := G.next H.xb hx hb (hwx.trans_lt h)
  have ht := hwx.antisymm' (G.cap_t (rest_sub H.hw) hx (h.trans_eq hs))
  refine ⟨hs,ht,G.cap_t H.xc hx (hc.lt_of_ne fun he => ?_)⟩
  have hz := G.long_unique G.strong_ratio H.xb H.xc hx H.xz H.ne
    ((dist_comm _ _).trans hs) ((dist_comm _ _).trans he) H.zb H.zc
  exact (H.near_center G).not_ge (hz ▸ hwx)

end TinyStar
end

section
lemma equal_base_gram {L S U V Z : ℝ} (hL : 0 < L) (hS : 0 ≤ S) (hZ : 0 ≤ Z)
    (hz : 2*Z ≤ L) (hv : 0 < V) (hu : V ≤ U)
    (h : L*V^2 + S*Z^2 + L*U^2 = L*L*S + 2*Z*U*V) : L*S ≤ 2*U^2 := by
  have hx := hv.trans_le hu
  have hy : 0 ≤ L*(U+V)-2*Z*U := by
    linarith only [mul_le_mul_of_nonneg_right hz hx.le,mul_pos hL hv]
  apply le_of_mul_le_mul_left _ (show 0 < L-Z by linarith)
  linarith only [h,mul_nonneg (sub_nonneg.mpr hu) hy,
    mul_nonneg (mul_nonneg hZ (show 0 ≤ L-Z by linarith)) hS]

namespace TinyStar
variable (H : TinyStar X D s l a b c z w y)
include H

lemma far_projection (G : WeakField X D s t l) (hx : x ∈ X) (hn : x ≠ a)
    (hwx : t ≤ dist w x) : 0.7*l*s ≤ along b c x := by
  obtain ⟨hs,ht,hc⟩ := H.far_point G hx hn hwx
  have h := plane_gram (c-b) (w-b) (x-b)
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm c b,dist_comm w b,dist_comm x b,
    H.bc,H.bw,hs] at h
  have h₁ : 2*along b c w ≤ l^2 := by
    have hk := along_eq b c w
    rw [H.bc,H.bw] at hk
    linarith only [hk,(sq_le_sq₀ H.lp.le dist_nonneg).mpr
      (G.M.le H.xc (rest_sub H.hw) (active_ne_rest H.vc H.hw))]
  have h₂ : 0 < along b w x := by
    have hk := along_eq b w x
    rw [H.bw,hs,ht] at hk
    linarith only [hk,sq_nonneg l,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt]
  have h₃ : along b w x ≤ along b c x := by
    have hk := along_eq b w x
    have hj := along_eq b c x
    rw [H.bw,ht] at hk
    rw [H.bc] at hj
    linarith only [hk,hj,sq_cap hc]
  have h₄ := equal_base_gram (sq_pos_of_pos H.lp) (sq_nonneg s) (H.acute G.toHighSmall) h₁ h₂ h₃ h
  apply le_of_sq_le_sq _ (h₂.le.trans h₃)
  linarith only [h₄,mul_pos (sq_pos_of_pos H.lp) (sq_pos_of_pos G.positive)]

lemma one_side (G : WeakField X D s t l) :
    (∀ x ∈ X, x ≠ a → dist w x < t) ∨ (∀ x ∈ X, x ≠ a → dist y x < t) := by
  by_contra! h
  obtain ⟨⟨p,hp,hpa,hw⟩,q,hq,hqa,hy⟩ := h
  have h₁ := H.far_projection G hp hpa hw
  have h₂ := H.rev.far_projection G hq hqa hy
  rw [along_rev,H.bc] at h₂
  have he : along b c p - along b c q ≤ l*D := by
    apply le_of_sq_le_sq _ (mul_nonneg H.lp.le G.pos.le)
    have hk := coords_dist b c p q
    rw [H.bc] at hk
    linarith only [hk,sq_nonneg (turn b c p - turn b c q),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hp _ hq)) (sq_nonneg l)]
  have hh : D+l < 1.4*s := by linarith only [G.width,G.lower,G.pos]
  linarith only [h₁,h₂,he,mul_lt_mul_of_pos_left hh H.lp]

end TinyStar
end

section
def bareLayer (X : Finset Pt) (D s t : ℝ) :=
  (singleEnd X D s).filter fun w => (shell X w s).card ≤ 1 ∧ shell X w t = ∅

lemma bare_sub : bareLayer X D s t ⊆ lastLayer X D s :=
  (filter_subset _ _).trans single_last

lemma bare_no_t (hw : w ∈ bareLayer X D s t) (h : A ⊆ X) : shell A w t = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => notMem_empty _
    ((mem_filter.mp hw).2.2 ▸ (shell_mono h hx))

lemma bare_save (hw : w ∈ bareLayer X D s t) (e : ℝ) : 2 ≤ layerSlack X D s t e w := by
  obtain ⟨hz,hs,_⟩ := mem_filter.mp hw
  have hk := single_charge hz t
  rw [bare_no_t hw outer_X,card_empty,nodes,tDegree,bare_no_t hw last_X,card_empty] at hk
  have := (card_le_card (shell_mono (x:=w) (l:=s) (outer_X (X:=X) (D:=D) (s:=s)))).trans hs
  unfold layerSlack
  omega

lemma TinyStar.bare (H : TinyStar X D s l a b c z w y) (G : WeakField X D s t l)
    (h : ∀ x ∈ X, x ≠ a → dist w x < t) :
    w ∈ bareLayer X D s t ∧ shell X w s = {a} := by
  have k : ∀ x ∈ X, dist w x = s → x = a := by
    intro x hx he
    by_contra hn
    exact G.lt.not_ge ((h x hx hn).le.trans' he.ge)
  have h₁ : w ∈ singleEnd X D s := by
    refine mem_sdiff.mpr ⟨mem_rim.mpr ⟨H.hw,mem_pin (rest_sub H.hw) H.xa (H.wa G.toHighSmall)⟩,?_⟩
    intro hi
    obtain ⟨x,hx,hx'⟩ := active_support hi
    exact active_ne_rest H.va (active_sub hx) (k x (rest_sub (active_sub hx)) hx').symm
  have h₂ : shell X w s = {a} := by
    ext x
    rw [mem_shell,mem_singleton]
    exact ⟨fun hh => k x hh.1 hh.2,by rintro rfl;exact ⟨H.xa,H.wa G.toHighSmall⟩⟩
  refine ⟨mem_filter.mpr ⟨h₁,by rw [h₂,card_singleton],eq_empty_of_forall_notMem ?_⟩,h₂⟩
  intro x hx
  obtain ⟨hx',hxt⟩ := mem_shell.mp hx
  by_cases hn : x = a
  · exact G.lt.ne (hxt.symm.trans (hn.symm ▸ H.wa G.toHighSmall))
  exact (h x hx' hn).ne hxt

namespace WeakField
variable (G : WeakField X D s t l)
include G

lemma star_bound : (starExceptions X D s l).card ≤ (bareLayer X D s t).card := by
  apply relation_bound (fun a w => shell X w s = {a})
  · intro a ha
    obtain ⟨_,b,c,z,w,y,H⟩ := mem_filter.mp ha
    rcases H.one_side G with h|h
    · exact ⟨w,H.bare G h⟩
    · exact ⟨y,H.rev.bare G h⟩
  intro a _ b _ w _ ha hb
  exact singleton_inj.mp (ha.symm.trans hb)

lemma star_save (e : ℝ) : 2*(starExceptions X D s l).card ≤ layerRemainder X D s t e := by
  have he := sum_le_sum (fun w hw => bare_save (X:=X) (D:=D) (s:=s) (t:=t) (w:=w) hw e)
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact le_trans (Nat.mul_le_mul_left 2 G.star_bound) (he.trans (sum_le_sum_of_subset bare_sub))

end WeakField
end
end

end
end Erdos132.First
