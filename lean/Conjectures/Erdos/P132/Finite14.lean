import Mathlib
import Conjectures.Erdos.P132.Finite13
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
lemma Spin.transport (h : Spin e a u b) (he : e^2=1)
    (hy : 0 < turn a u y*turn a u b) : Spin e a u y :=
  pos_of_mul_pos_left (show 0 < e*turn a u y*(e*turn a u b) by
    rw [mul_mul_mul_comm,← sq,he,one_mul];exact hy) (le_of_lt h)

lemma FanContact.side (F : FanContact X D s u a z) (V : Base (active X D) a v)
    (h : Spin e a u v) (he : e^2=1) : Spin e a u z := by
  obtain ⟨c,L⟩ := F.another_end F.vu F.ha
  have B : FanEdge X D (dist v c) a u v c :=
    ⟨F.xa,F.xu,active_sub V.right,L.xc,F.au,F.base_pin V,L.uc,rfl,h.bc.symm,L.ne.symm⟩
  exact Spin.transport (B.sign F.toTop he h) he (F.linked_turn L.xc L.uc L.ne)

lemma FanContact.split (F : FanContact X D s u a z)
    (K : FanContact X D s v a z) (hn : u ≠ v) :
    bend a u z + bend a v z = bend a u v := by
  obtain ⟨e,he,h⟩ := dir_of_ne (F.held.general F.base.right F.base.left K.base.left
    F.base.ne.symm K.base.ne.symm hn)
  have h' : Spin e a u v := h
  have hu := spin_neg.mp (K.side F.base.flip h'.rev (sign_neg he))
  rw [bend_rev a v z]
  exact bend_add_signed he (F.side K.base.flip h' he) hu h

structure FanSeat (X : Finset Pt) (D s t : ℝ) (u a z : Pt) : Prop
    extends FanContact X D s u a z where
  other : ∀ ⦃b⦄, b ∈ X → dist u b = D → a ≠ b → dist z b ≤ t
  exists_t : ∃ b ∈ X, dist u b = D ∧ dist z b = t

namespace FanSeat
variable (F : FanSeat X D s t u a z)
include F

lemma precedes (ht : t < s) (H : FanContact X D s u a y)
    (hn : ∀ ⦃b⦄, b ∈ X → dist u b = D → a ≠ b → dist y b ≤ t) :
    bend a u z ≤ bend a u y := by
  obtain ⟨b,hb,hub,hzb⟩ := F.exists_t
  have h : a ≠ b := by rintro rfl;exact ht.ne (hzb.symm.trans F.za)
  exact F.closer H hb hub h ((hn hb hub h).trans_eq hzb.symm)

lemma unique (ht : t < s) (H : FanSeat X D s t u a y) : z = y :=
  F.same H.toFanContact ((F.precedes ht H.toFanContact H.other).antisymm
    (H.precedes ht F.toFanContact F.other))

lemma excludes (ht : t < s) (K : FanContact X D s v a z) (hn : u ≠ v)
    (hc : c ∈ X) (hvc : dist v c = D) (hac : a ≠ c) (hzc : dist z c = s)
    (H : FanContact X D s u a y) (M : FanContact X D s v a y)
    (hy : ∀ ⦃b⦄, b ∈ X → dist u b = D → a ≠ b → dist y b ≤ t) : z = y := by
  have h₁ := F.precedes ht H hy
  have h₂ := K.closer M hc hvc hac ((M.bound_s hc hvc).trans_eq hzc.symm)
  exact F.same H (by linarith only [h₁,h₂,F.split K hn,H.split M hn])

end FanSeat

lemma Top.hub_visible (T : Top X D s) (ha : a ∈ hubs X D) (hua : dist u a = D) :
    a ∈ visible X u D := by
  obtain ⟨x,hx,y,hy,hxy,hax,hay⟩ := hub_pair ha
  by_cases h : x=u
  · exact T.visible_other (hubs_X ha) hua hy (by rintro rfl;exact hxy h) hay
  exact T.visible_other (hubs_X ha) hua hx h hax

lemma Top.fan_hubs (T : Top X D s) (hu : u ∈ hubs X D) (hv : v ∈ hubs X D)
    (ha : a ∈ X) (hau : dist a u = D) (hav : dist a v = D) (hn : u ≠ v) :
    FanEnds X D s a u v :=
  ⟨T,hub_of ha (hubs_X hu) (hubs_X hv) hn hau hav,T.hub_visible hu hau,T.hub_visible hv hav,hn⟩
end

section
lemma SameFan.hub (h : SameFan X D a b) (T : Top X D s) (hn : a ≠ b) :
    ∃ u ∈ hubs X D, Base (active X D) u a ∧ Base (active X D) u b := by
  obtain ⟨u,A,B⟩ := h
  exact ⟨u,hub_of (active_sub A.left) (active_sub A.right) (active_sub B.right) hn
    (T.base_pin A) (T.base_pin B),A,B⟩

lemma Top.common_unique (T : Top X D s)
    (A : Base (active X D) u a) (B : Base (active X D) u b)
    (H : Base (active X D) v a) (K : Base (active X D) v b) (hn : a ≠ b) : u = v := by
  by_contra h
  exact T.no_four (active_sub A.left) (active_sub H.left) (active_sub A.right) (active_sub B.right)
    h hn (T.base_pin A) (T.base_pin B) (T.base_pin H) (T.base_pin K)

lemma Top.jump_apart (T : Top X D s) (J : Jump (outer X D s) e a b p q) :
    ¬ SameFan X D a b := by
  rintro ⟨u,H,K⟩
  have A := (T.base_outer H.right).mpr H.flip
  have B := (T.base_outer K.right).mpr K.flip
  have hp := J.start.unique (Base.common_tip J.edge A B)
  subst u
  exact J.not_bp B.flip

namespace SlotInner
variable (J : SlotInner X D s t e z a b p q)
include J

lemma backed (G : HighField X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) (H : Base (active X D) u a) : Base (active X D) u x := by
  have h₁ := G.fan_cap H J.joined.hb (G.jump_apart J.skip)
  apply G.pin_base (active_sub H.left) (outer_X hx)
  by_contra k
  exact h.skew (J.joined.toward J.toHighRay (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) H h₁
    (G.cap _ (active_sub H.left) _ (outer_X hx) k))

lemma terminal (G : HighField X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) : a ∈ tipsD X D ∧ Base (active X D) p x := by
  have hb := J.backed G hx hzx h J.pin
  refine ⟨mem_sdiff.mpr ⟨J.joined.va,?_⟩,hb⟩
  intro ha
  obtain ⟨u,hu,v,hv,hn,hau,hav⟩ := hub_pair ha
  have U := (G.pin_base J.joined.ha hu hau).flip
  have V := (G.pin_base J.joined.ha hv hav).flip
  exact hn (G.common_unique U (J.backed G hx hzx h U) V (J.backed G hx hzx h V) h.bc.symm)

lemma side_choice (G : HighField X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t) :
    (a ∈ tipsD X D ∧ Base (active X D) p x) ∨
    (b ∈ tipsD X D ∧ Base (active X D) q x) := by
  rcases spin_cases J.joined.sign (G.angled J.hz J.joined.ha hx J.joined.za hzx) with h|h
  · have k := (spin_cases J.joined.sign (G.angled J.hz J.joined.hb hx J.joined.zb hzx)).resolve_right
      (fun k => G.between_skip J.skip.edge (last_X J.hz) hx h k)
    exact .inr (J.rev.terminal G hx hzx (spin_neg.mpr k))
  exact .inl (J.terminal G hx hzx h)

end SlotInner

lemma Third.fan_seat (G : Third X D s t) (hz : z ∈ lastLayer X D s)
    (A : Base (active X D) u a) (B : Base (active X D) u b)
    (hza : dist z a = s) (hzb : dist z b = t)
    (hn : ¬∃ c, FixedCorner X D s u a c z) : FanSeat X D s t u a z := by
  have h : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  have hu := active_sub A.left
  have ha := active_sub A.right
  have hb := active_sub B.right
  have hua := G.base_pin A
  have hub := G.base_pin B
  refine ⟨G.contact (hub_of hu ha hb h hua hub) A (last_rest hz) hza,?_,b,hb,hub,hzb⟩
  intro c hc huc hac
  exact G.cap_t (last_X hz) hc ((G.rest_limit (last_rest hz) hc).lt_of_ne
    (fun h => hn ⟨c,G.toTop,hu,ha,hc,hac,hua,huc,last_rest hz,hza,h⟩))
end

section
def fanDirs (X : Finset Pt) (D : ℝ) :=
  (hubs X D ×ˢ active X D).filter (fun o => o.2 ∈ visible X o.1 D)

lemma mem_fanDirs : o ∈ fanDirs X D ↔ o.1 ∈ hubs X D ∧ o.2 ∈ visible X o.1 D := by
  rw [fanDirs,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨h,k⟩ =>
    ⟨⟨h,mem_pin' (hubs_X h) (shell_sub (visible_sub k)) (mem_shell.mp (visible_sub k)).2⟩,k⟩⟩

def fanHits (X : Finset Pt) (D t : ℝ) (u z : Pt) := shell (shell X u D) z t

lemma mem_fanHits : x ∈ fanHits X D t u z ↔ x ∈ X ∧ dist u x = D ∧ dist z x = t := by
  simp only [fanHits,mem_shell,and_assoc]

lemma FanSeat.dir (F : FanSeat X D s t u a z) : (u,a) ∈ fanDirs X D :=
  mem_fanDirs.mpr ⟨F.vu,F.ha⟩

lemma FanSeat.hits (F : FanSeat X D s t u a z) : (fanHits X D t u z).Nonempty := by
  obtain ⟨b,hb,hub,hzb⟩ := F.exists_t
  exact ⟨b,mem_fanHits.mpr ⟨hb,hub,hzb⟩⟩

lemma fanHits_sub (hu : u ∈ X) : fanHits X D t u z ⊆ shell (outer X D s) z t := by
  intro x hx
  obtain ⟨h,h',k⟩ := mem_fanHits.mp hx
  exact mem_shell.mpr ⟨pin_outer (mem_pin' hu h h'),k⟩

def seatBase (X : Finset Pt) (D s : ℝ) (a z : Pt) : ℕ :=
  if a ∈ tipsD X D ∨ z ∈ cornersY X D s then 2 else 1

def seatPrice (X : Finset Pt) (D s t : ℝ) (z : Pt) (o : Pt × Pt) : ℕ :=
  if FanSeat X D s t o.1 o.2 z then
    seatBase X D s o.2 z + 2*flagN (2 ≤ (fanHits X D t o.1 z).card)
  else 0

def seatSum (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  ∑ o ∈ fanDirs X D, seatPrice X D s t z o

lemma seatBase_le (X : Finset Pt) (D s : ℝ) (a z : Pt) : seatBase X D s a z ≤ 2 := by
  unfold seatBase;split <;> decide

namespace FanSeat
variable (F : FanSeat X D s t u a z)
include F

lemma min_price : 1 ≤ seatPrice X D s t z (u,a) := by
  simp only [seatPrice,if_pos F,seatBase]
  split <;> omega

lemma paid : seatBase X D s a z + 2*flagN (2 ≤ (fanHits X D t u z).card) ≤ seatSum X D s t z := by
  have h := single_le_sum (f:=seatPrice X D s t z) (fun _ _ => Nat.zero_le _) F.dir
  simpa only [seatSum,seatPrice,if_pos F] using h

lemma paid_one : 1 ≤ seatSum X D s t z :=
  F.min_price.trans (single_le_sum (f:=seatPrice X D s t z) (fun _ _ => Nat.zero_le _) F.dir)

lemma paid_full (h : a ∈ tipsD X D ∨ z ∈ cornersY X D s) : 2 ≤ seatPrice X D s t z (u,a) := by
  simp only [seatPrice,if_pos F,seatBase,if_pos h];omega

lemma paid_two (h : a ∈ tipsD X D ∨ z ∈ cornersY X D s) : 2 ≤ seatSum X D s t z :=
  (F.paid_full h).trans (single_le_sum (f:=seatPrice X D s t z) (fun _ _ => Nat.zero_le _) F.dir)

lemma second (hv : FanSeat X D s t v a z) (hn : u ≠ v) :
    2 ≤ seatSum X D s t z :=
  (Nat.add_le_add F.min_price hv.min_price).trans
    (pay_pair (seatPrice X D s t z) F.dir hv.dir (fun h => hn (congrArg Prod.fst h)))

lemma twice (hb : b ∈ fanHits X D t u z) (hc : c ∈ fanHits X D t u z) (hn : b ≠ c) :
    3 ≤ seatSum X D s t z := by
  have h : 2 ≤ (fanHits X D t u z).card := one_lt_card.mpr ⟨b,hb,c,hc,hn⟩
  have h' := F.paid
  rw [flagN_of h,seatBase] at h'
  split at h' <;> omega

end FanSeat

lemma seat_hits (H : HighRay X D s t) (F : FanSeat X D s t u a z)
    (hz : z ∈ lastLayer X D s) (h : a ∈ tipsD X D ∨ z ∈ cornersY X D s) :
    2*(fanHits X D t u z).card ≤ seatPrice X D s t z (u,a) := by
  have h₁ := (card_le_card (fanHits_sub F.xu)).trans (H.outer_t hz)
  simp only [seatPrice,if_pos F,seatBase,if_pos h,flagN]
  split <;> omega
end

section
lemma FanSeat.as_hit (F : FanSeat X D s t u a z)
    (H : Base (active X D) u b) (hzb : dist z b = t) : b ∈ fanHits X D t u z :=
  mem_fanHits.mpr ⟨active_sub H.right,F.base_pin H,hzb⟩

lemma FanSeat.four (F : FanSeat X D s t u a z)
    (hb : b ∈ fanHits X D t u z) (hc : c ∈ fanHits X D t u z) (hn : b ≠ c)
    (h : a ∈ tipsD X D ∨ z ∈ cornersY X D s) : 4 ≤ seatSum X D s t z := by
  have h' : 2 ≤ (fanHits X D t u z).card := one_lt_card.mpr ⟨b,hb,c,hc,hn⟩
  have hk := F.paid
  rw [flagN_of h',seatBase,if_pos h] at hk
  exact hk

lemma Top.partner_two (T : Top X D s) (ha : a ∈ hubs X D) (u : Pt) :
    ∃ v, Base (active X D) v a ∧ v ≠ u := by
  obtain ⟨v,hv,hn⟩ := exists_mem_ne (show 1 < (shell X a D).card from (mem_heavy.mp ha).2) u
  exact ⟨v,(T.pin_base (hubs_X ha) (shell_sub hv) (mem_shell.mp hv).2).flip,hn⟩

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma seat (ho : (shell (outer X D s) z s).card ≤ 1)
    (U : Base (active X D) u a) (B : Base (active X D) u b) : FanSeat X D s t u a z := by
  apply F.fan_seat F.hz U B F.za F.zb
  rintro ⟨c,K⟩
  exact K.ne (card_le_one.mp ho _ (mem_shell.mpr ⟨F.ha,F.za⟩) _
    (mem_shell.mpr ⟨pin_outer K.vc,K.zc⟩))

lemma tip (U : Base (active X D) u a) (B : Base (active X D) u b) :
    Tip (active X D) e a u :=
  (U.flip.peer_tips F.sign).resolve_right fun H =>
    (F.partner U.flip).rot.rot.skew (H.last B F.face.bc.symm)

lemma diff (U : Base (active X D) u a) (B : Base (active X D) u b)
    (V : Base (active X D) v a) (hn : v ≠ u) : dist v b ≤ s :=
  F.cap _ (active_sub V.left) _ F.xb fun h => hn
    (F.common_unique V (F.pin_base (active_sub V.left) F.xb h) U B F.face.bc)

lemma reverse_side (U : Base (active X D) u a) (B : Base (active X D) u b)
    (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z x a b := by
  apply (F.division hx hzx).resolve_left
  intro H
  exact (F.escape H hx hzx U).not_ge (F.gap.le.trans_eq (F.base_pin B).symm)

lemma hub_leaf (U : Base (active X D) u a) (B : Base (active X D) u b)
    (ha : a ∈ hubs X D) : tDegree X D s t z ≤ 1 := by
  by_cases h : 0 < tDegree X D s t z
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    obtain ⟨v,V,hn⟩ := F.partner_two ha u
    have hl := F.diff U B V hn
    have hvb := (F.outside (F.reverse_side U B hx hzx) hx hzx V hl).2
    exact F.leaf V (F.lt.le.trans_eq hvb.symm) hl
  omega

lemma same_side (K : Reach X D s t e z a c) (hbc : b ≠ c) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b ∧ Base (active X D) u c := by
  rcases spin_cases F.sign (F.two_dirs F.xb K.xb F.zb K.zb hbc) with h|h
  · have hk := F.outer_trans F.hb K.xb F.xz F.xa h.rot F.face.rot.rot
    exact K.sweep F.hb hk.rot.rot (F.zb.trans_lt F.lt).ne
  have hk := F.outer_trans K.hb F.xb F.xz F.xa h.rot K.face.rot.rot
  obtain ⟨u,U,C,B⟩ := F.sweep K.hb hk.rot.rot (K.zb.trans_lt F.lt).ne
  exact ⟨u,U,B,C⟩

lemma other_gap (U : Base (active X D) u a)
    (B : Base (active X D) u b) (ha : a ∈ hubs X D) (J : Jump (outer X D s) (-e) a c p q) :
    dist p b ≤ s := by
  have P := (F.base_outer F.va).mp J.start.toBase
  refine F.diff U B P.flip ?_
  rintro rfl
  exact (mem_sdiff.mp (F.is_tipD (F.tip U B) ((F.tip_outer F.va).mp J.start))).2 ha

end Reach
end

section
namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma one_bill (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    nodes X D s t z ≤ bandTotal X D s t f z + seatSum X D s t z := by
  by_cases h : SameFan X D a b
  · obtain ⟨u,U,B⟩ := h
    have S := F.seat ho U B
    by_cases ha : a ∈ hubs X D
    · exact ((min_le_right _ _).trans (F.hub_leaf U B ha)).trans
        (S.paid_one.trans (Nat.le_add_left _ _))
    exact (nodes_le _ _ _ _ _).trans ((S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,ha⟩))).trans
      (Nat.le_add_left _ _))
  by_cases h' : 0 < tDegree X D s t z
  · have M : BandMark X D s t e z a b := ⟨F,F.next_jump ho h,.inl h'⟩
    exact ((le_max_right _ _).trans (M.charge hf)).trans (Nat.le_add_right _ _)
  unfold nodes
  omega

lemma double_bill (K : Reach X D s t e z a c) (hbc : b ≠ c)
    (ho : (shell (outer X D s) z s).card ≤ 1) :
    2 + nodes X D s t z ≤ seatSum X D s t z := by
  obtain ⟨u,U,B,C⟩ := F.same_side K hbc
  have S := F.seat ho U B
  have hb := S.as_hit B F.zb
  have hc := S.as_hit C K.zb
  by_cases h : a ∈ hubs X D
  · have := F.hub_leaf U B h
    have := S.twice hb hc hbc
    unfold nodes;omega
  have := S.four hb hc hbc (.inl (mem_sdiff.mpr ⟨F.va,h⟩))
  have := nodes_le X D s t z
  omega

lemma both_fans (K : Reach X D s t (-e) z a c)
    (U : Base (active X D) u a) (B : Base (active X D) u b)
    (V : Base (active X D) v a) (C : Base (active X D) v c)
    (ho : (shell (outer X D s) z s).card ≤ 1) :
    2 + nodes X D s t z ≤ seatSum X D s t z := by
  have S := F.seat ho U B
  have R := K.seat ho V C
  have ht : tDegree X D s t z = 0 := by
    by_contra h
    obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero h)
    exact (F.reverse_side U B hx hzx).left.skew (spin_neg.mp (K.reverse_side V C hx hzx).left)
  rw [nodes,ht,min_eq_right (by decide : 0 ≤ 2),add_zero]
  by_cases hn : u = v
  · subst v
    exact S.paid_two (.inl (F.is_tipD (F.tip U B) (K.tip U C)))
  exact S.second R hn

lemma fan_jump (K : Reach X D s t (-e) z a c)
    (U : Base (active X D) u a) (B : Base (active X D) u b)
    (hc : ¬ SameFan X D a c) (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ bandTotal X D s t f z + seatSum X D s t z := by
  have S := F.seat ho U B
  have J := K.next_jump ho hc
  by_cases h : a ∈ hubs X D
  · have hh := F.other_side K
    have M : BandMark X D s t (-e) z a c :=
      ⟨K,J,.inr ⟨b,F.xb,F.zb,hh.rev,fun _ _ H => F.other_gap U B h H⟩⟩
    obtain ⟨p,q,H⟩ := J
    have hi := K.flat (by simpa using F : Reach X D s t (- -e) z a b)
      (M.pin H) (K.jump_cap H) (F.other_gap U B h H)
    have hk := M.charge hf
    unfold forkCost at hk
    have := S.paid_one
    unfold nodes;omega
  have hp := S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,h⟩))
  by_cases h' : 0 < tDegree X D s t z
  · have M : BandMark X D s t (-e) z a c := ⟨K,J,.inl h'⟩
    have hk := M.charge hf
    unfold forkCost at hk
    omega
  unfold nodes;omega

lemma two_bill (K : Reach X D s t r z a c) (hbc : b ≠ c)
    (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ bandTotal X D s t f z + seatSum X D s t z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans F.sign.symm) with rfl|rfl
  · exact (F.double_bill K hbc ho).trans (Nat.le_add_left _ _)
  by_cases h : SameFan X D a b
  · obtain ⟨u,U,B⟩ := h
    by_cases k : SameFan X D a c
    · obtain ⟨v,V,C⟩ := k
      exact (F.both_fans K U B V C ho).trans (Nat.le_add_left _ _)
    exact F.fan_jump K U B k ho hf
  by_cases k : SameFan X D a c
  · obtain ⟨v,V,C⟩ := k
    exact K.fan_jump (by simpa using F) V C h ho hf
  obtain ⟨h₁,h₂⟩ := F.no_bend F K hbc ho h k hf
  unfold nodes;omega

end Reach
end

section
def CoveredT (X : Finset Pt) (D s t : ℝ) (z x : Pt) : Prop :=
  ∃ u a, FanSeat X D s t u a z ∧ dist u x = D

def unmet (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (shell (outer X D s) z t).filter fun x => ¬ CoveredT X D s t z x

lemma HighRay.seat_cover (G : HighRay X D s t) (hz : z ∈ cornersY X D s) :
    2*(shell (outer X D s) z t).card ≤ seatSum X D s t z + 2*(unmet X D s t z).card := by
  let S := (fanDirs X D).filter fun m => FanSeat X D s t m.1 m.2 z
  let f := fun m : Pt × Pt => fanHits X D t m.1 z
  have h : shell (outer X D s) z t ⊆ S.biUnion f ∪ unmet X D s t z := by
    intro x hx
    by_cases k : CoveredT X D s t z x
    · obtain ⟨u,a,H,hu⟩ := k
      exact mem_union_left _ (mem_biUnion.mpr ⟨(u,a),mem_filter.mpr ⟨H.dir,H⟩,
        mem_fanHits.mpr ⟨outer_X (shell_sub hx),hu,(mem_shell.mp hx).2⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,k⟩)
  have h₁ := (card_le_card h).trans (card_union_le _ _)
  have h₂ : (S.biUnion f).card ≤ ∑ m ∈ S, (f m).card := card_biUnion_le
  have h₃ : 2*(∑ m ∈ S, (f m).card) ≤ seatSum X D s t z := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S ⊆ fanDirs X D from filter_subset _ _)
      (f:=seatPrice X D s t z) (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    rintro ⟨u,a⟩ hu
    exact seat_hits G (mem_filter.mp hu).2 (single_last (heavy_sub hz)) (.inr hz)
  omega

lemma SlotInner.not_fixed (J : SlotInner X D s t e z a b p q) :
    ¬∃ c, FixedCorner X D s p a c z := by
  rintro ⟨c,F⟩
  have hn := J.edge_cap
  have hbc : b ≠ c := by rintro rfl;exact J.gap.not_ge (F.ac.symm.trans_le hn)
  have h : ({a,b,c} : Finset Pt) ⊆ shell (active X D) z s := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_shell.mpr ⟨J.joined.va,J.joined.za⟩,mem_shell.mpr ⟨J.joined.vb,J.joined.zb⟩,
      mem_shell.mpr ⟨F.vc,F.zc⟩⟩
  have k := (card_le_card h).trans (J.rest_two J.joined.hz)
  simp [F.ne,J.joined.ne,hbc] at k

lemma SlotInner.unmet_empty (J : SlotInner X D s t e z a b p q)
    (G : HighField X D s t) : unmet X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  rcases J.side_choice G hx hzx with ⟨_,H⟩|⟨_,H⟩
  · exact hn ⟨p,a,J.fan_seat J.hz J.pin H J.joined.za hzx J.not_fixed,J.base_pin H⟩
  exact hn ⟨q,b,J.fan_seat J.hz J.rev.pin H J.joined.zb hzx J.rev.not_fixed,J.base_pin H⟩

namespace HighField
variable (G : HighField X D s t)
include G

lemma lone_pay (hz : z ∈ singleEnd X D s) (he : e^2=1)
    (ho : (shell (outer X D s) z s).card ≤ 1) : carry X D s t e z ≤ seatSum X D s t z := by
  rw [carry,single_charge hz]
  have hl := G.outer_t (single_last hz)
  by_cases h : 0 < (shell (outer X D s) z t).card
  · obtain ⟨a,ha,hza⟩ := G.single_contact hz
    obtain ⟨b,hb⟩ := card_pos.mp h
    have hx := active_sub (linked_sub ha)
    obtain ⟨f,F⟩ := G.reach (single_last hz) hx (shell_sub hb) hza (mem_shell.mp hb).2
    by_cases k : 1 < (shell (outer X D s) z t).card
    · obtain ⟨c,hc,hcb⟩ := exists_mem_ne k b
      obtain ⟨g,K⟩ := G.reach (single_last hz) hx (shell_sub hc) hza (mem_shell.mp hc).2
      have := F.two_bill K hcb.symm ho he
      omega
    have := F.one_bill ho he
    omega
  have := nodes_le X D s t z
  omega

lemma unfixed_pay (hz : z ∈ singleEnd X D s) (he : e^2=1) (hn : z ∉ fixedY X D s) :
    carry X D s t e z ≤ seatSum X D s t z := by
  rcases le_or_gt (shell (outer X D s) z s).card 1 with h|h
  · exact G.lone_pay hz he h
  have hk := G.heavy_last hz h
  obtain ⟨a,b,J⟩ := G.choose_join hk he
  have hu : ¬SameFan X D a b := by
    rintro ⟨p,B,K⟩
    exact hn (mem_filter.mpr ⟨hk,p,a,b,J.fixed B K⟩)
  obtain ⟨p,q,H⟩ := G.gap_join J hz hu
  have h₁ := G.seat_cover hk
  rw [H.unmet_empty G,card_empty] at h₁
  rw [carry,single_charge hz]
  have := H.charge he
  have := G.last_outer (single_last hz)
  omega

end HighField
end

section
lemma Reach.no_seam (F : Reach X D s t e z a b) (U : Base (active X D) u a)
    (B : Base (active X D) u b) (J : Jump (outer X D s) e a c p q) : False := by
  have hp := (F.tip U B).unique ((F.tip_outer F.va).mp J.start)
  subst p
  exact (F.partner U.flip).rot.rot.skew (((F.tip_outer U.left).mp J.end_left).last B F.face.bc.symm)

lemma SlotInner.no_hub (J : SlotInner X D s t e z a b p q)
    (G : HighField X D s t) (ha : a ∈ hubs X D)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) (h : SameFan X D a x) : False := by
  obtain ⟨u,U,B⟩ := h
  obtain ⟨f,F⟩ := G.reach J.hz J.joined.ha hx J.joined.za hzx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans J.joined.sign.symm) with rfl|rfl
  · exact F.no_seam U B J.skip
  exact (mem_sdiff.mp (J.terminal G hx hzx (spin_neg.mp F.face)).1).2 ha

lemma Top.accompany (T : Top X D s) (hz : z ∈ cornersY X D s)
    (ha : a ∈ active X D) (hza : dist z a = s) :
    ∃ e b, JoinS X D s e z a b := by
  obtain ⟨hy,h⟩ := mem_heavy.mp hz
  obtain ⟨b,hb,hn⟩ := exists_mem_ne (show 1 < (shell (active X D) z s).card from h) a
  obtain ⟨e,F⟩ := T.join_s (last_rest (single_last hy)) ha (shell_sub hb) hn.symm
    hza (mem_shell.mp hb).2
  exact ⟨e,b,F⟩

namespace FanSeat
variable (F : FanSeat X D s t u a z) (G : HighField X D s t)
include F G

lemma opposite (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s) :
    ∃ v b, FixedCorner X D s v a b z ∧ u ≠ v := by
  obtain ⟨e,b,J⟩ := G.accompany hz F.base.right F.za
  by_cases h : SameFan X D a b
  · obtain ⟨v,V,B⟩ := h
    refine ⟨v,b,J.fixed V B,?_⟩
    rintro rfl
    exact G.lt.not_ge (J.zb.symm.trans_le (F.other J.hb (G.base_pin B) J.ne))
  obtain ⟨p,q,H⟩ := G.gap_join J (heavy_sub hz) h
  obtain ⟨x,hx,hux,hzx⟩ := F.exists_t
  have B := G.pin_base F.xu hx hux
  exact (H.no_hub G ha (pin_outer B.right) hzx ⟨u,F.base,B⟩).elim

lemma blocks_solo (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s)
    (hy : y ∈ singleEnd X D s) (hya : dist y a = s) : y ∈ cornersY X D s := by
  obtain ⟨v,c,K,hn⟩ := F.opposite G ha hz
  have V := G.pin_base K.xa K.xb K.ab
  have h₁ := G.contact K.hub V K.hz K.zb
  have h₂ := G.contact F.vu F.base (rim_sub (single_sub hy)) hya
  have h₃ := G.contact K.hub V (rim_sub (single_sub hy)) hya
  by_contra h
  have he : z = y := by
    refine F.excludes G.lt h₁ hn K.xc K.ac K.ne K.zc h₂ h₃ ?_
    intro b hb hub hab
    apply G.cap_t (rim_subset (single_sub hy)) hb
    refine (G.rest_limit (rim_sub (single_sub hy)) hb).lt_of_ne ?_
    intro hyb
    obtain ⟨_,J⟩ := G.join_s (rim_sub (single_sub hy)) F.base.right (mem_pin' F.xu hb hub)
      hab hya hyb
    exact h (J.corners hy)
  exact h (he ▸ hz)

end FanSeat
end

section
def terminalDirs (X : Finset Pt) (D : ℝ) :=
  (fanDirs X D).filter fun o => o.2 ∈ tipsD X D

def SeatUsed (X : Finset Pt) (D s t : ℝ) (u a : Pt) : Prop :=
  ∃ z, FanSeat X D s t u a z

def FrontSeat (X : Finset Pt) (D s t : ℝ) (u a : Pt) : Prop :=
  ∃ z ∈ cornersY X D s, FanSeat X D s t u a z

def EchoSeat (X : Finset Pt) (D s t : ℝ) (u a : Pt) : Prop :=
  ∃ z ∈ singleEnd X D s, FanSeat X D s t u a z ∧ 2 ≤ (fanHits X D t u z).card

def insidePrice (X : Finset Pt) (D s t : ℝ) (u a : Pt) :=
  if FrontSeat X D s t u a then 2 else flagN (∃ z ∈ singleEnd X D s, FanSeat X D s t u a z)

def basePrice (X : Finset Pt) (D s t : ℝ) (o : Pt × Pt) :=
  if o.2 ∈ tipsD X D then 2 * flagN (SeatUsed X D s t o.1 o.2)
  else insidePrice X D s t o.1 o.2

def claimants (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (shell (hubs X D) a D).filter fun u => FrontSeat X D s t u a

def claims (X : Finset Pt) (D s t : ℝ) :=
  (hubs X D).filter fun a => 2 ≤ (claimants X D s t a).card

lemma Third.seat_price (G : Third X D s t) (o : Pt × Pt) :
    (∑ z ∈ singleEnd X D s, seatPrice X D s t z o) ≤
      basePrice X D s t o + 2 * flagN (EchoSeat X D s t o.1 o.2) := by
  by_cases h : ∃ z ∈ singleEnd X D s, FanSeat X D s t o.1 o.2 z
  · obtain ⟨z,hz,F⟩ := h
    rw [sum_eq_single_of_mem z hz (fun y _ hn => show seatPrice X D s t y o = 0 from
      if_neg (fun (H : FanSeat X D s t o.1 o.2 y) => hn (H.unique G.lt F)))]
    have k : seatBase X D s o.2 z ≤ basePrice X D s t o := by
      unfold basePrice seatBase
      by_cases ha : o.2 ∈ tipsD X D
      · rw [if_pos ha,flagN_of (show SeatUsed X D s t o.1 o.2 from ⟨z,F⟩)]
        split <;> decide
      rw [if_neg ha,insidePrice,flagN_of (show ∃ y ∈ singleEnd X D s, FanSeat X D s t o.1 o.2 y
        from ⟨z,hz,F⟩)]
      split
      · next ht => rw [if_pos (show FrontSeat X D s t o.1 o.2 from ⟨z,ht.resolve_left ha,F⟩)]
      split <;> decide
    rw [seatPrice,if_pos F]
    exact Nat.add_le_add k (Nat.mul_le_mul_left _ (flagN_mono fun h => ⟨z,hz,F,h⟩))
  rw [sum_eq_zero (fun z hz => show seatPrice X D s t z o = 0 from
    if_neg (fun H => h ⟨z,hz,H⟩))]
  exact Nat.zero_le _

lemma Top.hubs_two (T : Top X D s) (a : Pt) : (shell (hubs X D) a D).card ≤ 2 := by
  apply le_trans _ (T.fan_limit a)
  exact card_le_card fun _ hu => T.hub_visible (shell_sub hu) (mem_shell.mp hu).2

lemma HighField.inside_price (G : HighField X D s t) (ha : a ∈ hubs X D) :
    (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) ≤
      (shell (hubs X D) a D).card + 2 * flagN (2 ≤ (claimants X D s t a).card) := by
  by_cases h : ∃ u ∈ shell (hubs X D) a D, FrontSeat X D s t u a
  · obtain ⟨u,hu,z,hz,F⟩ := h
    obtain ⟨v,b,K,hn⟩ := F.opposite G ha hz
    have h₁ := G.hubs_two a
    have h₂ : 2 ≤ (shell (hubs X D) a D).card :=
      one_lt_card.mpr ⟨u,hu,v,mem_shell.mpr ⟨K.hub,(dist_comm _ _).trans K.ab⟩,hn⟩
    have h₃ : (claimants X D s t a).card ≤ (shell (hubs X D) a D).card :=
      card_le_card (filter_subset _ _)
    have h₄ : (∑ v ∈ shell (hubs X D) a D, insidePrice X D s t v a) =
        2*(claimants X D s t a).card := by
      rw [claimants,← flags_card,Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      unfold insidePrice
      by_cases h : FrontSeat X D s t v a
      · rw [if_pos h,flagN_of h,mul_one]
      rw [if_neg h,flagN_off h,flagN_off (by
        rintro ⟨y,hy,H⟩
        exact h ⟨y,F.blocks_solo G ha hz hy H.za,H⟩)]
      rfl
    unfold flagN
    split <;> omega
  have h₁ : (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) ≤
      ∑ _ ∈ shell (hubs X D) a D, 1 := by
    refine sum_le_sum fun u hu => ?_
    rw [insidePrice,if_neg (fun h' => h ⟨u,hu,h'⟩)]
    exact flagN_le _
  simp at h₁
  exact h₁.trans (Nat.le_add_right _ _)
end

section
lemma mem_terminalDirs : o ∈ terminalDirs X D ↔ o ∈ fanDirs X D ∧ o.2 ∈ tipsD X D :=
  mem_filter

lemma sum_fanDirs (X : Finset Pt) (D : ℝ) (w : Pt × Pt → ℕ) :
    (∑ o ∈ fanDirs X D, w o) = ∑ u ∈ hubs X D, ∑ a ∈ visible X u D, w (u,a) := by
  rw [fanDirs,sum_filter,sum_product]
  refine sum_congr rfl fun u hu => ?_
  change (∑ a ∈ active X D, if a ∈ visible X u D then w (u,a) else 0) = _
  rw [← sum_filter]
  have h : (active X D).filter (fun a => a ∈ visible X u D) = visible X u D := by
    ext a
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => mem_pin' (hubs_X hu)
      (shell_sub (visible_sub h)) (mem_shell.mp (visible_sub h)).2
  rw [h]

lemma sum_links_right (A B : Finset Pt) (D : ℝ) (w : Pt × Pt → ℕ) :
    (∑ o ∈ links A B D, w o) = ∑ b ∈ B, ∑ a ∈ shell A b D, w (a,b) := by
  simp only [links,shell,sum_filter,sum_product]
  rw [sum_comm]
  simp only [dist_comm]

lemma Top.fanDirs_count (T : Top X D s) :
    (fanDirs X D).card = 2*(hubs X D).card := by
  have h := sum_fanDirs X D fun _ => 1
  have h' : (fanDirs X D).card = ∑ u ∈ hubs X D, (visible X u D).card := by simpa using h
  rw [h',sum_congr rfl (fun u hu => T.ends_card hu)]
  simp [mul_comm]

lemma Top.fanDirs_split (T : Top X D s) :
    fanDirs X D = terminalDirs X D ∪ links (hubs X D) (hubs X D) D := by
  ext o
  rw [mem_union,mem_terminalDirs,mem_fanDirs,mem_links]
  constructor
  · rintro ⟨h,k⟩
    have d := (mem_shell.mp (visible_sub k)).2
    by_cases e : o.2 ∈ hubs X D
    · exact .inr ⟨h,e,d⟩
    exact .inl ⟨⟨h,k⟩,mem_sdiff.mpr
      ⟨mem_pin' (hubs_X h) (shell_sub (visible_sub k)) d,e⟩⟩
  rintro (⟨h,_⟩|⟨h,k,e⟩)
  · exact h
  exact ⟨h,T.hub_visible k e⟩

lemma fanDirs_disjoint (X : Finset Pt) (D : ℝ) :
    Disjoint (terminalDirs X D) (links (hubs X D) (hubs X D) D) :=
  disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (mem_terminalDirs.mp h).2).2 (mem_links.mp k).2.1

lemma Top.terminal_count (T : Top X D s) :
    (terminalDirs X D).card + 2*isolatedD X D = 2*components X D := by
  have h := T.fanDirs_count
  rw [T.fanDirs_split,card_union_of_disjoint (fanDirs_disjoint X D),links_twice _ T.pos] at h
  have := T.hub_edges
  omega

def echoes (X : Finset Pt) (D s t : ℝ) :=
  (fanDirs X D).filter fun o => EchoSeat X D s t o.1 o.2

def occupied (X : Finset Pt) (D s t : ℝ) :=
  (terminalDirs X D).filter fun o => SeatUsed X D s t o.1 o.2

lemma HighField.seat_upper (G : HighField X D s t) :
    (∑ o ∈ fanDirs X D, (basePrice X D s t o + 2 * flagN (EchoSeat X D s t o.1 o.2))) ≤
      2*(distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card) := by
  rw [sum_add_distrib,← mul_sum,flags_card,G.fanDirs_split,sum_union (fanDirs_disjoint X D),
    ← G.fanDirs_split]
  have t₁ : (∑ o ∈ terminalDirs X D, basePrice X D s t o) = 2*(occupied X D s t).card := by
    rw [occupied,← flags_card,mul_sum]
    exact sum_congr rfl fun o ho => if_pos (mem_terminalDirs.mp ho).2
  have t₂ : (∑ o ∈ links (hubs X D) (hubs X D) D, basePrice X D s t o) ≤
      2*distMult (hubs X D) D + 2*(claims X D s t).card := by
    have h := sum_le_sum (fun a ha => G.inside_price (a:=a) ha)
    rw [sum_add_distrib,← mul_sum,flags_card] at h
    rw [sum_links_right,← between_self _ G.pos]
    apply le_trans _ h
    exact le_of_eq (sum_congr rfl fun a ha => sum_congr rfl fun _ _ =>
      if_neg (fun h => (mem_sdiff.mp h).2 ha))
  unfold echoes
  omega
end

section
structure FanArm (X : Finset Pt) (D s t e : ℝ) (u a y x : Pt) : Prop
    extends HighThird X D s t where
  core : Base (active X D) u a
  block : Frame (outer X D s) e s t u a y x
  step : Base (outer X D s) x u
  free : Tip (active X D) (-e) a u

namespace FanArm
variable (F : FanArm X D s t e u a y x)
include F

lemma sign : e^2=1 := F.block.first.sign
lemma edge : Step (outer X D s) e a x := F.block.last
lemma prev : Step (outer X D s) e y u := F.block.first
lemma xu : u ∈ X := active_sub F.core.left
lemma xa : a ∈ X := active_sub F.core.right
lemma xy : y ∈ X := outer_X F.prev.left
lemma xx : x ∈ X := outer_X F.edge.right
lemma ua : dist u a = D := F.base_pin F.core
lemma ux : dist u x = D := F.outer_D F.core.left F.step.flip
lemma to_x : Base (active X D) u x := (F.base_outer F.core.left).mp F.step.flip
lemma hub : u ∈ hubs X D := hub_of F.xu F.xa F.xx F.edge.ne F.ua F.ux
lemma moving : ¬Tip (active X D) e u a := by
  intro H
  exact (F.outer_paired.share_unique F.edge F.block.base.flip).mp F.step ((F.tip_outer F.core.left).mpr H)

lemma tip : a ∈ tipsD X D :=
  F.is_tipD ((F.core.peer_tips F.sign).resolve_left F.moving) F.free

lemma ya : dist y a = s := by
  refine (F.block.left.resolve_left ?_).2
  exact fun h => (F.outer_paired.share_unique F.prev.rev F.block.base).mp h
    ((F.tip_outer F.core.right).mpr F.free)

lemma yu : dist y u ≤ s := by
  apply F.cap y F.xy u F.xu
  exact fun h => F.outer_paired.no_side F.prev (F.bar_base F.outer_paired.held outer_X F.prev.left F.prev.right h)

lemma yx : dist y x = t := by
  refine F.block.long.resolve_left fun h => ?_
  have k := F.block.monge F.outer_paired (dist_pos.mp (h.symm ▸ F.positive : 0 < dist y x))
  rw [F.ua,F.ux,F.ya,h] at k
  exact (lt_irrefl _ k)

lemma first (ha : a ∈ visible X u D) : Tip (active X D) (-e) u a := by
  obtain ⟨b,c,H,K,L⟩ := F.fan_ends F.hub F.sign
  rcases L.cases ha with h|h
  · exact h.symm ▸ H
  exact (F.moving (h.symm ▸ K)).elim

lemma later (ha : a ∈ visible X u D) (hb : b ∈ X) (hub : dist u b = D)
    (hn : a ≠ b) : dist y b ≤ t := by
  have B := F.pin_base F.xu hb hub
  have h := spin_neg.mp ((F.first ha).last B hn.symm)
  have h₁ := F.prev.side F.edge.left (dist_pos.mp (F.ya.symm ▸ F.positive : 0 < dist y a)) F.core.ne
  have h₂ := F.prev.side (pin_outer B.right) (fun he => F.gap.not_ge (hub.symm.trans_le
    (by rw [← he,dist_comm];exact F.yu))) B.ne
  have h₃ := (F.outer_paired.held.mid_spin F.prev.right F.edge.left (pin_outer B.right)
    F.prev.left h h₂.rot).rot.rot
  have h₄ := F.outer_paired.held.outer_cost F.prev.left F.prev.right F.edge.left
    (pin_outer B.right) h₁ h₃
  rw [F.ua,hub,F.ya] at h₄
  exact F.cap_t F.xy hb (lt_of_add_lt_add_right h₄)

lemma seated (ha : a ∈ visible X u D) : FanSeat X D s t u a y := by
  refine ⟨⟨F.toTop,F.hub,ha,F.xy,(dist_comm _ _).trans F.ya,F.yu,?_⟩,fun {_} => F.later ha,x,F.xx,F.ux,F.yx⟩
  intro b hb hub
  by_cases hn : a = b
  · exact hn ▸ F.ya.le
  exact (F.later ha hb hub hn).trans F.lt.le

end FanArm
end

section
def ArmTo (X : Finset Pt) (D s t e : ℝ) (u a b : Pt) : Prop :=
  ∃ y x, FanArm X D s t e u a y x ∧ Tip (active X D) (-e) u b

def OuterUsed (X : Finset Pt) (D s t : ℝ) (u a : Pt) : Prop :=
  ∃ y ∈ outer X D s, FanSeat X D s t u a y

def outerUsed (X : Finset Pt) (D s t : ℝ) :=
  (terminalDirs X D).filter fun o => OuterUsed X D s t o.1 o.2

def Rise (X : Finset Pt) (D s t : ℝ) (u b : Pt) : Prop :=
  ∃ a ∈ middleD X D u, ∃ x y, FanEdge X D s u b a y ∧ FanEdge X D t u b x y

def rises (X : Finset Pt) (D s t : ℝ) :=
  (fanDirs X D).filter fun o => Rise X D s t o.1 o.2

namespace FanArm
variable (F : FanArm X D s t e u a y x)
include F

lemma earlier (K : Tip (active X D) (-e) u b) (hn : a ≠ b) : dist b y = D := by
  have B := K.toBase
  have hb := active_sub B.right
  have hub := F.base_pin B
  have h := spin_neg.mp (K.last F.core hn)
  have h₁ := F.prev.side (pin_outer B.right) (fun he => F.gap.not_ge (hub.symm.trans_le
    (by rw [← he,dist_comm];exact F.yu))) B.ne
  have h₂ := F.prev.side F.edge.left (ne_of_length F.ya F.positive) F.core.ne
  have h₃ := (F.outer_paired.held.mid_spin F.prev.right (pin_outer B.right) F.edge.left
    F.prev.left h h₂.rot).rot.rot
  have h₄ := F.outer_paired.held.outer_cost F.prev.left F.prev.right (pin_outer B.right)
    F.edge.left h₁ h₃
  rw [F.ua,hub,F.ya,dist_comm y b] at h₄
  by_contra k
  exact (lt_of_add_lt_add_right h₄).not_ge (F.cap _ hb _ F.xy k)

lemma start (K : Tip (active X D) (-e) u b) : b ∈ visible X u D := by
  obtain ⟨a',_,H,_,L⟩ := F.fan_ends F.hub F.sign
  exact (K.unique H).symm ▸ L.ha

lemma rise (K : Tip (active X D) (-e) u b) (hn : a ≠ b) :
    a ∈ middleD X D u ∧ ∃ q, FanEdge X D s u b a q ∧ FanEdge X D t u b x q := by
  have h : a ∉ visible X u D := fun h => hn ((F.first h).unique K)
  have hb := active_sub K.right
  have hub := F.base_pin K.toBase
  have hby := F.earlier K hn
  have hxb : x ≠ b := by
    rintro rfl
    exact (F.lt.trans F.gap).ne (F.yx.symm.trans ((dist_comm _ _).trans hby))
  exact ⟨mem_sdiff.mpr ⟨mem_shell.mpr ⟨F.xa,F.ua⟩,h⟩,y,
    ⟨F.xu,hb,F.xa,F.xy,hub,F.ua,hby,(dist_comm _ _).trans F.ya,hn,F.prev.ne⟩,
    ⟨F.xu,hb,F.xx,F.xy,hub,F.ux,hby,(dist_comm _ _).trans F.yx,hxb,F.prev.ne⟩⟩

lemma charge (K : Tip (active X D) (-e) u b) :
    (u,b) ∈ outerUsed X D s t ∪ rises X D s t := by
  have hd : (u,b) ∈ fanDirs X D := mem_fanDirs.mpr ⟨F.hub,F.start K⟩
  by_cases hn : a = b
  · subst b
    exact mem_union_left _ (mem_filter.mpr ⟨mem_terminalDirs.mpr ⟨hd,F.tip⟩,y,F.prev.left,
      F.seated (F.start K)⟩)
  obtain ⟨hm,q,S,H⟩ := F.rise K hn
  exact mem_union_right _ (mem_filter.mpr ⟨hd,a,hm,x,q,S,H⟩)

end FanArm

namespace ArmTo
variable (F : ArmTo X D s t e u a b)
include F

lemma flip_false (K : ArmTo X D s t (-e) u c b) : False := by
  obtain ⟨_,_,H,B⟩ := F
  obtain ⟨_,_,_,B'⟩ := K
  rw [neg_neg] at B'
  exact (mem_sdiff.mp (H.is_tipD B' B)).2 H.hub

lemma unique (K : ArmTo X D s t e u c b) : a = c := by
  obtain ⟨_,_,F,B⟩ := F
  obtain ⟨_,_,K,B'⟩ := K
  by_cases h : a = b
  · subst b
    by_contra hn
    exact (mem_sdiff.mp F.tip).2 (hub_of F.xa K.xu K.xy K.prev.ne.symm (F.base_pin F.free.toBase)
      (K.earlier B' (Ne.symm hn)))
  obtain ⟨_,_,L,_⟩ := F.rise B h
  by_cases k : c = b
  · subst b
    exact ((mem_sdiff.mp K.tip).2 (hub_of K.xa F.xu F.xy F.prev.ne.symm
      (K.base_pin K.free.toBase) (F.earlier B h))).elim
  obtain ⟨_,_,M,_⟩ := K.rise B' k
  exact (L.unique F.toTop M).1

end ArmTo
end

section
def ArmCharge (X : Finset Pt) (D s t e : ℝ) (o m : Pt × Pt) :=
  (o.1 = m.1 ∧ ArmTo X D s t e m.1 o.2 m.2) ∨
  (o.2 = m.1 ∧ ArmTo X D s t (-e) m.1 o.1 m.2)

lemma ArmCharge.unique {o p m : Pt × Pt}
    (H : ArmCharge X D s t e o m) (K : ArmCharge X D s t e p m) : o=p := by
  rcases H with ⟨h,F⟩|⟨h,F⟩ <;> rcases K with ⟨k,G⟩|⟨k,G⟩
  · exact Prod.ext (h.trans k.symm) (F.unique G)
  · exact (F.flip_false G).elim
  · exact (G.flip_false F).elim
  exact Prod.ext (F.unique G) (h.trans k.symm)

lemma HighThird.arm_charge (G : HighThird X D s t) (he : e^2=1)
    (ho : o ∈ pinFrames X D s t e \ continuations (active X D) e) :
    ∃ m ∈ outerUsed X D s t ∪ rises X D s t, ArmCharge X D s t e o m := by
  obtain ⟨ho,h⟩ := mem_sdiff.mp ho
  obtain ⟨h',k⟩ := mem_inter.mp ho
  have B := mem_bases.mp h'
  obtain ⟨a,x,H⟩ := mem_frameBases.mp k
  by_cases hf : Tip (active X D) (-e) o.2 o.1
  · have A := (G.paid B.left H).resolve_left (fun F =>
      (G.outer_paired.share_unique H.first.rev H.base).mp F ((G.tip_outer B.right).mpr hf))
    have L : FanArm X D s t e o.1 o.2 a x := ⟨G,B,H,A,hf⟩
    obtain ⟨b,_,K,_,_⟩ := G.fan_ends L.hub he
    exact ⟨(o.1,b),L.charge K,.inl ⟨rfl,a,x,L,K⟩⟩
  have hg : Tip (active X D) e o.1 o.2 := by
    by_contra hh
    exact h (mem_cont.mpr ⟨B,hh,hf⟩)
  have A := (G.paid B.left H).resolve_right (fun F =>
    (G.outer_paired.share_unique H.last H.base.flip).mp F ((G.tip_outer B.left).mpr hg))
  have L : FanArm X D s t (-e) o.2 o.1 x a := ⟨G,B.flip,H.rev,A,by rwa [neg_neg]⟩
  obtain ⟨b,_,K,_,_⟩ := G.fan_ends L.hub (sign_neg he)
  exact ⟨(o.2,b),L.charge K,.inr ⟨rfl,x,a,L,K⟩⟩

lemma HighThird.arm_total (G : HighThird X D s t) (he : e^2=1) :
    (pinFrames X D s t e).card ≤ distMult (hubs X D) D +
      (outerUsed X D s t).card + (rises X D s t).card := by
  have h := relation_bound (ArmCharge X D s t e)
    (fun _ ho => G.arm_charge he ho) (fun _ _ _ _ _ _ F K => F.unique K)
  have h' := card_union_le (outerUsed X D s t) (rises X D s t)
  have h₁ := card_le_card (show pinFrames X D s t e ⊆
    (pinFrames X D s t e \ continuations (active X D) e) ∪ continuations (active X D) e
    from fun _ h => mem_union.mpr (or_iff_not_imp_right.mpr fun k => mem_sdiff.mpr ⟨h,k⟩))
  have := card_union_le (pinFrames X D s t e \ continuations (active X D) e)
    (continuations (active X D) e)
  have := G.cont_count he
  omega

lemma Third.outer_seat (G : Third X D s t) (h : OuterUsed X D s t o.1 o.2) :
    (∑ z ∈ singleEnd X D s, seatPrice X D s t z o) = 0 := by
  obtain ⟨y,hy,K⟩ := h
  refine sum_eq_zero fun z hz => ?_
  rw [seatPrice,if_neg (fun F => (outer_ne_last hy (single_last hz)) (K.unique G.lt F))]

lemma HighField.seat_and_arm (G : HighField X D s t) (he : e^2=1) :
    2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) ≤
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
  have h₂ : (∑ o ∈ fanDirs X D, (basePrice X D s t o + 2 * flagN (EchoSeat X D s t o.1 o.2))) ≤
      2*(distMult (hubs X D) D + (claims X D s t).card +
        (occupied X D s t).card + (echoes X D s t).card) := by
    exact G.seat_upper
  omega
end

section
namespace HighRay
variable (G : HighRay X D s t)
include G

lemma six_seven : 6*D < 7*s := by
  have := G.pos
  have := G.positive
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by linarith only [G.major,sq_pos_of_pos G.pos])

lemma short_echo {w : ℝ} (hw : w^2 ≤ D^2) (hp : 0 < l) (hu : l ≤ s)
    (he : (D^2-t^2+l^2)^2 = (4*D^2-w^2)*l^2) : 2*l < 5*(D-s) := by
  have hD := G.pos
  have hg := G.gap
  have ht := G.height
  have hr := sub_pos.mpr hg
  have hy := sub_pos.mpr ((sq_lt_sq₀ G.tpos.le G.pos.le).mpr (G.lt.trans hg))
  have h₁ : 173/100*D*l ≤ D^2-t^2+l^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [he,mul_le_mul_of_nonneg_right hw (sq_nonneg l),
      mul_nonneg (sq_nonneg D) (sq_nonneg l)]
  have h₂ : l < D/2 := by
    by_contra! h
    linarith only [h₁,G.wideD,sq_pos_of_pos G.pos,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hu.trans hg.le)),
      mul_le_mul_of_nonneg_left h hD.le]
  have hw' : D^2-t^2 ≤ 4*s*(D-s) := by
    have hj : 0 < 2*s-D := by linarith only [G.six_seven,G.pos]
    linarith only [(sq_le_sq₀ hj.le G.tpos.le).mpr ht]
  by_contra! h
  have hk : 0 < 173/100*D - l - 5/2*(D-s) := by linarith only [G.six_seven,h₂,G.pos]
  linarith only [hw',h₁,mul_nonneg (sub_nonneg.mpr h) hk.le,
    mul_pos (show 0 < 7*s-6*D by linarith only [G.six_seven]) hr, mul_pos hD hr]

lemma mix_limit :
    s^2*((D^2-s^2)/2+4*s*(D-s)+25*(D-s)^2/4)+16*s^2*(D-s)^2 <
      3*D^2*(D^2-s^2) := by
  have hp := sub_pos.mpr G.gap
  have hh : 0 < s-6*(D-s) := by linarith only [G.six_seven]
  have hs := G.positive
  have h : 0 < s*(D-s)*((s-6*(D-s))^2+17/4*(D-s)*(s-6*(D-s))+3/2*(D-s)^2) +
      3*(D-s)^4 := by positivity
  linarith only [h]

lemma echo_mix {d w α β : ℝ} (hl : 0 ≤ l) (hu : 2*l < 5*(D-s))
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hdd : d ≤ s) (hww : d*w ≤ D^2-t^2)
    (hβ : β ≤ α) (hm : 6*D^2*(α+β-1) ≤ d^2)
    (hi : D^2-s^2 = β*(D^2-t^2)+(α+β-1)*w^2)
    (hk : β*(s^2-t^2) ≤ (α+β-1)*(D^2-t^2+l^2)) : False := by
  have hs := G.positive
  have hp := sub_pos.mpr G.gap
  have hx := sub_pos.mpr ((sq_lt_sq₀ G.tpos.le G.pos.le).mpr (G.lt.trans G.gap))
  have hy := sub_pos.mpr ((sq_lt_sq₀ hs.le G.pos.le).mpr G.gap)
  have h₁ : (D^2-s^2)/2 ≤ (α+β-1)*((D^2-s^2)/2+D^2-t^2+l^2+w^2) := by
    linarith only [hi,hk,mul_le_mul_of_nonneg_right hβ hy.le]
  have h₂ : 3*D^2*(D^2-s^2) ≤ d^2*((D^2-s^2)/2+(D^2-t^2)+l^2)+(D^2-t^2)^2 := by
    have h' := (sq_le_sq₀ (mul_nonneg hd hw) hx.le).mpr hww
    linarith only [h',mul_le_mul_of_nonneg_left h₁ (sq_nonneg D),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ (D^2-s^2)/2+(D^2-t^2)+l^2+w^2 by positivity)]
  have h₃ : D^2-t^2 ≤ 4*s*(D-s) := by
    have hj : 0 < 2*s-D := by linarith only [G.six_seven,G.pos]
    linarith only [(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
  have h₄ : (D^2-s^2)/2+(D^2-t^2)+l^2 ≤ (D^2-s^2)/2+4*s*(D-s)+25*(D-s)^2/4 := by
    linarith only [h₃,(sq_lt_sq₀ (by positivity) (by positivity)).mpr hu]
  have h₅ := mul_le_mul ((sq_le_sq₀ hd hs.le).mpr hdd) h₄
    (show 0 ≤ (D^2-s^2)/2+(D^2-t^2)+l^2 by positivity) (sq_nonneg _)
  linarith only [h₂,h₅,(sq_le_sq₀ hx.le (by positivity)).mpr h₃,G.mix_limit]

end HighRay
end

section
lemma mem_middleD : x ∈ middleD X D u ↔ x ∈ X ∧ dist u x = D ∧ x ∉ visible X u D := by
  simp only [middleD,mem_sdiff,mem_shell,and_assoc]

lemma FanEnds.third (L : FanEnds X D s a b c) (hx : x ∈ middleD X D a)
    (hl : (middleD X D a).card ≤ 1) (hy : y ∈ X) (hay : dist a y = D)
    (hn : y ≠ b) (hm : y ≠ x) : y = c := by
  by_contra h
  exact hm (card_le_one.mp hl _ (L.middle hy hay hn h) _ hx)

lemma FanEnds.hit (L : FanEnds X D s a b c) (G : Third X D s t)
    (F : FanSeat X D s t a b z) (hh : 2 ≤ (fanHits X D t a z).card) :
    ∃ x ∈ middleD X D a, dist z x = t := by
  obtain ⟨x,hx,h⟩ := exists_mem_ne (show 1 < (fanHits X D t a z).card from hh) c
  obtain ⟨hx,hax,hzx⟩ := mem_fanHits.mp hx
  exact ⟨x,L.middle hx hax (fun he => G.lt.ne (hzx.symm.trans (he.symm ▸ F.za))) h,hzx⟩

structure Echo (X : Finset Pt) (D s t : ℝ) (a b c z x : Pt) : Prop
    extends HighRay X D s t where
  ends : FanEnds X D s a b c
  hz : z ∈ singleEnd X D s
  hx : x ∈ middleD X D a
  zb : dist z b = s
  zc : dist z c = t
  zx : dist z x = t

lemma FanEnds.echo (L : FanEnds X D s a b c) (G : HighRay X D s t)
    (hl : (middleD X D a).card ≤ 1) (h : EchoSeat X D s t a b) :
    ∃ z x, Echo X D s t a b c z x := by
  obtain ⟨z,hz,F,hh⟩ := h
  obtain ⟨x,hx,hzx⟩ := L.hit G.toThird F hh
  obtain ⟨y,hy,hn⟩ := exists_mem_ne (show 1 < (fanHits X D t a z).card from hh) x
  obtain ⟨hy,hay,hzy⟩ := mem_fanHits.mp hy
  have he := L.third hx hl hy hay (fun he => G.lt.ne (hzy.symm.trans (he.symm ▸ F.za))) hn
  exact ⟨z,x,G,L,hz,hx,F.za,he ▸ hzy,hzx⟩

namespace Echo
variable (O : Echo X D s t a b c z x)
include O

lemma ax : dist a x = D := (mem_middleD.mp O.hx).2.1
lemma small : 2*dist a z < 5*(D-s) := by
  have h : x ≠ c := fun k => (mem_middleD.mp O.hx).2.2 (k.symm ▸ O.ends.hc)
  have hn := active_ne_rest O.ends.U.left (rim_sub (single_sub O.hz))
  have he := corner_sq h hn O.ax O.ends.uc O.zx O.zc
  exact O.short_echo (sq_cap (O.bound _ (mem_middleD.mp O.hx).1 _ O.ends.xc))
    (dist_pos.mpr hn) ((dist_comm _ _).trans_le (O.rest_limit (rim_sub (single_sub O.hz)) O.ends.xu))
    (by linarith only [he])

lemma mirrored (F : Echo X D s t a c b u y) :
    s^2-t^2 = dist b c*dist z u ∧ dist a z = dist a u := by
  have hzb := (dist_comm b z).trans O.zb
  have hzc := (dist_comm c z).trans O.zc
  have hub := (dist_comm b u).trans F.zc
  have huc := (dist_comm c u).trans F.zb
  have hz := along_eq b c z
  have hu := along_eq b c u
  rw [hzb,hzc] at hz
  rw [hub,huc] at hu
  have hh : along b c z = dist b c^2-along b c u := by linarith only [hz,hu]
  have h₁ := coords b c z
  have h₂ := coords b c u
  have h₃ := coords_dist b c z u
  rw [hzb,hh] at h₁
  rw [hub] at h₂
  have hp := sq_pos_of_pos (dist_pos.mpr O.ends.ne)
  have ht : turn b c z = turn b c u := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn b c z^2 = turn b c u^2 by
      linarith only [h₁,h₂,congrArg (fun v => dist b c^2*v) hu])).resolve_right
    intro he
    rw [he,hh] at h₃
    have hc : dist b c^2 + dist z u^2 = 2*(s^2+t^2) := by
      apply mul_left_cancel₀ hp.ne'
      linarith only [h₂,h₃,congrArg (fun v => dist b c^2*v) hu]
    linarith only [hc,sq_cap O.ends.ac,sq_cap (O.last_limit (single_last O.hz) (rim_sub (single_sub F.hz))),
      sq_pos_of_pos O.positive,sq_nonneg t]
  constructor
  · rw [ht,sub_self] at h₃
    have hw : s^2-t^2 = along b c z-along b c u := by linarith only [hz,hu]
    apply (sq_eq_sq₀ (sub_nonneg.mpr ((sq_le_sq₀ O.tpos.le O.positive.le).mpr O.lt.le))
      (by positivity)).mp
    rw [hw,mul_pow]
    linarith only [h₃]
  have hk := along_eq b c a
  rw [dist_comm b a,dist_comm c a,O.ends.ua,O.ends.uc] at hk
  have hd := coord_dot b c a z
  have he := coord_dot b c a u
  rw [ht] at hd
  have hf := along_eq b a z
  have hg := along_eq b a u
  rw [hzb] at hf
  rw [hub] at hg
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  apply mul_left_cancel₀ hp.ne'
  linarith only [hd,he,congrArg (fun v => (along b c z-along b c u)*v) hk,
    congrArg (fun v => dist b c^2*v) hz,congrArg (fun v => dist b c^2*v) hu,
    congrArg (fun v => dist b c^2*v) hf,congrArg (fun v => dist b c^2*v) hg]

lemma centered (F : Echo X D s t a c b u x) : dist b x = dist c x := by
  obtain ⟨α,β,_,_,_,he⟩ := (O.ends.mix O.hx).summary O.pos O.ends.ua O.ends.uc O.ax
    (O.ends.ac.trans O.gap.le)
  have hz := he z
  have hu := he u
  rw [dist_comm x z,dist_comm b z,dist_comm c z,O.zb,O.zc,O.zx] at hz
  rw [dist_comm x u,dist_comm b u,dist_comm c u,F.zb,F.zc,F.zx,← (O.mirrored F).2] at hu
  have hp := sub_pos.mpr ((sq_lt_sq₀ O.tpos.le O.positive.le).mpr O.lt)
  have hβ : α = β := by
    apply mul_right_cancel₀ hp.ne'
    linarith only [hz,hu]
  have h₃ := he b
  have h₄ := he c
  rw [dist_self,dist_comm c b,O.ends.ua,dist_comm x b] at h₃
  rw [dist_self,O.ends.uc,dist_comm x c,hβ] at h₄
  rw [hβ] at h₃
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [h₃,h₄]

end Echo
end

section
def middleHits (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (middleD X D a).filter fun x => ∃ b c z, FixedCorner X D s a b c z ∧ dist z x = t

def fanRises (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (visible X a D).filter fun b => Rise X D s t a b

def fanEchoes (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (visible X a D).filter fun b => EchoSeat X D s t a b

namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma ends : FanEnds X D s a b c := ⟨F.toTop,F.hub,F.visible_b,F.swap.visible_b,F.ne⟩

lemma end_s (hx : x ∈ visible X a D) : dist z x = s :=
  (mem_shell.mp (F.full.2.symm ▸ hx : x ∈ shell (centers X D s) z s)).2

lemma cap_middle (G : Third X D s t) (hx : x ∈ middleD X D a) : dist z x ≤ t := by
  obtain ⟨hx,hax,hn⟩ := mem_middleD.mp hx
  refine G.cap_t F.xz hx ((F.rest_limit F.hz hx).lt_of_ne fun h => hn ?_)
  exact G.visible_contact F.xa (mem_linked.mpr ⟨mem_pin' F.xa hx hax,z,F.wz,
    (dist_comm _ _).trans h⟩) hax

lemma forbid_hit (G : Third X D s t) (H : FanSeat X D s t a u y)
    (hx : x ∈ middleD X D a) (hyx : dist y x = t) : False := by
  obtain ⟨v,L⟩ := F.another_end F.hub H.ha
  have K := G.contact F.hub L.U F.hz (F.end_s L.ha)
  have hh := F.cap_middle G hx
  obtain ⟨hx,hax,hn⟩ := mem_middleD.mp hx
  have h₁ := H.closer K hx hax (fun he => hn (he ▸ L.ha)) (hh.trans_eq hyx.symm)
  have h₂ := K.closer H.toFanContact L.xc L.uc L.ne ((H.other L.xc L.uc L.ne).trans
    (G.lt.le.trans_eq (F.end_s L.hc).symm))
  have e := H.same K (le_antisymm h₁ h₂)
  subst y
  exact G.lt.not_ge ((F.end_s L.hc).symm.trans_le (H.other L.xc L.uc L.ne))

lemma no_echo (G : Third X D s t) : fanEchoes X D s t a = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨hu,y,_,H,hh⟩ := mem_filter.mp hu
  obtain ⟨v,L⟩ := F.another_end F.hub hu
  obtain ⟨x,hx,hyx⟩ := L.hit G H hh
  exact F.forbid_hit G H hx hyx

lemma middle_card (t : ℝ) : middleHits X D s t a = shell (middleD X D a) z t := by
  ext x
  rw [middleHits,mem_filter,mem_shell]
  exact ⟨fun ⟨h,_,_,_,K,h'⟩ => ⟨h,(F.unique K).symm ▸ h'⟩,fun ⟨h,h'⟩ => ⟨h,b,c,z,F,h'⟩⟩

end FixedCorner

lemma FanEnds.rise_edge (L : FanEnds X D s a b c) (G : Third X D s t)
    (hl : (middleD X D a).card ≤ 1) (h : Rise X D s t a b) :
    ∃ x ∈ middleD X D a, ∃ y, FanEdge X D s a b x y ∧ FanEdge X D t a b c y := by
  obtain ⟨x,hx,u,y,F,J⟩ := h
  have hne : u ≠ x := by
    rintro rfl
    exact G.lt.ne (J.xy.symm.trans F.xy)
  exact ⟨x,hx,y,F,(L.third hx hl J.hx J.ax J.xb hne) ▸ J⟩
end

section
namespace FanEnds
variable (L : FanEnds X D s a b c) (G : HighRay X D s t)
include L G

lemma oppose (hx : x ∈ middleD X D a) (F : FanEdge X D s a b x y)
    (J : FanEdge X D t a b c y) (hz : 2*dist a z < 5*(D-s)) (hzx : dist z x = t)
    (h : (dist z b = s ∧ t ≤ dist z c) ∨ (t ≤ dist z b ∧ dist z c = s)) :
    dist c x < dist b x := by
  by_contra! hh
  obtain ⟨α,β,hα,hβ,hS,he⟩ := (L.mix hx).deficit L.ua L.uc F.ax
  have hm : 6*D^2*(α+β-1) ≤ dist b c^2 := by
    have h₁ := he b
    have h₂ := he c
    rw [dist_self,dist_comm c b,L.ua,dist_comm x b] at h₁
    rw [dist_self,L.uc,dist_comm x c] at h₂
    have hb := along_eq a x b
    have hc := along_eq a x c
    rw [F.ax,L.ua,dist_comm x b] at hb
    rw [F.ax,L.uc,dist_comm x c] at hc
    have hl := cone_sq F.ax L.ua L.uc
    rw [show along a x b+along a x c = (α+β)*(2*D^2-dist b c^2/2) by
      linarith only [h₁,h₂,hb,hc]] at hl
    exact (mix_total G.pos (sq_cap (L.ac.trans G.gap.le)) hS hl).2
  have h₁ := he b
  have h₂ := he c
  rw [dist_self,dist_comm c b,F.ab,dist_comm x b] at h₁
  rw [dist_self,L.uc,dist_comm x c] at h₂
  have hba : β ≤ α := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (dist_pos.mpr L.ne))
    linarith only [h₁,h₂,sq_cap hh]
  refine G.echo_mix dist_nonneg hz dist_nonneg dist_nonneg L.ac (G.product J) hba hm ?_ ?_
  · have h' := he y
    rw [F.xy,F.by',J.xy] at h'
    linarith only [h']
  have h' := he z
  rw [dist_comm x z,dist_comm b z,dist_comm c z,hzx] at h'
  rcases h with ⟨hzb,hzc⟩|⟨hzb,hzc⟩
  · rw [hzb] at h'
    linarith only [h',mul_le_mul_of_nonneg_right hba
      (sub_nonneg.mpr ((sq_le_sq₀ G.tpos.le G.positive.le).mpr G.lt.le)),
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzc) hβ.le]
  rw [hzc] at h'
  linarith only [h',mul_le_mul_of_nonneg_left ((sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb) hα.le]

lemma longer (hl : (middleD X D a).card ≤ 1) (h : Rise X D s t a b)
    (hh : 0 < (fanEchoes X D s t a).card + (middleHits X D s t a).card) :
    ∃ x ∈ middleD X D a, dist c x < dist b x := by
  obtain ⟨x,hx,y,F,J⟩ := L.rise_edge G.toThird hl h
  refine ⟨x,hx,?_⟩
  rcases Nat.add_pos_iff_pos_or_pos.mp hh with k|k
  · obtain ⟨d,hd⟩ := card_pos.mp k
    obtain ⟨hd,h'⟩ := mem_filter.mp hd
    rcases L.cases hd with rfl|rfl
    · obtain ⟨z,u,O⟩ := L.echo G hl h'
      obtain rfl := card_le_one.mp hl _ hx _ O.hx
      exact L.oppose G hx F J O.small O.zx (.inl ⟨O.zb,O.zc.ge⟩)
    obtain ⟨z,u,O⟩ := L.rev.echo G hl h'
    obtain rfl := card_le_one.mp hl _ hx _ O.hx
    exact L.oppose G hx F J O.small O.zx (.inr ⟨O.zc.ge,O.zb⟩)
  obtain ⟨u,hu⟩ := card_pos.mp k
  obtain ⟨hu,_,_,z,K,hzu⟩ := mem_filter.mp hu
  obtain rfl := card_le_one.mp hl _ hx _ hu
  exact L.oppose G hx F J (by linarith only [K.thin.slim G.high,G.gap]) hzu
    (.inl ⟨K.end_s L.ha,G.lt.le.trans_eq (K.end_s L.hc).symm⟩)

lemma no_pair (hl : (middleD X D a).card ≤ 1) (h : Rise X D s t a b)
    (hd : 2 ≤ (fanEchoes X D s t a).card) : False := by
  have he : fanEchoes X D s t a = visible X a D :=
    eq_of_subset_of_card_le (filter_subset _ _) ((G.ends_card L.vu).le.trans hd)
  obtain ⟨x,hx,h'⟩ := L.longer G hl h (by omega)
  obtain ⟨z,u,O⟩ := L.echo G hl (mem_filter.mp (show b ∈ fanEchoes X D s t a from he.symm ▸ L.ha)).2
  obtain ⟨w,v,J⟩ := L.rev.echo G hl (mem_filter.mp (show c ∈ fanEchoes X D s t a from he.symm ▸ L.hc)).2
  obtain rfl := card_le_one.mp hl _ hx _ O.hx
  obtain rfl := card_le_one.mp hl _ O.hx _ J.hx
  exact h'.not_ge (O.centered J).le

end FanEnds
end

section
lemma HighRay.fan_cost (G : HighRay X D s t) (ha : a ∈ hubs X D) :
    (fanRises X D s t a).card + (fanEchoes X D s t a).card + (middleHits X D s t a).card ≤
      2*(middleD X D a).card := by
  have hi : (fanRises X D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.ends_card ha)
  have hd : (fanEchoes X D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.ends_card ha)
  have hm : (middleHits X D s t a).card ≤ (middleD X D a).card :=
    card_le_card (filter_subset _ _)
  have hk : (fanEchoes X D s t a).card = 0 ∨ (middleHits X D s t a).card = 0 := by
    by_cases h : 0 < (middleHits X D s t a).card
    · obtain ⟨x,hx⟩ := card_pos.mp h
      obtain ⟨_,_,_,_,F,_⟩ := mem_filter.mp hx
      exact .inl (card_eq_zero.mpr (F.no_echo G.toThird))
    exact .inr (by omega)
  by_cases hl : (middleD X D a).card ≤ 1
  · by_cases h : (middleD X D a).card = 0
    · have hn : ∀ z, z ∉ middleD X D a := by rw [card_eq_zero.mp h];simp
      have h₁ : fanRises X D s t a = ∅ := by
        refine eq_empty_of_forall_notMem fun b hb => ?_
        obtain ⟨_,x,hx,_⟩ := mem_filter.mp hb
        exact hn x hx
      have h₂ : fanEchoes X D s t a = ∅ := by
        refine eq_empty_of_forall_notMem fun b hb => ?_
        obtain ⟨hb,hh⟩ := mem_filter.mp hb
        obtain ⟨_,L⟩ := G.another_end ha hb
        obtain ⟨_,x,O⟩ := L.echo G hl hh
        exact hn x O.hx
      rw [h₁,h₂,card_empty]
      omega
    by_contra! ht
    have hh : 0 < (fanEchoes X D s t a).card + (middleHits X D s t a).card := by omega
    have he : (fanRises X D s t a).card ≤ 1 := by
      apply card_le_one.mpr
      intro b hb c hc
      by_contra hn
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      obtain ⟨hc,ec⟩ := mem_filter.mp hc
      have L : FanEnds X D s a b c := ⟨G.toTop,ha,hb,hc,hn⟩
      obtain ⟨x,hx,h₁⟩ := L.longer G hl eb hh
      obtain ⟨y,hy,h₂⟩ := L.rev.longer G hl ec hh
      rw [card_le_one.mp hl _ hx _ hy] at h₁
      exact h₁.asymm h₂
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (fanRises X D s t a).card by omega)
    obtain ⟨hb,h⟩ := mem_filter.mp hb
    obtain ⟨_,L⟩ := G.another_end ha hb
    exact L.no_pair G hl h (by omega)
  omega

lemma Top.middle_total (T : Top X D s) : (∑ a ∈ hubs X D, (middleD X D a).card) = extrasD X D := by
  have h (a : Pt) (ha : a ∈ hubs X D) :
      (middleD X D a).card + 2 = (shell (active X D) a D).card := by
    rw [shell_active (hubs_X ha),← T.ends_card ha]
    exact card_sdiff_add_card_eq_card visible_sub
  have k := sum_congr rfl h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at k
  have h₁ := between_sum (active X D) (active X D) (hubs X D) D hubs_pin
  rw [between_self _ T.pos,active_eq,← show tipsD X D = active X D \ hubs X D from rfl,tipsD_count] at h₁
  have h₂ : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  have := T.hub_bound
  have := T.component_edges
  unfold betweenCount at h₁
  unfold extrasD
  omega

def middleTotal (X : Finset Pt) (D s t : ℝ) :=
  ∑ a ∈ hubs X D, (middleHits X D s t a).card

def lostMiddle (X : Finset Pt) (D s t : ℝ) :=
  2*extrasD X D - ((rises X D s t).card + (echoes X D s t).card + middleTotal X D s t)

lemma HighRay.echo_total (G : HighRay X D s t) :
    (rises X D s t).card + (echoes X D s t).card + middleTotal X D s t + lostMiddle X D s t =
      2*extrasD X D := by
  have k := sum_le_sum fun a ha => G.fan_cost (a:=a) ha
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,G.middle_total] at k
  have h₁ : (rises X D s t).card = ∑ a ∈ hubs X D, (fanRises X D s t a).card := by
    simp only [rises,fanRises,card_filter,sum_fanDirs]
  have h₂ : (echoes X D s t).card = ∑ a ∈ hubs X D, (fanEchoes X D s t a).card := by
    simp only [echoes,fanEchoes,card_filter,sum_fanDirs]
  rw [lostMiddle,h₁,h₂]
  exact Nat.add_sub_of_le k
end

section
lemma corner_slack {p w d : ℝ} (hD : 0 < D) (hs : 2*D < 3*s) (hg : s < D)
    (hr : 0 < r) (h₁ : d^2 ≤ s^2) (hw : 6*w ≤ (D-s)^2)
    (hp : p = D*(D-s)+w) (he : 4*w*(2*D*s-w) = r^2*d^2) :
    16*p*w < r^2*(D^2-s^2) := by
  have hl : 0 < s := by linarith only [hD,hs]
  have hh := sub_pos.mpr hg
  have hu : 0 < 2*D*s-w := by
    linarith only [hw, (sq_lt_sq₀ hh.le hD.le).mpr (show D-s < D by linarith only [hl]),
      mul_lt_mul_of_pos_left hs hD, sq_pos_of_pos hD]
  have ht : 4*p*s^2 < (D^2-s^2)*(2*D*s-w) := by
    have hv : 3*s^2+D^2 < 12*D*s := by
      linarith only [mul_lt_mul_of_pos_left hs hD,
        (sq_lt_sq₀ hl.le hD.le).mpr hg,sq_pos_of_pos hD]
    rw [hp]
    linarith only [mul_lt_mul_of_pos_right hv (sq_pos_of_pos hh),
      mul_le_mul_of_nonneg_right hw (show 0 ≤ 3*s^2+D^2 by positivity)]
  have hw₀ : 0 ≤ w := nonneg_of_mul_nonneg_left
    (show 0 ≤ w*(2*D*s-w) by linarith only [he,mul_nonneg (sq_nonneg r) (sq_nonneg d)]) hu
  have hp₀ : 0 < p := by rw [hp];positivity
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [mul_lt_mul_of_pos_left ht (sq_pos_of_pos hr),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ p*r^2 by positivity),
    congrArg (fun v => p*v) he]

namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma proj_b : 2*along a b z = D^2-s^2+dist a z^2 := by
  have h := along_eq a b z
  rw [F.ab,dist_comm b z,F.zb] at h
  linarith only [h]

lemma proj_pos : 0 < along a b z := by
  linarith only [F.proj_b,(sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap,sq_nonneg (dist a z)]

lemma proj_both (y : Pt) :
    2*along a b z * along a z y = dist a z^2*(along a b y+along a c y) := by
  rw [F.proj_b]
  exact equal_projection F.ne F.az F.ab F.ac F.zb F.zc y

lemma slack : 16*along a b z*(along a b z-D*(D-s)) < dist a z^2*(D^2-s^2) := by
  have hh := symmetric_chord F.ne F.az F.ab F.ac F.zb F.zc
  have hk := coords a z b
  rw [F.ab,along_commute a z b] at hk
  refine corner_slack F.pos F.high F.gap (dist_pos.mpr F.az) (sq_cap F.cap_bc)
    ?_ (by ring) ?_
  · have k := (sq_le_sq₀ (by have := F.thin.short;positivity)
      (by have := sub_pos.mpr F.gap;positivity)).mpr F.thin.radical
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at k
    linarith only [k,F.proj_b]
  linarith only [hh,hk,congrArg (fun t => D^2*t) F.proj_b]

end FixedCorner
end

section
lemma corner_floor {p q Z u v k L : ℝ} (hD : 0 < D) (_hp : 0 < p) (hq : 0 < q)
    (hu : 0 < D^2-u) (hk : 0 < k) (hL : L^2 ≤ 2*D^2*k)
    (h₁ : D^2*q ≤ 4*p*Z*L) (h₂ : (D^2-u)*k ≤ v*L) :
    q*(D^2-u) ≤ 8*p*(Z*v) := by
  have h₃ := mul_le_mul h₁ h₂ (mul_pos hu hk).le
    ((show 0 < D^2*q by positivity).le.trans h₁)
  have h₄ : 0 < p*(Z*v) := by
    have h₅ := lt_of_lt_of_le (mul_pos (mul_pos (sq_pos_of_pos hD) hq) (mul_pos hu hk)) h₃
    exact pos_of_mul_pos_left (show 0 < p*(Z*v)*(4*L^2) by linarith only [h₅])
      (by positivity : 0 ≤ 4*L^2)
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hD) hk)
  linarith only [h₃,mul_le_mul_of_nonneg_left hL h₄.le]

lemma corner_roof {p q Z u v : ℝ} (hD : 0 < D) (hs : 0 < s) (hg : s < D)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (huv : u^2+v^2 = D^2*s^2)
    (h₁ : p*(D^2-u)-Z*v ≥ D^2*(D-s)^2)
    (h₂ : p*(Z*v) ≤ Z^2*u) (h₃ : 16*p*(p-D*(D-s)) < q)
    (h₄ : q*(D^2-u) ≤ 8*p*(Z*v)) : False := by
  have hx : u ≤ D*s := (sq_le_sq₀ hu.le (mul_pos hD hs).le).mp
    (by linarith only [huv,sq_nonneg v])
  have hl : D*(D-s) ≤ D^2-u := by linarith only [hx]
  have hm := mul_pos hD (sub_pos.mpr hg)
  have h₅ : 0 < Z*v := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hq (hm.trans_le hl)) h₄)
    (by positivity : 0 ≤ 8*p)
  have h₆ : p*v^2 ≤ Z*v*u := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (left_ne_zero_of_mul h₅.ne'))
    linarith only [mul_le_mul_of_nonneg_right h₂ h₅.le]
  have h₇ : 2*p*(D*s-u) ≤ Z*v := by
    apply le_of_mul_le_mul_right _ (show 0 < D*s+u by positivity)
    linarith only [h₆,mul_le_mul_of_nonneg_left hx h₅.le,congrArg (fun r => p*r) huv]
  have h₈ : Z*v ≤ 2*D*(D-s)*(p-D*(D-s)) := by linarith only [h₁,h₇]
  linarith only [h₄,mul_lt_mul_of_pos_left h₃ hm,mul_le_mul_of_nonneg_left hl hq.le,
    mul_le_mul_of_nonneg_left h₈ hp.le]

namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma supports (_hv : v ∈ X) (hbv : dist b v = D) (hn : v ≠ a)
    (hcv : dist c v ≤ s) :
    D^2*(dist a z^2*(D^2-s^2)) ≤ 4*along a b z * turn a b z * turn a b v := by
  have h := along_eq a c v
  have h' := along_eq a b v
  rw [F.ac] at h
  rw [F.ab,hbv] at h'
  have hd := coord_dot a b z v
  have ht := coords a b z
  rw [F.ab] at hd ht
  have k := (sq_pos_of_pos (dist_pos.mpr (Ne.symm hn)))
  linarith only [congrArg (fun m => D^2*m) (F.proj_both v),
    congrArg (fun m => dist a z^2*D^2*m) h,congrArg (fun m => dist a z^2*D^2*m) h',
    congrArg (fun m => 4*along a b z*m) hd,
    congrArg (fun m => 4*along a b v*m) ht,
    mul_nonneg (sq_nonneg (turn a b z)) (show 0 ≤ along a b v by linarith only [k,h']),
    mul_le_mul_of_nonneg_left (sq_cap hcv) (show 0 ≤ D^2*dist a z^2 by positivity)]

end FixedCorner
end

section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma corner_near_side (hay : dist a y = s) (h : dist b y ≤ dist c y) :
    along a b z*(turn a b z*turn a b y) ≤ turn a b z^2*along a b y := by
  have hb := along_eq a b y
  have hc := along_eq a c y
  rw [F.ab,hay] at hb
  rw [F.ac,hay] at hc
  have k : along a c y ≤ along a b y := by linarith only [hb,hc,sq_cap h]
  have hh := F.proj_both y
  have hd := coord_dot a b z y
  have ht := coords a b z
  rw [F.ab] at hd ht
  linarith only [congrArg (fun n => D^2*n) hh,
    congrArg (fun n => along a b z*n) hd,congrArg (fun n => along a b y*n) ht,
    mul_le_mul_of_nonneg_left k (show 0 ≤ D^2*dist a z^2 by positivity)]

lemma adjacent (G : HighRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hv : v ∈ X) (hbv : dist b v = D) (hn : v ≠ a) : dist v y = D := by
  by_contra hf
  have hcv : dist c v ≤ s := by
    apply G.cap c F.xc v hv
    exact fun h => G.no_four F.xa hv F.xb F.xc hn.symm F.ne F.ab F.ac
      ((dist_comm _ _).trans hbv) ((dist_comm _ _).trans h)
  have hvy := G.cap v hv y hy hf
  have hby := G.mixed F.xa F.xb hy F.ab hay
  have hb := along_eq a b y
  have hk := along_eq a b v
  rw [F.ab,hay] at hb
  rw [F.ab,hbv] at hk
  have hv₂ := coords a b v
  have hu₂ := coords a b y
  rw [F.ab] at hv₂
  rw [F.ab,hay] at hu₂
  have hp := F.proj_pos
  have hq := mul_pos (sq_pos_of_pos (dist_pos.mpr F.az))
    (sub_pos.mpr ((sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap))
  have hu : 0 < along a b y := by
    linarith only [hb,sq_cap (hby.trans G.lt.le),sq_pos_of_pos F.pos]
  have hu' : 0 < D^2-along a b y := by
    linarith only [hb,sq_nonneg (dist b y),(sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap]
  have hk' : 0 < along a b v := by
    linarith only [hk,sq_pos_of_pos (dist_pos.mpr hn.symm)]
  refine corner_roof F.pos F.positive F.gap hp hq hu hu₂ ?_ (F.corner_near_side hay h)
    F.slack (corner_floor F.pos hp hq hu' hk' ?_ (F.supports hv hbv hn hcv) ?_)
  · have hh := along_eq a z y
    have hd := coord_dot a b z y
    rw [hay,hzy] at hh
    rw [F.ab] at hd
    have hj : 0 < 2*s-D := by linarith only [F.high,F.pos]
    have hl : (D-s)^2 ≤ along a b z-along a z y := by
      linarith only [F.proj_b,hh,(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
    linarith only [hd,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]
  · linarith only [hv₂,congrArg (fun m => D^2*m) hk,sq_nonneg (along a b v)]
  have hh := along_eq a v y
  rw [hay] at hh
  have h' : along a b v ≤ along a v y := by linarith only [hk,hh,sq_cap hvy]
  have hd := coord_dot a b v y
  rw [F.ab] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left h' (sq_nonneg D)]

end FixedCorner
end

section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma gap_sq : dist a z^2 < D^2-s^2 := by
  have hg := sub_pos.mpr F.gap
  have hs := F.thin.slim F.high
  linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr hs,
    mul_lt_mul_of_pos_right F.high hg, sq_pos_of_pos hg,
    mul_pos F.positive hg]

lemma inside (G : HighField X D s t) (hy : y ∈ X) (hzy : dist z y = t) : dist b y ≤ s := by
  apply G.cap _ F.xb _ hy
  intro hby
  exact (G.s_other (single_last F.yz) (G.pin_base F.xb hy hby) F.zb).ne hzy

lemma level (G : HighField X D s t) (hy : y ∈ X) (hzy : dist z y = t) (hn : dist a y ≠ D) :
    dist a y = s := by
  apply G.next F.xa hy (G.cap _ F.xa _ hy hn)
  by_contra! h
  have hy₁ := along_eq a b y
  have hy₂ := along_eq a c y
  rw [F.ab] at hy₁
  rw [F.ac] at hy₂
  have h₂ : along a b z < along a b y + along a c y := by
    linarith only [hy₁,hy₂,sq_cap (F.inside G hy hzy),sq_cap (F.swap.inside G hy hzy),
      F.gap_sq,F.proj_b,sq_nonneg (dist a y)]
  have h' := along_eq a z y
  rw [hzy] at h'
  have h₃ : 2*along a z y ≤ dist a z^2 := by linarith only [h',sq_cap h]
  linarith only [F.proj_both y,mul_le_mul_of_nonneg_left h₃ F.proj_pos.le,
    mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos (dist_pos.mpr F.az))]

lemma off_axis : turn a z b ≠ 0 := by
  have h := symmetric_chord F.ne F.az F.ab F.ac F.zb F.zc
  have ht := mul_pos (sq_pos_of_pos (dist_pos.mpr F.az)) (sq_pos_of_pos (dist_pos.mpr F.ne))
  intro k
  rw [k] at h
  linarith only [h,ht]

lemma axial : along a b z < D*dist a z := by
  have h := coords a z b
  rw [F.ab,along_commute a z b] at h
  exact (sq_lt_sq₀ F.proj_pos.le (mul_nonneg F.pos.le dist_nonneg)).mp
    (by linarith only [h,sq_pos_of_ne_zero F.off_axis])

lemma bound_ray (G : HighRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) : D * dist a z < s^2-t^2 := by
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  have h₃ := along_eq a z y
  rw [F.ab,hay] at h₁
  rw [F.ac,hay] at h₂
  rw [hay,hzy] at h₃
  have h₄ : D^2+(s^2-t^2) ≤ along a b y + along a c y := by
    linarith only [h₁,h₂,sq_cap (G.mixed F.xa F.xb hy F.ab hay),sq_cap (G.mixed F.xa F.xc hy F.ac hay)]
  have h₅ : 0 < along a z y := by
    linarith only [h₃,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg (dist a z)]
  have hd := ((dist_comm _ _).trans_le (F.rest_limit F.hz F.xa)).trans_lt F.gap
  apply lt_of_mul_lt_mul_left _ (mul_pos (dist_pos.mpr F.az) (sub_pos.mpr hd)).le
  linarith only [F.proj_both y,mul_lt_mul_of_pos_right F.axial h₅,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg (dist a z)),congrArg (fun m => D*dist a z*m) h₃]

lemma clear_ray (G : HighRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) : middleD X D a = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := F.cap_middle G.toThird hx
  have k := dist_triangle a z x
  rw [(mem_middleD.mp hx).2.1] at k
  exact (G.across_gap (r:=dist a z) (by linarith only [h,k])).not_ge (F.bound_ray G hy hay hzy).le

end FixedCorner
end

section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma same_pivot (K : FixedCorner X D s u p q z) : a = u := by
  have h : visible X u D = visible X a D := K.full.2.symm.trans F.full.2
  have H : b ∈ visible X u D := h.symm ▸ F.visible_b
  have J : c ∈ visible X u D := h.symm ▸ F.swap.visible_b
  exact F.common_unique F.ends.U F.ends.V
    (F.pin_base K.xa F.xb (mem_shell.mp (visible_sub H)).2)
    (F.pin_base K.xa F.xc (mem_shell.mp (visible_sub J)).2) F.ne

lemma same_other (K : FixedCorner X D s a b d z) : c = d :=
  (F.ends.cases K.swap.visible_b).resolve_left K.ne.symm |>.symm

lemma near_product (h : dist b y ≤ dist c y) :
    0 ≤ turn a z b * turn a z y := by
  have hb := along_eq a b y
  have hc := along_eq a c y
  rw [F.ab] at hb
  rw [F.ac] at hc
  have k : along a c y ≤ along a b y := by linarith only [hb,hc,sq_cap h]
  have hd := coord_dot a z b y
  rw [along_commute a z b] at hd
  linarith only [hd,F.proj_both y,mul_le_mul_of_nonneg_left k (sq_nonneg (dist a z))]

lemma same_ray (hay : dist a y = s) (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hax : dist a x = s) (hzx : dist z x = t) (k : dist b x ≤ dist c x) : y = x := by
  have hy := along_eq a z y
  have hx := along_eq a z x
  rw [hay,hzy] at hy
  rw [hax,hzx] at hx
  have he : along a z y = along a z x := by linarith only [hy,hx]
  have h₁ := coords a z y
  have h₂ := coords a z x
  rw [hay,he] at h₁
  rw [hax] at h₂
  apply coord_inj F.az he
  apply mul_left_cancel₀ F.off_axis
  apply (sq_eq_sq₀ (F.near_product h) (F.near_product k)).mp
  rw [mul_pow,mul_pow]
  exact congrArg (fun m => turn a z b^2*m) (show turn a z y^2 = turn a z x^2 by linarith only [h₁,h₂])

lemma covers (G : Third X D s t) (hy : y ∈ X) (hzy : dist z y = t)
    (hv : v ∈ X) (hbv : dist b v = D) (hn : v ≠ a) (hvy : dist v y = D) :
    CoveredT X D s t z y := by
  have B := (G.pin_base F.xb hv hbv).flip
  have H := G.pin_base hv hy hvy
  exact ⟨v,b,G.fan_seat (single_last F.yz) B H F.zb hzy
    (fun ⟨_,K⟩ => hn (K.same_pivot F)),hvy⟩

lemma terminal (G : HighRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hk : ¬ CoveredT X D s t z y) : b ∈ tipsD X D := by
  refine mem_sdiff.mpr ⟨F.vb,fun hb => ?_⟩
  obtain ⟨v,hv,hn⟩ := exists_mem_ne (show 1 < (shell X b D).card from (mem_heavy.mp hb).2) a
  obtain ⟨hv,hbv⟩ := mem_shell.mp hv
  exact hk (F.covers G.toThird hy hzy hv hbv hn (F.adjacent G hy hay hzy h hv hbv hn))

end FixedCorner

structure Way (X : Finset Pt) (D s t : ℝ) (a b c z y : Pt) : Prop
    extends FixedCorner X D s a b c z where
  leaf : b ∈ tipsD X D
  hy : y ∈ X
  ay : dist a y = s
  zy : dist z y = t
  near : dist b y ≤ dist c y
  debt : ¬ CoveredT X D s t z y

lemma Way.dir (H : Way X D s t a b c z y) : (a,b) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨H.hub,H.visible_b⟩,H.leaf⟩

lemma Way.equal (H : Way X D s t a b c z y) (K : Way X D s t a b d w x) : z = w ∧ y = x := by
  obtain rfl := H.unique K.toFixedCorner
  obtain rfl := H.same_other K.toFixedCorner
  exact ⟨rfl,H.same_ray H.ay H.zy H.near K.ay K.zy K.near⟩
end

section
def debts (X A : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (shell A z t).filter fun y => ¬ CoveredT X D s t z y

def wayDirs (X A : Finset Pt) (D s t : ℝ) :=
  (terminalDirs X D).filter fun o => ∃ c z y, Way X D s t o.1 o.2 c z y ∧ y ∈ A

def middleTargets (X : Finset Pt) (D s t : ℝ) :=
  (hubs X D ×ˢ X).filter fun o => o.2 ∈ middleHits X D s t o.1

lemma mem_middleTargets :
    o ∈ middleTargets X D s t ↔ o.1 ∈ hubs X D ∧ o.2 ∈ middleHits X D s t o.1 := by
  rw [middleTargets,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_middleD.mp (mem_filter.mp h.2).1).1⟩,h.2⟩⟩

lemma middleTargets_card (X : Finset Pt) (D s t : ℝ) :
    (middleTargets X D s t).card = middleTotal X D s t := by
  rw [middleTargets,card_filter,sum_product,middleTotal]
  refine sum_congr rfl fun a _ => ?_
  change (∑ x ∈ X, if x ∈ middleHits X D s t a then 1 else 0) = _
  rw [← card_filter]
  have h : X.filter (fun x => x ∈ middleHits X D s t a) = middleHits X D s t a := by
    ext x
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => (mem_middleD.mp (mem_filter.mp h).1).1
  rw [h]

def DebtUse (X : Finset Pt) (D s t : ℝ) (o m : Pt × Pt) :=
  (o.2 = m.2 ∧ o.2 ∈ middleD X D m.1 ∧ ∃ b c, FixedCorner X D s m.1 b c o.1) ∨
    (∃ c, Way X D s t m.1 m.2 c o.1 o.2)

lemma DebtUse.unique {p m : Pt × Pt} (F : DebtUse X D s t o m) (H : DebtUse X D s t p m) : o = p := by
  rcases F with ⟨h,k,_,_,F⟩|⟨_,F⟩ <;> rcases H with ⟨h',k',_,_,H⟩|⟨_,H⟩
  · exact Prod.ext (F.unique H) (h.trans h'.symm)
  · exact ((mem_middleD.mp k).2.2 (h.symm ▸ H.visible_b)).elim
  · exact ((mem_middleD.mp k').2.2 (h'.symm ▸ F.visible_b)).elim
  exact Prod.ext (F.equal H).1 (F.equal H).2

lemma HighField.debt_use (G : HighField X D s t) (hA : A ⊆ X)
    (hz : z ∈ fixedY X D s) (hy : y ∈ debts X A D s t z) :
    ∃ m ∈ middleTargets X D s t ∪ wayDirs X A D s t, DebtUse X D s t (z,y) m := by
  obtain ⟨_,a,b,c,F⟩ := mem_filter.mp hz
  obtain ⟨hy,hk⟩ := mem_filter.mp hy
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  by_cases h : dist a y = D
  · have hn : y ∉ visible X a D := fun hv => G.lt.ne (hzy.symm.trans (F.end_s hv))
    have hm := mem_middleD.mpr ⟨hA hy,h,hn⟩
    have H : y ∈ middleHits X D s t a := mem_filter.mpr ⟨hm,b,c,z,F,hzy⟩
    exact ⟨(a,y),mem_union_left _ (mem_middleTargets.mpr ⟨F.hub,H⟩),.inl ⟨rfl,hm,b,c,F⟩⟩
  have hay := F.level G (hA hy) hzy h
  rcases le_total (dist b y) (dist c y) with h|h
  · have W : Way X D s t a b c z y := ⟨F,F.terminal G.toHighRay (hA hy) hay hzy h hk,
      hA hy,hay,hzy,h,hk⟩
    exact ⟨(a,b),mem_union_right _ (mem_filter.mpr ⟨W.dir,c,z,y,W,hy⟩),.inr ⟨c,W⟩⟩
  have W : Way X D s t a c b z y := ⟨F.swap,F.swap.terminal G.toHighRay (hA hy) hay hzy h hk,
    hA hy,hay,hzy,h,hk⟩
  exact ⟨(a,c),mem_union_right _ (mem_filter.mpr ⟨W.dir,b,z,y,W,hy⟩),.inr ⟨b,W⟩⟩

lemma HighField.debt_total (G : HighField X D s t) (hA : A ⊆ X) :
    (∑ z ∈ fixedY X D s, (debts X A D s t z).card) ≤ middleTotal X D s t + (wayDirs X A D s t).card := by
  let S := (fixedY X D s ×ˢ A).filter fun o => o.2 ∈ debts X A D s t o.1
  have hh : S.card = ∑ z ∈ fixedY X D s, (debts X A D s t z).card := by
    simp only [S,card_filter,sum_product]
    refine sum_congr rfl fun z _ => ?_
    change (∑ y ∈ A, if y ∈ debts X A D s t z then 1 else 0) = _
    rw [← card_filter]
    have h : A.filter (fun y => y ∈ debts X A D s t z) = debts X A D s t z := by
      ext y
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => shell_sub (mem_filter.mp h).1
    rw [h]
  rw [← hh,← middleTargets_card]
  apply le_trans _ (card_union_le _ _)
  apply relation_bound (DebtUse X D s t)
  · rintro ⟨z,y⟩ h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact G.debt_use hA (mem_product.mp h).1 h'
  exact fun _ _ _ _ _ _ F K => F.unique K
end

section
lemma debts_split (X : Finset Pt) (D s t : ℝ) (z : Pt) :
    (unmet X D s t z).card + (shell (lastLayer X D s) z t).card ≤ (debts X X D s t z).card := by
  have hd : Disjoint (unmet X D s t z) (shell (lastLayer X D s) z t) :=
    disjoint_left.mpr fun _ h k => outer_disjoint_last (shell_sub (mem_filter.mp h).1) (shell_sub k)
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro y hy
  rcases mem_union.mp hy with h|h
  · obtain ⟨h,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_shell.mpr ⟨outer_X (shell_sub h),(mem_shell.mp h).2⟩,k⟩
  obtain ⟨h,k⟩ := mem_shell.mp h
  refine mem_filter.mpr ⟨mem_shell.mpr ⟨last_X h,k⟩,?_⟩
  rintro ⟨u,_,F,hu⟩
  exact outer_disjoint_last (pin_outer (mem_pin' F.xu (last_X h) hu)) h

namespace HighField
variable (G : HighField X D s t)
include G

lemma fixed_pay (hz : z ∈ fixedY X D s) (e : ℝ) :
    carry X D s t e z ≤ seatSum X D s t z +
      ((debts X X D s t z).card + (debts X (outer X D s) D s t z).card) := by
  have h := fixedY_sub hz
  have hy := heavy_sub h
  have hh := G.seat_cover h
  have := G.last_outer (single_last hy)
  have := debts_split X D s t z
  change _ ≤ _ + (_ + (unmet X D s t z).card)
  rw [carry,single_charge hy,nodes,tDegree]
  omega

lemma carry_total (he : e^2=1) :
    totalCarry X D s t e ≤ (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
      (2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) := by
  let f := fun z => (debts X X D s t z).card + (debts X (outer X D s) D s t z).card
  have h (z : Pt) (hz : z ∈ singleEnd X D s) :
      carry X D s t e z ≤ seatSum X D s t z + if z ∈ fixedY X D s then f z else 0 := by
    split
    · next h => exact G.fixed_pay h e
    next h => rw [add_zero];exact G.unfixed_pay hz he h
  have h₁ : (singleEnd X D s).filter (fun z => z ∈ fixedY X D s) = fixedY X D s := by
    ext z
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => heavy_sub (fixedY_sub h)
  rw [G.total_eq he]
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib,← sum_filter,h₁]
  unfold f
  rw [sum_add_distrib]
  have := G.debt_total (Subset.refl X)
  have := G.debt_total (show outer X D s ⊆ X from outer_X)
  omega

lemma raw_budget (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t + 2*(terminalDirs X D).card ≤
      4*X.card + 2*(claims X D s t).card + 2*(occupied X D s t).card +
        (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card := by
  have := G.reserve he
  have := G.carry_total he
  have := G.seat_and_arm he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  omega

end HighField

def clashes (X A : Finset Pt) (D s t : ℝ) := occupied X D s t ∩ wayDirs X A D s t

lemma clash_bound (X A : Finset Pt) (D s t : ℝ) :
    (occupied X D s t).card + (wayDirs X A D s t).card ≤
      (terminalDirs X D).card + (clashes X A D s t).card := by
  rw [clashes,← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) (le_refl _)

lemma HighField.budget (G : HighField X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t ≤
      4*X.card + 2*(claims X D s t).card +
        (clashes X X D s t).card + (clashes X (outer X D s) D s t).card := by
  have := G.raw_budget he
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  omega
end

section
lemma wayDirs_sub : wayDirs X A D s t ⊆ terminalDirs X D := filter_subset _ _

lemma clashes_sub : clashes X A D s t ⊆ terminalDirs X D :=
  fun _ h => wayDirs_sub (mem_inter.mp h).2

lemma clash_le (hA : A ⊆ X) : clashes X A D s t ⊆ clashes X X D s t := by
  intro o h
  obtain ⟨ho,h⟩ := mem_inter.mp h
  obtain ⟨ht,c,z,y,F,hy⟩ := mem_filter.mp h
  exact mem_inter.mpr ⟨ho,mem_filter.mpr ⟨ht,c,z,y,F,hA hy⟩⟩

lemma HighField.loss_limit (G : HighField X D s t) :
    2 + 2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t ≤
      (claims X D s t).card + (clashes X X D s t).card := by
  have := G.budget (show (1:ℝ)^2=1 by norm_num)
  have := G.many
  have := G.many_t
  have := card_le_card (clash_le (D:=D) (s:=s) (t:=t) (show outer X D s ⊆ X from outer_X))
  omega

lemma HighField.claim_pair (G : HighField X D s t) (ha : a ∈ claims X D s t) :
    ∃ u v, FanEnds X D s a u v ∧ FrontSeat X D s t u a ∧ FrontSeat X D s t v a ∧
      u ∈ hubs X D ∧ v ∈ hubs X D := by
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp h
  obtain ⟨hu,F⟩ := mem_filter.mp hu
  obtain ⟨hv,K⟩ := mem_filter.mp hv
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hv,hav⟩ := mem_shell.mp hv
  exact ⟨u,v,G.fan_hubs hu hv (hubs_X ha) hau hav hn,F,K,hu,hv⟩

lemma FanEnds.forward (L : FanEnds X D s a u v) (G : HighField X D s t)
    (h : FrontSeat X D s t v a) :
    ∃ b z, FixedCorner X D s u a b z ∧ FanSeat X D s t v a z := by
  obtain ⟨z,hz,F⟩ := h
  obtain ⟨w,b,K,hn⟩ := F.opposite G L.vu hz
  have hw : w ∈ visible X a D := G.hub_visible K.hub ((dist_comm _ _).trans K.ab)
  obtain rfl := (L.cases hw).resolve_right hn.symm
  exact ⟨b,z,K,F⟩

lemma FixedCorner.forward (F : FixedCorner X D s u a b z) (G : HighField X D s t)
    (K : FanSeat X D s t v a z) (hn : u ≠ v) (hx : x ∈ X) (hvx : dist v x = D)
    (hzx : dist z x = t) : dist u x = s := by
  apply F.level G hx hzx
  intro hux
  refine G.no_four F.xa K.xu F.xb hx hn ?_ F.ab hux K.ua hvx
  exact fun h => G.lt.ne (hzx.symm.trans (h ▸ F.zb))

lemma FixedCorner.clear (F : FixedCorner X D s u a b z) (G : HighField X D s t)
    (K : FanSeat X D s t v a z) (hn : u ≠ v) : middleD X D u = ∅ := by
  obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
  exact F.clear_ray G.toHighRay hx (F.forward G K hn hx hvx hzx) hzx

lemma FanEnds.clear (L : FanEnds X D s a u v) (H : FanEdge X D s a v u x) :
    middleD X D a = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨hy,hay,hn⟩ := mem_middleD.mp hy
  have hu : u ≠ y := fun e => hn (e ▸ L.ha)
  have hv : v ≠ y := fun e => hn (e ▸ L.hc)
  obtain ⟨e,he,h⟩ := dir_of_ne (L.held.general L.V.left L.V.right L.U.right L.V.ne L.U.ne L.ne.symm)
  have K := (L.rev.orient h he).2
  exact (K.last (L.pin_base L.xu hy hay) hu.symm).skew (H.first L.toTop he h hy hay hv.symm hu)

lemma HighField.chosen (G : HighField X D s t) :
    ∃ a b c z y, FixedCorner X D s a b c z ∧ y ∈ X ∧ dist a y = s ∧ dist z y = t := by
  rcases (Nat.add_pos_iff_pos_or_pos.mp (show 0 < (claims X D s t).card +
    (clashes X X D s t).card by have := G.loss_limit;omega)) with h|h
  · obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨u,v,L,_,hv,_,_⟩ := G.claim_pair ha
    obtain ⟨b,z,F,K⟩ := L.forward G hv
    obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
    exact ⟨u,a,b,z,x,F,hx,F.forward G K L.ne hx hvx hzx,hzx⟩
  obtain ⟨o,ho⟩ := card_pos.mp h
  obtain ⟨_,c,z,y,H,_⟩ := mem_filter.mp (mem_inter.mp ho).2
  exact ⟨o.1,o.2,c,z,y,H.toFixedCorner,H.hy,H.ay,H.zy⟩

lemma HighField.has_fixed (G : HighField X D s t) : (fixedHubs X D s).Nonempty := by
  obtain ⟨a,_,_,_,_,F,_⟩ := G.chosen
  exact ⟨a,F.marked⟩

lemma HighThird.no_fixed (G : HighThird X D s t) (h : 3 ≤ components X D)
    (h' : fixedHubs X D s = ∅) : False := (G.field h).has_fixed.ne_empty h'
end

section
lemma FixedCorner.radial (F : FixedCorner X D s a b c z) : D-s < dist a z := by
  have h₁ := dist_triangle a z b
  rw [F.ab,F.zb] at h₁
  by_contra! h
  have he : dist a z = D-s := by linarith only [h,h₁]
  have k := F.axial
  have he' := F.proj_b
  rw [he] at k he'
  linarith only [he',k]

namespace HighField
variable (G : HighField X D s t)
include G

lemma reserve_scale : D*(D-s) < s^2-t^2 := by
  obtain ⟨_,_,_,_,_,F,hy,h,h'⟩ := G.chosen
  exact (mul_lt_mul_of_pos_left F.radial G.pos).trans (F.bound_ray G.toHighRay hy h h')

lemma half_gap : D^2-s^2 < 2*(s^2-t^2) := by
  linarith only [G.reserve_scale,sq_pos_of_pos (sub_pos.mpr G.gap)]

lemma wide_gap : 3*(D-s) < 2*(D-t) := by
  have h₁ := mul_lt_mul_of_pos_right G.gap (sub_pos.mpr G.lt)
  have h₂ := mul_lt_mul_of_pos_right (G.lt.trans G.gap) (sub_pos.mpr G.lt)
  apply lt_of_mul_lt_mul_left _ G.pos.le
  linarith only [G.reserve_scale,h₁,h₂]

lemma fixed_empty (F : FixedCorner X D s a b c z) : middleD X D a = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := F.cap_middle G.toThird hx
  have k := dist_triangle a z x
  rw [(mem_middleD.mp hx).2.1] at k
  linarith only [h,k,G.wide_gap,F.thin.slim G.high]

lemma no_extra (F : FixedCorner X D s a b c z) (hx : x ∈ X) (hax : dist a x = D) :
    x = b ∨ x = c := by
  by_contra! h
  exact (notMem_empty x) (G.fixed_empty F ▸ F.ends.middle hx hax h.1 h.2)

lemma has_thin (M : Minimal X l) : Thin D s l := by
  obtain ⟨_,_,_,_,_,F,_⟩ := G.chosen
  exact F.thin.smaller M.pos (M.le F.xa F.xz F.az)

lemma thin_gap (M : Minimal X l) : l < D-t := by
  linarith only [G.wide_gap,(G.has_thin M).slim G.high]

lemma lower : 0.866*D ≤ s := by
  exact (sq_le_sq₀ (mul_nonneg (by norm_num) G.pos.le) G.positive.le).mp
    (by linarith only [G.major,sq_nonneg D])

lemma few_extras : middleTotal X D s t = 0 := by
  refine sum_eq_zero fun a _ => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro x hx
  obtain ⟨hm,_,_,_,F,_⟩ := mem_filter.mp hx
  exact (notMem_empty x) (G.fixed_empty F ▸ hm)

end HighField

structure HighSmall (X : Finset Pt) (D s t l : ℝ) : Prop extends HighField X D s t where
  M : Minimal X l

namespace HighSmall
variable (G : HighSmall X D s t l)
include G

lemma L : Thin D s l := G.has_thin G.M
lemma smallGap : SmallGap X D s l := ⟨G.toTop,G.M,G.L.small⟩
lemma third_gap : t+l < D := by linarith only [G.thin_gap G.M]
lemma short : 2*l < s := by linarith only [G.lower,G.L.fraction,G.pos]
lemma width : l < 0.157*D := by linarith only [G.lower,G.L.fraction,G.pos]
lemma lower_t : 0.732*D ≤ t := by linarith only [G.lower,G.height]
lemma lengths : l < t := by linarith only [G.width,G.lower_t,G.pos]

lemma forced (hb : b ∈ X) (hw : w ∈ rest X D) (hab : dist a b = D)
    (haw : dist a w = l) : dist w b = s :=
  G.next (rest_sub hw) hb (G.rest_limit hw hb)
    (by linarith only [G.third_gap,hab,haw,dist_triangle a w b])

lemma shortest_corner (L : FanEnds X D s a b c) (hw : w ∈ rest X D)
    (haw : dist a w = l) : FixedCorner X D s a b c w :=
  ⟨G.toTop,L.xu,L.xa,L.xc,L.ne,L.ua,L.uc,hw,
    G.forced L.xa hw L.ua haw,G.forced L.xc hw L.uc haw⟩

end HighSmall
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
def around (C : Finset Pt) (e : ℝ) (a : Pt) := Classical.epsilon (Step C e a)

def facing (C : Finset Pt) (e : ℝ) (a : Pt) := Classical.epsilon (Tip C e a)

def cornerAngle (C : Finset Pt) (a : Pt) := bend a (around C 1 a) (around C (-1) a)

def endpointAngle (C : Finset Pt) (e : ℝ) (a : Pt) :=
  bend a (around C e a) (facing C e a)

def fanAngle (C : Finset Pt) (a : Pt) := bend a (facing C (-1) a) (facing C 1 a)

def separationAngle (C : Finset Pt) (a : Pt) :=
  π - endpointAngle C 1 a - endpointAngle C (-1) (around C 1 a)

lemma around_eq (L : Step C e a b) : around C e a = b :=
  Step.unique (Classical.epsilon_spec (show ∃ c, Step C e a c from ⟨b,L⟩)) L

lemma facing_eq (L : Tip C e a b) : facing C e a = b :=
  Tip.unique (Classical.epsilon_spec (show ∃ c, Tip C e a c from ⟨b,L⟩)) L

lemma Paired.step_around (P : Paired C) (he : e^2=1) (ha : a ∈ C) : Step C e a (around C e a) :=
  Classical.epsilon_spec (P.advance he ha)

lemma Paired.tip_facing (P : Paired C) (he : e^2=1) (ha : a ∈ C) : Tip C e a (facing C e a) :=
  Classical.epsilon_spec (P.tip he ha)

lemma Walk.cyclic_step {p : ℕ → Pt} (W : Walk C p) (i : ℕ) :
    Step C 1 (p i) (p (i+1)) := by
  obtain ⟨b,L⟩ := W.held.succ_step (by norm_num : (1:ℝ)^2=1) W.size (W.mem i)
  have he := W.held.step_injective (W.mem i) L.right (W.mem (i+1)) L.ne (W.inc i).1
    ((L.one rfl).trans (W.inc i).2.symm)
  exact he ▸ L

lemma Held.corner_sum (H : Held C) (hn : 2 ≤ C.card) :
    ∑ a ∈ C, cornerAngle C a = ((C.card:ℝ)-2)*π := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨p,W,_⟩ := H.walk hn hx
  rw [W.sum_function,← W.polygon_sum,row]
  apply sum_congr rfl
  intro i _
  have h := W.cyclic_step (i+(C.card-1))
  rw [show i+(C.card-1)+1=i+C.card by omega,W.period] at h
  rw [cornerAngle,around_eq (W.cyclic_step i),around_eq h.rev]
  rfl

namespace Paired
variable (P : Paired C)
include P

lemma around_sum (he : e^2=1) (f : Pt → ℝ) : (∑ a ∈ C, f (around C e a)) = ∑ a ∈ C, f a := by
  apply sum_bij (fun a _ => around C e a)
  · exact fun a ha => (P.step_around he ha).right
  · intro a ha b hb h
    have L := (P.step_around he ha).rev
    rw [h] at L
    exact L.unique (P.step_around he hb).rev
  · intro b hb
    obtain ⟨a,L⟩ := P.advance (sign_neg he) hb
    have K := L.rev
    rw [neg_neg] at K
    exact ⟨a,L.right,around_eq K⟩
  exact fun a _ => rfl

lemma split_corner (ha : a ∈ C) :
    endpointAngle C 1 a + endpointAngle C (-1) a = cornerAngle C a + fanAngle C a := by
  have L := P.step_around (by norm_num : (1:ℝ)^2=1) ha
  have K := P.step_around (by norm_num : (-1:ℝ)^2=1) ha
  have B := P.tip_facing L.sign ha
  have A := P.tip_facing K.sign ha
  have h := P.skip_base L A.toBase
  have h' := spin_neg.mp (P.skip_base K A.toBase)
  have h'' := P.held.spin ha L.right A.right K.right h h'
  have h₁ := bend_add_signed L.sign h h' h''
  have h₂ : bend a (around C 1 a) (facing C (-1) a) + fanAngle C a = endpointAngle C 1 a := by
    unfold fanAngle endpointAngle
    by_cases hn : facing C (-1) a = facing C 1 a
    · rw [hn,bend_self B.ne,add_zero]
    exact bend_add_signed L.sign h (B.last A.toBase hn) (P.skip_base L B.toBase)
  unfold cornerAngle
  rw [show endpointAngle C (-1) a = bend a (facing C (-1) a) (around C (-1) a) from bend_rev _ _ _]
  linarith only [h₁,h₂]

lemma sum_angle : (∑ a ∈ C, separationAngle C a) + ∑ a ∈ C, fanAngle C a = 2*π := by
  have h := sum_congr rfl (fun a ha => P.split_corner (a:=a) ha)
  rw [sum_add_distrib,sum_add_distrib,P.held.corner_sum P.size] at h
  unfold separationAngle
  rw [sum_sub_distrib,sum_sub_distrib,P.around_sum (by norm_num : (1:ℝ)^2=1),sum_const,nsmul_eq_mul]
  linarith only [h]

end Paired
end

section
def stageAngle (C : Finset Pt) (o : Pt × Pt) :=
  bend o.1 (facing C (-1) o.1) o.2

def moveTip (C : Finset Pt) (e : ℝ) (o : Pt × Pt) := (o.1,around C e o.2)

namespace Paired
variable (P : Paired C)
include P

lemma tips_sum (he : e^2=1) (f : Pt × Pt → ℝ) :
    (∑ o ∈ Erdos132.First.tips C e, f o) = ∑ a ∈ C, f (a,facing C e a) := by
  apply sum_bij (fun o _ => o.1)
  · exact fun _ h => (mem_tips.mp h).left
  · exact fun _ h _ k l => tips_inj h k l
  · exact fun a ha => ⟨(a,facing C e a),mem_tips.mpr (P.tip_facing he ha),rfl⟩
  intro o ho
  rw [facing_eq (mem_tips.mp ho),Prod.mk.eta]

lemma move_tip (he : e^2=1) (ho : o ∈ extensions C e) :
    moveTip C e o ∈ extensions C (-e) := by
  obtain ⟨B,h⟩ := mem_extensions.mp ho
  have L := P.step_around he B.right
  have K := B.after P L h
  exact mem_extensions.mpr ⟨K,(P.share_unique L.rev K.flip).mp B.flip⟩

lemma undo_tip (he : e^2=1) (ho : o ∈ extensions C e) :
    moveTip C (-e) (moveTip C e o) = o := by
  have L := P.step_around he (mem_extensions.mp ho).1.right
  simp only [moveTip,around_eq L.rev,Prod.mk.eta]

lemma extensions_sum (he : e^2=1) (f : Pt × Pt → ℝ) :
    (∑ o ∈ extensions C e, f (moveTip C e o)) = ∑ o ∈ extensions C (-e), f o := by
  apply sum_bij (fun o _ => moveTip C e o)
  · exact fun _ h => P.move_tip he h
  · intro a ha b hb h
    have h' := congrArg (moveTip C (-e)) h
    rwa [P.undo_tip he ha,P.undo_tip he hb] at h'
  · intro o ho
    exact ⟨moveTip C (-e) o,by simpa only [neg_neg] using P.move_tip (sign_neg he) ho,
      by simpa only [neg_neg] using P.undo_tip (sign_neg he) ho⟩
  exact fun _ _ => rfl

lemma stage_jump (ho : o ∈ extensions C 1) :
    separationAngle C o.2 = stageAngle C (moveTip C 1 o) - stageAngle C o := by
  obtain ⟨B,h⟩ := mem_extensions.mp ho
  have L := P.step_around (by norm_num : (1:ℝ)^2=1) B.right
  have K := B.after P L h
  have A := Base.common_tip L B.flip K.flip
  have H := Base.common_tip L.rev K.flip B.flip
  have J := P.tip_facing H.sign B.left
  have k : stageAngle C o + bend o.1 o.2 (around C 1 o.2) = stageAngle C (moveTip C 1 o) := by
    unfold stageAngle moveTip
    by_cases hn : facing C (-1) o.1 = o.2
    · rw [hn,bend_self B.ne,zero_add]
    have h₁ := spin_neg.mp (J.last B (Ne.symm hn))
    have h₂ := (P.skip_base L B.flip).rot.rot
    exact bend_add_signed L.sign h₁ h₂ (P.held.spin B.left J.right B.right K.right h₁ h₂)
  have hh := bend_triangle L.ne o.1
  rw [bend_rev _ o.1 o.2] at hh
  rw [separationAngle,endpointAngle,endpointAngle,facing_eq A,facing_eq H,around_eq L.rev]
  linarith only [k,hh]

lemma stage_sum :
    (∑ o ∈ extensions C 1, separationAngle C o.2) = ∑ a ∈ C, fanAngle C a := by
  rw [sum_congr rfl (fun _ h => P.stage_jump h),sum_sub_distrib,
    P.extensions_sum (by norm_num : (1:ℝ)^2=1)]
  have hf (e : ℝ) : Erdos132.First.tips C e ⊆ bases C :=
    fun _ h => mem_bases.mpr (mem_tips.mp h).toBase
  have h₁ := sum_sdiff (hf 1) (f:=stageAngle C)
  have h₂ := sum_sdiff (hf (-1)) (f:=stageAngle C)
  rw [P.tips_sum (by norm_num : (1:ℝ)^2=1)] at h₁
  rw [P.tips_sum (by norm_num : (-1:ℝ)^2=1),sum_eq_zero (fun a ha => show stageAngle C (a,facing C (-1) a) = 0 from
    bend_self (P.tip_facing (by norm_num : (-1:ℝ)^2=1) ha).ne)] at h₂
  change (∑ o ∈ extensions C 1, stageAngle C o) + (∑ a ∈ C, fanAngle C a) = _ at h₁
  unfold extensions at *
  linarith only [h₁,h₂]

lemma full_turn : (∑ a ∈ C, fanAngle C a)*2 + (∑ o ∈ seams C 1, separationAngle C o.1) = 2*π := by
  have hs : seams C 1 ⊆ Erdos132.First.tips C 1 :=
    fun _ h => mem_tips.mpr (mem_seams.mp h).toTip
  have he : Erdos132.First.tips C 1 \ seams C 1 = (extensions C 1).image Prod.swap := by
    ext o
    rw [mem_sdiff,mem_tips,mem_seams,mem_swap_image,mem_extensions]
    exact ⟨fun ⟨F,h⟩ => ⟨F.toBase.flip,fun H => h ⟨F,H⟩⟩,
      fun ⟨B,h⟩ => ⟨(B.peer_tips (by norm_num)).resolve_left h,fun H => h H.opp⟩⟩
  have h := sum_sdiff hs (f:=fun o => separationAngle C o.1)
  rw [he,sum_image (Prod.swap_injective.injOn),P.tips_sum (by norm_num : (1:ℝ)^2=1)] at h
  change (∑ o ∈ extensions C 1, separationAngle C o.2) +
    (∑ o ∈ seams C 1, separationAngle C o.1) = ∑ a ∈ C, separationAngle C a at h
  rw [P.stage_sum] at h
  linarith only [P.sum_angle,h]

end Paired
end

section
namespace Jump
variable (J : Jump C 1 a p b q)
include J

lemma gap_formula : separationAngle C a = π - bend a p b - bend p a q := by
  rw [separationAngle,endpointAngle,endpointAngle,around_eq J.edge,around_eq J.edge.rev,
    facing_eq J.start,facing_eq J.finish]

lemma gap_turn : separationAngle C a = bend a b q + bend q a p := by
  rw [J.gap_formula]
  have h := bend_add_signed J.edge.sign J.front J.across J.back
  have k := bend_triangle J.edge.ne q
  rw [bend_rev p q a] at k
  linarith only [h,k]

lemma gap_positive : 0 ≤ separationAngle C a := by
  rw [J.gap_turn]
  exact add_nonneg (bend_pos0 _ _ _) (bend_pos0 _ _ _)

lemma gap_cos (hab : dist a b = D) (hpq : dist p q = D) :
    cos (separationAngle C a)*D^2 = along a b q - along a p b := by
  have h₁ := bend_cos a p b
  have h₂ := bend_cos p a q
  have h₃ := bend_sin (le_of_lt (show 0 < turn a p b by simpa [Spin] using J.front))
  have h₄ := bend_sin (le_of_lt (show 0 < turn p q a by
    rw [← turn_cycle];simpa [Spin] using J.back))
  rw [hab] at h₁ h₃
  rw [dist_comm p a,hpq] at h₂
  rw [bend_rev p q a,turn_cycle p q a,turn_cycle q a p,hpq,dist_comm p a] at h₄
  have h₅ : along p a q = dist a p^2 - along a p q := by
    have h := along_eq p a q
    rw [dist_comm p a] at h
    linarith only [h,along_eq a p q]
  rw [h₅] at h₂
  rw [J.gap_formula,sub_sub,cos_pi_sub,cos_add]
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr J.edge.ne)).ne'
  linarith only [coord_dot a p b q,congrArg₂ (· * ·) h₁ h₂,congrArg₂ (· * ·) h₃ h₄]

lemma gap_lower (hs : s ≤ D) (hab : dist a b = D) (hpq : dist p q = D)
    (haq : dist a q ≤ s) (hpb : dist p b ≤ s) :
    2*√(D^2-s^2) ≤ D*separationAngle C a := by
  have h₁ := along_eq a b q
  have h₂ := along_eq a p b
  rw [hab] at h₁ h₂
  have h := four_le a b p q
  rw [hab,hpq,dist_comm b p] at h
  have h₅ : (cos (separationAngle C a)+1)*D^2 ≤ 2*s^2 := by
    linarith only [J.gap_cos hab hpq,h₁,h₂,sq_cap haq,sq_cap hpb,h]
  have hs₀ := dist_nonneg.trans haq
  have hd := hs₀.trans hs
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hd J.gap_positive)).mp
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ hs₀ hd).mpr hs))]
  linarith only [h₅,mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=separationAngle C a))
    (sq_nonneg D)]

end Jump

def widthD (X : Finset Pt) (D : ℝ) (a : Pt) := D*fanAngle (active X D) a

lemma widthD_nonneg (a : Pt) (hp : 0 < D) : 0 ≤ widthD X D a :=
  mul_nonneg hp.le (bend_pos0 _ _ _)

namespace Top
variable (T : Top X D s)
include T

lemma seam_width (S : Seam (active X D) 1 a b) :
    2*√(D^2-s^2) ≤ D * separationAngle (active X D) a := by
  obtain ⟨p,L⟩ := T.pins_paired.advance S.sign S.left
  obtain ⟨q,J⟩ := S.next_jump T.pins_paired L
  refine J.gap_lower T.gap.le (T.base_pin S.toBase) (T.base_pin J.finish.toBase) ?_ ?_
  · exact T.cap _ (active_sub S.left) _ (active_sub J.finish.right)
      (fun h => J.swap.not_bp (T.pin_base (active_sub S.left) (active_sub J.finish.right) h))
  exact T.cap _ (active_sub J.finish.left) _ (active_sub S.right)
      (fun h => J.not_bp (T.pin_base (active_sub J.finish.left) (active_sub S.right) h).flip)

lemma span :
    (∑ a ∈ hubs X D, widthD X D a) + 2*components X D * √(D^2-s^2) ≤ π*D := by
  have h := sum_le_sum (s:=seams (active X D) 1) (fun _ ho => T.seam_width (mem_seams.mp ho))
  rw [sum_const,nsmul_eq_mul,T.component_count (by norm_num : (1:ℝ)^2=1),← mul_sum] at h
  push_cast at h
  have k := sum_le_sum_of_subset_of_nonneg (show hubs X D ⊆ active X D from hubs_pin)
    (f:=widthD X D) (fun a _ _ => widthD_nonneg a T.pos)
  unfold widthD at *
  rw [← mul_sum,← mul_sum] at k
  rw [← mul_sum]
  linarith only [h,k,congrArg (fun r => D*r) T.pins_paired.full_turn]

end Top
end

section
namespace FanEnds
variable (F : FanEnds X D s a b c)
include F

lemma angle : fanAngle (active X D) a = bend a b c := by
  obtain ⟨u,v,L,K,H⟩ := F.fan_ends F.vu (by norm_num : (1:ℝ)^2=1)
  rw [fanAngle,facing_eq L,facing_eq K]
  rcases F.cases H.ha with rfl|rfl
  · obtain rfl := (F.cases H.hc).resolve_left H.ne.symm
    rfl
  obtain rfl := (F.cases H.hc).resolve_right H.ne.symm
  exact bend_rev _ _ _

lemma chord : dist b c ≤ widthD X D a := by
  have hc := bend_cos a b c
  have he := along_eq a b c
  rw [F.ua,F.uc] at hc he
  apply (sq_le_sq₀ dist_nonneg (widthD_nonneg _ F.pos)).mp
  rw [widthD,F.angle]
  linarith only [hc,he,mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=bend a b c))
    (sq_nonneg D)]

lemma diagonal (H : FanEnds X D s b a d) : dist c d ≤ s := by
  refine F.cap _ F.xc _ H.xc ?_
  intro h
  exact F.no_four F.xu H.xc F.xa F.xc H.ne F.ne F.ua F.uc
    ((dist_comm _ _).trans H.uc) ((dist_comm _ _).trans h)

lemma benefit (H : FanEnds X D s b a d) : D^2-s^2 ≤ 2*dist b c*dist a d := by
  have h : 2*inner ℝ (c-b) (d-a) = dist a c^2 + dist b d^2 - dist c d^2 - dist a b^2 := by
    simp only [inner_pt,PiLp.sub_apply,dist_sq_pt]
    ring
  rw [F.uc,H.uc,F.ua] at h
  have h' := (le_abs_self _).trans (abs_real_inner_le_norm (c-b) (d-a))
  rw [← dist_eq_norm,← dist_eq_norm,dist_comm c b,dist_comm d a] at h'
  linarith only [h,h',sq_cap (F.diagonal H)]

end FanEnds

lemma sum_link_sides (C : Finset Pt) (D : ℝ) (f : Pt → ℝ) :
    ∑ o ∈ links C C D, (f o.1 + f o.2) =
      2 * ∑ a ∈ C, ((shell C a D).card:ℝ)*f a := by
  have h : (∑ o ∈ links C C D, f o.1) = ∑ a ∈ C, ((shell C a D).card:ℝ)*f a := by
    rw [links,sum_filter,sum_product]
    refine sum_congr rfl fun a ha => ?_
    change (∑ b ∈ C, if dist a b = D then f a else 0) = _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have k : (∑ o ∈ links C C D, f o.1) = ∑ o ∈ links C C D, f o.2 := by
    simp only [links,sum_filter,sum_product]
    rw [sum_comm]
    simp only [dist_comm]
  rw [sum_add_distrib,← k,h,two_mul]

namespace Top
variable (T : Top X D s)
include T

lemma width_pair (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    1.414*√(D^2-s^2) ≤ widthD X D a + widthD X D b := by
  obtain ⟨c,F⟩ := T.another_end ha (T.hub_visible hb hab)
  obtain ⟨d,H⟩ := T.another_end hb (T.hub_visible ha ((dist_comm _ _).trans hab))
  have h := F.benefit H
  have k := sub_nonneg.mpr ((sq_le_sq₀ T.positive.le T.pos.le).mpr T.gap.le)
  have hh : 1.414*√(D^2-s^2) ≤ dist b c + dist a d := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt k]
    linarith only [k,h,sq_nonneg (dist b c-dist a d)]
  exact hh.trans (add_le_add F.chord H.chord)

lemma width_sum : 0.707*(distMult (hubs X D) D : ℝ)*√(D^2-s^2) ≤
    ∑ a ∈ hubs X D, widthD X D a := by
  have h := sum_le_sum (s:=links (hubs X D) (hubs X D) D) fun o ho =>
    T.width_pair (mem_links.mp ho).1 (mem_links.mp ho).2.1 (mem_links.mp ho).2.2
  rw [sum_const,nsmul_eq_mul,links_twice _ T.pos,sum_link_sides] at h
  push_cast at h
  have k : (∑ a ∈ hubs X D, ((shell (hubs X D) a D).card:ℝ)*widthD X D a) ≤
      ∑ a ∈ hubs X D, 2*widthD X D a :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast T.hubs_two a) (widthD_nonneg _ T.pos)
  rw [← mul_sum] at k
  linarith only [h,k]

lemma diam_spread :
    (2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ))*√(D^2-s^2) ≤ π*D := by
  linarith only [T.width_sum,T.span]

end Top
end

section
def pairedMarks (X : Finset Pt) (D s e : ℝ) :=
  openCorners X D s e ∩ markedSteps (outer X D s) e s (active X D) (active X D)

lemma pairedMarks_sub : pairedMarks X D s e ⊆ openSteps X D s e :=
  fun _ h => openCorners_sub (mem_inter.mp h).1

lemma Jump.marked (J : Jump (outer X D s) e a p b q)
    (h : (a,p) ∈ pairedMarks X D s e) : dist b p = s := by
  obtain ⟨_,_,_,K,k⟩ := mem_filter.mp (mem_inter.mp h).2
  exact (J.unique K).1.symm ▸ k

lemma HighRay.one_paired (G : HighRay X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (J : Jump (outer X D s) e a p b q)
    (hm : (a,p) ∈ pairedMarks X D s e) (hn : (b,q) ∈ pairedMarks X D s e) : False := by
  obtain ⟨_,z,hz,Z⟩ := mem_filter.mp (mem_inter.mp hm).1
  obtain ⟨_,w,hw,W⟩ := mem_filter.mp (mem_inter.mp hn).1
  have K : SlotInner X D s t e z a p b q := ⟨G,single_last hz,Z,J⟩
  have P := K.paired (J.marked hm) ((dist_comm _ _).trans (J.swap.marked hn))
  have k := P.ratio Z.za Z.zb (G.rest_limit Z.hz W.ha) W.za W.zb (G.rest_limit W.hz Z.ha)
  linarith only [k,h,sq_cap (G.single_le hz W.hz)]

lemma HighRay.pair_limit (G : HighRay X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (e : ℝ) :
    2*(pairedMarks X D s e).card ≤ (openSteps X D s e).card := by
  have h' : (pairedMarks X D s e).card ≤ (openSteps X D s e \ pairedMarks X D s e).card := by
    apply relation_bound (fun m n => Jump (outer X D s) e m.1 m.2 n.1 n.2)
    · rintro ⟨a,p⟩ hm
      obtain ⟨ha,hp,b,q,J⟩ := mem_jumps.mp (pairedMarks_sub hm)
      exact ⟨(b,q),mem_sdiff.mpr ⟨J.swap.mem (G.pin_partner ha J.start.toBase)
        (G.pin_partner hp J.finish.toBase),G.one_paired h J hm⟩,J⟩
    intro m _ n _ o _ J K
    exact Prod.ext (J.swap.unique K.swap).1 (J.swap.unique K.swap).2
  have k : (openSteps X D s e \ pairedMarks X D s e).card + (pairedMarks X D s e).card =
      (openSteps X D s e).card := card_sdiff_add_card_eq_card pairedMarks_sub
  omega

lemma HighRay.pair_cost (G : HighRay X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (he : e^2=1) :
    2*(openCorners X D s e).card ≤ (openSteps X D s e).card + 2*missVV X D s e := by
  let M := markedSteps (outer X D s) e s (active X D) (active X D)
  have h₁ := card_union_add_card_inter (openCorners X D s e) M
  have h₂ := card_le_card (show openCorners X D s e ∪ M ⊆ openSteps X D s e from
    union_subset openCorners_sub markedSteps_sub)
  have h₃ := G.pair_limit h e
  have h₄ := G.vv_count he
  have h₅ : (crosses X D s e (active X D)).card ≤ M.card := G.cross_bound _ _
  unfold pairedMarks at h₃
  unfold M at *
  unfold missVV
  omega

lemma HighRay.few_unused (G : HighRay X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    (unused X D s).card + extrasD X D + 1 ≤ distMult (hubs X D) D + components X D := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := G.refined_s he
  have := G.pair_cost h he
  have := card_le_card (show fixedHubs X D s ⊆ hubs X D from fixed_sub)
  have := G.many
  have := G.hub_edges
  omega

lemma Top.unused_rough (G : Top X D s) :
    (unused X D s).card + extrasD X D + 1 ≤ distMult (hubs X D) D + 2*components X D := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := G.refined_s he
  have := card_le_card (show openCorners X D s 1 ⊆ openSteps X D s 1 from openCorners_sub)
  have := G.open_count he
  have := card_le_card (show fixedHubs X D s ⊆ hubs X D from fixed_sub)
  have := G.many
  have := G.hub_edges
  omega
end

section
lemma span_scaled {c : ℝ} (hD : 0 < D) (hs : 0.866*D ≤ s) (hg : s < D)
    (hc : 0 ≤ c) (h : c*√(D^2-s^2) ≤ π*D) :
    1.866*c^2*(D-s) ≤ 3.142^2*D := by
  have hp : 0 < s := by linarith only [hs,hD]
  have he : 0 ≤ D^2-s^2 := sub_nonneg.mpr ((sq_le_sq₀ hp.le hD.le).mpr hg.le)
  have hk : c^2*(D^2-s^2) ≤ 3.142^2*D^2 := by
    have hπ : π ≤ 3.142 := by linarith only [Real.pi_lt_d20]
    have h₂ := (sq_le_sq₀ (mul_nonneg hc (Real.sqrt_nonneg _)) (by positivity)).mpr
      (h.trans (mul_le_mul_of_nonneg_right hπ hD.le))
    rw [mul_pow,Real.sq_sqrt he,mul_pow] at h₂
    exact h₂
  apply le_of_mul_le_mul_left _ hD
  linarith only [hk,mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hg.le))]

lemma inside_span {m : ℝ} (hm : 0 ≤ m) (hg : s < D)
    (h : 1.866*(0.707*m+4.586)^2*(D-s) ≤ 3.142^2*D) :
    D + (m-1)*(7/6*(D-s)) < 1.732*(s-7/6*(D-s)) := by
  have k : 3.142^2*(1.732+(m-1+1.732)*(7/6)) < 0.732*1.866*(0.707*m+4.586)^2 := by
    linarith only [sq_nonneg (m-2),hm]
  linarith only [mul_lt_mul_of_pos_right k (sub_pos.mpr hg),h]

lemma inside_rough {m : ℕ} (hD : 0 < D) (hs : 0.866*D ≤ s) (hg : s < D)
    (h : 1.866*(0.707*(m:ℝ)+2.465)^2*(D-s) ≤ 3.142^2*D) :
    D + ((m:ℝ)-2)*(0.77*(D-s)) < 1.732*(s-0.77*(D-s)) := by
  by_cases hn : m ≤ 5
  · linarith only [hs,hD,mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ 5 by exact_mod_cast hn) (sub_nonneg.mpr hg.le)]
  have hm : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have k : 3.142^2*(1.732+((m:ℝ)-2+1.732)*0.77) <
      0.732*1.866*(0.707*(m:ℝ)+2.465)^2 := by
    linarith only [sq_nonneg ((m:ℝ)-6),hm]
  linarith only [mul_lt_mul_of_pos_right k (sub_pos.mpr hg),h]

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma high_span (hj : 3 ≤ components X D) (h : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    D + (((unused X D s).card:ℝ)-1)*(7/6*(D-s)) < 1.732*(s-7/6*(D-s)) := by
  have k : 0.707*((unused X D s).card:ℝ)+4.586 ≤
      2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by
    have h' : (unused X D s).card + 1 ≤ distMult (hubs X D) D + components X D := by
      have := G.few_unused h;omega
    have h₁ : ((unused X D s).card:ℝ) + 1 ≤ (distMult (hubs X D) D:ℝ) + components X D :=
      by exact_mod_cast h'
    have h₂ : (3:ℝ) ≤ components X D := by exact_mod_cast hj
    linarith only [h₁,h₂]
  exact inside_span (by positivity) G.gap (span_scaled G.pos (G.component_lower hj) G.gap (by positivity)
    ((mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg _)).trans G.diam_spread))

lemma rough_span (hj : 3 ≤ components X D) :
    D + (((unused X D s).card:ℝ)-2)*(0.77*(D-s)) < 1.732*(s-0.77*(D-s)) := by
  have k : 0.707*((unused X D s).card:ℝ)+2.465 ≤
      2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by
    have h' : (unused X D s).card + 1 ≤ distMult (hubs X D) D + 2*components X D := by
      have := G.unused_rough;omega
    have h₁ : ((unused X D s).card:ℝ) + 1 ≤ (distMult (hubs X D) D:ℝ) + 2*components X D :=
      by exact_mod_cast h'
    have h₂ : (3:ℝ) ≤ components X D := by exact_mod_cast hj
    linarith only [h₁,h₂]
  exact inside_rough G.pos (G.component_lower hj) G.gap
    (span_scaled G.pos (G.component_lower hj) G.gap (by positivity)
      ((mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg _)).trans G.diam_spread))

end HighRay
end

section
structure StrongField (X : Finset Pt) (D s t l : ℝ) : Prop extends HighSmall X D s t l where
  margin : Real.sqrt 3*t*l+l^2 < s^2-t^2

namespace StrongField
variable (N : StrongField X D s t l)
include N

lemma separation : t+0.866*l < s := by
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hl := N.M.pos
  have hp := N.tpos
  apply (sq_lt_sq₀ (by positivity) N.positive.le).mp
  linarith only [N.margin,mul_le_mul_of_nonneg_right ht (mul_pos hp hl).le,sq_nonneg l]

lemma length : 0.709*D < s-l ∧ l < 0.221*(s-l) := by
  have := N.lower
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

lemma strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2 := by
  have h : √3 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hp := N.M.pos
  by_cases he : s ≤ t+l
  · have hh := mul_le_mul_of_nonneg_left he (mul_nonneg (sqrt_nonneg 3) hp.le)
    linarith only [N.margin,hh,mul_lt_mul_of_pos_right h (sq_pos_of_pos hp)]
  have ht : 0 < s-l := by linarith only [N.tpos,not_le.mp he]
  linarith only [(sq_lt_sq₀ N.tpos.le ht.le).mpr (show t < s-l by linarith only [not_le.mp he]),
    mul_lt_mul_of_pos_right h (mul_pos N.positive hp)]

lemma rimGap : RimGap X D s t l := by
  refine ⟨N.toThird,N.M,N.strict_q,?_⟩
  have h : 1.732 ≤ √3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  linarith only [N.margin,mul_le_mul_of_nonneg_right h (mul_pos N.tpos N.M.pos).le,
    mul_le_mul_of_nonneg_right N.lower_t N.M.pos.le,mul_pos N.M.pos N.pos,sq_nonneg l]

lemma minor (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    l < 0.77*(D-s) ∧ s-0.77*(D-s) < t := by
  have hD := N.pos
  have hs := N.lower
  have hg := sub_pos.mpr N.gap
  have h₁ : 0 < s-0.67*(D-s) := by linarith only [hs,hD]
  have h₂ : s-0.67*(D-s) < t := by
    apply (sq_lt_sq₀ h₁.le N.tpos.le).mp
    linarith only [h,mul_le_mul_of_nonneg_right hs hg.le,mul_pos hD hg]
  refine ⟨?_,by linarith only [h₂,hg]⟩
  have k : 1.732 ≤ √3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  by_contra! h₃
  have h₄ : 0 ≤ 0.77*(D-s) := by positivity
  linarith only [h,N.margin,mul_le_mul_of_nonneg_right k (mul_pos N.tpos N.M.pos).le,
    mul_le_mul h₂.le h₃ h₄ N.tpos.le,(sq_le_sq₀ h₄ N.M.pos.le).mpr h₃,
    mul_le_mul_of_nonneg_right hs hg.le,mul_pos hD hg]

lemma mark_regime (h : D-s ≤ l) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  by_contra! k
  linarith only [N.gap,h,(N.minor k).1]

end StrongField
end

section
lemma gram_floor {r x y : ℝ} (hr : -(1/2:ℝ) < r) (hx : r ≤ x) (hy : r ≤ y)
    (h : x^2+r^2+y^2 = 1+2*r*x*y) : 1+r ≤ x+y := by
  by_cases k : 1 ≤ r
  · linarith only [hx,hy,k]
  have hp : 0 < x+y+(1+r)*(1-2*r) := by
    linarith only [hx,hy,mul_pos (sub_pos.mpr (lt_of_not_ge k)) (sub_pos.mpr hr)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,mul_nonneg (show 0 ≤ 1+r by linarith only [hr])
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

lemma pole_pair (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hk : -(1/2:ℝ) < inner ℝ u v) (hx : ‖x‖ = 1)
    (h₁ : inner ℝ u v ≤ inner ℝ u x) (h₂ : inner ℝ u v ≤ inner ℝ v x) :
    ‖u+v‖/2 < inner ℝ (u+v) x := by
  have h := plane_gram u v x
  rw [hu,hv,hx] at h
  have h' := gram_floor hk h₁ h₂ (by linarith only [h])
  have k := norm_add_sq_real u v
  rw [hu,hv] at k
  have h₃ : 1 < ‖u+v‖ := by
    apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
    linarith only [k,hk]
  rw [inner_add_left]
  linarith only [h',k,mul_lt_mul_of_pos_left h₃ (zero_lt_one.trans h₃)]

lemma field_pole (N : Finset Pt) (hh : ∀ x ∈ N, ‖x‖ = 1)
    (hp : ∀ x ∈ N, ∀ y ∈ N, -(1/2:ℝ) < inner ℝ x y) :
    ∃ g : Pt, g ≠ 0 ∧ ∀ x ∈ N, ‖g‖/2 < inner ℝ g x := by
  by_cases h : N.Nonempty
  · obtain ⟨⟨u,v⟩,hm,k⟩ := exists_min_image (N ×ˢ N) (fun o => inner ℝ o.1 o.2)
      (h.product h)
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    have hf (x) (hx : x ∈ N) : ‖u+v‖/2 < inner ℝ (u+v) x :=
      pole_pair (hh u hu) (hh v hv) (hp u hu v hv) (hh x hx)
        (k (u,x) (mem_product.mpr ⟨hu,hx⟩)) (k (v,x) (mem_product.mpr ⟨hv,hx⟩))
    refine ⟨u+v,?_,hf⟩
    intro he
    have := hf u hu
    simp [he] at this
  obtain ⟨g,hg⟩ := exists_ne (0:Pt)
  exact ⟨g,hg,fun x hx => (h ⟨x,hx⟩).elim⟩

def outVector (x p : Pt) := (dist x p)⁻¹ • (x-p)

lemma out_norm (hx : 0 < dist x p) : ‖outVector x p‖ = 1 := by
  rw [outVector,norm_smul,← dist_eq_norm,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_mul_cancel₀ hx.ne'

lemma out_scale (hx : 0 < dist x p) : dist x p • outVector x p = x-p := by
  rw [outVector,smul_smul,mul_inv_cancel₀ hx.ne',one_smul]

lemma out_compare (hr : 0 < r) (hxp : r ≤ dist x p) (hyq : r ≤ dist y q)
    (hpq : dist p q ≤ D) (h : D+dist x y < 1.732*r) :
    -(1/2:ℝ) < inner ℝ (outVector x p) (outVector y q) := by
  have hx := hr.trans_le hxp
  have hy := hr.trans_le hyq
  have h₁ := norm_sub_le (x-y) (p-q)
  rw [show x-y-(p-q)=x-p-(y-q) by abel,← dist_eq_norm x y,← dist_eq_norm p q] at h₁
  have h₂ : ‖x-p-(y-q)‖ < 1.732*r := by linarith only [h₁,hpq,h]
  have h₃ := norm_sub_sq_real (x-p) (y-q)
  rw [← dist_eq_norm x p,← dist_eq_norm y q] at h₃
  have k := congrArg₂ (fun a b => inner ℝ a b) (out_scale hx) (out_scale hy)
  simp only [real_inner_smul_left,real_inner_smul_right] at k
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hy).le
  linarith only [h₃,k,(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr h₂,
    mul_le_mul hxp hyq hr.le hx.le,sq_nonneg (dist x p-dist y q),sq_pos_of_pos hr]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

variable {g n : Pt}

section
def Uphill (g x y : Pt) : Prop :=
  0 < inner ℝ g (y-x) ∨ (inner ℝ g (y-x) = 0 ∧ 0 ≤ det2 g (y-x))

def climbing (S : Finset Pt) (l : ℝ) (g x : Pt) := (shell S x l).filter (Uphill g x)

lemma climb_sub : climbing C l g x ⊆ shell C x l := filter_subset _ _

lemma uphill_or (g x y : Pt) : Uphill g x y ∨ Uphill g y x := by
  unfold Uphill
  have h : det2 g (x-y) = -det2 g (y-x) := by simp only [det2,PiLp.sub_apply];ring
  rw [h,← neg_sub y x,inner_neg_right,neg_pos,neg_eq_zero,neg_nonneg]
  rcases lt_trichotomy 0 (inner ℝ g (y-x)) with h|h|h
  · exact .inl (.inl h)
  · rcases le_total 0 (det2 g (y-x)) with k|k
    · exact .inl (.inr ⟨h.symm,k⟩)
    exact .inr (.inr ⟨h.symm,k⟩)
  exact .inr (.inl h)

lemma climbing_total (C : Finset Pt) (hl : 0 < l) (g : Pt) :
    distMult C l ≤ ∑ x ∈ C, (climbing C l g x).card := by
  let S := (C ×ˢ C).filter fun o => o.2 ∈ climbing C l g o.1
  have h : S.card = ∑ x ∈ C, (climbing C l g x).card := by
    simp only [S,card_filter,sum_product]
    refine sum_congr rfl fun x _ => ?_
    change (∑ y ∈ C, if y ∈ climbing C l g x then 1 else 0) = _
    rw [← card_filter]
    have h' : C.filter (fun y => y ∈ climbing C l g x) = climbing C l g x := by
      ext y
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => shell_sub (climb_sub h)
    rw [h']
  have hk : links C C l ⊆ S ∪ S.image Prod.swap := by
    intro o ho
    obtain ⟨hx,hy,hxy⟩ := mem_links.mp ho
    rw [mem_union,mem_swap_image]
    rcases uphill_or g o.1 o.2 with k|k
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_filter.mpr
        ⟨mem_shell.mpr ⟨hy,hxy⟩,k⟩⟩)
    exact .inr (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,mem_filter.mpr
      ⟨mem_shell.mpr ⟨hx,(dist_comm _ _).trans hxy⟩,k⟩⟩)
  have hl' := (card_le_card hk).trans (card_union_le _ _)
  rw [card_image_of_injective _ Prod.swap_injective,links_twice _ hl] at hl'
  omega

lemma plus_ne (hg : g ≠ 0) (x : Pt) : x ≠ g+x := fun h => hg (by
  have h' := congrArg (fun y => y-x) h
  simpa using h'.symm)

lemma slope_bound (hg : g ≠ 0) (hxy : x ≠ y) (h : Uphill g x y) :
    -(π/2) < bearing x (g+x) y ∧ bearing x (g+x) y ≤ π/2 := by
  have h' : along x (g+x) y = inner ℝ g (y-x) := by simp [along]
  rcases h with h|⟨h,k⟩
  · obtain ⟨hl,hu⟩ := bearing_half (h'.trans_gt h)
    exact ⟨hl,hu.le⟩
  have ht : 0 ≤ turn x (g+x) y := by simpa [turn] using k
  rw [bearing,if_pos ht]
  have hh := bend_cos x (g+x) y
  rw [h',h] at hh
  have hc := (mul_eq_zero.mp hh).resolve_right
    (mul_pos (dist_pos.mpr (plus_ne hg x)) (dist_pos.mpr hxy)).ne'
  refine ⟨by linarith only [bend_pos0 x (g+x) y,pi_pos],?_⟩
  by_contra! h
  have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (bend_pi _ _ _) h
  rw [hc,cos_pi_div_two] at this
  exact lt_irrefl _ this

lemma Minimal.climb_three (M : Minimal X l) (hs : C ⊆ X) (hg : g ≠ 0) (x : Pt) :
    (climbing C l g x).card ≤ 3 := by
  have hw : climbing C l g x ⊆ shell X x l := climb_sub.trans (shell_mono hs)
  by_contra! hh
  obtain ⟨y,hy,z,hz,he⟩ := packed_span M (card_pos.mp (show 0 < (climbing C l g x).card by omega))
    (plus_ne hg x) hw
  have h' : 4 ≤ ((climbing C l g x).card:ℝ) := by exact_mod_cast hh
  have h₁ := slope_bound hg (ne_of_length (mem_shell.mp (hw hy)).2 M.pos) (mem_filter.mp hy).2
  have h₂ := slope_bound hg (ne_of_length (mem_shell.mp (hw hz)).2 M.pos) (mem_filter.mp hz).2
  linarith only [he,h₁.1,h₂.2,mul_le_mul_of_nonneg_right h' (show 0 ≤ π/3 by positivity)]
end
end

end
end Erdos132.First
