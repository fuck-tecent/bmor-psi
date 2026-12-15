import Mathlib
import Conjectures.Erdos.P132.Finite10
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}

section

def Spin (e : ℝ) (a b c : Pt) := 0 < e*turn a b c

namespace Spin
variable (h : Spin e a b c)
include h

lemma rot : Spin e b c a := by rwa [Spin,← turn_cycle]
lemma rev : Spin (-e) a c b := by rwa [Spin,turn_swap,neg_mul_neg]
lemma flip : Spin (-e) b a c := h.rev.rot.rot
lemma skew : ¬ Spin e a c b := by
  simp only [Spin,turn_swap a c b,mul_neg,neg_pos] at *
  exact not_lt_of_ge h.le
lemma ab : a ≠ b := by rintro rfl;simp [Spin,turn_cycle a a] at h
lemma ac : a ≠ c := h.rot.rot.ab.symm
lemma bc : b ≠ c := h.rot.ab

end Spin

@[simp] lemma spin_neg : Spin (-e) a b c ↔ Spin e a c b := by
  rw [Spin,Spin,turn_swap a c b,neg_mul,mul_neg]

lemma Held.spin_or (H : Held C) (he : e^2=1) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Spin e a b c ∨ Spin e a c b := by
  have h := mul_ne_zero (show e ≠ 0 by rintro rfl; norm_num at he)
    (H.general ha hb hc hab hac hbc)
  rw [Spin,Spin,turn_swap a c b,mul_neg,neg_pos]
  exact h.lt_or_gt.symm

lemma Held.spin (H : Held C) (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : Spin e x a b) (h' : Spin e x b c) : Spin e x a c := by
  unfold Spin at *
  rcases mul_pos_iff.mp h with he|he
  · exact mul_pos he.1 (H.trans hx ha hb hc he.2 (pos_of_mul_pos_right h' he.1.le))
  have ht := H.trans hx hc hb ha (by rw [turn_swap,neg_pos];exact neg_of_mul_pos_right h' he.1.le)
    (by rw [turn_swap,neg_pos];exact he.2)
  rw [turn_swap, mul_neg,neg_pos]
  exact mul_neg_of_neg_of_pos he.1 ht

lemma Held.mid_spin (H : Held C) (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : Spin e x a b) (h' : Spin e x b c) : Spin e a b c :=
  (H.spin hb hc hx ha h'.rot h.rot.rot).rot.rot

structure Step (C : Finset Pt) (e : ℝ) (a b : Pt) : Prop where
  held : Held C
  sign : e^2=1
  left : a ∈ C
  right : b ∈ C
  ne : a ≠ b
  side : ∀ ⦃x⦄, x ∈ C → a ≠ x → b ≠ x → Spin e a b x

namespace Step
variable (L : Step C e a b)
include L

lemma rev : Step C (-e) b a := ⟨L.held,sign_neg L.sign,L.right,L.left,L.ne.symm,
  fun _ hx hbx hax => (L.side hx hax hbx).flip⟩

lemma unique (K : Step C e a c) : b = c := by
  by_contra h
  exact (L.side K.right K.ne h).skew (K.side L.right L.ne (Ne.symm h))

lemma skip (hx : x ∈ C) (h : Spin e a x b) : False :=
  h.skew (L.side hx h.ab h.bc.symm)

lemma one (he : e = 1) : steps C a b = 1 := by
  subst e
  have h : arc C a b = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
    L.skip (arc_sub hx) (by simpa [Spin] using (mem_arc.mp hx).2))
  simp [steps,h]

end Step

lemma Held.succ_step (H : Held C) (he : e^2=1) (hw : 2 ≤ C.card) (ha : a ∈ C) :
    ∃ b, Step C e a b := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · obtain ⟨b,hb,hn,h⟩ := H.step_exists ha (i:=1) (by decide) hw
    refine ⟨b,H,by norm_num,ha,hb,hn,fun x hx hax hbx => ?_⟩
    apply (H.spin_or (by norm_num) ha hb hx hn hax hbx).resolve_right
    intro ht
    have := H.steps_lt ha hx hb (by simpa [Spin] using ht)
    have := steps_pos C a x
    omega
  obtain ⟨b,hb,hn,h⟩ := H.step_exists ha (i:=C.card-1) (by omega) (by omega)
  refine ⟨b,H,by norm_num,ha,hb,hn,fun x hx hax hbx => ?_⟩
  apply (H.spin_or (by norm_num) ha hb hx hn hax hbx).resolve_right
  intro ht
  have := H.steps_lt ha hb hx (by simpa [Spin,turn_swap a x] using ht)
  have := H.complement ha hx hax
  have := steps_pos C x a
  omega
end

section

structure Paired (C : Finset Pt) : Prop where
  held : Held C
  size : 2 ≤ C.card
  pair : ∀ ⦃a⦄, a ∈ C → ∃ b, Base C a b
  apart : ∀ ⦃a b⦄, Base C a b → ∃ x y, Base C x y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y

def peers (C : Finset Pt) (a : Pt) := C.filter (fun b => Base C a b)

@[simp] lemma mem_peers : b ∈ peers C a ↔ Base C a b :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.right,h⟩⟩

structure Tip (C : Finset Pt) (e : ℝ) (a b : Pt) : Prop extends Base C a b where
  sign : e^2=1
  last : ∀ ⦃c⦄, Base C a c → c ≠ b → Spin e a c b

lemma Held.outer_cost (H : Held C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (h : Spin e a b c) (h' : Spin e a c d) :
    dist a d + dist b c < dist a c + dist b d := by
  have ht := H.monge_dir hb hc hd ha (H.mid_spin ha hb hc hd h h') (H.spin ha hb hc hd h h').rot
  rwa [dist_comm d a,dist_comm c a,add_comm (dist b c),add_comm (dist b d)] at ht

lemma Base.cross (B : Base C a b) (F : Base C p q) (he : e^2=1)
    (h : Spin e a p b) (haq : a ≠ q) (hbq : b ≠ q) :
    Spin e a b q := by
  apply (B.held.spin_or he B.left B.right F.right B.ne haq hbq).resolve_right
  intro h'
  rcases B.held.spin_or he B.left F.left F.right h.ab haq F.ne with k|k
  · have h₁ := B.held.outer_cost B.left F.left F.right B.right k h'
    linarith only [h₁,B.left_le F.right,F.left_le B.right]
  have h₁ := B.held.outer_cost B.left F.right F.left B.right k h
  rw [dist_comm q p] at h₁
  linarith only [h₁,B.left_le F.left,F.right_le B.right]

namespace Paired
variable (G : Paired C)
include G

lemma toMutual : Mutual C := by
  intro a ha
  obtain ⟨b,B⟩ := G.pair ha
  exact ⟨b,B.right,B.ne,fun z hz => (dist_comm z b).trans_le (B.right_le hz)⟩

lemma no_side (L : Step C e a b) (B : Base C a b) : False := by
  obtain ⟨x,y,F,hax,hay,hbx,hby⟩ := G.apart B
  exact (L.side F.right hay hby).skew
    (spin_neg.mp (B.cross F (sign_neg L.sign) (spin_neg.mpr (L.side F.left hax hbx)) hay hby))

lemma tip (he : e^2=1) (ha : a ∈ C) : ∃ b, Tip C e a b := by
  obtain ⟨z,F⟩ := G.pair ha
  have hn : (peers C a).Nonempty := ⟨z,mem_peers.mpr F⟩
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · obtain ⟨b,hb,hmax⟩ := exists_max_image (peers C a) (steps C a) hn
    have B := mem_peers.mp hb
    refine ⟨b,B,by norm_num,fun c H h => ?_⟩
    apply (G.held.spin_or (by norm_num) ha H.right B.right H.ne B.ne h).resolve_right
    intro k
    exact (G.held.steps_lt ha B.right H.right (by simpa [Spin] using k)).not_ge
      (hmax c (mem_peers.mpr H))
  obtain ⟨b,hb,hmin⟩ := exists_min_image (peers C a) (steps C a) hn
  have B := mem_peers.mp hb
  refine ⟨b,B,by norm_num,fun c H h => ?_⟩
  apply (G.held.spin_or (by norm_num) ha H.right B.right H.ne B.ne h).resolve_right
  intro k
  exact (G.held.steps_lt ha H.right B.right (by simpa [Spin,turn_swap a b] using k)).not_ge
    (hmin c (mem_peers.mpr H))

lemma advance (he : e^2=1) (ha : a ∈ C) : ∃ b, Step C e a b := G.held.succ_step he G.size ha

end Paired

lemma Tip.unique (B : Tip C e a b) (F : Tip C e a c) : b = c := by
  by_contra hn
  exact (F.last B.toBase hn).skew (B.last F.toBase (Ne.symm hn))
end

section
namespace Top
variable (T : Top X D s)
include T

lemma bar_outside (h : dist a b = D) :
    ∃ x ∈ X, ∃ y ∈ X, dist x y = D ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
  obtain ⟨p,q,u,v,F⟩ := T.loose
  have hh {x y : Pt} (h₁ : x = p ∨ x = q) (h₂ : y = u ∨ y = v) : dist x y ≠ D := by
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · exact (F.ac_le.trans_lt T.gap).ne
    · exact (F.ad_le.trans_lt T.gap).ne
    · exact (F.bc_le.trans_lt T.gap).ne
    exact (F.bd_le.trans_lt T.gap).ne
  by_cases hn : a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q
  · exact ⟨p,F.ha,q,F.hb,F.ab,hn⟩
  refine ⟨u,F.hc,v,F.hd,F.cd,?_⟩
  by_cases h₁ : a = p ∨ a = q
  · have ha : a ≠ u ∧ a ≠ v := by
      rcases h₁ with rfl|rfl
      · exact ⟨F.ac,F.ad⟩
      exact ⟨F.bc,F.bd⟩
    exact ⟨ha.1,ha.2,fun e => hh h₁ (.inl e) h,fun e => hh h₁ (.inr e) h⟩
  have h₂ : b = p ∨ b = q := by tauto
  have hb : b ≠ u ∧ b ≠ v := by
    rcases h₂ with rfl|rfl
    · exact ⟨F.ac,F.ad⟩
    exact ⟨F.bc,F.bd⟩
  rw [dist_comm] at h
  exact ⟨fun e => hh h₂ (.inl e) h,fun e => hh h₂ (.inr e) h,hb⟩

lemma bar_base (H : Held C) (I : C ⊆ X) (ha : a ∈ C) (hb : b ∈ C)
    (h : dist a b = D) : Base C a b :=
  ⟨H,ha,hb,ne_of_length h T.pos,
    fun _ hx => (T.bound _ (I ha) _ (I hx)).trans_eq h.symm,
    fun _ hx => (T.bound _ (I hb) _ (I hx)).trans_eq h.symm⟩

lemma at_pin (I : active X D ⊆ C) (J : C ⊆ X) (B : Base C a b) (h : a ∈ active X D) :
    dist a b = D := by
  obtain ⟨c,hc,hac⟩ := active_support h
  exact (T.bound _ (J B.left) _ (J B.right)).antisymm (hac.symm.trans_le (B.left_le (I hc)))

lemma paired_of (H : Held C) (I : active X D ⊆ C) (J : C ⊆ X)
    (F : ∀ ⦃x⦄, x ∈ C → ∃ y, Base C x y) : Paired C := by
  refine ⟨H,le_trans (by decide : 2 ≤ 4) (T.endpoints.trans (card_le_card I)),F,?_⟩
  intro a b B
  have aux (h : dist a b = D) : ∃ x y, Base C x y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
    obtain ⟨x,hx,y,hy,he,hn⟩ := T.bar_outside h
    exact ⟨x,y,T.bar_base H J (I (mem_pin hx hy he)) (I (mem_pin' hx hy he)) he,hn⟩
  by_cases he : dist a b = D
  · exact aux he
  have haa : a ∉ active X D := fun ha => he (T.at_pin I J B ha)
  have hbb : b ∉ active X D := fun hb => he ((dist_comm a b).trans (T.at_pin I J B.flip hb))
  obtain ⟨x,hx,y,hy,_,h⟩ := (mem_distSet_iff _ _).mp T.mem
  have k := mem_pin hx hy h
  have l := mem_pin' hx hy h
  exact ⟨x,y,T.bar_base H J (I k) (I l) h,fun e => haa (e ▸ k),fun e => haa (e ▸ l),
    fun e => hbb (e ▸ k),fun e => hbb (e ▸ l)⟩

lemma pins_paired : Paired (active X D) := by
  apply T.paired_of T.held (Subset.refl _) active_sub
  intro a ha
  obtain ⟨b,hb,h⟩ := active_support ha
  exact ⟨b,T.bar_base T.held active_sub ha hb h⟩

lemma outer_paired : Paired (outer X D s) := by
  apply T.paired_of T.outer_held pin_outer outer_X
  intro a ha
  rcases mem_union.mp ha with hv|hw
  · obtain ⟨b,hb,h⟩ := active_support hv
    exact ⟨b,T.bar_base T.outer_held outer_X ha (pin_outer hb) h⟩
  obtain ⟨b,hb,h⟩ := active_support hw
  exact ⟨b,T.outer_held,ha,inner_outer hb,ne_of_length h T.positive,
    fun _ hx => (T.rest_limit (inner_rest hw) (outer_X hx)).trans_eq h.symm,
    fun _ hx => (T.rest_limit (inner_rest hb) (outer_X hx)).trans_eq h.symm⟩

lemma pin_peers (ha : a ∈ active X D) (H : Held C) (I : active X D ⊆ C) (J : C ⊆ X) :
    peers C a = shell X a D := by
  ext b
  rw [mem_peers,mem_shell]
  exact ⟨fun B => ⟨J B.right,T.at_pin I J B ha⟩,fun h =>
    T.bar_base H J (I ha) (I (mem_pin' (active_sub ha) h.1 h.2)) h.2⟩

end Top
end

section

structure Jump (C : Finset Pt) (e : ℝ) (a p b q : Pt) : Prop where
  frame : Paired C
  edge : Step C e a p
  start : Tip C e a b
  finish : Tip C (-e) p q
  diff : b ≠ q

lemma Paired.skip_base (P : Paired C) (L : Step C e a p) (B : Base C a b) : Spin e a p b :=
  L.side B.right B.ne (fun h => P.no_side L (h ▸ B))

namespace Jump
variable (J : Jump C e a p b q)
include J

lemma rev : Jump C (-e) p a q b :=
  ⟨J.frame,J.edge.rev,J.finish,by simpa using J.start,J.diff.symm⟩

lemma front : Spin e a p b := J.frame.skip_base J.edge J.start.toBase
lemma back : Spin e a p q := by simpa using J.rev.front.flip

lemma across : Spin e a b q := J.start.toBase.cross J.finish.toBase J.edge.sign J.front
  J.back.ac J.diff
lemma diagonal : Spin e p b q := J.frame.held.mid_spin J.edge.left J.edge.right J.start.right
  J.finish.right J.front J.across

lemma not_bp : ¬ Base C b p := fun B => J.diagonal.skew (spin_neg.mp (J.finish.last B.flip J.diff))

lemma end_left : Tip C e b a := by
  refine ⟨J.start.toBase.flip,J.edge.sign,?_⟩
  intro x F hn
  have hx : p ≠ x := fun h => J.not_bp (h ▸ F)
  apply (J.frame.held.spin_or J.edge.sign J.start.right F.right J.start.left F.ne
    J.start.ne.symm hn).resolve_right
  intro h
  have h₁ := J.edge.side F.right hn.symm hx
  have h₂ := J.frame.held.mid_spin J.edge.left J.edge.right F.right J.start.right h₁ h.rot
  have h₃ : q ≠ x := by
    rintro rfl
    exact J.diagonal.skew h₂
  exact h₂.skew (J.frame.held.spin J.edge.right J.start.right J.finish.right F.right
    J.diagonal (J.finish.toBase.cross F J.edge.sign J.diagonal hx h₃))

lemma end_right : Tip C (-e) q p := J.rev.end_left

lemma other : Step C e b q := by
  refine ⟨J.frame.held,J.edge.sign,J.start.right,J.finish.right,J.diff,?_⟩
  intro x hx hbx hqx
  apply (J.frame.held.spin_or J.edge.sign J.start.right J.finish.right hx J.diff
    hbx hqx).resolve_right
  intro h
  have H := J.frame.held
  have ha := J.start.left
  have hb := J.start.right
  have hp := J.finish.left
  have hq := J.finish.right
  have h₁ := H.spin hb hx hq ha h J.across.rot
  have h₂ := H.mid_spin hb hx hq hp h J.diagonal.rot
  obtain ⟨y,F⟩ := J.frame.pair hx
  have hay : a ≠ y := by
    rintro rfl
    exact (J.start.last F.flip hbx.symm).skew h₁.rot.rot
  have hpy : p ≠ y := by
    rintro rfl
    exact (spin_neg.mp (J.finish.last F.flip hqx.symm)).skew h₂.rot.rot
  have hby : b ≠ y := by
    rintro rfl
    exact J.diagonal.skew (J.finish.toBase.cross F J.edge.sign h₂.rot.rot J.front.bc J.diff.symm)
  have h₃ := J.start.toBase.flip.cross F J.edge.sign h₁ hby hay
  have hqy : q ≠ y := by rintro rfl;exact J.across.skew h₃.rot
  have h₄ := J.finish.toBase.cross F J.edge.sign h₂.rot.rot hpy hqy
  have h₅ := H.mid_spin ha hp F.right hb (J.edge.side F.right hay hpy) h₃.rot
  exact h₄.skew (H.spin hp F.right hb hq h₅ J.diagonal)

lemma swap : Jump C e b q a p := ⟨J.frame,J.other,J.end_left,J.end_right,J.edge.ne⟩

end Jump
end

section
lemma Base.peer_tips (B : Base C a b) (he : e^2=1) :
    Tip C e a b ∨ Tip C e b a := by
  by_cases h : Tip C e a b
  · exact Or.inl h
  right
  have h₁ : ∃ z, Base C a z ∧ Spin e a b z := by
    by_contra! hn
    exact h ⟨B,he,fun _ F nz => (B.held.spin_or he B.left F.right B.right F.ne B.ne nz).resolve_right
      (hn _ F)⟩
  obtain ⟨z,F,hz⟩ := h₁
  refine ⟨B.flip,he,fun x G nx => ?_⟩
  apply (B.held.spin_or he B.right G.right B.left G.ne B.ne.symm nx).resolve_right
  intro ht
  have h' := B.held.spin B.left G.right B.right F.right ht.rot hz
  exact h'.skew (F.cross G he hz nx.symm h'.bc.symm)

lemma Base.common_tip (L : Step C e a p) (B : Base C a b) (F : Base C p b) :
    Tip C e a b := by
  rcases B.peer_tips L.sign with h|h
  · exact h
  exact ((L.side B.right B.ne F.ne).rot.rot.skew (h.last F.flip L.ne.symm)).elim

structure Seam (C : Finset Pt) (e : ℝ) (a b : Pt) : Prop extends Tip C e a b where
  opp : Tip C e b a

lemma Seam.swap (S : Seam C e a b) : Seam C e b a := ⟨S.opp,S.toTip⟩
lemma Jump.seam (J : Jump C e a p b q) : Seam C e a b := ⟨J.start,J.end_left⟩

lemma Tip.next_case (B : Tip C e a b) (P : Paired C) (L : Step C e a p) :
    Tip C (-e) p b ∨ ∃ q, Jump C e a p b q := by
  obtain ⟨q,F⟩ := P.tip (sign_neg L.sign) L.right
  by_cases h : b = q
  · rw [h];exact Or.inl F
  exact Or.inr ⟨q,P,L,B,F,h⟩

lemma Seam.next_jump (S : Seam C e a b) (P : Paired C) (L : Step C e a p) :
    ∃ q, Jump C e a p b q := by
  rcases S.toTip.next_case P L with F|h
  · exact ((P.skip_base L S.toBase).rot.rot.skew (S.opp.last F.toBase.flip L.ne.symm)).elim
  exact h

lemma Paired.shared (P : Paired C) (L : Step C e a p) :
    (∃ b, Tip C e a b ∧ Tip C (-e) p b) ∨ ∃ b q, Jump C e a p b q := by
  obtain ⟨b,B⟩ := P.tip L.sign L.left
  exact (B.next_case P L).imp (fun F => ⟨b,B,F⟩) (fun h => ⟨b,h⟩)

lemma Base.after (B : Base C b a) (P : Paired C) (L : Step C e a p) (h : ¬ Tip C e b a) :
    Base C b p := by
  have F := (B.peer_tips L.sign).resolve_left h
  rcases F.next_case P L with G|⟨q,J⟩
  · exact G.toBase.flip
  exact (h J.end_left).elim

lemma Paired.share_unique (P : Paired C) (L : Step C e a p) (B : Base C a b) :
    Base C p b ↔ ¬ Tip C e b a := by
  refine ⟨fun F h => ?_,fun h => (B.flip.after P L h).flip⟩
  exact (P.skip_base L B).rot.rot.skew (h.last F.flip L.ne.symm)
end

section
def bases (C : Finset Pt) := (C ×ˢ C).filter (fun p => Base C p.1 p.2)
def tips (C : Finset Pt) (e : ℝ) := (C ×ˢ C).filter (fun p => Tip C e p.1 p.2)
def seams (C : Finset Pt) (e : ℝ) := (C ×ˢ C).filter (fun p => Seam C e p.1 p.2)
def exposedSides (C : Finset Pt) (e : ℝ) := (seams C e).image Prod.fst

variable {m : Pt × Pt}
@[simp] lemma mem_bases : m ∈ bases C ↔ Base C m.1 m.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.left,h.right⟩,h⟩⟩
@[simp] lemma mem_tips : m ∈ tips C e ↔ Tip C e m.1 m.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.left,h.right⟩,h⟩⟩
@[simp] lemma mem_seams : m ∈ seams C e ↔ Seam C e m.1 m.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.left,h.right⟩,h⟩⟩

lemma mem_exposed : a ∈ exposedSides C e ↔ ∃ b, Seam C e a b := by
  simp [exposedSides]

lemma tips_inj : Set.InjOn (Prod.fst : Pt × Pt → Pt) ↑(tips C e) := by
  rintro ⟨a,b⟩ ha ⟨p,q⟩ hp h
  change a = p at h
  subst p
  exact Prod.ext rfl ((mem_tips.mp ha).unique (mem_tips.mp hp))

lemma exposed_size (C : Finset Pt) (e : ℝ) : (exposedSides C e).card = (seams C e).card :=
  card_image_of_injOn (tips_inj.mono (show ↑(seams C e) ⊆ (↑(tips C e) : Set (Pt × Pt))
    from fun _ h => mem_tips.mpr (mem_seams.mp h).toTip))

lemma Paired.tips (P : Paired C) (he : e^2=1) : (Erdos132.First.tips C e).card = C.card := by
  have h : (Erdos132.First.tips C e).image Prod.fst = C := by
    ext a
    simp only [mem_image,mem_tips]
    constructor
    · rintro ⟨p,F,rfl⟩
      exact F.left
    intro ha
    obtain ⟨b,F⟩ := P.tip he ha
    exact ⟨(a,b),F,rfl⟩
  exact (card_image_of_injOn tips_inj).symm.trans (congrArg card h)

lemma Paired.count (P : Paired C) (he : e^2=1) :
    (bases C).card + (seams C e).card = 2*C.card := by
  let A := Erdos132.First.tips C e
  let B := A.image Prod.swap
  have hB (p) : p ∈ B ↔ Tip C e p.2 p.1 := by
    cases p
    simp [B,A]
  have hu : A ∪ B = bases C := by
    ext p
    rw [mem_union,mem_bases,hB,show A = Erdos132.First.tips C e from rfl,mem_tips]
    exact ⟨fun h => h.elim Tip.toBase (fun F => F.toBase.flip),fun h => h.peer_tips he⟩
  have hi : A ∩ B = seams C e := by
    ext p
    rw [mem_inter,mem_seams,hB,show A = Erdos132.First.tips C e from rfl,mem_tips]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toTip,h.opp⟩⟩
  have ha : A.card = C.card := P.tips he
  have hb : B.card = A.card := card_image_of_injective _ Prod.swap_injective
  have h := card_union_add_card_inter A B
  rw [hu,hi, hb,ha] at h
  omega

lemma Top.pin_edges (T : Top X D s) :
    bases (active X D) = links (active X D) (active X D) D := by
  ext p
  rw [mem_bases,mem_links]
  exact ⟨fun B => ⟨B.left,B.right,T.at_pin (Subset.refl _) active_sub B B.left⟩,
    fun h => T.bar_base T.held active_sub h.1 h.2.1 h.2.2⟩

def components (X : Finset Pt) (D : ℝ) := (active X D).card - distMult X D

lemma Top.component_count (T : Top X D s) (he : e^2=1) :
    (seams (active X D) e).card = 2*components X D := by
  have h := T.pins_paired.count he
  rw [T.pin_edges,links_twice _ T.pos,active_eq] at h
  unfold components
  omega
end

section
lemma Seam.unique (S : Seam C e a b) (F : Seam C e a p) : b = p :=
  S.toTip.unique F.toTip

lemma Seam.free (S : Seam C e a b) (F : Seam C e p q) (hn : a ≠ p) (hm : b ≠ p) :
    ¬ Base C a p := by
  intro B
  have ht : a ≠ q := by
    rintro rfl
    exact hm (S.unique F.swap)
  have ht' : b ≠ q := by
    rintro rfl
    exact hn (S.swap.unique F.swap)
  have h := S.last B hm.symm
  have h' := S.toBase.cross F.toBase S.sign h ht ht'
  exact (S.held.spin S.left F.left S.right F.right h h').rot.skew (F.last B.flip ht)

lemma Top.pin_base (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) :
    Base (active X D) a b :=
  T.bar_base T.held active_sub (mem_pin ha hb h) (mem_pin' ha hb h) h

lemma Top.base_pin (T : Top X D s) (B : Base (active X D) a b) : dist a b = D :=
  T.at_pin (Subset.refl _) active_sub B B.left

lemma Top.seam_loose (T : Top X D s) (S : Seam (active X D) e a b)
    (F : Seam (active X D) e p q) (hn : a ≠ p) (hm : b ≠ p) :
    Loose X D s a b p q := by
  have ht : a ≠ q := by
    rintro rfl
    exact hm (S.unique F.swap)
  have ht' : b ≠ q := by
    rintro rfl
    exact hn (S.swap.unique F.swap)
  have ha := active_sub S.left
  have hb := active_sub S.right
  have hp := active_sub F.left
  have hq := active_sub F.right
  exact ⟨T,⟨ha,hb,hp,hq,T.base_pin S.toBase,T.base_pin F.toBase,hn,ht,hm,ht'⟩,
    T.cap _ ha _ hp (fun h => S.free F hn hm (T.pin_base ha hp h)),
    T.cap _ ha _ hq (fun h => S.free F.swap ht ht' (T.pin_base ha hq h)),
    T.cap _ hb _ hp (fun h => S.swap.free F hm hn (T.pin_base hb hp h)),
    T.cap _ hb _ hq (fun h => S.swap.free F.swap ht' ht (T.pin_base hb hq h))⟩

lemma Top.extra_seam (T : Top X D s) (he : e^2=1) (h : C.card < 2*components X D) :
    ∃ a b, Seam (active X D) e a b ∧ a ∉ C := by
  have h' : ¬exposedSides (active X D) e ⊆ C := by
    intro hs
    have := card_le_card hs
    rw [exposed_size,T.component_count he] at this
    omega
  obtain ⟨a,ha,hc⟩ := not_subset.mp h'
  obtain ⟨b,F⟩ := mem_exposed.mp ha
  exact ⟨a,b,F,hc⟩

lemma Top.three_seams (T : Top X D s) (he : e^2=1) (h : 3 ≤ components X D) :
    ∃ a b p q x y, Seam (active X D) e a b ∧ Seam (active X D) e p q ∧
      Seam (active X D) e x y ∧ Loose X D s a b p q ∧ Loose X D s a b x y ∧ Loose X D s p q x y := by
  obtain ⟨a,b,B,_⟩ := T.extra_seam (C:=∅) he (by simp;omega)
  obtain ⟨p,q,F,hp⟩ := T.extra_seam (C:={a,b}) he
    (lt_of_le_of_lt (show ({a,b}:Finset Pt).card ≤ 2 from by have := card_insert_le a ({b}:Finset Pt);simp at this;exact this) (by omega))
  simp only [mem_insert,mem_singleton,not_or] at hp
  obtain ⟨x,y,G,hx⟩ := T.extra_seam (C:={a,b,p,q}) he (by
    have : ({a,b,p,q}:Finset Pt).card ≤ 4 := by
      have := card_insert_le a ({b,p,q}:Finset Pt)
      have := card_insert_le b ({p,q}:Finset Pt)
      have : ({p,q}:Finset Pt).card ≤ 2 := by simpa using card_insert_le p ({q}:Finset Pt)
      omega
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hx
  exact ⟨a,b,p,q,x,y,B,F,G,T.seam_loose B F (Ne.symm hp.1) (Ne.symm hp.2),
    T.seam_loose B G (Ne.symm hx.1) (Ne.symm hx.2.1),T.seam_loose F G (Ne.symm hx.2.2.1) (Ne.symm hx.2.2.2)⟩
end

section
lemma loose_dot (a b p q : Pt) (hab : dist a b = D) (hpq : dist p q = D)
    (hap : dist a p ≤ s) (hbq : dist b q ≤ s) :
    D^2 - 2*s^2 ≤ inner ℝ (a-b) (p-q) := by
  have h : 2*inner ℝ (a-b) (p-q) = dist a q^2 + dist b p^2 - dist a p^2 - dist b q^2 := by
    simp only [inner_pt,PiLp.sub_apply,dist_sq_pt]
    ring
  linarith only [h, four_le a b p q,sq_cap hap,sq_cap hbq,
    congrArg (fun z => z^2) hab,congrArg (fun z => z^2) hpq]

lemma Loose.dot (F : Loose X D s a b p q) : |inner ℝ (a-b) (p-q)| ≤ 2*s^2-D^2 := by
  have hh := loose_dot a b q p F.ab ((dist_comm _ _).trans F.cd) F.ad_le F.bc_le
  rw [← neg_sub p q,inner_neg_right] at hh
  exact abs_le.mpr ⟨by linarith only [loose_dot a b p q F.ab F.cd F.ac_le F.bd_le],by linarith only [hh]⟩

lemma three_vectors (hd : 0 < D) (hx : ‖x‖ = D) (hy : ‖y‖ = D) (hz : ‖z‖ = D)
    (hxy : |inner ℝ x y| ≤ r) (hxz : |inner ℝ x z| ≤ r) (hyz : |inner ℝ y z| ≤ r) :
    D^2 ≤ 2*r := by
  have he := plane_gram x y z
  rw [hx,hy,hz] at he
  by_contra! h
  have hp := sq_pos_of_pos hd
  have hr : 0 ≤ r := (abs_nonneg _).trans hxy
  have aux {v : ℝ} (h' : |v| ≤ r) : 4*v^2 < D^2*D^2 := by
    have hh := (sq_lt_sq₀ (by positivity) hp.le).mpr
      (show 2*|v| < D^2 by linarith only [h,h'])
    rw [mul_pow,sq_abs] at hh
    linarith only [hh]
  have hu := mul_le_mul (mul_le_mul hxy hxz (abs_nonneg _) hr) hyz (abs_nonneg _) (mul_nonneg hr hr)
  rw [← abs_mul,← abs_mul] at hu
  have hk := mul_le_mul (mul_le_mul h.le h.le (by positivity) hp.le) h.le (by positivity)
    (mul_nonneg hp.le hp.le)
  linarith only [he,mul_lt_mul_of_pos_left (aux hxy) hp,mul_lt_mul_of_pos_left (aux hxz) hp,
    mul_lt_mul_of_pos_left (aux hyz) hp,(abs_le.mp hu).1,hk]

lemma Top.component_ratio (T : Top X D s) (h : 3 ≤ components X D) : 3*D^2 ≤ 4*s^2 := by
  obtain ⟨a,b,p,q,x,y,_,_,_,L,M,N⟩ := T.three_seams (e:=1) (by norm_num) h
  have h₁ := L.ab
  have h₂ := L.cd
  have h₃ := N.cd
  rw [dist_eq_norm] at h₁ h₂ h₃
  linarith only [three_vectors T.pos h₁ h₂ h₃ L.dot M.dot N.dot]

lemma Top.component_lower (T : Top X D s) (h : 3 ≤ components X D) : 0.866*D ≤ s := by
  refine le_of_sq_le_sq ?_ T.positive.le
  linarith only [T.component_ratio h,sq_nonneg D]

lemma Third.component_t (H : Third X D s t) (h : 3 ≤ components X D) (he : 2*s-D ≤ t) :
    D^2 < 2*t^2 := by
  have hl : 0.732*D ≤ t := by linarith only [H.component_lower h,he]
  linarith only [(sq_le_sq₀ (by have := H.pos;positivity) H.tpos.le).mpr hl,sq_pos_of_pos H.pos]
end

section

structure DiskCap (z : Pt) (r e : ℝ) (a b x : Pt) : Prop where
  radius : 0 < r
  za : dist z a = r
  zb : dist z b = r
  zx : dist z x ≤ r
  front : Spin e z a b
  across : Spin e a x b

lemma spin_areas (e : ℝ) (z a x b : Pt) :
    e*turn z a x + e*turn z x b = e*turn z a b + e*turn a x b := by
  simp only [turn,det2,PiLp.sub_apply]
  ring

lemma spin_dot (e : ℝ) (z u a x b : Pt) :
    e*turn z a x*along z u b + e*turn z x b*along z u a =
      e*turn z a b*along z u x := by
  simpa only [← mul_assoc,mul_add] using congrArg (fun v => e*v) (area_relation z u a x b)

namespace DiskCap
variable (G : DiskCap z r e a b x)
include G

lemma rev : DiskCap z r (-e) b a x :=
  ⟨G.radius,G.zb,G.za,G.zx,G.front.rev,G.across.rev.rot⟩

lemma total : e*turn z a b < e*turn z a x + e*turn z x b := by
  rw [spin_areas]
  exact lt_add_of_pos_right _ G.across

lemma left : Spin e z a x := by
  have hp : 0 < e*turn z a b := G.front
  have ha := along_upper z a b
  have hx := along_upper z a x
  rw [G.za,G.zb] at ha
  rw [G.za] at hx
  have he := spin_dot e z a a x b
  rw [along_last,G.za] at he
  unfold Spin
  by_contra! h
  linarith only [he,mul_le_mul_of_nonpos_left ha h,mul_lt_mul_of_pos_right G.total
    (sq_pos_of_pos G.radius),mul_le_mul_of_nonneg_left (hx.trans
    (mul_le_mul_of_nonneg_left G.zx G.radius.le)) hp.le]

lemma right : Spin e z x b := spin_neg.mp G.rev.left

lemma below (hu : z ≠ u) (ha : dist u a ≤ r) (hb : dist u b ≤ r) :
    dist u x < r := by
  have h₁ := along_eq z u a
  have h₂ := along_eq z u b
  rw [G.za] at h₁
  rw [G.zb] at h₂
  have la : dist z u ^ 2 ≤ 2*along z u a := by linarith only [h₁,sq_cap ha]
  have lb : dist z u ^ 2 ≤ 2*along z u b := by linarith only [h₂,sq_cap hb]
  have hh : dist z u ^ 2 < 2*along z u x := by
    apply lt_of_mul_lt_mul_left _ (le_of_lt G.front)
    linarith only [spin_dot e z u a x b,
      mul_lt_mul_of_pos_right G.total (sq_pos_of_pos (dist_pos.mpr hu)),
      mul_le_mul_of_nonneg_left la (le_of_lt G.right),mul_le_mul_of_nonneg_left lb (le_of_lt G.left)]
  apply (sq_lt_sq₀ dist_nonneg G.radius.le).mp
  linarith only [hh,along_eq z u x,sq_cap G.zx]

end DiskCap

lemma cone_ne (ha : dist z a = r) (hb : dist z b = r) (hab : a ≠ b)
    (h : dist a b < 2*r) : turn z a b ≠ 0 := by
  intro he
  have hm := coords z a b
  have hu := along_eq z a b
  rw [he,ha,hb] at hm
  rw [ha,hb] at hu
  have hp := (sq_lt_sq₀ dist_nonneg (dist_nonneg.trans h.le)).mpr h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along z a b ^2 = (r^2)^2 by linarith only [hm]) with k|k
  · linarith only [k,hu,sq_pos_of_pos (dist_pos.mpr hab)]
  linarith only [k,hu,hp]
end

section
structure Probe (X : Finset Pt) (D s r : ℝ) (a b c z : Pt) : Prop extends Top X D s where
  xa : a ∈ X
  xb : b ∈ X
  xc : c ∈ X
  ab : dist a b = D
  ac : dist a c = D
  zone : CloseGap D s r
  zb : dist z b = r
  zc : dist z c = r
  short : 12*dist a z < 5*D
  projection : ∃ k : ℝ, dist a z ≤ k*D ∧ k ≤ 1 ∧
    ∀ y, 2*along a z y = k*(along a b y + along a c y)

lemma Top.probe (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (H : CloseGap D s r) :
    ∃ z, Probe X D s r a b c z := by
  have hbc := T.cap _ hb _ hc (T.no_triangle ha hb hc hab hac)
  let p := dist a (blend b c (1/2))
  let q := Real.sqrt (r^2-dist b c^2/4)
  have he : p^2 = D^2-dist b c^2/4 := midpoint_sq hab hac
  have hh := H.sq T
  have hi := (sq_lt_sq₀ T.positive.le T.pos.le).mpr T.gap
  have hf : q^2 = r^2-dist b c^2/4 := Real.sq_sqrt (by linarith only [hh,hi,sq_cap hbc,sq_nonneg D])
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  obtain ⟨hp,hl,ht,hu⟩ := inset_lengths H T (sq_cap hbc) dist_nonneg hq he hf
  let k := 1-q/p
  have hk : 0 ≤ k := sub_nonneg.mpr ((div_le_one hp).mpr ht.le)
  have hu' : k ≤ 1 := sub_le_self _ (div_nonneg hq hp.le)
  have h₁ : (1-k)*p = q := by unfold k;rw [sub_sub_cancel,div_mul_cancel₀ _ (show p ≠ 0 from hp.ne')]
  have h₂ : (1-k)^2*p^2+dist b c^2/4 = r^2 := by
    rw [← mul_pow,h₁,hf];ring
  let z := blend a (blend b c (1/2)) k
  have hz : dist a z = k*p := blend_length _ _ hk
  refine ⟨z,T,ha,hb,hc,hab,hac,H,(sq_eq_sq₀ dist_nonneg H.pos.le).mp ((inset_metric hab hac k).trans h₂),
    (sq_eq_sq₀ dist_nonneg H.pos.le).mp ?_,by linarith only [hu,h₁,hz],k,?_,hu',?_⟩
  · have ht := inset_metric hac hab k
    have e : blend c b (1/2) = blend b c (1/2) := by unfold blend; congr 1 <;> ring
    rw [e,dist_comm c b] at ht
    exact ht.trans h₂
  · exact hz.trans_le (mul_le_mul_of_nonneg_left hl hk)
  intro y
  simp only [z,along,inner_pt,PiLp.sub_apply,blend,mkPt_zero,mkPt_one]
  ring

namespace Probe
variable (F : Probe X D s r a b c z)
include F

lemma far : D-s ≤ dist a z := by
  linarith only [dist_triangle a z b,F.ab,F.zb,F.zone.le]

lemma clear (hn : b ≠ c) (hy : y ∈ active X D) (hay : dist a y ≤ s) :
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
      F.no_four F.xa (active_sub hy) F.xb F.xc h hn F.ab F.ac
        ((dist_comm _ _).trans hby) ((dist_comm _ _).trans e)
    rw [hby] at h₁
    linarith only [h₁,h₂,sq_cap (F.cap _ F.xc _ (active_sub hy) hcy)]
  linarith only [h₁,h₂,sq_cap (F.cap _ F.xb _ (active_sub hy) hby),
    sq_cap (F.bound _ F.xc _ (active_sub hy))]

lemma below (hn : b ≠ c) (hy : y ∈ active X D) (hay : dist a y ≤ s) : dist z y < r := by
  have hh := F.clear hn hy hay
  have ht := (sq_le_sq₀ F.zone.pos.le F.positive.le).mpr F.zone.le
  apply (sq_lt_sq₀ dist_nonneg F.zone.pos.le).mp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [hh,F.zone.close,mul_le_mul_of_nonneg_left ht (sq_nonneg D)]

lemma one (he : r = s) (hy : y ∈ X) (hay : dist a y ≤ s) : dist z y < s := by
  subst r
  obtain ⟨k,hk,hk',hf⟩ := F.projection
  have hp := F.pos
  have hs := F.positive
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  rw [F.ab] at h₁
  rw [F.ac] at h₂
  have ht : dist a y ^2 ≤ along a b y + along a c y := by
    linarith only [h₁,h₂,sq_cap (F.bound _ F.xb _ hy),sq_cap (F.bound _ F.xc _ hy)]
  have hk₀ : 0 < k := pos_of_mul_pos_left ((sub_pos.mpr F.gap).trans_le (F.far.trans hk)) hp.le
  have hn : dist z y^2 ≤ dist a z^2+(1-k)*s^2 := by
    linarith only [along_eq a z y,hf y,mul_le_mul_of_nonneg_left ht hk₀.le,
      mul_le_mul_of_nonneg_left (sq_cap hay) (sub_nonneg.mpr hk')]
  have lt : dist a z*D < s^2 := by
    linarith only [mul_lt_mul_of_pos_left F.short hp,F.strong_ratio,sq_pos_of_pos hp]
  apply (sq_lt_sq₀ dist_nonneg hs.le).mp
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,mul_le_mul_of_nonneg_right hk (sq_nonneg s),
    mul_lt_mul_of_pos_left lt ((sub_pos.mpr F.gap).trans_le F.far)]

end Probe
end

section
lemma DiskCap.of_circle (hr : 0 < r) (ha : dist z a = r) (hb : dist z b = r)
    (hx : dist z x = r) (h : Spin e z a x) (h' : Spin e z x b) (ht : Spin e z a b) :
    DiskCap z r e a b x := by
  have ha' := strict_along_right (ha.trans hx.symm).le h.bc.symm
  have hb' := strict_along_right (hb.trans hx.symm).le h'.bc
  have he := spin_dot e z x a x b
  rw [along_last] at he
  refine ⟨hr,ha,hb,hx.le,ht,?_⟩
  unfold Spin
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (dist z x))
  have hs := congrArg (fun v => v*dist z x^2) (spin_areas e z a x b)
  linarith only [he,hs,mul_lt_mul_of_pos_left ha' (show 0 < e*turn z x b from h'),
    mul_lt_mul_of_pos_left hb' (show 0 < e*turn z a x from h)]

namespace Top
variable (T : Top X D s)
include T

lemma touch_cap (F : DiskCap z s e a b x)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hu : u ∈ X)
    (hu' : dist u x = D) : dist u a = D := by
  by_contra hn
  have hh (c) (hc : c ∈ X) (he : dist u c = D) (hg : b = c ∨ dist u b ≤ s) : False := by
    obtain ⟨y,H⟩ := T.probe hu hx hc hu' he T.close
    have hya := H.one rfl ha (T.cap _ hu _ ha hn)
    have hy : z ≠ y := by rintro rfl;exact hya.ne F.za
    have hyb : dist y b ≤ s := by
      rcases hg with rfl|h
      · exact H.zc.le
      exact (H.one rfl hb h).le
    exact H.zb.not_lt (F.below hy hya.le hyb)
  by_cases h : dist u b = D
  · exact hh b hb h (.inl rfl)
  exact hh x hx hu' (.inr (T.cap _ hu _ hb h))

lemma cap_both (F : DiskCap z s e a b x)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ active X D) :
    ∃ u ∈ active X D, dist u x = D ∧ dist u a = D ∧ dist u b = D := by
  obtain ⟨u,hu,he⟩ := active_support hx
  have hux := (dist_comm _ _).trans he
  exact ⟨u,hu,hux,T.touch_cap F ha hb (active_sub hx) (active_sub hu) hux,
    T.touch_cap F.rev hb ha (active_sub hx) (active_sub hu) hux⟩

lemma cap_misses (F : DiskCap z s e a b x) (hz : z ∈ rest X D)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ active X D) : dist z x < s := by
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := T.cap_both F ha hb hx
  refine F.zx.lt_of_ne ?_
  intro h
  have he : ({a,x,b} : Finset Pt).card ≤ 2 := by
    apply circles_bound (r:=D) (s:=s) (active_ne_rest hu hz)
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact F.za
    · exact h
    exact F.zb
  simp [F.across.ab,F.across.bc,F.front.bc] at he

end Top
end

section
lemma long_along (ha : dist z a = r) (hb : dist z b = r)
    (h : dist a b^2 < 2*r^2) : 0 < along z a b := by
  have := along_eq z a b
  rw [ha,hb] at this
  linarith only [h,this]

lemma three_on_circle (hr : 0 < r) (h : 2 < C.card)
    (h₁ : ∀ a ∈ C, dist z a = r) (h₂ : ∀ a ∈ C, ∀ b ∈ C, dist a b^2 < 2*r^2) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ x ∈ C, DiskCap z r 1 a b x := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three h
  have dir (u v : Pt) (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
      Spin 1 z u v ∨ Spin 1 z v u := by
    have hn := cone_ne (h₁ _ hu) (h₁ _ hv) hne
      ((sq_lt_sq₀ dist_nonneg (by positivity)).mp (by linarith only [h₂ _ hu _ hv,sq_pos_of_pos hr]))
    simp only [Spin,one_mul,turn_swap z v,neg_pos]
    exact hn.lt_or_gt.symm
  have pick (u v w : Pt) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
      (h : Spin 1 z u v) (h' : Spin 1 z v w) : ∃ a ∈ C, ∃ b ∈ C, ∃ x ∈ C, DiskCap z r 1 a b x := by
    refine ⟨u,hu,w,hw,v,hv,DiskCap.of_circle hr (h₁ _ hu) (h₁ _ hw) (h₁ _ hv) h h' ?_⟩
    have hp := add_pos
      (mul_pos (show 0 < 1*turn z u v from h) (long_along (h₁ _ hv) (h₁ _ hw) (h₂ _ hv _ hw)))
      (mul_pos (show 0 < 1*turn z v w from h') (long_along (h₁ _ hv) (h₁ _ hu) (h₂ _ hv _ hu)))
    rw [spin_dot,along_last] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg _)
  rcases dir _ _ ha hb hab with k|k
  · rcases dir _ _ hb hc hbc with l|l
    · exact pick a b c ha hb hc k l
    rcases dir _ _ ha hc hac with f|f
    · exact pick a c b ha hc hb f l
    exact pick c a b hc ha hb f k
  rcases dir _ _ ha hc hac with l|l
  · exact pick b a c hb ha hc k l
  rcases dir _ _ hb hc hbc with f|f
  · exact pick b c a hb hc ha f l
  exact pick c b a hc hb ha f k

namespace Top
variable (T : Top X D s)
include T

lemma rest_two (hz : z ∈ rest X D) : (shell (active X D) z s).card ≤ 2 := by
  by_contra! hh
  obtain ⟨a,ha,b,hb,x,hx,F⟩ := three_on_circle T.positive hh
    (fun _ h => (mem_shell.mp h).2) (fun _ h _ k =>
      (sq_cap (T.bound _ (active_sub (shell_sub h)) _ (active_sub (shell_sub k)))).trans_lt T.strong_ratio)
  exact (T.cap_misses F hz (active_sub (shell_sub ha)) (active_sub (shell_sub hb))
    (shell_sub hx)).ne (mem_shell.mp hx).2

lemma center_cap (_hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hza : dist z a = s) (hzb : dist z b = s) :
    ∃ e, e^2=1 ∧ Spin e z a b :=
  dir_of_ne (cone_ne hza hzb hab ((T.bound _ ha _ hb).trans_lt
    (by linarith only [T.high,T.positive])))

lemma no_cap (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ innerEnds X D s)
    (hz : z ∈ singleEnd X D s) (F : DiskCap z s e a b x) : False := by
  obtain ⟨y,hy,h⟩ := active_support hx
  have hn : z ≠ y := fun e => (mem_sdiff.mp hz).2 (e ▸ hy)
  exact ((dist_comm _ _).trans h).not_lt
    (F.below hn (T.rest_limit (inner_rest hy) ha) (T.rest_limit (inner_rest hy) hb))

end Top
end

section
lemma twin_radius (hab : a ≠ b) (hcd : c ≠ d) (hac : dist a c = D) (had : dist a d = D)
    (hbc : dist b c = D) (hbd : dist b d = D) : dist a b^2 + dist c d^2 = 4*D^2 := by
  have ht : turn a b c * turn a b d < 0 :=
    lt_of_not_ge fun h => hcd (eq_of_radii_on_side hab (hac.trans had.symm)
      (hbc.trans hbd.symm) h)
  have hi : along a b c = along a b d := by
    have h₁ := along_eq a b c
    have h₂ := along_eq a b d
    rw [hac,hbc] at h₁
    rw [had,hbd] at h₂
    linarith only [h₁,h₂]
  have hx : along a b c = dist a b^2/2 := by
    have h₁ := along_eq a b c
    rw [hac,hbc] at h₁
    linarith only [h₁]
  have hu := coords a b c
  have hv := coords a b d
  have hw := coords_dist a b c d
  rw [hac,hx] at hu
  rw [had,← hi,hx] at hv
  rw [← hi,hx] at hw
  have he : turn a b c = -turn a b d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a b c ^ 2 = turn a b d ^ 2 by
      linarith only [hu,hv]) with e|e
    · rw [e] at ht
      exact (ht.not_ge (mul_self_nonneg _)).elim
    exact e
  rw [he] at hw
  have eq : dist a b^2 + dist c d^2 = 4*D^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hab)).ne'
    linarith only [hw,hv]
  exact eq

lemma Bad.long_unique (T : Bad X D) (h : D^2 < 2*r^2) (ha : a ∈ X) (hb : b ∈ X)
    (hx : x ∈ X) (hy : y ∈ X) (hab : a ≠ b)
    (hxa : dist x a = r) (hxb : dist x b = r)
    (hya : dist y a = r) (hyb : dist y b = r) : x = y := by
  by_contra hn
  linarith only [twin_radius hn hab hxa hxb hya hyb,h,sq_cap (T.bound _ ha _ hb),
    sq_cap (T.bound _ hx _ hy)]

structure JoinS (X : Finset Pt) (D s e : ℝ) (z a b : Pt) : Prop extends Top X D s where
  hz : z ∈ rest X D
  va : a ∈ active X D
  vb : b ∈ active X D
  za : dist z a = s
  zb : dist z b = s
  sign : e^2=1
  front : Spin e z a b

namespace JoinS
variable (J : JoinS X D s e z a b)
include J

lemma rev : JoinS X D s (-e) z b a := ⟨J.toTop,J.hz,J.vb,J.va,J.zb,J.za,sign_neg J.sign,J.front.rev⟩
lemma ha : a ∈ X := active_sub J.va
lemma hb : b ∈ X := active_sub J.vb
lemma xz : z ∈ X := rest_sub J.hz
lemma ne : a ≠ b := J.front.bc

lemma uniq (K : JoinS X D s f w a b) : z = w :=
  J.long_unique J.strong_ratio J.ha J.hb J.xz K.xz J.ne J.za J.zb K.za K.zb

lemma fan_or_step :
    (∃ p, Base (active X D) p a ∧ Base (active X D) p b) ∨ Step (active X D) e a b := by
  by_cases h : ∃ p, Base (active X D) p a ∧ Base (active X D) p b
  · exact Or.inl h
  refine Or.inr ⟨J.held,J.sign,J.va,J.vb,J.ne,?_⟩
  intro x hx hax hbx
  apply (J.held.spin_or J.sign J.va J.vb hx J.ne hax hbx).resolve_right
  intro ht
  obtain ⟨u,hu,_,hua,hub⟩ := J.cap_both
    ⟨J.positive,J.za,J.zb,J.rest_limit J.hz (active_sub hx),J.front,ht⟩ J.ha J.hb hx
  exact h ⟨u,J.pin_base (active_sub hu) J.ha hua,J.pin_base (active_sub hu) J.hb hub⟩

lemma limit : dist a b ≤ s := by
  apply J.cap _ J.ha _ J.hb
  intro h
  rcases J.fan_or_step with ⟨p,F,G⟩|L
  · exact J.no_triangle (active_sub F.left) J.ha J.hb (J.base_pin F) (J.base_pin G) h
  exact J.pins_paired.no_side L (J.pin_base J.ha J.hb h)

lemma outer_or_fan (hy : z ∈ singleEnd X D s) :
    (∃ p, Base (active X D) p a ∧ Base (active X D) p b) ∨ Step (outer X D s) e a b := by
  rcases J.fan_or_step with h|L
  · exact Or.inl h
  refine Or.inr ⟨J.outer_held,J.sign,pin_outer J.va,pin_outer J.vb,J.ne,?_⟩
  intro x hx hax hbx
  rcases mem_union.mp hx with hv|hr
  · exact L.side hv hax hbx
  apply (J.outer_held.spin_or J.sign (pin_outer J.va) (pin_outer J.vb) hx J.ne hax hbx).resolve_right
  exact fun ht => J.no_cap J.ha J.hb hr hy
    ⟨J.positive,J.za,J.zb,J.rest_limit J.hz (outer_X hx),J.front,ht⟩

end JoinS

lemma Top.join_s (T : Top X D s) (hz : z ∈ rest X D) (ha : a ∈ active X D)
    (hb : b ∈ active X D) (hab : a ≠ b) (hza : dist z a = s) (hzb : dist z b = s) :
    ∃ e, JoinS X D s e z a b := by
  obtain ⟨e,he,h⟩ := T.center_cap hz (active_sub ha) (active_sub hb) hab hza hzb
  exact ⟨e,T,hz,ha,hb,hza,hzb,he,h⟩

lemma Top.no_both (T : Top X D s) (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hab : dist a b = D) (hza : dist z a = s) (hzb : dist z b = s) : False := by
  obtain ⟨_,J⟩ := T.join_s hz (mem_pin ha hb hab) (mem_pin' ha hb hab)
    (ne_of_length hab T.pos) hza hzb
  exact T.gap.not_ge (hab.symm.trans_le J.limit)
end

section
def hit (C : Finset Pt) (x a b : Pt) := x = a ∨ x = b ∨ Base C x a ∨ Base C x b

lemma Seam.hit_tip (S : Seam C e a b) (H : Tip C e x y) (h : hit C x a b) : y = a ∨ y = b := by
  have aux {p q : Pt} (F : Seam C e p q) (B : Base C x p) : y = p ∨ y = q := by
    rcases B.peer_tips H.sign with J|J
    · exact Or.inl (H.unique J)
    have he := J.unique F.toTip
    subst x
    exact Or.inl (H.unique F.opp)
  rcases h with rfl|rfl|h|h
  · exact Or.inr (H.unique S.toTip)
  · exact Or.inl (H.unique S.opp)
  · exact aux S h
  exact (aux S.swap h).symm

def touched (C : Finset Pt) (e : ℝ) (x : Pt) :=
  (exposedSides C e).filter (fun a => ∃ b, Seam C e a b ∧ hit C x a b)

lemma mem_touched (S : Seam C e a b) (h : hit C x a b) : a ∈ touched C e x :=
  mem_filter.mpr ⟨mem_exposed.mpr ⟨b,S⟩,b,S,h⟩

lemma Paired.touched_two (P : Paired C) (he : e^2=1) (x : Pt) : (touched C e x).card ≤ 2 := by
  by_cases hh : (touched C e x).Nonempty
  · obtain ⟨a,ha⟩ := hh
    obtain ⟨b,S,hx⟩ := (mem_filter.mp ha).2
    have hx' : x ∈ C := by
      rcases hx with rfl|rfl|h|h
      · exact S.left
      · exact S.right
      · exact h.left
      exact h.left
    obtain ⟨y,Y⟩ := P.tip he hx'
    have sub : touched C e x ⊆ {a,b} := by
      intro p hp
      obtain ⟨q,F,hp⟩ := (mem_filter.mp hp).2
      simp only [mem_insert,mem_singleton]
      rcases S.hit_tip Y hx with rfl|rfl <;> rcases F.hit_tip Y hp with h|h <;> subst_vars
      · exact .inl rfl
      · exact .inr (F.swap.unique S)
      · exact .inr rfl
      exact .inl (F.swap.unique S.swap)
    exact (card_le_card sub).trans card_le_two
  simp [not_nonempty_iff_eq_empty.mp hh]

lemma Top.untouched (T : Top X D s) (h : 3 ≤ components X D) (x y : Pt) (he : e^2=1) :
    ∃ a b, Seam (active X D) e a b ∧ ¬hit (active X D) x a b ∧ ¬hit (active X D) y a b := by
  have hh : (touched (active X D) e x ∪ touched (active X D) e y).card < 2*components X D := by
    have := T.pins_paired.touched_two he x
    have := T.pins_paired.touched_two he y
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨a,b,S,hn⟩ := T.extra_seam he hh
  exact ⟨a,b,S,fun u => hn (mem_union_left _ (mem_touched S u)),
    fun u => hn (mem_union_right _ (mem_touched S u))⟩

lemma Base.no_hit (B : Base C a b) (_S : Seam C e p q) (h : ¬hit C a p q) :
    a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q :=
  ⟨fun e => h (.inl e),fun e => h (.inr (.inl e)),fun e => h (.inr (.inr (.inl (e ▸ B)))),
    fun e => h (.inr (.inr (.inr (e ▸ B))))⟩

lemma Top.not_hit (T : Top X D s) (S : Seam (active X D) e p q)
    (hx : x ∈ X) (h : ¬hit (active X D) x p q) : dist x p ≤ s ∧ dist x q ≤ s :=
  ⟨T.cap _ hx _ (active_sub S.left) (fun e => h (.inr (.inr (.inl
    (T.pin_base hx (active_sub S.left) e))))),
   T.cap _ hx _ (active_sub S.right) (fun e => h (.inr (.inr (.inr
    (T.pin_base hx (active_sub S.right) e)))))⟩
end

section

structure Broad (X : Finset Pt) (D s t : ℝ) : Prop extends Third X D s t where
  width : 3 ≤ components X D

lemma Top.no_iso (T : Top X D s) (h : 3 ≤ components X D)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X)
    (hab : dist a b = D) (hza : dist z a = s) (hzb : dist z b = s) : False := by
  obtain ⟨e,he,hf⟩ := dir_of_ne (cone_ne hza hzb (ne_of_length hab T.pos)
    (by linarith only [hab,T.high,T.positive]))
  obtain ⟨p,q,S,h₁,h₂⟩ := T.untouched h a z he
  obtain ⟨wap,waq,wbp,wbq⟩ := (T.pin_base ha hb hab).no_hit S h₁
  have kill (x : Pt) (hx : x ∈ active X D) (hz' : dist z x ≤ s) (ht : e*turn a b x < 0) : False := by
    have F : DiskCap z s e a b x := ⟨T.positive,hza,hzb,hz',hf,
      by rwa [Spin,turn_swap,mul_neg,neg_pos]⟩
    obtain ⟨u,hu,_,hua,hub⟩ := T.cap_both F ha hb hx
    exact T.no_triangle (active_sub hu) ha hb hua hub hab
  have h' := T.not_hit S hz h₂
  rcases (T.lens ha hb hab).cut he (active_sub S.left) (active_sub S.right)
      wap.symm wbp.symm waq.symm wbq.symm (T.base_pin S.toBase).ge with hl|hl
  · exact kill q S.right h'.2 hl.2
  exact kill p S.left h'.1 hl.1

lemma Top.far_strip (T : Top X D s) (h : 3 ≤ components X D)
    (B : Base (active X D) a b) (x : Pt) (he : e^2=1) :
    ∃ p q, Seam (active X D) e p q ∧ Spin e a p b ∧ ¬hit (active X D) a p q ∧
      ¬hit (active X D) x p q := by
  obtain ⟨p,q,S,h₁,h₂⟩ := T.untouched h a x he
  obtain ⟨wap,waq,wbp,wbq⟩ := B.no_hit S h₁
  rcases (T.lens (active_sub B.left) (active_sub B.right) (T.base_pin B)).cut he
      (active_sub S.left) (active_sub S.right) wap.symm wbp.symm waq.symm wbq.symm
      (T.base_pin S.toBase).ge with hl|hl
  · have aux (y) (hh : ¬hit (active X D) y p q) : ¬hit (active X D) y q p := by
      unfold hit at *;tauto
    exact ⟨q,p,S.swap,by rw [Spin,turn_swap,mul_neg,neg_pos];exact hl.2,aux a h₁,aux x h₂⟩
  exact ⟨p,q,S,by rw [Spin,turn_swap,mul_neg,neg_pos];exact hl.1,h₁,h₂⟩

namespace Broad
variable (G : Broad X D s t)
include G

lemma side_lt (L : Step (active X D) e a x) : dist a x < s := by
  obtain ⟨b,B⟩ := G.pins_paired.pair L.left
  obtain ⟨p,q,S,hk,h₁,h₂⟩ := G.far_strip G.width B x L.sign
  have hh := G.not_hit S (active_sub B.left) h₁
  have h₃ := L.side S.left hk.ab (fun h => h₂ (.inl h))
  have hb : dist a p < dist a b := by rw [G.base_pin B];exact hh.1.trans_lt G.gap
  exact ((G.pins_paired.toMutual.incline_dir B.left L.right S.left B.right h₃ hk
    ⟨b,B.right,hb⟩).resolve_right hb.asymm).trans_le hh.1

lemma side (L : Step (active X D) e a x) : dist a x ≤ t :=
  G.cap_t (active_sub L.left) (active_sub L.right) (G.side_lt L)

lemma shared (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hua : dist u a = D) (hub : dist u b = D) : dist a b ≤ t := by
  by_cases hab : a = b
  · rw [hab,dist_self];exact G.tpos.le
  have A := G.pin_base hu ha hua
  have B := G.pin_base hu hb hub
  obtain ⟨e,he,h⟩ := dir_of_ne (G.held.general A.right B.right A.left hab A.ne.symm B.ne.symm)
  obtain ⟨p,q,S,hk,h₁,h₂⟩ := G.far_strip G.width A.flip u he
  have hp := (G.not_hit S ha h₁).1
  have hu' := (G.not_hit S hu h₂).1
  have hup := hu'.trans_lt G.gap
  have hbp : b ≠ p := by rintro rfl;exact hup.ne hub
  have h₃ : Spin e a b p := by
    apply (G.held.spin_or he A.right B.right S.left hab hk.ab hbp).resolve_right
    intro h'
    have h₄ := G.held.mid_spin A.right S.left B.right A.left h' h
    rcases G.pins_paired.toMutual.incline_dir A.left A.right S.left B.right hk.rot.rot h₄.rot.rot
      ⟨a,A.right,hup.trans_eq hua.symm⟩ with k|k
    · exact hup.not_ge (hua.symm.trans_le k.le)
    exact hup.not_ge (hub.symm.trans_le k.le)
  have ht := (hp.trans_lt G.gap).trans_eq ((dist_comm a u).trans hua).symm
  exact G.cap_t ha hb (((G.pins_paired.toMutual.incline_dir A.right B.right S.left A.left
    h₃ hk ⟨u,A.left,ht⟩).resolve_right ht.asymm).trans_le hp)

lemma mixed (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X) (hab : dist a b = D)
    (haz : dist a z = s) : dist b z ≤ t := by
  have hn : dist b z ≠ s := fun h => G.no_iso G.width ha hb hz hab
    ((dist_comm _ _).trans haz) ((dist_comm _ _).trans h)
  have hm : dist b z ≠ D := fun h => G.lt.not_ge
    (haz.symm.trans_le (G.shared ha hz hb ((dist_comm _ _).trans hab) h))
  exact G.cap_t hb hz ((G.cap _ hb _ hz hm).lt_of_ne hn)

lemma joined (J : JoinS X D s e z a b) : dist a b ≤ t := by
  rcases J.fan_or_step with ⟨u,A,B⟩|L
  · exact G.shared J.ha J.hb (active_sub A.left) (G.base_pin A) (G.base_pin B)
  exact G.side L

end Broad
end

section

structure Rack (X C : Finset Pt) (D : ℝ) : Prop extends Bad X D where
  sub : C ⊆ X
  alone : ∀ ⦃x⦄, x ∈ C → ∃! y, y ∈ C ∧ dist x y = D

lemma Top.rack (T : Top X D s) (_he : e^2=1) : Rack X (exposedSides (active X D) e) D := by
  constructor
  · exact T.toBad
  · intro a ha
    obtain ⟨_,S⟩ := mem_exposed.mp ha
    exact active_sub S.left
  intro a ha
  obtain ⟨b,S⟩ := mem_exposed.mp ha
  refine ⟨b,⟨mem_exposed.mpr ⟨a,S.swap⟩,T.base_pin S.toBase⟩,?_⟩
  intro c hc
  obtain ⟨d,F⟩ := mem_exposed.mp hc.1
  by_contra hn
  exact S.free F (ne_of_length hc.2 T.pos) (Ne.symm hn)
    (T.pin_base (active_sub S.left) (active_sub F.left) hc.2)

namespace Rack
variable (G : Rack X C D)
include G
lemma pin : C ⊆ active X D := by
  intro a ha
  obtain ⟨b,⟨hb,h⟩,_⟩ := G.alone ha
  exact mem_pin (G.sub ha) (G.sub hb) h

lemma held_core : Held C := G.held.subset G.pin

lemma count (ha : a ∈ C) : (shell C a D).card = 1 := by
  obtain ⟨b,hb,h⟩ := G.alone ha
  apply card_eq_one.mpr
  exact ⟨b,eq_singleton_iff_unique_mem.mpr ⟨mem_shell.mpr hb,fun y hy => h y (mem_shell.mp hy)⟩⟩

lemma circuit : 2*distMult C D = C.card := by
  have he : ∑ a ∈ C, (shell C a D).card = ∑ _a ∈ C, 1 :=
    sum_congr rfl fun _ ha => G.count ha
  unfold shell at he
  rw [sum_const,smul_eq_mul,mul_one,← two_mul_edgeCount_eq_sum_deg C D G.pos] at he
  exact he

lemma half_bound (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b ≤ C.card := by
  let A := arc C a b
  have he : distMult A D = 0 := by
    apply empty_mult G.pos
    intro x hx y hy hxy
    have h' := (G.lens (G.sub ha) (G.sub hb) h).cut_aux (by norm_num : (-1:ℝ)^2=1)
      (G.sub (arc_sub hx)) (G.sub (arc_sub hy)) (mem_arc_ne hx).1 (mem_arc_ne hx).2
      (mem_arc_ne hy).1 (mem_arc_ne hy).2 hxy.ge (mem_bank.mp hx).2.le
    exact h'.asymm (mem_bank.mp hy).2
  have hu : 0 < distMult (C \ A) D := by
    have ha' : a ∈ C \ A := mem_sdiff.mpr ⟨ha,fun h => (mem_arc_ne h).1 rfl⟩
    have hb' : b ∈ C \ A := mem_sdiff.mpr ⟨hb,fun h => (mem_arc_ne h).2 rfl⟩
    exact distMult_pos_of_mem_distSet (h ▸ realize ha' hb' (ne_of_length h G.pos))
  have hm : betweenCount A C D = A.card := by
    rw [betweenCount,sum_congr rfl (fun _ hx => G.count (arc_sub hx)),sum_const,smul_eq_mul,mul_one]
  have sub : A ⊆ C := arc_sub
  have hh := split_mult sub G.pos
  have hh' := G.circuit
  rw [between_comm,between_sum _ _ _ _ sub,between_self _ G.pos,between_comm] at hm
  change 2*(A.card+1) ≤ C.card
  omega

lemma half (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b = C.card := by
  have := G.half_bound ha hb h
  have := G.half_bound hb ha ((dist_comm _ _).trans h)
  have := G.held_core.complement ha hb (ne_of_length h G.pos)
  omega

lemma leaf (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) : Leaf X C D a b := by
  have hc (x) (hx : x ∈ C) : ∃ y ∈ X, dist x y = D := (mem_active.mp (G.pin hx)).2
  refine ⟨⟨G.pos,G.sub,ha,hb,h,fun _ hx => G.bound _ (G.sub hx),hc⟩,?_⟩
  exact fun _ hz he => (G.alone ha).unique ⟨hz,he⟩ ⟨hb,h⟩

lemma step_D {p : ℕ → Pt} {m : ℕ} (A : Walk C p) (h : C.card = 2*m) (i : ℕ) :
    dist (p i) (p (i+m)) = D := by
  have := A.size
  obtain ⟨b,⟨hb,he⟩,_⟩ := G.alone (A.mem i)
  have hk := G.half (A.mem i) hb he
  have hi := A.forward (j:=m) i (by omega) (by omega)
  rw [A.held.step_injective (A.mem i) (A.mem _) hb hi.1 (ne_of_length he G.pos) (by omega),he]

end Rack
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

variable {i j k m : ℕ} {p : ℕ → Pt}

section
namespace Rack
variable (G : Rack X C D)
include G

lemma near_cap (T : Third X D s t) (A : Walk C p) (h : C.card = 2*m)
    (hi : i < j) (hj : j+1 < i+m) : dist (p i) (p j) ≤ t := by
  have he := G.step_D A h i
  have hl := G.leaf (A.mem _) (A.mem _) he
  have hn : dist (p i) (p (j+1)) < D := by
    apply lt_of_le_of_ne (G.bound _ (G.sub (A.mem _)) _ (G.sub (A.mem _)))
    intro hh
    exact (A.step hj (by omega)).1 (hl.unique _ (A.mem _) hh)
  have hs := T.cap _ (G.sub (A.mem _)) _ (G.sub (A.mem _)) hn.ne
  have h' : Mutual C := by
    intro a ha
    obtain ⟨b,⟨hb,e⟩,_⟩ := G.alone ha
    exact ⟨b,hb,ne_of_length e G.pos,fun _ hz => (G.bound _ (G.sub hz) _ (G.sub hb)).trans_eq e.symm⟩
  have hk := h'.incline (A.mem i) (A.mem j) (A.mem (j+1)) (A.mem (i+m))
    (A.order hi (by omega) (by omega)) (A.order (by omega) hj (by omega))
    ⟨_,A.mem (i+m),hn.trans_eq he.symm⟩
  exact T.cap_t (G.sub (A.mem _)) (G.sub (A.mem _))
    ((hk.resolve_right (hn.trans_eq he.symm).asymm).trans_le hs)

lemma four_sides (T : Third X D s t) (A : Walk C p) (h : C.card = 2*m)
    (hi : i+1 < j) (hj : j+1 < i+m) :
    dist (p i) (p j) ≤ t ∧ dist (p i) (p (j+m)) ≤ t ∧
    dist (p (i+m)) (p j) ≤ t ∧ dist (p (i+m)) (p (j+m)) ≤ t := by
  refine ⟨G.near_cap T A h (by omega) hj,?_,?_,G.near_cap T A h (by omega) (by omega)⟩
  · rw [dist_comm,← A.period i]
    exact G.near_cap T A h (by omega) (by omega)
  rw [dist_comm]
  exact G.near_cap T A h (by omega) (by omega)

lemma large (T : Third X D s t) (h : C.card = 2*m) (hh : 4 ≤ m) : D^2 ≤ 2*t^2 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨p,A,_⟩ := G.held_core.walk (by omega) ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := G.four_sides T A h (i:=0) (j:=2) (by omega) (by omega)
  have ht := four_le (p 0) (p (0+m)) (p 2) (p (2+m))
  rw [G.step_D A h 0,G.step_D A h 2] at ht
  linarith only [ht,sq_cap h₁,sq_cap h₂,sq_cap h₃,sq_cap h₄]

end Rack

lemma Third.four_width (G : Third X D s t) (h : 4 ≤ components X D) : D^2 ≤ 2*t^2 :=
  (G.rack (e:=1) (by norm_num)).large G
    ((exposed_size _ _).trans (G.component_count (by norm_num))) h
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}

section
lemma pin_disjoint (X : Finset Pt) (D s : ℝ) : Disjoint (active X D) (innerEnds X D s) :=
  disjoint_left.mpr (fun _ hv hr => active_inner_out hv hr)

lemma outer_card (X : Finset Pt) (D s : ℝ) :
    (outer X D s).card = (active X D).card + (innerEnds X D s).card :=
  card_union_of_disjoint (pin_disjoint X D s)

namespace Top
variable (T : Top X D s)
include T

lemma base_outer (ha : a ∈ active X D) :
    Base (outer X D s) a b ↔ Base (active X D) a b := by
  rw [← mem_peers,← mem_peers,T.pin_peers ha T.outer_held pin_outer outer_X,
    T.pin_peers ha T.held (Subset.refl _) active_sub]

lemma tip_outer (ha : a ∈ active X D) :
    Tip (outer X D s) e a b ↔ Tip (active X D) e a b :=
  ⟨fun B => ⟨(T.base_outer ha).mp B.toBase,B.sign,
    fun _ F => B.last ((T.base_outer ha).mpr F)⟩,
   fun B => ⟨(T.base_outer ha).mpr B.toBase,B.sign,
    fun _ F => B.last ((T.base_outer ha).mp F)⟩⟩

lemma seam_outer (ha : a ∈ active X D) :
    Seam (outer X D s) e a b ↔ Seam (active X D) e a b := by
  constructor
  · intro S
    have B := (T.tip_outer ha).mp S.toTip
    exact ⟨B,(T.tip_outer B.right).mp S.opp⟩
  intro S
  exact ⟨(T.tip_outer ha).mpr S.toTip,(T.tip_outer S.right).mpr S.opp⟩

lemma inner_mate (ha : a ∈ innerEnds X D s) (B : Base (outer X D s) a b) :
    b ∈ innerEnds X D s ∧ dist a b = s := by
  have h : b ∈ innerEnds X D s := (mem_union.mp B.right).resolve_left
    (fun hv => active_inner_out ((T.base_outer hv).mp B.flip).right ha)
  obtain ⟨c,hc,hac⟩ := active_support ha
  exact ⟨h,(T.rest_limit (inner_rest ha) (inner_X h)).antisymm
    (hac.symm.trans_le (B.left_le (inner_outer hc)))⟩

lemma outer_bases :
    bases (outer X D s) =
      bases (active X D) ∪ links (innerEnds X D s) (innerEnds X D s) s := by
  ext m
  rw [mem_bases,mem_union,mem_bases,mem_links]
  constructor
  · intro B
    rcases mem_union.mp B.left with ha|ha
    · exact .inl ((T.base_outer ha).mp B)
    exact .inr ⟨ha,T.inner_mate ha B⟩
  rintro (B|⟨ha,hb,h⟩)
  · exact (T.base_outer B.left).mpr B
  exact ⟨T.outer_held,inner_outer ha,inner_outer hb,ne_of_length h T.positive,
    fun _ hx => (T.rest_limit (inner_rest ha) (outer_X hx)).trans_eq h.symm,
    fun _ hx => (T.rest_limit (inner_rest hb) (outer_X hx)).trans_eq h.symm⟩

lemma outer_count (he : e^2=1) :
    (seams (outer X D s) e).card + 2*distMult (rest X D) s =
      (seams (active X D) e).card + 2*(innerEnds X D s).card := by
  have hd : Disjoint (bases (active X D)) (links (innerEnds X D s) (innerEnds X D s) s) :=
    disjoint_left.mpr (fun _ h k => active_inner_out (mem_bases.mp h).left (mem_links.mp k).1)
  have h := T.outer_paired.count he
  have h' := T.pins_paired.count he
  rw [T.outer_bases,card_union_of_disjoint hd,outer_card,links_twice _ T.positive,
    show distMult (innerEnds X D s) s = distMult (rest X D) s from active_eq _ _] at h
  omega

end Top
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def jumps (C : Finset Pt) (e : ℝ) (A B : Finset Pt) :=
  (A ×ˢ B).filter fun z => ∃ b q, Jump C e z.1 z.2 b q

@[simp] lemma mem_jumps : o ∈ jumps C e A B ↔
    o.1 ∈ A ∧ o.2 ∈ B ∧ ∃ b q, Jump C e o.1 o.2 b q := by simp [jumps,and_assoc]

lemma Jump.mem (J : Jump C e a p b q) (ha : a ∈ A) (hp : p ∈ B) :
    (a,p) ∈ jumps C e A B := mem_jumps.mpr ⟨ha,hp,b,q,J⟩

lemma jumps_fst : Set.InjOn (Prod.fst : Pt × Pt → Pt) ↑(jumps C e A B) := by
  rintro ⟨a,p⟩ ha ⟨x,y⟩ hx h
  change a=x at h
  subst x
  obtain ⟨_,_,_,_,J⟩ := mem_jumps.mp ha
  obtain ⟨_,_,_,_,F⟩ := mem_jumps.mp hx
  exact Prod.ext rfl (J.edge.unique F.edge)

lemma jumps_rev (C : Finset Pt) (e : ℝ) (A B : Finset Pt) :
    (jumps C e A B).card = (jumps C (-e) B A).card := by
  have h : (jumps C e A B).image Prod.swap = jumps C (-e) B A := by
    ext ⟨a,p⟩
    simp only [mem_image,mem_jumps]
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy,b,q,J⟩,h⟩
      change (y,x) = (a,p) at h
      cases h
      exact ⟨hy,hx,q,b,J.rev⟩
    rintro ⟨ha,hp,b,q,J⟩
    exact ⟨(p,a),⟨hp,ha,q,b,by simpa using J.rev⟩,rfl⟩
  rw [← h,card_image_of_injective _ Prod.swap_injective]

lemma jumps_split (C : Finset Pt) (e : ℝ) (A : Finset Pt) (h : Disjoint B E) :
    (jumps C e A (B ∪ E)).card = (jumps C e A B).card + (jumps C e A E).card := by
  have hu : jumps C e A (B ∪ E) = jumps C e A B ∪ jumps C e A E := by
    ext o
    simp only [mem_union,mem_jumps]
    rw [or_and_right, and_or_left]
  rw [hu,card_union_of_disjoint (disjoint_left.mpr (fun _ h₁ h₂ =>
    disjoint_left.mp h (mem_jumps.mp h₁).2.1 (mem_jumps.mp h₂).2.1))]

lemma jumps_starts (P : Paired C) (e : ℝ) (A : Finset Pt) :
    (jumps C e A C).image Prod.fst = A ∩ exposedSides C e := by
  ext a
  simp only [mem_image,mem_inter,mem_exposed]
  constructor
  · rintro ⟨o,ho,rfl⟩
    obtain ⟨ha,_,b,q,J⟩ := mem_jumps.mp ho
    exact ⟨ha,b,J.seam⟩
  rintro ⟨ha,b,S⟩
  obtain ⟨p,L⟩ := P.advance S.sign S.left
  obtain ⟨q,J⟩ := S.next_jump P L
  exact ⟨(a,p),J.mem ha L.right,rfl⟩

lemma jumps_count (P : Paired C) (e : ℝ) (A : Finset Pt) :
    (jumps C e A C).card = (A ∩ exposedSides C e).card := by
  rw [← jumps_starts P,card_image_of_injOn jumps_fst]

lemma jumps_total (P : Paired C) (e : ℝ) (h : Disjoint A B) (hu : A ∪ B = C) :
    (jumps C e A C).card + (jumps C e B C).card = (seams C e).card := by
  have hh : C ∩ exposedSides C e = exposedSides C e := by
    apply inter_eq_right.mpr
    intro x hx
    obtain ⟨b,S⟩ := mem_exposed.mp hx
    exact S.left
  rw [jumps_count P,jumps_count P,← card_union_of_disjoint (h.mono
    inter_subset_left inter_subset_left),← union_inter_distrib_right,hu,hh,exposed_size]
end

section
def openSteps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (active X D) (active X D)

def borderSteps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (active X D) (innerEnds X D s)

def insideSteps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (innerEnds X D s) (innerEnds X D s)

lemma open_rev (X : Finset Pt) (D s e : ℝ) :
    (openSteps X D s e).card = (openSteps X D s (-e)).card := jumps_rev _ _ _ _

namespace Top
variable (T : Top X D s)
include T

lemma open_count (he : e^2 = 1) :
    (openSteps X D s e).card + (borderSteps X D s e).card = 2*components X D := by
  have h : active X D ∩ exposedSides (outer X D s) e = exposedSides (active X D) e := by
    ext a
    rw [mem_inter,mem_exposed,mem_exposed]
    constructor
    · rintro ⟨ha,b,S⟩
      exact ⟨b,(T.seam_outer ha).mp S⟩
    rintro ⟨b,S⟩
    exact ⟨S.left,b,(T.seam_outer S.left).mpr S⟩
  unfold openSteps borderSteps
  rw [← jumps_split _ _ _ (pin_disjoint X D s)]
  change (jumps (outer X D s) e (active X D) (outer X D s)).card = _
  rw [jumps_count T.outer_paired,h,exposed_size,T.component_count he]

lemma border_rev (he : e^2 = 1) :
    (borderSteps X D s e).card = (borderSteps X D s (-e)).card := by
  have k := T.open_count he
  rw [open_rev] at k
  have := T.open_count (sign_neg he)
  omega

lemma all_steps (he : e^2 = 1) :
    (insideSteps X D s e).card + (borderSteps X D s e).card +
      2*distMult (rest X D) s = 2*(innerEnds X D s).card := by
  have k := jumps_total T.outer_paired e (pin_disjoint X D s) rfl
  have h (A : Finset Pt) : (jumps (outer X D s) e A (outer X D s)).card =
      (jumps (outer X D s) e A (active X D)).card +
      (jumps (outer X D s) e A (innerEnds X D s)).card := jumps_split _ _ _ (pin_disjoint X D s)
  rw [h,h,jumps_rev _ e (innerEnds X D s) (active X D)] at k
  have l := T.open_count he
  have b := T.border_rev he
  have m := T.outer_count he
  rw [T.component_count he] at m
  unfold insideSteps borderSteps openSteps at *
  omega

lemma pin_partner (ha : a ∈ active X D) (B : Base (outer X D s) a b) :
    b ∈ active X D := ((T.base_outer ha).mp B).right

lemma outer_D (ha : a ∈ active X D) (B : Base (outer X D s) a b) :
    dist a b = D := T.base_pin ((T.base_outer ha).mp B)

lemma jump_cap (J : Jump (outer X D s) e a p b q) :
    dist b p ≤ s := T.cap _ (outer_X J.start.right) _ (outer_X J.finish.left) (fun h =>
  J.not_bp (T.bar_base T.outer_held outer_X J.start.right J.finish.left h))

end Top
end

section
namespace Top
variable (T : Top X D s)
include T

lemma follow_tip (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s)
    (B : Tip (outer X D s) e a b) (ht : Spin e a b x) :
    Step (outer X D s) e b x := by
  refine ⟨T.outer_held,B.sign,B.right,hx,ht.bc,?_⟩
  intro y hy hby hxy
  apply (T.outer_held.spin_or B.sign B.right hx hy ht.bc hby hxy).resolve_right
  intro hs
  have h₁ := (T.outer_held.spin B.right hy hx B.left hs ht.rot).rot.rot
  have h₂ := (T.outer_held.mid_spin B.right hy hx B.left hs ht.rot).rot.rot
  have hk := T.outer_D ha B.toBase
  have hl := T.cap _ (active_sub ha) _ (outer_X hy) (fun he =>
    h₁.skew (B.last (T.bar_base T.outer_held outer_X B.left hy he) hby.symm))
  have hd := hl.trans_lt T.gap
  rcases T.outer_mutual.incline_dir B.left B.right hy hx h₁ h₂
      ⟨b,B.right,hd.trans_eq hk.symm⟩ with hh|hh
  · exact hd.not_ge (hk.symm.trans_lt hh).le
  exact hl.not_gt (h.symm.trans_lt hh)

lemma follow_dir (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s)
    (F : Base (outer X D s) a u) (he : e^2=1) (ht : Spin e a u x) :
    ∃ b, Tip (outer X D s) e a b ∧ Step (outer X D s) e b x := by
  obtain ⟨b,B⟩ := T.outer_paired.tip he F.left
  have hb := T.outer_D ha B.toBase
  have hu := T.outer_D ha F
  have k : b ≠ x := fun h' => T.gap.ne (h.symm.trans (h' ▸ hb))
  refine ⟨b,B,T.follow_tip ha hx h B ((T.outer_held.spin_or he F.left B.right hx B.ne ht.ac k).resolve_right ?_)⟩
  intro hs
  have hd := h.trans_lt (T.gap.trans_eq hb.symm)
  rcases T.outer_mutual.incline_dir F.left F.right hx B.right ht hs ⟨b,B.right,hd⟩ with hk|hk
  · exact (h.trans_lt (T.gap.trans_eq hu.symm)).not_ge hk.le
  exact hd.not_ge hk.le

lemma follow (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s) :
    ∃ e b, Tip (outer X D s) e a b ∧ Step (outer X D s) e b x := by
  obtain ⟨u,F⟩ := T.outer_paired.pair (pin_outer ha)
  have hu := T.outer_D ha F
  have k : u ≠ x := fun h' => T.gap.ne (h.symm.trans (h' ▸ hu))
  rcases T.outer_held.spin_or (by norm_num : (1:ℝ)^2=1) F.left F.right hx F.ne
      (ne_of_length h T.positive) k with hs|hs
  · exact ⟨1,T.follow_dir ha hx h F (by norm_num) hs⟩
  exact ⟨-1,T.follow_dir ha hx h F (by norm_num) hs.rev⟩

end Top
end

section
lemma Paired.opposite (P : Paired C) (B : Base C a b) (L : Step C e b x)
    (K : Step C e a p) (F : Base C x q) (haq : a ≠ q) (hpq : p ≠ q) :
    Spin e x a p ∧ Spin e x p q := by
  have h := P.skip_base L B.flip
  have hbq : b ≠ q := by
    rintro rfl
    exact P.no_side L F.flip
  have h₁ := (B.flip.cross F L.sign h hbq haq).rot
  have h₂ := K.side F.right haq hpq
  have h₃ := P.held.spin B.left F.right B.right F.left h₁ h.rot.rot
  have h₄ := P.held.spin B.left K.right F.right F.left h₂ h₃
  exact ⟨h₄.rot.rot,(P.held.mid_spin B.left K.right F.right F.left h₂ h₃).rot.rot⟩

namespace Top
variable (T : Top X D s)
include T

lemma follow_fan (ha : a ∈ active X D) (h : dist a x = s)
    (B : Base (outer X D s) a b) (L : Step (outer X D s) e b x)
    (K : Step (outer X D s) e a p) (G : Base (outer X D s) b p) :
    FanEdge X D s b p a x := by
  have hb := T.pin_partner ha B
  have hp := T.pin_partner hb G
  have hab := T.outer_D ha B
  have hbp := T.outer_D hb G
  have hx := outer_X L.right
  refine ⟨active_sub hb,active_sub hp,active_sub ha,hx,hbp,(dist_comm _ _).trans hab,
    ?_,h,K.ne,L.ne.symm⟩
  by_contra hn
  have hl := T.cap _ (active_sub hp) _ hx hn
  obtain ⟨q,F⟩ := T.outer_paired.pair L.right
  have haq : a ≠ q := by
    rintro rfl
    exact T.gap.ne (h.symm.trans (T.outer_D ha F.flip))
  have hpq : p ≠ q := by
    rintro rfl
    exact hn (T.outer_D hp F.flip)
  obtain ⟨h₁,h₂⟩ := T.outer_paired.opposite B L K F haq hpq
  rw [dist_comm p x] at hl
  have h₃ : dist x q ≤ dist x p := by
    by_contra! ht
    rcases T.outer_mutual.incline_dir F.left B.left K.right F.right h₁ h₂
        ⟨q,F.right,ht⟩ with hh|hh
    · exact hl.not_gt (((dist_comm _ _).trans h).symm.trans_lt hh)
    exact ht.not_ge hh.le
  rcases mem_union.mp F.left with hv|hr
  · exact T.gap.not_ge ((T.outer_D hv F).symm.trans_le (h₃.trans hl))
  have hpx := (dist_comm p x).trans (hl.antisymm ((T.inner_mate hr F).2.symm.trans_le h₃))
  exact T.no_inner_fan (active_sub ha) (active_sub hb) (active_sub hp) K.ne hab hbp hr h hpx

lemma outer_cover (ha : a ∈ active X D) (hx : x ∈ outer X D s) (h : dist a x = s) :
    (∃ b p, FanEdge X D s b p a x) ∨
    ∃ e b q, Jump (outer X D s) e b x a q := by
  obtain ⟨e,b,B,L⟩ := T.follow ha hx h
  by_cases F : Tip (outer X D s) e b a
  · exact .inr ⟨e,b,Seam.next_jump ⟨F,B⟩ T.outer_paired L⟩
  obtain ⟨p,K⟩ := T.outer_paired.advance B.sign B.left
  exact .inl ⟨b,p,T.follow_fan ha h B.toBase L K (B.toBase.flip.after T.outer_paired K F)⟩

end Top
end

section
def crosses (X : Finset Pt) (D s e : ℝ) (B : Finset Pt) :=
  (links (active X D) B s).filter fun o => ∃ a q, Jump (outer X D s) e a o.2 o.1 q

@[simp] lemma mem_crosses : o ∈ crosses X D s e B ↔
    o.1 ∈ active X D ∧ o.2 ∈ B ∧ dist o.1 o.2 = s ∧ ∃ a q, Jump (outer X D s) e a o.2 o.1 q := by
  simp [crosses,and_assoc]

def markedSteps (C : Finset Pt) (e s : ℝ) (A B : Finset Pt) :=
  (jumps C e A B).filter fun o => ∃ b q, Jump C e o.1 o.2 b q ∧ dist b o.2 = s

lemma markedSteps_sub : markedSteps C e s A B ⊆ jumps C e A B := filter_subset _ _

lemma Top.cross_bound (T : Top X D s) (e : ℝ) (B : Finset Pt) :
    (crosses X D s e B).card ≤ (markedSteps (outer X D s) e s (active X D) B).card := by
  apply relation_bound (fun m n => m.2 = n.2 ∧ Tip (outer X D s) e n.1 m.1)
  · intro m hm
    obtain ⟨hb,hp,h,a,q,J⟩ := mem_crosses.mp hm
    exact ⟨(a,m.2),mem_filter.mpr ⟨J.mem (T.pin_partner hb J.start.toBase.flip) hp,
      m.1,q,J,h⟩,rfl,J.start⟩
  rintro m _ n _ k _ ⟨h,F⟩ ⟨l,G⟩
  exact Prod.ext (F.unique G) (h.trans l.symm)

lemma Top.cross_rev (_T : Top X D s) (h : o ∈ crosses X D s e (active X D)) :
    o.swap ∈ crosses X D s (-e) (active X D) := by
  obtain ⟨hb,hp,k,a,q,J⟩ := mem_crosses.mp h
  exact mem_crosses.mpr ⟨hp,hb,(dist_comm _ _).trans k,q,a,J.swap.rev⟩

lemma Top.cross_equal (T : Top X D s) (e : ℝ) :
    (crosses X D s e (active X D)).card = (crosses X D s (-e) (active X D)).card := by
  have hh (f : ℝ) : (crosses X D s f (active X D)).card ≤
      (crosses X D s (-f) (active X D)).card :=
    card_le_card_of_injOn Prod.swap (fun _ h => T.cross_rev h) Prod.swap_injective.injOn
  exact (hh e).antisymm (by simpa using hh (-e))

lemma Top.vr_cover (T : Top X D s) (he : e^2=1) :
    links (active X D) (innerEnds X D s) s ⊆
      crosses X D s e (innerEnds X D s) ∪ crosses X D s (-e) (innerEnds X D s) := by
  intro m hm
  obtain ⟨ha,hx,h⟩ := mem_links.mp hm
  rcases T.outer_cover ha (inner_outer hx) h with ⟨b,p,F⟩|⟨f,b,q,J⟩
  · exact (active_inner_out (mem_pin' F.hb F.hy F.by') hx).elim
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (J.edge.sign.trans he.symm) with rfl|rfl
  · exact mem_union_left _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)
  exact mem_union_right _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)

lemma Top.vr_count (T : Top X D s) (he : e^2=1) :
    betweenCount (active X D) (innerEnds X D s) s ≤ 2*(borderSteps X D s e).card := by
  rw [← links_card]
  have k := (card_le_card (T.vr_cover he)).trans (card_union_le _ _)
  have hh (f : ℝ) : (crosses X D s f (innerEnds X D s)).card ≤ (borderSteps X D s f).card :=
    (T.cross_bound _ _).trans (card_le_card markedSteps_sub)
  have h := hh (-e)
  rw [← T.border_rev he] at h
  have := hh e
  omega
end

section
def hubs (X : Finset Pt) (D : ℝ) := heavy (active X D) X D

lemma hubs_pin : hubs X D ⊆ active X D := heavy_sub
lemma hubs_X : hubs X D ⊆ X := hubs_pin.trans active_sub

lemma hub_of (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hn : b ≠ c)
    (hab : dist a b = D) (hac : dist a c = D) : a ∈ hubs X D :=
  mem_heavy.mpr ⟨mem_pin ha hb hab,one_lt_card.mpr
    ⟨b,mem_shell.mpr ⟨hb,hab⟩,c,mem_shell.mpr ⟨hc,hac⟩,hn⟩⟩

lemma hub_pair (ha : a ∈ hubs X D) : ∃ b ∈ X, ∃ c ∈ X, b ≠ c ∧ dist a b = D ∧ dist a c = D := by
  obtain ⟨b,hb,c,hc,h⟩ := one_lt_card.mp (show 1 < (shell X a D).card from (mem_heavy.mp ha).2)
  exact ⟨b,shell_sub hb,c,shell_sub hc,h,(mem_shell.mp hb).2,(mem_shell.mp hc).2⟩

lemma FanEdge.hub (F : FanEdge X D s a b x y) : a ∈ hubs X D :=
  hub_of F.ha F.hb F.hx F.xb.symm F.ab F.ax

def fanLinks (X : Finset Pt) (D s : ℝ) :=
  (links (active X D) (active X D) s).filter fun m => ∃ a b, FanEdge X D s a b m.1 m.2

lemma Top.fanLinks_bound (T : Top X D s) :
    (fanLinks X D s).card ≤ 2*distMult (hubs X D) D := by
  rw [← links_twice _ T.pos]
  apply relation_bound (fun m n => FanEdge X D s n.1 n.2 m.1 m.2)
  · intro m hm
    obtain ⟨a,b,F⟩ := (mem_filter.mp hm).2
    exact ⟨(a,b),mem_links.mpr ⟨F.hub,F.swap.hub,F.ab⟩,F⟩
  intro m _ n _ z _ F G
  exact Prod.ext (F.unique T G).1 (F.unique T G).2

lemma Top.vv_cover (T : Top X D s) (he : e^2=1) :
    links (active X D) (active X D) s ⊆
      fanLinks X D s ∪ (crosses X D s e (active X D) ∪ crosses X D s (-e) (active X D)) := by
  intro m hm
  obtain ⟨ha,hx,h⟩ := mem_links.mp hm
  rcases T.outer_cover ha (pin_outer hx) h with k|⟨f,b,q,J⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,k⟩)
  apply mem_union_right
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (J.edge.sign.trans he.symm) with rfl|rfl
  · exact mem_union_left _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)
  exact mem_union_right _ (mem_crosses.mpr ⟨ha,hx,h,b,q,J⟩)

lemma Top.vv_count (T : Top X D s) (he : e^2=1) :
    distMult (active X D) s ≤ distMult (hubs X D) D + (crosses X D s e (active X D)).card := by
  have h := (card_le_card (T.vv_cover he)).trans (card_union_le _ _)
  rw [links_twice _ T.positive] at h
  have := card_union_le (crosses X D s e (active X D)) (crosses X D s (-e) (active X D))
  have := T.cross_equal e
  have := T.fanLinks_bound
  omega

lemma Top.vv_limit (T : Top X D s) (he : e^2=1) :
    distMult (active X D) s ≤ distMult (hubs X D) D + (openSteps X D s e).card :=
  (T.vv_count he).trans (Nat.add_le_add_left
    ((T.cross_bound _ _).trans (card_le_card markedSteps_sub)) _)
end

section
def tipsD (X : Finset Pt) (D : ℝ) := active X D \ hubs X D

def isolatedD (X : Finset Pt) (D : ℝ) := distMult (tipsD X D) D

lemma tipsD_sub : tipsD X D ⊆ active X D := sdiff_subset

lemma shell_active (ha : a ∈ X) : shell (active X D) a D = shell X a D := by
  ext b
  rw [mem_shell,mem_shell]
  exact ⟨fun h => ⟨active_sub h.1,h.2⟩,fun h => ⟨mem_pin' ha h.1 h.2,h.2⟩⟩

lemma tipsD_one (ha : a ∈ tipsD X D) : (shell X a D).card = 1 := by
  obtain ⟨hv,hh⟩ := mem_sdiff.mp ha
  obtain ⟨_,b,hb,h⟩ := mem_active.mp hv
  have hp := card_pos.mpr (show (shell X a D).Nonempty from ⟨b,mem_shell.mpr ⟨hb,h⟩⟩)
  have hl : ¬ 2 ≤ (shell X a D).card := fun h => hh (mem_heavy.mpr ⟨hv,h⟩)
  omega

lemma tipsD_unique (ha : a ∈ tipsD X D) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) : b = c := by
  by_contra h
  exact (mem_sdiff.mp ha).2 (hub_of (active_sub (tipsD_sub ha)) hb hc h hab hac)

lemma tipsD_count (X : Finset Pt) (D : ℝ) :
    betweenCount (tipsD X D) (active X D) D = (tipsD X D).card := by
  calc
    _ = ∑ _ ∈ tipsD X D, 1 := sum_congr rfl (fun a ha => by
      rw [shell_active (active_sub (tipsD_sub ha)),tipsD_one ha])
    _ = _ := by simp

lemma Bad.positive_components (G : Bad X D) : 0 < components X D := by
  have h := G.forest.strict G.pos active_sub (card_pos.mp (lt_of_lt_of_le (by decide) G.endpoints))
  rw [active_eq] at h
  exact Nat.sub_pos_of_lt h

lemma Bad.component_edges (G : Bad X D) : components X D + distMult X D = (active X D).card := by
  have h := G.positive_components
  unfold components at *
  omega

lemma Bad.ends_count (G : Bad X D) :
    2*isolatedD X D + betweenCount (hubs X D) (tipsD X D) D = (tipsD X D).card := by
  have h := between_sum (active X D) (tipsD X D) (hubs X D) D hubs_pin
  rw [between_comm (active X D),tipsD_count] at h
  exact (congrArg (· + betweenCount (hubs X D) (tipsD X D) D)
    (between_self (tipsD X D) G.pos).symm).trans h.symm

lemma Bad.hub_edges (G : Bad X D) :
    distMult (hubs X D) D + components X D = (hubs X D).card + isolatedD X D := by
  have h := split_mult (V:=hubs X D) hubs_pin G.pos
  rw [active_eq] at h
  have k := G.ends_count
  have l : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  have := G.component_edges
  unfold isolatedD tipsD at *
  omega

lemma Bad.hub_bound (G : Bad X D) : 2*components X D + (hubs X D).card ≤ (active X D).card := by
  have h : 2*(hubs X D).card ≤ betweenCount (hubs X D) (active X D) D := by
    have hh : (∑ _ ∈ hubs X D, 2) ≤ betweenCount (hubs X D) (active X D) D :=
      sum_le_sum (fun a ha => by rw [shell_active (hubs_X ha)];exact (mem_heavy.mp ha).2)
    simpa [mul_comm] using hh
  have k := between_sum (active X D) (active X D) (hubs X D) D hubs_pin
  rw [between_self _ G.pos,active_eq] at k
  have l : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  have m := tipsD_count X D
  have := G.component_edges
  unfold tipsD at *
  omega

lemma Bad.isolated_bound (G : Bad X D) : isolatedD X D ≤ components X D := by
  have h := G.hub_edges
  have k := mult_bound G.pos (X:=hubs X D)
    (fun _ ha _ hb => G.bound _ (hubs_X ha) _ (hubs_X hb))
  have := card_le_card (show active (hubs X D) D ⊆ hubs X D from active_sub)
  omega

lemma Bad.isolated_lt (G : Bad X D) (h : (hubs X D).Nonempty) : isolatedD X D < components X D := by
  have := G.forest.strict G.pos hubs_X h
  have := G.hub_edges
  omega
end

section

structure FixedCorner (X : Finset Pt) (D s : ℝ) (a b c z : Pt) : Prop extends Top X D s where
  xa : a ∈ X
  xb : b ∈ X
  xc : c ∈ X
  ne : b ≠ c
  ab : dist a b = D
  ac : dist a c = D
  hz : z ∈ rest X D
  zb : dist z b = s
  zc : dist z c = s

def fixedHubs (X : Finset Pt) (D s : ℝ) :=
  (hubs X D).filter fun a => ∃ b c z, FixedCorner X D s a b c z

lemma fixed_sub : fixedHubs X D s ⊆ hubs X D := filter_subset _ _

namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma swap : FixedCorner X D s a c b z := ⟨F.toTop,F.xa,F.xc,F.xb,F.ne.symm,F.ac,F.ab,F.hz,F.zc,F.zb⟩
lemma hub : a ∈ hubs X D := hub_of F.xa F.xb F.xc F.ne F.ab F.ac
lemma marked : a ∈ fixedHubs X D s := mem_filter.mpr ⟨F.hub,b,c,z,F⟩
lemma va : a ∈ active X D := hubs_pin F.hub
lemma vb : b ∈ active X D := mem_pin' F.xa F.xb F.ab
lemma vc : c ∈ active X D := F.swap.vb
lemma xz : z ∈ X := rest_sub F.hz
lemma az : a ≠ z := active_ne_rest F.va F.hz
lemma wz : z ∈ rim X D s := mem_rim.mpr ⟨F.hz,mem_pin F.xz F.xb F.zb⟩
lemma yz : z ∈ singleEnd X D s := mem_sdiff.mpr ⟨F.wz,fun h =>
  F.no_inner_fan F.xb F.xa F.xc F.ne ((dist_comm _ _).trans F.ab) F.ac h
    ((dist_comm _ _).trans F.zb) ((dist_comm _ _).trans F.zc)⟩
lemma cap_bc : dist b c ≤ s := F.cap _ F.xb _ F.xc (F.no_triangle F.xa F.xb F.xc F.ab F.ac)
lemma thin : Thin D s (dist a z) :=
  ⟨F.positive,F.gap,dist_pos.mpr F.az,corner_gap F.positive F.gap F.ne F.az F.ab F.ac F.zb F.zc
    F.cap_bc ((dist_comm _ _).trans_le (F.rest_limit F.hz F.xa))⟩

lemma center : b ∈ centers X D s := mem_linked.mpr ⟨F.vb,z,F.wz,(dist_comm _ _).trans F.zb⟩
lemma visible_b : b ∈ visible X a D := F.visible_contact F.xa F.center F.ab
lemma both : visible X a D = {b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨F.visible_b,singleton_subset_iff.mpr F.swap.visible_b⟩
  rw [card_pair F.ne]
  exact F.fan_limit _

lemma full : fullFan X D s z a := by
  have h : ({b,c} : Finset Pt) ⊆ shell (centers X D s) z s :=
    insert_subset_iff.mpr ⟨mem_shell.mpr ⟨F.center,F.zb⟩,
      singleton_subset_iff.mpr (mem_shell.mpr ⟨F.swap.center,F.zc⟩)⟩
  have hh := eq_of_subset_of_card_le h
    ((erase_shell_le centers_sub _).trans ((F.rest_two F.hz).trans_eq (card_pair F.ne).symm))
  exact ⟨hh ▸ card_pair F.ne,hh.symm.trans F.both.symm⟩

lemma unique (K : FixedCorner X D s a p q w) : z = w := F.full_unique F.hz K.hz F.full K.full

lemma away (hy : y ∈ X) (hay : dist a y ≤ s) : dist z y < s := by
  apply lt_of_le_of_ne (F.rest_limit F.hz hy)
  intro he
  have hh : y ∈ active X D := by
    by_contra hn
    exact (mem_sdiff.mp F.yz).2 (mem_pin F.hz (mem_rest.mpr ⟨hy,hn⟩) he)
  have hc : y ∈ centers X D s := mem_linked.mpr ⟨hh,z,F.wz,(dist_comm _ _).trans he⟩
  have hi : y ∈ shell (centers X D s) z s := mem_shell.mpr ⟨hc,he⟩
  rw [F.full.2] at hi
  exact F.gap.not_ge (((mem_shell.mp (visible_sub hi)).2).symm.trans_le hay)

end FixedCorner
end

section
def openCorners (X : Finset Pt) (D s e : ℝ) :=
  (openSteps X D s e).filter fun m => ∃ z ∈ singleEnd X D s, JoinS X D s e z m.1 m.2

lemma openCorners_sub : openCorners X D s e ⊆ openSteps X D s e := filter_subset _ _

def cornersY (X : Finset Pt) (D s : ℝ) := heavy (singleEnd X D s) (active X D) s

def fixedY (X : Finset Pt) (D s : ℝ) :=
  (cornersY X D s).filter fun z => ∃ a b c, FixedCorner X D s a b c z

lemma fixedY_sub : fixedY X D s ⊆ cornersY X D s := filter_subset _ _

lemma fixedY_bound (X : Finset Pt) (D s : ℝ) :
    (fixedY X D s).card ≤ (fixedHubs X D s).card := by
  apply relation_bound (fun z a => ∃ b c, FixedCorner X D s a b c z)
  · intro z hz
    obtain ⟨a,b,c,F⟩ := (mem_filter.mp hz).2
    exact ⟨a,F.marked,b,c,F⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
  exact F.unique K

lemma JoinS.corners (J : JoinS X D s e z a b) (hz : z ∈ singleEnd X D s) : z ∈ cornersY X D s :=
  mem_heavy.mpr ⟨hz,one_lt_card.mpr ⟨a,mem_shell.mpr ⟨J.va,J.za⟩,b,mem_shell.mpr ⟨J.vb,J.zb⟩,J.ne⟩⟩

lemma JoinS.fixed (J : JoinS X D s e z a b) (P : Base (active X D) p a)
    (Q : Base (active X D) p b) : FixedCorner X D s p a b z :=
  ⟨J.toTop,active_sub P.left,J.ha,J.hb,J.ne,J.base_pin P,J.base_pin Q,J.hz,J.za,J.zb⟩

lemma JoinS.open_corner (J : JoinS X D s e z a b) (hz : z ∈ singleEnd X D s)
    (hn : z ∉ fixedY X D s) : (a,b) ∈ openCorners X D s e := by
  have h : ¬ ∃ p, Base (active X D) p a ∧ Base (active X D) p b := by
    rintro ⟨p,P,Q⟩
    exact hn (mem_filter.mpr ⟨J.corners hz,p,a,b,J.fixed P Q⟩)
  have L := (J.outer_or_fan hz).resolve_left h
  rcases J.outer_paired.shared L with ⟨p,P,Q⟩|⟨p,q,F⟩
  · exact (h ⟨p,((J.base_outer J.va).mp P.toBase).flip,
      ((J.base_outer J.vb).mp Q.toBase).flip⟩).elim
  exact mem_filter.mpr ⟨F.mem J.va J.vb,z,hz,J⟩

lemma Top.choose_join (T : Top X D s) (hz : z ∈ cornersY X D s) (he : e^2=1) :
    ∃ a b, JoinS X D s e z a b := by
  obtain ⟨hz,h⟩ := mem_heavy.mp hz
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp
    (show 1 < (shell (active X D) z s).card from h)
  obtain ⟨f,J⟩ := T.join_s (rim_sub (single_sub hz)) (shell_sub ha) (shell_sub hb)
    hn (mem_shell.mp ha).2 (mem_shell.mp hb).2
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (he.trans J.sign.symm) with rfl|rfl
  · exact ⟨a,b,J⟩
  exact ⟨b,a,J.rev⟩

lemma Top.cornersY_count (T : Top X D s) (he : e^2=1) :
    (cornersY X D s).card ≤ (fixedHubs X D s).card + (openCorners X D s e).card := by
  have h : (cornersY X D s \ fixedY X D s).card ≤ (openCorners X D s e).card := by
    apply relation_bound (fun z m => JoinS X D s e z m.1 m.2)
    · intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      obtain ⟨a,b,J⟩ := T.choose_join hz he
      exact ⟨(a,b),J.open_corner (heavy_sub hz) hn,J⟩
    intro a _ b _ o _ J K
    exact J.uniq K
  have k : (cornersY X D s \ fixedY X D s).card + (fixedY X D s).card =
      (cornersY X D s).card := card_sdiff_add_card_eq_card fixedY_sub
  have := fixedY_bound X D s
  omega
end

section
def missVV (X : Finset Pt) (D s e : ℝ) :=
  distMult (hubs X D) D + (openSteps X D s e).card - distMult (active X D) s

def missVR (X : Finset Pt) (D s e : ℝ) :=
  2*(borderSteps X D s e).card - betweenCount (active X D) (innerEnds X D s) s

def missV (X : Finset Pt) (D s : ℝ) :=
  2*(active X D).card - betweenCount (active X D) (outer X D s) s

def extrasD (X : Finset Pt) (D : ℝ) :=
  (active X D).card - (2*components X D + (hubs X D).card)

lemma point_sum (X : Finset Pt) (D s : ℝ) :
    X.card = (active X D).card + (innerEnds X D s).card + (singleEnd X D s).card +
      (unused X D s).card := by
  have := card_rest X D
  have := card_le_card (show rim X D s ⊆ rest X D from rim_sub)
  have := card_le_card (show innerEnds X D s ⊆ rim X D s from inner_sub)
  unfold singleEnd unused
  rw [card_sdiff_of_subset inner_sub,card_sdiff_of_subset rim_sub]
  omega

lemma outer_between (X : Finset Pt) (D s r : ℝ) :
    betweenCount (active X D) (outer X D s) r = betweenCount (active X D) (active X D) r +
      betweenCount (active X D) (innerEnds X D s) r := by
  unfold betweenCount
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold shell outer
  rw [filter_union,card_union_of_disjoint ((pin_disjoint X D s).mono
    (filter_subset _ _) (filter_subset _ _))]

namespace Top
variable (T : Top X D s)
include T

lemma outer_sum :
    2*distMult (active X D) s + betweenCount (active X D) (innerEnds X D s) s +
      missV X D s = 2*(active X D).card := by
  have h := bound_between (fun _ ha => T.outer_s ha)
  unfold missV
  rw [← between_self _ T.positive,← outer_between]
  omega

lemma split_outer :
    distMult X s = distMult (active X D) s + distMult (rest X D) s +
      (betweenCount (singleEnd X D s) (active X D) s + betweenCount (active X D) (innerEnds X D s) s) := by
  have h := between_restrict (active X D) (rim X D s) s
  rw [T.split_s,show centers X D s = linked (active X D) (rim X D s) s from rfl,← h,
    between_comm,between_sum _ _ _ s inner_sub,between_comm (innerEnds X D s)]
  rfl

lemma count_outer (he : e^2=1) :
    distMult X s ≤ distMult (active X D) s + distMult (rest X D) s +
      betweenCount (active X D) (innerEnds X D s) s + (singleEnd X D s).card +
        (fixedHubs X D s).card + (openCorners X D s e).card := by
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => T.rest_two (rim_sub (single_sub hz)))
  have := T.cornersY_count he
  rw [T.split_outer]
  omega

lemma raw_s (he : e^2=1) :
    2*distMult X s + 2*(unused X D s).card + missV X D s + missVR X D s e +
      (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*components X D + 2*(fixedHubs X D s).card + 2*(openCorners X D s e).card := by
  have := T.outer_sum
  have := T.count_outer he
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  unfold missVR
  omega

lemma refined_s (he : e^2=1) :
    2*distMult X s + 2*(unused X D s).card + 2*extrasD X D + 2*missVV X D s e +
      2*missVR X D s e + (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*isolatedD X D + 2*(fixedHubs X D s).card + 2*(openCorners X D s e).card := by
  have := T.count_outer he
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  have := T.vv_limit he
  have := T.hub_edges
  have := T.hub_bound
  unfold missVR missVV extrasD
  omega

end Top
end

section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma same (hy : y ∈ outer X D s) (hay : dist a y = s) :
    0 < turn a b y * turn a c y := by
  have hv : a ∈ outer X D s := pin_outer F.va
  have hb : b ∈ outer X D s := pin_outer F.vb
  have hc : c ∈ outer X D s := pin_outer F.vc
  have hy' := ne_of_length hay F.positive
  have hi := F.outer_held.general hv hb hy (ne_of_length F.ab F.pos) hy'
    (by rintro rfl; exact F.gap.ne (hay.symm.trans F.ab))
  obtain ⟨e,he,h⟩ := dir_of_ne hi
  have k : Spin e a c y := by
    apply (F.outer_held.spin_or he hv hc hy (ne_of_length F.ac F.pos) hy'
      (by rintro rfl;exact F.gap.ne (hay.symm.trans F.ac))).resolve_right
    intro hh
    have j := F.outer_mutual.incline_dir hv hb hy hc h hh
      ⟨b,hb,hay.trans_lt (F.gap.trans_eq F.ab.symm)⟩
    rw [F.ab,F.ac,hay] at j
    exact F.gap.not_ge (j.elim le_of_lt le_of_lt)
  have hh := mul_pos h (show 0 < e*turn a c y from k)
  rwa [mul_mul_mul_comm,← sq,he,one_mul] at hh

lemma dot_bound (hy : y ∈ outer X D s) (hay : dist a y = s) :
    D*along a z y < s*along a z b := by
  have hp := F.same hy hay
  have hza := F.az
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

lemma wide (hy : y ∈ outer X D s) (hay : dist a y = s) :
    2*s-D < dist z y := by
  have hx := along_eq a z b
  have ht := along_eq a z y
  rw [F.ab,F.zb] at hx
  rw [hay] at ht
  have hp := (sq_le_sq₀ (sub_nonneg.mpr F.gap.le) dist_nonneg).mpr (show D-s ≤ dist a z by linarith only [F.ab,F.zb,dist_triangle a z b])
  by_contra! hh
  linarith only [congrArg (fun u => s*u) hx,congrArg (fun u => D*u) ht,F.dot_bound hy hay,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr F.gap.le),
    mul_le_mul_of_nonneg_left (sq_cap hh) F.pos.le]

lemma top_third (H : Third X D s t) (hy : y ∈ outer X D s) (hay : dist a y = s) :
    2*s-D < t := (F.wide hy hay).trans_le (H.cap_t F.xz (outer_X hy) (F.away (outer_X hy) hay.le))

end FixedCorner

structure LowThird (X : Finset Pt) (D s t : ℝ) : Prop extends Third X D s t where
  low : t < 2*s-D

lemma LowThird.vacant (G : LowThird X D s t) (ha : a ∈ fixedHubs X D s) :
    shell (outer X D s) a s = ∅ := by
  obtain ⟨b,c,z,F⟩ := (mem_filter.mp ha).2
  exact eq_empty_iff_forall_notMem.mpr (fun _ hy =>
    G.low.asymm (F.top_third G.toThird (shell_sub hy) (mem_shell.mp hy).2))

lemma LowThird.fixed_loss (G : LowThird X D s t) :
    2*(fixedHubs X D s).card ≤ missV X D s := by
  have h : fixedHubs X D s ⊆ active X D := fixed_sub.trans hubs_pin
  have k : betweenCount (fixedHubs X D s) (outer X D s) s = 0 :=
    sum_eq_zero (fun _ ha => by rw [G.vacant ha,card_empty])
  have hh := between_sum _ (outer X D s) _ s h
  rw [k] at hh
  have hl := bound_between (A:=active X D \ fixedHubs X D s)
    (fun _ ha => G.outer_s (mem_sdiff.mp ha).1)
  rw [card_sdiff_of_subset h] at hl
  have := card_le_card h
  unfold missV
  omega
end

section
lemma spin_closer (hb : Spin e a p b) (hz : Spin e a p z)
    (h : 0 ≤ along a p z)
    (hl : dist a b * along a p z < dist a z * along a p b) :
    Spin e a b z := by
  have h₀ : 0 ≤ dist a b * along a p z := mul_nonneg dist_nonneg h
  have h₁ := (sq_lt_sq₀ h₀ (h₀.trans hl.le)).mpr hl
  have hh : (turn a p b*along a p z)^2 < (turn a p z*along a p b)^2 := by
    linarith only [mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos (dist_pos.mpr hz.ab)),
      congrArg (fun u => along a p z^2*u) (coords a p b),congrArg (fun u =>
        along a p b^2*u) (coords a p z)]
  have hp : 0 ≤ e*turn a p b*along a p z := mul_nonneg (le_of_lt hb) h
  have hp' : 0 ≤ e*turn a p z*along a p b := mul_nonneg (le_of_lt hz)
    (pos_of_mul_pos_right (h₀.trans_lt hl) dist_nonneg).le
  have hu : e*turn a p b*along a p z < e*turn a p z*along a p b := by
    apply (sq_lt_sq₀ hp hp').mp
    rw [mul_assoc,mul_assoc e,mul_pow,mul_pow e]
    exact mul_lt_mul_of_pos_left hh (sq_pos_of_ne_zero (left_ne_zero_of_mul (show 0 < e*turn a p z from hz).ne'))
  unfold Spin
  apply pos_of_mul_pos_right _ (sq_nonneg (dist a p))
  linarith only [hu,congrArg (fun w => e*w) (coord_cross a p b z)]

lemma cross_slope (hs : 0 < s) (h : s < D) (ha : dist a p ≤ s) (hb : dist p b ≤ s)
    (hd : dist a b = D) (hza : dist z a = s) (hzp : dist z p = s) :
    0 ≤ along a p z ∧ dist a b * along a p z < dist a z * along a p b := by
  have hz := along_eq a p z
  have hk := along_eq a p b
  rw [dist_comm a z,dist_comm p z,hza,hzp] at hz
  rw [hd] at hk
  rw [dist_comm a z,hza,hd]
  constructor
  · linarith only [hz,sq_nonneg (dist a p)]
  linarith only [mul_le_mul_of_nonneg_left (sq_cap ha) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_left (sq_cap hb) hs.le,congrArg (fun w => s*w) hk,
    congrArg (fun w => D*w) hz,mul_pos (mul_pos hs (hs.trans h)) (sub_pos.mpr h)]

lemma JoinS.side (H : JoinS X D s e z a p) (J : Jump (outer X D s) e a p b q) :
    Spin e a b z := by
  have h := cross_slope H.positive H.gap H.limit ((dist_comm p b).trans_le (H.jump_cap J))
    (H.outer_D H.va J.start.toBase) H.za H.zb
  exact spin_closer J.front H.front.rot h.1 h.2

lemma backward_coords (a b w : Pt) :
    along a b w + along b a w = dist a b^2 := by
  simp only [along,inner_pt,dist_sq_pt,PiLp.sub_apply]
  ring

lemma toward_lower (hd : 0 < D) (_hs : 0 < s) (h : s < D)
    (hab : dist a b = D) (haz : dist a z = s) (hbw : dist b w = s)
    (ht : turn a b z*turn a b w ≤ 0) : 2*s-D ≤ dist z w := by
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
  have hh : (2*s-D)^2 ≤ dist z w^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [congrArg (fun u => D^2*u) h₂,congrArg (fun u => D^2*u) h₃,h₁,ht,
      congrArg (fun u => along a b z*u) h₄,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (mul_pos hd (sub_pos.mpr h)).le (sub_nonneg.mpr ha),
      mul_nonneg (mul_pos hd (sub_pos.mpr h)).le (sub_nonneg.mpr hb)]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by rwa [sq_abs]))
end

section
lemma Third.single_le (H : Third X D s t) (hz : z ∈ singleEnd X D s) (hw : w ∈ rest X D) :
    dist z w ≤ t := H.cap_t (rim_subset (single_sub hz)) (rest_sub hw)
  (lt_of_le_of_ne (H.rest_limit (rim_sub (single_sub hz)) (rest_sub hw))
    (fun h => (mem_sdiff.mp hz).2 (mem_pin (rim_sub (single_sub hz)) hw h)))

lemma Jump.unique (J : Jump C e a p b q) (K : Jump C e a p c d) : b = c ∧ q = d :=
  ⟨J.start.unique K.start,J.finish.unique K.finish⟩

lemma Jump.opposite (J : Jump (outer X D s) e a p b q) (Z : JoinS X D s e z a p)
    (W : JoinS X D s e w b q) : 2*s-D ≤ dist z w := by
  have h : 0 < e*turn a b z := Z.side J
  have k : 0 < e*turn b a w := W.side J.swap
  have hh := mul_pos h k
  rw [mul_mul_mul_comm,← sq,J.edge.sign,one_mul,turn_rev b a,mul_neg,neg_pos] at hh
  exact toward_lower Z.pos Z.positive Z.gap (Z.outer_D Z.va J.start.toBase)
    ((dist_comm _ _).trans Z.za) ((dist_comm _ _).trans W.za) hh.le

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma one_corner (J : Jump (outer X D s) e a p b q) (h : (a,p) ∈ openCorners X D s e) :
    (b,q) ∉ openCorners X D s e := by
  intro k
  obtain ⟨z,hz,Z⟩ := (mem_filter.mp h).2
  obtain ⟨w,_,W⟩ := (mem_filter.mp k).2
  exact G.low.not_ge ((J.opposite Z W).trans (G.single_le hz W.hz))

lemma corner_limit (e : ℝ) :
    2*(openCorners X D s e).card ≤ (openSteps X D s e).card := by
  have h : (openCorners X D s e).card ≤ (openSteps X D s e \ openCorners X D s e).card := by
    apply relation_bound (fun m n => Jump (outer X D s) e m.1 m.2 n.1 n.2)
    · rintro ⟨a,p⟩ hm
      obtain ⟨ha,hp,b,q,J⟩ := mem_jumps.mp (openCorners_sub hm)
      exact ⟨(b,q),mem_sdiff.mpr ⟨J.swap.mem (G.pin_partner ha J.start.toBase)
        (G.pin_partner hp J.finish.toBase),G.one_corner J hm⟩,J⟩
    intro m _ n _ o _ J K
    exact Prod.ext (J.swap.unique K.swap).1 (J.swap.unique K.swap).2
  have k : (openSteps X D s e \ openCorners X D s e).card + (openCorners X D s e).card =
      (openSteps X D s e).card := card_sdiff_add_card_eq_card openCorners_sub
  omega

lemma loss :
    2*distMult X s + 2*(unused X D s).card + missV X D s ≤
      2*X.card + 2*components X D + 2*(fixedHubs X D s).card := by
  have := G.raw_s (by norm_num : (1:ℝ)^2=1)
  have := G.corner_limit 1
  omega

lemma unused_lt : (unused X D s).card < components X D := by
  have := G.loss
  have := G.fixed_loss
  have := G.many
  omega

lemma savings (he : e^2=1) :
    distMult X s + (unused X D s).card + extrasD X D + missVV X D s e + missVR X D s e ≤
      X.card + isolatedD X D + (fixedHubs X D s).card := by
  have := G.refined_s he
  have := G.corner_limit e
  omega

end LowThird
end

section
structure LowSmall (X : Finset Pt) (D s t l : ℝ) : Prop extends LowThird X D s t where
  M : Minimal X l
  L : Thin D s l

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma smallGap : SmallGap X D s l := ⟨G.toTop,G.M,G.L.small⟩

lemma third_gap : t+l < D := by linarith only [G.low,G.L.fraction,G.gap]
lemma short : 2*l < s := by
  have h : 7*D < 10*s := by nlinarith only [G.pos,G.positive,G.strong_ratio]
  linarith only [G.L.fraction,h]

lemma shift : (3*s-D)*(D-s) < s^2-t^2 := by
  have := G.tpos
  linarith only [(sq_lt_sq₀ this.le (this.trans G.low).le).mpr G.low]

lemma strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2 := by
  rcases le_total l (D-s) with h|h
  · have ht : Real.sqrt 3 < 1.74 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hs : 70*D < 100*s := by nlinarith only [G.pos,G.positive,G.strong_ratio]
    have hn := mul_pos G.positive (sub_pos.mpr G.gap)
    have hi := mul_lt_mul_of_pos_right ht hn
    have hu : 0 ≤ (D-s-l)*(Real.sqrt 3*s-(D-s)-l) := by
      have hr : 1.7 < Real.sqrt 3 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
      exact mul_nonneg (sub_nonneg.mpr h)
        (by linarith only [mul_lt_mul_of_pos_right hr G.positive,h,hs,G.pos])
    linarith only [hu,G.shift,hi,hn]
  linarith only [G.L.small,G.shift,(sq_le_sq₀ (sub_nonneg.mpr G.gap.le) G.M.pos.le).mpr h]

lemma wide : l*D < s^2-t^2 := by
  have h : 707*D < 1000*s := by nlinarith only [G.pos,G.positive,G.strong_ratio]
  have hp := sub_pos.mpr G.gap
  rcases le_total (73*D) (100*s) with k|k
  · linarith only [G.shift,mul_lt_mul_of_pos_right G.L.fraction G.pos,
      mul_le_mul_of_nonneg_right k hp.le,mul_pos G.pos hp]
  have ht : l < 1.12*(D-s) := by
    by_contra! hh
    linarith only [G.L.linear,(sq_le_sq₀ (by positivity) G.M.pos.le).mpr hh,
      mul_le_mul_of_nonneg_left hh G.positive.le,mul_le_mul_of_nonneg_right k hp.le,mul_pos G.pos hp]
  linarith only [G.shift,mul_lt_mul_of_pos_right ht G.pos,mul_lt_mul_of_pos_right h hp,mul_pos G.pos hp]

lemma rest_forced (_ha : a ∈ X) (hb : b ∈ X) (hw : w ∈ rest X D) (hab : dist a b = D)
    (haw : dist a w = l) : dist w b = s :=
  G.next (rest_sub hw) hb (G.rest_limit hw hb)
    (by linarith only [G.third_gap,hab,haw,dist_triangle a w b])

lemma hub_fixed (ha : a ∈ hubs X D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    a ∈ fixedHubs X D s := by
  obtain ⟨b,hb,c,hc,hn,hab,hac⟩ := hub_pair ha
  exact mem_filter.mpr ⟨ha,b,c,w,G.toTop,hubs_X ha,hb,hc,hn,hab,hac,hw,
    G.rest_forced (hubs_X ha) hb hw hab haw,G.rest_forced (hubs_X ha) hc hw hac haw⟩

end LowSmall
end

section
namespace Top
variable (T : Top X D s)
include T

lemma partners_side (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (hy : y ∈ outer X D s)
    (hn : a ≠ y) (hay : dist a y ≤ s) : 0 < turn a b y * turn a c y := by
  have hv : a ∈ outer X D s := pin_outer (mem_pin ha hb hab)
  have hvb : b ∈ outer X D s := pin_outer (mem_pin' ha hb hab)
  have hvc : c ∈ outer X D s := pin_outer (mem_pin' ha hc hac)
  have hl := hay.trans_lt T.gap
  have hi := T.outer_held.general hv hvb hy (ne_of_length hab T.pos) hn
    (by rintro rfl;exact hl.ne hab)
  obtain ⟨e,he,h⟩ := dir_of_ne hi
  have k : Spin e a c y := by
    apply (T.outer_held.spin_or he hv hvc hy (ne_of_length hac T.pos) hn
      (by rintro rfl;exact hl.ne hac)).resolve_right
    intro hh
    have j := T.outer_mutual.incline_dir hv hvb hy hvc h hh ⟨b,hvb,hl.trans_eq hab.symm⟩
    rw [hab,hac] at j
    exact hl.not_ge (j.elim le_of_lt le_of_lt)
  exact signed_product he h k

lemma unequal_partners (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hn : b ≠ c)
    (hab : dist a b = D) (hac : dist a c = D) (hy : y ∈ outer X D s)
    (hne : a ≠ y) (hay : dist a y ≤ s) : dist y b ≠ dist y c := by
  intro h
  have hp := T.partners_side ha hb hc hab hac hy hne hay
  have ht := (diam_side hn hne hab hac rfl h.symm).2
  rw [turn_swap a b,turn_swap a c,neg_mul_neg,ht] at hp
  linarith only [hp,sq_nonneg (turn a y c)]

lemma tip_side (ha : a ∈ tipsD X D) (hb : b ∈ X) (hab : dist a b = D)
    (hy : y ∈ outer X D s) (hay : dist a y = s) : ∃ e, Step (outer X D s) e b y := by
  obtain ⟨e,c,B,L⟩ := T.follow (tipsD_sub ha) hy hay
  have he := tipsD_unique ha hb (outer_X B.right) hab (T.outer_D (tipsD_sub ha) B.toBase)
  exact ⟨e,he ▸ L⟩

lemma tip_limit (ha : a ∈ tipsD X D) (hb : b ∈ X) (hab : dist a b = D)
    (hy : y ∈ outer X D s) (hay : dist a y = s) : dist b y ≤ s := by
  obtain ⟨_,L⟩ := T.tip_side ha hb hab hy hay
  exact T.cap _ hb _ (outer_X hy) fun h =>
    T.outer_paired.no_side L (T.bar_base T.outer_held outer_X L.left hy h)

end Top

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma same (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l)
    (hb : b ∈ X) (hab : dist a b = D) : dist x b = D := by
  obtain ⟨c,hc,hxc⟩ := active_support hx
  by_contra hn
  have hac := (G.smallGap.shared hb (active_sub hc) (active_sub ha) (active_sub hx)
    hab hxc hax).resolve_right hn
  exact G.L.two_contacts G.high hac hax ((dist_comm _ _).trans hxc) hab
    (G.cap _ (active_sub hc) _ hb (G.no_triangle (active_sub ha) (active_sub hc) hb hac hab))
    (G.cap _ (active_sub hx) _ hb hn)

lemma tip (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l) : a ∈ tipsD X D := by
  refine mem_sdiff.mpr ⟨ha,fun h => ?_⟩
  obtain ⟨b,hb,c,hc,hn,hab,hac⟩ := hub_pair h
  exact G.no_four (active_sub ha) (active_sub hx) hb hc (ne_of_length hax G.M.pos) hn hab hac
    (G.same ha hx hax hb hab) (G.same ha hx hax hc hac)

end LowSmall
end

section
lemma cross_product_lower (hxy : dist x y = l) (hxa : dist x a = s) (hyb : dist y b = s)
    (hxb : dist x b ≤ t) (hya : dist y a ≤ t) : s^2-t^2 ≤ l*dist a b := by
  have ha := along_eq x y a
  have hb := along_eq x y b
  have he := coords_dist x y a b
  rw [hxy,hxa] at ha
  rw [hxy,hyb] at hb
  have hp := dist_nonneg.trans_eq hxy
  by_contra! h
  have ht : l*dist a b < along x y a - along x y b := by
    linarith only [ha,hb,h,sq_cap hxb,sq_cap hya]
  have hn := mul_nonneg hp (dist_nonneg (x := a) (y := b))
  rw [hxy,← mul_pow] at he
  linarith only [he,(sq_lt_sq₀ hn (hn.trans ht.le)).mpr ht,sq_nonneg (turn x y a-turn x y b)]

structure RimGap (X : Finset Pt) (D s t l : ℝ) : Prop extends Third X D s t where
  M : Minimal X l
  strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2
  wide : l*D < s^2-t^2

lemma LowSmall.rimGap (G : LowSmall X D s t l) : RimGap X D s t l :=
  ⟨G.toThird,G.M,G.strict_q,G.wide⟩

namespace RimGap
variable (K : RimGap X D s t l)
include K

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
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ t) : False := by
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
  linarith only [h₃,h₄,sq_cap hab,K.wide,mul_lt_mul_of_pos_left K.gap K.M.pos]

lemma rim_one (hx : x ∈ rim X D s) :
    (shell (unused X D s) x l).card ≤ 1 := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  apply card_le_one.mpr
  intro y hy z hz
  by_contra hn
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have h₁ := (K.projection hxy hxa (K.unused_le hy ha)).1
  have h₂ := (K.projection hxz hxa (K.unused_le hz ha)).1
  rw [along_commute] at h₁ h₂
  have hl := K.M.pos
  have hs := K.positive
  have he : Real.sqrt 3*s*l < along x a y+along x a z := by linarith only [h₁,h₂]
  have he' := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ Real.sqrt 3*s*l).trans he.le)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he'
  have hh := (sq_le_sq₀ hl.le dist_nonneg).mpr (K.M.le (rest_sub (unused_sub hy))
    (rest_sub (unused_sub hz)) hn)
  linarith only [he',cone_sq hxa hxy hxz,mul_le_mul_of_nonneg_left hh (sq_nonneg s)]

lemma rim_common (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    ∃ a ∈ X, dist x a = s ∧ dist y a = s := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  obtain ⟨_,b,hb,hyb⟩ := mem_active.mp (mem_rim.mp hy).2
  by_cases h : dist y a = s
  · exact ⟨a,ha,hxa,h⟩
  by_cases k : dist x b = s
  · exact ⟨b,hb,k,hyb⟩
  exact ((K.wide.trans_le' (mul_le_mul_of_nonneg_left
    (K.bound _ ha _ hb) K.M.pos.le)).not_ge (cross_product_lower hxy hxa hyb
    (K.cap_t (rim_subset hx) hb (lt_of_le_of_ne (K.rest_limit (rim_sub hx) hb) k))
    (K.cap_t (rim_subset hy) ha (lt_of_le_of_ne (K.rest_limit (rim_sub hy) ha) h)))).elim

end RimGap
end

section
lemma rim_projection_sum {P K : ℝ} (hl : 0 < l) (hs : 0 < s)
    (h : Real.sqrt 3*s*l < 2*P) (he : P^2+K^2=l^2*s^2) :
    2*P + 2*|K| ≤ (Real.sqrt 3+1)*s*l := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₁ : 1 < Real.sqrt 3 := by nlinarith only [hr,Real.sqrt_nonneg 3]
  apply le_of_mul_le_mul_left _ (mul_pos hs hl)
  linarith only [he,sq_nonneg (2*P-Real.sqrt 3*s*l),sq_nonneg (2*|K|-s*l),
    congrArg (fun w => s^2*l^2*w) hr,sq_abs K,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁.le) (mul_pos hs hl).le) (sub_nonneg.mpr h.le)]

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma gap_between (hab : dist a b = D) (hax : dist a x = l) (hxb : dist x b = D)
    (hay : dist a y = s) (hby : dist b y ≤ s) (hxy : dist x y ≤ t) : False := by
  have h := along_eq a x b
  have h' := along_eq a b y
  have k := coords a x b
  have hk := coords a x y
  have hd := coord_dot a x b y
  rw [hax,hab,hxb] at h
  rw [hab,hay] at h'
  rw [hax,hab] at k
  rw [hax,hay] at hk
  rw [hax] at hd
  obtain ⟨h₁,h₂⟩ := G.rimGap.projection hax hay hxy
  have hl := G.M.pos
  have hp := G.pos
  have hm : |turn a x b| ≤ l*D := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow]
    linarith only [k,sq_nonneg (along a x b)]
  have hn : turn a x b * turn a x y ≤ l*D*|turn a x y| :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  have hi := rim_projection_sum hl G.positive h₁ hk
  have hu : 0 < 2*D-l := by linarith only [G.short,G.gap,hl]
  have ha : D^2 ≤ 2*along a b y := by linarith only [h',sq_cap hby]
  linarith only [hd,hn,congrArg (fun u => along a x y*u) h,
    mul_le_mul_of_nonneg_left ha (sq_nonneg l),mul_le_mul_of_nonneg_left hi (sq_nonneg l),
    mul_lt_mul_of_pos_left h₂ (mul_pos hl hu),mul_le_mul_of_nonneg_right G.L.radical
      (mul_pos G.positive (sq_pos_of_pos hl)).le,mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos (sub_pos.mpr G.gap))]

lemma same_empty (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l) :
    shell (outer X D s) a s = ∅ := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  have hxb := G.same ha hx hax (active_sub hb) hab
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,hay⟩ := mem_shell.mp hy
  have hby := G.tip_limit (G.tip ha hx hax) (active_sub hb) hab hy hay
  have hxy := G.cap _ (active_sub hx) _ (outer_X hy) (fun h =>
    G.gap.ne (hay.symm.trans (by
      have he := tipsD_unique (G.tip hx ha ((dist_comm _ _).trans hax))
        (active_sub hb) (outer_X hy) hxb h
      rw [← he,hab])))
  have hh := G.unequal_partners (active_sub hb) (active_sub ha) (active_sub hx)
    (ne_of_length hax G.M.pos) ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hxb)
    hy (by rintro rfl;exact G.gap.ne (hay.symm.trans hab)) hby
  rw [dist_comm y a,dist_comm y x,hay] at hh
  exact G.gap_between hab hax hxb hay hby
    (G.cap_t (active_sub hx) (outer_X hy) (lt_of_le_of_ne hxy (Ne.symm hh)))

end LowSmall
end

section
lemma turn_bound (hxa : dist x a = l) (hxb : dist x b = s) :
    |turn x a b| ≤ l*s := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (dist_nonneg.trans_eq hxa)
    (dist_nonneg.trans_eq hxb))).mp
  have h := coords x a b
  rw [hxa,hxb] at h
  rw [sq_abs,mul_pow]
  linarith only [h,sq_nonneg (along x a b)]

lemma Thin.no_common (L : Thin D s l) (hab : dist a b = D) (haw : dist a w = l)
    (hwb : dist w b = s) (hay : dist a y = s) (hby : dist b y ≤ s)
    (hwy : dist w y = s) : False := by
  have hwa := (dist_comm _ _).trans haw
  have h := along_eq w a b
  have h' := along_eq w b y
  have k := coords w a b
  have hk := along_eq w a y
  have hd := coord_dot w a b y
  rw [hwa,hwb,hab] at h
  rw [hwb,hwy] at h'
  rw [hwa,hwb] at k
  rw [hwa,hwy,hay] at hk
  rw [hwa] at hd
  have hl := L.short
  have hs := L.positive
  have hp : 0 < Real.sqrt 3*s*l := by positivity
  have he : Real.sqrt 3*s*l ≤ -(2*along w a b) := by linarith only [L.small,h]
  have hi := (sq_le_sq₀ hp.le (hp.le.trans he)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hi
  have hm : 2*|turn w a b| ≤ l*s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs,mul_pow]
    linarith only [hi,k]
  have hj := mul_le_mul hm (turn_bound hwa hwy) (abs_nonneg _) (mul_pos hl hs).le
  rw [mul_assoc,← abs_mul] at hj
  have hh : s^2 ≤ 2*along w b y := by linarith only [h',sq_cap hby]
  linarith only [hd,congrArg (fun u => along w a b*u) hk,hj,le_abs_self (turn w a b*turn w a y),
    mul_le_mul_of_nonneg_left hh (sq_nonneg l),mul_pos (hp.trans_le he) (sq_pos_of_pos hl)]

namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma side (ha : a ∈ tipsD X D) (hb : b ∈ X) (hab : dist a b = D)
    (hw : w ∈ rest X D) (haw : dist a w = l)
    (hy : y ∈ outer X D s) (hay : dist a y = s) :
    0 < turn a b y * turn a b w := by
  have hwb := G.rest_forced (active_sub (tipsD_sub ha)) hb hw hab haw
  apply lt_of_not_ge
  intro ht
  have hh : 2*s-D ≤ dist w y :=
    (toward_lower G.pos G.positive G.gap hab hay ((dist_comm b w).trans hwb) ht).trans_eq (dist_comm _ _)
  exact G.L.no_common hab haw hwb hay (G.tip_limit ha hb hab hy hay)
    (G.next (rest_sub hw) (outer_X hy) (G.rest_limit hw (outer_X hy)) (G.low.trans_le hh))

lemma tip_one (ha : a ∈ tipsD X D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    (shell (outer X D s) a s).card ≤ 1 := by
  obtain ⟨b,hb,hab⟩ := active_support (tipsD_sub ha)
  have hv : a ∈ outer X D s := pin_outer (tipsD_sub ha)
  have ht : b ∈ outer X D s := pin_outer hb
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hay⟩ := mem_shell.mp hy
  obtain ⟨hz,haz⟩ := mem_shell.mp hz
  obtain ⟨e,L⟩ := G.tip_side ha (active_sub hb) hab hy hay
  obtain ⟨f,K⟩ := G.tip_side ha (active_sub hb) hab hz haz
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (K.sign.trans L.sign.symm) with rfl|rfl
  · exact L.unique K
  have h₁ := (L.side hv (ne_of_length hab G.pos).symm (ne_of_length hay G.positive).symm).rot.rot
  have h₂ := (K.side hv (ne_of_length hab G.pos).symm (ne_of_length haz G.positive).symm).rot.rot
  have hh := transfer_sign L.sign h₁ (G.side ha (active_sub hb) hab hw haw hy hay)
  have hj := transfer_sign K.sign h₂ (G.side ha (active_sub hb) hab hw haw hz haz)
  rw [neg_mul,neg_pos] at hj
  exact (hh.asymm hj).elim

end LowSmall
end

section
namespace LowSmall
variable (G : LowSmall X D s t l)
include G

lemma pin_two (ha : a ∈ active X D) : (shell (active X D) a l).card ≤ 2 := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  exact circles_bound (ne_of_length hab G.pos)
    (fun _ hx => (mem_shell.mp hx).2) (fun _ hx =>
      (dist_comm _ _).trans (G.same ha (shell_sub hx) (mem_shell.mp hx).2 (active_sub hb) hab))

lemma pin_spend (ha : a ∈ active X D) :
    (shell (active X D) a l).card + 2*(shell (rest X D) a l).card +
    2*(shell (outer X D s) a s).card + 2*(if a ∈ fixedHubs X D s then 1 else 0) ≤ 4 := by
  have h := G.smallGap.one ha
  by_cases he : (shell (active X D) a l).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hx,hax⟩ := mem_shell.mp hx
    have hn : a ∉ fixedHubs X D s := fun k => (mem_sdiff.mp (G.tip ha hx hax)).2 (fixed_sub k)
    rw [G.same_empty ha hx hax,card_empty,if_neg hn]
    have := G.pin_two ha
    omega
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  by_cases hn : a ∈ fixedHubs X D s
  · rw [G.vacant hn,card_empty,if_pos hn]
    omega
  rw [if_neg hn]
  by_cases hk : (shell (rest X D) a l).Nonempty
  · obtain ⟨w,hw⟩ := hk
    obtain ⟨hw,haw⟩ := mem_shell.mp hw
    have hv : a ∈ tipsD X D := mem_sdiff.mpr ⟨ha,fun k => hn (G.hub_fixed k hw haw)⟩
    have := G.tip_one hv hw haw
    omega
  rw [not_nonempty_iff_eq_empty.mp hk,card_empty]
  have := G.outer_s ha
  omega

lemma pin_cost :
    distMult (active X D) l + betweenCount (active X D) (rest X D) l +
      (fixedHubs X D s).card ≤ missV X D s := by
  have h := sum_le_sum (s:=active X D) (fun _ ha => G.pin_spend ha)
  have hh : fixedHubs X D s ⊆ active X D := fixed_sub.trans hubs_pin
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hh,sum_const,smul_eq_mul] at h
  have k := between_self (active X D) G.M.pos
  unfold missV betweenCount at *
  omega

lemma pin_saving :
    distMult (active X D) l + betweenCount (active X D) (rest X D) l +
      2*(unused X D s).card + 2 + (hubs X D).card ≤
      (active X D).card + (fixedHubs X D s).card := by
  have := G.pin_cost
  have := G.loss
  have := G.many
  have := G.hub_bound
  omega

lemma rest_min :
    (rim X D s).card + 3*(unused X D s).card + 3 ≤ distMult (rest X D) l := by
  have hh := split_mult (X:=X) (V:=active X D) active_sub G.M.pos
  have he := card_rest X D
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  have hl := card_le_card (show fixedHubs X D s ⊆ hubs X D from fixed_sub)
  have hk := G.pin_saving
  have hn := G.M.many G.toTop
  unfold rest at *
  omega

end LowSmall
end

section
lemma short_chord_side (hl : 0 < l) (hxy : dist x y = l)
    (hxa : dist x a = s) (hya : dist y a = s) (hza : dist z a ≤ s)
    (hn : x ≠ z) (hyz : l ≤ dist y z) : 0 < turn x y a*turn x y z := by
  have h := along_eq x y a
  have k := along_eq x y z
  have hh := along_eq x a z
  have hv := coord_dot x y a z
  rw [hxy,hxa,hya] at h
  rw [hxy] at k hv
  rw [hxa,dist_comm a z] at hh
  have h₁ : 2*along x y z ≤ dist x z^2 := by linarith only [k,(sq_le_sq₀ hl.le dist_nonneg).mpr hyz]
  have h₂ : dist x z^2 ≤ 2*along x a z := by linarith only [hh,sq_cap hza]
  linarith only [hv,congrArg (fun u => u*along x y z) h,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg l),mul_le_mul_of_nonneg_left h₂ (sq_nonneg l),
    mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos (dist_pos.mpr hn))]

namespace RimGap
variable (K : RimGap X D s t l)
include K

lemma rim_side (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    ∃ e, Step (rim X D s) e x y := by
  obtain ⟨a,ha,hxa,hya⟩ := K.rim_common hx hy hxy
  have h (z) (hz : z ∈ rim X D s) (hxz : x ≠ z) (hyz : y ≠ z) :=
    short_chord_side K.M.pos hxy hxa hya (K.rest_limit (rim_sub hz) ha) hxz
      (K.M.le (rim_subset hy) (rim_subset hz) hyz)
  rcases le_total 0 (turn x y a) with he|he
  · exact ⟨1,K.rim_held,by norm_num,hx,hy,ne_of_length hxy K.M.pos,
      fun z hz hxz hyz => by simpa [Spin] using pos_of_mul_pos_right (h _ hz hxz hyz) he⟩
  exact ⟨-1,K.rim_held,by norm_num,hx,hy,ne_of_length hxy K.M.pos,
    fun z hz hxz hyz => by simpa [Spin] using neg_of_mul_pos_right (h _ hz hxz hyz) he⟩

lemma rim_two (hx : x ∈ rim X D s) : (shell (rim X D s) x l).card ≤ 2 := by
  have h : (shell (rim X D s) x l).card ≤ (({1,-1} : Finset ℝ)).card := by
    apply relation_bound (fun y e => Step (rim X D s) e x y)
    · intro y hy
      obtain ⟨e,F⟩ := K.rim_side hx (shell_sub hy) (mem_shell.mp hy).2
      exact ⟨e,by simpa only [mem_insert,mem_singleton] using sq_eq_one_iff.mp F.sign,F⟩
    intro _ _ _ _ _ _ F G
    exact F.unique G
  exact h.trans (by rw [card_pair (by norm_num : (1:ℝ) ≠ -1)])

lemma rim_min : distMult (rim X D s) l ≤ (rim X D s).card := by
  have := cap_mult K.M.pos (fun _ hx => K.rim_two hx)
  omega

lemma close_unique (hy : y ∈ X) (hz : z ∈ X) (hxa : dist x a = s)
    (hxy : dist x y = l) (hxz : dist x z = l) (hya : dist y a ≤ t) (hza : dist z a ≤ t) :
    y = z := by
  by_contra hn
  have h₁ := (K.projection hxy hxa hya).1
  have h₂ := (K.projection hxz hxa hza).1
  rw [along_commute] at h₁ h₂
  have hl := K.M.pos
  have hs := K.positive
  have he : Real.sqrt 3*s*l < along x a y+along x a z := by linarith only [h₁,h₂]
  have he' := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ Real.sqrt 3*s*l).trans he.le)).mpr he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he'
  have hh := (sq_le_sq₀ hl.le dist_nonneg).mpr (K.M.le hy hz hn)
  linarith only [he',cone_sq hxa hxy hxz,mul_le_mul_of_nonneg_left hh (sq_nonneg s)]

end RimGap
end

section
namespace RimGap
variable (K : RimGap X D s t l)
include K

lemma inherit_support (hx : x ∈ unused X D s) (_hy : y ∈ rim X D s)
    (ha : a ∈ X) (hya : dist y a = s) (hxy : dist x y = l)
    (hz : z ∈ rim X D s) (hyz : dist y z = l) : dist z a = s := by
  apply K.next (rim_subset hz) ha (K.rest_limit (rim_sub hz) ha)
  exact lt_of_not_ge (fun h => (mem_sdiff.mp hx).2
    ((K.close_unique (unused_subset hx) (rim_subset hz) hya ((dist_comm _ _).trans hxy) hyz
      (K.unused_le hx ha) h).symm ▸ hz))

lemma rim_five (hx : x ∈ unused X D s) : (shell (rim X D s) x l).card ≤ 5 := by
  by_contra! h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (shell (rim X D s) x l).card by omega)
  have hv := shell_sub hy
  obtain ⟨_,a,ha,hya⟩ := mem_active.mp (mem_rim.mp hv).2
  have hxy := (mem_shell.mp hy).2
  have he := K.M.degree (show rim X D s ⊆ X from rim_subset) x
  have hh := K.M.hexagon rim_subset hy (by omega)
  let C := shell (rim X D s) y l ∩ shell (rim X D s) x l
  have hn : x ≠ a := by
    rintro rfl
    have hl := (K.M.first _ K.realized).trans_lt K.lt
    exact hl.ne (hxy.symm.trans ((dist_comm _ _).trans hya))
  have hi : (insert y C).card ≤ 2 := by
    apply circles_bound hn (r:=l) (s:=s)
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hxy
      exact (mem_shell.mp (mem_inter.mp hz).2).2
    intro z hz
    rw [dist_comm]
    rcases mem_insert.mp hz with rfl|hz
    · exact hya
    obtain ⟨hz,hyz⟩ := mem_shell.mp (mem_inter.mp hz).1
    exact K.inherit_support hx hv ha hya hxy hz hyz
  rw [card_insert_of_notMem (fun hz =>
    (ne_of_length (mem_shell.mp (mem_inter.mp hz).1).2 K.M.pos) rfl)] at hi
  omega

end RimGap

lemma split_rest (X : Finset Pt) (D s : ℝ) (hl : 0 < l) :
    distMult (rest X D) l = distMult (rim X D s) l + distMult (unused X D s) l +
      betweenCount (unused X D s) (rim X D s) l := by
  rw [between_comm]
  exact split_mult rim_sub hl

lemma LowSmall.two_unused (G : LowSmall X D s t l) : 2 ≤ (unused X D s).card := by
  by_contra! hh
  have hm := G.rest_min
  have h := bound_between (fun _ hx => G.rimGap.rim_five hx)
  have hv := G.rimGap.rim_min
  have he : distMult (unused X D s) l = 0 := empty_mult G.M.pos
    (fun _ hx _ hy h => ne_of_length h G.M.pos (card_le_one.mp (show (unused X D s).card ≤ 1 by omega) _ hx _ hy))
  rw [split_rest X D s G.M.pos,he] at hm
  omega

lemma LowSmall.broad (G : LowSmall X D s t l) : Broad X D s t :=
  ⟨G.toThird,lt_of_le_of_lt G.two_unused G.unused_lt⟩

lemma LowThird.no_fixed_two (G : LowThird X D s t) (h : components X D ≤ 2) :
    fixedHubs X D s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨b,c,z,F⟩ := (mem_filter.mp ha).2
  obtain ⟨l,M⟩ := G.minimal
  have K : LowSmall X D s t l := ⟨G,M,F.thin.smaller M.pos (M.le F.xa F.xz F.az)⟩
  exact (Nat.not_succ_le_self 2) (K.broad.width.trans h)
end

end
end
end Erdos132.First
