import Mathlib
import Conjectures.Erdos.P132.Finite12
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
lemma positive_axis (hn : a ≠ b) (p : Pt) : ∃ F : Ruler a b, 0 ≤ F.v p := by
  let F := ruler hn
  rcases le_total 0 (F.v p) with h|h
  · exact ⟨F,h⟩
  exact ⟨⟨F.u,fun x => -F.v x,F.left,F.right,by simp [F.start],by simp [F.finish],
    fun x y => by rw [F.metric];ring⟩,neg_nonneg.mpr h⟩

structure PairedGap (D s : ℝ) (a b p q : Pt) : Prop where
  pos : 0 < s
  gap : s < D
  ne : a ≠ b
  ap : dist a p = D
  bq : dist b q = D
  aq : dist a q = s
  bp : dist b p = s
  ab : dist a b ≤ s
  pq : dist p q ≤ s

namespace PairedGap
variable (J : PairedGap D s a b p q)
include J

lemma coordinates (F : Ruler a b) :
    0 < F.u p ∧ F.u q = -F.u p ∧ F.v q = F.v p ∧
    4*(dist a b/2)*F.u p = D^2-s^2 ∧ 2*F.u p = dist p q ∧
    (F.v p)^2 + (dist a b/2-F.u p)^2=s^2 ∧ 3*s^2 ≤ 4*(F.v p)^2 := by
  have hs := J.pos
  have hl := dist_pos.mpr J.ne
  have h₁ := F.difference p
  have h₂ := F.difference q
  rw [J.ap,J.bp] at h₁
  rw [J.aq,J.bq] at h₂
  have hp : 0 < F.u p := pos_of_mul_pos_right
    (h₁ ▸ sub_pos.mpr ((sq_lt_sq₀ hs.le (hs.trans J.gap).le).mpr J.gap)) (by positivity)
  have hq : F.u q = -F.u p := mul_left_cancel₀ hl.ne'
    (by linarith only [h₁,h₂] : dist a b*F.u q=dist a b*(-F.u p))
  have h₃ := F.metric b p
  have h₄ := F.metric a q
  rw [J.bp,F.right,F.finish] at h₃
  rw [J.aq,F.left,F.start,hq] at h₄
  have h₅ := F.metric p q
  rw [hq] at h₅
  have hx : 2*F.u p ≤ s := by
    apply (sq_le_sq₀ (by positivity) hs.le).mp
    linarith only [h₅,sq_cap J.pq,sq_nonneg (F.v p-F.v q)]
  have hv : 3*s^2 ≤ 4*(F.v p)^2 := by
    linarith only [h₃,mul_nonneg (show 0 ≤ s-dist a b+2*F.u p by linarith only [J.ab,hp])
      (show 0 ≤ s+dist a b-2*F.u p by linarith only [hx,hl])]
  have he : F.v q = F.v p := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show F.v q^2=F.v p^2 by linarith only [h₃,h₄]) with h|h
    · exact h
    rw [h] at h₅
    linarith only [h₅,hv,sq_cap J.pq,sq_pos_of_pos hs,sq_nonneg (F.u p)]
  refine ⟨hp,hq,he,by linarith only [h₁],?_,by linarith only [h₃],hv⟩
  rw [he] at h₅
  exact (sq_eq_sq₀ (by positivity) dist_nonneg).mp (by linarith only [h₅])

lemma product : dist a b * dist p q = D^2-s^2 := by
  obtain ⟨_,_,_,h,h',_⟩ := J.coordinates (ruler J.ne)
  rw [← h']
  linarith only [h]

lemma ratio (hza : dist z a = s) (hzb : dist z b = s) (hzp : dist z p ≤ s)
    (hxp : dist x p = s) (hxq : dist x q = s) (hxa : dist x a ≤ s) :
    12*(s^2-dist z x^2) ≤ 7*(D^2-s^2) := by
  obtain ⟨F,hp⟩ := positive_axis J.ne p
  obtain ⟨h,hq,hv,hd,hl,he,hh⟩ := J.coordinates F
  have hs := J.pos
  have h₀ := sq_pos_of_pos hs
  have hh' := dist_pos.mpr J.ne
  have h₁ := F.midpoint J.ne (hza.trans hzb.symm)
  have h₂ := F.metric z a
  rw [F.left,F.start,h₁,hza] at h₂
  have h₃ := F.metric x p
  have h₄ := F.metric x q
  rw [hxp] at h₃
  rw [hxq,hq,hv] at h₄
  have hx : F.u x = 0 :=
    (mul_eq_zero.mp (show F.u x*F.u p=0 by linarith only [h₃,h₄])).resolve_right h.ne'
  rw [hx] at h₃
  have hz : 0 < F.v z := by
    by_contra! hn
    have k := F.metric z p
    rw [h₁] at k
    linarith only [hh,h₂,k,sq_cap hzp,sq_cap J.ab,h₀,sq_nonneg (F.u p),
      mul_nonpos_of_nonpos_of_nonneg hn hp]
  have hk : 0 < F.v p-F.v x := by
    by_contra! hn
    have k := F.metric x a
    rw [F.left,F.start,hx] at k
    have hf : 2*F.u p ≤ s := hl.trans_le J.pq
    linarith only [hh,h₃,k,sq_cap hxa,(sq_le_sq₀ (by positivity) hs.le).mpr hf,h₀,
      sq_nonneg (dist a b),mul_nonpos_of_nonneg_of_nonpos hp hn]
  have hu : 0 < F.v p := hp.lt_of_ne (by intro g;rw [← g] at hh;linarith only [hh,h₀])
  have hi := double_base (show 0 < dist a b/2 by positivity) h
    (by linarith only [J.ab] : 2*(dist a b/2) ≤ s) (hl.trans_le J.pq) hz hk hu he
    (by linarith only [h₂]) (by linarith only [h₃]) hd
  rw [F.metric,h₁,hx]
  linarith only [hi]

end PairedGap
end

section
namespace JoinS
variable (J : JoinS X D s e z a b) (G : HighRay X D s t)
include J G

lemma angled (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : turn z a x ≠ 0 := by
  intro h
  have hua := G.base_pin B
  have hux := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left))
  obtain ⟨hd,_⟩ := G.collapse J.za hzx hua hux h
    (G.acute J.ha (last_X hx) (G.lt.le.trans_eq J.za.symm) hzx.ge)
  have h₁ := along_eq z a u
  rw [J.za,hd,dist_comm a u,hua] at h₁
  have h₂ : along z a u = -s*(D-s) := by linarith only [h₁]
  have h₃ := coords z a u
  rw [J.za,hd,h₂] at h₃
  have h₄ : turn z a u = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h₃]
  have h₅ := coord_dot z a u b
  rw [h₂,h₄,J.za] at h₅
  have hp : along z u b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos G.positive)
    rw [← h₅,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr G.positive.le) (sub_pos.mpr G.gap).le)
      (G.acute J.ha J.hb (G.lt.le.trans_eq J.za.symm) (G.lt.le.trans_eq J.zb.symm))
  have hr := along_eq z u b
  rw [J.zb,hd] at hr
  linarith only [hr,hp,sq_cap hub,sq_pos_of_pos (sub_pos.mpr G.gap)]

lemma toward (hx : x ∈ X) (hzx : dist z x = t) (hn : turn z a x ≠ 0)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    Spin e z a x := by
  refine (spin_cases J.sign hn).resolve_right ?_
  intro h
  have H := MidRay.of J.sign h J.front (G.acute hx J.ha hzx.ge (G.lt.le.trans_eq J.za.symm))
    (G.acute hx J.hb hzx.ge (G.lt.le.trans_eq J.zb.symm))
  exact (G.s_center H.rev (active_sub B.left) J.hb J.za (G.base_pin B)
    (G.lt.le.trans_eq J.zb.symm) hzx.ge hub hux (G.rest_limit J.hz (active_sub B.left))).2.ne J.zb

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : Spin e z a x :=
  J.toward G (last_X hx) hzx (J.angled G hx hzx B hub) B hub
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end JoinS

structure SlotInner (X : Finset Pt) (D s t e : ℝ) (z a b p q : Pt) : Prop
    extends HighRay X D s t where
  hz : z ∈ lastLayer X D s
  joined : JoinS X D s e z a b
  skip : Jump (outer X D s) e a b p q

namespace SlotInner
variable (J : SlotInner X D s t e z a b p q)
include J

lemma rev : SlotInner X D s t (-e) z b a q p :=
  ⟨J.toHighRay,J.hz,J.joined.rev,J.skip.rev⟩

lemma pin : Base (active X D) p a :=
  ((J.base_outer J.joined.va).mp J.skip.start.toBase).flip

lemma edge_cap : dist p b ≤ s := by
  apply J.cap _ (active_sub J.pin.left) _ J.joined.hb
  intro h
  exact J.skip.not_bp ((J.base_outer J.pin.left).mpr
    (J.pin_base (active_sub J.pin.left) J.joined.hb h))

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z a x :=
  J.joined.aim J.toHighRay hx hzx J.pin J.edge_cap

lemma inward (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : MidRay e z a x b :=
  ⟨J.joined.sign,J.aim hx hzx,spin_neg.mp (J.rev.aim hx hzx),J.joined.front,
    J.acute J.joined.ha J.joined.hb (J.lt.le.trans_eq J.joined.za.symm)
      (J.lt.le.trans_eq J.joined.zb.symm)⟩

lemma paired (hpb : dist p b = s) (hqa : dist q a = s) :
    PairedGap D s a b p q := by
  refine ⟨J.positive,J.gap,J.joined.ne,J.base_pin J.pin.flip,J.base_pin J.rev.pin.flip,
    (dist_comm _ _).trans hqa,(dist_comm _ _).trans hpb,J.joined.limit,?_⟩
  apply J.cap _ (active_sub J.pin.left) _ (active_sub J.rev.pin.left)
  intro h
  exact J.outer_paired.no_side J.skip.other (J.bar_base J.outer_held outer_X (pin_outer J.pin.left)
    (pin_outer J.rev.pin.left) h)

lemma hit (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (hpb : dist p b = s) : dist p x = s := by
  have H := J.inward hx hzx
  have hl := J.mixed J.joined.ha (active_sub J.pin.left) J.joined.xz
    (J.base_pin J.pin.flip) ((dist_comm _ _).trans J.joined.za)
  rw [dist_comm] at hl
  have hn := (active_ne_rest J.pin.left J.joined.hz).symm
  have h₁ := J.s_cast J.joined.za (J.base_pin J.pin)
  have h₂ := ray_below J.positive H.span.ac J.joined.zb.le (hl.trans J.lt.le) hpb.ge
  refine J.next (active_sub J.pin.left) (last_X hx)
    ((dist_comm _ _).trans_le (J.rest_limit (last_rest hx) (active_sub J.pin.left)))
    (H.force J.tpos (by linarith only [hl,J.tpos]) ?_ ?_ hzx.ge hn hl le_rfl)
  · linarith only [h₁,(sq_le_sq₀ J.tpos.le J.positive.le).mpr J.lt.le]
  by_cases h : rayProj z p b ≤ 0
  · linarith only [mul_nonpos_of_nonneg_of_nonpos J.tpos.le h,sq_nonneg (dist z p)]
  linarith only [h₂,mul_le_mul_of_nonneg_right J.lt.le (le_of_not_ge h)]

lemma leaf (hpb : dist p b = s) : (shell (lastLayer X D s) z t).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  by_contra hn
  rcases spin_cases J.joined.sign (J.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact J.shadow J.hz J.joined.ha hx hy J.joined.za hzx hzy J.pin (J.hit hy hzy hpb)
      (J.aim hx hzx) k J.joined.sign
  exact J.shadow J.hz J.joined.ha hy hx J.joined.za hzy hzx J.pin (J.hit hx hzx hpb)
    (J.aim hy hzy) k J.joined.sign

lemma squeeze (hpb : dist p b = s) (hqa : dist q a = s)
    (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    12*(s^2-t^2) ≤ 7*(D^2-s^2) := by
  have h := (J.paired hpb hqa).ratio J.joined.za J.joined.zb
    (J.rest_limit J.joined.hz (active_sub J.pin.left))
    ((dist_comm _ _).trans (J.hit hx hzx hpb)) ((dist_comm _ _).trans (J.rev.hit hx hzx hqa))
    (J.rest_limit (last_rest hx) J.joined.ha)
  rwa [hzx] at h

end SlotInner
end

section
def tDegree (X : Finset Pt) (D s t : ℝ) (z : Pt) := (shell (lastLayer X D s) z t).card

lemma tDegree_pos : 0 < tDegree X D s t z ↔ ∃ x ∈ lastLayer X D s, dist z x = t := by
  simp [tDegree,card_pos,Finset.Nonempty]

def nodes (X : Finset Pt) (D s t : ℝ) (z : Pt) := min 2 (tDegree X D s t z)

def forkCost (X : Finset Pt) (D s t : ℝ) (z : Pt) := max 1 (nodes X D s t z)

lemma nodes_le (X : Finset Pt) (D s t : ℝ) (z : Pt) : nodes X D s t z ≤ 2 := min_le_left _ _

lemma fork_le (X : Finset Pt) (D s t : ℝ) (z : Pt) : forkCost X D s t z ≤ 2 :=
  max_le (by decide) (nodes_le _ _ _ _ _)

structure BandMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop
    extends Reach X D s t e z a b where
  jump : ∃ p q, Jump (outer X D s) e a b p q
  second : 0 < tDegree X D s t z ∨
    ∃ x ∈ X, dist z x = t ∧ MidRay e z x a b ∧
      ∀ p q, Jump (outer X D s) e a b p q → dist p x ≤ s

def OpenMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop :=
  z ∈ lastLayer X D s ∧ JoinS X D s e z a b ∧ 0 < tDegree X D s t z

namespace BandMark
variable (F : BandMark X D s t e z a b)
include F

lemma pin (J : Jump (outer X D s) e a b p q) : Base (active X D) p a :=
  ((F.base_outer F.va).mp J.start.toBase).flip

lemma cap_edge (J : Jump (outer X D s) e a b p q) : dist p b ≤ s := by
  have B := F.pin J
  exact F.cap _ (active_sub B.left) _ F.xb fun h =>
    J.not_bp ((F.base_outer B.left).mpr (F.pin_base (active_sub B.left) F.xb h))

lemma joined (J : Jump (outer X D s) e a b p q)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : dist y b = s) :
    dist p b = s ∧ 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have B := F.pin J
  have hpb := F.cap_edge J
  rcases F.second with h|⟨x,hx,hzx,H,h⟩
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    rcases F.division hx hzx with H|H
    · have hn := F.locked H hx hzx hy hya (F.lt.le.trans_eq hyb.symm)
      subst y
      exact (F.lt.ne (F.zb.symm.trans hyb)).elim
    exact ⟨(F.outside H hx hzx B hpb).2,F.ratio (last_X hx) hzx H B hpb
      ((dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub B.left)))⟩
  exact ⟨(F.s_center H.rev (active_sub B.left) F.xb F.za (F.base_pin B) F.zb.ge hzx.ge
      hpb (h _ _ J) (F.rest_limit (last_rest F.hz) (active_sub B.left))).1,
    F.ratio hx hzx H B hpb (h _ _ J)⟩

lemma thin (J : Jump (outer X D s) e a b p q) (h : t ≤ dist p b) :
    forkCost X D s t z ≤ 1 :=
  max_le le_rfl ((min_le_right _ _).trans (F.leaf (F.pin J) h (F.cap_edge J)))

lemma opposite (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b)
    (K : BandMark X D s t (-e) w b a) : False := by
  obtain ⟨hy,H,h⟩ := E
  obtain ⟨x,hx,hyx⟩ := tDegree_pos.mp h
  have L : SlotInner X D s t e y a b p q := ⟨F.toHighRay,hy,H,J⟩
  obtain ⟨hpb,h₁⟩ := F.joined J hy H.za H.zb
  have hqa := (K.joined J.rev hy H.zb H.za).1
  exact h₁.not_ge (L.squeeze hpb hqa hx hyx)

end BandMark
end

section
def flagN (P : Prop) : ℕ := if P then 1 else 0

lemma flagN_of {P : Prop} (h : P) : flagN P = 1 := if_pos h
lemma flagN_off {P : Prop} (h : ¬P) : flagN P = 0 := if_neg h
lemma flagN_le (P : Prop) : flagN P ≤ 1 := by unfold flagN;split <;> decide

lemma marked_sum {α : Type*} (C : Finset α) (P : α → Prop) (w : α → ℕ)
    (h : ∀ ⦃x y⦄, P x → P y → x = y) :
    (∑ z ∈ C, if P z then w z else 0) = 0 ∨
    ∃ z, P z ∧ (∑ u ∈ C, if P u then w u else 0) = w z := by
  by_cases k : ∃ z ∈ C, P z
  · obtain ⟨z,hz,H⟩ := k
    refine .inr ⟨z,H,?_⟩
    rw [sum_eq_single_of_mem z hz,if_pos H]
    exact fun x _ hn => if_neg (fun hx => hn (h hx H))
  exact .inl (sum_eq_zero fun z hz => if_neg (fun H => k ⟨z,hz,H⟩))

def bandWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if BandMark X D s t e z a b then forkCost X D s t z else 0

def openWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if OpenMark X D s t e z a b then nodes X D s t z else 0

def thirdWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if ThirdMark X D s t e z a b then 2 else 0

def jumpWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  thirdWeight X D s t e a b z + openWeight X D s t e a b z +
    bandWeight X D s t e a b z + bandWeight X D s t (-e) b a z

def bandSum (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, bandWeight X D s t e a b z

lemma bandSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    bandSum X D s t e a b = 0 ∨ ∃ z, BandMark X D s t e z a b ∧
      bandSum X D s t e a b = forkCost X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.toReach

lemma openSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    (∑ z ∈ lastLayer X D s, openWeight X D s t e a b z) = 0 ∨
    ∃ z, OpenMark X D s t e z a b ∧
      (∑ u ∈ lastLayer X D s, openWeight X D s t e a b u) = nodes X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.2.1.uniq K.2.1

lemma thirdSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    (∑ z ∈ lastLayer X D s, thirdWeight X D s t e a b z) = 0 ∨
    ∃ z, ThirdMark X D s t e z a b ∧
      (∑ u ∈ lastLayer X D s, thirdWeight X D s t e a b u) = 2 :=
  marked_sum _ _ _ fun _ _ F K => F.unique (unused_last K.hz) K.za.ge K.zb.ge

lemma jumpWeight_rev (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :
    jumpWeight X D s t (-e) b a z = jumpWeight X D s t e a b z := by
  have h₁ : ThirdMark X D s t (-e) z b a ↔ ThirdMark X D s t e z a b :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  have h₂ : OpenMark X D s t (-e) z b a ↔ OpenMark X D s t e z a b := by
    unfold OpenMark
    exact and_congr_right fun _ => and_congr ⟨fun H => by simpa using H.rev,fun H => H.rev⟩ .rfl
  simp only [jumpWeight,thirdWeight,openWeight,h₁,h₂,neg_neg]
  omega

lemma bandSum_limit (J : Jump (outer X D s) e a b p q) :
    bandSum X D s t e a b ≤ flagN (a ∈ active X D) + flagN (dist p b < t) := by
  rcases bandSum_cases X D s t e a b with h|⟨z,F,h⟩
  · rw [h];exact Nat.zero_le _
  rw [h,flagN_of F.va]
  rcases lt_or_ge (dist p b) t with k|k
  · rw [flagN_of k]
    exact fork_le _ _ _ _ _
  exact (F.thin J k).trans (Nat.le_add_right _ _)

lemma BandMark.open_limit (F : BandMark X D s t e z a b)
    (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b) :
    nodes X D s t y + forkCost X D s t z ≤ 2 := by
  have H : SlotInner X D s t e y a b p q := ⟨F.toHighRay,E.1,E.2.1,J⟩
  have h := (F.joined J E.1 E.2.1.za E.2.1.zb).1
  exact Nat.add_le_add ((min_le_right _ _).trans (H.leaf h)) (F.thin J (F.lt.le.trans_eq h.symm))
end

section
namespace ThirdMark
variable (H : ThirdMark X D s t e z a b)
include H

lemma no_band : bandSum X D s t e a b = 0 := by
  apply (bandSum_cases X D s t e a b).resolve_right
  rintro ⟨y,F,_⟩
  have h := H.unique F.hz F.za' F.zb.ge
  subst y
  exact H.lt.ne (H.za.symm.trans F.za)

lemma no_open : (∑ y ∈ lastLayer X D s, openWeight X D s t e a b y) = 0 := by
  apply (openSum_cases X D s t e a b).resolve_right
  rintro ⟨y,⟨hy,J,_⟩,_⟩
  have h := H.unique hy (H.lt.le.trans_eq J.za.symm) (H.lt.le.trans_eq J.zb.symm)
  subst y
  exact H.lt.ne (H.za.symm.trans J.za)

lemma takes (J : Jump (outer X D s) e a b p q) :
    1 ≤ flagN (a ∈ active X D) + flagN (dist p b < t) := by
  rcases mem_union.mp H.ha with hv|hr
  · rw [flagN_of hv];exact Nat.le_add_right _ _
  obtain ⟨hp,hap⟩ := H.inner_mate hr J.start.toBase
  have hpa := (dist_comm _ _).trans hap
  rw [flagN_of (H.short hp (H.lt.le.trans_eq hpa.symm))]
  exact Nat.le_add_left _ _

end ThirdMark

lemma open_cost (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e z a b) :
    nodes X D s t z + bandSum X D s t e a b + bandSum X D s t (-e) b a ≤ 2 := by
  rcases bandSum_cases X D s t e a b with h|⟨x,F,h⟩
  · rw [h,add_zero]
    rcases bandSum_cases X D s t (-e) b a with k|⟨y,K,k⟩
    · rw [k,add_zero];exact nodes_le _ _ _ _ _
    rw [k]
    exact K.open_limit J.rev ⟨E.1,E.2.1.rev,E.2.2⟩
  rw [h]
  rcases bandSum_cases X D s t (-e) b a with k|⟨y,K,_⟩
  · rw [k,add_zero];exact F.open_limit J E
  exact (F.opposite J E K).elim

lemma jumpWeight_bound (J : Jump (outer X D s) e a b p q) :
    (∑ z ∈ lastLayer X D s, jumpWeight X D s t e a b z) ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) +
      flagN (dist p b < t) + flagN (dist q a < t) := by
  simp only [jumpWeight,sum_add_distrib]
  rw [← bandSum,← bandSum]
  rcases thirdSum_cases X D s t e a b with h|⟨z,H,h⟩
  · rw [h,zero_add]
    rcases openSum_cases X D s t e a b with k|⟨z,E,k⟩
    · rw [k,zero_add]
      have h₁ := bandSum_limit (t:=t) J
      have h₂ := bandSum_limit (t:=t) J.rev
      omega
    rw [k,flagN_of E.2.1.va,flagN_of E.2.1.vb]
    exact (open_cost J E).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [h,H.no_band,H.rev.no_band,H.no_open]
  have h₁ := H.takes J
  have h₂ := H.rev.takes J.rev
  omega

def allJumps (X : Finset Pt) (D s e : ℝ) :=
  jumps (outer X D s) e (outer X D s) (outer X D s)

def bandTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, jumpWeight X D s t e m.1 m.2 z

lemma bandTotal_rev (X : Finset Pt) (D s t e : ℝ) (z : Pt) :
    bandTotal X D s t (-e) z = bandTotal X D s t e z := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [bandTotal,h,sum_image (Prod.swap_injective.injOn)]
  exact sum_congr rfl fun _ _ => jumpWeight_rev _ _ _ _ _ _ _ _
end

section
lemma flagN_mono {P Q : Prop} (h : P → Q) : flagN P ≤ flagN Q := by
  by_cases k : P
  · rw [flagN_of k,flagN_of (h k)]
  rw [flagN_off k];exact Nat.zero_le _

lemma flags_card {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ z ∈ S, flagN (P z)) = (S.filter P).card := by
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : P z <;> simp [flagN,h]

def backJumps (C : Finset Pt) (e t : ℝ) :=
  (jumps C e C C).filter fun o => ∃ p q, Jump C e o.1 o.2 p q ∧ dist p o.2 < t

lemma back_le (C : Finset Pt) (e t : ℝ) :
    (backJumps C e t).card ≤ (shortJumps C e t).card := by
  apply relation_bound (fun m n => Jump C e m.1 m.2 n.1 n.2)
  · intro m hm
    obtain ⟨p,q,J,h⟩ := (mem_filter.mp hm).2
    exact ⟨(p,q),mem_filter.mpr ⟨J.swap.mem J.other.left J.other.right,_,_,J.swap,h⟩,J⟩
  intro m _ n _ _ _ J K
  obtain ⟨h,h'⟩ := J.swap.unique K.swap
  exact Prod.ext h h'

lemma Top.jump_left (T : Top X D s) (he : e^2=1) :
    (jumps (outer X D s) e (active X D) (outer X D s)).card = 2*components X D :=
  (jumps_split _ _ _ (pin_disjoint X D s)).trans (T.open_count he)

lemma Top.jump_sides (T : Top X D s) (he : e^2=1) :
    (∑ m ∈ allJumps X D s e, flagN (m.1 ∈ active X D)) = 2*components X D ∧
    (∑ m ∈ allJumps X D s e, flagN (m.2 ∈ active X D)) = 2*components X D := by
  have h₁ : (allJumps X D s e).filter (fun m => m.1 ∈ active X D) =
      jumps (outer X D s) e (active X D) (outer X D s) := by
    ext m
    simp only [mem_filter,allJumps,mem_jumps]
    exact ⟨fun ⟨h,k⟩ => ⟨k,h.2⟩,fun ⟨h,k⟩ => ⟨⟨pin_outer h,k⟩,h⟩⟩
  have h₂ : (allJumps X D s e).filter (fun m => m.2 ∈ active X D) =
      jumps (outer X D s) e (outer X D s) (active X D) := by
    ext m
    simp only [mem_filter,allJumps,mem_jumps]
    exact ⟨fun ⟨h,k⟩ => ⟨h.1,k,h.2.2⟩,fun ⟨h,k,r⟩ => ⟨⟨h,pin_outer k,r⟩,k⟩⟩
  rw [flags_card,flags_card,h₁,h₂,T.jump_left he,jumps_rev _ e (outer X D s),T.jump_left (sign_neg he)]
  exact ⟨rfl,rfl⟩

lemma Top.band_budget (T : Top X D s) (he : e^2 = 1) (t : ℝ) :
    (∑ z ∈ lastLayer X D s, bandTotal X D s t e z) ≤
      4*components X D + 2*(shortJumps (outer X D s) e t).card := by
  let C := outer X D s
  unfold bandTotal
  rw [sum_comm]
  have h : ∀ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, jumpWeight X D s t e m.1 m.2 z) ≤
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) := by
    intro m hm
    obtain ⟨_,_,p,q,J⟩ := mem_jumps.mp hm
    refine (jumpWeight_bound J).trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (flagN_mono fun h => ⟨p,q,J,h⟩)) (flagN_mono fun h => ⟨p,q,J,?_⟩))
    exact (dist_comm _ _).trans_lt h
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,(T.jump_sides he).1,(T.jump_sides he).2,
    flags_card,flags_card] at k
  change _ ≤ 2*components X D + 2*components X D + (backJumps C e t).card +
    (shortJumps C e t).card at k
  have := back_le C e t
  exact k.trans (by change _ ≤ 4*components X D + 2*(shortJumps C e t).card;omega)
end

section
def lastCore (X : Finset Pt) (D s t : ℝ) :=
  (lastLayer X D s).filter fun z => z ∈ singleEnd X D s ∨ 2 ≤ tDegree X D s t z

lemma lastCore_sub : lastCore X D s t ⊆ lastLayer X D s := filter_subset _ _

def innerShare (X : Finset Pt) (D s t : ℝ) (z : Pt) : ℕ :=
  if z ∈ singleEnd X D s then nodes X D s t z else 2*flagN (0 < tDegree X D s t z)

namespace Third
variable (G : Third X D s t)
include G

lemma core_two (hz : z ∈ lastLayer X D s) :
    (shell (lastCore X D s t) z t).card ≤ 2 := by
  have sub : shell (lastCore X D s t) z t ⊆ lastLayer X D s := shell_sub.trans lastCore_sub
  apply rays_two G.tpos (fun _ h => (mem_shell.mp h).2)
    (fun _ h _ k => by linarith only [sq_cap (G.last_diam (sub h) (sub k)),sq_nonneg t])
  intro a ha x hx b hb e H
  have hza := (mem_shell.mp ha).2
  have hzx := (mem_shell.mp hx).2
  have hzb := (mem_shell.mp hb).2
  rcases (mem_filter.mp (shell_sub hx)).2 with hy|hy
  · obtain ⟨u,hu,hxu⟩ := G.single_contact hy
    have hv := linked_sub hu
    have h₁ := G.rest_limit (last_rest (sub ha)) (active_sub hv)
    have h₂ := G.rest_limit (last_rest (sub hb)) (active_sub hv)
    rw [dist_comm] at h₁ h₂ hxu
    have hn := (active_ne_rest hv (last_rest hz)).symm
    have hl := G.rest_limit (last_rest hz) (active_sub hv)
    have h := H.support G.tpos hza.ge hzb.ge hzx.le hn hl hxu.ge h₁ h₂
    exact H.circle G.tpos hza hzb hzx hn hl hxu
      (G.next (active_sub hv) (last_X (sub ha)) h₁ h.1)
      (G.next (active_sub hv) (last_X (sub hb)) h₂ h.2)
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < (shell (lastLayer X D s) x t).card from hy) z
  obtain ⟨hu,hxu⟩ := mem_shell.mp hu
  rw [dist_comm] at hxu
  have h := H.support G.tpos hza.ge hzb.ge hzx.le hn.symm (G.last_diam hz hu) hxu.ge
    (G.last_diam hu (sub ha)) (G.last_diam hu (sub hb))
  exact h.1.not_ge (G.last_diam hu (sub ha))

lemma core_pay :
    betweenCount (lastCore X D s t) (lastLayer X D s) t ≤
      ∑ z ∈ lastLayer X D s, nodes X D s t z := by
  rw [between_comm]
  exact sum_le_sum fun z hz => le_min (G.core_two hz) (card_le_card (shell_mono lastCore_sub))

lemma nodes_total :
    2*distMult (lastLayer X D s) t ≤
      ∑ z ∈ lastLayer X D s, innerShare X D s t z := by
  let N := lastLayer X D s
  let K := lastCore X D s t
  have hl : K ⊆ N := lastCore_sub
  rw [← between_self _ G.tpos,between_sum N N K t hl]
  apply (Nat.add_le_add_left G.core_pay _).trans
  rw [← sum_sdiff hl,← sum_sdiff hl (f := innerShare X D s t)]
  rw [← add_assoc]
  apply Nat.add_le_add
  · unfold betweenCount
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    obtain ⟨hz,h⟩ := mem_sdiff.mp hz
    have h₁ : z ∉ singleEnd X D s := fun k => h (mem_filter.mpr ⟨hz,Or.inl k⟩)
    have h₂ : ¬ 2 ≤ tDegree X D s t z := fun k => h (mem_filter.mpr ⟨hz,Or.inr k⟩)
    change tDegree X D s t z + _ ≤ _
    rw [innerShare,if_neg h₁,nodes,flagN]
    split <;> omega
  apply sum_le_sum
  intro z _
  rw [innerShare,flagN,nodes]
  split_ifs <;> omega

end Third
end

section
lemma band_at (J : Jump (outer X D s) f a b p q) (he : e^2=1) (t : ℝ) (z : Pt) :
    jumpWeight X D s t f a b z ≤ bandTotal X D s t e z := by
  have h : jumpWeight X D s t f a b z ≤ bandTotal X D s t f z :=
    single_le_sum (f:=fun m : Pt × Pt => jumpWeight X D s t f m.1 m.2 z)
      (fun _ _ => Nat.zero_le _) (J.mem J.edge.left J.edge.right)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (J.edge.sign.trans he.symm) with rfl|rfl
  · exact h
  rwa [bandTotal_rev] at h

lemma ThirdMark.charge (H : ThirdMark X D s t f z a b) (he : e^2=1) :
    2 ≤ bandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := H.jump
  apply le_trans _ (band_at J he t z)
  rw [jumpWeight,thirdWeight,if_pos H]
  omega

lemma BandMark.charge (F : BandMark X D s t f z a b) (he : e^2=1) :
    forkCost X D s t z ≤ bandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := F.jump
  apply le_trans _ (band_at J he t z)
  rw [jumpWeight,bandWeight,if_pos F]
  omega

lemma SlotInner.charge (H : SlotInner X D s t f z a b p q) (he : e^2=1) :
    nodes X D s t z ≤ bandTotal X D s t e z := by
  by_cases h : 0 < tDegree X D s t z
  · have h' : OpenMark X D s t f z a b := ⟨H.hz,H.joined,h⟩
    apply le_trans _ (band_at H.skip he t z)
    rw [jumpWeight,openWeight,if_pos h']
    omega
  unfold nodes
  omega

def demand (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  2*((shell (outer X D s) z s).card+(shell (outer X D s) z t).card) + innerShare X D s t z

def rebates (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  4*flagN (z ∈ zeroT X X D s t) + 2*flagN (z ∈ oneT X X D s t)

lemma shell_outer_last (X : Finset Pt) (D s r : ℝ) (z : Pt) :
    (shell (outer X D s) z r).card+(shell (lastLayer X D s) z r).card =
      (shell X z r).card := by
  have h : shell (lastLayer X D s) z r = shell X z r \ shell (outer X D s) z r := by
    ext x
    rw [← outer_last,mem_shell,mem_sdiff,mem_sdiff,mem_shell,mem_shell]
    tauto
  rw [h,add_comm,card_sdiff_add_card_eq_card (shell_mono outer_X)]

namespace HighRay
variable (G : HighRay X D s t)
include G

lemma unused_charge (hz : z ∈ unused X D s) (he : e^2=1)
    (h₁ : 1 < (shell (outer X D s) z t).card) (h₂ : 0 < tDegree X D s t z) :
    2 ≤ bandTotal X D s t e z := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h₁
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨f,hf,h⟩ := dir_of_ne (G.two_dirs (outer_X ha) (outer_X hb) hza hzb hn)
  have H : ThirdMark X D s t f z a b := ⟨G,hz,ha,hb,hza,hzb,h,hf,tDegree_pos.mp h₂⟩
  exact H.charge he

lemma unused_share (hz : z ∈ unused X D s) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + bandTotal X D s t e z := by
  have h : shell (outer X D s) z s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (G.unused_lt hz (outer_X (shell_sub ha))).ne (mem_shell.mp ha).2
  have hh := G.unused_charge hz he
  have hn : z ∉ singleEnd X D s := fun k => (mem_sdiff.mp hz).2 (single_sub k)
  have h' := shell_outer_last X D s t z
  change _ + tDegree X D s t z = _ at h'
  have h₁ := G.outer_t (unused_last hz)
  rw [demand,h,card_empty,innerShare,if_neg hn]
  simp only [rebates,zeroT,oneT,mem_filter,hz,true_and,flagN]
  split_ifs <;> omega

end HighRay
end

section
def SameFan (X : Finset Pt) (D : ℝ) (a b : Pt) : Prop :=
  ∃ u, Base (active X D) u a ∧ Base (active X D) u b

lemma SameFan.flip (h : SameFan X D a b) : SameFan X D b a := by
  obtain ⟨u,H,K⟩ := h
  exact ⟨u,K,H⟩

lemma Top.fan_cap (T : Top X D s) (B : Base (active X D) u a) (hb : b ∈ X)
    (hn : ¬ SameFan X D a b) : dist u b ≤ s :=
  T.cap _ (active_sub B.left) _ hb fun h => hn ⟨u,B,T.pin_base (active_sub B.left) hb h⟩

lemma Top.between_skip (T : Top X D s) (L : Step (outer X D s) e a b)
    (hz : z ∈ X) (hx : x ∈ outer X D s) (h₁ : Spin e z a x) (h₂ : Spin e z x b) : False :=
  L.skip hx (T.outer_trans hx (outer_X L.right) hz (outer_X L.left) h₂.rot h₁.rot.rot).rot.rot

lemma HighField.angled (G : HighField X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) : turn z a b ≠ 0 := by
  obtain ⟨e,F⟩ := G.reach hz ha hb hza hzb
  intro h
  have := F.face
  simp [Spin,h] at this

lemma SlotInner.fan (J : SlotInner X D s t e z a b p q) (G : HighField X D s t)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) : SameFan X D a x ∨ SameFan X D b x := by
  by_contra! h
  have h₁ := J.joined.toward J.toHighRay (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) J.pin J.edge_cap
    (J.fan_cap J.pin (outer_X hx) h.1)
  have h₂ := J.joined.rev.toward J.toHighRay (outer_X hx) hzx
    (G.angled J.hz J.joined.hb hx J.joined.zb hzx) J.rev.pin J.rev.edge_cap
    (J.fan_cap J.rev.pin (outer_X hx) h.2)
  exact J.between_skip J.skip.edge J.joined.xz hx h₁ (spin_neg.mp h₂)

namespace Reach
variable (F : Reach X D s t e z a b)
include F

lemma next_jump (ho : (shell (outer X D s) z s).card ≤ 1) (hn : ¬ SameFan X D a b) :
    ∃ p q, Jump (outer X D s) e a b p q :=
  (F.choice (fun _ hx h k => h.ab (card_le_one.mp ho _ (mem_shell.mpr ⟨F.ha,F.za⟩)
    _ (mem_shell.mpr ⟨hx,k⟩)))).resolve_right hn

lemma apart (K : Reach X D s t f z a c) (hbc : b ≠ c)
    (L : Step (outer X D s) e a b) (M : Step (outer X D s) f a c) : f = -e := by
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans F.sign.symm)).resolve_left
  intro he
  subst f
  exact hbc (L.unique M)

lemma other_side (K : Reach X D s t (-e) z a c) : MidRay e z c a b :=
  MidRay.of F.sign (spin_neg.mp K.face) F.face (F.acute K.xb F.xa K.zb.ge F.za')
    (F.acute K.xb F.xb K.zb.ge F.zb.ge)

lemma flat (K : Reach X D s t (-e) z a c)
    (B : Base (active X D) p a) (hpb : dist p b ≤ s) (hpc : dist p c ≤ s) :
    tDegree X D s t z = 0 := by
  have H := F.other_side K
  have hp := active_sub B.left
  have hpa := F.base_pin B
  have h := F.rest_limit (last_rest F.hz) hp
  have hb := (F.s_center H.rev hp F.xb F.za hpa F.zb.ge K.zb.ge hpb hpc h).1
  have hc := (F.s_center H hp K.xb F.za hpa K.zb.ge F.zb.ge hpc hpb h).1
  by_contra hn
  obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero hn)
  have hpx := (F.shape hx hzx B (F.lt.le.trans_eq hb.symm) hpb).1
  exact H.span.bc (HighRay.three_eq F.hz B.left (outer_ne_last K.hb hx).symm
    (outer_ne_last F.hb hx).symm hzx K.zb F.zb hpx hc hb)

lemma paired_mark (K : Reach X D s t (-e) z a c)
    (h : ∃ p q, Jump (outer X D s) e a b p q) (hn : ¬ SameFan X D a c) :
    BandMark X D s t e z a b := by
  refine ⟨F,h,.inr ⟨c,K.xb,K.zb,F.other_side K,?_⟩⟩
  intro p q J
  exact F.fan_cap ((F.base_outer F.va).mp J.start.toBase).flip K.xb hn

end Reach
end

section
lemma pay_pair {α : Type*} {S : Finset α} {i j : α} (f : α → ℕ) (hi : i ∈ S) (hj : j ∈ S)
    (hn : i ≠ j) : f i + f j ≤ ∑ x ∈ S, f x := by
  rw [← add_sum_erase _ _ hi]
  exact Nat.add_le_add le_rfl (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hn.symm,hj⟩))

lemma BandMark.charge_pair (F : BandMark X D s t e z a b)
    (K : BandMark X D s t (-e) z a c) (hf : f^2=1) :
    2 ≤ bandTotal X D s t f z := by
  obtain ⟨_,_,J⟩ := F.jump
  obtain ⟨_,_,L⟩ := K.jump
  have h : 2 ≤ bandTotal X D s t e z := by
    apply le_trans _ (pay_pair (fun m : Pt × Pt => jumpWeight X D s t e m.1 m.2 z)
      (J.mem J.edge.left J.edge.right)
      (show (c,a) ∈ allJumps X D s e by simpa [allJumps] using L.rev.mem L.edge.right L.edge.left)
      (fun h => K.face.bc (congrArg Prod.fst h)))
    simp only [jumpWeight,bandWeight,if_pos F,if_pos K,forkCost]
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans hf.symm) with rfl|rfl
  · exact h
  rwa [bandTotal_rev] at h

def PlainEnd (X : Finset Pt) (D s t : ℝ) (z : Pt) : Prop :=
  ∀ ⦃a b⦄, a ∈ outer X D s → b ∈ outer X D s → a ≠ b →
    dist z a = s → t ≤ dist z b → ¬ SameFan X D a b

namespace HighField
variable (G : HighField X D s t)
include G

lemma no_bend (F : Reach X D s t e z a b) (K : Reach X D s t f z a c)
    (hbc : b ≠ c) (ho : (shell (outer X D s) z s).card ≤ 1)
    (hn : ¬ SameFan X D a b) (hn' : ¬ SameFan X D a c) (hl : r^2=1) :
    tDegree X D s t z = 0 ∧ 2 ≤ bandTotal X D s t r z := by
  obtain ⟨p,q,J⟩ := F.next_jump ho hn
  obtain ⟨u,v,L⟩ := K.next_jump ho hn'
  obtain rfl := F.apart K hbc J.edge L.edge
  have B := ((G.base_outer F.va).mp J.start.toBase).flip
  have F' : Reach X D s t (- -e) z a b := by simpa using F
  exact ⟨F.flat K B (G.jump_cap J) (G.fan_cap B K.xb hn'),
    (F.paired_mark K ⟨_,_,J⟩ hn').charge_pair (K.paired_mark F' ⟨_,_,L⟩ hn) hl⟩

lemma plain_one (hz : z ∈ singleEnd X D s) (hp : PlainEnd X D s t z)
    (he : e^2=1) (ho : (shell (outer X D s) z s).card ≤ 1) :
    2*(shell (outer X D s) z t).card + nodes X D s t z ≤ 2 + bandTotal X D s t e z := by
  obtain ⟨a,ha,hza⟩ := G.single_contact hz
  have hv := pin_outer (s:=s) (linked_sub ha)
  have hl := G.outer_t (single_last hz)
  by_cases h : 0 < (shell (outer X D s) z t).card
  · obtain ⟨b,hb⟩ := card_pos.mp h
    obtain ⟨f,F⟩ := G.reach (single_last hz) (outer_X hv) (shell_sub hb) hza (mem_shell.mp hb).2
    have hn := hp hv F.hb F.face.bc hza F.zb.ge
    by_cases k : 1 < (shell (outer X D s) z t).card
    · obtain ⟨c,hc,hcb⟩ := exists_mem_ne k b
      obtain ⟨g,K⟩ := G.reach (single_last hz) (outer_X hv) (shell_sub hc) hza (mem_shell.mp hc).2
      obtain ⟨h₁,h₂⟩ := G.no_bend F K hcb.symm ho hn (hp hv K.hb K.face.bc hza K.zb.ge) he
      rw [nodes,h₁]
      omega
    by_cases hx : 0 < tDegree X D s t z
    · have H : BandMark X D s t f z a b := ⟨F,F.next_jump ho hn,.inl hx⟩
      have h₁ := H.charge he
      unfold forkCost at h₁
      omega
    unfold nodes
    omega
  have := nodes_le X D s t z
  omega

lemma last_outer (hz : z ∈ lastLayer X D s) :
    (shell (outer X D s) z s).card ≤ 2 :=
  (card_le_card fun _ hx => mem_shell.mpr ⟨last_pin hz (outer_X (shell_sub hx))
    (mem_shell.mp hx).2,(mem_shell.mp hx).2⟩).trans (G.rest_two (last_rest hz))

end HighField
end

section
lemma single_not_unused (hz : z ∈ singleEnd X D s) : z ∉ unused X D s :=
  fun k => (mem_sdiff.mp k).2 (single_sub hz)

lemma single_charge (hz : z ∈ singleEnd X D s) (t : ℝ) :
    demand X D s t z + rebates X D s t z =
      2*((shell (outer X D s) z s).card+(shell (outer X D s) z t).card)+nodes X D s t z := by
  simp [demand,innerShare,hz,rebates,flagN,single_not_unused hz,zeroT,oneT]

lemma HighRay.gap_join (G : HighRay X D s t) (h : JoinS X D s e z a b)
    (hz : z ∈ singleEnd X D s) (hn : ¬ SameFan X D a b) :
    ∃ p q, SlotInner X D s t e z a b p q := by
  have H := (h.outer_or_fan hz).resolve_left hn
  rcases G.outer_paired.shared H with ⟨u,A,B⟩|⟨p,q,J⟩
  · exact (hn ⟨u,((G.base_outer h.va).mp A.toBase).flip,
      ((G.base_outer h.vb).mp B.toBase).flip⟩).elim
  exact ⟨p,q,G,single_last hz,h,J⟩

lemma Top.heavy_last (T : Top X D s) (hz : z ∈ singleEnd X D s)
    (h : 1 < (shell (outer X D s) z s).card) : z ∈ cornersY X D s := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h
  have lift {a} (ha : a ∈ shell (outer X D s) z s) : a ∈ shell (active X D) z s :=
    mem_shell.mpr ⟨last_pin (single_last hz) (outer_X (shell_sub ha)) (mem_shell.mp ha).2,
      (mem_shell.mp ha).2⟩
  obtain ⟨e,J⟩ := T.join_s (rim_sub (single_sub hz)) (shell_sub (lift ha)) (shell_sub (lift hb))
    hn (mem_shell.mp ha).2 (mem_shell.mp hb).2
  exact J.corners hz

lemma HighField.plain_share (G : HighField X D s t) (hz : z ∈ lastLayer X D s)
    (hp : PlainEnd X D s t z) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + bandTotal X D s t e z := by
  rcases last_cases hz with h|h
  · rw [single_charge h]
    rcases le_or_gt (shell (outer X D s) z s).card 1 with ho|ho
    · have := G.plain_one h hp he ho
      omega
    obtain ⟨a,b,J⟩ := G.choose_join (G.heavy_last h ho) he
    have ha := pin_outer (s:=s) J.va
    have hb := pin_outer (s:=s) J.vb
    obtain ⟨p,q,K⟩ := G.gap_join J h (hp ha hb J.ne J.za (G.lt.le.trans_eq J.zb.symm))
    have hx : shell (outer X D s) z t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hzx⟩ := mem_shell.mp hx
      have n {c} (hc : dist z c = s) : c ≠ x := by rintro rfl;exact G.lt.ne (hzx.symm.trans hc)
      exact (K.fan G hx hzx).elim (hp ha hx (n J.za) J.za hzx.ge) (hp hb hx (n J.zb) J.zb hzx.ge)
    rw [hx,card_empty]
    have := K.charge he
    have := G.last_outer hz
    omega
  exact G.unused_share h he

lemma flag_filter {α : Type*} {A B : Finset α} [DecidableEq α] (h : B ⊆ A) :
    A.filter (· ∈ B) = B := by
  ext a
  exact mem_filter.trans ⟨And.right,fun k => ⟨h k,k⟩⟩

lemma sum_rebates (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, rebates X D s t z) =
    4*(zeroT X X D s t).card+2*(oneT X X D s t).card := by
  have h₁ : zeroT X X D s t ⊆ lastLayer X D s := zero_sub.trans unused_last
  have h₂ : oneT X X D s t ⊆ lastLayer X D s := one_sub.trans unused_last
  simp only [rebates,sum_add_distrib,← mul_sum,flags_card,flag_filter h₁,flag_filter h₂]

lemma Third.sum_demand (G : Third X D s t) :
    2*(distMult X s + distMult X t) ≤
      2*(distMult (outer X D s) s + distMult (outer X D s) t) +
        ∑ z ∈ lastLayer X D s, demand X D s t z := by
  rw [Third.last_split (D:=D) (s:=s) G.positive,Third.last_split (D:=D) (s:=s) G.tpos,
    G.last_zero]
  simp only [demand,sum_add_distrib,← mul_sum,betweenCount]
  have := G.nodes_total
  omega
end

section
def carry (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  demand X D s t z + rebates X D s t z - (4+bandTotal X D s t e z)

def totalCarry (X : Finset Pt) (D s t e : ℝ) :=
  ∑ z ∈ lastLayer X D s, carry X D s t e z

lemma HighRay.unused_zero (G : HighRay X D s t) (hz : z ∈ unused X D s) (he : e^2=1) :
    carry X D s t e z = 0 := Nat.sub_eq_zero_of_le (G.unused_share hz he)

lemma HighRay.total_eq (G : HighRay X D s t) (he : e^2=1) :
    totalCarry X D s t e = ∑ z ∈ singleEnd X D s, carry X D s t e z := by
  symm
  exact sum_subset single_last fun _ hx hy =>
    G.unused_zero ((last_cases hx).resolve_left hy) he

lemma HighThird.reserve (G : HighThird X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card ≤
      4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + totalCarry X D s t e := by
  have h (z : Pt) (_ : z ∈ lastLayer X D s) :
      demand X D s t z + rebates X D s t z ≤ 4+bandTotal X D s t e z+carry X D s t e z := by
    unfold carry;omega
  have k := sum_le_sum h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.band_budget he t
  unfold totalCarry
  omega

lemma HighThird.carry_lower (G : HighThird X D s t) (he : e^2=1) :
    4 + 2*((hubs X D).card + isolatedD X D) + 4*(zeroT X X D s t).card +
      2*(oneT X X D s t).card + (vacantFrames X D s t e).card ≤
      2*components X D + totalCarry X D s t e := by
  have h := G.reserve he
  have k := G.frame_limit he
  have := G.many
  have := G.many_t
  have := G.component_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at k
  omega

lemma HighField.with_fan (G : HighField X D s t) :
    ∃ z ∈ singleEnd X D s, ¬ PlainEnd X D s t z := by
  by_contra! h
  have he : (1:ℝ)^2=1 := by norm_num
  have k := G.carry_lower he
  rw [G.total_eq he,sum_eq_zero (fun z hz => show carry X D s t 1 z = 0 from
    Nat.sub_eq_zero_of_le (G.plain_share (single_last hz) (h z hz) he))] at k
  have := G.hub_edges
  omega

lemma HighField.not_matching (G : HighField X D s t) : (hubs X D).Nonempty := by
  obtain ⟨z,hz,h⟩ := G.with_fan
  by_contra h'
  refine h fun a b _ _ hn _ _ => ?_
  rintro ⟨u,F,K⟩
  exact h' ⟨u,hub_of (active_sub F.left) (active_sub F.right) (active_sub K.right)
    hn (G.base_pin F) (G.base_pin K)⟩

lemma HighThird.matching (G : HighThird X D s t) (h : 3 ≤ components X D)
    (hn : hubs X D = ∅) : False :=
  (G.field h).not_matching.ne_empty hn
end

section
def middleD (X : Finset Pt) (D : ℝ) (u : Pt) := shell X u D \ visible X u D

lemma Top.tip_visible (T : Top X D s) (H : Tip (active X D) e u a)
    (K : Tip (active X D) (-e) u c) :
    a ∈ visible X u D := by
  have hua := T.base_pin H.toBase
  have huc := T.base_pin K.toBase
  refine mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub H.right,hua⟩,c,active_sub K.right,
    K.ne.symm,?_⟩
  intro x hx
  obtain ⟨hx,hux⟩ := mem_shell.mp hx
  by_cases ha : x = a
  · rw [ha]
  by_cases hc : x = c
  · rw [hc,dist_self];exact dist_nonneg
  have B := T.pin_base (active_sub H.left) hx hux
  have h := T.held.outer_cost H.left K.right B.right H.right
    (spin_neg.mp (K.last B hc)) (H.last B ha)
  rw [hua,hux] at h
  exact (lt_of_add_lt_add_left h).le

lemma Top.ends (T : Top X D s) (hu : u ∈ hubs X D)
    (H : Tip (active X D) e u a) (K : Tip (active X D) (-e) u c) :
    a ≠ c ∧ visible X u D = {a,c} := by
  have hn : a ≠ c := by
    rintro rfl
    exact (mem_sdiff.mp (T.is_tipD H K)).2 hu
  refine ⟨hn,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨T.tip_visible H K,T.tip_visible K (by simpa using H)⟩
  simpa [hn] using T.fan_limit u

structure FanEnds (X : Finset Pt) (D s : ℝ) (u a c : Pt) : Prop extends Top X D s where
  vu : u ∈ hubs X D
  ha : a ∈ visible X u D
  hc : c ∈ visible X u D
  ne : a ≠ c

lemma Top.fan_ends (T : Top X D s) (hu : u ∈ hubs X D) (he : e^2=1) :
    ∃ a c, Tip (active X D) (-e) u a ∧ Tip (active X D) e u c ∧ FanEnds X D s u a c := by
  obtain ⟨a,H⟩ := T.pins_paired.tip (sign_neg he) (hubs_pin hu)
  obtain ⟨c,K⟩ := T.pins_paired.tip he (hubs_pin hu)
  have h := T.ends hu K H
  exact ⟨a,c,H,K,T,hu,T.tip_visible H (by simpa using K),T.tip_visible K H,h.1.symm⟩

lemma Top.ends_card (T : Top X D s) (hu : u ∈ hubs X D) : (visible X u D).card = 2 := by
  obtain ⟨a,c,H,K,_⟩ := T.fan_ends hu (show (1:ℝ)^2=1 by norm_num)
  obtain ⟨hn,h⟩ := T.ends hu K H
  simp [h,hn]

lemma Top.another_end (T : Top X D s) (hu : u ∈ hubs X D) (ha : a ∈ visible X u D) :
    ∃ c, FanEnds X D s u a c := by
  obtain ⟨c,hc,hn⟩ := exists_mem_ne (show 1 < (visible X u D).card by rw [T.ends_card hu];decide) a
  exact ⟨c,T,hu,ha,hc,hn.symm⟩

namespace FanEnds
variable (L : FanEnds X D s u a c)
include L

lemma rev : FanEnds X D s u c a := ⟨L.toTop,L.vu,L.hc,L.ha,L.ne.symm⟩
lemma xu : u ∈ X := hubs_X L.vu
lemma xa : a ∈ X := shell_sub (visible_sub L.ha)
lemma xc : c ∈ X := L.rev.xa
lemma ua : dist u a = D := (mem_shell.mp (visible_sub L.ha)).2
lemma uc : dist u c = D := L.rev.ua
lemma U : Base (active X D) u a := L.pin_base L.xu L.xa L.ua
lemma V : Base (active X D) u c := L.rev.U
lemma ac : dist a c ≤ s := L.cap _ L.xa _ L.xc (L.no_triangle L.xu L.xa L.xc L.ua L.uc)

lemma all : visible X u D = {a,c} := by
  symm
  exact eq_of_subset_of_card_le (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨L.ha,L.hc⟩)
    (by simpa [L.ne] using L.fan_limit u)

lemma cases (hx : x ∈ visible X u D) : x = a ∨ x = c := by
  simpa [L.all] using hx

lemma middle (hx : x ∈ X) (hux : dist u x = D) (ha : x ≠ a) (hc : x ≠ c) :
    x ∈ middleD X D u :=
  mem_sdiff.mpr ⟨mem_shell.mpr ⟨hx,hux⟩,fun h => (L.cases h).elim ha hc⟩

lemma mix (hx : x ∈ middleD X D u) : ArcMix u a c x := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨_,p,hp,hpu,h⟩ := mem_visible.mp L.ha
  obtain ⟨_,q,hq,hqu,k⟩ := mem_visible.mp L.hc
  obtain ⟨hx',hux⟩ := mem_shell.mp hx
  exact arc_mix L.pos L.ua L.uc hux (L.ac.trans L.gap.le) (L.bound _ L.xa _ hx')
    (L.bound _ L.xc _ hx') L.ne (fun g => hn (g ▸ L.ha)) (fun g => hn (g ▸ L.hc))
    ⟨p,hpu,h _ (visible_sub L.hc),h _ hx,L.bound _ hp _ L.xa⟩
    ⟨q,hqu,k _ (visible_sub L.ha),k _ hx,L.bound _ hq _ L.xc⟩

lemma orient (h : Spin e u a c) (he : e^2=1) :
    Tip (active X D) (-e) u a ∧ Tip (active X D) e u c := by
  obtain ⟨x,y,H,K,F⟩ := L.fan_ends L.vu he
  rcases L.cases F.ha with rfl|rfl
  · obtain rfl := (L.cases F.hc).resolve_left F.ne.symm
    exact ⟨H,K⟩
  exact (h.skew (spin_neg.mp (H.last L.U L.ne))).elim

end FanEnds
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real

section

structure FanContact (X : Finset Pt) (D s : ℝ) (u a z : Pt) : Prop extends Top X D s where
  vu : u ∈ hubs X D
  ha : a ∈ visible X u D
  xz : z ∈ X
  az : dist a z = s
  zu : dist z u ≤ s
  bound_s : ∀ ⦃b⦄, b ∈ X → dist u b = D → dist z b ≤ s

lemma Top.contact (T : Top X D s) (hu : u ∈ hubs X D) (B : Base (active X D) u a)
    (hz : z ∈ rest X D) (hza : dist z a = s) : FanContact X D s u a z := by
  have haz := (dist_comm _ _).trans hza
  have h : a ∈ centers X D s := mem_linked.mpr ⟨B.right,z,
    mem_rim.mpr ⟨hz,mem_pin (rest_sub hz) (active_sub B.right) hza⟩,haz⟩
  exact ⟨T,hu,T.visible_contact (hubs_X hu) h (T.base_pin B),rest_sub hz,haz,
    T.rest_limit hz (hubs_X hu),fun _ hb _ => T.rest_limit hz hb⟩

namespace FanContact
variable (F : FanContact X D s u a z)
include F

lemma xu : u ∈ X := hubs_X F.vu
lemma xa : a ∈ X := shell_sub (visible_sub F.ha)
lemma ua : dist u a = D := (mem_shell.mp (visible_sub F.ha)).2
lemma au : dist a u = D := (dist_comm _ _).trans F.ua
lemma base : Base (active X D) u a := F.pin_base F.xu F.xa F.ua
lemma za : dist z a = s := (dist_comm _ _).trans F.az

lemma linked_turn (hb : b ∈ X) (hub : dist u b = D) (hn : a ≠ b) :
    0 < turn a u z*turn a u b := by
  have h₁ := along_eq a u b
  rw [F.au,hub] at h₁
  have h₂ := along_eq a z b
  rw [F.az] at h₂
  have h₃ : 0 < along a u b := by
    linarith only [h₁,sq_pos_of_pos (dist_pos.mpr hn)]
  have h₄ := strict_along_right (F.az.trans_le (F.gap.le.trans_eq F.au.symm))
    (show u ≠ z by intro h; have := F.az;rw [← h,F.au] at this;exact F.gap.ne' this)
  have hl : along a u b ≤ along a z b := by linarith only [h₁,h₂,sq_cap (F.bound_s hb hub)]
  linarith only [coord_dot a u z b,mul_lt_mul_of_pos_right h₄ h₃,
    mul_le_mul_of_nonneg_left hl (sq_nonneg (dist a u))]

lemma rise : bend a u z < π/3 := by
  have hh := bend_cos a u z
  have hl := along_eq a u z
  rw [F.au,F.az] at hh hl
  by_contra! he
  have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity) (bend_pi _ _ _) he
  rw [cos_pi_div_three] at hc
  linarith only [hh,hl,sq_cap ((dist_comm _ _).trans_le F.zu),mul_lt_mul_of_pos_left F.gap F.pos,
    mul_le_mul_of_nonneg_right hc (mul_pos F.pos F.positive).le]

lemma far (hb : b ∈ X) (hub : dist u b = D) (hn : a ≠ b) : π/3 < bend a u b := by
  have hh := bend_cos a u b
  rw [F.au] at hh
  have hl := along_eq a u b
  rw [F.au,hub] at hl
  have hu := F.cap _ F.xa _ hb (F.no_triangle F.xu F.xa hb F.ua hub)
  by_contra! he
  have hc := cos_le_cos_of_nonneg_of_le_pi (bend_pos0 _ _ _)
    (show π/3 ≤ π by linarith only [pi_pos]) he
  rw [cos_pi_div_three] at hc
  linarith only [hh,hl,mul_lt_mul_of_pos_right (hu.trans_lt F.gap) (dist_pos.mpr hn),
    mul_le_mul_of_nonneg_right hc (mul_pos F.pos (dist_pos.mpr hn)).le]

lemma closer (H : FanContact X D s u a y) (hb : b ∈ X)
    (hub : dist u b = D) (hn : a ≠ b) (h : dist y b ≤ dist z b) :
    bend a u z ≤ bend a u y := by
  have h₁ := angle_distance F.base.ne.symm (H.linked_turn hb hub hn)
  have h₂ := angle_distance F.base.ne.symm (F.linked_turn hb hub hn)
  rw [H.az] at h₁
  rw [F.az] at h₂
  by_contra! he
  have hh := cos_lt_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr (F.rise.trans (F.far hb hub hn)).le)
    (sub_le_self (bend a u b) (bend_pos0 a u y) |>.trans (bend_pi a u b))
    (sub_lt_sub_left he (bend a u b))
  linarith only [h₁,h₂,sq_cap h,
    mul_lt_mul_of_pos_left hh (mul_pos F.positive (dist_pos.mpr hn))]

lemma same (H : FanContact X D s u a y) (h : bend a u z = bend a u y) : z = y := by
  obtain ⟨c,L⟩ := F.another_end F.vu F.ha
  have h' := mul_pos (F.linked_turn L.xc L.uc L.ne) (H.linked_turn L.xc L.uc L.ne)
  rw [mul_mul_mul_comm,← sq] at h'
  exact bend_same_ray F.base.ne.symm F.az H.az (pos_of_mul_pos_left h' (sq_nonneg _)).le h

end FanContact
end
end

end
end Erdos132.First
