import Mathlib
import Conjectures.Erdos.P132.Finite21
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
lemma HighThird.chord_price (G : HighThird X D s t) (hx : x ∈ X) (hb : b ∈ X) (hn : x ≠ b)
    (hpz : p ≠ z) (hpx : dist p x = s) (hpb : dist p b = s) (hzx : dist z x = t)
    (hzb : dist z b = t) (hl : D-s ≤ dist p z) (ht : dist p z ≤ t) :
    (0.81*D ≤ s → 7*(D^2-s^2) < 12*(s^2-t^2)) ∧
      (0.775*D ≤ s → D^2-s^2 < 2*(s^2-t^2)) := by
  obtain ⟨_,B,hB,he,hq⟩ := G.chord_height hx hb hn hpz hpx hpb hzx hzb hl ht
  have hd := G.pos
  have h := sq_cap (G.bound _ hx _ hb)
  constructor
  · intro hs
    have hk : 1.27*D < B := (sq_lt_sq₀ (by positivity) hB.le).mp (by
      linarith only [he,h,(sq_le_sq₀ (by positivity) G.positive.le).mpr hs,sq_pos_of_pos hd])
    linarith only [hq,mul_pos (sub_pos.mpr G.gap)
      (show 0 < 12*(B-(D-s))-7*(D+s) by linarith only [hk,hd,hs])]
  intro hs
  have hk : 1.18*D < B := (sq_lt_sq₀ (by positivity) hB.le).mp (by
    linarith only [he,h,(sq_le_sq₀ (by positivity) G.positive.le).mpr hs,sq_pos_of_pos hd])
  linarith only [hq,mul_pos (sub_pos.mpr G.gap)
    (show 0 < 2*(B-(D-s))-(D+s) by linarith only [hk,hd,hs])]

lemma PairedGap.balanced (J : PairedGap D s a b p q)
    (hs' : 3*s^2 ≤ 2*D^2) (hza : dist z a = s) (hzb : dist z b = s)
    (hxp : dist x p = s) (hxq : dist x q = s) :
    2*(s^2-dist z x^2) ≤ (D^2-s^2) := by
  obtain ⟨F,hp⟩ := positive_axis J.ne p
  obtain ⟨h,hq,hv,hd,hl,he,hh⟩ := J.coordinates F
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
  have k₁ : F.v z ≤ F.v p := le_of_sq_le_sq (by
    linarith only [h₂,he,hd,sq_cap J.pq,congrArg (fun m => m^2) hl,hs']) hp
  have k₂ : F.v p-F.v x ≤ F.v p := le_of_sq_le_sq (by
    linarith only [h₃,he,hd,sq_cap J.ab,hs']) hp
  rw [F.metric,h₁,hx]
  linarith only [h₂,h₃,hd,he,mul_nonneg (sub_nonneg.mpr k₁) (sub_nonneg.mpr k₂)]
end

section
lemma TwoShape.one_isolated (H : TwoShape X D) (hd : 0 < D)
    (ha : a ∈ tipsD X D) (hp : p ∈ tipsD X D) (hb : b ∈ tipsD X D) (hq : q ∈ tipsD X D)
    (hne : a ≠ b) (hn : dist a b ≠ D) (hap : dist a p = D) (hbq : dist b q = D) : False := by
  have hs : ({a,b} : Finset Pt) ⊆ tipsD X D := insert_subset ha (singleton_subset_iff.mpr hb)
  have h := between_double_le hs hd
  have ht := H.lone
  unfold isolatedD at ht
  rw [betweenCount,sum_pair hne,mult_insert_sum (by simpa using hne : a ∉ ({b} : Finset Pt)) hd,
    sum_singleton,if_neg hn] at h
  have : distMult ({b} : Finset Pt) D = 0 := by
    apply empty_mult hd
    simp [hd.ne]
  have : 0 < (shell (tipsD X D) a D).card := card_pos.mpr ⟨_,mem_shell.mpr ⟨hp,hap⟩⟩
  have : 0 < (shell (tipsD X D) b D).card := card_pos.mpr ⟨_,mem_shell.mpr ⟨hq,hbq⟩⟩
  omega

lemma TwoShape.mate_tip (S : TwoShape X D) (G : Top X D s)
    (B : Base (active X D) p a) (J : Base (active X D) x b)
    (hax : dist a x ≤ s) (hab : dist a b ≤ s)
    (hpx : dist p x = s) (hpb : dist p b = s) : a ∈ tipsD X D := by
  have ha := active_sub B.right
  have hp := active_sub B.left
  have hpa := G.base_pin B.flip
  have hx := active_sub J.left
  have hb := active_sub J.right
  have hxb := G.base_pin J
  refine mem_sdiff.mpr ⟨B.right,fun hh => ?_⟩
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < (shell X a D).card from (mem_heavy.mp hh).2) p
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  have na : a ≠ x := by
    rintro rfl
    exact (hab.trans_lt G.gap).ne hxb
  have nb : a ≠ b := by
    rintro rfl
    exact (hax.trans_lt G.gap).ne ((dist_comm _ _).trans hxb)
  have nx : x ≠ u := by rintro rfl;exact (hax.trans_lt G.gap).ne hau
  have ny : b ≠ u := by rintro rfl;exact (hab.trans_lt G.gap).ne hau
  have h := G.triangle_cover J.left J.right B.left hxb (hpx.ge.trans_eq (dist_comm _ _))
    (hpb.ge.trans_eq (dist_comm _ _)) (mem_pin' ha hu hau) hn
  have hua := (dist_comm _ _).trans hau
  rcases h with h|h|h
  · have hux := (dist_comm _ _).trans h
    exact S.short_chain G.pos (hub_of hu ha hx na hua hux) hh
      (hub_of hx hb hu ny hxb h) na hua hux
  · have hub := (dist_comm _ _).trans h
    exact S.short_chain G.pos (hub_of hu ha hb nb hua hub) hh
      (hub_of hb hx hu nx (G.base_pin J.flip) h) nb hua hub
  exact G.no_triangle ha hp hu hpa hau h
end

section
namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma side_pins (H : WideRay e z x a b) (hx : x ∈ X) (hzx : dist z x = t)
    (hax : dist a x ≤ s) (B : Base (active X D) p a)
    (hpb : dist p b ≤ s) (hpx : dist p x ≤ s) : dist p x = s ∧ dist p b = s := by
  have hp := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hp
  exact ⟨F.wide_center H hp hx F.xb F.za (F.base_pin B) hzx F.zb hax hpx hpb hl,
    F.wide_center H.rev hp F.xb hx F.za (F.base_pin B) F.zb hzx F.ab hpb hpx hl⟩

lemma side_isolated (H : WideRay e z x a b) (hx : x ∈ X) (hzx : dist z x = t)
    (hax : dist a x ≤ s) (B : Base (active X D) p a)
    (hpb : dist p b ≤ s) (hpx : dist p x ≤ s)
    (ho : (shell (outer X D s) z s).card ≤ 1)
    (hk : 12*(s^2-t^2) ≤ 7*(D^2-s^2))
    (ht : 3*s^2 ≤ 2*D^2 → 2*(s^2-t^2) ≤ D^2-s^2) :
    TwoShape X D ∧ a ∈ tipsD X D ∧ p ∈ tipsD X D := by
  have h : along z x b < 0 := lt_of_not_ge fun h =>
    (F.ratio hx hzx ⟨H.sign,H.left,H.right,H.span,h⟩ B hpb hpx).not_ge hk
  have J := F.skew_diameter hx F.xb hzx.ge F.zb.ge h
  have S := F.shape F.hz J hzx F.zb h
  obtain ⟨u,v⟩ := F.side_pins H hx hzx hax B hpb hpx
  have P := F.chord_price hx F.xb H.span.bc (active_ne_rest B.left (last_rest F.hz))
    u v hzx F.zb (by linarith only [F.base_pin B,dist_triangle p z a,F.za])
    ((dist_comm _ _).trans_le (F.s_other F.hz B.flip F.za).le)
  have hs : s < 0.81*D := lt_of_not_ge fun h => (P.1 h).not_ge hk
  have hlow : s < 0.775*D := lt_of_not_ge fun h => (P.2 h).not_ge
    (ht (by linarith only [(sq_lt_sq₀ F.positive.le (F.positive.le.trans hs.le)).mpr hs,sq_nonneg D]))
  have hdry : Dry X D s := by
    by_contra hr
    exact F.lt.not_ge (v.symm.trans_le ((dist_comm _ _).trans_le
      (F.wet_mixed hr hx F.xb (active_sub B.left) (F.base_pin J) ((dist_comm _ _).trans u))))
  have S := (S.2 hdry).resolve_right (fun k => hlow.not_ge k.2)
  refine ⟨S,S.mate_tip F.toTop B J hax F.ab u v,mem_sdiff.mpr ⟨B.left,fun hh => ?_⟩⟩
  obtain ⟨q,hq,hn⟩ := exists_mem_ne (show 1 < (shell X p D).card from (mem_heavy.mp hh).2) a
  obtain ⟨hq,hpq⟩ := mem_shell.mp hq
  have hd := (F.chord_height hx F.xb H.span.bc (active_ne_rest B.left (last_rest F.hz))
    u v hzx F.zb (by linarith only [F.base_pin B,dist_triangle p z a,F.za])
    ((dist_comm _ _).trans_le (F.s_other F.hz B.flip F.za).le)).1
  have hzq := F.next F.xz hq (F.rest_limit (last_rest F.hz) hq)
    (by linarith only [hd,hpq,dist_triangle p z q])
  exact hn (card_le_one.mp ho _ (mem_shell.mpr ⟨pin_outer (mem_pin' (active_sub B.left) hq hpq),hzq⟩)
    _ (mem_shell.mpr ⟨F.ha,F.za⟩))

end LocalReach
end

section
structure LocalBand (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop
    extends LocalReach X D s t e z a b where
  jump : ∃ p q, Jump (outer X D s) e a b p q
  second : 0 < tDegree X D s t z ∨
    ∃ x ∈ X, dist z x = t ∧ WideRay e z x a b ∧ dist a x ≤ s ∧ (shell (outer X D s) z s).card ≤ 1 ∧
      ∀ p q, Jump (outer X D s) e a b p q → dist p x ≤ s

namespace LocalBand
variable (F : LocalBand X D s t e z a b)
include F

lemma pin (J : Jump (outer X D s) e a b p q) : Base (active X D) p a :=
  ((F.base_outer F.va).mp J.start.toBase).flip

lemma cap_edge (J : Jump (outer X D s) e a b p q) : dist p b ≤ s := by
  have B := F.pin J
  exact F.cap _ (active_sub B.left) _ F.xb fun h =>
    J.not_bp ((F.base_outer B.left).mpr (F.pin_base (active_sub B.left) F.xb h))

lemma joined (J : Jump (outer X D s) e a b p q)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : dist y b = s) :
    dist p b = s ∧ (12*(s^2-t^2) ≤ 7*(D^2-s^2) →
      (3*s^2 ≤ 2*D^2 → 2*(s^2-t^2) ≤ D^2-s^2) → TwoShape X D ∧ a ∈ tipsD X D ∧ p ∈ tipsD X D) := by
  have B := F.pin J
  have hpb := F.cap_edge J
  rcases F.second with h|⟨x,hx,hzx,H,hax,ho,h⟩
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    rcases F.division hx hzx with H|H
    · have hn := F.locked H hx hzx hy hya (F.lt.le.trans_eq hyb.symm)
      subst y
      exact (F.lt.ne (F.zb.symm.trans hyb)).elim
    exact ⟨(F.outside H hx hzx B hpb).2,fun hk => ((F.ratio (last_X hx) hzx H B hpb
      ((dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub B.left)))).not_ge hk).elim⟩
  exact ⟨(F.side_pins H hx hzx hax B hpb (h _ _ J)).2,
    F.side_isolated H hx hzx hax B hpb (h _ _ J) ho⟩

lemma thin (J : Jump (outer X D s) e a b p q) (h : t ≤ dist p b) :
    forkCost X D s t z ≤ 1 :=
  max_le le_rfl ((min_le_right _ _).trans (F.leaf (F.pin J) h (F.cap_edge J)))

lemma opposite (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b)
    (K : LocalBand X D s t (-e) w b a) : False := by
  obtain ⟨hy,H,h⟩ := E
  obtain ⟨x,hx,hyx⟩ := tDegree_pos.mp h
  have L : LocalSlot X D s t e y a b p q := ⟨F.toLocalRay,hy,H,J⟩
  obtain ⟨hpb,h₁⟩ := F.joined J hy H.za H.zb
  obtain ⟨hqa,h₂⟩ := K.joined J.rev hy H.zb H.za
  have hr := L.squeeze hpb hqa hx hyx
  have ht : (3*s^2 ≤ 2*D^2 → 2*(s^2-t^2) ≤ D^2-s^2) := by
    intro hh
    have hk := (L.paired hpb hqa).balanced hh H.za H.zb ((dist_comm _ _).trans (L.hit hx hyx hpb))
      ((dist_comm _ _).trans (L.rev.hit hx hyx hqa))
    rwa [hyx] at hk
  obtain ⟨S,ha,hp⟩ := h₁ hr ht
  obtain ⟨_,hb,hq⟩ := h₂ hr ht
  exact S.one_isolated F.pos ha hp hb hq F.face.bc (F.ab.trans_lt F.gap).ne
    (F.base_pin (F.pin J).flip) (K.base_pin (K.pin J.rev).flip)

end LocalBand
end

section
def localBandWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if LocalBand X D s t e z a b then forkCost X D s t z else 0

def localThirdWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if LocalThirdMark X D s t e z a b then 2 else 0

def localJumpWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  localThirdWeight X D s t e a b z + openWeight X D s t e a b z +
    localBandWeight X D s t e a b z + localBandWeight X D s t (-e) b a z

def localBandSum (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, localBandWeight X D s t e a b z

lemma localBandSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    localBandSum X D s t e a b = 0 ∨ ∃ z, LocalBand X D s t e z a b ∧
      localBandSum X D s t e a b = forkCost X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.toLocalReach

lemma localThirdSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    (∑ z ∈ lastLayer X D s, localThirdWeight X D s t e a b z) = 0 ∨
    ∃ z, LocalThirdMark X D s t e z a b ∧
      (∑ u ∈ lastLayer X D s, localThirdWeight X D s t e a b u) = 2 :=
  marked_sum _ _ _ fun _ _ F K => F.unique (unused_last K.hz) K.za.ge K.zb.ge

lemma localJumpWeight_rev (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :
    localJumpWeight X D s t (-e) b a z = localJumpWeight X D s t e a b z := by
  have h₁ : LocalThirdMark X D s t (-e) z b a ↔ LocalThirdMark X D s t e z a b :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  have h₂ : OpenMark X D s t (-e) z b a ↔ OpenMark X D s t e z a b := by
    unfold OpenMark
    exact and_congr_right fun _ => and_congr ⟨fun H => by simpa using H.rev,fun H => H.rev⟩ .rfl
  simp only [localJumpWeight,localThirdWeight,openWeight,h₁,h₂,neg_neg]
  omega

lemma localBandSum_limit (J : Jump (outer X D s) e a b p q) :
    localBandSum X D s t e a b ≤ flagN (a ∈ active X D) + flagN (dist p b < t) := by
  rcases localBandSum_cases X D s t e a b with h|⟨z,F,h⟩
  · rw [h];exact Nat.zero_le _
  rw [h,flagN_of F.va]
  rcases lt_or_ge (dist p b) t with k|k
  · rw [flagN_of k]
    exact fork_le _ _ _ _ _
  exact (F.thin J k).trans (Nat.le_add_right _ _)

lemma LocalBand.open_limit (F : LocalBand X D s t e z a b)
    (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b) :
    nodes X D s t y + forkCost X D s t z ≤ 2 := by
  have H : LocalSlot X D s t e y a b p q := ⟨F.toLocalRay,E.1,E.2.1,J⟩
  have h := (F.joined J E.1 E.2.1.za E.2.1.zb).1
  exact Nat.add_le_add ((min_le_right _ _).trans (H.leaf h)) (F.thin J (F.lt.le.trans_eq h.symm))
end

section
namespace LocalThirdMark
variable (H : LocalThirdMark X D s t e z a b)
include H

lemma no_band : localBandSum X D s t e a b = 0 := by
  apply (localBandSum_cases X D s t e a b).resolve_right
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

end LocalThirdMark

lemma localOpen_cost (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e z a b) :
    nodes X D s t z + localBandSum X D s t e a b + localBandSum X D s t (-e) b a ≤ 2 := by
  rcases localBandSum_cases X D s t e a b with h|⟨x,F,h⟩
  · rw [h,add_zero]
    rcases localBandSum_cases X D s t (-e) b a with k|⟨y,K,k⟩
    · rw [k,add_zero];exact nodes_le _ _ _ _ _
    rw [k]
    exact K.open_limit J.rev ⟨E.1,E.2.1.rev,E.2.2⟩
  rw [h]
  rcases localBandSum_cases X D s t (-e) b a with k|⟨y,K,_⟩
  · rw [k,add_zero];exact F.open_limit J E
  exact (F.opposite J E K).elim

lemma localJumpWeight_bound (J : Jump (outer X D s) e a b p q) :
    (∑ z ∈ lastLayer X D s, localJumpWeight X D s t e a b z) ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) +
      flagN (dist p b < t) + flagN (dist q a < t) := by
  simp only [localJumpWeight,sum_add_distrib]
  rw [← localBandSum,← localBandSum]
  rcases localThirdSum_cases X D s t e a b with h|⟨z,H,h⟩
  · rw [h,zero_add]
    rcases openSum_cases X D s t e a b with k|⟨z,E,k⟩
    · rw [k,zero_add]
      have h₁ := localBandSum_limit (t:=t) J
      have h₂ := localBandSum_limit (t:=t) J.rev
      omega
    rw [k,flagN_of E.2.1.va,flagN_of E.2.1.vb]
    exact (localOpen_cost J E).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [h,H.no_band,H.rev.no_band,H.no_open]
  have h₁ := H.takes J
  have h₂ := H.rev.takes J.rev
  omega

def localBandTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, localJumpWeight X D s t e m.1 m.2 z

lemma localBandTotal_rev (X : Finset Pt) (D s t e : ℝ) (z : Pt) :
    localBandTotal X D s t (-e) z = localBandTotal X D s t e z := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [localBandTotal,h,sum_image (Prod.swap_injective.injOn)]
  exact sum_congr rfl fun _ _ => localJumpWeight_rev _ _ _ _ _ _ _ _

lemma Top.localBand_budget (T : Top X D s) (he : e^2 = 1) (t : ℝ) :
    (∑ z ∈ lastLayer X D s, localBandTotal X D s t e z) ≤
      4*components X D + 2*(shortJumps (outer X D s) e t).card := by
  let C := outer X D s
  unfold localBandTotal
  rw [sum_comm]
  have h : ∀ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, localJumpWeight X D s t e m.1 m.2 z) ≤
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) := by
    intro m hm
    obtain ⟨_,_,p,q,J⟩ := mem_jumps.mp hm
    refine (localJumpWeight_bound J).trans (Nat.add_le_add (Nat.add_le_add le_rfl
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
lemma localBand_at (J : Jump (outer X D s) f a b p q) (he : e^2=1) (t : ℝ) (z : Pt) :
    localJumpWeight X D s t f a b z ≤ localBandTotal X D s t e z := by
  have h : localJumpWeight X D s t f a b z ≤ localBandTotal X D s t f z :=
    single_le_sum (f:=fun m : Pt × Pt => localJumpWeight X D s t f m.1 m.2 z)
      (fun _ _ => Nat.zero_le _) (J.mem J.edge.left J.edge.right)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (J.edge.sign.trans he.symm) with rfl|rfl
  · exact h
  rwa [localBandTotal_rev] at h

lemma LocalThirdMark.charge (H : LocalThirdMark X D s t f z a b) (he : e^2=1) :
    2 ≤ localBandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := H.jump
  apply le_trans _ (localBand_at J he t z)
  rw [localJumpWeight,localThirdWeight,if_pos H]
  omega

lemma LocalBand.charge (F : LocalBand X D s t f z a b) (he : e^2=1) :
    forkCost X D s t z ≤ localBandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := F.jump
  apply le_trans _ (localBand_at J he t z)
  rw [localJumpWeight,localBandWeight,if_pos F]
  omega

lemma LocalSlot.charge (H : LocalSlot X D s t f z a b p q) (he : e^2=1) :
    nodes X D s t z ≤ localBandTotal X D s t e z := by
  by_cases h : 0 < tDegree X D s t z
  · have h' : OpenMark X D s t f z a b := ⟨H.hz,H.joined,h⟩
    apply le_trans _ (localBand_at H.skip he t z)
    rw [localJumpWeight,openWeight,if_pos h']
    omega
  unfold nodes
  omega

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma unused_charge (hz : z ∈ unused X D s) (he : e^2=1)
    (h₁ : 1 < (shell (outer X D s) z t).card) (h₂ : 0 < tDegree X D s t z) :
    2 ≤ localBandTotal X D s t e z := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h₁
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨f,hf,h⟩ := dir_of_ne (G.two_dirs (outer_X ha) (outer_X hb) hza hzb hn)
  have H : LocalThirdMark X D s t f z a b := ⟨G,hz,ha,hb,hza,hzb,h,hf,tDegree_pos.mp h₂⟩
  exact H.charge he

lemma unused_share (hz : z ∈ unused X D s) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + localBandTotal X D s t e z := by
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

end LocalRay
end

section
lemma LocalRay.angled (G : LocalRay X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) : turn z a b ≠ 0 := by
  obtain ⟨e,F⟩ := G.reach hz ha hb hza hzb
  intro h
  have := F.face
  simp [Spin,h] at this

lemma LocalSlot.fan (J : LocalSlot X D s t e z a b p q) (G : LocalRay X D s t)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) : SameFan X D a x ∨ SameFan X D b x := by
  by_contra! h
  have h₁ := J.joined.small_toward J.toLocalRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) J.pin J.edge_cap
    (J.fan_cap J.pin (outer_X hx) h.1)
  have h₂ := J.joined.rev.small_toward J.toLocalRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.hb hx J.joined.zb hzx) J.rev.pin J.rev.edge_cap
    (J.fan_cap J.rev.pin (outer_X hx) h.2)
  exact J.between_skip J.skip.edge J.joined.xz hx h₁ (spin_neg.mp h₂)

namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma next_jump (ho : (shell (outer X D s) z s).card ≤ 1) (hn : ¬ SameFan X D a b) :
    ∃ p q, Jump (outer X D s) e a b p q :=
  (F.choice (fun _ hx h k => h.ab (card_le_one.mp ho _ (mem_shell.mpr ⟨F.ha,F.za⟩)
    _ (mem_shell.mpr ⟨hx,k⟩)))).resolve_right hn

lemma apart (K : LocalReach X D s t f z a c) (hbc : b ≠ c)
    (L : Step (outer X D s) e a b) (M : Step (outer X D s) f a c) : f = -e := by
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans F.sign.symm)).resolve_left
  intro he
  subst f
  exact hbc (L.unique M)

lemma flat (K : LocalReach X D s t (-e) z a c)
    (B : Base (active X D) p a) (hpb : dist p b ≤ s) (hpc : dist p c ≤ s) :
    tDegree X D s t z = 0 := by
  have H := F.other_side K
  obtain ⟨hc,hb⟩ := F.side_pins H K.xb K.zb K.ab B hpb hpc
  by_contra hn
  obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero hn)
  have hpx := (F.leaf_shape hx hzx B (F.lt.le.trans_eq hb.symm) hpb).1
  exact H.span.bc (HighRay.three_eq F.hz B.left (outer_ne_last K.hb hx).symm
    (outer_ne_last F.hb hx).symm hzx K.zb F.zb hpx hc hb)

lemma paired_mark (K : LocalReach X D s t (-e) z a c)
    (h : ∃ p q, Jump (outer X D s) e a b p q) (hn : ¬ SameFan X D a c)
    (ho : (shell (outer X D s) z s).card ≤ 1) :
    LocalBand X D s t e z a b := by
  refine ⟨F,h,.inr ⟨c,K.xb,K.zb,F.other_side K,K.ab,ho,?_⟩⟩
  intro p q J
  exact F.fan_cap ((F.base_outer F.va).mp J.start.toBase).flip K.xb hn

end LocalReach

lemma LocalBand.charge_pair (F : LocalBand X D s t e z a b)
    (K : LocalBand X D s t (-e) z a c) (hf : f^2=1) :
    2 ≤ localBandTotal X D s t f z := by
  obtain ⟨_,_,J⟩ := F.jump
  obtain ⟨_,_,L⟩ := K.jump
  have h : 2 ≤ localBandTotal X D s t e z := by
    apply le_trans _ (pay_pair (fun m : Pt × Pt => localJumpWeight X D s t e m.1 m.2 z)
      (J.mem J.edge.left J.edge.right)
      (show (c,a) ∈ allJumps X D s e by simpa [allJumps] using L.rev.mem L.edge.right L.edge.left)
      (fun h => K.face.bc (congrArg Prod.fst h)))
    simp only [localJumpWeight,localBandWeight,if_pos F,if_pos K,forkCost]
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans hf.symm) with rfl|rfl
  · exact h
  rwa [localBandTotal_rev] at h

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma no_bend (F : LocalReach X D s t e z a b) (K : LocalReach X D s t f z a c)
    (hbc : b ≠ c) (ho : (shell (outer X D s) z s).card ≤ 1)
    (hn : ¬ SameFan X D a b) (hn' : ¬ SameFan X D a c) (hl : r^2=1) :
    tDegree X D s t z = 0 ∧ 2 ≤ localBandTotal X D s t r z := by
  obtain ⟨p,q,J⟩ := F.next_jump ho hn
  obtain ⟨u,v,L⟩ := K.next_jump ho hn'
  obtain rfl := F.apart K hbc J.edge L.edge
  have B := ((G.base_outer F.va).mp J.start.toBase).flip
  have F' : LocalReach X D s t (- -e) z a b := by simpa using F
  exact ⟨F.flat K B (G.jump_cap J) (G.fan_cap B K.xb hn'),
    (F.paired_mark K ⟨_,_,J⟩ hn' ho).charge_pair (K.paired_mark F' ⟨_,_,L⟩ hn ho) hl⟩

lemma plain_one (hz : z ∈ singleEnd X D s) (hp : PlainEnd X D s t z)
    (he : e^2=1) (ho : (shell (outer X D s) z s).card ≤ 1) :
    2*(shell (outer X D s) z t).card + nodes X D s t z ≤ 2 + localBandTotal X D s t e z := by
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
    · have H : LocalBand X D s t f z a b := ⟨F,F.next_jump ho hn,.inl hx⟩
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

end LocalRay
end

section
lemma LocalRay.gap_join (G : LocalRay X D s t) (h : JoinS X D s e z a b)
    (hz : z ∈ singleEnd X D s) (hn : ¬ SameFan X D a b) :
    ∃ p q, LocalSlot X D s t e z a b p q := by
  have H := (h.outer_or_fan hz).resolve_left hn
  rcases G.outer_paired.shared H with ⟨u,A,B⟩|⟨p,q,J⟩
  · exact (hn ⟨u,((G.base_outer h.va).mp A.toBase).flip,
      ((G.base_outer h.vb).mp B.toBase).flip⟩).elim
  exact ⟨p,q,G,single_last hz,h,J⟩

lemma LocalRay.plain_share (G : LocalRay X D s t) (hz : z ∈ lastLayer X D s)
    (hp : PlainEnd X D s t z) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + localBandTotal X D s t e z := by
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

def localCarry (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  demand X D s t z + rebates X D s t z - (4+localBandTotal X D s t e z)

def localTotalCarry (X : Finset Pt) (D s t e : ℝ) :=
  ∑ z ∈ lastLayer X D s, localCarry X D s t e z

lemma LocalRay.unused_zero (G : LocalRay X D s t) (hz : z ∈ unused X D s) (he : e^2=1) :
    localCarry X D s t e z = 0 := Nat.sub_eq_zero_of_le (G.unused_share hz he)

lemma LocalRay.total_eq (G : LocalRay X D s t) (he : e^2=1) :
    localTotalCarry X D s t e = ∑ z ∈ singleEnd X D s, localCarry X D s t e z := by
  symm
  exact sum_subset single_last fun _ hx hy =>
    G.unused_zero ((last_cases hx).resolve_left hy) he

lemma HighThird.localReserve (G : HighThird X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card ≤
      4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + localTotalCarry X D s t e := by
  have h (z : Pt) (_ : z ∈ lastLayer X D s) :
      demand X D s t z + rebates X D s t z ≤ 4+localBandTotal X D s t e z+localCarry X D s t e z := by
    unfold localCarry;omega
  have k := sum_le_sum h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.localBand_budget he t
  unfold localTotalCarry
  omega

lemma HighThird.localCarry_lower (G : HighThird X D s t) (he : e^2=1) :
    4 + 2*((hubs X D).card + isolatedD X D) + 4*(zeroT X X D s t).card +
      2*(oneT X X D s t).card + (vacantFrames X D s t e).card ≤
      2*components X D + localTotalCarry X D s t e := by
  have h := G.localReserve he
  have k := G.frame_limit he
  have := G.many
  have := G.many_t
  have := G.component_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at k
  omega

lemma LocalRay.with_fan (G : LocalRay X D s t) :
    ∃ z ∈ singleEnd X D s, ¬ PlainEnd X D s t z := by
  by_contra! h
  have he : (1:ℝ)^2=1 := by norm_num
  have k := G.localCarry_lower he
  rw [G.total_eq he,sum_eq_zero (fun z hz => show localCarry X D s t 1 z = 0 from
    Nat.sub_eq_zero_of_le (G.plain_share (single_last hz) (h z hz) he))] at k
  have := G.hub_edges
  omega

lemma LocalRay.not_matching (G : LocalRay X D s t) : (hubs X D).Nonempty := by
  obtain ⟨z,hz,h⟩ := G.with_fan
  by_contra h'
  refine h fun a b _ _ hn _ _ => ?_
  rintro ⟨u,F,K⟩
  exact h' ⟨u,hub_of (active_sub F.left) (active_sub F.right) (active_sub K.right)
    hn (G.base_pin F) (G.base_pin K)⟩
end

section
lemma Top.four_structure (G : Top X D s) (hv : (active X D).card ≤ 4) :
    components X D = 2 ∧ hubs X D = ∅ := by
  obtain ⟨a,b,c,d,F⟩ := G.loose
  have he : distMult X D = 2 := by
    rw [← active_eq X D,F.all_four hv,F.base_mult D G.pos]
    simp [(F.ac_le.trans_lt G.gap).ne,(F.ad_le.trans_lt G.gap).ne,
      (F.bc_le.trans_lt G.gap).ne,(F.bd_le.trans_lt G.gap).ne]
  have := G.endpoints
  have := G.component_edges
  have := G.hub_bound
  exact ⟨by omega,card_eq_zero.mp (by omega)⟩

lemma Bad.bare_size (G : Bad X D) (h : hubs X D = ∅) :
    (active X D).card = 2*components X D := by
  have t := tipsD_count X D
  rw [show tipsD X D = active X D by simp [tipsD,h],between_self _ G.pos,active_eq] at t
  have := G.component_edges
  omega

theorem HighThird.has_hub (G : HighThird X D s t) : (hubs X D).Nonempty := by
  by_contra! h
  have he := G.bare_size h
  by_cases hj : 3 ≤ components X D
  · exact G.matching hj h
  have hw := G.four_wet (by omega)
  have := G.endpoints
  exact (G.wet_ray hw (by omega)).not_matching.ne_empty h

theorem HighThird.five_pins (G : HighThird X D s t) : 5 ≤ (active X D).card := by
  by_contra! h
  exact G.has_hub.ne_empty (G.four_structure (by omega)).2
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma echo_short {w : ℝ} (hw : w^2 ≤ s^2) (hp : 0 < l) (hu : l ≤ s)
    (he : (D^2-t^2+l^2)^2 = (4*D^2-w^2)*l^2) : 2*l < 5*(D-s) := by
  have hD := G.pos
  have hg := G.gap
  have hs := G.positive
  have hr := sub_pos.mpr hg
  have hy := sub_pos.mpr ((sq_lt_sq₀ G.tpos.le G.pos.le).mpr (G.lt.trans hg))
  have h₀ : 0.7*D < s := by
    apply (sq_lt_sq₀ (by positivity) hs.le).mp
    linarith only [G.strong_ratio,sq_pos_of_pos hD]
  have h₁ : (2.5*D-0.9*s)*l < D^2-t^2+l^2 := by
    have h' : 0 < 2.5*D-0.9*s := by linarith only [hg,hD]
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    have hk : (2.5*D-0.9*s)^2 < 4*D^2-w^2 := by
      linarith only [hw,mul_pos (sub_pos.mpr h₀) hr,mul_pos hD (sub_pos.mpr h₀),sq_pos_of_pos hD]
    linarith only [he,mul_lt_mul_of_pos_right hk (sq_pos_of_pos hp)]
  have hj : 0 < 2*s-D := by linarith only [G.high,G.pos]
  have hw' : D^2-t^2 ≤ 4*s*(D-s) := by
    linarith only [(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
  by_contra! h
  have hk : 0 < 2.5*D-0.9*s-l-2.5*(D-s) := by linarith only [hu,hs]
  linarith only [hw',h₁,mul_nonneg (sub_nonneg.mpr h) hk.le]

lemma local_mix_limit :
    s^2*((D^2-s^2)/2+4*s*(D-s)+25*(D-s)^2/4)+16*s^2*(D-s)^2 <
      (4*D^2-s^2)*(D^2-s^2) := by
  have hp := sub_pos.mpr G.gap
  have hs := G.positive
  have h : 0 < s*(D-s)*((s-2*(D-s))^2 + s*(D-s)/4 + 12*(D-s)^2) + 4*(D-s)^4 := by
    positivity
  linarith only [h]

lemma local_mix_total {S d : ℝ} (hd : d^2 ≤ s^2) (hS : 1 < S)
    (he : (S*(2*D^2-d^2/2))^2 ≤ D^2*(4*D^2-d^2)) :
    2*(4*D^2-s^2)*(S-1) ≤ d^2 := by
  have hp : 0 < 4*D^2-d^2 := by linarith only [hd,sq_pos_of_pos G.pos,(sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap]
  have hh : S^2*(4*D^2-d^2) ≤ 4*D^2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [he]
  have hk : 2*(4*D^2-s^2) ≤ (S+1)*(4*D^2-d^2) := by
    linarith only [hd,mul_lt_mul_of_pos_right hS hp]
  linarith only [hh,hd,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hS.le)]

set_option maxHeartbeats 500000 in
lemma local_echo_mix {d w α β : ℝ} (hl : 0 ≤ l) (hu : 2*l < 5*(D-s))
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hdd : d ≤ s) (hww : d*w ≤ D^2-t^2)
    (hβ : β ≤ α) (hm : 2*(4*D^2-s^2)*(α+β-1) ≤ d^2)
    (hi : D^2-s^2 = β*(D^2-t^2)+(α+β-1)*w^2)
    (hk : β*(s^2-t^2) ≤ (α+β-1)*(D^2-t^2+l^2)) : False := by
  have hs := G.positive
  have hp := sub_pos.mpr G.gap
  have hx := sub_pos.mpr ((sq_lt_sq₀ G.tpos.le G.pos.le).mpr (G.lt.trans G.gap))
  have hy := sub_pos.mpr ((sq_lt_sq₀ hs.le G.pos.le).mpr G.gap)
  have h₁ : (D^2-s^2)/2 ≤ (α+β-1)*((D^2-s^2)/2+D^2-t^2+l^2+w^2) := by
    linarith only [hi,hk,mul_le_mul_of_nonneg_right hβ hy.le]
  have h₂ : (4*D^2-s^2)*(D^2-s^2) ≤ d^2*((D^2-s^2)/2+(D^2-t^2)+l^2)+(D^2-t^2)^2 := by
    have h' := (sq_le_sq₀ (mul_nonneg hd hw) hx.le).mpr hww
    linarith only [h',mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*D^2-s^2 by linarith only [hy,sq_nonneg D]),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ (D^2-s^2)/2+(D^2-t^2)+l^2+w^2 by positivity)]
  have h₃ : D^2-t^2 ≤ 4*s*(D-s) := by
    have hj : 0 < 2*s-D := by linarith only [G.high,G.pos]
    linarith only [(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
  have h₄ : (D^2-s^2)/2+(D^2-t^2)+l^2 ≤ (D^2-s^2)/2+4*s*(D-s)+25*(D-s)^2/4 := by
    linarith only [h₃,(sq_lt_sq₀ (by positivity) (by positivity)).mpr hu]
  have h₅ := mul_le_mul ((sq_le_sq₀ hd hs.le).mpr hdd) h₄
    (show 0 ≤ (D^2-s^2)/2+(D^2-t^2)+l^2 by positivity) (sq_nonneg _)
  linarith only [h₂,h₅,(sq_le_sq₀ hx.le (by positivity)).mpr h₃,G.local_mix_limit]

end HighThird
end

section
structure WideEcho (X : Finset Pt) (D s t : ℝ) (a b c z x : Pt) : Prop
    extends HighThird X D s t where
  ends : FanEnds X D s a b c
  hz : z ∈ singleEnd X D s
  hx : x ∈ middleD X D a
  zb : dist z b = s
  zc : dist z c = t
  zx : dist z x = t

lemma FanEnds.wide_echo (L : FanEnds X D s a b c) (G : HighThird X D s t)
    (hl : (middleD X D a).card ≤ 1) (h : EchoSeat X D s t a b) :
    ∃ z x, WideEcho X D s t a b c z x := by
  obtain ⟨z,hz,F,hh⟩ := h
  obtain ⟨x,hx,hzx⟩ := L.hit G.toThird F hh
  obtain ⟨y,hy,hn⟩ := exists_mem_ne (show 1 < (fanHits X D t a z).card from hh) x
  obtain ⟨hy,hay,hzy⟩ := mem_fanHits.mp hy
  have he := L.third hx hl hy hay (fun he => G.lt.ne (hzy.symm.trans (he.symm ▸ F.za))) hn
  exact ⟨z,x,G,L,hz,hx,F.za,he ▸ hzy,hzx⟩

namespace WideEcho
variable (O : WideEcho X D s t a b c z x)
include O

lemma ax : dist a x = D := (mem_middleD.mp O.hx).2.1
lemma small : 2*dist a z < 5*(D-s) := by
  have h : x ≠ c := fun k => (mem_middleD.mp O.hx).2.2 (k.symm ▸ O.ends.hc)
  have hn := active_ne_rest O.ends.U.left (rim_sub (single_sub O.hz))
  have he := corner_sq h hn O.ax O.ends.uc O.zx O.zc
  exact O.echo_short (sq_cap (O.cap _ (mem_middleD.mp O.hx).1 _ O.ends.xc
    (O.no_triangle O.ends.xu (mem_middleD.mp O.hx).1 O.ends.xc O.ax O.ends.uc)))
    (dist_pos.mpr hn) ((dist_comm _ _).trans_le (O.rest_limit (rim_sub (single_sub O.hz)) O.ends.xu))
    (by linarith only [he])

lemma mirrored (F : WideEcho X D s t a c b u y) :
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

lemma centered (F : WideEcho X D s t a c b u x) : dist b x = dist c x := by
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

end WideEcho
end

section
namespace FanEnds
variable (L : FanEnds X D s a b c) (G : HighThird X D s t)
include L G

lemma wide_oppose (hx : x ∈ middleD X D a) (F : FanEdge X D s a b x y)
    (J : FanEdge X D t a b c y) (hz : 2*dist a z < 5*(D-s)) (hzx : dist z x = t)
    (h : (dist z b = s ∧ t ≤ dist z c) ∨ (t ≤ dist z b ∧ dist z c = s)) :
    dist c x < dist b x := by
  by_contra! hh
  obtain ⟨α,β,hα,hβ,hS,he⟩ := (L.mix hx).deficit L.ua L.uc F.ax
  have hm : 2*(4*D^2-s^2)*(α+β-1) ≤ dist b c^2 := by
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
    exact G.local_mix_total (sq_cap L.ac) hS hl
  have h₁ := he b
  have h₂ := he c
  rw [dist_self,dist_comm c b,F.ab,dist_comm x b] at h₁
  rw [dist_self,L.uc,dist_comm x c] at h₂
  have hba : β ≤ α := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (dist_pos.mpr L.ne))
    linarith only [h₁,h₂,sq_cap hh]
  refine G.local_echo_mix dist_nonneg hz dist_nonneg dist_nonneg L.ac (G.product J) hba hm ?_ ?_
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

lemma wide_longer (hl : (middleD X D a).card ≤ 1) (h : Rise X D s t a b)
    (hh : 0 < (fanEchoes X D s t a).card + (middleHits X D s t a).card) :
    ∃ x ∈ middleD X D a, dist c x < dist b x := by
  obtain ⟨x,hx,y,F,J⟩ := L.rise_edge G.toThird hl h
  refine ⟨x,hx,?_⟩
  rcases Nat.add_pos_iff_pos_or_pos.mp hh with k|k
  · obtain ⟨d,hd⟩ := card_pos.mp k
    obtain ⟨hd,h'⟩ := mem_filter.mp hd
    rcases L.cases hd with rfl|rfl
    · obtain ⟨z,u,O⟩ := L.wide_echo G hl h'
      obtain rfl := card_le_one.mp hl _ hx _ O.hx
      exact L.wide_oppose G hx F J O.small O.zx (.inl ⟨O.zb,O.zc.ge⟩)
    obtain ⟨z,u,O⟩ := L.rev.wide_echo G hl h'
    obtain rfl := card_le_one.mp hl _ hx _ O.hx
    exact L.wide_oppose G hx F J O.small O.zx (.inr ⟨O.zc.ge,O.zb⟩)
  obtain ⟨u,hu⟩ := card_pos.mp k
  obtain ⟨hu,_,_,z,K,hzu⟩ := mem_filter.mp hu
  obtain rfl := card_le_one.mp hl _ hx _ hu
  exact L.wide_oppose G hx F J (by linarith only [K.thin.slim G.high,G.gap]) hzu
    (.inl ⟨K.end_s L.ha,G.lt.le.trans_eq (K.end_s L.hc).symm⟩)

lemma wide_no_pair (hl : (middleD X D a).card ≤ 1) (h : Rise X D s t a b)
    (hd : 2 ≤ (fanEchoes X D s t a).card) : False := by
  have he : fanEchoes X D s t a = visible X a D :=
    eq_of_subset_of_card_le (filter_subset _ _) ((G.ends_card L.vu).le.trans hd)
  obtain ⟨x,hx,h'⟩ := L.wide_longer G hl h (by omega)
  obtain ⟨z,u,O⟩ := L.wide_echo G hl (mem_filter.mp (show b ∈ fanEchoes X D s t a from he.symm ▸ L.ha)).2
  obtain ⟨w,v,J⟩ := L.rev.wide_echo G hl (mem_filter.mp (show c ∈ fanEchoes X D s t a from he.symm ▸ L.hc)).2
  obtain rfl := card_le_one.mp hl _ hx _ O.hx
  obtain rfl := card_le_one.mp hl _ O.hx _ J.hx
  exact h'.not_ge (O.centered J).le

end FanEnds
end

section
lemma HighThird.fan_cost (G : HighThird X D s t) (ha : a ∈ hubs X D) :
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
        obtain ⟨_,x,O⟩ := L.wide_echo G hl hh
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
      obtain ⟨x,hx,h₁⟩ := L.wide_longer G hl eb hh
      obtain ⟨y,hy,h₂⟩ := L.rev.wide_longer G hl ec hh
      rw [card_le_one.mp hl _ hx _ hy] at h₁
      exact h₁.asymm h₂
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (fanRises X D s t a).card by omega)
    obtain ⟨hb,h⟩ := mem_filter.mp hb
    obtain ⟨_,L⟩ := G.another_end ha hb
    exact L.wide_no_pair G hl h (by omega)
  omega

lemma HighThird.echo_total (G : HighThird X D s t) :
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
namespace LocalSlot
variable (J : LocalSlot X D s t e z a b p q)
include J

lemma backed (G : LocalRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) (H : Base (active X D) u a) : Base (active X D) u x := by
  have h₁ := G.fan_cap H J.joined.hb (G.jump_apart J.skip)
  apply G.pin_base (active_sub H.left) (outer_X hx)
  by_contra k
  exact h.skew (J.joined.small_toward J.toLocalRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) H h₁
    (G.cap _ (active_sub H.left) _ (outer_X hx) k))

lemma terminal (G : LocalRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) : a ∈ tipsD X D ∧ Base (active X D) p x := by
  have hb := J.backed G hx hzx h J.pin
  refine ⟨mem_sdiff.mpr ⟨J.joined.va,?_⟩,hb⟩
  intro ha
  obtain ⟨u,hu,v,hv,hn,hau,hav⟩ := hub_pair ha
  have U := (G.pin_base J.joined.ha hu hau).flip
  have V := (G.pin_base J.joined.ha hv hav).flip
  exact hn (G.common_unique U (J.backed G hx hzx h U) V (J.backed G hx hzx h V) h.bc.symm)

lemma side_choice (G : LocalRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t) :
    (a ∈ tipsD X D ∧ Base (active X D) p x) ∨
    (b ∈ tipsD X D ∧ Base (active X D) q x) := by
  rcases spin_cases J.joined.sign (G.angled J.hz J.joined.ha hx J.joined.za hzx) with h|h
  · have k := (spin_cases J.joined.sign (G.angled J.hz J.joined.hb hx J.joined.zb hzx)).resolve_right
      (fun k => G.between_skip J.skip.edge (last_X J.hz) hx h k)
    exact .inr (J.rev.terminal G hx hzx (spin_neg.mpr k))
  exact .inl (J.terminal G hx hzx h)

end LocalSlot

lemma local_seat_hits (H : LocalRay X D s t) (F : FanSeat X D s t u a z)
    (hz : z ∈ lastLayer X D s) (h : a ∈ tipsD X D ∨ z ∈ cornersY X D s) :
    2*(fanHits X D t u z).card ≤ seatPrice X D s t z (u,a) := by
  have h₁ := (card_le_card (fanHits_sub F.xu)).trans (H.outer_t hz)
  simp only [seatPrice,if_pos F,seatBase,if_pos h,flagN]
  split <;> omega
end

section
namespace LocalReach
variable (F : LocalReach X D s t e z a b)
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

lemma other_gap (U : Base (active X D) u a)
    (B : Base (active X D) u b) (ha : a ∈ hubs X D) (J : Jump (outer X D s) (-e) a c p q) :
    dist p b ≤ s := by
  have P := (F.base_outer F.va).mp J.start.toBase
  refine F.diff U B P.flip ?_
  rintro rfl
  exact (mem_sdiff.mp (F.is_tipD (F.tip U B) ((F.tip_outer F.va).mp J.start))).2 ha

end LocalReach
end

section
namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma one_bill (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    nodes X D s t z ≤ localBandTotal X D s t f z + seatSum X D s t z := by
  by_cases h : SameFan X D a b
  · obtain ⟨u,U,B⟩ := h
    have S := F.seat ho U B
    by_cases ha : a ∈ hubs X D
    · exact ((min_le_right _ _).trans (F.hub_leaf U B ha)).trans
        (S.paid_one.trans (Nat.le_add_left _ _))
    exact (nodes_le _ _ _ _ _).trans ((S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,ha⟩))).trans
      (Nat.le_add_left _ _))
  by_cases h' : 0 < tDegree X D s t z
  · have M : LocalBand X D s t e z a b := ⟨F,F.next_jump ho h,.inl h'⟩
    exact ((le_max_right _ _).trans (M.charge hf)).trans (Nat.le_add_right _ _)
  unfold nodes
  omega

lemma double_bill (K : LocalReach X D s t e z a c) (hbc : b ≠ c)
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

lemma both_fans (K : LocalReach X D s t (-e) z a c)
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

lemma fan_jump (K : LocalReach X D s t (-e) z a c)
    (U : Base (active X D) u a) (B : Base (active X D) u b)
    (hc : ¬ SameFan X D a c) (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ localBandTotal X D s t f z + seatSum X D s t z := by
  have S := F.seat ho U B
  have J := K.next_jump ho hc
  by_cases h : a ∈ hubs X D
  · have hh := F.other_side K
    have M : LocalBand X D s t (-e) z a c :=
      ⟨K,J,.inr ⟨b,F.xb,F.zb,hh.rev,F.ab,ho,fun _ _ H => F.other_gap U B h H⟩⟩
    obtain ⟨p,q,H⟩ := J
    have hi := K.flat (by simpa using F : LocalReach X D s t (- -e) z a b)
      (M.pin H) (K.jump_cap H) (F.other_gap U B h H)
    have hk := M.charge hf
    unfold forkCost at hk
    have := S.paid_one
    unfold nodes;omega
  have hp := S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,h⟩))
  by_cases h' : 0 < tDegree X D s t z
  · have M : LocalBand X D s t (-e) z a c := ⟨K,J,.inl h'⟩
    have hk := M.charge hf
    unfold forkCost at hk
    omega
  unfold nodes;omega

lemma two_bill (K : LocalReach X D s t r z a c) (hbc : b ≠ c)
    (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ localBandTotal X D s t f z + seatSum X D s t z := by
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

end LocalReach
end

section
lemma LocalRay.seat_cover (G : LocalRay X D s t) (hz : z ∈ cornersY X D s) :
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
    exact local_seat_hits G (mem_filter.mp hu).2 (single_last (heavy_sub hz)) (.inr hz)
  omega

lemma LocalSlot.not_fixed (J : LocalSlot X D s t e z a b p q) :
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

lemma LocalSlot.unmet_empty (J : LocalSlot X D s t e z a b p q)
    (G : LocalRay X D s t) : unmet X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  rcases J.side_choice G hx hzx with ⟨_,H⟩|⟨_,H⟩
  · exact hn ⟨p,a,J.fan_seat J.hz J.pin H J.joined.za hzx J.not_fixed,J.base_pin H⟩
  exact hn ⟨q,b,J.fan_seat J.hz J.rev.pin H J.joined.zb hzx J.rev.not_fixed,J.base_pin H⟩

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma lone_pay (hz : z ∈ singleEnd X D s) (he : e^2=1)
    (ho : (shell (outer X D s) z s).card ≤ 1) : localCarry X D s t e z ≤ seatSum X D s t z := by
  rw [localCarry,single_charge hz]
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
    localCarry X D s t e z ≤ seatSum X D s t z := by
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
  rw [localCarry,single_charge hz]
  have := H.charge he
  have := G.last_outer (single_last hz)
  omega

end LocalRay
end

section
lemma LocalReach.no_seam (F : LocalReach X D s t e z a b) (U : Base (active X D) u a)
    (B : Base (active X D) u b) (J : Jump (outer X D s) e a c p q) : False := by
  have hp := (F.tip U B).unique ((F.tip_outer F.va).mp J.start)
  subst p
  exact (F.partner U.flip).rot.rot.skew (((F.tip_outer U.left).mp J.end_left).last B F.face.bc.symm)

lemma LocalSlot.no_hub (J : LocalSlot X D s t e z a b p q)
    (G : LocalRay X D s t) (ha : a ∈ hubs X D)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) (h : SameFan X D a x) : False := by
  obtain ⟨u,U,B⟩ := h
  obtain ⟨f,F⟩ := G.reach J.hz J.joined.ha hx J.joined.za hzx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans J.joined.sign.symm) with rfl|rfl
  · exact F.no_seam U B J.skip
  exact (mem_sdiff.mp (J.terminal G hx hzx (spin_neg.mp F.face)).1).2 ha

namespace FanSeat
variable (F : FanSeat X D s t u a z) (G : LocalRay X D s t)
include F G

lemma local_opposite (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s) :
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

lemma local_blocks_solo (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s)
    (hy : y ∈ singleEnd X D s) (hya : dist y a = s) : y ∈ cornersY X D s := by
  obtain ⟨v,c,K,hn⟩ := F.local_opposite G ha hz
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
lemma LocalRay.inside_price (G : LocalRay X D s t) (ha : a ∈ hubs X D) :
    (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) ≤
      (shell (hubs X D) a D).card + 2 * flagN (2 ≤ (claimants X D s t a).card) := by
  by_cases h : ∃ u ∈ shell (hubs X D) a D, FrontSeat X D s t u a
  · obtain ⟨u,hu,z,hz,F⟩ := h
    obtain ⟨v,b,K,hn⟩ := F.local_opposite G ha hz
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
        exact h ⟨y,F.local_blocks_solo G ha hz hy H.za,H⟩)]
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

lemma LocalRay.seat_upper (G : LocalRay X D s t) :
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

lemma LocalRay.seat_and_arm (G : LocalRay X D s t) (he : e^2=1) :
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
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma local_inside (G : LocalRay X D s t) (hy : y ∈ X) (hzy : dist z y = t) : dist b y ≤ s := by
  apply G.cap _ F.xb _ hy
  intro hby
  exact (G.s_other (single_last F.yz) (G.pin_base F.xb hy hby) F.zb).ne hzy

lemma local_level (G : LocalRay X D s t) (hy : y ∈ X) (hzy : dist z y = t) (hn : dist a y ≠ D) :
    dist a y = s := by
  apply G.next F.xa hy (G.cap _ F.xa _ hy hn)
  by_contra! h
  have hy₁ := along_eq a b y
  have hy₂ := along_eq a c y
  rw [F.ab] at hy₁
  rw [F.ac] at hy₂
  have h₂ : along a b z < along a b y + along a c y := by
    linarith only [hy₁,hy₂,sq_cap (F.local_inside G hy hzy),sq_cap (F.swap.local_inside G hy hzy),
      F.gap_sq,F.proj_b,sq_nonneg (dist a y)]
  have h' := along_eq a z y
  rw [hzy] at h'
  have h₃ : 2*along a z y ≤ dist a z^2 := by linarith only [h',sq_cap h]
  linarith only [F.proj_both y,mul_le_mul_of_nonneg_left h₃ F.proj_pos.le,
    mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos (dist_pos.mpr F.az))]

lemma local_adjacent (G : LocalRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hv : v ∈ X) (hbv : dist b v = D) (hn : v ≠ a) : dist v y = D := by
  by_contra hf
  have hcv : dist c v ≤ s := by
    apply G.cap c F.xc v hv
    exact fun h => G.no_four F.xa hv F.xb F.xc hn.symm F.ne F.ab F.ac
      ((dist_comm _ _).trans hbv) ((dist_comm _ _).trans h)
  have hvy := G.cap v hv y hy hf
  have hby := F.local_inside G hy hzy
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
    linarith only [hb,sq_cap hby,sq_pos_of_pos F.pos]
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

lemma local_terminal (G : LocalRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hk : ¬ CoveredT X D s t z y) : b ∈ tipsD X D := by
  refine mem_sdiff.mpr ⟨F.vb,fun hb => ?_⟩
  obtain ⟨v,hv,hn⟩ := exists_mem_ne (show 1 < (shell X b D).card from (mem_heavy.mp hb).2) a
  obtain ⟨hv,hbv⟩ := mem_shell.mp hv
  exact hk (F.covers G.toThird hy hzy hv hbv hn (F.local_adjacent G hy hay hzy h hv hbv hn))

end FixedCorner
end

section
lemma LocalRay.debt_use (G : LocalRay X D s t) (hA : A ⊆ X)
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
  have hay := F.local_level G (hA hy) hzy h
  rcases le_total (dist b y) (dist c y) with h|h
  · have W : Way X D s t a b c z y := ⟨F,F.local_terminal G (hA hy) hay hzy h hk,
      hA hy,hay,hzy,h,hk⟩
    exact ⟨(a,b),mem_union_right _ (mem_filter.mpr ⟨W.dir,c,z,y,W,hy⟩),.inr ⟨c,W⟩⟩
  have W : Way X D s t a c b z y := ⟨F.swap,F.swap.local_terminal G (hA hy) hay hzy h hk,
    hA hy,hay,hzy,h,hk⟩
  exact ⟨(a,c),mem_union_right _ (mem_filter.mpr ⟨W.dir,b,z,y,W,hy⟩),.inr ⟨b,W⟩⟩

lemma LocalRay.debt_total (G : LocalRay X D s t) (hA : A ⊆ X) :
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
namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma fixed_pay (hz : z ∈ fixedY X D s) (e : ℝ) :
    localCarry X D s t e z ≤ seatSum X D s t z +
      ((debts X X D s t z).card + (debts X (outer X D s) D s t z).card) := by
  have h := fixedY_sub hz
  have hy := heavy_sub h
  have hh := G.seat_cover h
  have := G.last_outer (single_last hy)
  have := debts_split X D s t z
  change _ ≤ _ + (_ + (unmet X D s t z).card)
  rw [localCarry,single_charge hy,nodes,tDegree]
  omega

lemma localCarry_total (he : e^2=1) :
    localTotalCarry X D s t e ≤ (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
      (2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) := by
  let f := fun z => (debts X X D s t z).card + (debts X (outer X D s) D s t z).card
  have h (z : Pt) (hz : z ∈ singleEnd X D s) :
      localCarry X D s t e z ≤ seatSum X D s t z + if z ∈ fixedY X D s then f z else 0 := by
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
  have := G.localReserve he
  have := G.localCarry_total he
  have := G.seat_and_arm he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  omega

end LocalRay

lemma LocalRay.budget (G : LocalRay X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t ≤
      4*X.card + 2*(claims X D s t).card +
        (clashes X X D s t).card + (clashes X (outer X D s) D s t).card := by
  have := G.raw_budget he
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  omega

lemma LocalRay.loss_limit (G : LocalRay X D s t) :
    2 + 2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t ≤
      (claims X D s t).card + (clashes X X D s t).card := by
  have := G.budget (show (1:ℝ)^2=1 by norm_num)
  have := G.many
  have := G.many_t
  have := card_le_card (clash_le (D:=D) (s:=s) (t:=t) (show outer X D s ⊆ X from outer_X))
  omega
end

section
lemma LocalRay.claim_pair (G : LocalRay X D s t) (ha : a ∈ claims X D s t) :
    ∃ u v, FanEnds X D s a u v ∧ FrontSeat X D s t u a ∧ FrontSeat X D s t v a ∧
      u ∈ hubs X D ∧ v ∈ hubs X D := by
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp h
  obtain ⟨hu,F⟩ := mem_filter.mp hu
  obtain ⟨hv,K⟩ := mem_filter.mp hv
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hv,hav⟩ := mem_shell.mp hv
  exact ⟨u,v,G.fan_hubs hu hv (hubs_X ha) hau hav hn,F,K,hu,hv⟩

lemma FanEnds.local_forward (L : FanEnds X D s a u v) (G : LocalRay X D s t)
    (h : FrontSeat X D s t v a) :
    ∃ b z, FixedCorner X D s u a b z ∧ FanSeat X D s t v a z := by
  obtain ⟨z,hz,F⟩ := h
  obtain ⟨w,b,K,hn⟩ := F.local_opposite G L.vu hz
  have hw : w ∈ visible X a D := G.hub_visible K.hub ((dist_comm _ _).trans K.ab)
  obtain rfl := (L.cases hw).resolve_right hn.symm
  exact ⟨b,z,K,F⟩

lemma FixedCorner.local_forward (F : FixedCorner X D s u a b z) (G : LocalRay X D s t)
    (K : FanSeat X D s t v a z) (hn : u ≠ v) (hx : x ∈ X) (hvx : dist v x = D)
    (hzx : dist z x = t) : dist u x = s := by
  apply F.local_level G hx hzx
  intro hux
  refine G.no_four F.xa K.xu F.xb hx hn ?_ F.ab hux K.ua hvx
  exact fun h => G.lt.ne (hzx.symm.trans (h ▸ F.zb))

lemma LocalRay.chosen (G : LocalRay X D s t) :
    ∃ a b c z y, FixedCorner X D s a b c z ∧ y ∈ X ∧ dist a y = s ∧ dist z y = t := by
  rcases (Nat.add_pos_iff_pos_or_pos.mp (show 0 < (claims X D s t).card +
    (clashes X X D s t).card by have := G.loss_limit;omega)) with h|h
  · obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨u,v,L,_,hv,_,_⟩ := G.claim_pair ha
    obtain ⟨b,z,F,K⟩ := L.local_forward G hv
    obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
    exact ⟨u,a,b,z,x,F,hx,F.local_forward G K L.ne hx hvx hzx,hzx⟩
  obtain ⟨o,ho⟩ := card_pos.mp h
  obtain ⟨_,c,z,y,H,_⟩ := mem_filter.mp (mem_inter.mp ho).2
  exact ⟨o.1,o.2,c,z,y,H.toFixedCorner,H.hy,H.ay,H.zy⟩

lemma LocalRay.has_fixed (G : LocalRay X D s t) : (fixedHubs X D s).Nonempty := by
  obtain ⟨a,_,_,_,_,F,_⟩ := G.chosen
  exact ⟨a,F.marked⟩
end

section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma local_t (G : LocalRay X D s t) (hy : y ∈ X) (hzy : dist z y = t) :
    dist b y ≤ t ∨ dist c y ≤ t := by
  by_contra! h
  have hby := G.next F.xb hy (F.local_inside G hy hzy) h.1
  have hcy := G.next F.xc hy (F.swap.local_inside G hy hzy) h.2
  have he := corner_sq F.ne (ne_of_length hzy G.tpos) F.zb F.zc
    ((dist_comm _ _).trans hby) ((dist_comm _ _).trans hcy)
  rw [hzy] at he
  have h' : t^2 < 4*s^2-dist b c^2 := by
    linarith only [sq_cap F.cap_bc,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,
      sq_pos_of_pos G.positive]
  linarith only [he,mul_lt_mul_of_pos_right h' (sq_pos_of_pos G.tpos)]

lemma local_bound (G : LocalRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) : s*dist a z < s^2-t^2 := by
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  have h₃ := along_eq a z y
  rw [F.ab,hay] at h₁
  rw [F.ac,hay] at h₂
  rw [hay,hzy] at h₃
  have h₄ : D^2+(s^2-t^2)/2 ≤ along a b y + along a c y := by
    rcases F.local_t G hy hzy with h|h
    · linarith only [h₁,h₂,sq_cap h,sq_cap (F.swap.local_inside G hy hzy)]
    linarith only [h₁,h₂,sq_cap h,sq_cap (F.local_inside G hy hzy)]
  have h₅ : 0 < along a z y := by
    linarith only [h₃,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg (dist a z)]
  have hr := dist_pos.mpr F.az
  have hd := ((dist_comm _ _).trans_le (F.rest_limit F.hz F.xa)).trans_lt F.gap
  have hk : s*(D-dist a z/2) < D*(D-dist a z) := by
    linarith only [mul_lt_mul_of_pos_left (F.thin.slim G.high) G.pos,
      mul_lt_mul_of_pos_right G.high hr]
  apply lt_of_mul_lt_mul_left _ (mul_pos hr (show 0 < D-dist a z/2 by linarith only [hd,hr])).le
  linarith only [F.proj_both y,mul_lt_mul_of_pos_right F.axial h₅,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg (dist a z)),congrArg (fun m => D*dist a z*m) h₃,
    mul_lt_mul_of_pos_left hk (sq_pos_of_pos hr)]

end FixedCorner
end

section
namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma scale : s*(D-s) < s^2-t^2 := by
  obtain ⟨_,_,_,_,_,F,hy,h,h'⟩ := G.chosen
  exact (mul_lt_mul_of_pos_left F.radial G.positive).trans (F.local_bound G hy h h')

lemma wide_gap : 3*(D-s) < 2*(D-t) := by
  apply lt_of_mul_lt_mul_left _ G.positive.le
  linarith only [G.scale,sq_pos_of_pos (sub_pos.mpr G.lt)]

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

lemma few_extras : middleTotal X D s t = 0 := by
  refine sum_eq_zero fun a _ => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro x hx
  obtain ⟨hm,_,_,_,F,_⟩ := mem_filter.mp hx
  exact (notMem_empty x) (G.fixed_empty F ▸ hm)

lemma forced (M : Minimal X l) (hb : b ∈ X) (hw : w ∈ rest X D) (hab : dist a b = D)
    (haw : dist a w = l) : dist w b = s :=
  G.next (rest_sub hw) hb (G.rest_limit hw hb)
    (by linarith only [G.thin_gap M,hab,haw,dist_triangle a w b])

lemma shortest_corner (M : Minimal X l) (L : FanEnds X D s a b c) (hw : w ∈ rest X D)
    (haw : dist a w = l) : FixedCorner X D s a b c w :=
  ⟨G.toTop,L.xu,L.xa,L.xc,L.ne,L.ua,L.uc,hw,
    G.forced M L.xa hw L.ua haw,G.forced M L.xc hw L.uc haw⟩

end LocalRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real

section
namespace Way
variable (F : Way X D s t a b c z y)
include F

lemma local_across (G : LocalRay X D s t) : 0 < turn b z a * turn b z y := by
  have hy := along_eq a b y
  have hu₂ := coords a b y
  have hz := coords a b z
  rw [F.ab,F.ay] at hy hu₂
  rw [F.ab] at hz
  have hu : 0 < along a b y := by
    linarith only [hy,sq_cap (F.local_inside G F.hy F.zy),
      sq_pos_of_pos F.pos]
  have hp : D*(D-s) < along a b z := by
    linarith only [F.proj_b,(sq_lt_sq₀ (sub_pos.mpr F.gap).le dist_nonneg).mpr F.radial]
  have hp' : along a b z < D^2 := by
    linarith only [F.proj_b,F.gap_sq,sq_pos_of_pos F.positive]
  have hh := along_eq a z y
  have hd := coord_dot a b z y
  rw [F.ay,F.zy] at hh
  rw [F.ab] at hd
  have hj : 0 < 2*s-D := by linarith only [F.high,F.pos]
  have hl : (D-s)^2 ≤ along a b z-along a z y := by
    linarith only [F.proj_b,hh,(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
  have h₁ : along a b z*(D^2-along a b y)-turn a b z*turn a b y ≥ D^2*(D-s)^2 := by
    linarith only [hd,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]
  have h₃ : turn a b z^2 = (along a b z-D*(D-s))*(2*D^2-along a b z-D*(D-s)) := by
    linarith only [hz,congrArg (fun w => D^2*w) F.proj_b]
  have k := way_roof F.pos F.positive F.gap hp hp' hu hu₂ h₁ (F.corner_near_side F.ay F.near) h₃
  have hc := coord_cross b a z y
  rw [turn_rev b a z,turn_rev b a y,dist_comm b a,F.ab] at hc
  have h₄ := backward_coords a b z
  have h₅ := backward_coords a b y
  rw [F.ab] at h₄ h₅
  rw [← turn_cycle a b z]
  apply pos_of_mul_pos_right _ (sq_nonneg D)
  linarith only [k,congrArg (fun w => turn a b z*w) hc,
    congrArg (fun w => turn a b z*turn a b y*w) h₄,congrArg (fun w => turn a b z^2*w) h₅]

lemma local_opposite (G : LocalRay X D s t) (W : FanSeat X D s t a b w) :
    turn b z w * turn b z y < 0 := by
  have M := F.contact F.hub F.ends.U F.hz F.zb
  have h₀ := (W.other F.xc F.ac F.ne).trans_lt G.lt
  have h : bend b a z < bend b a w :=
    lt_of_le_of_ne (M.closer W.toFanContact F.xc F.ac F.ne (h₀.le.trans_eq F.zc.symm))
      (fun e => h₀.ne (by rw [← M.same W.toFanContact e,F.zc]))
  obtain ⟨e,he,ht⟩ := dir_of_ne (right_ne_zero_of_mul (W.linked_turn F.xc F.ac F.ne).ne')
  have ht' : Spin e b a c := ht
  have hz := Spin.transport ht' he (M.linked_turn F.xc F.ac F.ne)
  have hw := Spin.transport ht' he (W.linked_turn F.xc F.ac F.ne)
  have hu := cos_lt_cos_of_nonneg_of_le_pi (bend_pos0 _ _ _) (bend_pi _ _ _) h
  have h₁ := bend_cos b a z
  have h₂ := bend_cos b a w
  have h₃ := along_eq b a w
  rw [M.au,M.az] at h₁
  rw [W.au,W.az] at h₂ h₃
  have hj : 0 ≤ along b a w := by
    linarith only [h₃,sq_cap ((dist_comm _ _).trans_le W.zu),sq_nonneg D]
  have hh : along b a w < along b a z :=
    by linarith only [h₁,h₂,mul_lt_mul_of_pos_right hu (mul_pos F.pos F.positive)]
  have hk := spin_closer hz hw hj (by rw [M.az,W.az];exact mul_lt_mul_of_pos_left hh F.positive)
  have hx : Spin e b y z := spin_neg.mp (Spin.transport hz.rev (sign_neg he) (by rw [mul_comm];exact F.local_across G))
  have hneg := signed_product he hk hx
  rwa [turn_swap b y z,mul_neg,neg_pos] at hneg

lemma local_apart (G : LocalRay X D s t) (W : FanSeat X D s t a b w) : t < dist w y := by
  have h₁ := along_eq b z y
  have h₂ := along_eq b w y
  have h₃ := (dist_comm _ _).trans F.zb
  rw [h₃,F.zy] at h₁
  rw [W.az] at h₂
  have hp : 0 < along b z y :=
    by linarith only [h₁,(sq_lt_sq₀ G.tpos.le F.positive.le).mpr G.lt,sq_nonneg (dist b y)]
  have h₄ := along_upper b z w
  rw [h₃,W.az] at h₄
  have hh := coord_dot b z w y
  rw [h₃] at hh
  have hl : along b w y < along b z y := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    linarith only [hh,F.local_opposite G W,mul_le_mul_of_nonneg_right h₄ hp.le]
  exact (sq_lt_sq₀ G.tpos.le dist_nonneg).mp (by linarith only [h₁,h₂,hl])

end Way
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace Way
variable (F : Way X D s t a b c z y)
include F

lemma local_other_t (G : LocalRay X D s t) (W : FanSeat X D s t a b w) : dist w c = t := by
  obtain ⟨x,hx,hax,hwx⟩ := W.exists_t
  rcases G.no_extra F.toFixedCorner hx hax with rfl|rfl
  · exact (G.lt.ne (hwx.symm.trans W.za)).elim
  exact hwx

end Way

namespace Way
variable (F : Way X D s t a b c z y) (G : LocalRay X D s t)
  (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
include F G W J

lemma local_places :
    (y = q ∧ w = p) ∨ (y = q ∧ inSlot X D s w b q) ∨
    (w = p ∧ inSlot X D s y a p) := by
  have h := F.local_apart G W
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

lemma local_sides : (dist a q = s ∧ dist b p = s) ∨
    (dist a q = s ∧ HasSlot X D s b q) ∨ (dist b p = s ∧ HasSlot X D s a p) := by
  rcases F.local_places G W J with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl ⟨F.ay,W.az⟩
  · exact Or.inr (Or.inl ⟨F.ay,w,h⟩)
  exact Or.inr (Or.inr ⟨W.az,y,h⟩)

lemma local_out (hy : y ∈ outer X D s) : y = q ∧ dist a q = s ∧
    (w = p ∨ inSlot X D s w b q) := by
  obtain rfl := (F.y_after J.seam hy).unique J.other
  refine ⟨rfl,F.ay,?_⟩
  rcases F.local_places G W J with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h
  exact (outer_disjoint_last hy h.1).elim

end Way
end

section
lemma inSlot.local_joined (h : inSlot X D s z a p) (G : LocalRay X D s t)
    (J : Jump (outer X D s) e a p b q) : LocalSlot X D s t e z a p b q := by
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

lemma Way.local_outer_eq (F : Way X D s t a b c z y) (G : LocalRay X D s t)
    (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
    (h : dist a q = s) : y = q := by
  rcases F.local_places G W J with ⟨k,_⟩|⟨k,_⟩|⟨_,k⟩
  · exact k
  · exact k
  have hh := (k.local_joined G J).rev.hit (single_last F.yz) ((dist_comm _ _).trans F.zy)
    ((dist_comm _ _).trans h)
  exact ((F.away (outer_X J.other.right) h.le).ne ((dist_comm _ _).trans hh)).elim

lemma LocalRay.with_end (G : LocalRay X D s t)
    (J : Jump (outer X D s) e a p b q) (h : 0 < endCost X D s t a b) :
    (dist a q = s ∧ dist b p = s) ∨
    (dist a q = s ∧ HasSlot X D s b q) ∨ (dist b p = s ∧ HasSlot X D s a p) := by
  rw [endCost] at h
  rcases cost_split h with h|h
  · obtain ⟨_,_,_,_,F,W,_⟩ := clash_witness (pos_way h)
    exact F.local_sides G W J
  obtain ⟨_,_,_,_,F,W,_⟩ := clash_witness (pos_way h)
  rcases F.local_sides G W J.swap with k|k|k
  · exact Or.inl k.symm
  · exact Or.inr (Or.inr k)
  exact Or.inr (Or.inl k)

lemma LocalRay.one_side (G : LocalRay X D s t)
    (J : Jump (outer X D s) e a p b q) (k : dist a q ≠ s) (hc : 0 < endCost X D s t a b) :
    dist b p = s ∧ HasSlot X D s a p :=
  ((G.with_end J hc).resolve_left (fun h => k h.1)).resolve_left (fun h => k h.1)

lemma LocalRay.single_pins (G : LocalRay X D s t) (J : Jump (outer X D s) e a p b q)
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

section
structure LocalCenter (X : Finset Pt) (D s t e : ℝ) (z a b p x : Pt) : Prop
    extends LocalBand X D s t e z a b where
  key : Base (active X D) p a
  hx : x ∈ X
  hzx : dist z x = t
  axis : WideRay e z x a b
  ax_le : dist a x ≤ s
  px : dist p x = s
  pb : dist p b = s

namespace LocalBand
variable (F : LocalBand X D s t e z a b)
include F

lemma center_or (J : Jump (outer X D s) e a b p q) :
    (dist p b < s ∧ ¬HasSlot X D s a b) ∨ ∃ x, LocalCenter X D s t e z a b p x := by
  have B := F.pin J
  have H := F.cap_edge J
  rcases F.second with h|⟨x,hx,hzx,M,ha,_,k⟩
  · obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp h
    rcases F.division hx hzx with M|M
    · refine Or.inl ⟨F.escape M hx hzx B,?_⟩
      rintro ⟨y,hy,hya,hyb⟩
      have := F.locked M hx hzx hy hya (F.lt.le.trans_eq hyb.symm)
      subst y
      exact F.lt.ne (F.zb.symm.trans hyb)
    obtain ⟨u,v⟩ := F.outside M hx hzx B H
    exact Or.inr ⟨x,F,B,last_X hx,hzx,M.widen,(dist_comm _ _).trans_le (F.rest_limit (last_rest hx) F.xa),u,v⟩
  obtain ⟨u,v⟩ := F.side_pins M hx hzx ha B H (k _ _ J)
  exact Or.inr ⟨x,F,B,hx,hzx,M,ha,u,v⟩

end LocalBand

namespace LocalCenter
variable (F : LocalCenter X D s t e z a b p x)
include F

lemma xp : p ∈ X := active_sub F.key.left

lemma pa : dist p a = D := F.base_pin F.key

lemma neq : x ≠ b := F.axis.span.bc

end LocalCenter
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LocalCenter
variable (F : LocalCenter X D s t e z a b p x)
include F

lemma radius : D-s ≤ dist p z ∧ dist p z ≤ t :=
  ⟨by linarith only [dist_triangle p z a,F.pa,F.za],
    (dist_comm _ _).trans_le (F.s_other F.hz F.key.flip F.za).le⟩

lemma chord_small : dist p z < D-t :=
  (F.chord_height F.hx F.xb F.neq (active_ne_rest F.key.left (last_rest F.hz))
    F.px F.pb F.hzx F.zb F.radius.1 F.radius.2).1

lemma skew_small (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    ((TwoShape X D ∧ a ∈ tipsD X D) ∨ (components X D = 1 ∧ 0.775*D ≤ s)) ∧
    s < 0.81*D ∧ (0.775*D ≤ s → D^2-s^2 < 2*(s^2-t^2)) := by
  have k : along z x b < 0 := lt_of_not_ge fun m =>
    (F.ratio F.hx F.hzx ⟨F.axis.sign,F.axis.left,F.axis.right,F.axis.span,m⟩ F.key F.pb.le F.px.le).not_ge h
  have J := F.skew_diameter F.hx F.xb F.hzx.ge F.zb.ge k
  have S := F.shape F.hz J F.hzx F.zb k
  have P := F.chord_price F.hx F.xb F.neq (active_ne_rest F.key.left (last_rest F.hz))
    F.px F.pb F.hzx F.zb F.radius.1 F.radius.2
  have hd : Dry X D s := by
    by_contra hr
    exact F.lt.not_ge (F.pb.symm.trans_le ((dist_comm _ _).trans_le
      (F.wet_mixed hr F.hx F.xb (active_sub F.key.left) (F.base_pin J) ((dist_comm _ _).trans F.px))))
  exact ⟨(S.2 hd).imp (fun m => ⟨m,m.mate_tip F.toTop F.key J F.ax_le F.ab F.px F.pb⟩) id,
    lt_of_not_ge (fun hh =>
    (P.1 hh).not_ge h),P.2⟩

lemma large (ha : a ∈ hubs X D) (hj : 2 ≤ components X D) : 7*(D^2-s^2) < 12*(s^2-t^2) :=
  lt_of_not_ge fun h => (mem_sdiff.mp ((F.skew_small h).1.resolve_right
    (fun k => by have := k.1;omega)).2).2 ha

end LocalCenter
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace LocalCenter
variable (F : LocalCenter X D s t e z a b p x)
include F

lemma p_tip (h : z ∉ fixedY X D s) : p ∈ tipsD X D := by
  have hk := F.chord_small
  refine mem_sdiff.mpr ⟨F.key.left,fun hh => ?_⟩
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < (shell X p D).card from (mem_heavy.mp hh).2) a
  obtain ⟨hu,hpu⟩ := mem_shell.mp hu
  have hzu := F.next F.xz hu (F.rest_limit (last_rest F.hz) hu)
    (by linarith only [hk,hpu,dist_triangle p z u])
  obtain ⟨f,K⟩ := F.join_s (last_rest F.hz) F.va (mem_pin' F.xp hu hpu) hn.symm F.za hzu
  have H := K.fixed F.key (F.pin_base F.xp hu hpu)
  exact h (mem_filter.mpr ⟨K.corners H.yz,p,a,u,H⟩)

lemma anchor (hu : u ∈ X) (hau : dist a u = D) (hn : u ≠ p) :
    dist u b = D ∨ dist u x = D := by
  by_contra! h
  have hub := F.wide_center F.axis.rev hu F.xb F.hx F.za ((dist_comm _ _).trans hau)
    F.zb F.hzx F.ab (F.cap _ hu _ F.xb h.1) (F.cap _ hu _ F.hx h.2)
    (F.rest_limit (last_rest F.hz) hu)
  exact F.unequal_partners F.xa hu F.xp hn hau (F.base_pin F.key.flip)
    F.hb F.face.bc F.ab (by rw [dist_comm b u,dist_comm b p,hub,F.pb])

lemma anchor_hub (hu : u ∈ X) (hau : dist a u = D) (hn : u ≠ p) :
    u ∈ hubs X D := by
  rw [dist_comm] at hau
  rcases F.anchor hu ((dist_comm _ _).trans hau) hn with h|h
  · exact hub_of hu F.xa F.xb F.face.bc hau h
  exact hub_of hu F.xa F.hx F.axis.left.bc.symm hau h

lemma neighbor (ha : a ∈ hubs X D) : a ∈ active (hubs X D) D := by
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < (shell X a D).card from (mem_heavy.mp ha).2) p
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  exact mem_pin ha (F.anchor_hub hu hau hn) hau

end LocalCenter
end

section
def localCutWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if LocalBand X D s t e z a b ∧ z ∉ fixedY X D s then forkCost X D s t z else 0

def localCutSum (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, localCutWeight X D s t e a b z

def localCleanJump (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  localThirdWeight X D s t e a b z + openWeight X D s t e a b z +
    localCutWeight X D s t e a b z + localCutWeight X D s t (-e) b a z

def localSlotCost (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, localCleanJump X D s t e a b z

lemma localCutSum_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    localCutSum X D s t e a b ≤ localBandSum X D s t e a b := by
  apply sum_le_sum
  intro z _
  unfold localCutWeight localBandWeight
  split
  · next h => rw [if_pos h.1]
  exact Nat.zero_le _

lemma localCutSum_pos (h : 0 < localCutSum X D s t e a b) :
    ∃ z, LocalBand X D s t e z a b ∧ z ∉ fixedY X D s := by
  by_contra hn
  exact h.ne' (sum_eq_zero fun z _ => if_neg (fun hz => hn ⟨z,hz⟩))

lemma localClean_eq (hz : z ∉ fixedY X D s) (t e : ℝ) (a b : Pt) :
    localCleanJump X D s t e a b z = localJumpWeight X D s t e a b z := by
  simp only [localCleanJump,localJumpWeight,localCutWeight,localBandWeight,hz,not_false_eq_true,and_true]

lemma localSlotCost_le (J : Jump (outer X D s) e a b p q) :
    localSlotCost X D s t e a b ≤ flagN (a ∈ active X D) + flagN (b ∈ active X D) +
      flagN (dist p b < t) + flagN (dist q a < t) := by
  apply le_trans _ (localJumpWeight_bound J)
  simp only [localSlotCost,localCleanJump,localJumpWeight,sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (localCutSum_le _ _ _ _ _ _ _))
    (localCutSum_le _ _ _ _ _ _ _)

lemma localSlotCost_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    localSlotCost X D s t (-e) b a = localSlotCost X D s t e a b := by
  refine sum_congr rfl fun z _ => ?_
  have h := localJumpWeight_rev X D s t e a b z
  simp only [localJumpWeight,neg_neg] at h
  simp only [localCleanJump,neg_neg]
  omega

lemma LocalRay.paid_slot (G : LocalRay X D s t) (J : Jump (outer X D s) e a p b q)
    (h : dist b p = s) :
    localSlotCost X D s t e a p ≤ flagN (HasSlot X D s a p) +
      localCutSum X D s t e a p + localCutSum X D s t (-e) p a ∧
    (dist a q = s → 0 < (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z) →
      pairedSlots X D s t a p b q) ∧
    localSlotCost X D s t e a p = (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z) +
      localCutSum X D s t e a p + localCutSum X D s t (-e) p a := by
  have hk := (localThirdSum_cases X D s t e a p).resolve_right (by
    rintro ⟨z,H,_⟩
    exact H.clean J.start.right (G.base_s J.start.toBase.flip) h.ge)
  simp only [localSlotCost,localCleanJump,sum_add_distrib,hk,zero_add,localCutSum]
  rcases openSum_cases X D s t e a p with k|⟨z,⟨hz,Z,ht⟩,k⟩
  · rw [k]
    exact ⟨by omega,fun _ h => (lt_irrefl _ h).elim,trivial⟩
  have F : LocalSlot X D s t e z a p b q := ⟨G,hz,Z,J⟩
  have hs : inSlot X D s z a p := ⟨hz,Z.za,Z.zb⟩
  have hl : nodes X D s t z ≤ 1 := (min_le_right _ _).trans (F.leaf h)
  rw [k,flagN_of (show HasSlot X D s a p from ⟨z,hs⟩)]
  refine ⟨by omega,fun h' _ => ?_,trivial⟩
  obtain ⟨w,hw,hzw⟩ := tDegree_pos.mp ht
  exact ⟨z,w,hs,⟨hw,(dist_comm _ _).trans (F.hit hw hzw h),
    (dist_comm _ _).trans (F.rev.hit hw hzw ((dist_comm _ _).trans h'))⟩,hzw⟩
end

section
def localCleanTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, localCleanJump X D s t e m.1 m.2 z

lemma Top.localSum_slots (X : Finset Pt) (D s t e : ℝ) :
    (∑ m ∈ allJumps X D s e, localSlotCost X D s t e m.1 m.2) =
      ∑ z ∈ lastLayer X D s, localCleanTotal X D s t e z := sum_comm

def localLayerSlack (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  4 + localCleanTotal X D s t e z + layerPrice X D s t z -
    (demand X D s t z + rebates X D s t z)

def localLayerRemainder (X : Finset Pt) (D s t e : ℝ) :=
  ∑ z ∈ lastLayer X D s, localLayerSlack X D s t e z

lemma localCleanTotal_eq (h : z ∉ fixedY X D s) (t e : ℝ) :
    localCleanTotal X D s t e z = localBandTotal X D s t e z :=
  sum_congr rfl fun _ _ => localClean_eq h _ _ _ _

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma local_price (he : e^2=1) (hz : z ∈ lastLayer X D s) :
    demand X D s t z + rebates X D s t z + localLayerSlack X D s t e z ≤
      4 + localCleanTotal X D s t e z + layerPrice X D s t z := by
  suffices demand X D s t z + rebates X D s t z ≤
      4 + localCleanTotal X D s t e z + layerPrice X D s t z by
    unfold localLayerSlack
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
  rw [localCleanTotal_eq h,layerPrice]
  split
  · next k =>
      have := G.unfixed_pay k he h
      unfold localCarry at *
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

end LocalRay
end

section
lemma LocalRay.inside_plus (G : LocalRay X D s t) (ha : a ∈ hubs X D) :
    (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) + insideSlack X D s t a ≤
      (shell (hubs X D) a D).card + 2 * flagN (2 ≤ (claimants X D s t a).card) := by
  have := G.inside_price ha
  unfold insideSlack
  omega

lemma LocalRay.seat_save (G : LocalRay X D s t) :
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

lemma LocalRay.arm_save (G : LocalRay X D s t) (he : e^2=1) :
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
def CenterEnd (X : Finset Pt) (D s t : ℝ) (a b : Pt) :=
  ∃ (f : ℝ) (z c x : Pt), LocalCenter X D s t f z a c b x ∧ z ∉ fixedY X D s

lemma CenterEnd.pins (H : CenterEnd X D s t a b) :
    a ∈ active X D ∧ b ∈ tipsD X D := by
  obtain ⟨_,_,_,_,F,h⟩ := H
  exact ⟨F.va,F.p_tip h⟩

lemma CenterEnd.small (H : CenterEnd X D s t a b) (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    (TwoShape X D ∨ 0.775*D ≤ s) ∧ s < 0.81*D ∧ (0.775*D ≤ s → D^2-s^2 < 2*(s^2-t^2)) := by
  obtain ⟨_,_,_,_,F,_⟩ := H
  exact ⟨(F.skew_small h).1.imp And.left And.right,(F.skew_small h).2⟩

lemma CenterEnd.large (H : CenterEnd X D s t a b) (ha : a ∈ hubs X D) (hj : 2 ≤ components X D) :
    7*(D^2-s^2) < 12*(s^2-t^2) := by
  obtain ⟨_,_,_,_,F,_⟩ := H
  exact F.large ha hj

lemma CenterEnd.link (H : CenterEnd X D s t a b) (ha : a ∈ hubs X D) : a ∈ active (hubs X D) D := by
  obtain ⟨_,_,_,_,F,_⟩ := H
  exact F.neighbor ha

lemma CenterEnd.free (H : CenterEnd X D s t a b) : wayCost X D s t b a = 0 := by
  by_contra! h
  obtain ⟨_,_,_,_,F,_⟩ := clash_witness (pos_way (Nat.pos_of_ne_zero h))
  exact (mem_sdiff.mp H.pins.2).2 F.hub

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma cut_red (J : Jump (outer X D s) e a p b q) (h : dist b p = s) :
    localCutSum X D s t e a p ≤ flagN (CenterEnd X D s t a b) := by
  rcases eq_or_ne (localCutSum X D s t e a p) 0 with k|k
  · rw [k];exact Nat.zero_le _
  obtain ⟨z,F,hz⟩ := localCutSum_pos (Nat.pos_of_ne_zero k)
  obtain ⟨x,H⟩ := (F.center_or J).resolve_left (fun k => k.1.ne h)
  rw [flagN_of (show CenterEnd X D s t a b from ⟨e,z,p,x,H,hz⟩)]
  refine (localCutSum_le _ _ _ _ _ _ _).trans ((localBandSum_limit J).trans ?_)
  rw [flagN_of F.va,flagN_off (not_lt.mpr (G.lt.le.trans_eq h.symm))]

omit G in
lemma cut_no (J : Jump (outer X D s) e a p b q) (h : dist b p ≠ s)
    (hs : HasSlot X D s a p) : localCutSum X D s t e a p = 0 := by
  by_contra! hn
  obtain ⟨z,F,hz⟩ := localCutSum_pos (Nat.pos_of_ne_zero hn)
  exact ((F.center_or J).resolve_right (fun ⟨_,k⟩ => h k.pb)).2 hs

lemma single_slot (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s) :
    localSlotCost X D s t e a p ≤ 1 + flagN (CenterEnd X D s t a b) +
      flagN (dist a q < t ∧ ¬HasSlot X D s a p) := by
  have H := (G.paid_slot J h).1
  have hh := G.cut_red J h
  by_cases hs : HasSlot X D s a p
  · rw [flagN_of hs,cut_no J.rev (by rwa [dist_comm]) (slot_flip.mpr hs)] at H
    omega
  rw [flagN_off hs] at H
  have hc := (localCutSum_le X D s t (-e) p a).trans (localBandSum_limit J.rev)
  rw [dist_comm q a] at hc
  have h₁ := flagN_le (p ∈ active X D)
  have h₂ := flagN_mono (P:=dist a q < t) (fun hk => And.intro hk hs)
  omega

lemma double_slot (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    localSlotCost X D s t e a p ≤ flagN (CenterEnd X D s t a b) + flagN (CenterEnd X D s t p q) +
      flagN (pairedSlots X D s t a p b q ∧ 12*(s^2-t^2) ≤ 7*(D^2-s^2)) := by
  obtain ⟨H,L,E⟩ := G.paid_slot J h
  have h₁ := G.cut_red J h
  have h₂ := G.cut_red J.rev ((dist_comm _ _).trans k)
  by_cases hm : 0 < (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z)
  · have hh := L k hm
    have hn : 12*(s^2-t^2) ≤ 7*(D^2-s^2) := by
      obtain ⟨z,⟨hz,Z,ht⟩,_⟩ := (openSum_cases X D s t e a p).resolve_left hm.ne'
      obtain ⟨w,hw,hzw⟩ := tDegree_pos.mp ht
      have F : LocalSlot X D s t e z a p b q := ⟨G,hz,Z,J⟩
      exact F.squeeze h ((dist_comm _ _).trans k) hw hzw
    rw [flagN_of (And.intro hh hn)]
    have := flagN_le (HasSlot X D s a p)
    omega
  omega

end LocalRay
end

section
def MarkEnd (X : Finset Pt) (D s t : ℝ) (a b : Pt) : Prop :=
  CenterEnd X D s t a b ∨ CenterEnd X D s t b a

lemma markEnd_swap : MarkEnd X D s t a b ↔ MarkEnd X D s t b a := or_comm

def BothSlots (X : Finset Pt) (D s t : ℝ) (a p b q : Pt) : Prop :=
  (HasSlot X D s a p ∧ HasSlot X D s b q) ∧
    ((dist b p = s ∧ dist a q = t) ∨ (dist b p = t ∧ dist a q = s) ∨
      (dist b p = s ∧ dist a q = s ∧ pairedSlots X D s t a p b q ∧
        12*(s^2-t^2) ≤ 7*(D^2-s^2)))

lemma BothSlots.swap (H : BothSlots X D s t a p b q) : BothSlots X D s t b q a p := by
  refine ⟨H.1.symm,?_⟩
  rcases H.2 with h|h|⟨h,k,L,r⟩
  · exact .inr (.inl h.symm)
  · exact .inl h.symm
  exact .inr (.inr ⟨k,h,L.swap,r⟩)

lemma BothSlots.rev (H : BothSlots X D s t a p b q) : BothSlots X D s t p a q b := by
  refine ⟨⟨slot_flip.mp H.1.1,slot_flip.mp H.1.2⟩,?_⟩
  rw [dist_comm q a,dist_comm p b]
  rcases H.2 with h|h|⟨h,k,L,r⟩
  · exact .inr (.inl h.symm)
  · exact .inl h.symm
  exact .inr (.inr ⟨k,h,L.rev,r⟩)

def Debit (X : Finset Pt) (D s t : ℝ) (a b : Pt) :=
  0 < endCost X D s t a b ∧ (MarkEnd X D s t a b ∨
    ∃ (e : ℝ) (p q : Pt), Jump (outer X D s) e a p b q ∧
      (MarkEnd X D s t p q ∨ (0 < endCost X D s t p q ∧ BothSlots X D s t a p b q)))

lemma Debit.swap (h : Debit X D s t a b) : Debit X D s t b a := by
  refine ⟨by rw [endCost_swap];exact h.1,?_⟩
  rcases h.2 with k|⟨e,p,q,J,k⟩
  · exact .inl (markEnd_swap.mp k)
  exact .inr ⟨e,q,p,J.swap,k.imp markEnd_swap.mp (fun m => ⟨by rw [endCost_swap];exact m.1,m.2.swap⟩)⟩

def fee (X : Finset Pt) (D s t : ℝ) (a b : Pt) := flagN (Debit X D s t a b)

lemma fee_swap (X : Finset Pt) (D s t : ℝ) (a b : Pt) :
    fee X D s t a b = fee X D s t b a :=
  le_antisymm (flagN_mono Debit.swap) (flagN_mono Debit.swap)

lemma Debit.one (h : Debit X D s t a b) : fee X D s t a b = 1 := flagN_of h

lemma debit_mark (h : 0 < endCost X D s t a b) (k : MarkEnd X D s t a b) :
    fee X D s t a b = 1 := Debit.one ⟨h,.inl k⟩

lemma debit_other (J : Jump (outer X D s) e a p b q) (h : 0 < endCost X D s t a b)
    (k : MarkEnd X D s t p q) : fee X D s t a b = 1 :=
  Debit.one ⟨h,.inr ⟨e,p,q,J,.inl k⟩⟩

lemma debit_pair (J : Jump (outer X D s) e a p b q) (h : 0 < endCost X D s t a b)
    (k : 0 < endCost X D s t p q) (H : BothSlots X D s t a p b q) :
    fee X D s t a b = 1 ∧ fee X D s t p q = 1 :=
  ⟨Debit.one ⟨h,.inr ⟨e,p,q,J,.inr ⟨k,H⟩⟩⟩,
    Debit.one ⟨k,.inr ⟨-e,a,b,J.rev,.inr ⟨h,H.rev⟩⟩⟩⟩

def LocalPaid (X : Finset Pt) (D s t e : ℝ) (a p b q : Pt) : Prop :=
  localSlotCost X D s t e a p + localSlotCost X D s t e b q +
    endCost X D s t a b + endCost X D s t p q ≤
  flagN (a ∈ active X D) + flagN (p ∈ active X D) + flagN (b ∈ active X D) + flagN (q ∈ active X D) +
    2*flagN (dist b p < t) + 2*flagN (dist a q < t) + fee X D s t a b + fee X D s t p q

lemma LocalPaid.swap (H : LocalPaid X D s t e a p b q) : LocalPaid X D s t e b q a p := by
  unfold LocalPaid at *
  rw [endCost_swap X D s t b,endCost_swap X D s t q,fee_swap X D s t b,fee_swap X D s t q]
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real

section
namespace Way
variable (F : Way X D s t a b c z y) (G : LocalRay X D s t)
  (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
include F G J

lemma local_seat_in (h : dist a q = s) (v : Pt) (L : inSlot X D s v b q)
    (M : FanSeat X D s t a b p) : False := by
  have K := L.local_joined G J.swap
  have C := G.contact F.hub F.ends.U (last_rest L.1) L.2.1
  have hc : dist v c ≤ t := by
    refine G.cap_t C.xz F.xc (lt_of_le_of_ne (G.rest_limit (last_rest L.1) F.xc) ?_)
    intro hvc
    have hvz := G.long_unique G.strong_ratio F.xb F.xc C.xz F.xz F.ne L.2.1 hvc F.zb F.zc
    exact (F.away K.joined.hb h.le).ne (hvz ▸ L.2.2)
  have hv := M.closer C F.xc F.ac F.ne (hc.trans_eq (F.local_other_t G M).symm)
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

lemma local_center_length (h : dist a q = s) (H : HasSlot X D s b q) :
    dist b q = dist b c ∧ dist z q = t ∧ turn b a c * turn b a q < 0 := by
  have hy := F.local_outer_eq G W J h
  subst y
  have hw : inSlot X D s w b q := ((F.local_out G W J J.other.right).2.2).resolve_left
    (fun k => F.local_seat_in G J h H.choose H.choose_spec (k ▸ W))
  have hm := F.swap.local_inside G F.hy F.zy
  have hn : c ≠ q := fun k => G.gap.ne (h.symm.trans (k ▸ F.ac))
  have hk := equal_cross_axis hm (G.rest_limit F.hz W.xz)
    G.tpos G.lt hn ((dist_comm _ _).trans F.zc) ((dist_comm _ _).trans hw.2.2)
    ((dist_comm _ _).trans (F.local_other_t G W)) ((dist_comm _ _).trans F.zy)
    (F.zb.trans W.za.symm)
  exact ⟨by rw [dist_comm b q,dist_comm b c,hk],F.zy,
    (F.aim J.seam).rot.rot.opposed J.across.rot J.edge.sign⟩

end Way
end

section
namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma stars_span (hr : 0 ≤ r) (hr' : r ≤ π) (hh : s < D*cos r) :
    (∑ a ∈ hubs X D, widthD X D a) + 4*(r*D) ≤ π*D := by
  have h : (2:ℝ) ≤ components X D := by exact_mod_cast hj
  linarith only [G.span_floor hr hr' hh,mul_le_mul_of_nonneg_right h (mul_nonneg hr G.pos.le)]

lemma little_star (hs : s ≤ 0.775*D) (ha : a ∈ hubs X D) :
    widthD X D a < 0.45*D := by
  have hc : 0.775 < cos 0.675 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.675) (by norm_num)]
  have h₁ := G.stars_span hj (by norm_num : (0:ℝ) ≤ 0.675) (by linarith only [pi_gt_three])
    (hs.trans_lt (by linarith only [mul_lt_mul_of_pos_left hc G.pos]))
  have h₂ := single_le_sum (f:=widthD X D) (fun u _ => widthD_nonneg _ G.pos) ha
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right pi_lt_d20 G.pos,G.pos]

end LocalRay
end
end

end
end Erdos132.First
