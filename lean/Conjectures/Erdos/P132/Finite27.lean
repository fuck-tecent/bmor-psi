import Mathlib
import Conjectures.Erdos.P132.Finite26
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

structure DryRay (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma two_dirs (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hn : a ≠ b) : turn z a b ≠ 0 := G.dry_dirs ha hb hza hzb hn

lemma pin_of (ha : a ∈ outer X D s) : a ∈ active X D := G.bare_outer ▸ ha

lemma no_s (hz : z ∈ unused X D s) : (shell (outer X D s) z s).card ≤ 1 := by
  have h : shell (outer X D s) z s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
    (G.unused_lt hz (outer_X (shell_sub hx))).ne (mem_shell.mp hx).2
  simp [h]

lemma inner_short (ha : a ∈ X) (hx : x ∈ lastLayer X D s) : dist a x ≠ D :=
  ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) ha) |>.trans_lt G.gap).ne

lemma weak_edge (hz : z ∈ unused X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hx : x ∈ lastLayer X D s) (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    dist a b ≠ D := fun k => G.unused_edge hz (G.pin_base ha hb k) hza hzb hx hzx

lemma unused_angle (hz : z ∈ unused X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t)
    (he : ∃ x ∈ lastLayer X D s, dist z x = t) : 0 ≤ along z a b := by
  obtain ⟨x,hx,hzx⟩ := he
  exact G.close_acute hza.ge hzb.ge (G.cap _ ha _ hb (G.weak_edge hz ha hb hx hza hzb hzx))

lemma no_middle (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X)
    (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1)
    (hd : dist a b ≠ D) (hx : x ∈ outer X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨u,hu,hxu⟩ := active_support h
    have hn : z ≠ u := by rintro rfl;exact (mem_sdiff.mp (last_rest hz)).2 hu
    have hux := (dist_comm u x).trans hxu
    have hzu := G.rest_limit (last_rest hz) (active_sub hu)
    have hh := G.bare_partner ho hd hz (outer_X hx) H ha hb (active_sub hu) hza.ge hzb.ge hzx.le hzu hux
    exact H.circle G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux hh.1 hh.2
  exact G.inner_three H ha hb hz h hza hzx hzb

lemma bracket (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    ∃ e, MidRay e z a x b := by
  have aa := outer_X ha
  have bb := outer_X hb
  have xx := last_X hx
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs aa xx hza hzx (outer_ne_last ha hx))
    (G.two_dirs aa bb hza hzb hn) (G.two_dirs xx bb hzx hzb (outer_ne_last hb hx).symm)
    (G.unused_angle hz aa xx hza hzx ⟨x,hx,hzx⟩) (G.unused_angle hz aa bb hza hzb ⟨x,hx,hzx⟩) (G.unused_angle hz xx bb hzx hzb ⟨x,hx,hzx⟩)
  · exact ⟨e,H⟩
  · exact (G.no_middle H xx aa (unused_last hz) (G.no_s hz)
      (G.weak_edge hz xx aa hx hzx hza hzx) hb hzx hzb hza).elim
  exact (G.no_middle H bb xx (unused_last hz) (G.no_s hz)
    (G.inner_short bb hx) ha hzb hza hzx).elim

lemma between_ne (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hne : z ≠ y) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_diam (unused_last hz) hy
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge hne hl (by linarith only [hl,G.tpos])
    le_rfl hya hyb).not_ge (G.last_diam hy hx)

end DryRay
end

section
structure DryThirdMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends DryRay X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1
  extra : ∃ x ∈ lastLayer X D s, dist z x = t

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma clear_s (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.rest_limit (last_rest (unused_last hz)) (outer_X hu)
  have hu' := G.rest_limit (last_rest hx) (outer_X hu)
  rw [dist_comm] at hu'
  exact (H.tight_barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last hu (unused_last hz)).symm hl
    (by linarith only [hl,G.tight_t]) G.lt.le hua hub).not_ge hu'

lemma clear_t (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) (hub : t ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_limit (unused_last hz) (inner_rest hu)
  have hu' := G.last_limit hx (inner_rest hu)
  rw [dist_comm] at hu'
  exact (H.tight_barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last (inner_outer hu) (unused_last hz)).symm hl
    (by linarith only [hl,G.tpos]) le_rfl hua hub).not_ge hu'

lemma outer_focus (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) :
    ∃ u ∈ outer X D s, s ≤ dist u a ∧ s ≤ dist u b := by
  have hu' := G.pin_of hx
  obtain ⟨u,hu,hxu⟩ := active_support hu'
  have hux := (dist_comm _ _).trans hxu
  have hh := H.support G.tpos hza hzb hzx (outer_ne_last (pin_outer hu) hz).symm
    ((G.rest_limit (last_rest hz) (active_sub hu)).trans G.gap.le) hux.ge
    (G.bound _ (active_sub hu) _ ha) (G.bound _ (active_sub hu) _ hb)
  have aux {p : Pt} (hp : p ∈ X) (h : t < dist u p) : s ≤ dist u p := by
    by_cases he : dist u p = D
    · exact G.gap.le.trans_eq he.symm
    exact (G.next (active_sub hu) hp (G.cap _ (active_sub hu) _ hp he) h).ge
  exact ⟨u,pin_outer hu,aux ha hh.1,aux hb hh.2⟩

end DryRay

namespace DryThirdMark
variable (H : DryThirdMark X D s t e z a b)
include H

lemma rev : DryThirdMark X D s t (-e) z b a :=
  ⟨H.toDryRay,H.hz,H.hb,H.ha,H.zb,H.za,H.face.rev,sign_neg H.sign,H.extra⟩

lemma clean (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact H.clear_s H.hz H.ha H.hb hx H.face.bc H.za H.zb h hu hua hub

lemma step : Step (outer X D s) e a b := by
  refine ⟨H.outer_held,H.sign,H.ha,H.hb,H.face.bc,?_⟩
  intro x hx hax hbx
  apply (H.outer_held.spin_or H.sign H.ha H.hb hx H.face.bc hax hbx).resolve_right
  intro h
  have hl := H.unused_le H.hz (outer_X hx)
  have F : DiskCap z t e a b x := ⟨H.tpos,H.za,H.zb,hl,H.face,h⟩
  have G : MidRay e z a x b := ⟨H.sign,F.left,F.right,H.face,
    H.unused_angle H.hz (outer_X H.ha) (outer_X H.hb) H.za H.zb H.extra⟩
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
    H.clear_t H.hz H.ha H.hb hx H.face.bc H.za H.zb h hu hua h'

lemma unique (hy : y ∈ lastLayer X D s) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    z = y := by
  obtain ⟨x,hx,h⟩ := H.extra
  by_contra hn
  exact H.between_ne H.hz H.ha H.hb hx H.face.bc H.za H.zb h hy hn hya hyb

end DryThirdMark
end

section

structure DryReach (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends DryRay X D s t where
  hz : z ∈ lastLayer X D s
  solo : (shell (outer X D s) z s).card ≤ 1
  va : a ∈ active X D
  hb : b ∈ outer X D s
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1

lemma DryRay.reach (G : DryRay X D s t)
    (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1)
    (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) :
    ∃ e, DryReach X D s t e z a b := by
  have h : dist a b ≤ s := by
    apply G.cap _ ha _ (outer_X hb)
    intro hd
    exact (G.solo_opposite hz ho (G.pin_base ha (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne (G.outer_insert hz ha hza hb h hn)
  exact ⟨e,G,hz,ho,last_pin hz ha hza,hb,hza,hzb,h,he⟩

namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma ha : a ∈ outer X D s := pin_outer F.va
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz

lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.solo_opposite F.hz F.solo (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma middle (hx : x ∈ outer X D s) (h : Spin e a x b) : MidRay e z a x b := by
  obtain ⟨h₁,h₂⟩ := F.arc_split F.ha F.hb F.xz (outer_X hx) F.face h
  exact ⟨F.sign,h₁,h₂,F.face,F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab⟩

lemma sweep (hx : x ∈ outer X D s) (h : Spin e a x b) (hxs : dist z x ≠ s) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u x ∧ Base (active X D) u b := by
  have H := F.middle hx h
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    have hux := (dist_comm _ _).trans hxu
    have ht := F.cap_t F.xz (outer_X hx)
      ((F.rest_limit (last_rest F.hz) (outer_X hx)).lt_of_ne hxs)
    obtain ⟨hua,hub⟩ := F.bare_partner F.solo (F.ab.trans_lt F.gap).ne F.hz (outer_X hx) H F.xa F.xb (active_sub hu)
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

end DryReach
end

section
namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma same_side (K : DryReach X D s t e z a c) (hbc : b ≠ c) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b ∧ Base (active X D) u c := by
  rcases spin_cases F.sign (F.two_dirs F.xb K.xb F.zb K.zb hbc) with h|h
  · have hk := F.outer_trans F.hb K.xb F.xz F.xa h.rot F.face.rot.rot
    exact K.sweep F.hb hk.rot.rot (F.zb.trans_lt F.lt).ne
  have hk := F.outer_trans K.hb F.xb F.xz F.xa h.rot K.face.rot.rot
  obtain ⟨u,U,C,B⟩ := F.sweep K.hb hk.rot.rot (K.zb.trans_lt F.lt).ne
  exact ⟨u,U,B,C⟩

end DryReach

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma disjoint_pair (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hc : c ∈ outer X D s) (hza : dist z a = t) (hzb : dist z b = t) (hzc : dist z c = t)
    (hac : a ≠ c) (hbc : b ≠ c) : dist a b ≠ D := by
  intro h
  have B := G.pin_base (outer_X ha) (outer_X hb) h
  by_cases k : z ∈ unused X D s
  · exact G.unused_three k B (G.pin_of hc) hza hzb hzc hac hbc
  have hr : z ∈ rim X D s := by
    by_contra h
    exact k (mem_sdiff.mpr ⟨last_rest hz,h⟩)
  obtain ⟨x,hh,h₀⟩ := G.single_contact (mem_sdiff.mpr ⟨hr,(mem_sdiff.mp hz).2⟩)
  have hx := linked_sub hh
  obtain ⟨i,F⟩ := G.reach hz ho (active_sub hx) ha h₀ hza
  obtain ⟨j,K⟩ := G.reach hz ho (active_sub hx) hb h₀ hzb
  obtain ⟨k,L⟩ := G.reach hz ho (active_sub hx) hc h₀ hzc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans L.sign.symm) with rfl|hi
  · obtain ⟨u,X₁,A,C⟩ := F.same_side L hac
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.solo_opposite hz ho A k).ne hza)
    exact G.solo_triple X₁ h₀ hz A C B hac hza hzb hzc hzu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans L.sign.symm) with rfl|hj
  · obtain ⟨u,X₁,A,C⟩ := K.same_side L hbc
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.solo_opposite hz ho A k).ne hzb)
    exact G.solo_triple X₁ h₀ hz A C B.flip hbc hzb hza hzc hzu
  obtain rfl := hi.trans hj.symm
  obtain ⟨u,X₁,A,C⟩ := F.same_side K B.ne
  exact G.no_triangle (active_sub A.left) (outer_X ha) (outer_X hb)
    (G.base_pin A) (G.base_pin C) (G.base_pin B)

lemma outer_t (hz : z ∈ lastLayer X D s) (ho : (shell (outer X D s) z s).card ≤ 1) : (shell (outer X D s) z t).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three h
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨hc,hzc⟩ := mem_shell.mp hc
  have ha' := G.disjoint_pair hz ho ha hb hc hza hzb hzc ac bc
  have hb' := G.disjoint_pair hz ho ha hc hb hza hzc hzb ab bc.symm
  have hc' := G.disjoint_pair hz ho hb hc ha hzb hzc hza ab.symm ac.symm
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs (outer_X ha) (outer_X hb) hza hzb ab)
    (G.two_dirs (outer_X ha) (outer_X hc) hza hzc ac)
    (G.two_dirs (outer_X hb) (outer_X hc) hzb hzc bc)
    (G.close_acute hza.ge hzb.ge (G.cap _ (outer_X ha) _ (outer_X hb) ha'))
    (G.close_acute hza.ge hzc.ge (G.cap _ (outer_X ha) _ (outer_X hc) hb'))
    (G.close_acute hzb.ge hzc.ge (G.cap _ (outer_X hb) _ (outer_X hc) hc'))
  · exact G.no_middle H (outer_X ha) (outer_X hc) hz ho hb' hb hza hzb hzc
  · exact G.no_middle H (outer_X hb) (outer_X ha) hz ho (fun k => ha' ((dist_comm _ _).trans k))
      hc hzb hzc hza
  exact G.no_middle H (outer_X hc) (outer_X hb) hz ho (fun k => hc' ((dist_comm _ _).trans k))
    ha hzc hza hzb

lemma s_last (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hza : dist z a = s) (hzx : t ≤ dist z x) : 0 ≤ along z a x :=
  G.close_acute (G.lt.le.trans_eq hza.symm) hzx
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) ha))

end DryRay
end

section
lemma DryReach.other_side (F : DryReach X D s t e z a b)
    (K : DryReach X D s t (-e) z a c) : WideRay e z c a b := by
  apply F.wide F.wide_t_sq K.xb F.xb K.zb.ge F.zb.ge F.sign (spin_neg.mp K.face) F.face
  have h := spin_dot e z a c a b
  rw [along_last] at h
  have h₁ : 0 < along z a b := by
    have he := along_eq z a b
    rw [F.za,F.zb] at he
    linarith only [he,sq_cap F.ab,sq_pos_of_pos F.tpos]
  have h₂ : 0 ≤ along z a c := K.close_acute (K.lt.le.trans_eq K.za.symm) K.zb.ge K.ab
  exact pos_of_mul_pos_left (show 0 < e*turn z c b*dist z a^2 by
    rw [← h]
    exact add_pos_of_pos_of_nonneg (mul_pos (spin_neg.mp K.face) h₁) (mul_nonneg (le_of_lt F.face) h₂))
    (sq_nonneg _)

namespace DryReach
variable (F : DryReach X D s t e z a b)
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
  exact (H.tight_force F.tpos (by linarith only [hl,F.tpos]) hk h₂ hzx.ge hn hl le_rfl).not_ge
    (F.last_diam hy hx)

lemma escape (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) : dist u b < s := by
  have hl := F.rest_limit (last_rest F.hz) (active_sub B.left)
  by_contra! h
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl h
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  have he := H.tight_force F.tpos (by linarith only [hl,F.tight_t]) h₁ h₂ hzx.ge hn hl F.lt.le
  rw [dist_comm] at he
  exact he.not_ge (F.rest_limit (last_rest hx) (active_sub B.left))

lemma inner_s (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) : dist u x = s := by
  have hl := F.back_level F.hz B.flip F.za
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hub
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  refine F.next (active_sub B.left) (last_X hx) ((dist_comm _ _).trans_le
    (F.rest_limit (last_rest hx) (active_sub B.left))) (H.tight_force F.tpos
    (by linarith only [hl,F.tpos]) ?_ h₂ hzx.ge hn hl le_rfl)
  linarith only [h₁,(sq_le_sq₀ F.tpos.le F.positive.le).mpr F.lt.le]

lemma side (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : turn z a x ≠ 0 := by
  intro h
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have hua := (dist_comm _ _).trans hau
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub hu))
  obtain ⟨hd,he⟩ := F.collapse F.za hzx hua hux h
    (F.s_last F.xa hx F.za hzx.ge)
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
      (F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab)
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

lemma partner (B : Base (active X D) a u) : Spin e a b u := by
  have hn : b ≠ u := by rintro rfl;exact F.gap.not_ge ((F.base_pin B).symm.trans_le F.ab)
  refine (F.outer_held.spin_or F.sign F.ha F.hb (pin_outer B.right) F.face.bc B.ne hn).resolve_right ?_
  intro h
  obtain ⟨v,A,H,_⟩ := F.sweep (pin_outer B.right) h ((F.back_level F.hz B F.za).trans_lt F.lt).ne
  exact F.no_triangle (active_sub A.left) F.xa (active_sub B.right)
    (F.base_pin A) (F.base_pin H) (F.base_pin B)

lemma unique (H : DryReach X D s t f y a b) : z = y := by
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
  have H := MidRay.of F.sign F.face h (F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab)
    (F.s_last F.xa hx F.za hzx.ge)
  rcases mem_union.mp F.hb with hv|hr
  · obtain ⟨u,hu,hbu⟩ := active_support hv
    have hux := (F.bare_partner F.solo (F.inner_short F.xa hx) F.hz F.xb H F.xa (last_X hx) (active_sub hu) F.za' hzx.ge F.zb.le
      (F.rest_limit (last_rest F.hz) (active_sub hu)) ((dist_comm _ _).trans hbu)).2
    exact (mem_sdiff.mp (last_rest hx)).2 (mem_pin' (active_sub hu) (last_X hx) hux)
  obtain ⟨u,hu,_,_,hux⟩ := F.inner_focus H F.xa (last_X hx) F.hz hr F.za' hzx.ge
  exact F.lt.not_ge (hux.symm.trans_le ((dist_comm _ _).trans_le (F.last_limit hx (inner_rest hu))))

lemma division (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z a x b ∨ MidRay e z x a b := by
  have h := F.inside hx hzx
  rcases spin_cases F.sign (F.side hx hzx) with k|k
  · exact .inl ⟨F.sign,k,h,F.face,F.close_acute (F.lt.le.trans_eq F.za.symm) F.zb.ge F.ab⟩
  exact .inr ⟨F.sign,k,F.face,h,F.close_acute hzx.ge F.zb.ge (F.rest_limit (last_rest hx) F.xb)⟩

lemma outside (H : MidRay e z x a b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : dist u x = s ∧ dist u b = s := by
  have hu := active_sub B.left
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) hu)
  have hl := F.rest_limit (last_rest F.hz) hu
  exact ⟨(F.s_center H hu (last_X hx) F.za (F.base_pin B) hzx.ge F.zb.ge hux hub hl).1,
    (F.s_center H.rev hu F.xb F.za (F.base_pin B) F.zb.ge hzx.ge hub hux hl).1⟩

end DryReach
end

section
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma shadow (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hy : y ∈ lastLayer X D s) (hza : dist z a = s)
    (hzx : dist z x = t) (hzy : dist z y = t)
    (B : Base (active X D) u a) (huy : dist u y = s)
    (hl : Spin e z a x) (hr : Spin e z x y) (he : e^2=1) : False := by
  have H := MidRay.of he hl hr (G.s_last ha hx hza hzx.ge) (G.s_last ha hy hza hzy.ge)
  have hzu := G.rest_limit (last_rest hz) (active_sub B.left)
  have hn := (active_ne_rest B.left (last_rest hz)).symm
  have h₁ := G.s_cast hza (G.base_pin B)
  have h₂ := ray_below G.tpos H.span.ac hzy.le hzu huy.ge
  exact (H.tight_force G.tpos (by linarith only [G.tight_t,hzu]) h₁ h₂ hzx.ge hn hzu G.lt.le).not_ge
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end DryRay

namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma leaf_shape (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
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
  obtain ⟨hux,h₁⟩ := F.leaf_shape hx hzx B hub hub'
  obtain ⟨huy,h₂⟩ := F.leaf_shape hy hzy B hub hub'
  rcases hub'.eq_or_lt with h|h
  · exact HighRay.three_eq F.hz B.left (outer_ne_last F.hb hx) (outer_ne_last F.hb hy)
      F.zb hzx hzy h hux huy
  by_contra hn
  rcases spin_cases F.sign (F.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact F.shadow F.hz F.xa hx hy F.za hzx hzy B huy (h₁ h) k F.sign
  exact F.shadow F.hz F.xa hy hx F.za hzy hzx B hux (h₂ h) k F.sign

end DryReach

lemma DryReach.ratio (F : DryReach X D s t e z a b) (hx : x ∈ X)
    (hxz : dist z x = t) (h : MidRay e z x a b)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hu := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hu
  have hd := F.base_pin B
  have h₁ := (F.s_center h hu hx F.za hd hxz.ge F.zb.ge hux hub hl).1
  have h₂ := (F.s_center h.rev hu F.xb F.za hd F.zb.ge hxz.ge hub hux hl).1
  refine F.tight_ratio h.span.bc h₁ h₂ hxz F.zb h.acute ?_ ((dist_comm _ _).trans_le hl)
  linarith only [dist_triangle u z a,F.za,hd]
end

section
namespace JoinS
variable (J : JoinS X D s e z a b) (G : DryRay X D s t)
variable (hl : z ∈ lastLayer X D s)
include J G hl

lemma dry_angled (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : turn z a x ≠ 0 := by
  intro h
  have hua := G.base_pin B
  have hux := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left))
  obtain ⟨hd,_⟩ := G.collapse J.za hzx hua hux h
    (G.s_last J.ha hx J.za hzx.ge)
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
      (G.close_acute (G.lt.le.trans_eq J.za.symm) (G.lt.le.trans_eq J.zb.symm) J.limit)
  have hr := along_eq z u b
  rw [J.zb,hd] at hr
  linarith only [hr,hp,sq_cap hub,sq_pos_of_pos (sub_pos.mpr G.gap)]

lemma dry_toward (hx : x ∈ X) (hzx : dist z x = t) (hn : turn z a x ≠ 0)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    Spin e z a x := by
  refine (spin_cases J.sign hn).resolve_right ?_
  intro h
  have he : 0 < e*turn z x a := h
  have h₁ := along_eq z a x
  have h₂ := along_eq z a b
  rw [J.za,hzx] at h₁
  rw [J.za,J.zb] at h₂
  have h₃ := oriented_coords J.sign z x a
  have h₄ := oriented_coords J.sign z a b
  rw [hzx,J.za,along_commute z x a] at h₃
  rw [J.za,J.zb] at h₄
  have h₅ : s^2 ≤ 2*along z a b := by linarith only [sq_cap J.limit,h₂]
  have h₆ : e*turn z a b ≤ s^2 := le_of_sq_le_sq
    (by linarith only [h₄,sq_nonneg (along z a b)]) (sq_nonneg s)
  have h₇ : 0 < 2*along z a x+e*turn z x a := by
    by_contra! hn'
    have hs := G.positive
    have ht := G.tpos
    have ht' := (sq_lt_sq₀ (by have := G.pos;positivity) ht.le).mpr G.t_floor
    have hd : -(2*along z a x) < 0.4*s^2 := by
      linarith only [h₁,ht',G.strong_ratio,sq_cap (G.bound _ J.ha _ hx),sq_pos_of_pos G.pos]
    have ht₂ : 0.5*s^2 < t^2 := by
      linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr G.tight_t,sq_pos_of_pos ht]
    linarith only [h₃,mul_lt_mul_of_pos_right ht₂ (sq_pos_of_pos hs),
      (sq_le_sq₀ (show 0 ≤ e*turn z x a from le_of_lt h) (by linarith only [he,hn'])).mpr
        (show e*turn z x a ≤ -(2*along z a x) by linarith only [hn']),
      (sq_lt_sq₀ (show 0 ≤ -(2*along z a x) by linarith only [he,hn']) (by positivity)).mpr hd,
      pow_pos hs 4]
  have h₈ := spin_dot e z a x a b
  rw [along_last] at h₈
  have h₉ : Spin e z x b := by
    apply pos_of_mul_pos_left _ (sq_nonneg (dist z a))
    linarith only [h₈,mul_pos (show 0 < e*turn z a b from J.front) h₇,
      mul_le_mul_of_nonneg_left (h₆.trans h₅) (le_of_lt h)]
  have K := G.wide G.wide_t_sq hx J.hb hzx.ge (G.lt.le.trans_eq J.zb.symm) J.sign h J.front h₉
  exact G.small_center K.rev J.hb (active_sub B.left) J.zb J.za hzx.ge
    ((dist_comm _ _).trans_le J.limit) (G.rest_limit (last_rest hl) (active_sub B.left))
    (G.base_pin B) hub hux

lemma dry_aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : Spin e z a x :=
  J.dry_toward G hl (last_X hx) hzx (J.dry_angled G hl hx hzx B hub) B hub
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end JoinS

structure DrySlot (X : Finset Pt) (D s t e : ℝ) (z a b p q : Pt) : Prop
    extends DryRay X D s t where
  hz : z ∈ lastLayer X D s
  joined : JoinS X D s e z a b
  skip : Jump (outer X D s) e a b p q

namespace DrySlot
variable (J : DrySlot X D s t e z a b p q)
include J

lemma rev : DrySlot X D s t (-e) z b a q p :=
  ⟨J.toDryRay,J.hz,J.joined.rev,J.skip.rev⟩

lemma pin : Base (active X D) p a :=
  ((J.base_outer J.joined.va).mp J.skip.start.toBase).flip

lemma edge_cap : dist p b ≤ s := by
  apply J.cap _ (active_sub J.pin.left) _ J.joined.hb
  intro h
  exact J.skip.not_bp ((J.base_outer J.pin.left).mpr
    (J.pin_base (active_sub J.pin.left) J.joined.hb h))

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z a x :=
  J.joined.dry_aim J.toDryRay J.hz hx hzx J.pin J.edge_cap

lemma inward (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : MidRay e z a x b :=
  ⟨J.joined.sign,J.aim hx hzx,spin_neg.mp (J.rev.aim hx hzx),J.joined.front,
    J.close_acute (J.lt.le.trans_eq J.joined.za.symm)
      (J.lt.le.trans_eq J.joined.zb.symm) J.joined.limit⟩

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
  have hl := J.back_level J.hz J.pin.flip J.joined.za
  have hn := (active_ne_rest J.pin.left J.joined.hz).symm
  have h₁ := J.s_cast J.joined.za (J.base_pin J.pin)
  have h₂ := ray_below J.positive H.span.ac J.joined.zb.le (hl.trans J.lt.le) hpb.ge
  refine J.next (active_sub J.pin.left) (last_X hx)
    ((dist_comm _ _).trans_le (J.rest_limit (last_rest hx) (active_sub J.pin.left)))
    (H.tight_force J.tpos (by linarith only [hl,J.tpos]) ?_ ?_ hzx.ge hn hl le_rfl)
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

end DrySlot
end

section
namespace DryReach
variable (F : DryReach X D s t e z a b)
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
    : p ∈ tipsD X D := by
  obtain ⟨u,v⟩ := F.side_pins H hx hzx hax B hpb hpx
  refine mem_sdiff.mpr ⟨B.left,fun hh => ?_⟩
  obtain ⟨q,hq,hn⟩ := exists_mem_ne (show 1 < (shell X p D).card from (mem_heavy.mp hh).2) a
  obtain ⟨hq,hpq⟩ := mem_shell.mp hq
  have hd := (F.chord_height hx F.xb H.span.bc (active_ne_rest B.left (last_rest F.hz))
    u v hzx F.zb (by linarith only [F.base_pin B,dist_triangle p z a,F.za])
    ((dist_comm _ _).trans_le (F.back_level F.hz B.flip F.za))).1
  have hzq := F.next F.xz hq (F.rest_limit (last_rest F.hz) hq)
    (by linarith only [hd,hpq,dist_triangle p z q])
  exact hn (card_le_one.mp ho _ (mem_shell.mpr ⟨pin_outer (mem_pin' (active_sub B.left) hq hpq),hzq⟩)
    _ (mem_shell.mpr ⟨F.ha,F.za⟩))

end DryReach

lemma HighThird.dry_jump (G : HighThird X D s t) (J : Jump (outer X D s) e a b p q)
    (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (h : dist a b ≤ s) : False := by
  obtain ⟨m,u,v,i,j,F⟩ := G.bare_path
  have hk := (h.trans_lt G.gap).ne
  have hn := J.edge.ne
  have hf := G.jump_apart J
  simp only [F.hub_set,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · exact hn rfl
  · exact hk F.M.ua
  · exact hk F.M.uc
  · exact hk F.L.ua
  · exact hn rfl
  · exact hf ⟨_,F.M.U,F.M.V⟩
  · exact hk F.R.ua
  · exact hf ⟨_,F.M.V,F.M.U⟩
  · exact hn rfl
end

section
structure DryBand (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop
    extends DryReach X D s t e z a b where
  jump : ∃ p q, Jump (outer X D s) e a b p q
  second : 0 < tDegree X D s t z ∨
    ∃ x ∈ X, dist z x = t ∧ WideRay e z x a b ∧ dist a x ≤ s ∧ (shell (outer X D s) z s).card ≤ 1 ∧
      ∀ p q, Jump (outer X D s) e a b p q → dist p x ≤ s

namespace DryBand
variable (F : DryBand X D s t e z a b)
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
      p ∈ tipsD X D) := by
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
    fun _ => F.side_isolated H hx hzx hax B hpb (h _ _ J) ho⟩

lemma thin (J : Jump (outer X D s) e a b p q) (h : t ≤ dist p b) :
    forkCost X D s t z ≤ 1 :=
  max_le le_rfl ((min_le_right _ _).trans (F.leaf (F.pin J) h (F.cap_edge J)))

lemma opposite (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b)
    (K : DryBand X D s t (-e) w b a) : False := by
  obtain ⟨hy,H,h⟩ := E
  obtain ⟨x,hx,hyx⟩ := tDegree_pos.mp h
  have L : DrySlot X D s t e y a b p q := ⟨F.toDryRay,hy,H,J⟩
  obtain ⟨hpb,h₁⟩ := F.joined J hy H.za H.zb
  obtain ⟨hqa,h₂⟩ := K.joined J.rev hy H.zb H.za
  have hr := L.squeeze hpb hqa hx hyx
  have ha := (F.hub_or F.va J.start.toBase F.bare_isolated).resolve_right
    (mem_sdiff.mp (h₁ hr)).2
  have hb := (F.hub_or K.va J.rev.start.toBase F.bare_isolated).resolve_right
    (mem_sdiff.mp (h₂ hr)).2
  exact F.dry_jump J ha hb F.ab

end DryBand
end

section
def dryBandWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if DryBand X D s t e z a b then forkCost X D s t z else 0

def dryThirdWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : ℕ :=
  if DryThirdMark X D s t e z a b then 2 else 0

def dryJumpWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  dryThirdWeight X D s t e a b z + openWeight X D s t e a b z +
    dryBandWeight X D s t e a b z + dryBandWeight X D s t (-e) b a z

def dryBandSum (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, dryBandWeight X D s t e a b z

lemma dryBandSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    dryBandSum X D s t e a b = 0 ∨ ∃ z, DryBand X D s t e z a b ∧
      dryBandSum X D s t e a b = forkCost X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.toDryReach

lemma dryThirdSum_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    (∑ z ∈ lastLayer X D s, dryThirdWeight X D s t e a b z) = 0 ∨
    ∃ z, DryThirdMark X D s t e z a b ∧
      (∑ u ∈ lastLayer X D s, dryThirdWeight X D s t e a b u) = 2 :=
  marked_sum _ _ _ fun _ _ F K => F.unique (unused_last K.hz) K.za.ge K.zb.ge

lemma dryJumpWeight_rev (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :
    dryJumpWeight X D s t (-e) b a z = dryJumpWeight X D s t e a b z := by
  have h₁ : DryThirdMark X D s t (-e) z b a ↔ DryThirdMark X D s t e z a b :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  have h₂ : OpenMark X D s t (-e) z b a ↔ OpenMark X D s t e z a b := by
    unfold OpenMark
    exact and_congr_right fun _ => and_congr ⟨fun H => by simpa using H.rev,fun H => H.rev⟩ .rfl
  simp only [dryJumpWeight,dryThirdWeight,openWeight,h₁,h₂,neg_neg]
  omega

lemma dryBandSum_limit (J : Jump (outer X D s) e a b p q) :
    dryBandSum X D s t e a b ≤ flagN (a ∈ active X D) + flagN (dist p b < t) := by
  rcases dryBandSum_cases X D s t e a b with h|⟨z,F,h⟩
  · rw [h];exact Nat.zero_le _
  rw [h,flagN_of F.va]
  rcases lt_or_ge (dist p b) t with k|k
  · rw [flagN_of k]
    exact fork_le _ _ _ _ _
  exact (F.thin J k).trans (Nat.le_add_right _ _)

lemma DryBand.open_limit (F : DryBand X D s t e z a b)
    (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e y a b) :
    nodes X D s t y + forkCost X D s t z ≤ 2 := by
  have H : DrySlot X D s t e y a b p q := ⟨F.toDryRay,E.1,E.2.1,J⟩
  have h := (F.joined J E.1 E.2.1.za E.2.1.zb).1
  exact Nat.add_le_add ((min_le_right _ _).trans (H.leaf h)) (F.thin J (F.lt.le.trans_eq h.symm))
end

section
namespace DryThirdMark
variable (H : DryThirdMark X D s t e z a b)
include H

lemma no_band : dryBandSum X D s t e a b = 0 := by
  apply (dryBandSum_cases X D s t e a b).resolve_right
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

end DryThirdMark

lemma dryOpen_cost (J : Jump (outer X D s) e a b p q) (E : OpenMark X D s t e z a b) :
    nodes X D s t z + dryBandSum X D s t e a b + dryBandSum X D s t (-e) b a ≤ 2 := by
  rcases dryBandSum_cases X D s t e a b with h|⟨x,F,h⟩
  · rw [h,add_zero]
    rcases dryBandSum_cases X D s t (-e) b a with k|⟨y,K,k⟩
    · rw [k,add_zero];exact nodes_le _ _ _ _ _
    rw [k]
    exact K.open_limit J.rev ⟨E.1,E.2.1.rev,E.2.2⟩
  rw [h]
  rcases dryBandSum_cases X D s t (-e) b a with k|⟨y,K,_⟩
  · rw [k,add_zero];exact F.open_limit J E
  exact (F.opposite J E K).elim

lemma dryJumpWeight_bound (J : Jump (outer X D s) e a b p q) :
    (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e a b z) ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) +
      flagN (dist p b < t) + flagN (dist q a < t) := by
  simp only [dryJumpWeight,sum_add_distrib]
  rw [← dryBandSum,← dryBandSum]
  rcases dryThirdSum_cases X D s t e a b with h|⟨z,H,h⟩
  · rw [h,zero_add]
    rcases openSum_cases X D s t e a b with k|⟨z,E,k⟩
    · rw [k,zero_add]
      have h₁ := dryBandSum_limit (t:=t) J
      have h₂ := dryBandSum_limit (t:=t) J.rev
      omega
    rw [k,flagN_of E.2.1.va,flagN_of E.2.1.vb]
    exact (dryOpen_cost J E).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [h,H.no_band,H.rev.no_band,H.no_open]
  have h₁ := H.takes J
  have h₂ := H.rev.takes J.rev
  omega

def dryBandTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, dryJumpWeight X D s t e m.1 m.2 z

lemma dryBandTotal_rev (X : Finset Pt) (D s t e : ℝ) (z : Pt) :
    dryBandTotal X D s t (-e) z = dryBandTotal X D s t e z := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [dryBandTotal,h,sum_image (Prod.swap_injective.injOn)]
  exact sum_congr rfl fun _ _ => dryJumpWeight_rev _ _ _ _ _ _ _ _

lemma Top.dryBand_budget (T : Top X D s) (he : e^2 = 1) (t : ℝ) :
    (∑ z ∈ lastLayer X D s, dryBandTotal X D s t e z) ≤
      4*components X D + 2*(shortJumps (outer X D s) e t).card := by
  let C := outer X D s
  unfold dryBandTotal
  rw [sum_comm]
  have h : ∀ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e m.1 m.2 z) ≤
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) := by
    intro m hm
    obtain ⟨_,_,p,q,J⟩ := mem_jumps.mp hm
    refine (dryJumpWeight_bound J).trans (Nat.add_le_add (Nat.add_le_add le_rfl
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
lemma dryBand_at (J : Jump (outer X D s) f a b p q) (he : e^2=1) (t : ℝ) (z : Pt) :
    dryJumpWeight X D s t f a b z ≤ dryBandTotal X D s t e z := by
  have h : dryJumpWeight X D s t f a b z ≤ dryBandTotal X D s t f z :=
    single_le_sum (f:=fun m : Pt × Pt => dryJumpWeight X D s t f m.1 m.2 z)
      (fun _ _ => Nat.zero_le _) (J.mem J.edge.left J.edge.right)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (J.edge.sign.trans he.symm) with rfl|rfl
  · exact h
  rwa [dryBandTotal_rev] at h

lemma DryThirdMark.charge (H : DryThirdMark X D s t f z a b) (he : e^2=1) :
    2 ≤ dryBandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := H.jump
  apply le_trans _ (dryBand_at J he t z)
  rw [dryJumpWeight,dryThirdWeight,if_pos H]
  omega

lemma DryBand.charge (F : DryBand X D s t f z a b) (he : e^2=1) :
    forkCost X D s t z ≤ dryBandTotal X D s t e z := by
  obtain ⟨p,q,J⟩ := F.jump
  apply le_trans _ (dryBand_at J he t z)
  rw [dryJumpWeight,dryBandWeight,if_pos F]
  omega

lemma DrySlot.charge (H : DrySlot X D s t f z a b p q) (he : e^2=1) :
    nodes X D s t z ≤ dryBandTotal X D s t e z := by
  by_cases h : 0 < tDegree X D s t z
  · have h' : OpenMark X D s t f z a b := ⟨H.hz,H.joined,h⟩
    apply le_trans _ (dryBand_at H.skip he t z)
    rw [dryJumpWeight,openWeight,if_pos h']
    omega
  unfold nodes
  omega

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma unused_charge (hz : z ∈ unused X D s) (he : e^2=1)
    (h₁ : 1 < (shell (outer X D s) z t).card) (h₂ : 0 < tDegree X D s t z) :
    2 ≤ dryBandTotal X D s t e z := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h₁
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨f,hf,h⟩ := dir_of_ne (G.two_dirs (outer_X ha) (outer_X hb) hza hzb hn)
  have H : DryThirdMark X D s t f z a b := ⟨G,hz,ha,hb,hza,hzb,h,hf,tDegree_pos.mp h₂⟩
  exact H.charge he

lemma unused_share (hz : z ∈ unused X D s) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + dryBandTotal X D s t e z := by
  have h : shell (outer X D s) z s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (G.unused_lt hz (outer_X (shell_sub ha))).ne (mem_shell.mp ha).2
  have hh := G.unused_charge hz he
  have hn : z ∉ singleEnd X D s := fun k => (mem_sdiff.mp hz).2 (single_sub k)
  have h' := shell_outer_last X D s t z
  change _ + tDegree X D s t z = _ at h'
  have h₁ := G.outer_t (unused_last hz) (G.no_s hz)
  rw [demand,h,card_empty,innerShare,if_neg hn]
  simp only [rebates,zeroT,oneT,mem_filter,hz,true_and,flagN]
  split_ifs <;> omega

end DryRay
end

section
lemma DryRay.angled (G : DryRay X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) : turn z a b ≠ 0 := by
  by_cases h : dist a b = D
  · exact G.not_turned hz ha (outer_X hb) h hza hzb
  exact G.outer_insert hz ha hza hb (G.cap _ ha _ (outer_X hb) h)
    (by rintro rfl; exact G.lt.ne (hzb.symm.trans hza))

lemma DrySlot.fan (J : DrySlot X D s t e z a b p q) (G : DryRay X D s t)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) : SameFan X D a x ∨ SameFan X D b x := by
  by_contra! h
  have h₁ := J.joined.dry_toward J.toDryRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) J.pin J.edge_cap
    (J.fan_cap J.pin (outer_X hx) h.1)
  have h₂ := J.joined.rev.dry_toward J.toDryRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.hb hx J.joined.zb hzx) J.rev.pin J.rev.edge_cap
    (J.fan_cap J.rev.pin (outer_X hx) h.2)
  exact J.between_skip J.skip.edge J.joined.xz hx h₁ (spin_neg.mp h₂)

namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma next_jump (ho : (shell (outer X D s) z s).card ≤ 1) (hn : ¬ SameFan X D a b) :
    ∃ p q, Jump (outer X D s) e a b p q :=
  (F.choice (fun _ hx h k => h.ab (card_le_one.mp ho _ (mem_shell.mpr ⟨F.ha,F.za⟩)
    _ (mem_shell.mpr ⟨hx,k⟩)))).resolve_right hn

lemma apart (K : DryReach X D s t f z a c) (hbc : b ≠ c)
    (L : Step (outer X D s) e a b) (M : Step (outer X D s) f a c) : f = -e := by
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans F.sign.symm)).resolve_left
  intro he
  subst f
  exact hbc (L.unique M)

lemma flat (K : DryReach X D s t (-e) z a c)
    (B : Base (active X D) p a) (hpb : dist p b ≤ s) (hpc : dist p c ≤ s) :
    tDegree X D s t z = 0 := by
  have H := F.other_side K
  obtain ⟨hc,hb⟩ := F.side_pins H K.xb K.zb K.ab B hpb hpc
  by_contra hn
  obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero hn)
  have hpx := (F.leaf_shape hx hzx B (F.lt.le.trans_eq hb.symm) hpb).1
  exact H.span.bc (HighRay.three_eq F.hz B.left (outer_ne_last K.hb hx).symm
    (outer_ne_last F.hb hx).symm hzx K.zb F.zb hpx hc hb)

lemma paired_mark (K : DryReach X D s t (-e) z a c)
    (h : ∃ p q, Jump (outer X D s) e a b p q) (hn : ¬ SameFan X D a c)
    (ho : (shell (outer X D s) z s).card ≤ 1) :
    DryBand X D s t e z a b := by
  refine ⟨F,h,.inr ⟨c,K.xb,K.zb,F.other_side K,K.ab,ho,?_⟩⟩
  intro p q J
  exact F.fan_cap ((F.base_outer F.va).mp J.start.toBase).flip K.xb hn

end DryReach

lemma DryBand.charge_pair (F : DryBand X D s t e z a b)
    (K : DryBand X D s t (-e) z a c) (hf : f^2=1) :
    2 ≤ dryBandTotal X D s t f z := by
  obtain ⟨_,_,J⟩ := F.jump
  obtain ⟨_,_,L⟩ := K.jump
  have h : 2 ≤ dryBandTotal X D s t e z := by
    apply le_trans _ (pay_pair (fun m : Pt × Pt => dryJumpWeight X D s t e m.1 m.2 z)
      (J.mem J.edge.left J.edge.right)
      (show (c,a) ∈ allJumps X D s e by simpa [allJumps] using L.rev.mem L.edge.right L.edge.left)
      (fun h => K.face.bc (congrArg Prod.fst h)))
    simp only [dryJumpWeight,dryBandWeight,if_pos F,if_pos K,forkCost]
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans hf.symm) with rfl|rfl
  · exact h
  rwa [dryBandTotal_rev] at h

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma no_bend (F : DryReach X D s t e z a b) (K : DryReach X D s t f z a c)
    (hbc : b ≠ c) (ho : (shell (outer X D s) z s).card ≤ 1)
    (hn : ¬ SameFan X D a b) (hn' : ¬ SameFan X D a c) (hl : r^2=1) :
    tDegree X D s t z = 0 ∧ 2 ≤ dryBandTotal X D s t r z := by
  obtain ⟨p,q,J⟩ := F.next_jump ho hn
  obtain ⟨u,v,L⟩ := K.next_jump ho hn'
  obtain rfl := F.apart K hbc J.edge L.edge
  have B := ((G.base_outer F.va).mp J.start.toBase).flip
  have F' : DryReach X D s t (- -e) z a b := by simpa using F
  exact ⟨F.flat K B (G.jump_cap J) (G.fan_cap B K.xb hn'),
    (F.paired_mark K ⟨_,_,J⟩ hn' ho).charge_pair (K.paired_mark F' ⟨_,_,L⟩ hn ho) hl⟩

lemma plain_one (hz : z ∈ singleEnd X D s) (hp : PlainEnd X D s t z)
    (he : e^2=1) (ho : (shell (outer X D s) z s).card ≤ 1) :
    2*(shell (outer X D s) z t).card + nodes X D s t z ≤ 2 + dryBandTotal X D s t e z := by
  obtain ⟨a,ha,hza⟩ := G.single_contact hz
  have hv := pin_outer (s:=s) (linked_sub ha)
  have hl := G.outer_t (single_last hz) ho
  by_cases h : 0 < (shell (outer X D s) z t).card
  · obtain ⟨b,hb⟩ := card_pos.mp h
    obtain ⟨f,F⟩ := G.reach (single_last hz) ho (outer_X hv) (shell_sub hb) hza (mem_shell.mp hb).2
    have hn := hp hv F.hb F.face.bc hza F.zb.ge
    by_cases k : 1 < (shell (outer X D s) z t).card
    · obtain ⟨c,hc,hcb⟩ := exists_mem_ne k b
      obtain ⟨g,K⟩ := G.reach (single_last hz) ho (outer_X hv) (shell_sub hc) hza (mem_shell.mp hc).2
      obtain ⟨h₁,h₂⟩ := G.no_bend F K hcb.symm ho hn (hp hv K.hb K.face.bc hza K.zb.ge) he
      rw [nodes,h₁]
      omega
    by_cases hx : 0 < tDegree X D s t z
    · have H : DryBand X D s t f z a b := ⟨F,F.next_jump ho hn,.inl hx⟩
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

end DryRay
end

section
lemma DryRay.gap_join (G : DryRay X D s t) (h : JoinS X D s e z a b)
    (hz : z ∈ singleEnd X D s) (hn : ¬ SameFan X D a b) :
    ∃ p q, DrySlot X D s t e z a b p q := by
  have H := (h.outer_or_fan hz).resolve_left hn
  rcases G.outer_paired.shared H with ⟨u,A,B⟩|⟨p,q,J⟩
  · exact (hn ⟨u,((G.base_outer h.va).mp A.toBase).flip,
      ((G.base_outer h.vb).mp B.toBase).flip⟩).elim
  exact ⟨p,q,G,single_last hz,h,J⟩

lemma DryRay.plain_share (G : DryRay X D s t) (hz : z ∈ lastLayer X D s)
    (hp : PlainEnd X D s t z) (he : e^2=1) :
    demand X D s t z + rebates X D s t z ≤ 4 + dryBandTotal X D s t e z := by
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

def dryCarry (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  demand X D s t z + rebates X D s t z - (4+dryBandTotal X D s t e z)

def dryTotalCarry (X : Finset Pt) (D s t e : ℝ) :=
  ∑ z ∈ lastLayer X D s, dryCarry X D s t e z

lemma DryRay.unused_zero (G : DryRay X D s t) (hz : z ∈ unused X D s) (he : e^2=1) :
    dryCarry X D s t e z = 0 := Nat.sub_eq_zero_of_le (G.unused_share hz he)

lemma DryRay.total_eq (G : DryRay X D s t) (he : e^2=1) :
    dryTotalCarry X D s t e = ∑ z ∈ singleEnd X D s, dryCarry X D s t e z := by
  symm
  exact sum_subset single_last fun _ hx hy =>
    G.unused_zero ((last_cases hx).resolve_left hy) he

lemma HighThird.dryReserve (G : HighThird X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card ≤
      4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + dryTotalCarry X D s t e := by
  have h (z : Pt) (_ : z ∈ lastLayer X D s) :
      demand X D s t z + rebates X D s t z ≤ 4+dryBandTotal X D s t e z+dryCarry X D s t e z := by
    unfold dryCarry;omega
  have k := sum_le_sum h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.dryBand_budget he t
  unfold dryTotalCarry
  omega
end

section
namespace DrySlot
variable (J : DrySlot X D s t e z a b p q)
include J

lemma backed (G : DryRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) (H : Base (active X D) u a) : Base (active X D) u x := by
  have h₁ := G.fan_cap H J.joined.hb (G.jump_apart J.skip)
  apply G.pin_base (active_sub H.left) (outer_X hx)
  by_contra k
  exact h.skew (J.joined.dry_toward J.toDryRay J.hz (outer_X hx) hzx
    (G.angled J.hz J.joined.ha hx J.joined.za hzx) H h₁
    (G.cap _ (active_sub H.left) _ (outer_X hx) k))

lemma terminal (G : DryRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t)
    (h : Spin e z x a) : a ∈ tipsD X D ∧ Base (active X D) p x := by
  have hb := J.backed G hx hzx h J.pin
  refine ⟨mem_sdiff.mpr ⟨J.joined.va,?_⟩,hb⟩
  intro ha
  obtain ⟨u,hu,v,hv,hn,hau,hav⟩ := hub_pair ha
  have U := (G.pin_base J.joined.ha hu hau).flip
  have V := (G.pin_base J.joined.ha hv hav).flip
  exact hn (G.common_unique U (J.backed G hx hzx h U) V (J.backed G hx hzx h V) h.bc.symm)

lemma side_choice (G : DryRay X D s t) (hx : x ∈ outer X D s) (hzx : dist z x = t) :
    (a ∈ tipsD X D ∧ Base (active X D) p x) ∨
    (b ∈ tipsD X D ∧ Base (active X D) q x) := by
  rcases spin_cases J.joined.sign (G.angled J.hz J.joined.ha hx J.joined.za hzx) with h|h
  · have k := (spin_cases J.joined.sign (G.angled J.hz J.joined.hb hx J.joined.zb hzx)).resolve_right
      (fun k => G.between_skip J.skip.edge (last_X J.hz) hx h k)
    exact .inr (J.rev.terminal G hx hzx (spin_neg.mpr k))
  exact .inl (J.terminal G hx hzx h)

end DrySlot

lemma dry_seat_hits (H : DryRay X D s t) (F : FanSeat X D s t u a z)
    (hz : z ∈ lastLayer X D s) (h : a ∈ tipsD X D ∨ z ∈ cornersY X D s) :
    2*(fanHits X D t u z).card ≤ seatPrice X D s t z (u,a) := by
  have h₁ : (fanHits X D t u z).card ≤ 2 :=
    circles_bound (active_ne_rest F.base.left (last_rest hz))
      (fun _ hx => (mem_fanHits.mp hx).2.1) (fun _ hx => (mem_fanHits.mp hx).2.2)
  simp only [seatPrice,if_pos F,seatBase,if_pos h,flagN]
  split <;> omega
end

section
namespace DryReach
variable (F : DryReach X D s t e z a b)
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

end DryReach
end

section
namespace DryReach
variable (F : DryReach X D s t e z a b)
include F

lemma one_bill (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    nodes X D s t z ≤ dryBandTotal X D s t f z + seatSum X D s t z := by
  by_cases h : SameFan X D a b
  · obtain ⟨u,U,B⟩ := h
    have S := F.seat ho U B
    by_cases ha : a ∈ hubs X D
    · exact ((min_le_right _ _).trans (F.hub_leaf U B ha)).trans
        (S.paid_one.trans (Nat.le_add_left _ _))
    exact (nodes_le _ _ _ _ _).trans ((S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,ha⟩))).trans
      (Nat.le_add_left _ _))
  by_cases h' : 0 < tDegree X D s t z
  · have M : DryBand X D s t e z a b := ⟨F,F.next_jump ho h,.inl h'⟩
    exact ((le_max_right _ _).trans (M.charge hf)).trans (Nat.le_add_right _ _)
  unfold nodes
  omega

lemma double_bill (K : DryReach X D s t e z a c) (hbc : b ≠ c)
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

lemma both_fans (K : DryReach X D s t (-e) z a c)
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

lemma fan_jump (K : DryReach X D s t (-e) z a c)
    (U : Base (active X D) u a) (B : Base (active X D) u b)
    (hc : ¬ SameFan X D a c) (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ dryBandTotal X D s t f z + seatSum X D s t z := by
  have S := F.seat ho U B
  have J := K.next_jump ho hc
  by_cases h : a ∈ hubs X D
  · have hh := F.other_side K
    have M : DryBand X D s t (-e) z a c :=
      ⟨K,J,.inr ⟨b,F.xb,F.zb,hh.rev,F.ab,ho,fun _ _ H => F.other_gap U B h H⟩⟩
    obtain ⟨p,q,H⟩ := J
    have hi := K.flat (by simpa using F : DryReach X D s t (- -e) z a b)
      (M.pin H) (K.jump_cap H) (F.other_gap U B h H)
    have hk := M.charge hf
    unfold forkCost at hk
    have := S.paid_one
    unfold nodes;omega
  have hp := S.paid_two (.inl (mem_sdiff.mpr ⟨F.va,h⟩))
  by_cases h' : 0 < tDegree X D s t z
  · have M : DryBand X D s t (-e) z a c := ⟨K,J,.inl h'⟩
    have hk := M.charge hf
    unfold forkCost at hk
    omega
  unfold nodes;omega

lemma two_bill (K : DryReach X D s t r z a c) (hbc : b ≠ c)
    (ho : (shell (outer X D s) z s).card ≤ 1) (hf : f^2=1) :
    2 + nodes X D s t z ≤ dryBandTotal X D s t f z + seatSum X D s t z := by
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

end DryReach
end

section
lemma DryRay.seat_cover (G : DryRay X D s t) (hz : z ∈ cornersY X D s) :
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
    exact dry_seat_hits G (mem_filter.mp hu).2 (single_last (heavy_sub hz)) (.inr hz)
  omega

lemma DrySlot.not_fixed (J : DrySlot X D s t e z a b p q) :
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

lemma DrySlot.unmet_empty (J : DrySlot X D s t e z a b p q)
    (G : DryRay X D s t) : unmet X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  rcases J.side_choice G hx hzx with ⟨_,H⟩|⟨_,H⟩
  · exact hn ⟨p,a,J.fan_seat J.hz J.pin H J.joined.za hzx J.not_fixed,J.base_pin H⟩
  exact hn ⟨q,b,J.fan_seat J.hz J.rev.pin H J.joined.zb hzx J.rev.not_fixed,J.base_pin H⟩

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma lone_pay (hz : z ∈ singleEnd X D s) (he : e^2=1)
    (ho : (shell (outer X D s) z s).card ≤ 1) : dryCarry X D s t e z ≤ seatSum X D s t z := by
  rw [dryCarry,single_charge hz]
  have hl := G.outer_t (single_last hz) ho
  by_cases h : 0 < (shell (outer X D s) z t).card
  · obtain ⟨a,ha,hza⟩ := G.single_contact hz
    obtain ⟨b,hb⟩ := card_pos.mp h
    have hx := active_sub (linked_sub ha)
    obtain ⟨f,F⟩ := G.reach (single_last hz) ho hx (shell_sub hb) hza (mem_shell.mp hb).2
    by_cases k : 1 < (shell (outer X D s) z t).card
    · obtain ⟨c,hc,hcb⟩ := exists_mem_ne k b
      obtain ⟨g,K⟩ := G.reach (single_last hz) ho hx (shell_sub hc) hza (mem_shell.mp hc).2
      have := F.two_bill K hcb.symm ho he
      omega
    have := F.one_bill ho he
    omega
  have := nodes_le X D s t z
  omega

lemma unfixed_pay (hz : z ∈ singleEnd X D s) (he : e^2=1) (hn : z ∉ fixedY X D s) :
    dryCarry X D s t e z ≤ seatSum X D s t z := by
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
  rw [dryCarry,single_charge hz]
  have := H.charge he
  have := G.last_outer (single_last hz)
  omega

end DryRay
end

section
lemma DryReach.no_seam (F : DryReach X D s t e z a b) (U : Base (active X D) u a)
    (B : Base (active X D) u b) (J : Jump (outer X D s) e a c p q) : False := by
  have hp := (F.tip U B).unique ((F.tip_outer F.va).mp J.start)
  subst p
  exact (F.partner U.flip).rot.rot.skew (((F.tip_outer U.left).mp J.end_left).last B F.face.bc.symm)

lemma DrySlot.no_hub (J : DrySlot X D s t e z a b p q)
    (G : DryRay X D s t) (ha : a ∈ hubs X D)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) (h : SameFan X D a x) : False := by
  obtain ⟨u,U,B⟩ := h
  obtain ⟨_,V⟩ := (J.side_choice G hx hzx).resolve_left (fun k => (mem_sdiff.mp k.1).2 ha)
  have huq : u ≠ q := by rintro rfl;exact G.jump_apart J.skip ⟨_,U,J.rev.pin⟩
  have hax : a ≠ x := by rintro rfl;exact G.lt.ne (hzx.symm.trans J.joined.za)
  have hbx : b ≠ x := by rintro rfl;exact G.lt.ne (hzx.symm.trans J.joined.zb)
  have hu := hub_of (active_sub U.left) J.joined.ha (outer_X hx) hax (G.base_pin U) (G.base_pin B)
  have hq := hub_of (active_sub V.left) J.joined.hb (outer_X hx) hbx
    (G.base_pin J.rev.pin) (G.base_pin V)
  have hv := hub_of (outer_X hx) (active_sub U.left) (active_sub V.left) huq
    (G.base_pin B.flip) (G.base_pin V.flip)
  have haq : a ≠ q := by rintro rfl;exact G.gap.not_ge ((G.base_pin J.rev.pin).symm.trans_le J.joined.limit)
  simp [G.bare_set ha hu hq U.ne.symm haq huq,hax.symm,B.ne.symm,V.ne.symm] at hv

namespace FanSeat
variable (F : FanSeat X D s t u a z) (G : DryRay X D s t)
include F G

lemma dry_opposite (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s) :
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

lemma dry_blocks_solo (ha : a ∈ hubs X D) (hz : z ∈ cornersY X D s)
    (hy : y ∈ singleEnd X D s) (hya : dist y a = s) : y ∈ cornersY X D s := by
  obtain ⟨v,c,K,hn⟩ := F.dry_opposite G ha hz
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
lemma DryRay.inside_price (G : DryRay X D s t) (ha : a ∈ hubs X D) :
    (∑ u ∈ shell (hubs X D) a D, insidePrice X D s t u a) ≤
      (shell (hubs X D) a D).card + 2 * flagN (2 ≤ (claimants X D s t a).card) := by
  by_cases h : ∃ u ∈ shell (hubs X D) a D, FrontSeat X D s t u a
  · obtain ⟨u,hu,z,hz,F⟩ := h
    obtain ⟨v,b,K,hn⟩ := F.dry_opposite G ha hz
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
        exact h ⟨y,F.dry_blocks_solo G ha hz hy H.za,H⟩)]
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

lemma DryRay.seat_upper (G : DryRay X D s t) :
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

lemma DryRay.seat_and_arm (G : DryRay X D s t) (he : e^2=1) :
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

lemma dry_adjacent (G : DryRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hv : v ∈ X) (hbv : dist b v = D) (hn : v ≠ a) : dist v y = D := by
  by_contra hf
  have hcv : dist c v ≤ s := by
    apply G.cap c F.xc v hv
    exact fun h => G.no_four F.xa hv F.xb F.xc hn.symm F.ne F.ab F.ac
      ((dist_comm _ _).trans hbv) ((dist_comm _ _).trans h)
  have hvy := G.cap v hv y hy hf
  have hby := F.near_end hy h hzy G.toHighThird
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

lemma dry_terminal (G : DryRay X D s t) (hy : y ∈ X) (hay : dist a y = s)
    (hzy : dist z y = t) (h : dist b y ≤ dist c y)
    (hk : ¬ CoveredT X D s t z y) : b ∈ tipsD X D := by
  refine mem_sdiff.mpr ⟨F.vb,fun hb => ?_⟩
  obtain ⟨v,hv,hn⟩ := exists_mem_ne (show 1 < (shell X b D).card from (mem_heavy.mp hb).2) a
  obtain ⟨hv,hbv⟩ := mem_shell.mp hv
  exact hk (F.covers G.toThird hy hzy hv hbv hn (F.dry_adjacent G hy hay hzy h hv hbv hn))

end FixedCorner
end

section
lemma DryRay.debt_use (G : DryRay X D s t) (hA : A ⊆ X)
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
  have hay := F.last_level G.toHighThird (hA hy) hzy h
  rcases le_total (dist b y) (dist c y) with h|h
  · have W : Way X D s t a b c z y := ⟨F,F.dry_terminal G (hA hy) hay hzy h hk,
      hA hy,hay,hzy,h,hk⟩
    exact ⟨(a,b),mem_union_right _ (mem_filter.mpr ⟨W.dir,c,z,y,W,hy⟩),.inr ⟨c,W⟩⟩
  have W : Way X D s t a c b z y := ⟨F.swap,F.swap.dry_terminal G (hA hy) hay hzy h hk,
    hA hy,hay,hzy,h,hk⟩
  exact ⟨(a,c),mem_union_right _ (mem_filter.mpr ⟨W.dir,b,z,y,W,hy⟩),.inr ⟨b,W⟩⟩

lemma DryRay.debt_total (G : DryRay X D s t) (hA : A ⊆ X) :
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
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma fixed_pay (hz : z ∈ fixedY X D s) (e : ℝ) :
    dryCarry X D s t e z ≤ seatSum X D s t z +
      ((debts X X D s t z).card + (debts X (outer X D s) D s t z).card) := by
  have h := fixedY_sub hz
  have hy := heavy_sub h
  have hh := G.seat_cover h
  have := G.last_outer (single_last hy)
  have := debts_split X D s t z
  change _ ≤ _ + (_ + (unmet X D s t z).card)
  rw [dryCarry,single_charge hy,nodes,tDegree]
  omega

lemma dryCarry_total (he : e^2=1) :
    dryTotalCarry X D s t e ≤ (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
      (2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) := by
  let f := fun z => (debts X X D s t z).card + (debts X (outer X D s) D s t z).card
  have h (z : Pt) (hz : z ∈ singleEnd X D s) :
      dryCarry X D s t e z ≤ seatSum X D s t z + if z ∈ fixedY X D s then f z else 0 := by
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
  have := G.dryReserve he
  have := G.dryCarry_total he
  have := G.seat_and_arm he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  omega

end DryRay

lemma DryRay.budget (G : DryRay X D s t) (he : e^2=1) :
    2*(distMult X s+distMult X t)+4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t ≤
      4*X.card + 2*(claims X D s t).card +
        (clashes X X D s t).card + (clashes X (outer X D s) D s t).card := by
  have := G.raw_budget he
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  omega

lemma DryRay.loss_limit (G : DryRay X D s t) :
    2 + 2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t ≤
      (claims X D s t).card + (clashes X X D s t).card := by
  have := G.budget (show (1:ℝ)^2=1 by norm_num)
  have := G.many
  have := G.many_t
  have := card_le_card (clash_le (D:=D) (s:=s) (t:=t) (show outer X D s ⊆ X from outer_X))
  omega
end

section
lemma DryRay.claim_pair (G : DryRay X D s t) (ha : a ∈ claims X D s t) :
    ∃ u v, FanEnds X D s a u v ∧ FrontSeat X D s t u a ∧ FrontSeat X D s t v a ∧
      u ∈ hubs X D ∧ v ∈ hubs X D := by
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp h
  obtain ⟨hu,F⟩ := mem_filter.mp hu
  obtain ⟨hv,K⟩ := mem_filter.mp hv
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hv,hav⟩ := mem_shell.mp hv
  exact ⟨u,v,G.fan_hubs hu hv (hubs_X ha) hau hav hn,F,K,hu,hv⟩

lemma FanEnds.dry_forward (L : FanEnds X D s a u v) (G : DryRay X D s t)
    (h : FrontSeat X D s t v a) :
    ∃ b z, FixedCorner X D s u a b z ∧ FanSeat X D s t v a z := by
  obtain ⟨z,hz,F⟩ := h
  obtain ⟨w,b,K,hn⟩ := F.dry_opposite G L.vu hz
  have hw : w ∈ visible X a D := G.hub_visible K.hub ((dist_comm _ _).trans K.ab)
  obtain rfl := (L.cases hw).resolve_right hn.symm
  exact ⟨b,z,K,F⟩

lemma FixedCorner.dry_forward (F : FixedCorner X D s u a b z) (G : DryRay X D s t)
    (K : FanSeat X D s t v a z) (hn : u ≠ v) (hx : x ∈ X) (hvx : dist v x = D)
    (hzx : dist z x = t) : dist u x = s := by
  apply F.last_level G.toHighThird hx hzx
  intro hux
  refine G.no_four F.xa K.xu F.xb hx hn ?_ F.ab hux K.ua hvx
  exact fun h => G.lt.ne (hzx.symm.trans (h ▸ F.zb))

lemma DryRay.chosen (G : DryRay X D s t) :
    ∃ a b c z y, FixedCorner X D s a b c z ∧ y ∈ X ∧ dist a y = s ∧ dist z y = t := by
  rcases (Nat.add_pos_iff_pos_or_pos.mp (show 0 < (claims X D s t).card +
    (clashes X X D s t).card by have := G.loss_limit;omega)) with h|h
  · obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨u,v,L,_,hv,_,_⟩ := G.claim_pair ha
    obtain ⟨b,z,F,K⟩ := L.dry_forward G hv
    obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
    exact ⟨u,a,b,z,x,F,hx,F.dry_forward G K L.ne hx hvx hzx,hzx⟩
  obtain ⟨o,ho⟩ := card_pos.mp h
  obtain ⟨_,c,z,y,H,_⟩ := mem_filter.mp (mem_inter.mp ho).2
  exact ⟨o.1,o.2,c,z,y,H.toFixedCorner,H.hy,H.ay,H.zy⟩

lemma DryRay.has_fixed (G : DryRay X D s t) : (fixedHubs X D s).Nonempty := by
  obtain ⟨a,_,_,_,_,F,_⟩ := G.chosen
  exact ⟨a,F.marked⟩
end

section
lemma FixedCorner.dry_bound (F : FixedCorner X D s a b c z) (G : DryRay X D s t)
    (hy : y ∈ X) (hay : dist a y = s) (hzy : dist z y = t) : s*dist a z < 2*(s^2-t^2) := by
  have h₁ := along_eq a b y
  have h₂ := along_eq a c y
  have h₃ := along_eq a z y
  rw [F.ab,hay] at h₁
  rw [F.ac,hay] at h₂
  rw [hay,hzy] at h₃
  have h₄ : D*s ≤ along a b y + along a c y := by
    have h : dist b y^2 + dist c y^2 ≤ D^2+s^2 := by
      rcases le_total (dist b y) (dist c y) with h|h
      · linarith only [sq_cap (F.near_end hy h hzy G.toHighThird),sq_cap (F.bound _ F.xc _ hy)]
      exact add_le_add (sq_cap (F.bound _ F.xb _ hy)) (sq_cap (F.swap.near_end hy h hzy G.toHighThird))
    linarith only [h₁,h₂,h,sq_nonneg (D-s)]
  have h₅ : 0 < along a z y := by
    linarith only [h₃,(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg (dist a z)]
  have hr := dist_pos.mpr F.az
  have hs : 0.7*D < s := (sq_lt_sq₀ (by have := F.pos;positivity) G.positive.le).mp
    (by linarith only [G.strong_ratio,sq_pos_of_pos G.pos])
  have hk : 2*dist a z < s := by linarith only [hs,F.fixed_width,F.pos]
  apply lt_of_mul_lt_mul_left _ (mul_pos G.pos hr).le
  linarith only [F.proj_both y,mul_lt_mul_of_pos_right F.axial h₅,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg (dist a z)),congrArg (fun m => D*dist a z*m) h₃,
    mul_lt_mul_of_pos_left hk (mul_pos G.pos (sq_pos_of_pos hr))]
end

section
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma scale : s*(D-s) < 2*(s^2-t^2) := by
  obtain ⟨_,_,_,_,_,F,hy,h,h'⟩ := G.chosen
  exact (mul_lt_mul_of_pos_left F.radial G.positive).trans (F.dry_bound G hy h h')

lemma wide_gap : 7*(D-s) < 6*(D-t) := by
  apply lt_of_mul_lt_mul_left _ G.positive.le
  linarith only [G.scale,mul_pos G.positive (sub_pos.mpr G.lt),sq_pos_of_pos (sub_pos.mpr G.lt)]

lemma fixed_empty (F : FixedCorner X D s a b c z) : middleD X D a = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := F.cap_middle G.toThird hx
  have k := dist_triangle a z x
  rw [(mem_middleD.mp hx).2.1] at k
  linarith only [h,k,G.wide_gap,F.thin.fraction]

lemma no_extra (F : FixedCorner X D s a b c z) (hx : x ∈ X) (hax : dist a x = D) :
    x = b ∨ x = c := by
  by_contra! h
  exact (notMem_empty x) (G.fixed_empty F ▸ F.ends.middle hx hax h.1 h.2)

lemma has_thin (M : Minimal X l) : Thin D s l := by
  obtain ⟨_,_,_,_,_,F,_⟩ := G.chosen
  exact F.thin.smaller M.pos (M.le F.xa F.xz F.az)

lemma thin_gap (M : Minimal X l) : l < D-t := by
  linarith only [G.wide_gap,(G.has_thin M).fraction]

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

end DryRay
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

lemma dry_across (G : DryRay X D s t) : 0 < turn b z a * turn b z y := by
  have hy := along_eq a b y
  have hu₂ := coords a b y
  have hz := coords a b z
  rw [F.ab,F.ay] at hy hu₂
  rw [F.ab] at hz
  have hu : 0 < along a b y := by
    linarith only [hy,sq_cap (F.near_end F.hy F.near F.zy G.toHighThird),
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

lemma dry_opposite (G : DryRay X D s t) (W : FanSeat X D s t a b w) :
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
  have hx : Spin e b y z := spin_neg.mp (Spin.transport hz.rev (sign_neg he) (by rw [mul_comm];exact F.dry_across G))
  have hneg := signed_product he hk hx
  rwa [turn_swap b y z,mul_neg,neg_pos] at hneg

lemma dry_apart (G : DryRay X D s t) (W : FanSeat X D s t a b w) : t < dist w y := by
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
    linarith only [hh,F.dry_opposite G W,mul_le_mul_of_nonneg_right h₄ hp.le]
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

lemma dry_other_t (G : DryRay X D s t) (W : FanSeat X D s t a b w) : dist w c = t := by
  obtain ⟨x,hx,hax,hwx⟩ := W.exists_t
  rcases G.no_extra F.toFixedCorner hx hax with rfl|rfl
  · exact (G.lt.ne (hwx.symm.trans W.za)).elim
  exact hwx

end Way

namespace Way
variable (F : Way X D s t a b c z y) (G : DryRay X D s t)
  (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q)
include F G W J

lemma dry_places :
    (y = q ∧ w = p) ∨ (y = q ∧ inSlot X D s w b q) ∨
    (w = p ∧ inSlot X D s y a p) := by
  have h := F.dry_apart G W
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

lemma dry_sides : (dist a q = s ∧ dist b p = s) ∨
    (dist a q = s ∧ HasSlot X D s b q) ∨ (dist b p = s ∧ HasSlot X D s a p) := by
  rcases F.dry_places G W J with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl ⟨F.ay,W.az⟩
  · exact Or.inr (Or.inl ⟨F.ay,w,h⟩)
  exact Or.inr (Or.inr ⟨W.az,y,h⟩)

lemma dry_out (hy : y ∈ outer X D s) : y = q ∧ dist a q = s ∧
    (w = p ∨ inSlot X D s w b q) := by
  obtain rfl := (F.y_after J.seam hy).unique J.other
  refine ⟨rfl,F.ay,?_⟩
  rcases F.dry_places G W J with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h
  exact (outer_disjoint_last hy h.1).elim

end Way
end

section
lemma DryRay.claim_clear (G : DryRay X D s t) (ha : a ∈ claims X D s t) :
    middleD X D a = ∅ ∧ (shell (hubs X D) a D).card = 2 := by
  obtain ⟨u,v,L,_,h,hu,hv⟩ := G.claim_pair ha
  obtain ⟨b,z,F,K⟩ := L.dry_forward G h
  obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
  have hn : x ≠ a := fun he => G.lt.ne (hzx.symm.trans (he ▸ F.zb))
  have H : FanEdge X D s a v u x :=
    ⟨L.xu,L.xc,L.xa,hx,L.uc,L.ua,hvx,F.dry_forward G K L.ne hx hvx hzx,L.ne,hn⟩
  have hs : ({u,v} : Finset Pt) ⊆ shell (hubs X D) a D :=
    insert_subset (mem_shell.mpr ⟨hu,L.ua⟩) (singleton_subset_iff.mpr (mem_shell.mpr ⟨hv,L.uc⟩))
  refine ⟨L.clear H,le_antisymm (G.hubs_two a) ?_⟩
  simpa [L.ne] using card_le_card hs

lemma DryRay.full_claim (G : DryRay X D s t) (h : a ∈ claims X D s t) :
    ∃ u v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨u,v,A,h₁,h₂,_⟩ := G.claim_pair h
  obtain ⟨b,z,L,M⟩ := A.dry_forward G h₂
  obtain ⟨c,w,R,N⟩ := A.rev.dry_forward G h₁
  exact ⟨u,v,b,c,z,w,A,h,L,R,M,N⟩

namespace DryRay
variable (G : DryRay X D s t)
include G

lemma claim_small (h : (claims X D s t).Nonempty) :
    (claims X D s t).card < distMult (hubs X D) D := by
  have ha := G.toBad.forest.strict G.pos (claims_sub.trans hubs_X) h
  have hh := between_double_le (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)) G.pos
  have h' : betweenCount (claims X D s t) (hubs X D) D = 2*(claims X D s t).card := by
    rw [betweenCount,sum_congr rfl (fun _ ha => (G.claim_clear ha).2),sum_const,smul_eq_mul,mul_comm]
  rw [h'] at hh
  omega

end DryRay
end

section
lemma PairedGap.dry_apex (J : PairedGap D s b c u v) (h : dist a b = dist a c)
    (ha : dist a b ≤ s) (hu : dist a u = D)
    (hs : D^2 < 2*s^2) (ht : 0.58*D ≤ t) (hk : dist b c = s) :
    dist a b < t := by
  obtain ⟨F,hp⟩ := positive_axis J.ne u
  obtain ⟨k,_,_,hp',h₀,h₁,h₂⟩ := J.coordinates F
  have h₃ := F.metric a b
  have h₄ := F.metric a u
  rw [F.midpoint J.ne h,F.left,F.start] at h₃
  rw [hu,F.midpoint J.ne h] at h₄
  have hd := J.pos.trans J.gap
  rw [hk] at h₁ hp'
  have hs' : 0.7071*D ≤ s := by
    apply le_of_sq_le_sq _ J.pos.le
    linarith only [hs,sq_nonneg D]
  have hv' : s/2+F.u u ≤ 0.7072*D := by
    apply le_of_mul_le_mul_left _ J.pos
    linarith only [hp',mul_le_mul_of_nonneg_right hs' hd.le,sq_nonneg D]
  have hy : 0.707*D ≤ F.v u := le_of_sq_le_sq (by
    have hn : 0 ≤ s/2+F.u u := by linarith only [J.pos,k]
    linarith only [h₁,hp',(sq_le_sq₀ hn (by positivity)).mpr hv',sq_nonneg D]) hp
  have hz : F.v a ≤ D := le_of_sq_le_sq (by
    linarith only [h₃,sq_cap (ha.trans J.gap.le),sq_nonneg (dist b c)]) hd.le
  have hv : -0.293*D ≤ F.v a := by
    have h' : F.v u - F.v a ≤ D := le_of_sq_le_sq
      (by linarith only [h₄,sq_nonneg (F.u u)]) hd.le
    linarith only [h',hy]
  have hw : F.v a ≤ 0.293*D := by
    by_contra! hm
    have hv' : 0.75*D^2 ≤ (F.v u - F.v a)^2 := by
      linarith only [h₄,sq_cap (J.pq.trans J.gap.le),congrArg (fun w : ℝ => w^2) h₀]
    have hu' : F.v u ≤ D := le_of_sq_le_sq (by
      linarith only [h₁,(sq_lt_sq₀ J.pos.le hd.le).mpr J.gap,sq_nonneg (s/2-F.u u)]) hd.le
    by_cases hh : F.v u ≤ F.v a
    · linarith only [hv',mul_nonneg (sub_nonneg.mpr hh)
        (show 0 ≤ 0.293*D-(F.v a-F.v u) by linarith only [hy,hz]),
        mul_le_mul_of_nonneg_right (show F.v a - F.v u ≤ 0.293*D by linarith only [hy,hz]) hd.le,
        sq_pos_of_pos hd]
    have hh' : 0.86*D ≤ F.v u-F.v a := le_of_sq_le_sq
      (by linarith only [hv',sq_nonneg D]) (sub_nonneg.mpr (le_of_not_ge hh))
    linarith only [hh',hu',hm,hd]
  have he : 0 < t := by linarith only [ht,hd]
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  linarith only [h₃,sq_cap (J.ab.trans J.gap.le),
    mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 0.293*D+F.v a by linarith only [hv]),
    (sq_le_sq₀ (by positivity) he.le).mpr ht,sq_pos_of_pos hd]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real

section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : DryRay X D s t)
include F G

lemma dry_zc : dist z c = t := by
  obtain ⟨x,hx,hvx,hzx⟩ := F.M.exists_t
  rcases G.no_extra F.R hx hvx with rfl|rfl
  · exact (G.lt.ne (hzx.symm.trans F.L.zb)).elim
  exact hzx

lemma dry_uc : dist u c = s :=
  F.L.dry_forward G F.M F.ne F.R.xc F.R.ac (F.dry_zc G)

lemma dry_edge : FanEdge X D s a u v b :=
  ⟨F.xu,F.xa,F.xc,F.L.xc,F.ua,F.uc,F.L.ac,F.swap.dry_uc G,F.ne.symm,F.L.ne.symm⟩

lemma dry_chords : dist a c = dist a b := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  have hn : b ≠ c := fun h => G.lt.ne ((F.dry_zc G).symm.trans (h ▸ F.L.zc))
  have h := equal_cross_axis hbc (G.rest_limit F.L.hz F.R.xz)
    G.tpos G.lt hn ((dist_comm _ _).trans F.L.zc) ((dist_comm _ _).trans F.R.zc)
    ((dist_comm _ _).trans (F.swap.dry_zc G)) ((dist_comm _ _).trans (F.dry_zc G))
    (F.L.zb.trans F.R.zb.symm)
  rw [dist_comm a c,dist_comm a b,h]

lemma dry_trapezoid : PairedGap D s b c u v := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  exact ⟨G.positive,G.gap,fun h => G.lt.ne ((F.dry_zc G).symm.trans (h ▸ F.L.zc)),
    (dist_comm _ _).trans F.L.ac,(dist_comm _ _).trans F.R.ac,
    (dist_comm _ _).trans (F.swap.dry_uc G),(dist_comm _ _).trans (F.dry_uc G),hbc,F.ac⟩

lemma dry_bare : BareThree X D s t a u v b c := ⟨G.toHighThird,F.toFanEnds,F.L.ends,F.R.ends⟩

lemma dry_short (h : dist b c = s) : dist a b < t :=
  (F.dry_trapezoid G).dry_apex (F.dry_chords G).symm F.L.cap_bc F.ua
    G.strong_ratio G.t_floor.le h

end FullClaim
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : DryRay X D s t)
include F G

lemma dry_mid : dist u v ≠ s := by
  intro huv
  have H := F.dry_bare G
  have hzv : dist z v ≤ t := by
    apply G.cap_t F.L.xz F.xc
    refine (G.rest_limit F.L.hz F.xc).lt_of_ne fun h' => ?_
    have k : ({a,b,v} : Finset Pt) ⊆ shell (active X D) z s :=
      insert_subset (mem_shell.mpr ⟨F.L.vb,F.L.zb⟩) (insert_subset (mem_shell.mpr ⟨F.L.vc,F.L.zc⟩)
        (singleton_subset_iff.mpr (mem_shell.mpr ⟨F.V.right,h'⟩)))
    have kk := (card_le_card k).trans (G.rest_two F.L.hz)
    simp [F.L.ne,F.V.ne,H.vb_ne.symm] at kk
  have h₁ := along_eq u a v
  have h₂ := along_eq u b v
  have h₃ := along_eq u a c
  have h₄ := along_eq u b c
  have h₅ := along_eq u z v
  have h₆ := along_eq u z c
  rw [huv,F.uc,F.L.ab] at h₁
  rw [huv,F.L.ac,dist_comm b v,F.swap.dry_uc G] at h₂
  rw [F.dry_uc G,F.L.ab] at h₃
  rw [F.dry_uc G,F.L.ac] at h₄
  rw [huv] at h₅
  rw [F.dry_uc G,F.dry_zc G] at h₆
  have hl : along u a v + along u b v < along u a c + along u b c := by
    linarith only [h₁,h₂,h₃,h₄,sq_cap H.bc_le,sq_cap (H.flip.ab_t.trans G.lt.le),
      (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap]
  have hm : along u z c ≤ along u z v := by linarith only [h₅,h₆,sq_cap hzv]
  linarith only [F.L.proj_both v,F.L.proj_both c,mul_le_mul_of_nonneg_left hm F.L.proj_pos.le,
    mul_lt_mul_of_pos_left hl (sq_pos_of_pos (dist_pos.mpr F.L.az))]

end FullClaim
end

section
namespace DryRay
variable (G : DryRay X D s t)
include G

lemma one_claim : (claims X D s t).card ≤ 1 := by
  rcases (claims X D s t).eq_empty_or_nonempty with h|h
  · simp [h]
  have := G.claim_small h
  have := G.hub_edges
  have := G.bare_isolated
  have := G.connected
  have := G.hubs_eq_three
  omega

lemma some_clash : (clashes X X D s t).Nonempty := by
  have := G.one_claim
  have := G.loss_limit
  exact card_pos.mp (by omega)

end DryRay

namespace BareThree
variable (F : BareThree X D s t a u v b c)
include F

lemma hit_end (h : (u,b) ∈ clashes X A D s t) :
    ∃ z y w, Way X D s t u b a z y ∧ FanSeat X D s t u b w ∧ y ∈ A := by
  obtain ⟨p,z,y,w,H,W,hy⟩ := clash_witness h
  obtain rfl := (F.L.cases H.ends.hc).resolve_right H.ne.symm
  exact ⟨z,y,w,H,W,hy⟩

lemma clash_t (h : (u,b) ∈ clashes X X D s t) (hn : dist u v ≠ s) :
    dist b c = s ∧ dist a c = t := by
  obtain ⟨z,y,w,H,W,_⟩ := F.hit_end h
  obtain ⟨e,J⟩ := F.skip
  have G : DryRay X D s t := ⟨F.toHighThird⟩
  have k : y ≠ v := by rintro rfl;exact hn H.ay
  obtain rfl : w = c := by
    rcases H.dry_places G W J with h|h|h
    · exact (k h.1).elim
    · exact (k h.1).elim
    exact h.1
  exact ⟨W.az,(dist_comm _ _).trans (H.dry_other_t G W)⟩

end BareThree

lemma DryRay.no_claim (G : DryRay X D s t) : claims X D s t = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
  have H := F.dry_bare G
  obtain ⟨o,ho⟩ := G.some_clash
  have k := clashes_sub ho
  rw [H.ends,mem_insert,mem_singleton] at k
  rcases k with rfl|rfl
  · obtain ⟨h₁,h₂⟩ := H.clash_t ho (F.dry_mid G)
    exact (F.dry_short G h₁).ne ((F.dry_chords G).symm.trans h₂)
  obtain ⟨h₁,h₂⟩ := H.flip.clash_t ho (F.swap.dry_mid G)
  exact (F.dry_short G ((dist_comm _ _).trans h₁)).ne h₂

lemma DryRay.full_cost (G : DryRay X D s t) :
    clashes X (outer X D s) D s t = terminalDirs X D := by
  refine eq_of_subset_of_card_le clashes_sub ?_
  have h := G.budget (by norm_num : (1:ℝ)^2=1)
  rw [G.no_claim,card_empty] at h
  have := G.many
  have := G.many_t
  have := G.terminal_count
  have := G.connected
  have := G.bare_isolated
  have := card_le_card (clashes_sub (X:=X) (A:=X) (D:=D) (s:=s) (t:=t))
  omega
end

section
set_option maxHeartbeats 1000000 in
lemma DryRay.exact_sum (G : DryRay X D s t) (he : e^2=1) :
    4*components X D + 2*(shortJumps (outer X D s) e t).card ≤
      ∑ z ∈ lastLayer X D s, dryBandTotal X D s t e z := by
  have h (z : Pt) (_ : z ∈ lastLayer X D s) :
      demand X D s t z + rebates X D s t z ≤ 4+dryBandTotal X D s t e z+dryCarry X D s t e z := by
    unfold dryCarry;omega
  have k := sum_le_sum h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.dryCarry_total he
  have := G.seat_and_arm he
  have h := G.echo_total
  have := G.terminal_count
  have := G.hub_edges
  have := G.hub_bound
  have h' := last_card X D s
  rw [outer_card] at h'
  unfold extrasD at h
  have := clash_bound X X D s t
  have := clash_bound X (outer X D s) D s t
  have := card_le_card (clashes_sub (X:=X) (A:=X) (D:=D) (s:=s) (t:=t))
  have := card_le_card (clashes_sub (X:=X) (A:=outer X D s) (D:=D) (s:=s) (t:=t))
  have := G.many
  have := G.many_t
  have := G.connected
  have := G.bare_isolated
  have := card_eq_zero.mpr G.no_claim
  unfold dryTotalCarry at *
  omega
lemma DryRay.at_jump (T : DryRay X D s t) (L : Jump (outer X D s) e a b p q) :
    2 ≤ ∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e a b z := by
  by_contra! hlow
  have he := L.edge.sign
  have his := T.exact_sum he
  let C := outer X D s
  unfold dryBandTotal at his
  rw [sum_comm] at his
  have h : ∀ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e m.1 m.2 z) ≤
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) := by
    intro m hm
    obtain ⟨_,_,p,q,J⟩ := mem_jumps.mp hm
    refine (dryJumpWeight_bound J).trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (flagN_mono fun h => ⟨p,q,J,h⟩)) (flagN_mono fun h => ⟨p,q,J,?_⟩))
    exact (dist_comm _ _).trans_lt h
  have k := sum_lt_sum h (show ∃ m ∈ allJumps X D s e,
      (∑ z ∈ lastLayer X D s, dryJumpWeight X D s t e m.1 m.2 z) <
        flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist p m.2 < t) +
          flagN (∃ p q, Jump C e m.1 m.2 p q ∧ dist m.1 q < t) from by
    refine ⟨(a,b),mem_jumps.mpr ⟨L.edge.left,L.edge.right,p,q,L⟩,?_⟩
    simp only [flagN_of (T.pin_of L.edge.left),flagN_of (T.pin_of L.edge.right)]
    omega)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,(T.jump_sides he).1,(T.jump_sides he).2,
    flags_card,flags_card] at k
  change _ < 2*components X D + 2*components X D + (backJumps C e t).card +
    (shortJumps C e t).card at k
  have := back_le C e t
  change 4*components X D + 2*(shortJumps C e t).card ≤ _ at his
  omega
end

section
structure DryCenter (X : Finset Pt) (D s t e : ℝ) (z a b p x : Pt) : Prop
    extends DryBand X D s t e z a b where
  key : Base (active X D) p a
  hx : x ∈ X
  hzx : dist z x = t
  axis : WideRay e z x a b
  ax_le : dist a x ≤ s
  px : dist p x = s
  pb : dist p b = s

namespace DryBand
variable (F : DryBand X D s t e z a b)
include F

lemma center_or (J : Jump (outer X D s) e a b p q) :
    (dist p b < s ∧ ¬HasSlot X D s a b) ∨ ∃ x, DryCenter X D s t e z a b p x := by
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

end DryBand

namespace DryCenter
variable (F : DryCenter X D s t e z a b p x)
include F

lemma xp : p ∈ X := active_sub F.key.left

lemma pa : dist p a = D := F.base_pin F.key

lemma neq : x ≠ b := F.axis.span.bc

end DryCenter
namespace DryCenter
variable (F : DryCenter X D s t e z a b p x)
include F

lemma tip : p ∈ tipsD X D :=
  F.side_isolated F.axis F.hx F.hzx F.ax_le F.key F.pb.le F.px.le F.solo

lemma skew (h : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) : dist x b = D := by
  by_contra hn
  have hm := F.close_acute F.hzx.ge F.zb.ge (F.cap _ F.hx _ F.xb hn)
  exact (F.ratio F.hx F.hzx ⟨F.axis.sign,F.axis.left,F.axis.right,F.axis.span,hm⟩ F.key
    F.pb.le F.px.le).not_ge h

end DryCenter
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace BareThree
variable (F : BareThree X D s t a u v b c)
include F

lemma gate : dist u v = s ∧ (dist b c = s ∨ HasSlot X D s b v) := by
  have G : DryRay X D s t := ⟨F.toHighThird⟩
  obtain ⟨e,J⟩ := F.skip
  obtain ⟨z,y,w,H,W,hy⟩ := F.hit_end (G.full_cost.symm ▸ F.left_dir :
    (u,b) ∈ clashes X (outer X D s) D s t)
  obtain ⟨_,h,k⟩ := H.dry_out G W J hy
  refine ⟨h,?_⟩
  rcases k with rfl|hk
  · exact Or.inl W.az
  exact Or.inr ⟨w,hk⟩

lemma force (J : Jump (outer X D s) e u c b v) :
    ∃ z w x, DryCenter X D s t e z u c b x ∧ OpenMark X D s t e w u c := by
  have G : DryRay X D s t := ⟨F.toHighThird⟩
  have h := G.at_jump J
  have huv := F.gate.1
  have hvu := (dist_comm _ _).trans huv
  have h₁ := (dryThirdSum_cases X D s t e u c).resolve_right (by
    rintro ⟨z,H,_⟩
    exact H.clean J.finish.right hvu.ge (F.gap.le.trans_eq F.R.uc.symm))
  have h₂ := (dryBandSum_cases X D s t (-e) c u).resolve_right (by
    rintro ⟨z,H,_⟩
    obtain ⟨x,K⟩ := (H.center_or J.rev).resolve_left (fun k => k.1.ne hvu)
    exact (mem_sdiff.mp K.tip).2 F.R.vu)
  simp only [dryJumpWeight,sum_add_distrib] at h
  rw [← dryBandSum,← dryBandSum,h₁,h₂] at h
  have h₃ (w : Pt) (E : OpenMark X D s t e w u c) : nodes X D s t w ≤ 1 := by
    have L : DrySlot X D s t e w u c b v := ⟨G,E.1,E.2.1,J⟩
    exact (min_le_right _ _).trans (L.rev.leaf hvu)
  rcases dryBandSum_cases X D s t e u c with k|⟨z,H,k⟩
  · rcases openSum_cases X D s t e u c with l|⟨w,E,l⟩
    · omega
    have := h₃ w E
    omega
  obtain ⟨x,K⟩ := (H.center_or J).resolve_left (by
    rintro ⟨hm,hn⟩
    rcases F.flip.gate.2 with hk|hk
    · exact hm.ne ((dist_comm _ _).trans hk)
    exact hn (slot_flip.mp hk))
  rcases openSum_cases X D s t e u c with l|⟨w,E,l⟩
  · have := H.thin J (F.lt.le.trans_eq K.pb.symm)
    omega
  exact ⟨z,w,x,K,E⟩

lemma red : dist b c = s ∧ dist v b = s := by
  obtain ⟨e,J⟩ := F.skip
  obtain ⟨z,w,x,K,E⟩ := F.force J
  obtain ⟨y,hy,hwy⟩ := tDegree_pos.mp E.2.2
  have L : DrySlot X D s t e w u c b v := ⟨K.toDryRay,E.1,E.2.1,J⟩
  have ht := L.squeeze K.pb ((dist_comm _ _).trans F.gate.1) hy hwy
  obtain rfl := tipsD_unique F.flip.hb K.hx F.R.xu ((dist_comm _ _).trans (K.skew ht))
    ((dist_comm _ _).trans F.R.uc)
  exact ⟨K.pb,(dist_comm _ _).trans K.px⟩

lemma impossible : False :=
  F.no_full F.gate.1 F.red.1 F.red.2 F.flip.red.2

end BareThree

lemma HighThird.impossible (G : HighThird X D s t) : False := by
  obtain ⟨_,_,_,_,_,F⟩ := G.bare_path
  exact F.impossible
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section

theorem first_high (hX : 5 ≤ X.card)
    (hD : D ∈ distSet X) (hmax : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (hs : s ∈ distSet X) (hgap : s < D)
    (hsecond : ∀ x ∈ X, ∀ y ∈ X, dist x y ≠ D → dist x y ≤ s)
    (ht : t ∈ distSet X) (hlt : t < s) (hhigh : 2*s-D ≤ t) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨E,B⟩ := bad_of_failure hX h
  obtain ⟨p,hp,q,hq,_,he⟩ := (mem_distSet_iff _ _).mp B.mem
  obtain rfl : D = E := (B.le hD).antisymm (he.symm.trans_le (hmax _ hp _ hq))
  have T : Top X D s := ⟨B,hs,hgap,hsecond⟩
  obtain ⟨r,H⟩ := T.third_top
  exact HighThird.impossible ⟨H,hhigh.trans (H.largest _ (mem_smaller.mpr
    ⟨hlt.ne,(hlt.trans hgap).ne,ht⟩))⟩

lemma Bad.low_third (B : Bad X D) : ∃ s t, LowThird X D s t := by
  obtain ⟨s,T⟩ := B.top
  obtain ⟨t,H⟩ := T.third_top
  exact ⟨s,t,H,lt_of_not_ge fun h => HighThird.impossible ⟨H,h⟩⟩

theorem first_of_no_low (h : ∀ X D s t, ¬LowThird X D s t) :
    ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ X.card →
      2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  apply first_of_no_bad
  intro X D B
  obtain ⟨s,t,G⟩ := B.low_third
  exact h X D s t G
end
end

end
end Erdos132.First
