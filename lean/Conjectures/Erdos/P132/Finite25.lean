import Mathlib
import Conjectures.Erdos.P132.Finite24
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
lemma quad_weight (p q a y : Pt) :
    0 ≤ dist p q^2+dist p a^2+dist y q^2+dist y a^2-dist p y^2-dist q a^2 := by
  simp only [dist_sq_pt]
  linarith only [sq_nonneg (p 0+y 0-q 0-a 0),sq_nonneg (p 1+y 1-q 1-a 1)]

lemma quint_weight (p q a x y : Pt) :
    0 ≤ 56*dist p q^2+35*dist p a^2-40*dist q a^2
      +24*dist x q^2+24*dist y q^2+15*dist x a^2+15*dist y a^2
      -21*dist p x^2-21*dist p y^2-9*dist x y^2 := by
  simp only [dist_sq_pt]
  linarith only [sq_nonneg (7*p 0+3*x 0+3*y 0-8*q 0-5*a 0),
    sq_nonneg (7*p 1+3*x 1+3*y 1-8*q 1-5*a 1)]

namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma far (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : 0.14*D < dist x y := by
  obtain ⟨l,M⟩ := F.minimal
  refine lt_of_lt_of_le ?_ (M.le hx hy hxy)
  by_contra! h
  have hd := F.pos
  have ht : t ≤ 0.66*D := le_of_sq_le_sq (by linarith only [F.scale_t.2,sq_nonneg D])
    (by positivity)
  have he : Real.sqrt 3 < 1.733 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hw := mul_le_mul (mul_le_mul he.le ht F.tpos.le (by norm_num)) h M.pos.le (by positivity)
  linarith only [F.weak_min M,hw,(sq_le_sq₀ M.pos.le (by positivity)).mpr h,
    F.scale_s.1,F.scale_t.2,sq_pos_of_pos hd]

lemma other_short (hy : y ∈ rim X D s \ corners X D s) (hp : p ∈ active X D)
    (hpy : dist p y = s) (hq : q ∈ active X D) (hne : p ≠ q) : dist y q ≤ t := by
  obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
  by_contra! h
  have he := F.next (rim_subset hy) (active_sub hq) (F.rest_limit (rim_sub hy) (active_sub hq)) h
  apply hny
  apply mem_heavy.mpr
  refine ⟨hy,?_⟩
  have hp' : p ∈ centers X D s := mem_linked.mpr ⟨hp,y,hy,hpy⟩
  have hq' : q ∈ centers X D s := mem_linked.mpr ⟨hq,y,hy,(dist_comm _ _).trans he⟩
  have hs : ({p,q} : Finset Pt) ⊆ shell (centers X D s) y s :=
    insert_subset (mem_shell.mpr ⟨hp',(dist_comm _ _).trans hpy⟩)
      (singleton_subset_iff.mpr (mem_shell.mpr ⟨hq',he⟩))
  simpa [hne] using card_le_card hs

lemma two_near (hy : y ∈ rim X D s \ corners X D s)
    (hp : p ∈ active X D) (hq : q ∈ active X D) (hi : i ∈ active X D)
    (hpy : dist p y = s) (hpq : dist p q = dist a b) (hpi : dist p i = dist a b)
    (hqi : dist q i = s) : False := by
  have ho := F.scale_l.pos F.pos (by norm_num)
  have h₁ := F.other_short hy hp hpy hq (ne_of_length hpq ho)
  have h₂ := F.other_short hy hp hpy hi (ne_of_length hpi ho)
  have hm := quad_weight p q i y
  rw [hpq,hpi,hpy,hqi] at hm
  linarith only [hm,sq_cap h₁,sq_cap h₂,F.scale_t.2,F.scale_l.2,F.scale_s.1,sq_pos_of_pos F.pos]

end PathFour
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma far_one (hp : p ∈ active X D) (hq : q ∈ active X D) (hi : i ∈ active X D)
    (hpq : dist p q = dist a b) (hpi : dist p i = s) (hqi : dist q i = D) :
    (shell (rim X D s \ corners X D s) p s).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hpx⟩ := mem_shell.mp hx
  obtain ⟨hy,hpy⟩ := mem_shell.mp hy
  by_contra hn
  have h₁ := ne_of_length hpq (F.scale_l.pos F.pos (by norm_num))
  have h₂ := ne_of_length hpi F.positive
  have hm := quint_weight p q i x y
  rw [hpq,hpi,hqi,hpx,hpy] at hm
  have hd := F.pos
  have hk := F.far (rim_subset (mem_sdiff.mp hx).1) (rim_subset (mem_sdiff.mp hy).1) hn
  linarith only [hm,F.scale_l.2,F.scale_s.1,F.scale_t.2,
    sq_cap (F.other_short hx hp hpx hq h₁),sq_cap (F.other_short hx hp hpx hi h₂),
    sq_cap (F.other_short hy hp hpy hq h₁),sq_cap (F.other_short hy hp hpy hi h₂),
    (sq_lt_sq₀ (by positivity) dist_nonneg).mpr hk,sq_pos_of_pos hd]

lemma few : (rim X D s \ corners X D s).card ≤ 2 := by
  let A := rim X D s \ corners X D s
  have h : A ⊆ shell A u s ∪ shell A c s := by
    intro y hy
    obtain ⟨p,hp,hpy⟩ := F.dry_path.contact (mem_sdiff.mp hy).1
    have h := F.pins (centers_sub hp)
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (F.two_near hy F.L.vc F.L.vb F.right.V.right hpy (dist_comm _ _) F.bd_eq F.ad_s).elim
    · exact mem_union_left _ (mem_shell.mpr ⟨hy,hpy⟩)
    · exact (F.two_near hy F.L.vb F.L.vc F.R.vc hpy rfl F.ac_eq F.bc_eq).elim
    · exact (F.two_near hy F.R.va F.L.va F.right.V.right hpy
        ((dist_comm _ _).trans F.uv_eq) F.vd_eq F.ud_eq).elim
    · exact mem_union_right _ (mem_shell.mpr ⟨hy,hpy⟩)
    exact (F.two_near hy F.right.V.right F.L.vc F.R.va hpy
      ((dist_comm _ _).trans F.bd_eq) ((dist_comm _ _).trans F.vd_eq)
      ((dist_comm _ _).trans F.vb_s)).elim
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (F.far_one F.L.va F.R.va F.R.vc F.uv_eq F.uc_s F.R.ac)
      (F.far_one F.R.vc F.L.vb F.L.va ((dist_comm _ _).trans F.ac_eq)
        ((dist_comm _ _).trans F.uc_s) F.ua)))

theorem impossible : False := by
  have := F.no_inner_budget F.dry_path
  have := F.vv_limit (show (1:ℝ)^2=1 by norm_num)
  have := F.open_count (show (1:ℝ)^2=1 by norm_num)
  have := F.hub_edges
  have := F.connected
  have := F.count
  have := F.six
  have := F.isolated_lt F.has_hub
  have := F.corner_count
  have := card_le_card (show centers X D s ⊆ active X D from centers_sub)
  have := card_sdiff_add_card_eq_card (show corners X D s ⊆ rim X D s from corner_sub)
  have := F.few
  have := F.nineteen
  omega

end PathFour

theorem HighThird.not_four (G : HighThird X D s t) : (hubs X D).card ≠ 4 := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,F⟩ := G.path_four h
  exact F.impossible
end

section
structure FiveRun (X : Finset Pt) (D s t : ℝ) : Prop extends LocalRay X D s t where
  hh : (hubs X D).card = 5

structure PathFive (X : Finset Pt) (D s t : ℝ) (a b c d p q u : Pt) : Prop
    extends FiveRun X D s t where
  spine_eq : spine X D = {a,b,c,d,p,q,u}
  ha : a ∈ spine X D
  hb : b ∈ spine X D
  hc : c ∈ spine X D
  hd : d ∈ spine X D
  hp : p ∈ spine X D
  hq : q ∈ spine X D
  hu : u ∈ spine X D
  eab : dist a b = D
  ebc : dist b c = D
  ecd : dist c d = D
  edp : dist d p = D
  epq : dist p q = D
  equ : dist q u = D
  nab : a ≠ b
  nac : a ≠ c
  nad : a ≠ d
  nap : a ≠ p
  naq : a ≠ q
  nau : a ≠ u
  nbc : b ≠ c
  nbd : b ≠ d
  nbp : b ≠ p
  nbq : b ≠ q
  nbu : b ≠ u
  ncd : c ≠ d
  ncp : c ≠ p
  ncq : c ≠ q
  ncu : c ≠ u
  ndp : d ≠ p
  ndq : d ≠ q
  ndu : d ≠ u
  npq : p ≠ q
  npu : p ≠ u
  nqu : q ≠ u

namespace FiveRun
variable (G : FiveRun X D s t)
include G

lemma seven : (spine X D).card = 7 := by rw [G.spine_size,G.hh,G.connected]

lemma no_pair : isolatedD X D = 0 := by
  have := G.isolated_lt G.has_hub
  have := G.connected
  omega

lemma short_end : ShortFan X D t := G.short_fans (by rw [G.seven];decide)

lemma path : ∃ a b c d p q u, PathFive X D s t a b c d p q u := by
  obtain ⟨a,ha,h⟩ := G.toBad.forest _ spine_X (card_pos.mp (by rw [G.seven];decide))
  have S : Strand (spine X D) D a := ⟨G.toBad.forest.subset spine_X,G.pos,
    by rw [G.spine_edges,G.seven,G.hh,G.connected],fun _ hx => G.spine_two (spine_X hx),ha,h⟩
  obtain ⟨b,c,d,p,q,u,H,ha,hb,hc,hd,hp,hq,hu,eab,ebc,ecd,edp,epq,equ,nab,nac,nad,nap,naq,nau,nbc,nbd,nbp,nbq,nbu,ncd,ncp,ncq,ncu,ndp,ndq,ndu,npq,npu,nqu⟩ := S.seven G.seven
  exact ⟨a,b,c,d,p,q,u,G,H,ha,hb,hc,hd,hp,hq,hu,eab,ebc,ecd,edp,epq,equ,nab,nac,nad,nap,naq,nau,nbc,nbd,nbp,nbq,nbu,ncd,ncp,ncq,ncu,ndp,ndq,ndu,npq,npu,nqu⟩

lemma ends (ha : a ∈ spine X D) (hb : b ∈ spine X D) (hc : c ∈ spine X D)
    (hn : b ≠ c) (hab : dist a b = D) (hac : dist a c = D) : FanEnds X D s a b c := by
  have he := G.spine_neighbors (spine_X ha)
  exact ⟨G.toTop,hub_of (spine_X ha) (spine_X hb) (spine_X hc) hn hab hac,
    he ▸ mem_shell.mpr ⟨hb,hab⟩,he ▸ mem_shell.mpr ⟨hc,hac⟩,hn⟩

end FiveRun

namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F

lemma rev : PathFive X D s t u q p d c b a := by
  refine ⟨F.toFiveRun,?_,F.hu,F.hq,F.hp,F.hd,F.hc,F.hb,F.ha,
    ((dist_comm _ _).trans F.equ),
    ((dist_comm _ _).trans F.epq),
    ((dist_comm _ _).trans F.edp),
    ((dist_comm _ _).trans F.ecd),
    ((dist_comm _ _).trans F.ebc),
    ((dist_comm _ _).trans F.eab),
    F.nqu.symm,F.npu.symm,F.ndu.symm,F.ncu.symm,F.nbu.symm,F.nau.symm,F.npq.symm,F.ndq.symm,F.ncq.symm,F.nbq.symm,F.naq.symm,F.ndp.symm,F.ncp.symm,F.nbp.symm,F.nap.symm,F.ncd.symm,F.nbd.symm,F.nad.symm,F.nbc.symm,F.nac.symm,F.nab.symm⟩
  rw [F.spine_eq]
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

lemma F0 : FanEnds X D s b a c :=
  F.toFiveRun.ends F.hb F.ha F.hc F.nac ((dist_comm _ _).trans F.eab) F.ebc

lemma F1 : FanEnds X D s c b d :=
  F.toFiveRun.ends F.hc F.hb F.hd F.nbd ((dist_comm _ _).trans F.ebc) F.ecd

lemma F2 : FanEnds X D s d c p :=
  F.toFiveRun.ends F.hd F.hc F.hp F.ncp ((dist_comm _ _).trans F.ecd) F.edp

lemma F3 : FanEnds X D s p d q :=
  F.toFiveRun.ends F.hp F.hd F.hq F.ndq ((dist_comm _ _).trans F.edp) F.epq

lemma F4 : FanEnds X D s q p u :=
  F.toFiveRun.ends F.hq F.hp F.hu F.npu ((dist_comm _ _).trans F.epq) F.equ

end PathFive
end

section
namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F

lemma xa : a ∈ X := spine_X F.ha
lemma va : a ∈ active X D := spine_sub F.ha
lemma xb : b ∈ X := spine_X F.hb
lemma vb : b ∈ active X D := spine_sub F.hb
lemma xc : c ∈ X := spine_X F.hc
lemma vc : c ∈ active X D := spine_sub F.hc
lemma xd : d ∈ X := spine_X F.hd
lemma vd : d ∈ active X D := spine_sub F.hd
lemma xp : p ∈ X := spine_X F.hp
lemma vp : p ∈ active X D := spine_sub F.hp
lemma xq : q ∈ X := spine_X F.hq
lemma vq : q ∈ active X D := spine_sub F.hq
lemma xu : u ∈ X := spine_X F.hu
lemma vu : u ∈ active X D := spine_sub F.hu

lemma hubs_set : hubs X D = {b,c,d,p,q} := by
  refine (eq_of_subset_of_card_le (insert_subset F.F0.vu (insert_subset F.F1.vu
    (insert_subset F.F2.vu (insert_subset F.F3.vu (singleton_subset_iff.mpr F.F4.vu))))) ?_).symm
  simp [F.hh,F.nbc,F.nbd,F.nbp,F.nbq,F.ncd,F.ncp,F.ncq,F.ndp,F.ndq,F.npq]

lemma tip : a ∈ tipsD X D := mem_sdiff.mpr ⟨F.va,by
  simp [F.hubs_set,F.nab,F.nac,F.nad,F.nap,F.naq]⟩

lemma left_dir : (b,a) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨F.F0.vu,F.F0.ha⟩,F.tip⟩

lemma directions : terminalDirs X D = {(b,a),(q,u)} := by
  have := F.terminal_count
  have := F.connected
  refine (eq_of_subset_of_card_le (insert_subset F.left_dir
    (singleton_subset_iff.mpr F.rev.left_dir)) ?_).symm
  rw [card_pair (by simp [F.nbq])]
  omega

lemma ae_cap : dist a u ≤ s := F.cap _ F.xa _ F.xu
  (fun h => F.nbu (tipsD_unique F.tip F.xb F.xu F.eab h))

lemma ad_cap : dist a d ≤ s := F.cap _ F.xa _ F.xd
  (fun h => F.nbd (tipsD_unique F.tip F.xb F.xd F.eab h))

lemma aq_cap : dist a q ≤ s := F.cap _ F.xa _ F.xq
  (fun h => F.nbq (tipsD_unique F.tip F.xb F.xq F.eab h))

lemma bq_cap : dist b q ≤ s := F.cap _ F.xb _ F.xq (fun h => by
  have hv := F.F0.cases (F.hub_visible F.F4.vu h)
  exact hv.elim F.naq.symm F.ncq.symm)

lemma first_three (hs : s ≤ 0.835*D) :
    1.164 ≤ fanAngle (active X D) b + fanAngle (active X D) c + fanAngle (active X D) d := by
  have hc : 0.835 < cos 0.582 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.582) (by norm_num)]
  have hk {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : D^2-s^2 ≤ D^2*deficit β α) :
      0.582 ≤ β/2+α := by
    by_contra! hn
    have h₀ := cos_le_cos_of_nonneg_of_le_pi (by linarith only [hα,hβ])
      (by linarith only [pi_gt_three]) hn.le
    have he : s < D*cos (β/2+α) := by
      linarith only [hs,mul_lt_mul_of_pos_left (hc.trans_le h₀) F.pos]
    linarith only [h,mul_le_mul_of_nonneg_left (deficit_peak (α:=α) (β:=β)) (sq_nonneg D),
      congrArg (fun r => D^2*r) (sin_sq_add_cos_sq (β/2+α)),
      (sq_lt_sq₀ F.positive.le (F.positive.le.trans he.le)).mpr he]
  linarith only [hk F.F0.angles.1 F.F1.angles.1 (F.F1.pair_deficit F.F0.rev),
    hk F.F2.angles.1 F.F1.angles.1 (F.F1.rev.pair_deficit F.F2)]

lemma above : 0.835*D < s := by
  by_contra! hs
  have h₀ : 0.835 < cos 0.582 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.582) (by norm_num)]
  have h₁ := F.span_floor (by norm_num : (0:ℝ) ≤ 0.582) (by linarith only [pi_gt_three])
    (by linarith only [hs,mul_lt_mul_of_pos_left h₀ F.pos])
  rw [F.connected,Nat.cast_one,F.hubs_set,sum_insert (by simp [F.nbc,F.nbd,F.nbp,F.nbq]),
    sum_insert (by simp [F.ncd,F.ncp,F.ncq]),sum_insert (by simp [F.ndp,F.ndq]),
    sum_insert (by simp [F.npq]),sum_singleton] at h₁
  have h₂ : 0.9175 < cos 0.408 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.408) (by norm_num)]
  have h₃ : 0.408 ≤ (fanAngle (active X D) p+fanAngle (active X D) q)/2 := by
    by_contra! hn
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith only [F.F3.angles.1,F.F4.angles.1])
      (by linarith only [pi_gt_three]) hn.le
    linarith only [F.F3.rev.pair_ratio F.F4,mul_lt_mul_of_pos_left (h₂.trans_le hc) F.pos,hs]
  unfold widthD at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ F.pos.le,
    mul_le_mul_of_nonneg_left (F.first_three hs) F.pos.le,
    mul_lt_mul_of_pos_right pi_lt_d20 F.pos,F.pos]

end PathFive

lemma FiveRun.lower (G : FiveRun X D s t) : 0.835*D < s := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := G.path
  exact F.above
end

section
namespace FiveRun
variable (G : FiveRun X D s t)
include G

lemma no_tip_apex (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ tipsD X D)
    (hab : dist a b = D) (hac : s ≤ dist a c) (hbc : s ≤ dist b c) : False := by
  have hc₀ := (mem_sdiff.mp hc).2
  have hc := tipsD_sub hc
  have hn := ne_of_length hab G.pos
  have na := dist_pos.mp (G.positive.trans_le hac)
  have nb := dist_pos.mp (G.positive.trans_le hbc)
  obtain ⟨e,he,h⟩ := dir_of_ne (G.held.general ha hb hc hn na nb)
  have h : Spin e a b c := h
  let S := shell (spine X D) a D ∪ shell (spine X D) b D
  have sub : spine X D ⊆ insert c (S ∪ shell (spine X D) c D) := by
    intro x hx
    by_contra hh
    have hx' := spine_sub hx
    simp only [S,mem_insert,mem_union,mem_shell,hx,true_and,not_or] at hh
    obtain ⟨hxc,⟨hax,hbx⟩,hcx⟩ := hh
    have na : a ≠ x := by rintro rfl;exact hbx ((dist_comm _ _).trans hab)
    have nb : b ≠ x := by rintro rfl;exact hax hab
    have h₁ := G.short_sector ha hb hc hx' he h na nb
      (hac.trans_eq (dist_comm _ _)) (hbc.trans_eq (dist_comm _ _)) hcx
    have h₂ := G.short_sector hb hc ha hx' he h.rot nb (Ne.symm hxc)
      (G.gap.le.trans_eq hab.symm) hac hax
    have h₃ := G.short_sector hc ha hb hx' he h.rot.rot (Ne.symm hxc) na hbc
      (G.gap.le.trans_eq (hab.symm.trans (dist_comm _ _))) hbx
    exact h₂.skew (G.held.mid_spin ha hb hx' hc h₁ h₃.rot)
  have h₀ := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))))
  rw [G.spine_degree ha,G.spine_degree hb,G.spine_degree hc,if_neg hc₀,G.seven] at h₀
  split at h₀ <;> split at h₀ <;> omega

lemma two_centers_cover (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = D) :
    dist a x = D ∨ dist a y = D ∨ dist b x = D ∨ dist b y = D := by
  have h₁ := (G.rest_limit hz hx).trans_lt G.gap
  have h₂ := (G.rest_limit hz hy).trans_lt G.gap
  exact ((G.cover (rest_sub hz) ha hb hza hzb h hx hy hxy).resolve_left h₁.ne).resolve_left h₂.ne

lemma supports_pin (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b) :
    b ∈ active X D := by
  by_contra hn
  have hr := mem_rest.mpr ⟨hb,hn⟩
  have H : VertexCoverD (spine X D) D (shell (spine X D) a D) := by
    intro x y hx hy hxy
    have k := G.two_centers_cover hz ha hb hza hzb h (spine_X hx) (spine_X hy) hxy
    simp only [mem_shell,hx,hy,true_and]
    have h₁ := ((G.rest_limit hr (spine_X hx)).trans_lt G.gap).ne
    have h₂ := ((G.rest_limit hr (spine_X hy)).trans_lt G.gap).ne
    tauto
  have := G.cover_price shell_sub H
  have := G.spine_two ha
  have := G.hh
  omega

lemma sector_pair
    (L : Step (active X D) e a b) (hx : x ∈ active X D) (hy : y ∈ active X D)
    (hax : dist a x = s) (hxy : dist x y = D) (hby : dist b y = D) (_hb : b ≠ x) :
    ∃ c ∈ active X D, c ≠ y ∧ dist x c = D := by
  have h₀ := G.pin_base (active_sub L.right) (active_sub hy) hby
  have hay : dist a y < D := lt_of_le_of_ne (G.bound _ (active_sub L.left) _ (active_sub hy))
    (fun k => G.lt.not_ge (hax.symm.trans_le (G.short_end (active_sub hy)
      (active_sub L.left) (active_sub hx) ((dist_comm _ _).trans k) ((dist_comm _ _).trans hxy))))
  have h₁ : Spin e a b y := L.side hy (by rintro rfl;exact G.gap.ne (hax.symm.trans ((dist_comm _ _).trans hxy))) h₀.ne
  have h₂ := (G.held.spin_or L.sign L.left hx hy (ne_of_length hax G.positive)
    h₁.ac (ne_of_length hxy G.pos)).resolve_right (fun h => hay.not_ge
      ((G.sector_long hy hx L.left L.right h.rot h₁.rot.rot
        (G.gap.le.trans_eq (hxy.symm.trans (dist_comm _ _)))
        (G.gap.le.trans_eq (hby.symm.trans (dist_comm _ _)))).symm.trans_le (dist_comm _ _).le))
  obtain ⟨c,hc,h₃,hca⟩ := G.room_six (by have := G.hh;have := G.connected;omega) h₀.flip L.sign a
  have h₄ := G.held.mid_spin L.right hy hc L.left h₃.rot.rot
    (L.side hc hca.symm h₃.bc.symm).rot
  have h₅ := G.held.mid_spin L.left hx hy hc h₂ h₄.rot.rot
  have h₆ := (G.held.spin L.left hx hy hc h₂ h₄.rot.rot).rot
  exact ⟨c,hc,h₃.ab.symm,G.sector_long hx hy hc L.left h₅ h₆
    (G.gap.le.trans_eq hxy.symm) (hax.ge.trans_eq (dist_comm _ _))⟩

lemma sector_ban (L : Step (active X D) e a b) (hz : z ∈ rest X D)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (hx : x ∈ active X D) (hb : b ≠ x) (hbx : dist b x ≠ D) (hax : dist a x = s) : False := by
  have hx' := active_sub hx
  have ha' := active_sub L.left
  have hb' := active_sub L.right
  have k (u : Pt) (hu : u ∈ X) (hxu : dist x u = D) : dist b u = D := by
    have h₀ : dist a u ≠ D := fun k => G.lt.not_ge (hax.symm.trans_le
      (G.short_end hu ha' hx' ((dist_comm _ _).trans k) ((dist_comm _ _).trans hxu)))
    exact (((G.two_centers_cover hz ha' hb' hza hzb h hx' hu hxu).resolve_left
      (hax.trans_ne G.gap.ne)).resolve_left h₀).resolve_left hbx
  obtain ⟨y,hy,hxy⟩ := active_support hx
  have hby := k _ (active_sub hy) hxy
  obtain ⟨c,hc,hn,hxc⟩ := G.sector_pair L hx hy hax hxy hby hb
  exact G.no_four hb' hx' (active_sub hc) (active_sub hy) hb hn
    (k _ (active_sub hc) hxc) hby hxc hxy

end FiveRun
end

section
namespace FiveRun
variable (G : FiveRun X D s t)
include G

lemma open_short (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s)
    (J : Jump (active X D) e a b p q) : dist a b < t := by
  by_contra! h
  have L := J.edge
  let A := insert a (insert b (shell (spine X D) a D ∪ shell (spine X D) b D))
  have hs : A.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (G.spine_two ha) (G.spine_two hb))))))
  have h₁ : ¬ spine X D ⊆ A := fun k => by
    have := (card_le_card k).trans hs
    rw [G.seven] at this;omega
  obtain ⟨x,hx,hn⟩ := not_subset.mp h₁
  simp only [A,mem_insert,mem_union,mem_shell,hx,true_and,not_or] at hn
  obtain ⟨hxa,hxb,hax,hbx⟩ := hn
  rcases J.at_t G.toThird h (spine_sub hx) (Ne.symm hxa) (Ne.symm hxb) with k|k
  · exact G.sector_ban L hz hza hzb h (spine_sub hx) (Ne.symm hxb) hbx
      ((G.cap _ ha _ (spine_X hx) hax).antisymm k)
  exact G.sector_ban L.rev hz hzb hza (h.trans_eq (dist_comm _ _)) (spine_sub hx)
    (Ne.symm hxa) hax ((G.cap _ hb _ (spine_X hx) hbx).antisymm k)

lemma joined_short (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b ≤ t := by
  by_contra! h
  have va := G.supports_pin hz hb ha hzb hza (h.le.trans_eq (dist_comm _ _))
  have vb := G.supports_pin hz ha hb hza hzb h.le
  obtain ⟨_,S⟩ := G.join_s hz va vb (dist_pos.mp (G.tpos.trans h)) hza hzb
  rcases S.fan_or_step with ⟨_,P,Q⟩|L
  · exact h.not_ge (G.short_end (active_sub P.left) ha hb (G.base_pin P) (G.base_pin Q))
  rcases G.pins_paired.shared L with ⟨_,P,Q⟩|⟨_,_,J⟩
  · exact h.not_ge (G.short_end (active_sub P.right) ha hb
      (G.base_pin P.toBase.flip) (G.base_pin Q.toBase.flip))
  exact h.not_ge (G.open_short hz ha hb hza hzb J).le

lemma gap_half : D^2-s^2 < 2*(s^2-t^2) := by
  obtain ⟨a,ha⟩ := G.needs_claim
  obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
  obtain ⟨p,hp,hp',ho,he,hp₁⟩ := F.L.height_param
  have hz := dist_pos.mpr F.L.az
  have h₁ := along_eq u z c
  have h₂ := along_eq u a c
  have h₃ := along_eq u b c
  rw [F.local_zc G.toLocalRay,F.local_uc G.toLocalRay] at h₁
  rw [F.L.ab,F.local_uc G.toLocalRay,F.local_chords G.toLocalRay] at h₂
  rw [F.L.ac,F.local_uc G.toLocalRay] at h₃
  have h₄ := F.L.proj_both c
  rw [← hp₁] at h₄
  have h₅ : 2*p*along u z c = dist u z*(along u a c+along u b c) := by
    apply mul_left_cancel₀ hz.ne'
    linarith only [h₄]
  have hd := G.pos
  have h₆ : p ≤ D := le_of_sq_le_sq (by linarith only [ho,sq_nonneg (dist a b)]) hd.le
  have h₇ : p*dist u z ≤ 0.2*D^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₆ hz.le,
      mul_le_mul_of_nonneg_left (show dist u z ≤ 0.2*D by
        linarith only [F.L.thin.fraction,G.lower,hd]) hd.le]
  have hk : 2*p^2 + p*dist u z < 2*(along u a c+along u b c) := by
    linarith only [h₂,h₃,ho,h₇,sq_cap F.L.cap_bc,sq_cap (F.trapezoid_path G.toLocalRay).ab,
      (sq_lt_sq₀ (by positivity) G.positive.le).mpr G.lower,sq_pos_of_pos hd]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h₅,congrArg (fun m => p*m) h₁,congrArg (fun m => p*m) he,
    mul_lt_mul_of_pos_left hk hz]

end FiveRun
end

section
lemma PairedGap.matched (J : PairedGap D s a b p q)
    (hs' : dist a b = dist p q) (hza : dist z a = s) (hzb : dist z b = s)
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
  have hp' : F.v p^2 = s^2 := by
    rw [show dist a b/2-F.u p=0 by linarith only [hs',hl]] at he
    linarith only [he]
  have k₁ : F.v z ≤ F.v p := le_of_sq_le_sq (by
    linarith only [h₂,hp',sq_nonneg (dist a b)]) hp
  have k₂ : F.v p-F.v x ≤ F.v p := le_of_sq_le_sq (by
    linarith only [h₃,hp',sq_nonneg (F.u p)]) hp
  rw [F.metric,h₁,hx]
  linarith only [h₂,h₃,hd,he,mul_nonneg (sub_nonneg.mpr k₁) (sub_nonneg.mpr k₂)]

namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F

lemma next_q (S : Seam (active X D) e b a) : Spin e b a q := by
  have h₁ := S.last F.F0.V F.nac.symm
  have h₂ := S.toBase.cross F.F1.V S.sign h₁ F.nbd F.nad
  have h₃ := S.toBase.cross F.F2.V (sign_neg S.sign) h₂.rev F.nbp F.nap
  exact S.toBase.cross F.F3.V S.sign (spin_neg.mp h₃) F.nbq F.naq

lemma facing (J : Jump (outer X D s) e b x a y) (hx : x ∈ active X D) :
    x = u ∧ y = q := by
  have S := (F.seam_outer F.vb).mp J.seam
  rcases F.hub_or hx J.finish.toBase F.no_pair with k|k
  · have h := F.on_seam J.rev.seam k
    rw [F.directions] at h
    simp [J.edge.ne.symm] at h
    exact (J.front.skew (h.1.symm ▸ F.next_q S)).elim
  have h := F.on_seam J.rev.swap.seam k
  rw [F.directions] at h
  simp [J.across.ac.symm] at h
  exact h.symm

lemma billed_profile (J : Jump (outer X D s) e b u a q) (h : (b,a) ∈ billed X D s t)
    (hbq : dist b q = s) (H : HasSlot X D s a q) : PathProfile D s t (dist a q) := by
  obtain ⟨i,z,y,x,L,M,_⟩ := clash_witness (billed_clash h)
  obtain ⟨h₁,h₂,h₃⟩ := L.local_center_length F.toLocalRay M J hbq H
  rw [h₁]
  exact L.toFixedCorner.path_profile hbq h₁ h₂ h₃

lemma no_double (J : Jump (outer X D s) e b u a q)
    (h : (b,a) ∈ billed X D s t) (k : (q,u) ∈ billed X D s t)
    (H : BothSlots X D s t b u a q) : False := by
  obtain ⟨⟨⟨z,L⟩,⟨w,R⟩⟩,H⟩ := H
  have hl := F.joined_short (last_rest L.1) F.xb F.xu L.2.1 L.2.2
  have hr := F.joined_short (last_rest R.1) F.xa F.xq R.2.1 R.2.2
  rcases H with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂,⟨i,j,A,B,hij⟩,_⟩
  · exact F.skew_avoid F.gap_half.le F.xa F.xq F.xb F.xu F.eab F.equ h₁ h₂ hr hl R L
  · exact F.skew_avoid F.gap_half.le F.xb F.xu F.xa F.xq F.F0.ua F.rev.eab h₂ h₁ hl hr L R
  have P := F.billed_profile J h h₂ ⟨w,R⟩
  have Q := F.rev.billed_profile J.rev.swap k ((dist_comm _ _).trans h₂) ⟨z,L.flip⟩
  have M : PairedGap D s b u a q := ⟨F.positive,F.gap,F.nbu,F.F0.ua,F.rev.eab,
    h₂,(dist_comm _ _).trans h₁,hl.trans F.lt.le,F.aq_cap⟩
  have hm := M.matched ((dist_comm _ _).trans (Q.unique P)) A.2.1 A.2.2 B.2.1 B.2.2
  rw [hij] at hm
  exact F.gap_half.not_ge hm

end PathFive
end

section
def WideProjection (X : Finset Pt) (D s t : ℝ) : Prop :=
  ∀ ⦃l : ℝ⦄, (Minimal X l ∨ l = D-s) → √3*s*l ≤ s^2-t^2+l^2

namespace FiveRun
variable (G : FiveRun X D s t)
include G

lemma projection_of (hx : x ∈ X) (hy : y ∈ X) (hn : p ≠ q)
    (hxp : dist x p = s) (hxq : dist x q = s) (hyp : dist y p = t) (hyq : dist y q = t)
    (hmin : D-s ≤ dist x y) (hxy : dist x y < D-t) (hpq : dist p q ≤ s) : WideProjection X D s t := by
  intro l M
  have he : x ≠ y := by rintro rfl;exact G.lt.ne (hyp.symm.trans hxp)
  have hl : l ≤ dist x y := M.elim (fun H => H.le hx hy he) (fun k => k.trans_le hmin)
  have h := corner_sq hn he hxp hxq hyp hyq
  have hd := dist_pos.mpr he
  have h₂ : √3*s*dist x y ≤ s^2-t^2+dist x y^2 := by
    have hs := G.positive
    apply (sq_le_sq₀ (by positivity) (by
      linarith only [(sq_lt_sq₀ G.tpos.le hs.le).mpr G.lt,sq_nonneg (dist x y)])).mp
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h,mul_le_mul_of_nonneg_right (sq_cap hpq) (sq_nonneg (dist x y))]
  have hh : 1.5 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₄ : dist x y + l ≤ √3*s := by
    linarith only [mul_le_mul_of_nonneg_right hh G.positive.le,hxy,hl,G.t_floor,G.high,G.pos]
  linarith only [h₂,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₄)]

lemma marked_projection (H : CenterEnd X D s t a b) : WideProjection X D s t := by
  have hb := H.pins.2
  obtain ⟨e,z,c,x,L,_⟩ := H
  refine G.projection_of L.xp L.xz L.neq L.px L.pb L.hzx L.zb L.radius.1 L.chord_small ?_
  apply G.cap _ L.hx _ L.xb
  intro h
  exact G.no_tip_apex (mem_pin L.hx L.xb h) (mem_pin' L.hx L.xb h) hb h
    (((dist_comm _ _).trans L.px).ge) (((dist_comm _ _).trans L.pb).ge)

lemma no_marker (h : ¬WideProjection X D s t) : ¬ MarkEnd X D s t a b :=
  fun k => k.elim (fun m => h (G.marked_projection m)) (fun m => h (G.marked_projection m))

end FiveRun

namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F

lemma two_claims (hn : ¬ WideProjection X D s t) : 2 ≤ (claims X D s t).card := by
  have hc := card_pos.mpr F.needs_claim
  by_contra! h
  have he := (F.once (by omega)).1
  have ha : (b,a) ∈ billed X D s t := he.symm ▸ F.left_dir
  have hu : (q,u) ∈ billed X D s t := he.symm ▸ F.rev.left_dir
  obtain ⟨e,x,y,J,L⟩ := (mem_filter.mp ha).2.2.resolve_left (F.no_marker hn)
  obtain ⟨H,M⟩ := L.resolve_left (F.no_marker hn)
  obtain ⟨rfl,rfl⟩ := F.facing J (endCost_pins H).1
  exact F.no_double J ha hu M

lemma claims_inside : claims X D s t ⊆ {c,d,p} := by
  intro x hx
  have h := claims_sub hx
  rw [F.hubs_set] at h
  simp only [mem_insert,mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact (F.never_tip hx F.F0.U F.tip).elim
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  exact (F.never_tip hx F.F4.V F.rev.tip).elim

lemma left_claim (h : c ∈ claims X D s t) : ∃ z w, FullClaim X D s t c b d a p z w := by
  obtain ⟨i,j,k,z,w,K⟩ := F.toLocalRay.claim_ends h F.xb F.F1.ua
  have h₁ : i = d := (F.F1.cases K.hc).resolve_left K.ne.symm
  subst i
  have h₂ : j = a := (F.F0.cases K.L.ends.hc).resolve_right K.L.ne.symm
  subst j
  have h₃ : k = p := (F.F2.cases K.R.ends.hc).resolve_left K.R.ne.symm
  subst k
  exact ⟨z,w,K⟩

lemma mid_claim (h : d ∈ claims X D s t) : ∃ z w, FullClaim X D s t d c p b q z w := by
  obtain ⟨i,j,k,z,w,K⟩ := F.toLocalRay.claim_ends h F.xc F.F2.ua
  have h₁ : i = p := (F.F2.cases K.hc).resolve_left K.ne.symm
  subst i
  have h₂ : j = b := (F.F1.cases K.L.ends.hc).resolve_right K.L.ne.symm
  subst j
  have h₃ : k = q := (F.F3.cases K.R.ends.hc).resolve_left K.R.ne.symm
  subst k
  exact ⟨z,w,K⟩

lemma sides (hc : c ∈ claims X D s t) (hp : p ∈ claims X D s t) : WideProjection X D s t := by
  obtain ⟨z,w,K⟩ := F.left_claim hc
  obtain ⟨i,j,L⟩ := F.rev.left_claim hp
  have h : j = w := F.long_unique F.strong_ratio F.xc F.xp L.R.xz K.R.xz F.ncp
    L.R.zc L.R.zb K.R.zb K.R.zc
  subst j
  have E := F.toLocalRay
  exact F.projection_of F.xd K.R.xz F.nau (K.swap.local_uc E) (L.swap.local_uc E)
    (K.swap.local_zc E) (L.swap.local_zc E) K.R.radial.le
    (by linarith only [K.R.thin.slim F.high,F.wide_gap]) F.ae_cap

end PathFive
end

section
structure JointFive (X : Finset Pt) (D s t : ℝ) (a b c d p q u z w m n : Pt) : Prop
    extends PathFive X D s t a b c d p q u where
  K : FullClaim X D s t c b d a p z w
  L : FullClaim X D s t d c p b q m n

namespace JointFive
variable {m n : Pt} (F : JointFive X D s t a b c d p q u z w m n)
include F

lemma ac_eq : dist c p = dist c a := F.K.local_chords F.toLocalRay
lemma vb_s : dist d a = s := F.K.swap.local_uc F.toLocalRay
lemma uv_eq : dist b d = dist c a :=
  (dist_comm _ _).trans ((F.L.path_profile F.toLocalRay).unique (F.K.path_profile F.toLocalRay))
lemma vd_eq : dist d q = dist c a :=
  (F.L.local_chords F.toLocalRay).trans ((F.L.path_profile F.toLocalRay).unique (F.K.path_profile F.toLocalRay))
lemma uc_s : dist b p = s := F.K.local_uc F.toLocalRay
lemma ad_s : dist c q = s := F.L.local_uc F.toLocalRay
lemma shifted : PairedGap D s b q c p :=
  ⟨F.positive,F.gap,F.nbq,F.ebc,F.F4.ua,F.uc_s,(dist_comm _ _).trans F.ad_s,
    F.bq_cap,F.F2.ac⟩

lemma gap_eq : dist b q = dist a p := by
  apply mul_right_cancel₀ (dist_pos.mpr F.K.L.ne).ne'
  rw [← F.ac_eq,F.shifted.product,← (F.K.trapezoid_path F.toLocalRay).product,F.ac_eq,F.uv_eq]

lemma slope : s = D*(2*cos (fanAngle (active X D) c)-1) := by
  have he := F.K.toFanEnds.angle_eq F.K.L.ends F.uv_eq
  have h := F.K.local_equation F.toLocalRay
  rw [← he,deficit,← two_mul (fanAngle (active X D) c),cos_two_mul] at h
  have hc := cos_lt_cos_of_nonneg_of_le_pi F.K.toFanEnds.angles.1.le
    (show π/3 ≤ π by linarith only [pi_pos]) F.K.toFanEnds.angles.2
  rw [cos_pi_div_three] at hc
  apply (sq_eq_sq₀ F.positive.le (mul_pos F.pos (by linarith only [hc])).le).mp
  linarith only [h]

lemma chord : dist c a ^ 2 = D*(D-s) := by
  have h := F.K.toFanEnds.chord_sq
  rw [F.uv_eq] at h
  linarith only [h,congrArg (fun r => D*r) F.slope]

lemma long_eq (hr : s = r*D) : dist a p = (1+r)*dist c a := by
  have h := (F.K.trapezoid_path F.toLocalRay).product
  rw [F.uv_eq] at h
  apply mul_right_cancel₀ (dist_pos.mpr F.K.L.ne).ne'
  rw [mul_assoc,← sq,h,F.chord,hr]
  ring

lemma frac (hr : s = r*D) : 0.793 < r ∧ r < 1 := by
  constructor <;> apply lt_of_mul_lt_mul_right _ F.pos.le
  · exact (F.path_floor (by rw [F.hh];decide)).trans_eq hr
  rw [one_mul,← hr];exact F.gap

lemma oriented : ∃ e, e^2=1 ∧ Spin e b a d ∧ Spin e b q d := by
  obtain ⟨e,he,h⟩ := dir_of_ne (F.held.general F.vc F.vb F.vd F.nbc.symm F.ncd F.nbd)
  have T := F.K.local_adjacent F.toLocalRay h he
  exact ⟨-e,sign_neg he,(T.side F.va F.nab.symm F.nad.symm).rev,(T.side F.vq F.nbq F.ndq).rev⟩

end JointFive
end

section
namespace JointFive
variable {m n : Pt} (F : JointFive X D s t a b c d p q u z w m n)
include F

lemma hsq (hr : s = r*D) : dist c a^2 = (1-r)*D^2 := by
  rw [F.chord,hr];ring

lemma proj_left (hr : s = r*D) :
    along b d a = (2+r)/2*(1-r)*D^2 ∧
    turn b d a ^ 2 = (1-r)*D^4*r^2*(3+r)/4 := by
  have h := along_eq b d a
  rw [F.uv_eq,F.K.L.ac,F.vb_s,F.hsq hr,hr] at h
  have hh : along b d a = (2+r)/2*(1-r)*D^2 := by linarith only [h]
  have he := coords b d a
  rw [hh,F.uv_eq,F.hsq hr,F.K.L.ac] at he
  exact ⟨hh,by linarith only [he]⟩

lemma proj_right (hr : s = r*D) :
    along b d q = (1+r)^2/2*(1-r)*D^2 ∧
    turn b d q ^ 2 = (1-r)*D^4*(1-r^2)^2*(3+r)/4 := by
  have h := along_eq b d q
  rw [F.uv_eq,F.vd_eq,F.gap_eq,F.long_eq hr,mul_pow,F.hsq hr] at h
  have hh : along b d q = (1+r)^2/2*(1-r)*D^2 := by linarith only [h]
  have he := coords b d q
  rw [hh,F.uv_eq,F.gap_eq,F.long_eq hr,mul_pow (1+r),F.hsq hr] at he
  exact ⟨hh,by linarith only [he]⟩

lemma proj_cross (hr : s = r*D) :
    r * turn b d q = (1-r^2)*turn b d a := by
  obtain ⟨e,he,h,k⟩ := F.oriented
  have h₀ : 0 < r := by linarith only [(F.frac hr).1]
  have h₁ := (sq_lt_sq₀ h₀.le zero_le_one).mpr (F.frac hr).2
  rw [one_pow] at h₁
  apply mul_left_cancel₀ (show e ≠ 0 from fun m => by rw [m] at he;norm_num at he)
  rw [turn_swap b d q,turn_swap b d a,mul_neg,mul_neg,mul_neg,mul_neg,neg_inj,
    mul_left_comm e r,mul_left_comm e (1-r^2)]
  apply (sq_eq_sq₀ (mul_pos h₀ (show 0 < e*turn b q d from k)).le (mul_pos (sub_pos.mpr h₁) (show 0 < e*turn b a d from h)).le).mp
  rw [mul_pow,mul_pow,mul_pow,mul_pow,he,← neg_sq (turn b q d),← turn_swap b d q,
    ← neg_sq (turn b a d),← turn_swap b d a,(F.proj_left hr).2,(F.proj_right hr).2]
  ring

lemma proj_k (hr : s = r*D) :
    dist a q^2 = (r^2+r-1)^2*D^2 := by
  have h₀ : 0 < r := by linarith only [(F.frac hr).1]
  have hd := F.pos
  have hk := coord_dot b d q a
  rw [(F.proj_left hr).1,(F.proj_right hr).1,F.uv_eq,F.hsq hr] at hk
  have hc := F.proj_cross hr
  have hh := along_eq b q a
  rw [F.gap_eq,F.long_eq hr,mul_pow,F.hsq hr,F.K.L.ac,dist_comm q a] at hh
  apply mul_left_cancel₀ (show r*(1-r)*D^2 ≠ 0 by
    have := sub_pos.mpr (F.frac hr).2; positivity)
  linear_combination 2*r * hk - 2*turn b d a * hc -
    2*(1-r^2) * (F.proj_left hr).2 + r*(1-r)*D^2 * hh

end JointFive
end

section
set_option maxHeartbeats 500000 in
lemma tilted_quad (a d q u : Pt) (A B C : ℝ) :
    0 ≤ A*B*dist a q^2 + A*C*dist d q^2 - B*C*dist d a^2 - A*(B+C-A)*dist q u^2
        + B*(B+C-A)*dist a u^2 + C*(B+C-A)*dist u d^2 := by
  have h : (A*q 0-B*a 0-C*d 0+(B+C-A)*u 0)^2 +
      (A*q 1-B*a 1-C*d 1+(B+C-A)*u 1)^2 =
      A*B*dist a q^2 + A*C*dist d q^2 - B*C*dist d a^2 - A*(B+C-A)*dist q u^2
        + B*(B+C-A)*dist a u^2 + C*(B+C-A)*dist u d^2 := by
    simp only [dist_sq_pt]
    ring
  rw [← h]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

namespace JointFive
variable {m n : Pt} (F : JointFive X D s t a b c d p q u z w m n)
include F

set_option maxHeartbeats 800000 in
lemma cubic_bound (hr : s = r*D) : 3 ≤ r^2*(r+3) := by
  have hd := F.pos
  have h : 0.835 < r := lt_of_mul_lt_mul_right (F.above.trans_eq hr) hd.le
  have h₀ : 0 < r := by linarith only [h]
  have h₁ := (sq_lt_sq₀ (by norm_num) h₀.le).mpr h
  have h₂ := (sq_lt_sq₀ h₀.le zero_le_one).mpr (F.frac hr).2
  rw [one_pow] at h₂
  let B := 2*r^2+3*r-3
  let C := 3-r^2
  have hb : 0 < B := by unfold B;linarith only [h₁,h]
  have hc : 0 < C := by unfold C;linarith only [h₂]
  have he : B+C-3*r = r^2 := by unfold B C;ring
  have hk := tilted_quad a d q u (3*r) B C
  rw [he,F.proj_k hr,F.vd_eq,F.hsq hr,F.vb_s,F.equ] at hk
  have hh : 0 ≤ 3*r^2*(2*r^2+2*r-3)*D^2*(r^2*(r+3)-3) := by
    have h₃ := mul_le_mul_of_nonneg_left (sq_cap F.ae_cap) (mul_nonneg hb.le (sq_nonneg r))
    have h₄ := mul_le_mul_of_nonneg_left (sq_cap F.rev.ad_cap) (mul_nonneg hc.le (sq_nonneg r))
    rw [hr,mul_pow] at hk h₃ h₄
    unfold B C at hk
    unfold B at h₃
    unfold C at h₄
    linarith only [hk,h₃,h₄]
  have hi : 0 < 2*r^2+2*r-3 := by linarith only [h,h₁]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

lemma fixed_projection (hr : s = r*D) :
    √3*s*dist d w ≤ s^2-t^2+dist d w^2 := by
  obtain ⟨g,hg,hg',ho,_,he⟩ := F.K.R.height_param
  rw [F.ac_eq,F.hsq hr] at ho
  have h₄ := F.K.R.proj_both a
  rw [← he] at h₄
  have hw := dist_pos.mpr F.K.R.az
  have h₅ : 2*g*along d w a = dist d w*(along d c a+along d p a) := by
    apply mul_left_cancel₀ hw.ne'
    linarith only [h₄]
  have h₁ := along_eq d w a
  have h₂ := along_eq d c a
  have h₃ := along_eq d p a
  rw [F.K.swap.local_zc F.toLocalRay,F.vb_s] at h₁
  rw [F.F2.ua,F.vb_s,F.hsq hr] at h₂
  rw [F.edp,F.vb_s,dist_comm p a,F.long_eq hr,mul_pow,F.hsq hr] at h₃
  have hs := F.positive
  have hd := F.pos
  have ht : 0 < r := by linarith only [(F.frac hr).1]
  have hu : √3*D ≤ 2*r*g := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right (F.cubic_bound hr) (sq_nonneg D),
      congrArg (fun m => r^2*m) ho]
  have hh : 2*r^2*g^2 = along d c a+along d p a := by
    rw [hr,mul_pow] at h₂ h₃
    linarith only [h₂,h₃,congrArg (fun m => r^2*m) ho]
  apply le_of_mul_le_mul_left _ hg
  have hh' := mul_le_mul_of_nonneg_right hu (show 0 ≤ r*g*dist d w by positivity)
  linarith only [congrArg (fun m => g*m) h₁,h₅,hh',congrArg (fun m => dist d w*m) hh,
    congrArg (fun m => √3*g*dist d w*m) hr]

end JointFive
end

section
namespace JointFive
variable {m n : Pt} (F : JointFive X D s t a b c d p q u z w m n)
include F

lemma wide : WideProjection X D s t := by
  intro l M
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  have hl : l ≤ dist d w := M.elim (fun H => H.le F.xd F.K.R.xz F.K.R.az)
    (fun k => k.trans_le F.K.R.radial.le)
  have hh : 1.5 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₄ : dist d w + l ≤ √3*s := by
    linarith only [mul_le_mul_of_nonneg_right hh F.positive.le,F.K.R.thin.fraction,hl,F.above,F.pos]
  linarith only [F.fixed_projection hr,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₄)]

end JointFive

namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F

lemma joint_projection (hc : c ∈ claims X D s t) (hd : d ∈ claims X D s t) :
    WideProjection X D s t := by
  obtain ⟨z,w,K⟩ := F.left_claim hc
  obtain ⟨m,n,L⟩ := F.mid_claim hd
  exact (show JointFive X D s t a b c d p q u z w m n from ⟨F,K,L⟩).wide

lemma projected : WideProjection X D s t := by
  by_contra hn
  have h := F.two_claims hn
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
  have hx' := F.claims_inside hx
  have hy' := F.claims_inside hy
  simp only [mem_insert,mem_singleton] at hx' hy'
  have h₁ := fun hc hd => hn (F.joint_projection hc hd)
  have h₂ := fun hp hd => hn (F.rev.joint_projection hp hd)
  have h₃ := fun hc hp => hn (F.sides hc hp)
  rcases hx' with rfl|rfl|rfl <;> rcases hy' with rfl|rfl|rfl <;> first
    | exact hxy rfl
    | exact h₁ hx hy
    | exact h₁ hy hx
    | exact h₂ hx hy
    | exact h₂ hy hx
    | exact h₃ hx hy
    | exact h₃ hy hx

end PathFive

theorem FiveRun.projected (G : FiveRun X D s t) : WideProjection X D s t := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := G.path
  exact F.projected
end

section
lemma FiveRun.regime (G : FiveRun X D s t) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have h : 1.73 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hk : 7*(D+s) < 12*(√3*s-(D-s)) := by
    linarith only [mul_le_mul_of_nonneg_right h G.positive.le,G.lower,G.pos]
  linarith only [G.projected (l:=D-s) (.inr rfl),mul_lt_mul_of_pos_right hk (sub_pos.mpr G.gap)]

structure FiveMin (X : Finset Pt) (D s t l : ℝ) : Prop extends FiveRun X D s t where
  M : Minimal X l

namespace FiveMin
variable (G : FiveMin X D s t l)
include G

lemma L : Thin D s l := G.has_thin G.M

lemma sharp_q : √3*s*l ≤ s^2-t^2+l^2 := G.projected (.inl G.M)

lemma width : l < 0.191*D := by
  have h : 1.732 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [G.L.radical,mul_le_mul_of_nonneg_right h G.M.pos.le,G.lower,G.pos]

lemma depth : 0.644*D < s-l := by linarith only [G.lower,G.width]

lemma reserve : 1.73*s*l ≤ s^2-t^2+l^2 := by
  have h : 1.73 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [G.sharp_q,mul_le_mul_of_nonneg_right h (mul_pos G.positive G.M.pos).le]

lemma short_gap : l*D < s^2-t^2 := by
  linarith only [G.reserve,mul_lt_mul_of_pos_right
    (show D+l < 1.73*s by linarith only [G.width,G.lower,G.pos]) G.M.pos]

lemma separation : t+0.75*l < s := by
  have h : t < s-0.75*l := by
    have ht : 0 < s-0.75*l := by linarith only [G.width,G.lower,G.pos]
    apply (sq_lt_sq₀ G.tpos.le ht.le).mp
    linarith only [G.reserve,mul_lt_mul_of_pos_right
      (show 0.4375*l < 0.23*s by linarith only [G.width,G.lower,G.pos]) G.M.pos]
  linarith only [h]

lemma margin : √3*t*l < s^2-t^2 := by
  have h : 1.73 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₁ : l < √3*(s-t) := by
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr G.lt.le),G.separation,G.M.pos]
  linarith only [mul_lt_mul_of_pos_right h₁ G.M.pos,G.sharp_q]

lemma short : t+l < D := by linarith only [G.L.fraction,G.wide_gap,G.gap]

end FiveMin
end

section
namespace FiveMin
variable (G : FiveMin X D s t l)
include G
lemma rim_common (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    ∃ a ∈ X, dist x a = s ∧ dist y a = s := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  obtain ⟨_,b,hb,hyb⟩ := mem_active.mp (mem_rim.mp hy).2
  by_cases h : dist y a = s
  · exact ⟨a,ha,hxa,h⟩
  by_cases k : dist x b = s
  · exact ⟨b,hb,k,hyb⟩
  exact ((G.short_gap.trans_le' (mul_le_mul_of_nonneg_left
    (G.bound _ ha _ hb) G.M.pos.le)).not_ge (cross_product_lower hxy hxa hyb
    (G.cap_t (rim_subset hx) hb (lt_of_le_of_ne (G.rest_limit (rim_sub hx) hb) k))
    (G.cap_t (rim_subset hy) ha (lt_of_le_of_ne (G.rest_limit (rim_sub hy) ha) h)))).elim

lemma sharp_at {f : ℝ} (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ t)
    (hf : 0 ≤ f) (hturn : 4*s^2*l^2-(s^2-t^2+l^2)^2 ≤ (f*l*s)^2)
    (hcost : l*s+(f-1)*s^2 < s^2-t^2) : False := by
  have h₁ : 2*|turn x y a| ≤ f*l*s := by
    have h := coords x y a
    have hh := along_eq x y a
    rw [hxy,hxa] at h hh
    have hp : s^2-t^2+l^2 ≤ 2*along x y a := by linarith only [hh,sq_cap hya]
    have hk : 0 ≤ s^2-t^2+l^2 := by
      linarith only [(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg l]
    have hd := G.M.pos
    have hs := G.positive
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs]
    linarith only [hturn,h,(sq_le_sq₀ hk (hk.trans hp)).mpr hp]
  have hh := along_eq x y b
  rw [hxy,hxb,hyb] at hh
  have hh' := along_upper x y a
  rw [hxy,hxa] at hh'
  have ht : |turn x y b| ≤ l*s := by
    have h := coords x y b
    rw [hxy,hxb] at h
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg G.M.pos.le G.positive.le)).mp
    rw [sq_abs,mul_pow]
    linarith only [h,sq_nonneg (along x y b)]
  have h₂ := mul_le_mul h₁ ht (abs_nonneg _) (mul_nonneg (mul_nonneg hf G.M.pos.le) G.positive.le)
  rw [mul_assoc,← abs_mul] at h₂
  have hc := coord_dot x y a b
  rw [hxy] at hc
  have h₃ : 2*along x a b ≤ l*s + f*s^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.M.pos)
    linarith only [hc,h₂,le_abs_self (turn x y a*turn x y b),
      mul_le_mul_of_nonneg_left hh' (sq_nonneg l),congrArg (fun w => along x y a*w) hh]
  have h₄ := along_eq x a b
  rw [hxa,hxb] at h₄
  linarith only [h₃,h₄,sq_cap hab,hcost]

lemma sharp (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ t) : False := by
  have hl := G.M.pos
  have hs := G.positive
  apply G.sharp_at hxy hxa hya hxb hyb hab (by norm_num : (0:ℝ) ≤ 1)
  · have he := (sq_le_sq₀ (by positivity)
      ((by positivity : 0 ≤ √3*s*l).trans G.sharp_q)).mpr G.sharp_q
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
    linarith only [he]
  linarith only [G.short_gap,mul_lt_mul_of_pos_left G.gap hl]

lemma rim_single
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := G.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := G.next (rim_subset hy) ha (G.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => G.sharp hxy hxa h hxb hyb (G.joined_short (rim_sub hx) ha hb hxa hxb)))
    exact hn (G.long_unique G.strong_ratio (rim_subset hx) (rim_subset hy) ha hb
      (ne_of_length hxy G.M.pos) ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans e)
        ((dist_comm _ _).trans hxb) ((dist_comm _ _).trans hyb))
  exact card_le_one.mpr (fun a ha c hc => (h a ha).trans (h c hc).symm)

lemma simple_bound :
    distMult (rim X D s) l + (rimOwners X D s).card ≤ (simpleRim X D s).card := by
  have hh : links (rim X D s) (rim X D s) l ⊆ links (simpleRim X D s) (simpleRim X D s) l := by
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact mem_links.mpr ⟨mem_filter.mpr ⟨ha,G.rim_single ha hb h⟩,
      mem_filter.mpr ⟨hb,G.rim_single hb ha ((dist_comm _ _).trans h)⟩,h⟩
  have he := card_le_card hh
  rw [links_twice _ G.M.pos,links_twice _ G.M.pos] at he
  have h : distMult (simpleRim X D s) l + (rimOwners X D s).card ≤
      betweenCount X (simpleRim X D s) s := by
    apply partition_arcs G.positive G.M.pos
    · exact fun _ hx _ hy => G.rest_limit (rim_sub (simple_sub hx)) (simple_X hy)
    intro x hx y hy hxy
    obtain ⟨a,ha,hxa,hya⟩ := G.rim_common (simple_sub hx) (simple_sub hy) hxy
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans hya⟩
  rw [between_comm] at h
  have hi : betweenCount (simpleRim X D s) X s ≤ (simpleRim X D s).card * 1 :=
    bound_between (fun _ hx => (mem_filter.mp hx).2)
  omega
end FiveMin
end

section
def otherOwners (X : Finset Pt) (D s : ℝ) :=
  rimOwners X D s \ linked (active X D) (tipsD X D) D

namespace FiveMin
variable (G : FiveMin X D s t l)
include G

lemma smallGap : SmallGap X D s l := ⟨G.toTop,G.M,G.L.small⟩

lemma forced (hb : b ∈ X) (hw : w ∈ rest X D) (hab : dist a b = D)
    (haw : dist a w = l) : dist w b = s :=
  G.next (rest_sub hw) hb (G.rest_limit hw hb)
    (by linarith only [G.short,hab,haw,dist_triangle a w b])

lemma shortest_corner (L : FanEnds X D s a b c) (hw : w ∈ rest X D)
    (haw : dist a w = l) : FixedCorner X D s a b c w :=
  ⟨G.toTop,L.xu,L.xa,L.xc,L.ne,L.ua,L.uc,hw,
    G.forced L.xa hw L.ua haw,G.forced L.xc hw L.uc haw⟩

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

lemma leaf_only (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l)
    (hy : y ∈ X) (hwy : dist w y = s) : y = b := by
  by_contra hn
  have xa := active_sub (tipsD_sub ha)
  have hwb := G.forced hb hw hab haw
  have hay := G.cap _ xa _ hy (fun h => hn (tipsD_unique ha hy hb h hab))
  have ht' : ¬ dist a y ≤ t := by
    intro ht
    have hwa := (dist_comm _ _).trans haw
    have h₁ := along_eq w a b
    have h₂ := coords_dist w a b y
    rw [hwa,hwb,hab] at h₁
    rw [hwa] at h₂
    have h₃ := along_eq w a y
    rw [hwa,hwy] at h₃
    have hl := G.M.pos
    have hs := G.positive
    have hp : 1.7*s*l < along w a y - along w a b := by
      have h₄ : 1.72 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      linarith only [h₁,h₃,G.L.small,G.sharp_q,sq_cap ht,
        mul_le_mul_of_nonneg_right h₄ (mul_pos hs hl).le,mul_pos hs hl]
    have hk := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ 1.7*s*l).trans hp.le)).mpr hp
    linarith only [hk,h₂,sq_nonneg (turn w a b-turn w a y),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hb _ hy)) (sq_nonneg l),
      mul_le_mul_of_nonneg_right G.strong_ratio.le (sq_nonneg l),sq_nonneg (s*l)]
  have hby := G.cap _ hb _ hy (fun hh => G.no_both hw hb hy hh hwb hwy)
  have he := G.next xa hy hay (lt_of_not_ge ht')
  exact G.L.no_common hab haw hwb he hby hwy

lemma leaf_owner (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    b ∈ rimOwners X D s ∧ w ∈ simpleRim X D s := by
  have hwb := G.forced hb hw hab haw
  have he : w ∈ simpleRim X D s := by
    refine mem_filter.mpr ⟨mem_rim.mpr ⟨hw,mem_pin (rest_sub hw) hb hwb⟩,card_le_one.mpr ?_⟩
    intro y hy z hz
    exact (G.leaf_only ha hb hab hw haw (shell_sub hy) (mem_shell.mp hy).2).trans
      (G.leaf_only ha hb hab hw haw (shell_sub hz) (mem_shell.mp hz).2).symm
  exact ⟨mem_linked.mpr ⟨hb,w,he,(dist_comm _ _).trans hwb⟩,he⟩

lemma leaf_rest :
    betweenCount (active X D) (rest X D) l + (otherOwners X D s).card ≤
      (nearHubs X D l).card + (rimOwners X D s).card + leafSum X (tipsD X D) D := by
  let A := linked (tipsD X D) (rest X D) l
  have hs : A ⊆ tipsD X D := linked_sub
  have h : linked (active X D) A D ⊆ rimOwners X D s := by
    intro b hb
    obtain ⟨hb,a,ha,hba⟩ := mem_linked.mp hb
    obtain ⟨ha,w,hw,haw⟩ := mem_linked.mp ha
    exact (G.leaf_owner ha (active_sub hb) ((dist_comm _ _).trans hba) hw haw).1
  have hh : leafSum X A D ≤ leafSum X (tipsD X D) D := sum_le_sum fun _ _ => surplus_mono hs
  have he : betweenCount (active X D) (rest X D) l = A.card + (nearHubs X D l).card := by
    rw [between_sum _ _ _ _ hubs_pin,G.smallGap.rest_count hubs_pin,
      G.smallGap.rest_count (show (active X D \ hubs X D) ⊆ active X D from tipsD_sub)]
    rfl
  have := leafSum_count hs
  have k : linked (active X D) A D ⊆ rimOwners X D s \ otherOwners X D s := by
    intro b hb
    refine mem_sdiff.mpr ⟨h hb,fun hn => (mem_sdiff.mp hn).2 ?_⟩
    obtain ⟨hb,a,ha,hba⟩ := mem_linked.mp hb
    exact mem_linked.mpr ⟨hb,a,hs ha,hba⟩
  have := card_le_card k
  have := card_sdiff_add_card_eq_card (show otherOwners X D s ⊆ rimOwners X D s from sdiff_subset)
  omega
end FiveMin

lemma FiveMin.close_tips (G : FiveMin X D s t l) : closeLeaves X D l ⊆ tipsD X D := by
  intro a ha
  obtain ⟨ha,b,hb,h⟩ := mem_active.mp ha
  exact G.tip ha hb h

lemma FiveMin.close_edges (G : FiveMin X D s t l) :
    distMult (active X D) l + (linked (active X D) (closeLeaves X D l) D).card ≤
      (closeLeaves X D l).card := by
  have h : distMult (closeLeaves X D l) l + (linked (active X D) (closeLeaves X D l) D).card ≤
      betweenCount (active X D) (closeLeaves X D l) D := by
    apply partition_arcs G.pos G.M.pos
    · exact fun _ hx _ hy => G.bound _ (active_sub (active_sub hx)) _ (active_sub (active_sub hy))
    intro x hx y hy he
    obtain ⟨a,ha,hxa⟩ := active_support (active_sub hx)
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans
      (G.same (active_sub hx) (active_sub hy) he (active_sub ha) hxa)⟩
  have hh : betweenCount (active X D) (closeLeaves X D l) D ≤ (closeLeaves X D l).card := by
    rw [between_comm]
    simpa using bound_between (A:=closeLeaves X D l) (B:=active X D) (d:=D) (k:=1)
      (fun _ hx => by rw [shell_active (active_sub (active_sub hx)),tipsD_one (G.close_tips hx)])
  exact (congrArg (· + (linked (active X D) (closeLeaves X D l) D).card)
    (active_eq (active X D) l).symm).le.trans (h.trans hh)

lemma FiveMin.leaf_min (G : FiveMin X D s t l) :
    distMult (active X D) l ≤ leafSum X (closeLeaves X D l) D := by
  have := G.close_edges
  have := leafSum_count G.close_tips
  omega

lemma FiveMin.pin_short (G : FiveMin X D s t l) :
    distMult (active X D) l ≤ leafSum X (tipsD X D) D :=
  G.leaf_min.trans (sum_le_sum fun _ _ => surplus_mono G.close_tips)

lemma FiveMin.near_marks (G : FiveMin X D s t l) :
    (nearHubs X D l).card ≤ (nearCorners X D s l).card := by
  apply relation_bound fun a z => ∃ b c, FixedCorner X D s a b c z
  · intro a ha
    obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
    obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
    have F := G.shortest_corner L hz haz
    exact ⟨z,mem_filter.mpr ⟨F.wz,a,b,c,F,haz⟩,b,c,F⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
  exact F.same_hub K
end

section
namespace FiveMin
variable (G : FiveMin X D s t l)
include G

lemma leaf_bank : leafSum X (tipsD X D) D ≤ extrasD X D := by
  have := G.active_hubs
  have := G.leaf_surplus
  have := G.hub_edges
  have := G.connected
  have := G.hh
  omega

lemma pins : (active X D).card = 7 + extrasD X D := by
  have := G.hh
  have := G.connected
  have := card_le_card (show spine X D ⊆ active X D from spine_sub)
  rw [G.seven] at this
  unfold extrasD
  omega

lemma four : (unused X D s).card + extrasD X D ≤ 4 := by
  have := G.lock_unused G.regime
  have := G.hub_edges
  have := G.no_pair
  have := G.hh
  omega

lemma mass :
    8 + (unused X D s).card + (rim X D s \ simpleRim X D s).card + (otherOwners X D s).card ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l +
      extrasD X D + (nearHubs X D l).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.pin_short
  have := G.leaf_rest
  have := G.simple_bound
  have := card_rest X D
  have := card_sdiff_add_card_eq_card (show simpleRim X D s ⊆ rim X D s from simple_sub)
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  have := G.pins
  have := G.leaf_bank
  have hk := between_comm (unused X D s) (rim X D s) l
  omega

lemma tight_sep : t+0.82*l < s := by
  have h : t < s-0.82*l := by
    have ht : 0 < s-0.82*l := by linarith only [G.width,G.lower,G.pos]
    apply (sq_lt_sq₀ G.tpos.le ht.le).mp
    linarith only [G.reserve,mul_lt_mul_of_pos_right
      (show 0.3276*l < 0.09*s by linarith only [G.width,G.lower,G.pos]) G.M.pos]
  linarith only [h]

end FiveMin
end

section
structure FifthLeg (X : Finset Pt) (D s t l : ℝ) (x w p : Pt) : Prop
    extends FiveMin X D s t l where
  hx : x ∈ unused X D s
  hw : w ∈ rim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

lemma FiveMin.leg (N : FiveMin X D s t l) (hx : x ∈ unused X D s)
    (hw : w ∈ shell (rim X D s) x l) : ∃ p, FifthLeg X D s t l x w p := by
  obtain ⟨hw,hxw⟩ := mem_shell.mp hw
  obtain ⟨p,hp,hwp⟩ := (mem_active.mp (mem_rim.mp hw).2).2
  exact ⟨p,N,hx,hw,hp,hxw,hwp⟩

namespace FifthLeg
variable (F : FifthLeg X D s t l x w p)
include F

lemma xx : x ∈ X := unused_subset F.hx

lemma wx : w ∈ X := rim_subset F.hw

lemma lower : s-l ≤ dist x p := by
  linarith only [dist_triangle w x p,dist_comm w x,F.xw,F.wp]

lemma upper : dist x p ≤ t := F.unused_le F.hx F.hp

lemma len : 0 < dist x p := by linarith only [F.lower,F.depth,F.pos]

lemma outer : p ∈ outer X D s := by
  by_cases h : p ∈ active X D
  · exact pin_outer h
  exact inner_outer (mem_pin (mem_rest.mpr ⟨F.hp,h⟩) (rim_sub F.hw) ((dist_comm _ _).trans F.wp))

lemma tilt : 0.78*l*t ≤ -along x w p := by
  have h₁ := along_eq x w p
  rw [F.xw,F.wp] at h₁
  have h₂ : 1.56*t+2*l ≤ 1.73*s := by
    linarith only [F.width,F.tight_sep,F.toFiveRun.lower,F.pos]
  linarith only [h₁,F.reserve,mul_le_mul_of_nonneg_right h₂ F.M.pos.le,sq_cap F.upper]

lemma norm_w : ‖-outVector x w‖ = 1 := by
  rw [norm_neg,out_norm (F.xw.symm ▸ F.M.pos : 0 < dist x w)]

lemma norm_p : ‖outVector x p‖ = 1 := out_norm F.len

lemma cosine : 0.78 ≤ inner ℝ (-outVector x w) (outVector x p) := by
  have hw : 0 < dist x w := by rw [F.xw];exact F.M.pos
  apply le_of_mul_le_mul_left _ (mul_pos hw F.len)
  rw [inner_neg_left,mul_neg, out_pair hw F.len,F.xw]
  linarith only [F.tilt,mul_le_mul_of_nonneg_left F.upper F.M.pos.le]

lemma near (hz : z ∈ rim X D s) (hxz : dist x z = l) (hn : w ≠ z) :
    inner ℝ (-outVector x w) (-outVector x z) ≤ 0.5 := by
  have hw : 0 < dist x w := by rw [F.xw];exact F.M.pos
  have hv : 0 < dist x z := by rw [hxz];exact F.M.pos
  apply le_of_mul_le_mul_left _ (mul_pos hw hv)
  rw [inner_neg_left,inner_neg_right,neg_neg,out_pair hw hv,F.xw,hxz]
  have h := along_eq x w z
  rw [F.xw,hxz] at h
  linarith only [h,(sq_le_sq₀ F.M.pos.le dist_nonneg).mpr (F.M.le F.wx (rim_subset hz) hn)]

lemma squared (hz : dist x z = l) :
    dist w z^2 = 2*l^2*(1-inner ℝ (-outVector x w) (-outVector x z)) := by
  have hw : 0 < dist x w := by rw [F.xw];exact F.M.pos
  have hv : 0 < dist x z := by rw [hz];exact F.M.pos
  have h := along_eq x w z
  rw [← out_pair hw hv,F.xw,hz] at h
  rw [inner_neg_left,inner_neg_right,neg_neg]
  linarith only [h]

variable (K : FifthLeg X D s t l x z q)
include K

lemma inner_lower (hr : 0 ≤ r) (hd : dist p q^2 < 2*(1+r)*(s-l)^2) :
    -r < inner ℝ (outVector x p) (outVector x q) := by
  have h := along_eq x p q
  rw [← out_pair F.len K.len] at h
  have hl : 0 ≤ s-l := by linarith only [F.pos,F.depth]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg F.len.le K.len.le)
  linarith only [h,hd,sq_nonneg (dist x p-dist x q),mul_le_mul_of_nonneg_left
    (mul_le_mul F.lower K.lower hl F.len.le) (show 0 ≤ 1+r by positivity)]

lemma sweep : -0.21 < inner ℝ (outVector x p) (outVector x q) := by
  have hd := F.pos
  apply F.inner_lower K (by norm_num : (0:ℝ) ≤ 0.21)
  have hp : 0 ≤ 0.644*D := by positivity
  linarith only [(sq_lt_sq₀ hp (hp.trans F.depth.le)).mpr F.depth,
    sq_cap (F.bound _ F.hp _ K.hp),sq_nonneg D]

end FifthLeg
end

section
lemma gram_close_ordered {a b c : ℝ} (h : a^2+b^2+c^2 = 1+2*a*b*c)
    (ha : -0.21 < a) (hab : a ≤ b) (hac : a ≤ c) (hb : b ≤ 0.6) (hc : c ≤ 0.6) : False := by
  have k := gram_floor (r:=a) (by linarith only [ha]) hab hac (by linarith only [h])
  have h₁ : 0 < b := by linarith only [k,hc,ha]
  have h₂ : 0 < c := by linarith only [k,hb,ha]
  have h₃ : a ≤ 0.21 := by linarith only [k,hb,hc]
  have h₄ := mul_le_mul_of_nonneg_right ha.le (mul_pos h₁ h₂).le
  nlinarith only [h,h₄,mul_le_mul hb hc h₂.le (by norm_num),mul_nonneg (sub_nonneg.mpr h₃)
    (sub_nonneg.mpr ha.le),(sq_le_sq₀ h₁.le (by norm_num)).mpr hb,(sq_le_sq₀ h₂.le (by norm_num)).mpr hc]

lemma gram_close {a b c : ℝ} (h : a^2+b^2+c^2 = 1+2*a*b*c)
    (ha : -0.21 < a) (hb : -0.21 < b) (hc : -0.21 < c) :
    0.6 < a ∨ 0.6 < b ∨ 0.6 < c := by
  by_contra! hn
  rcases le_total a b with k|k
  · rcases le_total a c with g|g
    · exact gram_close_ordered h ha k g hn.2.1 hn.2.2
    exact gram_close_ordered (by linarith only [h]) hc g (g.trans k) hn.1 hn.2.1
  rcases le_total b c with g|g
  · exact gram_close_ordered (by linarith only [h]) hb k g hn.1 hn.2.2
  exact gram_close_ordered (by linarith only [h]) hc g (g.trans k) hn.2.1 hn.1

lemma unit_gram (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (inner ℝ u v)^2+(inner ℝ u w)^2+(inner ℝ v w)^2 =
      1+2*inner ℝ u v*inner ℝ u w*inner ℝ v w := by
  have h := plane_gram u v w
  rw [hu,hv,hw] at h
  linarith only [h]

lemma fifth_open (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h₁ : 0.78 ≤ inner ℝ u p) (h₂ : 0.78 ≤ inner ℝ v q) (h₃ : 0.6 < inner ℝ p q) :
    -0.8 < inner ℝ u v := by
  have h := inner_am (a:=3) (b:=1) (by norm_num) (by norm_num) (u+v) (p+q)
  have k := inner_am (a:=0.45) (b:=1) (by norm_num) (by norm_num) (u-v) (p-q)
  rw [inner_add_left,inner_add_right,inner_add_right,norm_add_sq_real,norm_add_sq_real,
      hu,hv,hp,hq] at h
  rw [inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real,norm_sub_sq_real,
      hu,hv,hp,hq] at k
  linarith only [h,k,h₁,h₂,h₃]
end

section
namespace FifthLeg
variable (F : FifthLeg X D s t l x w p)
include F

lemma covered (K : FifthLeg X D s t l x z q)
    (h : 0.6 < inner ℝ (outVector x p) (outVector x q)) :
    dist w q = s ∨ dist z p = s := by
  by_contra! hn
  have h₁ := cross_product_lower (rfl : dist w z = dist w z) F.wp K.wp
    (F.cap_t F.wx K.hp (lt_of_le_of_ne (F.rest_limit (rim_sub F.hw) K.hp) hn.1))
    (F.cap_t K.wx F.hp (lt_of_le_of_ne (F.rest_limit (rim_sub K.hw) F.hp) hn.2))
  have h₂ := fifth_open F.norm_w K.norm_w F.norm_p K.norm_p F.cosine K.cosine h
  have h₃ : dist w z^2 ≤ 3.6*l^2 := by
    rw [F.squared K.xw]
    linarith only [mul_le_mul_of_nonneg_left h₂.le (sq_nonneg l)]
  have ht := F.tpos
  have h₄ : t-(s-l) < 0.06*t := by
    linarith only [F.tight_sep,F.height,F.width,F.toFiveRun.lower,F.pos]
  have h₅ : |dist x p-dist x q| ≤ 0.06*t := abs_le.mpr
    ⟨by linarith only [h₄,F.lower,K.upper],by linarith only [h₄,K.lower,F.upper]⟩
  have h₆ : dist p q^2 ≤ 0.81*t^2 := by
    have h₇ := along_eq x p q
    rw [← out_pair F.len K.len] at h₇
    have h₈ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h₅
    rw [sq_abs] at h₈
    linarith only [h₇,h₈,mul_le_mul F.upper K.upper K.len.le ht.le,
      mul_le_mul_of_nonneg_left h.le (mul_pos F.len K.len).le,sq_nonneg t]
  have hl := F.M.pos
  have h₉ := (sq_lt_sq₀ (by positivity) (by positivity)).mpr (F.margin.trans_le h₁)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₉
  linarith only [h₉,mul_le_mul h₃ h₆ (sq_nonneg _) (by positivity),sq_nonneg (t*l)]

lemma overlap (K : FifthLeg X D s t l x z q)
    (h : 0.6 < inner ℝ (outVector x p) (outVector x q)) :
    ∃ a ∈ X, dist w a = s ∧ dist z a = s := by
  rcases F.covered K h with k|k
  · exact ⟨q,K.hp,k,K.wp⟩
  exact ⟨p,F.hp,F.wp,k⟩

lemma some_pair (K : FifthLeg X D s t l x z q) (L : FifthLeg X D s t l x y a) :
    (∃ b ∈ X, dist w b = s ∧ dist z b = s) ∨ (∃ b ∈ X, dist w b = s ∧ dist y b = s) ∨
    (∃ b ∈ X, dist z b = s ∧ dist y b = s) := by
  rcases gram_close (unit_gram F.norm_p K.norm_p L.norm_p) (F.sweep K) (F.sweep L)
    (K.sweep L) with h|h|h
  · exact .inl (F.overlap K h)
  · exact .inr (.inl (F.overlap L h))
  exact .inr (.inr (K.overlap L h))

end FifthLeg
end

section
structure SymPair (p u v : Pt) : Prop where
  hp : ‖p‖ = 1
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  c : 0.78 ≤ inner ℝ u p
  he : inner ℝ u p = inner ℝ v p
  sep : inner ℝ u v ≤ 0.5

namespace SymPair
variable (F : SymPair p u v)
include F

lemma rev : SymPair p v u := ⟨F.hp,F.hv,F.hu,F.he ▸ F.c,F.he.symm,
    (real_inner_comm _ _).le.trans F.sep⟩

lemma double : 1+inner ℝ u v = 2*(inner ℝ u p)^2 := by
  have h := unit_gram F.hu F.hv F.hp
  rw [← F.he] at h
  apply mul_left_cancel₀ (show 1-inner ℝ u v ≠ 0 by linarith only [F.sep])
  linarith only [h]

lemma floor : 0.21 ≤ inner ℝ u v := by
  linarith only [F.double,(sq_le_sq₀ (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.78).trans F.c)).mpr F.c]

lemma top : (inner ℝ u p)^2 ≤ 0.75 := by linarith only [F.double,F.sep]

lemma reflected : u+v = (2*inner ℝ u p) • p := by
  rw [← sub_eq_zero,← norm_eq_zero]
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,norm_add_sq_real,F.hu,F.hv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    F.hp,real_inner_smul_right,inner_add_left,← F.he]
  linarith only [F.double]

lemma sum (q : Pt) : inner ℝ u q + inner ℝ v q = 2*inner ℝ u p * inner ℝ p q := by
  rw [← inner_add_left,F.reflected,real_inner_smul_left]

lemma peak (hq : ‖q‖ = 1) (hk : -0.21 < inner ℝ p q) :
    0.15 < inner ℝ u q ∨ 0.15 < inner ℝ v q := by
  by_contra! h
  have he := F.sum q
  have hc : inner ℝ u p ≤ 1 := by nlinarith only [F.top]
  have hc₀ : 0 ≤ inner ℝ u p := by linarith only [F.c]
  have hi : inner ℝ p q ≤ 0.21 := by
    by_contra! hi
    linarith only [he,h.1,h.2,mul_le_mul F.c hi.le (by norm_num) hc₀]
  have hh : |inner ℝ u q - inner ℝ u p * inner ℝ p q| ≤ 0.36 := by
    have := mul_le_mul_of_nonneg_left hk.le hc₀
    exact abs_le.mpr ⟨by linarith only [he,h.2,this,hc],by linarith only [h.1,this,hc]⟩
  have hs := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hh
  rw [sq_abs] at hs
  have hj : (inner ℝ p q)^2 ≤ 0.21^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hk.le)]
  have h₁ := unit_gram F.hu F.hp hq
  linarith only [h₁,hs,F.top,hj,sq_nonneg (inner ℝ u p*inner ℝ p q)]

end SymPair
end

section
namespace SymPair
variable (F : SymPair p u v) (K : SymPair q v w)
include F K

lemma outside (hu : inner ℝ u w ≤ 0.5) : inner ℝ u w ≤ -0.5 := by
  have h := unit_gram F.hu F.hv K.hv
  have h₁ : 0 ≤ inner ℝ u v := by linarith only [F.floor]
  have h₂ : 0 ≤ inner ℝ v w := by linarith only [K.floor]
  by_contra! k
  have hk : (inner ℝ u w)^2 ≤ 0.5^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr k.le)]
  have ht := (mul_le_mul F.sep K.sep h₂ (by norm_num))
  have hs := mul_lt_mul_of_pos_left k (mul_pos
    (show 0 < inner ℝ u v by linarith only [F.floor])
    (show 0 < inner ℝ v w by linarith only [K.floor]))
  linarith only [hk,h,ht,hs,(sq_le_sq₀ h₁ (by norm_num)).mpr F.sep,
    (sq_le_sq₀ h₂ (by norm_num)).mpr K.sep]

lemma opposite : 1+inner ℝ u w = 2*(inner ℝ p q)^2 := by
  have h := unit_gram F.hv F.hp K.hp
  have k := K.sum u
  rw [real_inner_comm u v,real_inner_comm u w,real_inner_comm u q] at k
  have hk := F.sum q
  rw [F.he] at hk
  have hh := F.double
  rw [F.he] at hh
  linarith only [hh,h,k,congrArg (fun m => inner ℝ v q*m) hk]

lemma apart (hu : inner ℝ u w ≤ 0.5) : inner ℝ p q ≤ 0.5 := by
  nlinarith only [F.outside K hu,F.opposite K]

end SymPair

namespace FifthLeg
variable (F : FifthLeg X D s t l x w p)
include F

lemma bisects (K : FifthLeg X D s t l x z p) (hn : w ≠ z) :
    SymPair (outVector x p) (-outVector x w) (-outVector x z) := by
  refine ⟨F.norm_p,F.norm_w,K.norm_w,F.cosine,?_,F.near K.hw K.xw hn⟩
  have h₁ := along_eq x w p
  have h₂ := along_eq x z p
  rw [← out_pair (F.xw.symm ▸ F.M.pos) F.len,F.xw,F.wp] at h₁
  rw [← out_pair (K.xw.symm ▸ K.M.pos) K.len,K.xw,K.wp] at h₂
  rw [inner_neg_left,inner_neg_left]
  apply mul_left_cancel₀ (mul_pos F.M.pos F.len).ne'
  linarith only [h₁,h₂]

lemma takes (K : FifthLeg X D s t l x y q)
    (h : 0.15 < inner ℝ (-outVector x w) (outVector x q)) : dist w q = s := by
  apply F.next F.wx K.hp (F.rest_limit (rim_sub F.hw) K.hp)
  have hw : 0 < dist x w := by rw [F.xw];exact F.M.pos
  have h₀ := mul_lt_mul_of_pos_left h (mul_pos hw K.len)
  rw [inner_neg_left,mul_neg,out_pair hw K.len,F.xw] at h₀
  have h₁ := along_eq x w q
  rw [F.xw] at h₁
  have hs : 0 < s-l := by linarith only [F.depth,F.pos]
  apply (sq_lt_sq₀ F.tpos.le dist_nonneg).mp
  linarith only [h₀,h₁,(sq_le_sq₀ hs.le K.len.le).mpr K.lower,
    mul_le_mul_of_nonneg_left K.lower F.M.pos.le,F.reserve,
    mul_pos F.positive F.M.pos,sq_nonneg l]

lemma attaches (K : FifthLeg X D s t l x z p) (hn : w ≠ z) (N : FifthLeg X D s t l x y q) :
    dist w q = s ∨ dist z q = s := by
  rcases (F.bisects K hn).peak N.norm_p (F.sweep N) with h|h
  · exact .inl (F.takes N h)
  exact .inr (K.takes N h)

end FifthLeg
end

section
def longCorners (X : Finset Pt) (D s l : ℝ) :=
  (rim X D s \ simpleRim X D s).filter fun w =>
    ∃ p ∈ rimOwners X D s, ∃ q ∈ rimOwners X D s,
      dist w p = s ∧ dist w q = s ∧ s-l ≤ dist p q

structure FifthTrio (X : Finset Pt) (D s t l : ℝ) (x y w z p q : Pt) : Prop
    extends FiveMin X D s t l where
  A : FifthLeg X D s t l x y p
  B : FifthLeg X D s t l x w p
  C : FifthLeg X D s t l x w q
  Lz : FifthLeg X D s t l x z q
  nw : y ≠ w
  nz : w ≠ z
  nyz : y ≠ z

namespace FifthTrio
variable (F : FifthTrio X D s t l x y w z p q)
include F

lemma rev : FifthTrio X D s t l x z w y q p :=
  ⟨F.toFiveMin,F.Lz,F.C,F.B,F.A,F.nz.symm,F.nw.symm,F.nyz.symm⟩

lemma far : s-l ≤ dist p q := by
  have h := (F.A.bisects F.B F.nw).apart (F.C.bisects F.Lz F.nz)
    (F.A.near F.Lz.hw F.Lz.xw F.nyz)
  have hd := along_eq x p q
  rw [← out_pair F.A.len F.C.len] at hd
  have hs : 0 < s-l := by linarith only [F.pos,F.depth]
  apply (sq_le_sq₀ hs.le dist_nonneg).mp
  linarith only [hd,sq_nonneg (dist x p - dist x q),
    mul_le_mul_of_nonneg_left h (mul_pos F.A.len F.C.len).le,
    mul_le_mul F.A.lower F.C.lower hs.le F.A.len.le]

lemma simple (ha : a ∈ X) (hya : dist y a = s) : a = p := by
  have H : FifthLeg X D s t l x y a := ⟨F.toFiveMin,F.A.hx,F.A.hw,ha,F.A.xw,hya⟩
  rcases F.C.attaches F.Lz F.nz H with hw|hz
  · exact F.long_unique F.strong_ratio F.A.wx F.B.wx ha F.A.hp F.nw
      ((dist_comm _ _).trans hya) ((dist_comm _ _).trans hw)
      ((dist_comm _ _).trans F.A.wp) ((dist_comm _ _).trans F.B.wp)
  have Z : FifthLeg X D s t l x z a := ⟨F.toFiveMin,F.A.hx,F.Lz.hw,ha,F.Lz.xw,hz⟩
  have h := (F.A.bisects F.B F.nw).outside (F.C.bisects F.Lz F.nz)
    (F.A.near F.Lz.hw F.Lz.xw F.nyz)
  linarith only [h,(H.bisects Z F.nyz).floor]

lemma owner : p ∈ rimOwners X D s := by
  have hy : y ∈ simpleRim X D s := by
    refine mem_filter.mpr ⟨F.A.hw,card_le_one.mpr ?_⟩
    intro a ha b hb
    exact (F.simple (shell_sub ha) (mem_shell.mp ha).2).trans
      (F.simple (shell_sub hb) (mem_shell.mp hb).2).symm
  exact mem_linked.mpr ⟨F.A.hp,y,hy,(dist_comm _ _).trans F.A.wp⟩

lemma long : w ∈ longCorners X D s l := by
  have hn : p ≠ q := dist_pos.mp (lt_of_lt_of_le
    (by linarith only [F.depth,F.pos]) F.far)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨F.B.hw,?_⟩,p,F.owner,q,F.rev.owner,F.B.wp,F.C.wp,F.far⟩
  intro h
  exact hn (card_le_one.mp (mem_filter.mp h).2 p (mem_shell.mpr ⟨F.B.hp,F.B.wp⟩) q
    (mem_shell.mpr ⟨F.C.hp,F.C.wp⟩))

end FifthTrio
end

section
namespace FifthLeg
variable (F : FifthLeg X D s t l x w p)
include F

lemma change_owner (ha : a ∈ X) (hwa : dist w a = s) :
    FifthLeg X D s t l x w a := ⟨F.toFiveMin,F.hx,F.hw,ha,F.xw,hwa⟩

lemma force_long (H : FifthLeg X D s t l x z q) (K : FifthLeg X D s t l x y b)
    (hn : w ≠ z) (hm : w ≠ y) (hi : z ≠ y)
    (h : ∃ a ∈ X, dist w a = s ∧ dist z a = s)
    (hw : w ∉ longCorners X D s l) (hz : z ∉ longCorners X D s l) : False := by
  obtain ⟨a,ha,hwa,hza⟩ := h
  have W := F.change_owner ha hwa
  have Z := H.change_owner ha hza
  rcases W.attaches Z hn K with j|j
  · exact hw (show FifthTrio X D s t l x z w y a b from
      ⟨F.toFiveMin,Z,W,W.change_owner K.hp j,K,hn.symm,hm,hi⟩).long
  exact hz (show FifthTrio X D s t l x w z y a b from
    ⟨F.toFiveMin,W,Z,Z.change_owner K.hp j,K,hn,hi,hm⟩).long

end FifthLeg
end

section
namespace FiveMin
variable (G : FiveMin X D s t l)
include G

lemma sparse (hx : x ∈ unused X D s) :
    (shell (rim X D s \ longCorners X D s l) x l).card ≤ 2 := by
  by_contra! h
  obtain ⟨w,hw,z,hz,y,hy,hn,hm,hi⟩ := choose_three h
  obtain ⟨p,F⟩ := G.leg hx (shell_mono sdiff_subset hw)
  obtain ⟨q,H⟩ := G.leg hx (shell_mono sdiff_subset hz)
  obtain ⟨a,K⟩ := G.leg hx (shell_mono sdiff_subset hy)
  have hw := (mem_sdiff.mp (shell_sub hw)).2
  have hz := (mem_sdiff.mp (shell_sub hz)).2
  have hy := (mem_sdiff.mp (shell_sub hy)).2
  rcases F.some_pair H K with h|h|h
  · exact F.force_long H K hn hm hi h hw hz
  · exact F.force_long K H hm hn hi.symm h hw hy
  exact H.force_long K F hi hn.symm hm.symm h hz hy

lemma twin (hp : p ∈ X) (hwp : dist w p = s)
    (hx : x ∈ shell (unused X D s) w l) (hy : y ∈ shell (unused X D s) w l) (hn : x ≠ y) :
    dist x p = t ∧ (s^2-t^2+l^2)^2 = 3*s^2*l^2 := by
  obtain ⟨hx,hx'⟩ := mem_shell.mp hx
  obtain ⟨hy,hy'⟩ := mem_shell.mp hy
  have h₁ := along_eq w p x
  have h₂ := along_eq w p y
  rw [hwp,hx',dist_comm p x] at h₁
  rw [hwp,hy',dist_comm p y] at h₂
  have hp₁ := G.unused_le hx hp
  have hp₂ := G.unused_le hy hp
  have h₃ : s^2-t^2+l^2 ≤ along w p x + along w p y := by
    linarith only [h₁,h₂,sq_cap hp₁,sq_cap hp₂]
  have hl := G.M.pos
  have hs := G.positive
  have he : 0 ≤ √3*s*l := by positivity
  have h₄ := (sq_le_sq₀ he (he.trans G.sharp_q)).mpr G.sharp_q
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₄
  have h₅ : (along w p x + along w p y)^2 ≤ 3*s^2*l^2 := by
    linarith only [cone_sq hwp hx' hy',mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hl.le dist_nonneg).mpr (G.M.le (unused_subset hx) (unused_subset hy) hn)) (sq_nonneg s)]
  have h₆ : s^2-t^2+l^2 = along w p x + along w p y := h₃.antisymm
    (le_of_sq_le_sq (h₅.trans h₄) (he.trans G.sharp_q))
  rw [← h₆] at h₅
  exact ⟨hp₁.antisymm (le_of_sq_le_sq (by linarith only [h₁,h₂,h₆,sq_cap hp₂]) dist_nonneg),
    h₅.antisymm h₄⟩

lemma one (hw : w ∈ longCorners X D s l) : (shell (unused X D s) w l).card ≤ 1 := by
  obtain ⟨hw,p,hp,q,hq,hwp,hwq,h⟩ := mem_filter.mp hw
  have hp := linked_sub hp
  have hq := linked_sub hq
  refine card_le_one.mpr ?_
  intro x hx y hy
  by_contra hn
  have h₁ := G.twin hp hwp hx hy hn
  have h₂ := G.twin hq hwq hx hy hn
  have h₃ := G.joined_short (rim_sub (mem_sdiff.mp hw).1) hp hq hwp hwq
  have h₄ := corner_sq (dist_pos.mp (lt_of_lt_of_le
    (by linarith only [G.depth,G.pos]) h))
    (ne_of_length (mem_shell.mp hx).2 G.M.pos) hwp hwq h₁.1 h₂.1
  rw [(mem_shell.mp hx).2] at h₄
  linarith only [h₄,h₁.2,mul_lt_mul_of_pos_right
    ((sq_lt_sq₀ dist_nonneg G.positive.le).mpr (h₃.trans_lt G.lt)) (sq_pos_of_pos G.M.pos)]

lemma charge : betweenCount (unused X D s) (rim X D s) l ≤
    2*(unused X D s).card + (longCorners X D s l).card := by
  rw [between_comm,between_sum _ _ _ l
    (show longCorners X D s l ⊆ rim X D s from filter_subset _ _ |>.trans sdiff_subset),
    between_comm (rim X D s \ longCorners X D s l)]
  have := bound_between (fun _ hx => G.sparse hx)
  have := bound_between (fun _ hw => G.one hw)
  omega

end FiveMin
end

section
lemma FixedCorner.neighbor_cases (F : FixedCorner X D s a b c z) (hp : p ∈ X) (hpz : dist z p = s) :
    p = b ∨ p = c := by
  by_contra! hn
  have h : ({p,b,c} : Finset Pt) ⊆ shell X z s :=
    insert_subset_iff.mpr
      ⟨mem_shell.mpr ⟨hp,hpz⟩,insert_subset_iff.mpr
        ⟨mem_shell.mpr ⟨F.xb,F.zb⟩,singleton_subset_iff.mpr (mem_shell.mpr ⟨F.xc,F.zc⟩)⟩⟩
  have hh := card_le_card h
  simp [F.support_size,hn.1,hn.2,F.ne] at hh

lemma long_multi : longCorners X D s l ⊆ rim X D s \ simpleRim X D s := filter_subset _ _

namespace FiveMin
variable (G : FiveMin X D s t l)
include G

lemma near_short (F : FixedCorner X D s a p q w) (h : dist a w = l) : dist p q < s-l := by
  obtain ⟨b,hb⟩ := G.needs_claim
  obtain ⟨u,v,c,d,z,y,H⟩ := G.full_claim hb
  have K := (H.trapezoid_path G.toLocalRay).apex (t:=s-l)
    (H.local_chords G.toLocalRay).symm H.L.cap_bc H.ua
    (by linarith only [G.lower,G.pos]) (by linarith only [G.depth,G.pos])
    (by linarith only [G.width,G.lower,G.pos])
  obtain ⟨r,hr,hr₀,hr₁,hr₂,_⟩ := H.L.height_param
  obtain ⟨j,hj,hj₀,hj₁,hj₂,_⟩ := F.height_param
  rw [h] at hj₂
  have hk := G.M.le H.L.xa H.L.xz H.L.az
  have he : r ≤ j := by
    apply le_of_mul_le_mul_right _ G.M.pos
    linarith only [hr₂,hj₂,mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 2*r-l-dist u z by linarith only [hr₀,hk])]
  exact lt_of_le_of_lt (le_of_sq_le_sq (by
    linarith only [hr₁,hj₁,(sq_le_sq₀ hr.le hj.le).mpr he]) dist_nonneg) K

lemma not_long (hw : w ∈ nearCorners X D s l) :
    w ∉ longCorners X D s l := by
  obtain ⟨_,a,b,c,F,h⟩ := mem_filter.mp hw
  intro k
  obtain ⟨_,p,hp,q,hq,hwp,hwq,he⟩ := mem_filter.mp k
  have hn := G.near_short F h
  rcases F.neighbor_cases (linked_sub hp) hwp with rfl|rfl <;>
    rcases F.neighbor_cases (linked_sub hq) hwq with rfl|rfl
  · rw [dist_self] at he;linarith only [G.pos,G.depth,he]
  · exact hn.not_ge he
  · exact hn.not_ge (he.trans_eq (dist_comm _ _))
  · rw [dist_self] at he;linarith only [G.pos,G.depth,he]

lemma joint_count : (nearHubs X D l).card + (longCorners X D s l).card ≤
    (rim X D s \ simpleRim X D s).card := by
  have hh : Disjoint (nearCorners X D s l) (longCorners X D s l) :=
    disjoint_left.mpr (fun _ h => G.not_long h)
  have h := card_le_card (union_subset near_multi long_multi :
    nearCorners X D s l ∪ longCorners X D s l ⊆ rim X D s \ simpleRim X D s)
  rw [card_union_of_disjoint hh] at h
  exact (Nat.add_le_add_right G.near_marks _).trans h

end FiveMin
end

section
namespace FiveMin
variable (G : FiveMin X D s t l)
include G

lemma bank :
    8 + (rim X D s \ simpleRim X D s).card + (otherOwners X D s).card ≤
      distMult (unused X D s) l + 4 + (nearHubs X D l).card + (longCorners X D s l).card := by
  have := G.mass
  have := G.charge
  have := G.four
  omega

lemma four_eq : (unused X D s).card = 4 := by
  have := G.four
  have := G.joint_count
  have := G.bank
  have h := mult_all (W:=unused X D s) l
  by_contra hn
  have hh := (Nat.choose_le_choose 2
    (show (unused X D s).card ≤ 3 by omega)).trans (show Nat.choose 3 2 ≤ 3 by decide)
  omega

lemma pair_limit : distMult (unused X D s) l ≤ 5 := by
  have := mult_four G.M.pos G.four_eq.le
  rw [G.four_eq] at this
  exact this

lemma full_count : (active X D).card = 7 := by
  have := G.pins
  have := G.four_eq
  have := G.four
  omega

lemma full : spine X D = active X D := eq_of_subset_of_card_le spine_sub
  (by rw [G.seven,G.full_count])

lemma paid : (otherOwners X D s).card ≤ 1 := by
  have := G.bank
  have := G.pair_limit
  have := G.joint_count
  omega

lemma lower_count : 6 ≤ (rim X D s \ simpleRim X D s).card := by
  have := G.multi_floor (by norm_num : (1:ℝ)^2=1)
  have := G.four_eq
  have := G.no_pair
  have := G.connected
  omega

lemma near_count : (nearHubs X D l).card ≤ 5 := (card_le_card
  (show nearHubs X D l ⊆ hubs X D from linked_sub)).trans G.hh.le

lemma tight (h : (longCorners X D s l).card ≤ (otherOwners X D s).card) :
    (nearHubs X D l).card = 5 ∧ distMult (active X D) s = 6 := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := G.bank
  have := G.pair_limit
  have := G.near_count
  have := G.multi_floor he
  have := G.four_eq
  have := G.no_pair
  have := G.connected
  have := G.hub_edges
  have := G.hh
  have := G.open_count he
  have := G.vv_limit he
  unfold missVV at *
  omega

lemma paid_eq (h : (otherOwners X D s).Nonempty) :
    (otherOwners X D s).card = 1 ∧
    (rim X D s \ simpleRim X D s).card = (nearHubs X D l).card + (longCorners X D s l).card := by
  have := card_pos.mpr h
  have := G.paid
  have := G.bank
  have := G.pair_limit
  have := G.joint_count
  omega

lemma paid_cover (h : (otherOwners X D s).Nonempty) :
    rim X D s \ simpleRim X D s = nearCorners X D s l ∪ longCorners X D s l := by
  symm
  apply eq_of_subset_of_card_le (union_subset near_multi long_multi)
  rw [card_union_of_disjoint (disjoint_left.mpr (fun _ hx => G.not_long hx)),(G.paid_eq h).2]
  exact Nat.add_le_add_right G.near_marks _

end FiveMin
end

section
structure FifthEven (X : Finset Pt) (D s t l : ℝ) : Prop extends FiveMin X D s t l where
  paid_all : (longCorners X D s l).card ≤ (otherOwners X D s).card

lemma FifthEven.start (G : FifthEven X D s t l) : ∃ a, Strand (active X D) D a := by
  have hv := G.full_count
  have he : distMult X D = 6 := by
    have := G.component_edges
    have := G.connected
    omega
  obtain ⟨a,ha,h⟩ := G.toBad.forest (active X D) active_sub (card_pos.mp (by omega))
  refine ⟨a,G.toBad.forest.subset active_sub,G.pos,by rw [active_eq,he,hv],?_,ha,h⟩
  exact fun x hx => (by rw [← G.full];exact G.spine_two (active_sub hx))

lemma FifthEven.ends (G : FifthEven X D s t l) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hc : c ∈ active X D) (hn : b ≠ c) (hab : dist a b = D) (hac : dist a c = D) :
    FanEnds X D s a b c := by
  have he := G.spine_neighbors (active_sub ha)
  rw [G.full] at he
  exact ⟨G.toTop,hub_of (active_sub ha) (active_sub hb) (active_sub hc) hn hab hac,
    he ▸ mem_shell.mpr ⟨hb,hab⟩,he ▸ mem_shell.mpr ⟨hc,hac⟩,hn⟩

lemma FifthEven.near_angle (G : FifthEven X D s t l) (ha : a ∈ nearHubs X D l)
    (hu : u ∈ nearHubs X D l) : fanAngle (active X D) a = fanAngle (active X D) u := by
  obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨hu,w,hw,huw⟩ := mem_linked.mp hu
  obtain ⟨b,c,_,_,F⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  obtain ⟨v,y,_,_,H⟩ := G.fan_ends hu (show (1:ℝ)^2=1 by norm_num)
  have M := G.shortest_corner F hz haz
  have N := G.shortest_corner H hw huw
  have h := corner_sq M.ne M.az M.ab M.ac M.zb M.zc
  have k := corner_sq N.ne N.az N.ab N.ac N.zb N.zc
  rw [haz] at h
  rw [huw] at k
  apply F.angle_eq H
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  apply mul_right_cancel₀ (sq_pos_of_pos G.M.pos).ne'
  linarith only [h,k]

namespace FifthEven
variable (G : FifthEven X D s t l)
include G

lemma marked : hubs X D ⊆ nearHubs X D l :=
  (eq_of_subset_of_card_le (show nearHubs X D l ⊆ hubs X D from linked_sub)
    (by rw [G.hh,(G.tight G.paid_all).1])).symm.subset

lemma some_edge : ∃ a b x y, FanEdge X D s a b x y :=
  G.some_fan_edge (by rw [G.connected,(G.tight G.paid_all).2];decide)

lemma chord (F : FanEnds X D s a b c) (K : FanEnds X D s u v w) :
    dist b c = dist v w := by
  rw [F.chord_eq,K.chord_eq,G.near_angle (G.marked F.vu) (G.marked K.vu)]

lemma bend_const (F : FanEdge X D r a b x y) (hu : u ∈ hubs X D) :
    bend a b x = fanAngle (active X D) u := by
  have H := G.ends (hubs_pin F.hub) (hubs_pin F.swap.hub) (mem_pin' F.ha F.hx F.ax)
    F.xb.symm F.ab F.ax
  exact H.angle.symm.trans (G.near_angle (G.marked F.hub) (G.marked hu))

lemma triple (F : FanEdge X D r a b x y) : r = s := by
  obtain ⟨u,v,z,w,K⟩ := G.some_edge
  have h₁ := F.length G.toTop
  have h₂ := K.length G.toTop
  rw [G.bend_const F F.hub,G.bend_const F.swap F.hub] at h₁
  rw [G.bend_const K F.hub,G.bend_const K.swap F.hub] at h₂
  exact (sq_eq_sq₀ (F.positive G.toTop).le G.positive.le).mp (h₁.trans h₂.symm)

lemma double (F : FanEnds X D s a b c) : dist b c < s :=
  (G.short_end F.xu F.xa F.xc F.ua F.uc).trans_lt G.lt

lemma paired (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hd : d ∈ active X D) (hn : a ≠ d)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hac : dist a c = s) (hbd : dist b d = s) :
    dist a d * dist b c = D^2-s^2 := by
  have hk : dist a d ≤ s := by
    apply G.cap _ (active_sub ha) _ (active_sub hd)
    intro h
    exact (G.double (G.ends ha hb hd (ne_of_length hbd G.positive) hab h)).ne hbd
  have hl : dist b c ≤ s := by
    apply G.cap _ (active_sub hb) _ (active_sub hc)
    intro h
    exact (G.double (G.ends hb ha hc (ne_of_length hac G.positive) ((dist_comm _ _).trans hab) h)).ne hac
  exact (show PairedGap D s a d b c from
    ⟨G.positive,G.gap,hn,hab,(dist_comm _ _).trans hcd,hac,(dist_comm _ _).trans hbd,hk,hl⟩).product

lemma five (F : FanEnds X D s a b c) (hx : x ∈ active X D) (hcx : dist c x = s) :
    dist b x ≠ s := by
  obtain ⟨_,z,hz,haz⟩ := mem_linked.mp (G.marked F.vu)
  have K := G.shortest_corner F hz haz
  intro hbx
  exact active_ne_rest hx hz (G.long_unique G.strong_ratio F.xa F.xc (active_sub hx) K.xz F.ne
    ((dist_comm _ _).trans hbx) ((dist_comm _ _).trans hcx) K.zb K.zc)

end FifthEven
end

section
set_option maxHeartbeats 600000 in
theorem FifthEven.impossible (G : FifthEven X D s t l) : False := by
  have hv := G.full_count
  have hm := (G.tight G.paid_all).2
  obtain ⟨a,S⟩ := G.start
  obtain ⟨b,c,d,p,q,u,H,ha,hb,hc,hd,hp,hq,hu,eab,ebc,ecd,edp,epq,equ,
    nab,nac,nad,nap,naq,nau,nbc,nbd,nbp,nbq,nbu,ncd,ncp,ncq,ncu,ndp,ndq,ndu,npq,npu,nqu⟩ := S.seven hv
  have F0 := G.ends hb ha hc nac ((dist_comm _ _).trans eab) ebc
  have F1 := G.ends hc hb hd nbd ((dist_comm _ _).trans ebc) ecd
  have F2 := G.ends hd hc hp ncp ((dist_comm _ _).trans ecd) edp
  have F3 := G.ends hp hd hq ndq ((dist_comm _ _).trans edp) epq
  have F4 := G.ends hq hp hu npu ((dist_comm _ _).trans epq) equ
  have tad : dist a d = s :=
    G.triple (show FanEdge X D (dist a d) b c a d from
      ⟨F0.xu,F0.xc,F0.xa,F1.xc,F0.uc,F0.ua,F1.uc,rfl,F0.ne,F1.ne.symm⟩)
  have tbp : dist b p = s :=
    G.triple (show FanEdge X D (dist b p) c d b p from
      ⟨F1.xu,F1.xc,F1.xa,F2.xc,F1.uc,F1.ua,F2.uc,rfl,F1.ne,F2.ne.symm⟩)
  have tcq : dist c q = s :=
    G.triple (show FanEdge X D (dist c q) d p c q from
      ⟨F2.xu,F2.xc,F2.xa,F3.xc,F2.uc,F2.ua,F3.uc,rfl,F2.ne,F3.ne.symm⟩)
  have tdu : dist d u = s :=
    G.triple (show FanEdge X D (dist d u) p q d u from
      ⟨F3.xu,F3.xc,F3.xa,F4.xc,F3.uc,F3.ua,F4.uc,rfl,F3.ne,F4.ne.symm⟩)
  have h₀ := G.paired ha hb hd hp nap eab edp tad tbp
  have h₁ := G.paired hb hc hp hq nbq ebc epq tbp tcq
  have h₂ := G.paired hc hd hq hu ncu ecd equ tcq tdu
  rw [G.chord F2 F1] at h₁
  rw [G.chord F3 F1] at h₂
  have k₁ := mul_right_cancel₀ (dist_pos.mpr nbd).ne' (h₁.trans h₀.symm)
  have k₂ := mul_right_cancel₀ (dist_pos.mpr nbd).ne' (h₂.trans h₀.symm)
  rw [H] at hm
  exact seven_frequency G.positive
    nab nac nad nap naq nau nbc nbd nbp nbq nbu ncd ncp ncq ncu ndp ndq ndu npq npu nqu
    (eab.trans_ne G.gap.ne')
    (G.double F0).ne
    (G.five F0 hq tcq)
    (ebc.trans_ne G.gap.ne')
    (G.double F1).ne
    (G.five F1 hu tdu)
    (ecd.trans_ne G.gap.ne')
    (G.double F2).ne
    (edp.trans_ne G.gap.ne')
    (G.double F3).ne
    (epq.trans_ne G.gap.ne')
    (G.double F4).ne
    (equ.trans_ne G.gap.ne')
    tad tbp tcq tdu k₁ k₂ hm

lemma FiveMin.strict_count (G : FiveMin X D s t l) :
    (otherOwners X D s).card < (longCorners X D s l).card :=
  lt_of_not_ge fun h => (show FifthEven X D s t l from ⟨G,h⟩).impossible
end

section
namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F

lemma pins_jump (J : Jump (active X D) e b x y z) : x = u := by
  have hb := F.on_seam ((F.seam_outer F.vb).mpr J.seam) F.F0.vu
  rw [F.directions] at hb
  simp [F.nbq] at hb
  subst y
  have hx := J.edge.right
  rcases F.hub_or hx ((F.base_outer hx).mpr J.finish.toBase) F.no_pair with k|k
  · have h := F.on_seam ((F.seam_outer hx).mpr J.rev.seam) k
    rw [F.directions] at h
    simp [J.edge.ne.symm] at h
    exact (J.front.skew (h.1.symm ▸ F.next_q J.seam)).elim
  have h := F.on_seam ((F.seam_outer J.finish.right).mpr J.rev.swap.seam) k
  rw [F.directions] at h
  simp [J.across.ac.symm] at h
  exact h.2

variable (G : FiveMin X D s t l)
include G

lemma at_b (hw : w ∈ rest X D) (hx : x ∈ active X D) (hne : b ≠ x) (hxu : x ≠ u)
    (hwb : dist w b = s) (hwx : dist w x = s) :
    FixedCorner X D s c b x w ∧ x = d := by
  have h : ∃ y ∈ active X D, dist y b = D ∧ dist y x = D := by
    obtain ⟨_,S⟩ := F.join_s hw F.vb hx hne hwb hwx
    rcases S.fan_or_step with ⟨y,L,K⟩|L
    · exact ⟨y,L.left,F.base_pin L,F.base_pin K⟩
    rcases F.pins_paired.shared L with ⟨y,L,K⟩|⟨_,_,J⟩
    · exact ⟨y,L.right,F.base_pin L.toBase.flip,F.base_pin K.toBase.flip⟩
    exact (hxu (F.pins_jump J)).elim
  obtain ⟨y,hy,hyb,hyx⟩ := h
  have hc : y = c := by
    have h := F.spine_neighbors F.xb
    rw [G.full] at h
    have H := F.F0.cases (h ▸ mem_shell.mpr ⟨hy,(dist_comm _ _).trans hyb⟩)
    rcases H with rfl|k
    · exact (hne (tipsD_unique F.tip F.xb (active_sub hx) hyb hyx)).elim
    exact k
  subst y
  have h := F.spine_neighbors F.xc
  rw [G.full] at h
  exact ⟨⟨F.toTop,F.xc,F.xb,active_sub hx,hne,hyb,hyx,hw,hwb,hwx⟩,
    (F.F1.cases (h ▸ mem_shell.mpr ⟨hx,hyx⟩)).resolve_left hne.symm⟩

lemma no_pair_owner (hw : w ∈ rest X D) (hwb : dist w b = s) (hwq : dist w q = s) :
    False := F.ndq (F.at_b G hw F.vq F.nbq F.nqu hwb hwq).2.symm

lemma owner_cases (hx : x ∈ rimOwners X D s) : x = b ∨ x = q ∨ x ∈ otherOwners X D s := by
  by_cases h : x ∈ linked (active X D) (tipsD X D) D
  · obtain ⟨_,y,hy,hxy⟩ := mem_linked.mp h
    have h := tipsD_sub hy
    rw [← G.full,F.spine_eq] at h
    have hn := (mem_sdiff.mp hy).2
    rw [F.hubs_set] at hn
    simp only [mem_insert,mem_singleton,not_or] at h hn
    have hk : y = a ∨ y = u := by tauto
    rcases hk with rfl|rfl
    · exact .inl (tipsD_unique F.tip (linked_sub hx) F.xb ((dist_comm _ _).trans hxy) F.eab)
    exact .inr (.inl (tipsD_unique F.rev.tip (linked_sub hx) F.xq
      ((dist_comm _ _).trans hxy) ((dist_comm _ _).trans F.equ)))
  exact .inr (.inr (mem_sdiff.mpr ⟨hx,h⟩))

end PathFive
end

section
namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F
variable (G : FiveMin X D s t l)
include G

omit G in
lemma not_other (hx : x ∈ otherOwners X D s) : x ≠ b := by
  rintro rfl
  exact (mem_sdiff.mp hx).2 (mem_linked.mpr ⟨F.vb,a,F.tip,F.F0.ua⟩)

lemma long_owner (hw : w ∈ longCorners X D s l) :
    ∃ i ∈ otherOwners X D s, dist w i = s ∧ (dist w b = s ∨ dist w q = s) := by
  obtain ⟨hw,i,hi,j,hj,hwi,hwj,hij⟩ := mem_filter.mp hw
  have hr := rim_sub (mem_sdiff.mp hw).1
  have hn : i ≠ j := dist_pos.mp (lt_of_lt_of_le (by linarith only [G.pos,G.depth]) hij)
  rcases F.owner_cases G hi with rfl|rfl|k <;> rcases F.owner_cases G hj with rfl|rfl|m
  · exact (hn rfl).elim
  · exact (F.no_pair_owner G hr hwi hwj).elim
  · exact ⟨j,m,hwj,.inl hwi⟩
  · exact (F.no_pair_owner G hr hwj hwi).elim
  · exact (hn rfl).elim
  · exact ⟨j,m,hwj,.inr hwi⟩
  · exact ⟨i,k,hwi,.inl hwj⟩
  · exact ⟨i,k,hwi,.inr hwj⟩
  exact (hn (card_le_one.mp G.paid i k j m)).elim

lemma every_long (hi : i ∈ otherOwners X D s) (hw : w ∈ longCorners X D s l) :
    dist w i = s ∧ (dist w b = s ∨ dist w q = s) := by
  obtain ⟨j,hj,h⟩ := F.long_owner G hw
  rwa [card_le_one.mp G.paid j hj i hi] at h

lemma long_pin (hi : i ∈ otherOwners X D s) (hw : w ∈ longCorners X D s l) :
    i ∈ active X D := by
  by_contra hn
  have h := (F.every_long G hi hw).1
  have hw' := long_multi hw
  have hwr := rim_sub (mem_sdiff.mp hw').1
  obtain ⟨xi,y,hy,hiy⟩ := mem_linked.mp (mem_sdiff.mp hi).1
  have he : i ∈ innerEnds X D s := mem_pin (mem_rest.mpr ⟨xi,hn⟩) hwr ((dist_comm _ _).trans h)
  have hh : i ∈ rim X D s \ simpleRim X D s := by
    refine mem_sdiff.mpr ⟨inner_sub he,fun k => ?_⟩
    have e := card_le_one.mp (mem_filter.mp k).2 y (mem_shell.mpr ⟨simple_X hy,hiy⟩)
      w (mem_shell.mpr ⟨rest_sub hwr,(dist_comm _ _).trans h⟩)
    exact (mem_sdiff.mp hw').2 (e ▸ hy)
  rw [G.paid_cover ⟨i,hi⟩,mem_union] at hh
  rcases hh with k|k
  · obtain ⟨_,_,_,_,H,_⟩ := mem_filter.mp k
    exact (mem_sdiff.mp H.yz).2 he
  exact (ne_of_length (F.every_long G hi k).1 G.positive) rfl

lemma exists_long (hi : i ∈ otherOwners X D s) :
    ∃ w ∈ longCorners X D s l, dist w b = s := by
  by_contra! k
  have h : (longCorners X D s l).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hxi,hxq⟩ := F.every_long G hi hx
    obtain ⟨hyi,hyq⟩ := F.every_long G hi hy
    exact F.long_unique F.strong_ratio (linked_sub (mem_sdiff.mp hi).1) F.xq
      (rim_subset (mem_sdiff.mp (long_multi hx)).1) (rim_subset (mem_sdiff.mp (long_multi hy)).1)
      (F.rev.not_other hi) hxi (hxq.resolve_left (k x hx)) hyi (hyq.resolve_left (k y hy))
  have := (G.paid_eq ⟨i,hi⟩).1
  have := G.strict_count
  omega

end PathFive
end

section
namespace PathFive
variable (F : PathFive X D s t a b c d p q u)
include F
variable (G : FiveMin X D s t l)
include G

lemma fixed_long (hi : i ∈ otherOwners X D s) (hx : x ∈ longCorners X D s l)
    (hxb : dist x b = s) : FixedCorner X D s c b i x := by
  have he := (F.every_long G hi hx).1
  obtain ⟨y,hy,hyq⟩ := F.rev.exists_long G hi
  have hnu : i ≠ u := by
    intro h
    subst i
    exact F.no_both (rim_sub (mem_sdiff.mp (long_multi hy)).1) F.xq F.xu F.equ hyq
      (F.every_long G hi hy).1
  exact (F.at_b G (rim_sub (mem_sdiff.mp (long_multi hx)).1) (F.long_pin G hi hx)
    (F.not_other hi).symm hnu hxb he).1

lemma exclude_c (hi : i ∈ otherOwners X D s) : c ∉ nearHubs X D l := by
  obtain ⟨x,hx,hxb⟩ := F.exists_long G hi
  have H := F.fixed_long G hi hx hxb
  intro h
  obtain ⟨_,z,hz,hcz⟩ := mem_linked.mp h
  have N := G.shortest_corner F.F1 hz hcz
  have he := H.unique N
  subst z
  exact G.not_long (mem_filter.mpr ⟨N.wz,c,b,d,N,hcz⟩) hx

lemma end_count (hi : i ∈ otherOwners X D s) :
    (nearHubs X D l).card ≤ 3 ∧ (longCorners X D s l).card ≤ 2 := by
  constructor
  · have h : nearHubs X D l ⊆ {b,d,q} := by
      intro j hj
      have he : j ∈ hubs X D := linked_sub hj
      rw [F.hubs_set] at he
      have k : j ≠ c := by rintro rfl;exact F.exclude_c G hi hj
      have m : j ≠ p := by rintro rfl;exact F.rev.exclude_c G hi hj
      simp only [mem_insert,mem_singleton] at he ⊢
      tauto
    exact (card_le_card h).trans (by simp [F.nbd,F.nbq,F.ndq])
  obtain ⟨x,hx,hxb⟩ := F.exists_long G hi
  obtain ⟨y,hy,hyq⟩ := F.rev.exists_long G hi
  have h : longCorners X D s l ⊆ {x,y} := by
    intro w hw
    rw [mem_insert,mem_singleton]
    rcases (F.every_long G hi hw).2 with k|k
    · exact .inl ((F.fixed_long G hi hw k).unique (F.fixed_long G hi hx hxb))
    exact .inr ((F.rev.fixed_long G hi hw k).unique (F.rev.fixed_long G hi hy hyq))
  exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp))

lemma impossible_five : False := by
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.zero_lt_of_lt G.strict_count)
  obtain ⟨i,hi,_⟩ := F.long_owner G hw
  obtain ⟨h,k⟩ := F.end_count G hi
  have := (G.paid_eq ⟨i,hi⟩).2
  have := G.lower_count
  omega

end PathFive

theorem HighThird.not_five (G : HighThird X D s t) (hh : (hubs X D).card = 5) : False := by
  have H : FiveRun X D s t := ⟨G.path_ray (by omega),hh⟩
  obtain ⟨l,M⟩ := G.minimal
  obtain ⟨_,_,_,_,_,_,_,F⟩ := H.path
  exact F.impossible_five ⟨H,M⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma Top.hub_choice (T : Top X D s) (hi : isolatedD X D = 0)
    (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) : a ∈ hubs X D ∨ b ∈ hubs X D :=
  T.hub_or (mem_pin ha hb h) ((T.base_outer (mem_pin ha hb h)).mpr (T.pin_base ha hb h)) hi

lemma Top.at_least_three (T : Top X D s) (hi : isolatedD X D = 0)
    (hj : components X D = 1) : 3 ≤ (hubs X D).card := by
  by_contra! hn
  have K {i j : Pt} (hu : i ∈ hubs X D) (hv : j ∈ hubs X D) (hij : i ≠ j) : dist i j = D := by
    have he : hubs X D = {i,j} := (eq_of_subset_of_card_le
      (insert_subset hu (singleton_subset_iff.mpr hv)) (by rw [card_pair hij];omega)).symm
    by_contra h
    have h₀ : distMult (hubs X D) D = 0 := by
      apply empty_mult T.pos
      intro x hx y hy hxy
      rw [he] at hx hy
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
        first | exact (ne_of_length hxy T.pos) rfl | exact h hxy |
          exact h ((dist_comm _ _).trans hxy)
    have hh : (hubs X D).card = 2 := by rw [he,card_pair hij]
    have := T.hub_edges
    omega
  obtain ⟨i,j,k,m,L⟩ := T.loose
  rcases T.hub_choice hi L.ha L.hb L.ab with h|h <;>
    rcases T.hub_choice hi L.hc L.hd L.cd with f|f
  · exact T.gap.not_ge ((K h f L.ac).symm.trans_le L.ac_le)
  · exact T.gap.not_ge ((K h f L.ad).symm.trans_le L.ad_le)
  · exact T.gap.not_ge ((K h f L.bc).symm.trans_le L.bc_le)
  exact T.gap.not_ge ((K h f L.bd).symm.trans_le L.bd_le)

theorem HighThird.hubs_eq_three (G : HighThird X D s t) : (hubs X D).card = 3 := by
  have h := G.connected
  have := G.at_least_three (by have := G.isolated_lt G.has_hub;omega) h
  have := G.six_edges
  have := G.not_four
  have h₅ : (hubs X D).card ≠ 5 := G.not_five
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace FixedCorner
variable (F : FixedCorner X D s a b c z)
include F

lemma fixed_width : dist a z < 0.339*D := by
  have hd := F.pos
  have hs : 0.707*D < s := by
    apply (sq_lt_sq₀ (by positivity) F.positive.le).mp
    linarith only [F.strong_ratio,sq_pos_of_pos hd]
  have hr : 1.732 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [F.thin.radical,mul_le_mul_of_nonneg_right hr
    (dist_nonneg (x:=a) (y:=z)),hs,hd]

lemma last_level (G : HighThird X D s t) (hy : y ∈ X) (hzy : dist z y = t)
    (hn : dist a y ≠ D) : dist a y = s := by
  apply G.next F.xa hy (G.cap _ F.xa _ hy hn)
  by_contra! h
  have hd := G.pos
  have hy' : 0.71*dist a z < dist a y := by
    linarith only [dist_triangle z a y,dist_comm z a,hzy,F.fixed_width,G.t_floor,hd]
  have hn' := dist_pos.mp ((show 0 ≤ 0.71*dist a z by positivity).trans_lt hy')
  have he : dist b y^2 + dist c y^2 ≤ D^2+s^2 := by
    by_cases hb : dist b y = D
    · have hc := F.cap _ F.xc _ hy fun k => F.no_four F.xa hy F.xb F.xc hn' F.ne F.ab F.ac
        ((dist_comm _ _).trans hb) ((dist_comm _ _).trans k)
      rw [hb]
      exact add_le_add le_rfl (sq_cap hc)
    linarith only [sq_cap (F.cap _ F.xb _ hy hb),sq_cap (F.bound _ F.xc _ hy)]
  have hy₁ := along_eq a b y
  have hy₂ := along_eq a c y
  rw [F.ab] at hy₁
  rw [F.ac] at hy₂
  have h₂ : along a b z < along a b y + along a c y := by
    linarith only [hy₁,hy₂,he,F.proj_b,(sq_lt_sq₀ (by positivity) dist_nonneg).mpr hy',
      sq_nonneg (dist a z)]
  have h' := along_eq a z y
  rw [hzy] at h'
  have h₃ : 2*along a z y ≤ dist a z^2 := by linarith only [h',sq_cap h]
  linarith only [F.proj_both y,mul_le_mul_of_nonneg_left h₃ F.proj_pos.le,
    mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos (dist_pos.mpr F.az))]

lemma near_end (hy : y ∈ X) (h : dist b y ≤ dist c y) (hzy : dist z y = t)
    (G : HighThird X D s t) : dist b y ≤ s := by
  apply F.cap _ F.xb _ hy
  intro hb
  have hc : dist c y = D := (F.bound _ F.xc _ hy).antisymm (hb.symm.trans_le h)
  have hn : a ≠ y := by rintro rfl;linarith only [F.fixed_width,G.t_floor,G.pos,hzy,dist_comm a z]
  exact F.no_four F.xa hy F.xb F.xc hn F.ne F.ab F.ac ((dist_comm _ _).trans hb)
    ((dist_comm _ _).trans hc)

end FixedCorner
end

section
namespace HighThird
variable (G : HighThird X D s t) (hr : ¬Dry X D s)
include G hr

lemma wet_closed (J : Jump (outer X D s) e a b p q)
    (ha : a ∈ active X D) (hb : b ∈ active X D) : False := by
  obtain ⟨u,v,x,y,L,hu,hv⟩ := G.wet_jump hr
  have hx := G.pin_partner hu L.start.toBase
  have hy := (G.inner_mate hv L.finish.toBase).1
  have h : 1 < (borderSteps X D s 1).card := one_lt_card.mpr
    ⟨(u,v),L.mem hu hv,(x,y),L.swap.mem hx hy,fun h => L.start.ne (congrArg Prod.fst h)⟩
  have he : (1:ℝ)^2 = 1 := by norm_num
  have hh : 0 < (openSteps X D s 1).card := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (J.edge.sign.trans he.symm) with rfl|rfl
    · exact card_pos.mpr ⟨(a,b),J.mem ha hb⟩
    have K := J.rev
    rw [neg_neg] at K
    exact card_pos.mpr ⟨(b,a),K.mem hb ha⟩
  have := G.connected
  have := G.open_count he
  omega

lemma wet_fixed (hz : z ∈ lastLayer X D s) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hab : a ≠ b) (hza : dist z a = s) (hzb : dist z b = s) :
    ∃ u, FixedCorner X D s u a b z := by
  have hy : z ∈ singleEnd X D s := mem_sdiff.mpr ⟨mem_rim.mpr ⟨last_rest hz,
    mem_pin (last_X hz) (active_sub ha) hza⟩,(mem_sdiff.mp hz).2⟩
  obtain ⟨_,J⟩ := G.join_s (last_rest hz) ha hb hab hza hzb
  rcases J.outer_or_fan hy with ⟨u,L,K⟩|H
  · exact ⟨u,J.fixed L K⟩
  rcases G.outer_paired.shared H with ⟨u,L,K⟩|⟨_,_,L⟩
  · exact ⟨u,J.fixed ((G.base_outer ha).mp L.toBase).flip ((G.base_outer hb).mp K.toBase).flip⟩
  exact (G.wet_closed hr L ha hb).elim

lemma wet_short : ShortFan X D t := by
  intro u a b hu ha hb hua hub
  exact (G.wet_pair hr hu ha (mem_pin' hu hb hub) hua).resolve_left
    (by rw [hub];exact (G.lt.trans G.gap).not_ge)

lemma wet_opposite : OppositeShort X D s t := by
  intro z a b hz B hza
  by_contra! hb
  have hzb := ((dist_comm _ _).trans_le (G.wet_mixed hr (active_sub B.left)
    (active_sub B.right) (last_X hz) (G.base_pin B) ((dist_comm _ _).trans hza))).antisymm hb
  obtain ⟨_,he,hs⟩ := dir_of_ne (G.not_turned hz (active_sub B.left) (active_sub B.right)
    (G.base_pin B) hza hzb)
  obtain ⟨x,hx,h,hzx⟩ := G.has_obstacle (G.wet_short hr) hz B
    (G.lt.le.trans_eq hza.symm) hb he hs
  obtain ⟨u,F⟩ := G.wet_fixed hr hz B.left hx h.ab hza hzx
  have h₁ := G.wet_short hr F.xb F.xa (active_sub B.right)
    ((dist_comm _ _).trans F.ab) (G.base_pin B)
  exact G.lt.not_ge ((F.last_level G (active_sub B.right) hzb
    (h₁.trans_lt (G.lt.trans G.gap)).ne).symm.trans_le h₁)

lemma wet_local : LocalRay X D s t :=
  ⟨G,fun _ _ _ _ _ _ _ _ => ⟨G.wet_short hr,fun h => (hr h).elim⟩,G.wet_opposite hr,
    fun _ _ _ _ _ _ _ _ => G.inner_partner (fun _ _ _ => G.wet_mixed hr)⟩

end HighThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
structure WetThree (X : Finset Pt) (D s t : ℝ) (a u v b c z w : Pt) : Prop
    extends FullClaim X D s t a u v b c z w, LocalRay X D s t where
  wet : ¬Dry X D s

lemma HighThird.wet_path (G : HighThird X D s t) (hr : ¬Dry X D s) :
    ∃ a u v b c z w, WetThree X D s t a u v b c z w := by
  have L := G.wet_local hr
  obtain ⟨a,ha⟩ := L.needs_claim
  obtain ⟨u,v,b,c,z,w,F⟩ := L.full_claim ha
  exact ⟨a,u,v,b,c,z,w,{ F, L with wet := hr }⟩

namespace WetThree
variable (F : WetThree X D s t a u v b c z w)
include F

lemma flip : WetThree X D s t a v u c b w z :=
  { F.toFullClaim.swap, F.toLocalRay with wet := F.wet }

lemma uc_s : dist u c = s := F.local_uc F.toLocalRay

lemma vb_s : dist v b = s := F.toFullClaim.swap.local_uc F.toLocalRay

lemma ac_eq : dist a c = dist a b := F.local_chords F.toLocalRay

lemma bc_s : dist b c ≤ s := (F.trapezoid_path F.toLocalRay).ab

lemma uv_ne : u ≠ v := F.ne

lemma uc_ne : u ≠ c := ne_of_length F.uc_s F.positive

lemma hub_set : hubs X D = {a,u,v} := by
  refine (eq_of_subset_of_card_le (insert_subset F.vu
    (insert_subset F.L.hub (singleton_subset_iff.mpr F.R.hub))) ?_).symm
  simp [F.hubs_eq_three,F.U.ne,F.V.ne,F.ne]

lemma hb : b ∈ tipsD X D := by
  have hbu := (ne_of_length F.L.ac F.pos).symm
  have hbv := (ne_of_length F.vb_s F.positive).symm
  exact mem_sdiff.mpr ⟨F.L.vc,by simp [F.hub_set,F.L.ne.symm,hbu,hbv]⟩

lemma left_dir : (u,b) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨F.L.hub,F.L.ends.hc⟩,F.hb⟩

lemma ends : terminalDirs X D = {(u,b),(v,c)} := by
  have := F.terminal_count
  have := F.connected
  refine (eq_of_subset_of_card_le (insert_subset F.left_dir
    (singleton_subset_iff.mpr F.flip.left_dir)) ?_).symm
  rw [card_pair (by simp [F.ne])]
  omega

lemma paid : (u,b) ∈ billed X D s t := by
  have h : (claims X D s t).card = 1 := by
    have := F.hubs_eq_three
    have := F.path_count
    omega
  rw [(F.once h).1]
  exact F.left_dir

lemma jump : ∃ e p q, Jump (outer X D s) e u p b q := by
  obtain ⟨e,S⟩ : ∃ e, Seam (outer X D s) e u b := by
    rcases F.to_seam (by norm_num : (1:ℝ)^2=1) F.left_dir with h|h <;>
      exact ⟨_,mem_seams.mp h⟩
  obtain ⟨p,L⟩ := F.outer_paired.advance S.sign S.left
  exact ⟨e,p,S.next_jump F.outer_paired L⟩

lemma first_way (h : (u,b) ∈ billed X D s t) :
    ∃ y x, Way X D s t u b a z y ∧ FanSeat X D s t u b x := by
  obtain ⟨p,i,y,x,L,H,_⟩ := clash_witness (billed_clash h)
  have h₁ : p = a := (F.L.ends.cases L.ends.hc).resolve_right L.ne.symm
  subst p
  have h₂ := F.long_unique F.strong_ratio F.L.xb F.L.xc L.xz F.L.xz F.L.ne
    L.zc L.zb F.L.zb F.L.zc
  subst i
  exact ⟨y,x,L,H⟩

lemma other_offset (J : Jump (outer X D s) e u x b y) (hx : x ∈ innerEnds X D s)
    (h : (u,b) ∈ billed X D s t) :
    dist b x = s ∧ t ≤ dist x v ∧ dist x a = t := by
  obtain ⟨hb,_,hv⟩ := (F.border_mark J hx F.L.hub h).wet F.L.hub J hx
    F.xu F.L.ab F.L.ne (F.local_clear F.toLocalRay)
  obtain ⟨m,n,H,W⟩ := F.first_way h
  have he : n = x := by
    rcases H.local_places F.toLocalRay W J with k|k|k
    · exact k.2
    · exact (active_ne_inner (k.2.pins (outer_X J.other.left) (outer_X J.other.right)).2
        (F.inner_mate hx J.finish.toBase).1 rfl).elim
    exact k.1
  subst n
  exact ⟨hb,hv,H.local_other_t F.toLocalRay W⟩

end WetThree
end

section
namespace WetThree
variable (F : WetThree X D s t a u v b c z w)
include F

lemma pins_facing (J : Jump (active X D) e u p b q) :
    p = c ∧ q = v := by
  have S := J.seam
  have hp := J.edge.right
  have k := F.hub_or hp ((F.base_outer hp).mpr J.finish.toBase)
    (by have := F.isolated_lt F.has_hub;rw [F.connected] at this;omega)
  rcases k with k|k
  · have h := F.on_seam ((F.seam_outer hp).mpr J.rev.seam) k
    rw [F.ends] at h
    simp [J.edge.ne.symm] at h
    have h₁ := S.last F.L.ends.U F.L.ne
    have h₂ := S.toBase.cross F.V S.sign h₁ F.ne (ne_of_length F.vb_s F.positive).symm
    exact (J.front.skew (h.1.symm ▸ h₂)).elim
  have h := F.on_seam ((F.seam_outer J.finish.right).mpr J.rev.swap.seam) k
  rw [F.ends] at h
  simp [J.across.ac.symm] at h
  exact ⟨h.2,h.1⟩

lemma marker (J : Jump (outer X D s) e u p b q) (hp : p ∈ innerEnds X D s) :
    ∃ m ∈ lastLayer X D s, dist m u = s ∧ dist m p = t ∧ dist m v = t := by
  obtain ⟨f,m,i,x,L,hz⟩ := F.border_mark J hp F.L.hub F.paid
  obtain ⟨b',q',K⟩ := L.jump
  have h₀ := L.anchor_hub (outer_X K.start.right) (L.outer_D L.va K.start.toBase)
  have he : b' = b := by
    by_contra hh
    exact (mem_sdiff.mp (L.seam_leaf ((L.seam_outer L.va).mp K.seam) F.L.hub)).2 (h₀ hh)
  subst b'
  obtain ⟨hi,_⟩ := L.matched_jump J F.L.hub K
  subst i
  have hax := (L.anchor F.xu F.L.ab F.L.ne).resolve_left (fun k =>
    active_ne_inner (mem_pin' F.xu (outer_X J.edge.right) k) hp rfl)
  obtain rfl := (F.local_clear F.toLocalRay _ L.hx hax).resolve_left L.axis.left.bc
  exact ⟨m,L.hz,L.za,L.zb,L.hzx⟩

end WetThree
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace WetThree
variable (F : WetThree X D s t a u v b c z w)
include F

lemma across_inner (J : Jump (outer X D s) e u x b y) (K : Jump (active X D) e u c b v)
    (H : Jump (outer X D s) (-e) v p c q)
    (hx : x ∈ innerEnds X D s) (hp : p ∈ innerEnds X D s) : dist x p = s := by
  have O := F.outer_held
  have hu := pin_outer (s:=s) F.L.va
  have hc := pin_outer (s:=s) F.R.vc
  have hv := pin_outer (s:=s) F.V.right
  have hx' := inner_outer hx
  have hp' := inner_outer hp
  have hxc := J.edge.side hc F.uc_ne (active_ne_inner F.R.vc hx).symm
  have hcv := F.held.spin K.edge.left K.edge.right K.start.right K.finish.right K.front K.across
  have h₁ := O.mid_spin hu hx' hc hv hxc hcv
  have h₂ := O.mid_spin hv hx' hc hp' h₁.rot.rot (spin_neg.mp H.front)
  obtain ⟨hq,hpq⟩ := F.inner_mate hp H.finish.toBase
  by_cases h : x = q
  · exact h.symm ▸ ((dist_comm _ _).trans hpq)
  have h₃ := spin_neg.mp (H.other.side hx' (active_ne_inner F.R.vc hx) (Ne.symm h))
  have h₄ := O.spin hx' (inner_outer hq) hc hp' h₃.rot h₂
  have h₅ := spin_neg.mp (H.edge.side hx' (active_ne_inner F.V.right hx) h₂.ac.symm)
  have h₆ := O.outer_cost hx' (inner_outer hq) hp' hv h₄ h₅.rot
  obtain ⟨_,hl,_⟩ := F.other_offset J hx F.paid
  exact F.next (inner_X hx) (inner_X hp) (F.rest_limit (inner_rest hx) (inner_X hp))
    (by linarith only [hl,h₆,dist_comm q p,hpq,F.rest_limit (inner_rest hq) F.xc])

lemma across_tip (J : Jump (outer X D s) e u x b y) (hx : x ∈ innerEnds X D s) :
    dist u y = s ∧ dist a y = dist b c := by
  obtain ⟨m,n,H,W⟩ := F.first_way F.paid
  have he : m = y := by
    rcases H.local_places F.toLocalRay W J with k|k|k
    · exact k.1
    · exact k.1
    exact (active_ne_inner (k.2.pins (outer_X J.edge.left) (outer_X J.edge.right)).2 hx rfl).elim
  subst m
  refine ⟨H.ay,?_⟩
  have hy := (F.inner_mate hx J.finish.toBase).1
  obtain ⟨h₁,h₂⟩ := diam_side F.L.ne F.L.az F.L.ab F.L.ac F.L.zb F.L.zc
  obtain ⟨h₃,h₄⟩ := diam_side (active_ne_inner F.R.vc hy) F.L.az F.uc_s H.ay
    (F.local_zc F.toLocalRay) H.zy
  have hf := coords_dist u z a y
  have hg := coords_dist u z b c
  rw [h₁,h₂,← h₃,← neg_eq_iff_eq_neg.mpr h₄] at hf
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr F.L.az)).ne'
  linarith only [hf,hg]
end WetThree
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma chord_reflect {A B P x y u v : ℝ} (hp : 0 < P) (h : B < A)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hy : y < A) (hv : v < A)
    (hh : x^2+(A-y)^2=u^2+(A-v)^2)
    (hk : (P+x)^2+(B-y)^2=(P+u)^2+(B-v)^2) : x=u ∧ y=v := by
  have hc : y = v := by
    rcases lt_trichotomy y v with l|l|l
    · have he : x < u := (sq_lt_sq₀ hx hu).mp (by
        linarith only [hh,(sq_lt_sq₀ (sub_pos.mpr hv).le (sub_pos.mpr hy).le).mpr
          (sub_lt_sub_left l A)])
      linarith only [hh,hk,mul_pos hp (sub_pos.mpr he),mul_pos (sub_pos.mpr h) (sub_pos.mpr l)]
    · exact l
    have he : u < x := (sq_lt_sq₀ hu hx).mp (by
      linarith only [hh,(sq_lt_sq₀ (sub_pos.mpr hy).le (sub_pos.mpr hv).le).mpr
        (sub_lt_sub_left l A)])
    linarith only [hh,hk,mul_pos hp (sub_pos.mpr he),mul_pos (sub_pos.mpr h) (sub_pos.mpr l)]
  exact ⟨(sq_eq_sq₀ hx hu).mp (by rw [hc] at hh;linarith only [hh]),hc⟩

namespace WetThree
variable (F : WetThree X D s t a u v b c z w)
include F

lemma trap : PairedGap D s u v b c :=
  ⟨F.positive,F.gap,F.ne,F.L.ac,F.R.ac,F.uc_s,F.vb_s,F.ac,F.bc_s⟩

lemma point_below (L : Ruler u v) (ha : 0 ≤ L.v a)
    (hu : dist x u ≤ s) (hv : dist x v ≤ s) : L.v x < L.v a := by
  have h := L.metric a u
  rw [F.ua,L.midpoint F.ne (F.ua.trans F.uc.symm),L.left,L.start] at h
  have h₁ := L.metric x u
  have h₂ := L.metric x v
  rw [L.left,L.start] at h₁
  rw [L.right,L.finish] at h₂
  exact lt_of_not_ge fun he => by
    linarith only [h,h₁,h₂,sq_cap hu,sq_cap hv,sq_nonneg (L.u x),
      (sq_le_sq₀ ha (ha.trans he)).mpr he,(sq_lt_sq₀ F.positive.le F.pos.le).mpr F.gap]

lemma reflected (hx : x ∈ innerEnds X D s) (hp : p ∈ innerEnds X D s)
    (hxb : dist b x = s) (hpc : dist c p = s) (hxa : dist x a = t)
    (hpa : dist p a = t) (hxp : dist x p = s) :
    dist x v = dist p u ∧ dist x u^2 = dist x v^2 - dist u v*s := by
  obtain ⟨L,ha⟩ := positive_axis F.ne a
  obtain ⟨hb,hc,hk,_,_,_,_⟩ := F.trap.coordinates L
  have hax := L.metric x a
  have hap := L.metric p a
  have h₀ := L.midpoint F.ne (F.ua.trans F.uc.symm)
  rw [h₀,hxa] at hax
  rw [h₀,hpa] at hap
  have hbx := L.metric b x
  have hcx := L.metric c x
  have hbp := L.metric b p
  have hcp := L.metric c p
  rw [hxb] at hbx
  rw [hc,hk,hpc] at hcp
  rw [hc,hk] at hcx
  have hl : L.v b < L.v a := by
    have hi := L.metric a u
    have hj := L.metric b u
    rw [h₀,F.ua,L.left,L.start] at hi
    rw [dist_comm b u,F.L.ac,L.left,L.start] at hj
    exact lt_of_not_ge fun he => by
      linarith only [hi,hj,sq_pos_of_pos hb,mul_nonneg hb.le (dist_nonneg (x:=u) (y:=v)),
        (sq_le_sq₀ ha (ha.trans he)).mpr he]
  have h₁ : 0 ≤ -L.u x := nonneg_of_mul_nonneg_right
    (by linarith only [hbx,hcx,sq_cap ((dist_comm _ _).trans_le
      (F.rest_limit (inner_rest hx) F.R.xc))] : 0 ≤ L.u b * -L.u x) hb
  have h₂ : 0 ≤ L.u p := nonneg_of_mul_nonneg_right
    (by linarith only [hbp,hcp,sq_cap ((dist_comm _ _).trans_le
      (F.rest_limit (inner_rest hp) F.L.xc))] : 0 ≤ L.u b * L.u p) hb
  have h₃ := F.point_below L ha (F.rest_limit (inner_rest hx) F.xa)
    (F.rest_limit (inner_rest hx) F.xc)
  have h₄ := F.point_below L ha (F.rest_limit (inner_rest hp) F.xa)
    (F.rest_limit (inner_rest hp) F.xc)
  obtain ⟨h₅,h₆⟩ := chord_reflect hb hl h₁ h₂ h₃ h₄
    (by linarith only [hax,hap]) (by linarith only [hbx,hcp])
  have h' := L.metric x p
  rw [hxp,← h₅,← h₆] at h'
  have he : -2*L.u x = s :=
    (sq_eq_sq₀ (by linarith only [h₁]) F.positive.le).mp (by linarith only [h'])
  have h₇ := L.metric x v
  have h₈ := L.metric p u
  rw [L.right,L.finish] at h₇
  rw [L.left,L.start,← h₅,← h₆] at h₈
  have hd := L.difference x
  rw [dist_comm u x,dist_comm v x] at hd
  exact ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₇,h₈]),by
    linarith only [hd,congrArg (fun z => dist u v*z) he]⟩

end WetThree
end

section
def detPlane (Q L H B C E : ℝ) : ℝ :=
  4*Q*L*H+(Q+L-B)*(Q+H-C)*(L+H-E)-Q*(L+H-E)^2-L*(Q+H-C)^2-H*(Q+L-B)^2

lemma gram_points (a b c d : Pt) :
    detPlane (dist a b^2) (dist a c^2) (dist a d^2) (dist b c^2) (dist b d^2) (dist c d^2) = 0 := by
  have h := plane_gram (b-a) (c-a) (d-a)
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm b a,dist_comm c a,dist_comm d a] at h
  unfold detPlane
  rw [← along_eq,← along_eq,← along_eq]
  unfold along
  linarith only [h]

lemma gram_scaled {Q L H B C E : ℝ} (hs : 0 < s)
    (hab : dist a b^2 = Q*s^2) (hac : dist a c^2 = L*s^2) (had : dist a d^2 = H*s^2)
    (hbc : dist b c^2 = B*s^2) (hbd : dist b d^2 = C*s^2) (hcd : dist c d^2 = E*s^2) :
    detPlane Q L H B C E = 0 := by
  have h := gram_points a b c d
  rw [hab,hac,had,hbc,hbd,hcd] at h
  apply mul_right_cancel₀ (show s^6 ≠ 0 by positivity)
  unfold detPlane at *
  linarith only [h]

structure WetEq (g k T W : ℝ) : Prop where
  gp : 0 < g
  gl : g < 1
  kp : 0 < k
  tp : 0 < T
  tl : T < 1
  apex : detPlane (g^2) (W-g) (1+g*k) W (1+g*k) T = 0
  tip : detPlane (g^2) (W-g) (1+g*k) W 1 1 = 0
  obs : detPlane (g^2) (W-g) 1 W T T = 0
  last : detPlane (W-g) (1+g*k) 1 T 1 (k^2) = 0
  level : W = T ∨ (W = 1 ∧ T = k^2)
end
end

section
namespace WetEq
variable {g k T W : ℝ}

set_option maxHeartbeats 2400000 in
lemma short_impossible (E : WetEq g k T T)  : False := by
  have hg := E.gp
  have hk := E.kp
  have hl := sub_pos.mpr E.gl
  have h := E.obs
  unfold detPlane at h
  have he : T = 1-g+g^2 := by
    have hm : T*(T-(1-g+g^2))*(T-(1+g)^2)=0 := by linarith only [h]
    have hh : T < (1+g)^2 := by linarith only [E.tl,hg,sq_nonneg g]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right
      (sub_ne_zero.mpr hh.ne))).resolve_left E.tp.ne')
  have h₁ := E.apex
  have h₂ := E.tip
  have h₃ := E.last
  unfold detPlane at h₁ h₂ h₃
  rw [he] at h₁ h₃ h₂
  have ha : g^4 - 4*g^3*k - g^3 + g^2*k^2 + 5*g^2*k - 3*g^2 - g*k + 5*g - 2 = 0 := by
    apply mul_left_cancel₀ (show g^2 ≠ 0 by positivity)
    linarith only [h₁]
  have hb : g^4 - g^3*k - 3*g^3 + g^2*k^2 + 2*g^2*k + g^2 - g*k^2 - 2*g*k + 3*g + k^2 + k -
      2 = 0 := by
    apply mul_left_cancel₀ (show g^2 ≠ 0 by positivity)
    linarith only [h₂]
  have hc : -g^5*k + 3*g^4*k - g^4 + g^3*k^3 + g^3*k^2 - g^3*k + 2*g^3 - g^2*k^4 - 2*g^2*k^3 -
      g^2*k - g^2 + 2*g*k^4 + g*k^3 - 5*g*k^2 - k^4 + 3*k^2 = 0 := by
    linarith only [h₃]
  have hf : 11692361*g^4*k*(1 - g)^3 = 0 := by
    linear_combination
      (-5512864*g^6 + 4036204*g^5*k + 29315225*g^5 - 4429980*g^4*k^2 - 18600744*g^4*k -
        55792973*g^4 - 1181328*g^3*k^3 + 16906722*g^3*k^2 + 48078562*g^3*k + 34225876*g^3 -
        295332*g^2*k^4 + 1915176*g^2*k^3 - 27035671*g^2*k^2 - 60254940*g^2*k + 44543602*g^2 -
        98444*g*k^5 - 149160*g*k^4 - 3294704*g*k^3 + 18262425*g*k^2 + 43338356*g*k -
        68396338*g + 98444*k^5 + 906895*k^4 + 2269179*k^3 - 15193384*k^2 - 24148618*k +
        21617472) * ha +
      (5512864*g^6 - 20574796*g^5*k - 18289497*g^5 + 80283970*g^4*k + 8188251*g^4 -
        137053974*g^3*k + 55668219*g^3 + 93296172*g^2*k - 119476175*g^2 + 98444*g*k^5 +
        277421*g*k^4 + 4126375*g*k^3 + 11853687*g*k^2 - 27884437*g*k + 90013810*g - 98444*k^5
        - 739824*k^4 - 3933142*k^3 - 1762914*k^2 + 13339882*k - 21617472) * hb +
      (3861415*g^3 - 1165472*g^2 - 560847*g*k^2 - 1176065*g*k + 5849059*g - 98444*k^3 -
        838268*k^2 - 4968298*k - 8545002) * hc
  exact (show 0 < 11692361*g^4*k*(1 - g)^3 by positivity).ne hf.symm

set_option maxHeartbeats 2400000 in
lemma long_impossible (E : WetEq g k T 1) (he : T=k^2) : False := by
  have hg := E.gp
  have hk := E.kp
  have hl := sub_pos.mpr E.gl

  have h₁ := E.apex
  have h₂ := E.tip
  have h₃ := E.obs
  unfold detPlane at h₁ h₂ h₃
  rw [he] at h₁ h₃
  have ha : 2*g^2*k^2 + g^2*k - 2*g*k^3 + g*k^2 + g*k + k^4 - 4*k^2 + 1 = 0 := by
    apply mul_left_cancel₀ (show g^2 ≠ 0 by positivity)
    linarith only [h₁]
  have hb : g^2 - g*k + g + k^2 + k - 2 = 0 := by
    apply mul_left_cancel₀ (show g^2 ≠ 0 by positivity)
    linarith only [h₂]
  have hc : g^4*k^2 + 2*g^3*k^2 - g^3 - 2*g^2*k^2 - g*k^2 + g + k^4 - 2*k^2 + 1 = 0 := by
    linarith only [h₃]
  have hf : 83*g^3*k^4 = 0 := by
    linear_combination
      (56*g^5*k + 155*g^5 + 99*g^4*k + 318*g^4 - 29*g^3*k - 319*g^3 - 233*g^2*k - 544*g^2 +
        23*g*k - 23*g - 66*k + 66) * ha +
      (56*g^6*k^2 - 56*g^5*k^3 - 155*g^5*k - 56*g^5 - 99*g^4*k^3 - 192*g^4*k^2 - 374*g^4*k -
        254*g^4 + 29*g^3*k^3 + 295*g^3*k^2 - 34*g^3*k - 246*g^3 + 78*g^2*k^3 + 348*g^2*k^2 +
        488*g^2*k + 292*g^2 - 453*g*k^3 - 355*g*k^2 + 682*g*k + 630*g - 193*k^3 - 369*k^2 +
        237*k + 281) * hb +
      (-56*g^4 - 310*g^3 + 155*g^2*k - 289*g^2 + 430*g*k + 506*g + 259*k +
        496) * hc
  exact (show 0 < 83*g^3*k^4 by positivity).ne hf.symm

lemma impossible (E : WetEq g k T W) : False := by
  rcases E.level with rfl|⟨rfl,h⟩
  · exact E.short_impossible
  exact E.long_impossible h

end WetEq
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace WetThree
variable (F : WetThree X D s t a u v b c z w)
include F

set_option maxHeartbeats 800000 in
lemma equations {g k T W : ℝ} (hg : dist u v = g*s) (hk : dist b c = k*s)
    (ht : t^2 = T*s^2) (hw : dist x v^2 = W*s^2)
    (J : Jump (outer X D s) e u x b y) (hx : x ∈ innerEnds X D s) : WetEq g k T W := by
  obtain ⟨i,j,q,p,K,H,hq⟩ := F.other_border J F.L.va hx
  obtain ⟨hi,hj⟩ := F.pins_facing K
  subst i j
  have hp := (F.inner_mate hq H.finish.toBase).1
  have H' := H.swap
  obtain ⟨hbx,hxv,hxa⟩ := F.other_offset J hx F.paid
  obtain ⟨hcp,_,hpa⟩ := F.flip.other_offset H' hp F.flip.paid
  have hxp := F.across_inner J K H' hx hp
  obtain ⟨hd,hxu⟩ := F.reflected hx hp hbx hcp hxa hpa hxp
  obtain ⟨huy,hay⟩ := F.across_tip J hx
  obtain ⟨hy,hxy⟩ := F.inner_mate hx J.finish.toBase
  obtain ⟨m,_,hmu,hmx,hmv⟩ := F.marker J hx
  have hs := F.positive
  have hD : D^2=(1+g*k)*s^2 := by
    have h := F.trap.product
    rw [hg,hk] at h
    linarith only [h]
  have h₁ : dist u v^2=g^2*s^2 := by rw [hg,mul_pow]
  have h₂ : dist u x^2=(W-g)*s^2 := by rw [dist_comm,hxu,hw,hg];ring
  have h₃ : dist v x^2=W*s^2 := by rw [dist_comm,hw]
  have h₄ : dist u a^2=(1+g*k)*s^2 := by rw [F.L.ab,hD]
  have h₅ : dist u m^2=1*s^2 := by rw [dist_comm,hmu,one_mul]
  have h₆ : dist x a^2=T*s^2 := by rw [hxa,ht]
  have hg' := F.wet_short F.wet F.xu F.xa F.xc F.ua F.uc
  have h₇ := dist_pos.mpr F.ne
  have h₈ := dist_pos.mpr (F.trapezoid_path F.toLocalRay).ne
  rw [hg] at h₇ hg'
  rw [hk] at h₈
  refine ⟨pos_of_mul_pos_left h₇ hs.le,
    lt_of_mul_lt_mul_right (by simpa using hg'.trans_lt F.lt : g*s < 1*s) hs.le,
    pos_of_mul_pos_left h₈ hs.le,pos_of_mul_pos_left (ht ▸ sq_pos_of_pos F.tpos) (sq_nonneg _),
    lt_of_mul_lt_mul_right (by rw [one_mul,← ht];exact (sq_lt_sq₀ F.tpos.le hs.le).mpr F.lt :
      T*s^2 < 1*s^2) (sq_nonneg _),?_,?_,?_,?_,?_⟩
  · exact gram_scaled hs h₁ h₂ h₄ h₃ (by rw [F.R.ab,hD]) h₆
  · exact gram_scaled (d:=b) hs h₁ h₂ (by rw [F.L.ac,hD]) h₃
      (by rw [F.vb_s,one_mul]) (by rw [dist_comm,hbx,one_mul])
  · exact gram_scaled hs h₁ h₂ h₅ h₃ (by rw [dist_comm,hmv,ht]) (by rw [dist_comm,hmx,ht])
  · exact gram_scaled (d:=y) hs h₂ h₄ (by rw [huy,one_mul]) h₆
      (by rw [hxy,one_mul]) (by rw [hay,hk,mul_pow])
  rcases hxv.eq_or_lt with hh|hh
  · exact .inl (mul_right_cancel₀ (sq_pos_of_pos hs).ne' (by rw [← hw,← ht,hh]))
  have hl := F.next (inner_X hx) F.xc (F.rest_limit (inner_rest hx) F.xc) hh
  have he := F.long_unique F.strong_ratio F.xa (inner_X hx) (inner_X hp) (inner_X hy)
    J.edge.ne (hd.symm.trans hl) ((dist_comm _ _).trans hxp)
    ((dist_comm _ _).trans huy) ((dist_comm _ _).trans hxy)
  subst p
  refine .inr ⟨mul_right_cancel₀ (sq_pos_of_pos hs).ne' (by rw [← hw,hl,one_mul]),?_⟩
  apply mul_right_cancel₀ (sq_pos_of_pos hs).ne'
  rw [← ht,← hpa,dist_comm y a,hay,hk,mul_pow]

theorem impossible : False := by
  obtain ⟨e,x,y,J⟩ := F.jump
  have hx := (mem_union.mp J.edge.right).resolve_left (F.wet_closed F.wet J F.L.va)
  have h := F.positive.ne'
  exact (F.equations (div_mul_cancel₀ _ h).symm (div_mul_cancel₀ _ h).symm
    (div_mul_cancel₀ _ (pow_ne_zero 2 h)).symm (div_mul_cancel₀ _ (pow_ne_zero 2 h)).symm
    J hx).impossible

end WetThree

theorem HighThird.dry (G : HighThird X D s t) : Dry X D s := by
  by_contra h
  obtain ⟨a,u,v,b,c,z,w,F⟩ := G.wet_path h
  exact F.impossible
end
end

end
end Erdos132.First
