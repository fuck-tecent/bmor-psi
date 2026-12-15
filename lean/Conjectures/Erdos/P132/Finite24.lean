import Mathlib
import Conjectures.Erdos.P132.Finite23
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

structure PathFour (X : Finset Pt) (D s t : ℝ) (a u v b c d z w : Pt) : Prop
    extends FullClaim X D s t a u v b c z w, LocalRay X D s t where
  count : (hubs X D).card = 4
  right : FanEnds X D s c v d
  hb : b ∈ tipsD X D
  hd : d ∈ tipsD X D

namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma fourth (hh : (hubs X D).card = 4) : c ∈ hubs X D ∨ b ∈ hubs X D := by
  have sub : ({a,u,v} : Finset Pt) ⊆ hubs X D :=
    insert_subset F.vu (insert_subset F.L.hub (singleton_subset_iff.mpr F.R.hub))
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,u,v} : Finset Pt).card < (hubs X D).card by
      simp [hh,F.U.ne,F.V.ne,F.ne])
  have h : hubs X D = {x,a,u,v} := by
    refine (eq_of_subset_of_card_le (insert_subset hx sub) ?_).symm
    rw [card_insert_of_notMem hn]
    simp [hh,F.U.ne,F.V.ne,F.ne]
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨p,hp⟩ := G.hub_leaf hh.ge hx
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  have k := G.hub_visible hx ((dist_comm _ _).trans hxp)
  rw [h] at hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ((ne_of_length hxp G.pos) rfl).elim
  · exact ((F.cases k).elim hn.2.1 hn.2.2).elim
  · exact .inr ((F.L.ends.cases k).resolve_left hn.1 ▸ hx)
  exact .inl ((F.R.ends.cases k).resolve_left hn.1 ▸ hx)

lemma fourth_set (hh : (hubs X D).card = 4) (hc : c ∈ hubs X D) :
    hubs X D = {c,a,u,v} := by
  have hcu := (ne_of_length (F.local_uc G) G.positive).symm
  have hcv := (ne_of_length F.R.ac G.pos).symm
  refine (eq_of_subset_of_card_le (insert_subset hc (insert_subset F.vu
    (insert_subset F.L.hub (singleton_subset_iff.mpr F.R.hub)))) ?_).symm
  simp [hh,hcu,hcv,F.R.ne.symm,F.U.ne,F.V.ne,F.ne]

lemma extend_four (hh : (hubs X D).card = 4) (hc : c ∈ hubs X D) :
    ∃ d, PathFour X D s t a u v b c d z w := by
  obtain ⟨d,K⟩ := G.another_end hc (G.hub_visible F.R.hub ((dist_comm _ _).trans F.R.ac))
  have h := F.fourth_set G hh hc
  have hbu := (ne_of_length F.L.ac G.pos).symm
  have hbv := (ne_of_length (F.swap.local_uc G) G.positive).symm
  have hbc := (F.trapezoid_path G).ne
  have hb : b ∈ tipsD X D := mem_sdiff.mpr ⟨F.L.vc,by
    simp [h,hbc,F.L.ne.symm,hbu,hbv]⟩
  have hdu : d ≠ u := fun k => G.gap.ne ((F.local_uc G).symm.trans
    ((dist_comm _ _).trans (k ▸ K.uc)))
  have hda : d ≠ a := fun k => (F.R.cap_bc.trans_lt G.gap).ne
    ((dist_comm _ _).trans (k ▸ K.uc))
  have hd : d ∈ tipsD X D := mem_sdiff.mpr ⟨K.V.right,by
    simp [h,K.V.ne.symm,hdu,hda,K.ne.symm]⟩
  exact ⟨d,{ F, G with count := hh, right := K, hb := hb, hd := hd }⟩

end FullClaim

lemma HighThird.path_four (G : HighThird X D s t) (hh : (hubs X D).card = 4) :
    ∃ a u v b c d z w, PathFour X D s t a u v b c d z w := by
  have L := G.path_ray hh.ge
  obtain ⟨a,ha⟩ := L.needs_claim
  obtain ⟨u,v,b,c,z,w,F⟩ := L.full_claim ha
  rcases F.fourth L hh with h|h
  · obtain ⟨d,K⟩ := F.extend_four L hh h
    exact ⟨a,u,v,b,c,d,z,w,K⟩
  obtain ⟨d,K⟩ := F.swap.extend_four L hh h
  exact ⟨a,v,u,c,b,d,w,z,K⟩
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma uc_s : dist u c = s := F.local_uc F.toLocalRay
lemma vb_s : dist v b = s := F.toFullClaim.swap.local_uc F.toLocalRay
lemma ac_eq : dist a c = dist a b := F.local_chords F.toLocalRay
lemma ab_t : dist a b < t := F.small_apex F.toLocalRay F.count.ge
lemma bc_s : dist b c ≤ s := (F.trapezoid_path F.toLocalRay).ab
lemma uv_ne : u ≠ v := F.ne
lemma uc_ne : u ≠ c := ne_of_length F.uc_s F.positive
lemma bd_ne : b ≠ d := by
  intro h
  exact F.uc_ne (tipsD_unique F.hb F.xa F.R.xc
    ((dist_comm _ _).trans F.L.ac) ((dist_comm _ _).trans (h.symm ▸ F.right.uc)))

lemma left_dir : (u,b) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨F.L.hub,F.L.ends.hc⟩,F.hb⟩
lemma right_dir : (c,d) ∈ terminalDirs X D :=
  mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨F.right.vu,F.right.hc⟩,F.hd⟩

lemma ends : terminalDirs X D = {(u,b),(c,d)} := by
  have := F.terminal_count
  have := F.connected
  refine (eq_of_subset_of_card_le (insert_subset F.left_dir
    (singleton_subset_iff.mpr F.right_dir)) ?_).symm
  rw [card_pair (by simp [F.uc_ne])]
  omega

lemma next_d (S : Seam (active X D) e u b) : Spin e u b d := by
  have h₁ := S.last F.L.ends.U F.L.ne
  have h₂ := S.toBase.cross F.V S.sign h₁ F.ne (ne_of_length F.vb_s F.positive).symm
  have h₃ := S.toBase.cross F.R.ends.V (sign_neg S.sign) h₂.rev
    F.uc_ne (F.trapezoid_path F.toLocalRay).ne
  exact S.toBase.cross F.right.V S.sign (spin_neg.mp h₃)
    (show u ≠ d from fun h => (mem_sdiff.mp F.hd).2 (h ▸ F.L.hub)) F.bd_ne

lemma facing (J : Jump (outer X D s) e u p b q) (hp : p ∈ active X D) :
    p = c ∧ q = d := by
  have S := (F.seam_outer F.L.va).mp J.seam
  have k := F.hub_or hp J.finish.toBase
    (by have := F.isolated_lt F.has_hub;rw [F.connected] at this;omega)
  rcases k with k|k
  · have h := F.on_seam J.rev.seam k
    rw [F.ends] at h
    simp [J.edge.ne.symm] at h
    exact h
  have h := F.on_seam J.rev.swap.seam k
  rw [F.ends] at h
  simp [J.across.ac.symm] at h
  exact (J.front.skew (h.2.symm ▸ F.next_d S)).elim

lemma jump : ∃ e p q, Jump (outer X D s) e u p b q := by
  obtain ⟨e,S⟩ : ∃ e, Seam (outer X D s) e u b := by
    rcases F.to_seam (by norm_num : (1:ℝ)^2=1) F.left_dir with h|h <;>
      exact ⟨_,mem_seams.mp h⟩
  obtain ⟨p,L⟩ := F.outer_paired.advance S.sign S.left
  exact ⟨e,p,S.next_jump F.outer_paired L⟩

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma first_way (h : (u,b) ∈ billed X D s t) :
    ∃ y x, Way X D s t u b a z y ∧ FanSeat X D s t u b x := by
  obtain ⟨p,i,y,x,L,H,_⟩ := clash_witness (billed_clash h)
  have h₁ : p = a := (F.L.ends.cases L.ends.hc).resolve_right L.ne.symm
  subst p
  have h₂ := F.long_unique F.strong_ratio F.L.xb F.L.xc L.xz F.L.xz F.L.ne
    L.zc L.zb F.L.zb F.L.zc
  subst i
  exact ⟨y,x,L,H⟩

lemma next_way (h : (c,d) ∈ billed X D s t) :
    ∃ i y x, Way X D s t c d v i y ∧ FanSeat X D s t c d x := by
  obtain ⟨p,i,y,x,L,H,_⟩ := clash_witness (billed_clash h)
  have h₁ : p = v := (F.right.cases L.ends.hc).resolve_right L.ne.symm
  subst p
  exact ⟨i,y,x,L,H⟩

lemma reflected (L : Way X D s t u b a z y) (hy : c ≠ y) :
    dist b y = dist a b ∧ dist a y = dist b c ∧
      dist b c ^ 2 = dist a b ^ 2 + dist a b * dist c y := by
  let H := ruler F.L.ne
  have hu := H.midpoint F.L.ne (F.L.ab.trans F.L.ac.symm)
  have hz := H.midpoint F.L.ne (F.L.zb.trans F.L.zc.symm)
  have h₁ := H.metric u c
  have h₂ := H.metric u y
  have h₃ := H.metric z c
  have h₄ := H.metric z y
  rw [F.uc_s,hu] at h₁
  rw [L.ay,hu] at h₂
  rw [F.local_zc F.toLocalRay,hz] at h₃
  rw [L.zy,hz] at h₄
  have h₅ := H.metric u z
  rw [hu,hz] at h₅
  have hv : H.v c = H.v y := sub_eq_zero.mp
    ((mul_eq_zero.mp (show (H.v u-H.v z)*(H.v c-H.v y)=0 by linarith only [h₁,h₂,h₃,h₄])).resolve_left
      (by intro k;rw [k] at h₅;linarith only [h₅,sq_pos_of_pos (dist_pos.mpr F.L.az)]))
  rw [hv] at h₁
  have h₆ := H.metric c y
  rw [hv] at h₆
  have h₇ : (H.u c)^2 = (H.u y)^2 := by linarith only [h₁,h₂]
  have hk : H.u c = - H.u y :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp h₇).resolve_left fun k => by
      rw [k] at h₆
      linarith only [h₆,sq_pos_of_pos (dist_pos.mpr hy)]
  have h₈ := H.metric a c
  have h₉ := H.metric b c
  have h₁₀ := H.metric a y
  have h₁₁ := H.metric b y
  rw [F.ac_eq,H.left,H.start,hv,hk] at h₈
  rw [H.right,H.finish,hv,hk] at h₉
  rw [H.left,H.start] at h₁₀
  rw [H.right,H.finish] at h₁₁
  refine ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₈,h₁₁]),
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₉,h₁₀]),?_⟩
  have he : 2*H.u y = dist c y ∨ 2*H.u y = -dist c y := by
    rw [hk] at h₆
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [h₆])
  rcases he with he|he
  · linarith only [h₈,h₉,congrArg (fun w => dist a b * w) he]
  have hl : dist a b ≤ dist b c := calc
    _ = dist b y := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₈,h₁₁])
    _ ≤ dist a y := L.near
    _ = _ := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₉,h₁₀])
  linarith only [h₈,h₉,congrArg (fun w => dist a b * w) he,sq_cap hl,
    mul_pos (dist_pos.mpr F.L.ne) (dist_pos.mpr hy)]

end PathFour
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma slot_left (J : Jump (outer X D s) e u c b d) (h : (u,b) ∈ billed X D s t) :
    dist u d = s ∧ dist b d = dist a b ∧ dist a d = dist b c ∧ HasSlot X D s b d ∧
      dist b c ^ 2 = dist a b ^ 2 + dist a b * D := by
  obtain ⟨y,x,L,W⟩ := F.first_way h
  have hn : x ≠ c := by
    rintro rfl
    exact (F.ac_eq.trans_lt F.ab_t).ne ((dist_comm _ _).trans (L.local_other_t F.toLocalRay W))
  obtain ⟨rfl,hx⟩ := ((L.local_places F.toLocalRay W J).resolve_left
    (fun k => hn k.2)).resolve_right (fun k => hn k.1)
  obtain ⟨h₁,h₂,h₃⟩ := F.reflected L F.right.V.ne
  rw [F.right.uc] at h₃
  exact ⟨L.ay,h₁,h₂,⟨x,hx⟩,h₃⟩

lemma inside_small (J : Jump (outer X D s) e u c b d) (h : (u,b) ∈ billed X D s t) :
    dist u v < t := by
  obtain ⟨_,h₁,_,_,h₂⟩ := F.slot_left J h
  have h₃ : 2*D ≤ 3*dist b c := by
    by_contra! hn
    have h₄ : D ≤ dist b c + dist a b := by
      linarith only [F.right.uc,dist_triangle c b d,h₁,dist_comm c b]
    have h₅ : D ≤ 3*dist a b := by linarith only [hn,h₄]
    have hd := F.pos
    have ha : 0 ≤ dist a b := dist_nonneg
    linarith only [h₂,(sq_lt_sq₀ (by positivity) (by positivity)).mpr hn,
      (sq_le_sq₀ hd.le (by positivity)).mpr h₅,mul_le_mul_of_nonneg_right h₅ hd.le]
  have hd := F.pos
  have hbc := dist_pos.mpr (F.trapezoid_path F.toLocalRay).ne
  apply lt_of_mul_lt_mul_left _ hbc.le
  linarith only [(F.trapezoid_path F.toLocalRay).product,
    (sq_lt_sq₀ (by positivity) F.positive.le).mpr (F.path_floor F.count.ge),
    mul_lt_mul_of_pos_left F.t_floor hbc,mul_le_mul_of_nonneg_right h₃ hd.le,sq_pos_of_pos hd]

lemma slot_right (J : Jump (outer X D s) e u c b d) (h : (u,b) ∈ billed X D s t)
    (k : (c,d) ∈ billed X D s t) :
    dist c b = s ∧ dist d v = dist a b ∧ dist u v = dist a b := by
  obtain ⟨i,y,x,L,W⟩ := F.next_way k
  have hn : x ≠ u := by
    rintro rfl
    exact (F.inside_small J h).ne (L.local_other_t F.toLocalRay W)
  obtain ⟨hy,_⟩ := ((L.local_places F.toLocalRay W J.rev).resolve_left
    (fun m => hn m.2)).resolve_right (fun m => hn m.1)
  subst y
  obtain ⟨hud,hbd,_,H,_⟩ := F.slot_left J h
  have hl := (L.local_center_length F.toLocalRay W J.rev L.ay (slot_flip.mp H)).1
  have P : PairedGap D s b d u c :=
    ⟨F.positive,F.gap,F.bd_ne,(dist_comm _ _).trans F.L.ac,(dist_comm _ _).trans F.right.uc,
      (dist_comm _ _).trans L.ay,(dist_comm _ _).trans hud,hbd.trans_le (F.ab_t.le.trans F.lt.le),F.uc_s.le⟩
  have he := (F.trapezoid_path F.toLocalRay).product.trans P.product.symm
  rw [F.uc_s,hbd,dist_comm b c,L.ay,mul_comm (dist a b)] at he
  exact ⟨L.ay,hl.symm.trans ((dist_comm _ _).trans hbd),mul_left_cancel₀ F.positive.ne' he⟩

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section

def PathProfile (D s t r : ℝ) : Prop :=
  0 < s ∧ s < D ∧ 0 < r ∧ r ≤ s ∧
  ∃ p d g : ℝ, 0 < d ∧ d ≤ p ∧ 0 < g ∧ p^2 = D^2-r^2/4 ∧
    2*p*d=D^2-s^2+d^2 ∧ g^2=D^2*r^2-(D^2-s^2+r^2)^2/4 ∧
    D^2*(D^2-2*s^2+t^2) = p*d*(D^2-s^2+r^2)+d*r*g

lemma PathProfile.not_lt (A : PathProfile D s t r) (B : PathProfile D s t l) : ¬ r < l := by
  intro hh
  obtain ⟨hs,hd,hr,h,p,d,g,hp,hpd,hg,ho,he,hy,hz⟩ := A
  obtain ⟨_,_,hl,k,u,f,m,hu,huf,hm,ho',he',hy',hz'⟩ := B
  have h₀ := (sq_lt_sq₀ hr.le hl.le).mpr hh
  have h₁ : d < f := by
    have h' : u < p := (sq_lt_sq₀ (hu.le.trans huf) (hp.le.trans hpd)).mp (by
      linarith only [ho,ho',h₀])
    by_contra! hf
    linarith only [he,he',mul_pos (sub_pos.mpr h') hp,
      mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ p+u-d-f by linarith only [hpd,huf]),
      mul_pos (sub_pos.mpr h') hu]
  have h₂ : g < m := by
    have hv : 0 < 2*D^2+2*s^2-l^2-r^2 := by
      linarith only [(sq_le_sq₀ hl.le hs.le).mpr k,h₀,sq_pos_of_pos (hs.trans hd)]
    apply (sq_lt_sq₀ hg.le hm.le).mp
    linarith only [hy,hy',mul_pos (sub_pos.mpr h₀) hv]
  have h₃ : p*d < u*f := by
    linarith only [he,he',(sq_lt_sq₀ hp.le hu.le).mpr h₁]
  have ha : 0 < D^2-s^2+r^2 := add_pos (sub_pos.mpr ((sq_lt_sq₀ hs.le (hs.trans hd).le).mpr hd)) (sq_pos_of_pos hr)

  have h₄ := mul_lt_mul h₃ (add_le_add_right h₀.le (D^2-s^2)) ha (mul_nonneg (hu.le.trans huf) hu.le)
  have h₅ := mul_lt_mul (mul_lt_mul h₁ hh.le hr hu.le) h₂.le hg (mul_nonneg hu.le hl.le)
  linarith only [hz,hz',h₄,h₅]

lemma PathProfile.unique (A : PathProfile D s t r) (B : PathProfile D s t l) : r = l :=
  le_antisymm (le_of_not_gt (B.not_lt A)) (le_of_not_gt (A.not_lt B))

lemma FixedCorner.path_profile (F : FixedCorner X D s a b c z) (hay : dist a y = s)
    (hby : dist b y = dist b c) (hzy : dist z y = t) (ht : turn b a c * turn b a y < 0) :
    PathProfile D s t (dist b c) := by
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
  exact ⟨F.positive,F.gap,dist_pos.mpr F.ne,F.cap_bc,p,dist a z,g,hr,hp',hg,ho,he,hg',hf⟩
end

section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma path_profile : PathProfile D s t (dist a b) := by
  have H := F.local_edge G
  have K := F.swap.local_edge G
  obtain ⟨e,he,h,k⟩ := H.orientation G.toTop
  have hh := K.next_r G.toTop G.positive (sign_neg he)
    (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
  apply F.L.path_profile (F.local_uc G) (F.local_chords G) (F.local_zc G)
  exact Spin.opposed k (spin_neg.mp hh) he

lemma local_clear : ∀ x ∈ X, dist a x = D → x = u ∨ x = v := by
  intro x hx h
  by_cases k : x ∈ visible X a D
  · exact F.cases k
  have hh := mem_middleD.mpr (show x ∈ X ∧ dist a x = D ∧ x ∉ visible X a D from ⟨hx,h,k⟩)
  rw [(G.claim_clear F.marked).1] at hh
  exact (notMem_empty _ hh).elim

lemma local_adjacent (h : Spin e a u v) (he : e^2=1) : Step (active X D) e u v := by
  obtain ⟨p,L⟩ := F.pins_paired.advance he F.U.right
  have B := F.U.after F.pins_paired L (fun K => F.ne (K.unique (F.orient h he).2))
  obtain rfl := (F.local_clear G p (active_sub B.right) (F.base_pin B)).resolve_left L.ne.symm
  exact L

end FullClaim

lemma LocalRay.claim_ends (G : LocalRay X D s t) (h : a ∈ claims X D s t) (hu : u ∈ X) (hau : dist a u = D) :
    ∃ v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨i,j,b,c,z,w,F⟩ := G.full_claim h
  rcases F.local_clear G _ hu hau with rfl|rfl
  · exact ⟨_,_,_,_,_,F⟩
  exact ⟨_,_,_,_,_,F.swap⟩
end

section
lemma LocalRay.never_tip (G : LocalRay X D s t) (ha : a ∈ claims X D s t)
    (B : Base (active X D) a b) (hb : b ∈ tipsD X D) : False := by
  obtain ⟨u,v,p,q,z,w,K⟩ := G.full_claim ha
  rcases K.local_clear G _ (active_sub B.right) (G.base_pin B) with h|h
  · exact (mem_sdiff.mp hb).2 (h.symm ▸ K.L.hub)
  exact (mem_sdiff.mp hb).2 (h.symm ▸ K.R.hub)

lemma LocalRay.once (G : LocalRay X D s t) (hc : (claims X D s t).card = 1) :
    billed X D s t = terminalDirs X D ∧ hubRemainder X D s t = 0 ∧
    localLayerRemainder X D s t 1 = 0 := by
  have hi := G.improved (by norm_num : (1:ℝ)^2=1)
  have h := G.terminal_count
  have := G.connected
  have hb := card_le_card (billed_sub (X:=X) (D:=D) (s:=s) (t:=t))
  exact ⟨eq_of_subset_of_card_le billed_sub (by omega),by omega,by omega⟩

namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma second (h : v ∈ claims X D s t) :
    ∃ i j, FullClaim X D s t v a c u d i j := by
  obtain ⟨m,p,q,i,j,K⟩ := F.toLocalRay.claim_ends h F.xu F.R.ab
  have h₁ : m = c := (F.R.ends.cases K.hc).resolve_left K.ne.symm
  subst m
  have h₂ : p = u := (F.cases K.L.ends.hc).resolve_right K.L.ne.symm
  subst p
  have h₃ : q = d := (F.right.cases K.R.ends.hc).resolve_left K.R.ne.symm
  subst q
  exact ⟨i,j,K⟩

lemma one (h : v ∉ claims X D s t) : (claims X D s t).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨a,Subset.antisymm ?_ (singleton_subset_iff.mpr F.marked)⟩
  intro x hx
  have hh := claims_sub hx
  rw [F.fourth_set F.toLocalRay F.count F.right.vu] at hh
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl
  · exact (F.never_tip hx F.right.V F.hd).elim
  · exact mem_singleton_self _
  · exact (F.never_tip hx F.L.ends.V F.hb).elim
  exact (h hx).elim

lemma joint (h : v ∈ claims X D s t) :
    dist u v = dist a b ∧ dist d v = dist a b ∧ dist a d = s := by
  obtain ⟨i,j,K⟩ := F.second h
  have H := F.toLocalRay
  have hh := (K.path_profile H).unique (F.path_profile H)
  exact ⟨(dist_comm _ _).trans hh,(dist_comm _ _).trans ((K.local_chords H).trans hh),K.local_uc H⟩

end PathFour
end

section
lemma HighThird.short_observers (G : HighThird X D s t)
    (hx : x ∈ X) (hy : y ∈ X) (hw : dist x y < D-t)
    (hn : p ≠ q) (hyp : dist y p = t) (hyq : dist y q = t)
    (hxp : dist x p = s) (hxq : dist x q = s) : t ≤ dist p q := by
  by_contra! hd
  obtain ⟨l,M⟩ := G.minimal
  have he : x ≠ y := by rintro rfl;exact G.lt.ne (hyp.symm.trans hxp)
  have hm := M.le hx hy he
  have h := corner_sq hn he hxp hxq hyp hyq
  have h₀ := M.pos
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
    exact weak_chord h₂ h₀ G.lt (by linarith only [hm,hw,G.t_floor,G.pos]) (G.weak_min M)
  have hk : s^2-t^2+dist x y^2 ≤ Real.sqrt (4*s^2-t^2)*dist x y := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ Real.sqrt (4*s^2-t^2)-(dist x y+l) by linarith only [hs,hw,hm,G.high,G.t_floor,G.pos])]
  have hp' : 0 ≤ s^2-t^2+dist x y^2 := by
    linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg (dist x y)]
  have hh := (sq_le_sq₀ hp' (by positivity)).mpr hk
  rw [mul_pow,Real.sq_sqrt hr] at hh
  linarith only [h,hh,mul_lt_mul_of_pos_right ((sq_lt_sq₀ dist_nonneg h₂.le).mpr hd)
    (sq_pos_of_pos (dist_pos.mpr he))]

lemma LocalCenter.spread (L : LocalCenter X D s t e z a b p x) : t ≤ dist b x :=
  L.short_observers L.xp L.xz L.chord_small L.neq.symm L.zb L.hzx L.pb L.px

lemma Top.matched_jump (T : Top X D s)
    (J : Jump (outer X D s) e u p b q) (hu : u ∈ hubs X D)
    (K : Jump (outer X D s) f u x b y) : x = p ∧ y = q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.edge.sign.trans J.edge.sign.symm) with rfl|rfl
  · exact ⟨K.edge.unique J.edge,K.other.unique J.other⟩
  exact (T.one_seam (T.on_seam J.seam hu) (mem_seams.mpr J.seam) (mem_seams.mpr K.seam)).elim

lemma CenterEnd.side (H : CenterEnd X D s t u b) (hu : u ∈ hubs X D)
    (J : Jump (outer X D s) e u p b q) (ha : a ∈ X) (hua : dist u a = D) (hn : a ≠ b) :
    dist b p = s ∧ ∃ x ∈ X, dist a p = D ∨ (dist a x = D ∧ dist b x = s ∧ t ≤ dist p x ∧ x ≠ u) := by
  obtain ⟨f,z,i,x,L,hz⟩ := H
  obtain ⟨b',q',K⟩ := L.jump
  have h₀ := L.anchor_hub (outer_X K.start.right) (L.outer_D L.va K.start.toBase)
  have he : b' = b := by
    by_contra hh
    exact (mem_sdiff.mp (L.seam_leaf ((L.seam_outer L.va).mp K.seam) hu)).2 (h₀ hh)
  subst b'
  obtain ⟨hp,_⟩ := L.matched_jump J hu K
  subst i
  refine ⟨L.pb,x,L.hx,?_⟩
  exact (L.anchor ha hua hn).imp_right fun k =>
    ⟨k,L.px,L.spread,L.axis.left.bc⟩

lemma CenterEnd.wet (H : CenterEnd X D s t u b) (hu : u ∈ hubs X D)
    (J : Jump (outer X D s) e u p b q) (hp : p ∈ innerEnds X D s)
    (ha : a ∈ X) (hua : dist u a = D) (hn : a ≠ b)
    (h : ∀ x ∈ X, dist a x = D → x = u ∨ x = v) :
    dist b p = s ∧ dist b v = s ∧ t ≤ dist p v := by
  obtain ⟨h₁,x,hx,H⟩ := H.side hu J ha hua hn
  obtain ⟨hax,hbx,hpx,hn⟩ := H.resolve_left (fun k =>
    active_ne_inner (mem_pin' ha (outer_X J.edge.right) k) hp rfl)
  obtain rfl := (h _ hx hax).resolve_left hn
  exact ⟨h₁,hbx,hpx⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma pins_facing (J : Jump (active X D) e u p b q) :
    p = c ∧ q = d := by
  have S := J.seam
  have hp := J.edge.right
  have k := F.hub_or hp ((F.base_outer hp).mpr J.finish.toBase)
    (by have := F.isolated_lt F.has_hub;rw [F.connected] at this;omega)
  rcases k with k|k
  · have h := F.on_seam ((F.seam_outer hp).mpr J.rev.seam) k
    rw [F.ends] at h
    simp [J.edge.ne.symm] at h
    exact h
  have h := F.on_seam ((F.seam_outer J.finish.right).mpr J.rev.swap.seam) k
  rw [F.ends] at h
  simp [J.across.ac.symm] at h
  exact (J.front.skew (h.2.symm ▸ F.next_d S)).elim

lemma wet_order (J : Jump (outer X D s) e u x b y) (K : Jump (active X D) e u c b d)
    (hx : x ∈ innerEnds X D s) :
    Spin e x a d ∧ Spin e x b v ∧ dist x v < dist x d := by
  have S := K.seam
  have h₁ := S.last F.L.ends.U F.L.ne
  have h₂ := S.toBase.cross F.V S.sign h₁ F.ne (ne_of_length F.vb_s F.positive).symm
  have h₃ := F.held.spin F.L.va F.L.vb F.L.vc F.right.V.right h₁ K.across
  have h₄ := K.other.side F.V.right h₂.bc F.right.ne.symm
  have h₅ : Spin e u d v := (F.held.mid_spin F.L.vc F.right.V.right F.V.right F.L.va h₄ h₂.rot).rot.rot
  have O := F.outer_held
  have hu := pin_outer (s:=s) F.L.va
  have ha := pin_outer (s:=s) F.L.vb
  have hb := pin_outer (s:=s) F.L.vc
  have hc := pin_outer (s:=s) F.R.vc
  have hv := pin_outer (s:=s) F.V.right
  have hd := pin_outer (s:=s) F.right.V.right
  have hx' := inner_outer hx
  have hxa := J.edge.side ha F.U.ne.symm (active_ne_inner F.L.vb hx).symm
  have hxc := J.edge.side hc F.uc_ne (active_ne_inner F.R.vc hx).symm
  have hxd := J.edge.side hd K.back.ac (active_ne_inner F.right.V.right hx).symm
  have h₆ := F.held.spin K.edge.left K.edge.right K.start.right K.finish.right K.front K.across
  have h₇ := O.mid_spin hu hx' hc hd hxc h₆
  have h₈ := O.mid_spin hu hx' hd hv hxd h₅
  have hk := O.outer_cost hx' hc hd hv h₇ h₈
  exact ⟨O.mid_spin hu hx' ha hd hxa h₃,O.mid_spin hu hx' hb hv J.front h₂,by
    linarith only [hk,F.right.uc,F.right.ua]⟩

end PathFour

lemma symmetric_radii (ht : 0 < t) (h : Spin e x a d)
    (k : Spin e x b v) (hxa : dist x a = t) (hxv : dist x v = t)
    (hxb : dist x b = s) (hxd : dist x d = s)
    (had : dist a d = s) (hvb : dist v b = s) :
    dist d v = dist a b := by
  have h₁ := along_eq x a d
  have h₂ := along_eq x v b
  have h₃ := coords x a d
  have h₄ := coords x v b
  rw [hxa,hxd,had] at h₁
  rw [hxv,hxb,hvb] at h₂
  rw [hxa,hxd] at h₃
  rw [hxv,hxb] at h₄
  have hl : along x v b = along x a d := by linarith only [h₁,h₂]
  rw [hl] at h₄
  have hr : turn x v b = -turn x a d :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn x v b ^ 2 = turn x a d ^ 2 by
      linarith only [h₃,h₄])).resolve_left fun hk => by
        have hh : 0 < e*turn x v b := hk.symm ▸ (show 0 < e*turn x a d from h)
        exact k.skew hh
  have hu := coord_dot x v b a
  have hw := coord_dot x a d v
  rw [hxv,hl,hr,along_commute x v a,turn_swap x v a] at hu
  rw [hxa] at hw
  have hf : along x b a = along x d v := mul_left_cancel₀ (sq_pos_of_pos ht).ne'
    (by linarith only [hu,hw])
  have h₅ := along_eq x b a
  have h₆ := along_eq x d v
  rw [hxa,hxb,hf,dist_comm b a] at h₅
  rw [hxv,hxd] at h₆
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [h₅,h₆]
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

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

lemma wet_chord (J : Jump (outer X D s) e u x b y) (hx : x ∈ innerEnds X D s)
    (h : (u,b) ∈ billed X D s t) (k : (c,d) ∈ billed X D s t) :
    dist d v = dist a b ∧ dist a d = s := by
  obtain ⟨p,q,i,j,K,H,hi⟩ := F.other_border J F.L.va hx
  obtain ⟨hp,hq⟩ := F.pins_facing K
  subst p q
  obtain ⟨_,hd,_⟩ := (F.border_mark H hi F.right.vu k).wet F.right.vu H hi
    F.xc F.right.ua F.right.ne (fun _ hh h => (F.no_extra F.R hh h).symm)
  have had := (dist_comm _ _).trans hd
  obtain ⟨h₁,h₂,h₃⟩ := F.wet_order J K hx
  obtain ⟨hb,hv,ha⟩ := F.other_offset J hx h
  have hd' := F.next (inner_X hx) F.right.xc (F.rest_limit (inner_rest hx) F.right.xc) (hv.trans_lt h₃)
  have hv' := (F.cap_t (inner_X hx) F.xc (h₃.trans_eq hd')).antisymm hv
  exact ⟨symmetric_radii F.tpos h₁ h₂ ha hv' ((dist_comm _ _).trans hb) hd' had F.vb_s,had⟩

lemma middle_angle (hd : dist d v = dist a b) (h : dist a d = s) :
    dist u v = dist a b := by
  have G := F.toLocalRay
  have K : FanEdge X D s v c a d := ⟨F.xc,F.right.xu,F.xu,F.right.xc,F.R.ac,F.R.ab,
    F.right.uc,h,F.R.ne,F.right.ne.symm⟩
  have hh : D^2*deficit (fanAngle (active X D) v) (fanAngle (active X D) c) = D^2-s^2 := by
    rw [F.R.ends.rev.angle,F.right.angle,deficit]
    linarith only [K.length F.toTop]
  rw [← F.local_angles G] at hh
  have hk := F.local_equation G
  rw [deficit_symm] at hk
  have he := deficit_inj F.L.ends.angles F.toFanEnds.angles F.right.angles
    (mul_left_cancel₀ (sq_pos_of_pos F.pos).ne' (hk.trans hh.symm))
  rw [F.toFanEnds.chord_eq,he,← F.right.chord_eq,dist_comm v d,hd]

lemma equal_chords : dist u v = dist a b ∧ dist d v = dist a b ∧ dist a d = s := by
  by_cases h : v ∈ claims X D s t
  · exact F.joint h
  have he := (F.once (F.one h)).1
  have h : (u,b) ∈ billed X D s t := he.symm ▸ F.left_dir
  have k : (c,d) ∈ billed X D s t := he.symm ▸ F.right_dir
  obtain ⟨_,x,y,J⟩ := F.jump
  rcases mem_union.mp J.edge.right with hx|hx
  · obtain ⟨hp,hq⟩ := F.facing J hx
    subst x y
    obtain ⟨hc,hd,hu⟩ := F.slot_right J h k
    exact ⟨hu,hd,(F.slot_left J h).2.2.1.trans ((dist_comm _ _).trans hc)⟩
  obtain ⟨hd,ha⟩ := F.wet_chord J hx h k
  exact ⟨F.middle_angle hd ha,hd,ha⟩

end PathFour
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma uv_eq : dist u v = dist a b := F.equal_chords.1
lemma vd_eq : dist v d = dist a b := (dist_comm _ _).trans F.equal_chords.2.1
lemma ad_s : dist a d = s := F.equal_chords.2.2

lemma shifted : PairedGap D s u d a c :=
  ⟨F.positive,F.gap,fun h => (mem_sdiff.mp F.hd).2 (h ▸ F.L.hub),
    F.L.ab,(dist_comm _ _).trans F.right.uc,F.uc_s,(dist_comm _ _).trans F.ad_s,
    F.cap _ F.xa _ F.right.xc (fun k => F.uc_ne (tipsD_unique F.hd F.xa F.R.xc
      ((dist_comm _ _).trans k) ((dist_comm _ _).trans F.right.uc))),F.R.cap_bc⟩

lemma gap_eq : dist u d = dist b c := by
  apply mul_right_cancel₀ (dist_pos.mpr F.L.ne).ne'
  rw [← F.ac_eq,F.shifted.product,← (F.trapezoid_path F.toLocalRay).product,F.ac_eq,F.uv_eq]

lemma slope : s = D*(2*cos (fanAngle (active X D) a)-1) := by
  have he := F.toFanEnds.angle_eq F.L.ends F.uv_eq
  have h := F.local_equation F.toLocalRay
  rw [← he,deficit,← two_mul (fanAngle (active X D) a),cos_two_mul] at h
  have hc := cos_lt_cos_of_nonneg_of_le_pi F.toFanEnds.angles.1.le
    (show π/3 ≤ π by linarith only [pi_pos]) F.toFanEnds.angles.2
  rw [cos_pi_div_three] at hc
  apply (sq_eq_sq₀ F.positive.le (mul_pos F.pos (by linarith only [hc])).le).mp
  linarith only [h]

lemma chord : dist a b ^ 2 = D*(D-s) := by
  have h := F.toFanEnds.chord_sq
  rw [F.uv_eq] at h
  linarith only [h,congrArg (fun r => D*r) F.slope]

lemma long_eq (hr : s = r*D) : dist b c = (1+r)*dist a b := by
  have h := (F.trapezoid_path F.toLocalRay).product
  rw [F.uv_eq] at h
  apply mul_right_cancel₀ (dist_pos.mpr F.L.ne).ne'
  rw [mul_assoc,← sq,h,F.chord,hr]
  ring

lemma frac (hr : s = r*D) : 0.793 < r ∧ r < 1 := by
  constructor <;> apply lt_of_mul_lt_mul_right _ F.pos.le
  · exact (F.path_floor F.count.ge).trans_eq hr
  rw [one_mul,← hr];exact F.gap

lemma range (hr : s = r*D) : 0.8 < r := by
  have hh := sq_cap F.bc_s
  rw [F.long_eq hr,mul_pow,F.chord,hr, mul_pow] at hh
  have hk := le_of_mul_le_mul_right
    (show (1+r)^2*(1-r)*D^2 ≤ r^2*D^2 by linarith only [hh]) (sq_pos_of_pos F.pos)
  have h₀ := F.frac hr
  by_contra! hn
  have hp : 1.793^2 ≤ (1+r)^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith only [h₀.1])).mpr (by linarith only [h₀.1])
  linarith only [hk,(sq_le_sq₀ (by linarith only [h₀.1]) (by norm_num)).mpr hn,
    mul_le_mul hp (show 0.2 ≤ 1-r by linarith only [hn]) (by norm_num) (sq_nonneg (1+r))]

lemma signs (J : Jump (active X D) e u c b d) :
    Spin e u b v ∧ Spin e u d v := by
  have h₁ := J.seam.last F.L.ends.U F.L.ne
  have h₂ := J.seam.toBase.cross F.V J.edge.sign h₁ F.ne (ne_of_length F.vb_s F.positive).symm
  have h₄ := J.other.side F.V.right h₂.bc F.right.ne.symm
  exact ⟨h₂,(F.held.mid_spin F.L.vc F.right.V.right F.V.right F.L.va h₄ h₂.rot).rot.rot⟩

lemma oriented : ∃ e, e^2=1 ∧ Spin e u b v ∧ Spin e u d v := by
  obtain ⟨e,x,y,H⟩ := F.jump
  have S := (F.seam_outer F.L.va).mp H.seam
  obtain ⟨p,L⟩ := F.pins_paired.advance S.sign F.L.va
  obtain ⟨q,K⟩ := S.next_jump F.pins_paired L
  obtain ⟨hp,hq⟩ := F.pins_facing K
  subst p q
  exact ⟨e,S.sign,F.signs K⟩

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma same_foot (ht : 0 < D) (h₀ : 0 < l) (hd : D^2-s^2+l^2 ≤ 3*l^2)
    (hs : s ≤ D) (hl : 5*l^2 ≤ D^2) (ht' : 0.58*D < t)
    (hab : dist a b = l) (hau : dist a u = D) (hbu : dist b u = s)
    (hux : dist u x < D-t) :
    0 < turn a b u * turn a b x := by
  have h₁ := along_eq a b u
  have h₂ := coords a b u
  have h₃ := coords_dist a b u x
  rw [hab,hau,hbu] at h₁
  rw [hab,hau] at h₂
  rw [hab] at h₃
  have h₄ : 0 ≤ along a b u := by
    have h := sq_cap (hbu.trans_le hs)
    rw [hbu] at h
    linarith only [h₁,h,sq_nonneg l]
  have h₅ : (2*along a b u)^2 ≤ (3*l^2)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hd,h₁])
  have h₆ := sq_cap (show dist u x ≤ 0.42*D by linarith only [hux,ht'])
  linarith only [h₂,h₃,h₅,mul_le_mul_of_nonneg_left h₆ (sq_nonneg l),
    mul_le_mul_of_nonneg_right hl (sq_nonneg l),
    sq_nonneg (along a b u-along a b x),sq_nonneg (turn a b x),mul_pos (sq_pos_of_pos h₀) (sq_pos_of_pos ht)]

lemma feet_equal (h₀ : 0 < l)
    (hab : dist a b = l) (hau : dist a u = D) (hbu : dist b u = s)
    (hax : dist a x = s) (hbx : dist b x = t) (hx : 0 < turn a b u * turn a b x)
    (hcd : dist c d = l) (hcv : dist c v = D) (hdv : dist d v = s)
    (hcy : dist c y = s) (hdy : dist d y = t) (hy : 0 < turn c d v * turn c d y) :
    dist u x = dist v y := by
  have h₁ := along_eq a b u
  have h₂ := along_eq a b x
  have h₃ := along_eq c d v
  have h₄ := along_eq c d y
  rw [hab,hau,hbu] at h₁
  rw [hab,hax,hbx] at h₂
  rw [hcd,hcv,hdv] at h₃
  rw [hcd,hcy,hdy] at h₄
  have e₁ : along c d v = along a b u := by linarith only [h₁,h₃]
  have e₂ : along c d y = along a b x := by linarith only [h₂,h₄]
  have k₁ := coords a b u
  have k₂ := coords a b x
  have k₃ := coords c d v
  have k₄ := coords c d y
  rw [hab,hau] at k₁
  rw [hab,hax] at k₂
  rw [hcd,hcv,e₁] at k₃
  rw [hcd,hcy,e₂] at k₄
  have he := (sq_eq_sq₀ hx.le hy.le).mp (by
    rw [mul_pow,mul_pow,
      show turn a b u ^ 2 = turn c d v ^ 2 by linarith only [k₁,k₃],
      show turn a b x ^ 2 = turn c d y ^ 2 by linarith only [k₂,k₄]])
  have hh := coord_dot a b u x
  have hk := coord_dot c d v y
  rw [hab,he] at hh
  rw [hcd,e₁,e₂] at hk
  have hf := mul_left_cancel₀ (sq_pos_of_pos h₀).ne'
    (show l^2*along a u x = l^2*along c v y by linarith only [hh,hk])
  have h := along_eq a u x
  have k := along_eq c v y
  rw [hf,hau,hax] at h
  rw [hcv,hcy] at k
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h,k])
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma foot_short : dist v w < D-t := by
  linarith only [F.wide_gap,F.R.thin.slim F.high]

lemma foot_equal (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t) :
    dist b y = dist v w := by
  have hl := F.chord
  have hq : D^2-s^2+dist a b ^ 2 ≤ 3*dist a b ^ 2 := by
    linarith only [hl,sq_nonneg (D-s)]
  have hr : 5*dist a b ^ 2 ≤ D^2 := by
    obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
    have he := F.range hr
    linarith only [hl,congrArg (fun q => D*q) hr,mul_lt_mul_of_pos_right he (sq_pos_of_pos F.pos)]
  have ha := dist_pos.mpr F.L.ne
  have hi := (dist_comm _ _).trans F.vb_s
  exact feet_equal ha F.uv_eq F.L.ac F.vb_s ((dist_comm _ _).trans hy) ((dist_comm _ _).trans hv)
    (same_foot F.pos ha hq F.gap.le hr F.t_floor F.uv_eq F.L.ac F.vb_s hb) rfl F.uc hi ((dist_comm _ _).trans F.R.zb)
    ((dist_comm _ _).trans (F.toFullClaim.swap.local_zc F.toLocalRay)) (same_foot F.pos ha hq F.gap.le hr F.t_floor rfl F.uc hi F.foot_short)

end PathFour
end

section
lemma mirrored_distance_sum (h : b ≠ c) (hn : a ≠ z)
    (hb : dist a b = D) (hc : dist a c = D)
    (hb' : dist z b = t) (hc' : dist z c = t)
    (hx : dist a x = s) (hx' : dist z x = r) :
    dist a z^2*(2*(D^2+s^2)-dist b x^2-dist c x^2) =
      (D^2-t^2+dist a z^2)*(s^2-r^2+dist a z^2) := by
  have h₁ := equal_projection h hn hb hc hb' hc' x
  have h₂ := along_eq a z x
  have h₃ := along_eq a b x
  have h₄ := along_eq a c x
  rw [hb,hx] at h₃
  rw [hc,hx] at h₄
  rw [hx,hx'] at h₂
  linarith only [h₁,congrArg (fun y => (D^2-t^2+dist a z^2)*y) h₂,
    congrArg (fun y => dist a z^2*y) h₃,congrArg (fun y => dist a z^2*y) h₄]

lemma mirrored_distance_diff (h : b ≠ c) (hn : a ≠ z)
    (hb : dist a b = D) (hc : dist a c = D)
    (hb' : dist z b = t) (hc' : dist z c = t)
    (hx : dist a x = s) :
    dist a z^2*(dist b x^2-dist c x^2)^2 =
      4*dist b c^2*turn a z x^2 := by
  obtain ⟨h₁,h₂⟩ := diam_side h hn hb hc hb' hc'
  have h₃ := along_eq a b x
  have h₄ := along_eq a c x
  have h₅ := coord_dot a z b x
  have h₆ := coord_dot a z c x
  rw [hb,hx] at h₃
  rw [hc,hx] at h₄
  rw [h₁,h₂] at h₅
  have he : dist a z^2*(dist b x^2-dist c x^2) = 4*turn a z c*turn a z x := by
    linarith only [h₅,h₆,congrArg (fun y => dist a z^2*y) h₃,congrArg (fun y => dist a z^2*y) h₄]
  have hk := symmetric_chord h hn hb hc hb' hc'
  rw [h₂,neg_sq] at hk
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hn)).ne'
  linarith only [congrArg (fun y : ℝ => y^2) he,
    congrArg (fun y : ℝ => y*turn a z x^2) hk]
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma shadow (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t)
    (hx : dist b x = s) (hyx : dist y x = t) (hn : v ≠ x) :
    dist u x = dist b c ∧ dist v x * dist a b = dist b c ^ 2 - dist a b ^ 2 := by
  have hf := F.foot_equal hy hv hb
  have hne := ne_of_length hf (dist_pos.mpr F.R.az)
  have h₀ := (dist_comm _ _).trans F.vb_s
  have h₁ := mirrored_distance_sum hn hne h₀ hx hv hyx
    ((dist_comm _ _).trans F.L.ac) hy
  have h₂ := mirrored_distance_sum F.R.ne F.R.az F.R.ab F.R.ac F.R.zb F.R.zc F.vb_s
    (F.toFullClaim.swap.local_zc F.toLocalRay)
  rw [hf,dist_comm v u,F.uv_eq,dist_comm x u] at h₁
  rw [dist_comm c b] at h₂
  have h₃ : dist u x = dist b c := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr F.R.az)).ne'
    linarith only [h₁,h₂]
  have h₄ := mirrored_distance_diff F.R.ne F.R.az F.R.ab F.R.ac F.R.zb F.R.zc F.vb_s
  rw [F.ac_eq,dist_comm c b] at h₄
  have hk := symmetric_chord hn hne h₀ hx hv hyx
  have ht := along_eq b y v
  have hu := along_eq v w b
  rw [hf,h₀,hv] at ht
  rw [F.vb_s,F.toFullClaim.swap.local_zc F.toLocalRay] at hu
  have hm := coords b y v
  have hl := coords v w b
  rw [hf,h₀,show along b y v = along v w b by linarith only [ht,hu]] at hm
  rw [F.vb_s] at hl
  rw [hf,show turn b y v^2 = turn v w b^2 by linarith only [hm,hl]] at hk
  have ha := dist_pos.mpr F.L.ne
  have hh : dist a b ≤ dist b c := by
    obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
    rw [F.long_eq hr]
    linarith only [mul_pos (show 0 < r by linarith only [F.range hr]) ha]
  refine ⟨h₃,(sq_eq_sq₀ (mul_nonneg dist_nonneg ha.le) (sub_nonneg.mpr (sq_cap hh))).mp ?_⟩
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr F.R.az)).ne'
  linarith only [h₄,congrArg (fun y : ℝ => y*dist a b^2) hk]

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma hsq (hr : s = r*D) : dist a b^2 = (1-r)*D^2 := by
  rw [F.chord,hr];ring

lemma proj_left (hr : s = r*D) :
    along u v b = (2+r)/2*(1-r)*D^2 ∧
    turn u v b ^ 2 = (1-r)*D^4*r^2*(3+r)/4 := by
  have h := along_eq u v b
  rw [F.uv_eq,F.L.ac,F.vb_s,F.hsq hr,hr] at h
  have hh : along u v b = (2+r)/2*(1-r)*D^2 := by linarith only [h]
  have he := coords u v b
  rw [hh,F.uv_eq,F.hsq hr,F.L.ac] at he
  exact ⟨hh,by linarith only [he]⟩

lemma proj_right (hr : s = r*D) :
    along u v d = (1+r)^2/2*(1-r)*D^2 ∧
    turn u v d ^ 2 = (1-r)*D^4*(1-r^2)^2*(3+r)/4 := by
  have h := along_eq u v d
  rw [F.uv_eq,F.vd_eq,F.gap_eq,F.long_eq hr,mul_pow,F.hsq hr] at h
  have hh : along u v d = (1+r)^2/2*(1-r)*D^2 := by linarith only [h]
  have he := coords u v d
  rw [hh,F.uv_eq,F.gap_eq,F.long_eq hr,mul_pow (1+r),F.hsq hr] at he
  exact ⟨hh,by linarith only [he]⟩

lemma proj_cross (hr : s = r*D) :
    r * turn u v d = (1-r^2)*turn u v b := by
  obtain ⟨e,he,h,k⟩ := F.oriented
  have h₀ : 0 < r := by linarith only [F.range hr]
  have h₁ := (sq_lt_sq₀ h₀.le zero_le_one).mpr (F.frac hr).2
  rw [one_pow] at h₁
  apply mul_left_cancel₀ (show e ≠ 0 from fun m => by rw [m] at he;norm_num at he)
  rw [turn_swap u v d,turn_swap u v b,mul_neg,mul_neg,mul_neg,mul_neg,neg_inj,
    mul_left_comm e r,mul_left_comm e (1-r^2)]
  apply (sq_eq_sq₀ (mul_pos h₀ (show 0 < e*turn u d v from k)).le (mul_pos (sub_pos.mpr h₁) (show 0 < e*turn u b v from h)).le).mp
  rw [mul_pow,mul_pow,mul_pow,mul_pow,he,← neg_sq (turn u d v),← turn_swap u v d,
    ← neg_sq (turn u b v),← turn_swap u v b,(F.proj_left hr).2,(F.proj_right hr).2]
  ring

lemma proj_k (hr : s = r*D) :
    dist b d^2 = (r^2+r-1)^2*D^2 := by
  have h₀ : 0 < r := by linarith only [F.range hr]
  have hd := F.pos
  have hk := coord_dot u v d b
  rw [(F.proj_left hr).1,(F.proj_right hr).1,F.uv_eq,F.hsq hr] at hk
  have hc := F.proj_cross hr
  have hh := along_eq u d b
  rw [F.gap_eq,F.long_eq hr,mul_pow,F.hsq hr,F.L.ac,dist_comm d b] at hh
  apply mul_left_cancel₀ (show r*(1-r)*D^2 ≠ 0 by
    have := sub_pos.mpr (F.frac hr).2; positivity)
  linear_combination 2*r * hk - 2*turn u v b * hc -
    2*(1-r^2) * (F.proj_left hr).2 + r*(1-r)*D^2 * hh

end PathFour
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma shifted_scale (hr : s = r*D)
    (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t)
    (hx : dist b x = s) (hyx : dist y x = t) (hn : v ≠ x) :
    dist u x = dist b c ∧ dist v x = (r^2+2*r)*dist a b := by
  obtain ⟨hu,h⟩ := F.shadow hy hv hb hx hyx hn
  rw [F.long_eq hr] at h
  refine ⟨hu,mul_right_cancel₀ (dist_pos.mpr F.L.ne).ne' ?_⟩
  linarith only [h]

set_option maxHeartbeats 600000 in
lemma shifted_tip (hr : s = r*D) (hx : dist b x = s)
    (hu : dist u x = dist b c) (hv : dist v x = (r^2+2*r)*dist a b) :
    dist d x^2 = (1+r)^2*(r^2+2*r-1)^2*(1-r)*D^2 := by
  have h₀ : 0 < r := by linarith only [F.range hr]
  have hd := F.pos
  have hh := along_eq u d x
  have hb := along_eq u b x
  have h := along_eq u v x
  rw [F.gap_eq,hu,F.long_eq hr,mul_pow,F.hsq hr] at hh
  rw [F.L.ac,hu,F.long_eq hr,hx,mul_pow,F.hsq hr,hr] at hb
  rw [F.uv_eq,hu,F.long_eq hr,hv,mul_pow,mul_pow (r^2+2*r),F.hsq hr] at h
  have ht : along u v x = (1+(1+r)^2-(r^2+2*r)^2)/2*(1-r)*D^2 := by linarith only [h]
  have hk := coord_dot u v d x
  have hp := coord_dot u v b x
  rw [ht,(F.proj_right hr).1,F.uv_eq,F.hsq hr] at hk
  rw [ht,(F.proj_left hr).1,F.uv_eq,F.hsq hr] at hp
  apply mul_left_cancel₀ (show r*(1-r)*D^2 ≠ 0 by
    have := sub_pos.mpr (F.frac hr).2; positivity)
  linear_combination 2*r * hk - 2*turn u v x * (F.proj_cross hr) -
    2*(1-r^2) * hp + r*(1-r)*D^2 * hh - (1-r^2)*(1-r)*D^2 * hb

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma path_poly_high (h : 0.91 ≤ r) :
    (r^2+2*r)^2*(1-r) < (2*r-1)^2 := by
  have hh : 0 ≤ r-0.91 := sub_nonneg.mpr h
  have hk : 0 < (r-0.91)^5+7.55*(r-0.91)^4+19.201*(r-0.91)^3+
      22.44151*(r-0.91)^2 + 8.47160005*(r-0.91)+0.0412809751 := by positivity
  linarith only [hk]

lemma path_poly_mid (h : 0.8 < r) (k : r < 0.91) :
    r^2 < (1+r)^2*(r^2+2*r-1)^2*(1-r) := by
  have hh : 0 < r-0.8 := sub_pos.mpr h
  have hl : 0 < 0.91-r := sub_pos.mpr k
  have hk : 0 < 0.0863274149 + (0.91-r)*((r-0.8)^4+8.11*(r-0.8)^3+
      22.0921*(r-0.8)^2+22.710131*(r-0.8)+6.57811441) := by positivity
  have he : 0 < r^2+r-1 := by
    linarith only [h,(sq_lt_sq₀ (by norm_num) (by linarith only [h])).mpr h]
  linarith only [mul_pos he hk]
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma beyond (hy₀ : y ∈ X) (hy : dist y u = s) (hv : dist y v = t) (hb : dist b y < D-t)
    (hx : x ∈ X) (hk : dist b x = s) (hyx : dist y x = t)
    (hn : v ≠ x) : dist b c = s := by
  have hl := F.short_observers F.L.xc hy₀ hb hn hv hyx ((dist_comm _ _).trans F.vb_s) hk
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  obtain ⟨hu,hv'⟩ := F.shifted_scale hr hy hv hb hk hyx hn
  have hd := F.pos
  have h₀ := F.range hr
  have h₁ : r < 0.91 := by
    by_contra! h
    have ht : (2*r-1)*D ≤ dist v x := by linarith only [hr,F.height,hl]
    have ha := (sq_le_sq₀ (mul_nonneg (by linarith only [h]) hd.le) dist_nonneg).mpr ht
    rw [hv',mul_pow,mul_pow,F.hsq hr] at ha
    linarith only [ha,mul_lt_mul_of_pos_right (path_poly_high h) (sq_pos_of_pos hd)]
  have hx' : dist d x = D := by
    by_contra hk'
    have h := sq_cap (F.cap _ F.right.xc _ hx hk')
    rw [F.shifted_tip hr hk hu hv',hr,mul_pow (r:ℝ)] at h
    linarith only [h,mul_lt_mul_of_pos_right (path_poly_mid h₀ h₁) (sq_pos_of_pos hd)]
  exact (tipsD_unique F.hd hx F.R.xc hx' ((dist_comm _ _).trans F.right.uc)) ▸ hk

lemma no_ghost (hy : y ∈ lastLayer X D s) (hu : dist y u = s) (hv : dist y v = t)
    (hx : x ∈ X) (hk : dist b x = s) (hyx : dist y x = t)
    (hn : v ≠ x) : dist b c = s := by
  have h₁ := F.s_other hy F.L.ends.V hu
  have hb := (F.chord_height F.xc hx hn (active_ne_rest F.L.vc (last_rest hy))
    ((dist_comm _ _).trans F.vb_s) hk hv hyx (by
      linarith only [F.L.ac,dist_triangle b y u,dist_comm b u,hu])
    ((dist_comm _ _).trans_le h₁.le)).1
  exact F.beyond (last_X hy) hu hv hb hx hk hyx hn

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma only_v (hc : dist b c ≠ s) (hy : y ∈ lastLayer X D s)
    (hu : dist y u = s) (hv : dist y v = t) (hx : x ∈ X) (hyx : dist y x = t) : v = x := by
  by_contra hn
  obtain ⟨e,L⟩ := F.reach hy F.xa (pin_outer F.V.right) hu hv
  apply hc
  refine F.no_ghost hy hu hv hx ?_ hyx hn
  rcases outer_or_last D s hx with h|h
  · obtain ⟨f,K⟩ := F.reach hy F.xa h hu hyx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans L.sign.symm) with rfl|hi
    · obtain ⟨p,P,Q,B⟩ := L.same_side K hn
      have he := F.common_unique P Q F.U F.V F.ne
      subst p
      exact (hn (((F.local_clear F.toLocalRay _ hx (F.base_pin B)).resolve_left
        fun h => F.lt.ne (hyx.symm.trans (h ▸ hu))).symm)).elim
    subst f
    have hbx := F.cap _ F.L.xc _ hx fun k => F.lt.ne (hyx.symm.trans
      ((tipsD_unique F.hb hx F.xa k (F.base_pin F.L.ends.V.flip)).symm ▸ hu))
    exact (L.side_pins (L.other_side K) hx hyx K.ab F.L.ends.V.flip
      ((dist_comm _ _).trans_le F.vb_s.le) hbx).1
  exact (L.outside (L.reverse_side F.U F.V h hyx) h hyx F.L.ends.V.flip
    ((dist_comm _ _).trans_le F.vb_s.le)).1

lemma unmarked (hc : dist b c ≠ s) : ¬ CenterEnd X D s t u b := by
  rintro ⟨e,y,i,x,H,_⟩
  rcases H.anchor F.xu F.L.ab F.L.ne with h|h
  · have he := (F.local_clear F.toLocalRay _ H.xb h).resolve_left H.face.bc.symm
    subst i
    exact H.neq (F.only_v hc H.hz H.za H.zb H.hx H.hzx).symm
  have he := (F.local_clear F.toLocalRay _ H.hx h).resolve_left H.axis.left.bc
  subst x
  exact H.neq (F.only_v hc H.hz H.za H.hzx H.xb H.zb)

lemma never_front : ¬FrontSeat X D s t a u := by
  rintro ⟨y,hy,H⟩
  obtain ⟨p,q,K,hn⟩ := H.local_opposite F.toLocalRay F.L.hub hy
  have he := (F.L.ends.cases (F.hub_visible K.hub ((dist_comm _ _).trans K.ab))).resolve_left hn.symm
  exact (mem_sdiff.mp F.hb).2 (he ▸ K.hub)

lemma single_hub : shell (hubs X D) u D = {a} := by
  ext x
  rw [mem_shell,mem_singleton]
  refine ⟨fun k => ?_,fun h => h.symm ▸ And.intro F.vu F.L.ab⟩
  exact (F.L.ends.cases (F.hub_visible k.1 k.2)).resolve_right
    (fun h => (mem_sdiff.mp F.hb).2 (h ▸ k.1))

lemma must_seat (h : hubRemainder X D s t = 0) :
    ∃ y ∈ singleEnd X D s, FanSeat X D s t a u y := by
  have hs := single_le_sum (s:=hubs X D) (f:=insideSlack X D s t)
    (fun _ _ => Nat.zero_le _) F.L.hub
  unfold hubRemainder at h
  rw [h,insideSlack,F.single_hub,card_singleton,sum_singleton,insidePrice,if_neg F.never_front] at hs
  by_contra hn
  rw [flagN_off hn] at hs
  omega

end PathFour
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma spent (hc : dist b c ≠ s) (h : hubRemainder X D s t = 0) :
    0 < localLayerRemainder X D s t 1 := by
  obtain ⟨y,hy,H⟩ := F.must_seat h
  have hl := single_last hy
  obtain ⟨m,hm,ham,hym⟩ := H.exists_t
  have he := (F.local_clear F.toLocalRay m hm ham).resolve_left
    (fun h => F.lt.ne (hym.symm.trans (h.symm ▸ H.za)))
  subst m
  have h₁ : (shell (outer X D s) y s).card ≤ 1 := by
    by_contra! k
    have hk : shell (outer X D s) y s ⊆ shell (active X D) y s := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_shell.mp hx
      exact mem_shell.mpr ⟨last_pin hl (outer_X hx) h,h⟩
    exact F.never_front ⟨y,mem_heavy.mpr ⟨hy,k.trans_le (card_le_card hk)⟩,H⟩
  have h₂ : (shell (outer X D s) y t).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    have h' {x : Pt} (hx : x ∈ X) := F.only_v hc hl H.za hym hx
    exact (h' (outer_X (shell_sub hp)) (mem_shell.mp hp).2).symm.trans
      (h' (outer_X (shell_sub hq)) (mem_shell.mp hq).2)
  have h₃ : tDegree X D s t y = 0 := by
    by_contra k
    obtain ⟨x,hx,h⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero k)
    exact active_ne_rest F.V.right (last_rest hx) (F.only_v hc hl H.za hym (last_X hx) h)
  have h₄ := single_charge hy t
  rw [nodes,h₃] at h₄
  have hp : 1 ≤ layerPrice X D s t y := by
    rw [layerPrice,if_pos hy]
    exact H.paid_one.trans (Nat.le_add_right _ _)
  have hs : 0 < localLayerSlack X D s t 1 y := by
    unfold localLayerSlack
    omega
  exact lt_of_lt_of_le hs (single_le_sum (f:=localLayerSlack X D s t 1)
    (fun _ _ => Nat.zero_le _) hl)

lemma flip_path (h : v ∈ claims X D s t) :
    ∃ i j, PathFour X D s t v c a d u b j i := by
  obtain ⟨i,j,K⟩ := F.second h
  have H := K.swap
  have G := F.toLocalRay
  exact ⟨i,j,{H,G with count := F.count,right := F.L.ends,hb := F.hd,hd := F.hb}⟩

lemma no_mark (hc : dist b c ≠ s) : ¬ MarkEnd X D s t u b :=
  fun h => h.elim (F.unmarked hc) (fun k => (mem_sdiff.mp k.pins.2).2 F.L.hub)

lemma no_left_bill (hc : dist b c ≠ s) (h : v ∈ claims X D s t) :
    (u,b) ∉ billed X D s t := by
  intro hh
  obtain ⟨e,p,q,J,L⟩ := ((mem_filter.mp hh).2.2).resolve_left (F.no_mark hc)
  have hp : p ∈ active X D := (mem_union.mp J.edge.right).resolve_right
    fun hl => F.unmarked hc (F.border_mark J hl F.L.hub hh)
  obtain ⟨he,hq⟩ := F.facing J hp
  subst p q
  obtain ⟨i,j,K⟩ := F.flip_path h
  have hk : dist d u ≠ s := fun k => hc (F.gap_eq.symm.trans ((dist_comm _ _).trans k))
  have H := (L.resolve_left (K.no_mark hk)).2
  rcases H.2 with h|h|h
  · exact hc h.1
  · exact hk ((dist_comm _ _).trans h.2)
  exact hc h.1

lemma exact_boundary : dist b c = s := by
  by_contra hc
  by_cases h : v ∈ claims X D s t
  · obtain ⟨i,j,K⟩ := F.flip_path h
    have hk : dist d u ≠ s := fun k => hc (F.gap_eq.symm.trans ((dist_comm _ _).trans k))
    have he : billed X D s t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have ht := billed_sub hp
      rw [F.ends,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact F.no_left_bill hc h hp
      exact K.no_left_bill hk F.marked hp
    have ht := F.improved (by norm_num : (1:ℝ)^2=1)
    rw [he,card_empty] at ht
    have := F.path_count.2.1
    have := F.count
    have := F.spent hc (by omega)
    omega
  obtain ⟨_,hh,hl⟩ := F.once (F.one h)
  exact (F.spent hc hh).ne hl.symm

end PathFour
end

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma bc_eq : dist b c = s := F.exact_boundary
lemma ud_eq : dist u d = s := F.gap_eq.trans F.bc_eq

lemma cubic (hr : s = r*D) : r^3 + 2*r^2 - r - 1 = 0 := by
  have h := congrArg (fun w : ℝ => w^2) (F.bc_eq.symm.trans (F.long_eq hr))
  change s^2 = ((1+r)*dist a b)^2 at h
  rw [hr,mul_pow,mul_pow,F.hsq hr] at h
  apply mul_left_cancel₀ (sq_pos_of_pos F.pos).ne'
  linarith only [h]

lemma tight (hr : s = r*D) : 0.80193 < r ∧ r < 0.80194 := by
  have hh := F.cubic hr
  have h := F.range hr
  have hp : 0 < r := by linarith only [h]
  constructor
  · by_contra! hn
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ r^2+2.80193*r+1.2469517249 by linarith only [hp,sq_nonneg r])]
  by_contra! hn
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ r^2+2.80194*r+1.2469877636 by linarith only [hp,sq_nonneg r])]

lemma bd_eq : dist b d = dist a b := by
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [F.proj_k hr,F.hsq hr]
  linarith only [congrArg (fun m => r*D^2*m) (F.cubic hr)]

lemma dry_path : Dry X D s := by
  by_contra h
  have hh := F.wet_mixed h F.xa F.L.xc F.R.xc F.L.ac F.uc_s
  exact F.lt.not_ge (F.bc_eq.symm.trans_le hh)

lemma last_corner : ∃ i, FixedCorner X D s c v d i := by
  by_cases h : v ∈ claims X D s t
  · obtain ⟨i,j,K⟩ := F.second h
    exact ⟨j,K.R⟩
  have he := (F.once (F.one h)).1
  obtain ⟨i,_,_,L,_⟩ := F.next_way (he.symm ▸ F.right_dir)
  exact ⟨i,L.toFixedCorner.swap⟩

lemma pins : active X D ⊆ {b,u,a,v,c,d} := by
  obtain ⟨_,K⟩ := F.last_corner
  have aux {p q : Pt} (hp : p ∈ active X D) (hq : q ∈ hubs X D) (hpq : dist p q = D) :
      p ∈ ({b,u,a,v,c,d} : Finset Pt) := by
    rw [F.fourth_set F.toLocalRay F.count F.right.vu] at hq
    simp only [mem_insert,mem_singleton] at hq ⊢
    rw [dist_comm] at hpq
    rcases hq with rfl|rfl|rfl|rfl
    · rcases F.no_extra K (active_sub hp) hpq with h|h <;> tauto
    · rcases F.local_clear F.toLocalRay _ (active_sub hp) hpq with h|h <;> tauto
    · rcases F.no_extra F.L (active_sub hp) hpq with h|h <;> tauto
    rcases F.no_extra F.R (active_sub hp) hpq with h|h <;> tauto
  intro p hp
  by_cases h : p ∈ hubs X D
  · rw [F.fourth_set F.toLocalRay F.count F.right.vu] at h
    simp only [mem_insert,mem_singleton] at h ⊢
    tauto
  obtain ⟨q,hq,hpq⟩ := active_support hp
  have hk := F.hub_or hp ((F.base_outer hp).mpr (F.pin_base (active_sub hp) (active_sub hq) hpq))
    (by have := F.isolated_lt F.has_hub;rw [F.connected] at this;omega)
  exact aux hp (hk.resolve_left h) hpq

lemma six : (active X D).card = 6 := by
  have hi := F.hub_bound
  have := F.connected
  have := F.count
  have h : (active X D).card ≤ 6 := (card_le_card F.pins).trans (by
    iterate 5 (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp)
  omega

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def InSquare (D x p q : ℝ) := p*D^2 ≤ x^2 ∧ x^2 ≤ q*D^2

lemma FixedCorner.weights (H : FixedCorner X D s a b c z)
    (hs : InSquare D s 0.64308 0.64312) (h : InSquare D (dist b c) 0.198 0.1981) :
    InSquare D (dist a z) 0.0417 0.0419 ∧
    ∃ k : ℝ, 0.1048 ≤ k ∧ k ≤ 0.105 ∧ ∀ x : Pt,
      dist z x^2 = dist a z^2+dist a x^2-k*(2*D^2+2*dist a x^2-dist b x^2-dist c x^2) := by
  obtain ⟨p,hp,hp',ho,he,hp₁⟩ := H.height_param
  have hd := H.pos
  have h₁ : 0.9749*D ≤ p := le_of_sq_le_sq
    (by linarith only [ho,h.2,sq_nonneg D]) hp.le
  have h₂ : p ≤ 0.97495*D := le_of_sq_le_sq
    (by linarith only [ho,h.1,sq_nonneg D]) (by positivity)
  have h₃ : 0.2044*D ≤ dist a z := by
    by_contra! hk
    linarith only [mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x:=a) (y:=z)),he,hs.2,
      mul_pos (sub_pos.mpr hk) (show 0 < 2*0.97495*D-0.2044*D-dist a z by linarith only [hk,hd]),
      sq_pos_of_pos hd]
  have h₄ : dist a z ≤ 0.2046*D := by
    by_contra! hk
    linarith only [mul_le_mul_of_nonneg_right h₁ (dist_nonneg (x:=a) (y:=z)),he,hs.1,
      mul_pos (sub_pos.mpr hk) (show 0 < 2*0.9749*D-0.2046*D-dist a z by linarith only [h₂,hp',hd]),
      sq_pos_of_pos hd]
  refine ⟨⟨by linarith only [(sq_le_sq₀ (by positivity) dist_nonneg).mpr h₃,sq_nonneg D],
    by linarith only [sq_cap h₄,sq_nonneg D]⟩,dist a z/(2*p),?_,?_,?_⟩
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h₃,h₂,hd])
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h₄,h₁,hd])
  intro x
  have h₅ := H.proj_both x
  rw [← hp₁] at h₅
  have h₆ : 2*p*along a z x = dist a z*(along a b x+along a c x) := by
    apply mul_left_cancel₀ (dist_pos.mpr H.az).ne'
    linarith only [h₅]
  have h₇ := along_eq a b x
  have h₈ := along_eq a c x
  rw [H.ab] at h₇
  rw [H.ac] at h₈
  field_simp
  linarith only [h₆,congrArg (fun w => p*w) (along_eq a z x),
    congrArg (fun w => dist a z*w) h₇,congrArg (fun w => dist a z*w) h₈]

namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma scale_s : InSquare D s 0.64308 0.64312 := by
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  obtain ⟨hl,hu⟩ := F.tight hr
  have hd := F.pos
  have hh := (sq_lt_sq₀ (by positivity : 0 ≤ 0.80193*D) F.positive.le).mpr
    ((mul_lt_mul_of_pos_right hl hd).trans_eq hr.symm)
  have hk := (sq_lt_sq₀ F.positive.le (by positivity : 0 ≤ 0.80194*D)).mpr
    (hr.trans_lt (mul_lt_mul_of_pos_right hu hd))
  exact ⟨by linarith only [hh,sq_nonneg D],by linarith only [hk,sq_nonneg D]⟩

lemma scale_l : InSquare D (dist a b) 0.198 0.1981 := by
  obtain ⟨r,hr⟩ : ∃ r, s = r*D := ⟨s/D,(div_mul_cancel₀ _ F.pos.ne').symm⟩
  obtain ⟨hl,hu⟩ := F.tight hr
  rw [InSquare,F.hsq hr]
  constructor <;> linarith only [mul_lt_mul_of_pos_right hl (sq_pos_of_pos F.pos),
    mul_lt_mul_of_pos_right hu (sq_pos_of_pos F.pos),sq_nonneg D]

end PathFour
end

section
lemma FixedCorner.sq_box (H : FixedCorner X D s a b c z)
    (hs : InSquare D s 0.64308 0.64312) (h : InSquare D (dist b c) 0.198 0.1981)
    {i j k m n o : ℝ} (ha : InSquare D (dist a x) i j)
    (hb : InSquare D (dist b x) k m) (hc : InSquare D (dist c x) n o)
    (hpos : 0 ≤ 2 + 2*i - m - o)
    (hl : l ≤ 0.0417 + i - 0.105*(2+2*j-k-n))
    (hr : 0.0419 + j - 0.1048*(2+2*i-m-o) ≤ r) :
    InSquare D (dist z x) l r := by
  obtain ⟨hg,q,hq,hq',hh⟩ := H.weights hs h
  have hk : (2+2*i-m-o)*D^2 ≤ 2*D^2+2*dist a x^2-dist b x^2-dist c x^2 := by
    linarith only [ha.1,hb.2,hc.2]
  have hu : 2*D^2+2*dist a x^2-dist b x^2-dist c x^2 ≤ (2+2*j-k-n)*D^2 := by
    linarith only [ha.2,hb.1,hc.1]
  have h₀ := mul_nonneg hpos (sq_nonneg D)
  have h₁ := mul_le_mul hq hk h₀ (by linarith only [hq])
  have h₂ := mul_le_mul hq' hu (h₀.trans hk) (by norm_num)
  exact ⟨by linarith only [hh x,h₂,hg.1,ha.1,mul_le_mul_of_nonneg_right hl (sq_nonneg D)],
    by linarith only [hh x,h₁,hg.2,ha.2,mul_le_mul_of_nonneg_right hr (sq_nonneg D)]⟩

lemma InSquare.diam (D : ℝ) : InSquare D D 1 1 := by simp [InSquare]

lemma InSquare.pos (H : InSquare D (dist a b) l r) (hd : 0 < D) (hl : 0 < l) :
    0 < dist a b :=
  lt_of_not_ge fun h => by
    have he := le_antisymm h dist_nonneg
    have hh := H.1
    rw [he] at hh
    linarith only [hh,mul_pos hl (sq_pos_of_pos hd)]

lemma InSquare.lt (H : InSquare D s l r) {i j : ℝ} (K : InSquare D t i j)
    (hd : 0 < D) (ht : 0 ≤ t) (h : r < i) : s < t :=
  lt_of_pow_lt_pow_left₀ 2 ht (H.2.trans_lt ((mul_lt_mul_of_pos_right h (sq_pos_of_pos hd)).trans_le K.1))
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma scale_t : InSquare D t 0.428 0.429 := by
  rw [← F.local_zc F.toLocalRay]
  exact F.L.sq_box F.scale_s F.scale_l (by rw [F.uc_s];exact F.scale_s)
    (by rw [F.ac_eq];exact F.scale_l) (by rw [F.bc_eq];exact F.scale_s)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_zd : InSquare D (dist z d) 0.428 0.429 :=
  F.L.sq_box F.scale_s F.scale_l (by rw [F.ud_eq];exact F.scale_s)
    (by rw [F.ad_s];exact F.scale_s) (by rw [F.bd_eq];exact F.scale_l)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_zv : InSquare D (dist z v) 0.160 0.162 :=
  F.L.sq_box F.scale_s F.scale_l (by rw [F.uv_eq];exact F.scale_l)
    (by rw [F.uc];exact .diam _) (by rw [dist_comm,F.vb_s];exact F.scale_s)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_wu : InSquare D (dist w u) 0.160 0.162 :=
  F.R.sq_box F.scale_s (by rw [F.ac_eq];exact F.scale_l)
    (by rw [dist_comm,F.uv_eq];exact F.scale_l)
    (by rw [F.ua];exact .diam _) (by rw [dist_comm,F.uc_s];exact F.scale_s)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_wd : InSquare D (dist w d) 0.160 0.162 :=
  F.R.sq_box F.scale_s (by rw [F.ac_eq];exact F.scale_l)
    (by rw [F.vd_eq];exact F.scale_l)
    (by rw [F.ad_s];exact F.scale_s) (by rw [F.right.uc];exact .diam _)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_zw : InSquare D (dist z w) 0.069 0.075 :=
  F.L.sq_box F.scale_s F.scale_l (by rw [dist_comm];exact F.scale_wu)
    (by rw [dist_comm,F.R.zb];exact F.scale_s)
    (by rw [dist_comm,F.toFullClaim.swap.local_zc F.toLocalRay];exact F.scale_t)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_iz (K : FixedCorner X D s c v d i) : InSquare D (dist i z) 0.230 0.235 :=
  K.sq_box F.scale_s (by rw [F.vd_eq];exact F.scale_l)
    (by rw [dist_comm,F.local_zc F.toLocalRay];exact F.scale_t)
    (by rw [dist_comm];exact F.scale_zv) (by rw [dist_comm];exact F.scale_zd)
    (by norm_num) (by norm_num) (by norm_num)

lemma scale_iw (K : FixedCorner X D s c v d i) : InSquare D (dist i w) 0.360 0.364 :=
  K.sq_box F.scale_s (by rw [F.vd_eq];exact F.scale_l)
    (by rw [dist_comm,F.R.zc];exact F.scale_s)
    (F.R.weights F.scale_s (by rw [F.ac_eq];exact F.scale_l)).1
    (by rw [dist_comm];exact F.scale_wd)
    (by norm_num) (by norm_num) (by norm_num)

end PathFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
set_option maxHeartbeats 500000 in
lemma nine_lengths {x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ}
    (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) (h4 : x4 < x5)
    (h5 : x5 < x6) (h6 : x6 < x7) (h7 : x7 < x8) (h8 : x8 < x9)
    (m1 : x1 ∈ distSet X)
    (m2 : x2 ∈ distSet X)
    (m3 : x3 ∈ distSet X)
    (m4 : x4 ∈ distSet X)
    (m5 : x5 ∈ distSet X)
    (m6 : x6 ∈ distSet X)
    (m7 : x7 ∈ distSet X)
    (m8 : x8 ∈ distSet X)
    (m9 : x9 ∈ distSet X) : 9 ≤ (distSet X).card := by
  have h : ({x1,x2,x3,x4,x5,x6,x7,x8,x9} : Finset ℝ) ⊆ distSet X :=
    insert_subset m1 (
      insert_subset m2 (
      insert_subset m3 (
      insert_subset m4 (
      insert_subset m5 (
      insert_subset m6 (
      insert_subset m7 (
      insert_subset m8 (singleton_subset_iff.mpr m9))))))))
  simpa [h1.ne,
    (h1.trans h2).ne,
    ((h1.trans h2).trans h3).ne,
    (((h1.trans h2).trans h3).trans h4).ne,
    ((((h1.trans h2).trans h3).trans h4).trans h5).ne,
    (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).ne,
    ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).ne,
    (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).ne,
    h2.ne,
    (h2.trans h3).ne,
    ((h2.trans h3).trans h4).ne,
    (((h2.trans h3).trans h4).trans h5).ne,
    ((((h2.trans h3).trans h4).trans h5).trans h6).ne,
    (((((h2.trans h3).trans h4).trans h5).trans h6).trans h7).ne,
    ((((((h2.trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).ne,
    h3.ne,
    (h3.trans h4).ne,
    ((h3.trans h4).trans h5).ne,
    (((h3.trans h4).trans h5).trans h6).ne,
    ((((h3.trans h4).trans h5).trans h6).trans h7).ne,
    (((((h3.trans h4).trans h5).trans h6).trans h7).trans h8).ne,
    h4.ne,
    (h4.trans h5).ne,
    ((h4.trans h5).trans h6).ne,
    (((h4.trans h5).trans h6).trans h7).ne,
    ((((h4.trans h5).trans h6).trans h7).trans h8).ne,
    h5.ne,
    (h5.trans h6).ne,
    ((h5.trans h6).trans h7).ne,
    (((h5.trans h6).trans h7).trans h8).ne,
    h6.ne,
    (h6.trans h7).ne,
    ((h6.trans h7).trans h8).ne,
    h7.ne,
    (h7.trans h8).ne,
    h8.ne] using card_le_card h

namespace PathFour
variable (F : PathFour X D s t a u v b c d z w)
include F

lemma nine : 9 ≤ (distSet X).card := by
  obtain ⟨i,K⟩ := F.last_corner
  have h := (F.L.weights F.scale_s F.scale_l).1
  have h₁ := F.scale_iz K
  have h₂ := F.scale_iw K
  have hd := F.pos
  refine nine_lengths (h.lt F.scale_zw hd dist_nonneg (by norm_num))
    (F.scale_zw.lt F.scale_zv hd dist_nonneg (by norm_num))
    (F.scale_zv.lt F.scale_l hd dist_nonneg (by norm_num))
    (F.scale_l.lt h₁ hd dist_nonneg (by norm_num))
    (h₁.lt h₂ hd dist_nonneg (by norm_num)) (h₂.lt F.scale_t hd F.tpos.le (by norm_num))
    F.lt F.gap ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact realize F.L.xa F.L.xz (dist_pos.mp (h.pos hd (by norm_num)))
  · exact realize F.L.xz F.R.xz (dist_pos.mp (F.scale_zw.pos hd (by norm_num)))
  · exact realize F.L.xz F.R.xa (dist_pos.mp (F.scale_zv.pos hd (by norm_num)))
  · exact realize F.L.xb F.L.xc F.L.ne
  · exact realize K.xz F.L.xz (dist_pos.mp (h₁.pos hd (by norm_num)))
  · exact realize K.xz F.R.xz (dist_pos.mp (h₂.pos hd (by norm_num)))
  · rw [← F.local_zc F.toLocalRay]
    exact realize F.L.xz F.R.xc (ne_of_length (F.local_zc F.toLocalRay) F.tpos)
  · rw [← F.uc_s]
    exact realize F.L.xa F.R.xc F.uc_ne
  exact F.mem

lemma nineteen : 19 ≤ X.card := by
  have := F.component_edges
  have := F.connected
  have := F.six
  have := F.strict_palette (by omega)
  have := F.nine
  omega

end PathFour
end
end

end
end Erdos132.First
