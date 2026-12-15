import Mathlib
import Conjectures.Erdos.P132.Finite16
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
lemma FixedCorner.radius {p q : ℝ} (F : FixedCorner X D s a b c z)
    (R : Radial D s s (dist b c) p q) : dist a z = p-q := by
  obtain ⟨u,hu,hr,ho,he,_⟩ := F.height_param
  have eu : u = p := (sq_eq_sq₀ hu.le R.hp).mp (ho.trans R.outer.symm)
  subst u
  have hh : p-dist a z = q := (sq_eq_sq₀ (sub_nonneg.mpr hr) R.hq).mp
    (by linarith only [he,R.outer,R.inner])
  linarith

lemma ArcProfile.upper {h p q : ℝ} (A : ArcProfile D s t h) (R : Radial D s s h p q) :
    D^2*(D^2-2*s^2+t^2) ≤ p*(p-q)*(D^2-s^2+2*h^2) := by
  obtain ⟨hh,u,v,g,S,hg,he,hf⟩ := A
  have eu : u = p := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  have ev : v = q := (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)
  subst u v
  have h₀ := sub_pos.mpr ((sq_lt_sq₀ R.mid.le R.pos.le).mpr R.gap)
  have hp := R.positive
  have h₁ : g ≤ p*h := by
    apply (sq_le_sq₀ hg.le (by positivity)).mp
    rw [mul_pow,R.outer]
    linarith only [he,mul_pos h₀ (sq_pos_of_pos hh),sq_nonneg (D^2-s^2)]
  linarith only [hf,mul_le_mul_of_nonneg_left h₁ (mul_pos R.diff hh).le]

lemma WeakField.profile_gap {h p q : ℝ} (G : WeakField X D s t l)
    (A : ArcProfile D s t h) (R : Radial D s s h p q) (hl : l ≤ p-q) :
    p*(D^2+s^2-2*h^2) ≤ D^2*√(4*D*s-D^2) := by
  have hd := G.pos
  have hr := R.diff
  have h₁ : s^2-t^2 ≤ √3*t*(p-q)+(p-q)^2 :=
    G.weak.trans (add_le_add (mul_le_mul_of_nonneg_left hl (mul_nonneg (sqrt_nonneg _) G.tpos.le))
      ((sq_le_sq₀ G.M.pos.le hr.le).mpr hl))
  have h₂ := weak_chord G.tpos hr G.lt (by linarith only [R.shorter,G.lower_t,hd]) h₁
  have h₃ : s^2-t^2+(p-q)^2 ≤ √(4*D*s-D^2)*(p-q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by linarith only [mul_lt_mul_of_pos_left G.high hd,sq_pos_of_pos hd])]
    apply h₂.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [(sq_le_sq₀ R.low_pos.le G.tpos.le).mpr G.height]
  apply le_of_mul_le_mul_right _ hr
  linarith only [A.upper R,congrArg (fun r => D^2*r) R.peak,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg D)]

lemma profile_cut {h p q c b m k : ℝ} (R : Radial D s s h p q)
    (hh : 0 < h) (hs : c*D ≤ s) (hb : 0 ≤ b) (hm : 0 < m) (hk : 0 < k)
    (hp : m^2+b^2/4 ≤ 1) (he : 2*b^2 ≤ 1)
    (hd : 1 ≤ k*m*c) (hc : 4*c-1+k^2 < 2*k*m*(1+c^2-2*b^2))
    (hu : p*(D^2+s^2-2*h^2) ≤ D^2*√(4*D*s-D^2)) : b*D < h := by
  by_contra! h'
  have hD := R.pos
  have h₁ := (sq_le_sq₀ hh.le (mul_nonneg hb hD.le)).mpr h'
  have h₂ : m*D ≤ p := by
    apply (sq_le_sq₀ (mul_nonneg hm.le hD.le) R.hp).mp
    linarith only [R.outer,h₁,mul_le_mul_of_nonneg_right hp (sq_nonneg D)]
  have h₃ : m*(D^2+s^2-2*(b*D)^2) ≤ D*√(4*D*s-D^2) := by
    apply le_of_mul_le_mul_left _ hD
    have hu' := mul_le_mul h₂ (show D^2+s^2-2*(b*D)^2 ≤ D^2+s^2-2*h^2 by linarith only [h₁])
      (by linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg D),sq_nonneg s]) R.hp
    linarith only [hu',hu]
  have hz := sq_nonneg (√(4*D*s-D^2)-k*D)
  rw [sub_sq,sq_sqrt (by linarith only [mul_lt_mul_of_pos_left R.large hD,sq_pos_of_pos hD])] at hz
  linarith only [hz,mul_le_mul_of_nonneg_left h₃ hk.le,mul_lt_mul_of_pos_right hc (sq_pos_of_pos hD),
    mul_le_mul_of_nonneg_right hd (mul_nonneg hD.le (sub_nonneg.mpr hs)),
    mul_nonneg (mul_pos hk hm).le (sq_nonneg (s-c*D))]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
variable {α β γ : ℝ}

section
namespace FanEnds
variable (P : FanEnds X D s a b c)
include P

lemma chord_sq : dist b c^2 = 2*D^2*(1-cos (fanAngle (active X D) a)) := by
  have hc := bend_cos a b c
  have he := along_eq a b c
  rw [P.ua,P.uc] at hc he
  rw [P.angle]
  linarith only [hc,he]

lemma angles : 0 < fanAngle (active X D) a ∧ fanAngle (active X D) a < π/3 := by
  constructor
  · apply lt_of_mul_lt_mul_left _ P.pos.le
    rw [mul_zero]
    exact (dist_pos.mpr P.ne).trans_le P.chord
  have he : dist b c < D := P.ac.trans_lt P.gap
  have hh := (sq_lt_sq₀ dist_nonneg P.pos.le).mpr he
  by_contra! hl
  have ht := cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (show fanAngle (active X D) a ≤ π by rw [P.angle]; exact bend_pi _ _ _) hl
  rw [cos_pi_div_three] at ht
  linarith only [P.chord_sq,hh,mul_le_mul_of_nonneg_left ht (sq_nonneg D)]

lemma chord_eq : dist b c = fanChord D (fanAngle (active X D) a) := by
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < fanAngle (active X D) a/2 by linarith only [P.angles.1])
    (by linarith only [P.angles.2,pi_pos])
  apply (sq_eq_sq₀ dist_nonneg (show 0 ≤ fanChord D (fanAngle (active X D) a) by
    unfold fanChord; have := P.pos;positivity)).mp
  rw [P.chord_sq,fanChord_sq]

lemma angle_eq (L : FanEnds X D s u v w) (h : dist b c = dist v w) :
    fanAngle (active X D) a = fanAngle (active X D) u := by
  apply injOn_cos ⟨P.angles.1.le,by linarith only [P.angles.2,pi_pos]⟩
    ⟨L.angles.1.le,by linarith only [L.angles.2,pi_pos]⟩
  apply mul_left_cancel₀ (sq_pos_of_pos P.pos).ne'
  linarith only [P.chord_sq,L.chord_sq,congrArg (fun r : ℝ => r^2) h]

end FanEnds

lemma FullClaim.angles (F : FullClaim X D s t a u v b c z w)
    (K : FullClaim X D s t p i j q d x y) (G : HighField X D s t) :
    fanAngle (active X D) u = fanAngle (active X D) i ∧
    fanAngle (active X D) a = fanAngle (active X D) p := by
  have he := F.L.ends.angle_eq K.L.ends ((F.profile G).unique (K.profile G))
  refine ⟨he,deficit_inj F.L.ends.angles F.toFanEnds.angles K.toFanEnds.angles ?_⟩
  rw [deficit_symm,deficit_symm _ (fanAngle (active X D) p)]
  have k := F.equation G
  rw [he] at k
  rw [he]
  exact mul_left_cancel₀ (sq_pos_of_pos G.pos).ne' (k.trans (K.equation G).symm)

lemma HighField.at_end (G : HighField X D s t) (hu : u ∈ claimEnds X D s t) :
    ∃ a v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨hu,a,h,hua⟩ := mem_linked.mp hu
  exact ⟨a,G.claim_ends h (hubs_X hu) ((dist_comm _ _).trans hua)⟩

lemma WeakField.has_claim (G : WeakField X D s t l) (hj : 3 ≤ components X D) :
    (claims X D s t).Nonempty := by
  have h := G.improved (Or.inl hj) (show (1:ℝ)^2=1 by norm_num)
  apply card_pos.mp
  by_cases hn : (dualJumps X D s t 1).Nonempty
  · have := (G.dual_limit hj hn).1
    omega
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at h
  omega

structure AnglePattern (X : Finset Pt) (D s t l α β : ℝ) : Prop extends WeakWide X D s t l where
  full : (claims X D s t).Nonempty
  endAngle : ∀ a ∈ claimEnds X D s t, fanAngle (active X D) a = α
  centerAngle : ∀ a ∈ claims X D s t, fanAngle (active X D) a = β

structure ForestPattern (X : Finset Pt) (D s t l α β : ℝ) : Prop extends AnglePattern X D s t l α β where
  parts : MarkerLimit X D s t
  dual : (dualJumps X D s t 1).Nonempty →
    (dualJumps X D s t 1).card = 2 ∧ (claims X D s t).card ≤ 1
  different : α ≠ β

lemma WeakWide.angle_pattern (G : WeakWide X D s t l) (hc : (claims X D s t).Nonempty) :
    ∃ α β, AnglePattern X D s t l α β := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
  refine ⟨fanAngle (active X D) u,fanAngle (active X D) a,G,⟨a,ha⟩,?_,?_⟩
  · intro i hi
    obtain ⟨_,_,_,_,_,_,K⟩ := G.at_end hi
    exact (K.angles F G.toHighField).1
  intro p hp
  obtain ⟨_,_,_,_,_,_,K⟩ := G.full_claim hp
  exact (K.angles F G.toHighField).2
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section

def spine (X : Finset Pt) (D : ℝ) :=
  (active X D).filter fun a => ∀ u ∈ X, dist u a = D → a ∈ visible X u D

lemma spine_sub : spine X D ⊆ active X D := filter_subset _ _
lemma spine_X : spine X D ⊆ X := spine_sub.trans active_sub

namespace Top
variable (T : Top X D s)
include T

lemma hubs_spine : hubs X D ⊆ spine X D := by
  intro a ha
  exact mem_filter.mpr ⟨hubs_pin ha,fun _ _ h => T.hub_visible ha h⟩

lemma visible_spine (ha : a ∈ X) : visible X a D ⊆ spine X D := by
  intro b hb
  obtain ⟨hx,h⟩ := mem_shell.mp (visible_sub hb)
  refine mem_filter.mpr ⟨mem_pin' ha hx h,?_⟩
  intro u _ hub
  by_cases hh : a = u
  · rwa [← hh]
  exact T.visible_other hx hub ha hh ((dist_comm _ _).trans h)

lemma spine_neighbors (ha : a ∈ X) : shell (spine X D) a D = visible X a D := by
  ext b
  constructor
  · intro h
    obtain ⟨hb,h⟩ := mem_shell.mp h
    exact (mem_filter.mp hb).2 a ha h
  intro hb
  exact mem_shell.mpr ⟨T.visible_spine ha hb,(mem_shell.mp (visible_sub hb)).2⟩

lemma spine_two (ha : a ∈ X) : (shell (spine X D) a D).card ≤ 2 := by
  rw [T.spine_neighbors ha]
  exact T.fan_limit a

lemma spine_degree (ha : a ∈ active X D) :
    (shell (spine X D) a D).card = 1 + if a ∈ hubs X D then 1 else 0 := by
  rw [T.spine_neighbors (active_sub ha)]
  split
  · rename_i hh; exact T.ends_card hh
  rename_i hh
  have ht : a ∈ tipsD X D := mem_sdiff.mpr ⟨ha,hh⟩
  obtain ⟨b,hb,hab⟩ := active_support ha
  have h : b ∈ visible X a D := by
    refine mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub hb,hab⟩,b,active_sub hb,
      (ne_of_length hab T.pos).symm,?_⟩
    intro z hz
    obtain ⟨hz,haz⟩ := mem_shell.mp hz
    exact le_of_eq (congrArg (dist b) (tipsD_unique ht hz (active_sub hb) haz hab))
  exact le_antisymm ((card_le_card visible_sub).trans_eq (tipsD_one ht)) (card_pos.mpr ⟨_,h⟩)

lemma spine_incidence (ha : hubs X D ⊆ A) (hb : A ⊆ active X D) :
    betweenCount A (spine X D) D = A.card + (hubs X D).card := by
  have h : betweenCount A (spine X D) D =
      ∑ a ∈ A, (1 + if a ∈ hubs X D then 1 else 0) :=
    sum_congr rfl (fun _ hx => T.spine_degree (hb hx))
  rw [h,sum_add_distrib,sum_flag ha]
  simp

lemma spine_size : (spine X D).card = (hubs X D).card + 2*components X D := by
  have h := T.spine_incidence hubs_pin (Subset.refl _)
  rw [between_comm] at h
  have hh : betweenCount (active X D \ spine X D) (active X D) D =
      (active X D \ spine X D).card := by
    have h : betweenCount (active X D \ spine X D) (active X D) D =
        ∑ _a ∈ active X D \ spine X D, 1 := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
      rw [shell_active (active_sub ha),tipsD_one (mem_sdiff.mpr ⟨ha,fun k => hn (T.hubs_spine k)⟩)]
    simp [h]
  have k := between_sum (active X D) (active X D) (spine X D) D spine_sub
  rw [between_self _ T.pos,active_eq] at k
  have := T.component_edges
  have := card_sdiff_add_card_eq_card (show spine X D ⊆ active X D from spine_sub)
  omega

lemma spine_edges : distMult (spine X D) D = (hubs X D).card + components X D := by
  have h := T.spine_incidence T.hubs_spine spine_sub
  rw [between_self _ T.pos,T.spine_size] at h
  omega

end Top
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
variable {α β γ : ℝ}

section
namespace AnglePattern
variable (P : AnglePattern X D s t l α β)
include P

lemma ends : (claimEnds X D s t).Nonempty :=
  card_pos.mp ((card_pos.mpr P.full).trans (P.more_ends P.full))

lemma both : ∃ a u v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨a,ha⟩ := P.full
  exact ⟨a,P.full_claim ha⟩

lemma left : 0 < α ∧ α < π/3 := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end]
  exact F.L.ends.angles

lemma right : 0 < β ∧ β < π/3 := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.centerAngle _ F.marked]
  exact F.toFanEnds.angles

lemma relation : D^2*deficit α β = D^2-s^2 := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← P.centerAngle _ F.marked,deficit_symm]
  exact F.equation P.toHighField

lemma profile : ArcProfile D s t (fanChord D α) := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← F.L.ends.chord_eq]
  exact F.profile P.toHighField

lemma offset {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    Thin D s (p-q) ∧ l ≤ p-q := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← F.L.ends.chord_eq] at R
  rw [← F.L.radius R]
  exact ⟨F.L.thin,P.M.le F.L.xa F.L.xz F.L.az⟩

lemma chord_lb {b c m k : ℝ} (hs : c*D ≤ s) (hb : 0 ≤ b) (hm : 0 < m) (hk : 0 < k)
    (hp : m^2+b^2/4 ≤ 1) (he : 2*b^2 ≤ 1)
    (hd : 1 ≤ k*m*c) (hc : 4*c-1+k^2 < 2*k*m*(1+c^2-2*b^2)) : b*D < fanChord D α := by
  obtain ⟨hh,p,q,_,R,_⟩ := P.profile
  exact profile_cut R hh hs hb hm hk hp he hd hc (P.profile_gap P.profile R (P.offset R).2)

lemma fan_lb : 0.28*D < fanChord D α := by
  apply P.chord_lb (m:=0.99) (k:=1.57) P.lower <;> norm_num

lemma chord_width : fanChord D α ≤ D*α := by
  obtain ⟨_,_,_,_,_,_,_,F⟩ := P.both
  rw [← P.endAngle _ F.left_end,← F.L.ends.chord_eq]
  exact F.L.ends.chord

lemma center_lb : 0.28 < α := by
  apply lt_of_mul_lt_mul_right _ P.pos.le
  rw [mul_comm α]
  exact P.fan_lb.trans_le P.chord_width

lemma relation_sin :
    D^2-s^2+(fanChord D α)^2 = 2*D*fanChord D α*sin (α/2+β) := by
  have h := P.relation
  rw [deficit_sin] at h
  rw [fanChord_sq,fanChord]
  linarith only [h]

lemma radial_formula {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    p = D*cos (α/2) := by
  have hh := cos_pos_of_mem_Ioo (show α/2 ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [P.left.1,pi_pos],by linarith only [P.left.2,pi_pos]⟩)
  apply (sq_eq_sq₀ R.hp (mul_pos R.pos hh).le).mp
  rw [R.outer,fanChord]
  linarith only [congrArg (fun u => D^2*u) (sin_sq_add_cos_sq (α/2))]

lemma formula {p q : ℝ} (R : Radial D s s (fanChord D α) p q) :
    D^2-2*s^2+t^2 = 2*(p-q)*fanChord D α*sin (α+β) := by
  obtain ⟨hh,u,v,g,S,hg,he,hf⟩ := P.profile
  have hp := (sq_eq_sq₀ S.hp R.hp).mp (S.outer.trans R.outer.symm)
  have hq := (sq_eq_sq₀ S.hq R.hq).mp (S.inner.trans R.inner.symm)
  subst u v
  have hc := cos_pos_of_mem_Ioo (show α/2+β ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [P.left.1,P.right.1,pi_pos],by linarith only [P.left.2,P.right.2]⟩)
  have eg : g = D*fanChord D α*cos (α/2+β) := by
    apply (sq_eq_sq₀ hg.le (mul_pos (mul_pos R.pos hh) hc).le).mp
    rw [he,P.relation_sin]
    linarith only [congrArg (fun u => D^2*(fanChord D α)^2*u) (sin_sq_add_cos_sq (α/2+β))]
  rw [P.relation_sin,eg] at hf
  apply mul_left_cancel₀ (sq_pos_of_pos R.pos).ne'
  rw [hf,P.radial_formula R,show α+β=α/2+(α/2+β) by ring,sin_add (α/2) (α/2+β),fanChord]
  ring

lemma equal_ratio (he : α = β) : s = D*(2*cos α-1) := by
  have h := P.relation
  rw [← he,deficit,← two_mul α,cos_two_mul] at h
  have hc := cos_lt_cos_of_nonneg_of_le_pi P.left.1.le
    (show π/3 ≤ π by linarith only [pi_pos]) P.left.2
  rw [cos_pi_div_three] at hc
  apply (sq_eq_sq₀ P.positive.le (mul_pos P.pos (by linarith only [hc])).le).mp
  linarith only [h]

end AnglePattern
end

section
namespace AnglePattern
variable (P : AnglePattern X D s t l α β)
include P

lemma partial_angle (h : A ⊆ hubs X D) :
    D*(∑ a ∈ A, fanAngle (active X D) a) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  have hh := sum_le_sum_of_subset_of_nonneg h (f:=widthD X D)
    (fun a _ _ => widthD_nonneg a P.pos)
  have he : (∑ a ∈ A, widthD X D a) = D*(∑ a ∈ A, fanAngle (active X D) a) := by
    rw [mul_sum];rfl
  linarith only [he,hh,P.span]

lemma triple (hj : 3 ≤ components X D) : D*(β+α+α) + 6*√(D^2-s^2) ≤ π*D := by
  obtain ⟨a,u,v,_,_,_,_,F⟩ := P.both
  have hh : ({a,u,v} : Finset Pt) ⊆ hubs X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.vu,F.L.hub,F.R.hub⟩
  have k := P.partial_angle hh
  have hn : (3:ℝ) ≤ components X D := by exact_mod_cast hj
  rw [sum_insert (by simp [F.U.ne,F.V.ne]),sum_insert (by simp [F.ne]),sum_singleton,
    P.centerAngle _ F.marked,P.endAngle _ F.left_end,P.endAngle _ F.swap.left_end] at k
  linarith only [k,mul_le_mul_of_nonneg_right hn (sqrt_nonneg (D^2-s^2))]

lemma different_three (hj : 3 ≤ components X D) : α ≠ β := by
  intro he
  have h : s ≤ 0.922*D := by
    apply le_of_mul_le_mul_left _ P.pos
    have hh := (sq_lt_sq₀ (show 0 ≤ 0.28*D by have := P.pos;positivity)
      P.profile.1.le).mpr P.fan_lb
    rw [fanChord_sq] at hh
    linarith only [congrArg (fun u => D*u) (P.equal_ratio he),hh,sq_pos_of_pos P.pos]
  have hk : 0.386*D ≤ √(D^2-s^2) := by
    have := P.pos
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [(sq_le_sq₀ P.positive.le (by positivity)).mpr h,sq_pos_of_pos P.pos]
  have hh := P.triple hj
  rw [← he] at hh
  linarith only [hh,hk,mul_lt_mul_of_pos_left P.center_lb P.pos,
    mul_lt_mul_of_pos_right pi_lt_d20 P.pos,P.pos]

end AnglePattern

lemma HighSmall.forest_pattern (G : HighSmall X D s t l) (hj : 3 ≤ components X D) :
    ∃ α β, ForestPattern X D s t l α β := by
  have W := G.weakWide hj
  obtain ⟨α,β,P⟩ := W.angle_pattern (W.has_claim hj)
  exact ⟨α,β,P,Or.inl hj,G.dual_limit hj,P.different_three hj⟩

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma distinct : Disjoint (claimEnds X D s t) (claims X D s t) := by
  exact disjoint_left.mpr fun a ha hb => P.different ((P.endAngle a ha).symm.trans (P.centerAngle a hb))

lemma angles_total :
    D*((claimEnds X D s t).card*α+(claims X D s t).card*β) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  have h := P.partial_angle (union_subset (claimEnds_sub (X:=X) (D:=D) (s:=s) (t:=t))
    (show claims X D s t ⊆ hubs X D from filter_subset _ _))
  rw [sum_union P.distinct,sum_congr rfl P.endAngle,sum_congr rfl P.centerAngle,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

lemma count_span {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) :
    D*(i*α + j*β) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  apply le_trans _ P.angles_total
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) P.left.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) P.right.1.le)) P.pos.le) _

lemma end_span {i : ℕ} (hi : i ≤ (claimEnds X D s t).card) :
    D*(i*α) + 2*(components X D:ℝ)*√(D^2-s^2) ≤ π*D := by
  simpa using P.count_span hi (Nat.zero_le _)

lemma limited {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) :
    D*(i*α + j*β) + 2*√(D^2-s^2) ≤ π*D := by
  have h₁ : (1:ℝ) ≤ components X D := by exact_mod_cast P.positive_components
  linarith only [P.count_span hi hj,mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (D^2-s^2))]

lemma many_hubs {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) : i+j ≤ (hubs X D).card := by
  have h := card_le_card (union_subset (claimEnds_sub (X:=X) (D:=D) (s:=s) (t:=t))
    (show claims X D s t ⊆ hubs X D from filter_subset _ _))
  rw [card_union_of_disjoint P.distinct] at h
  omega

end ForestPattern
end

section
lemma HighSmall.near_angle (G : HighSmall X D s t l) (ha : a ∈ nearHubs X D l)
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

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma saved : (claims X D s t).card ≤ (savedHubs X D l).card := by
  by_cases h : ∃ a ∈ claims X D s t, a ∈ nearHubs X D l
  · obtain ⟨a,ha,hn⟩ := h
    apply (P.more_ends P.full).le.trans
    apply card_le_card
    intro u hu
    obtain ⟨p,v,b,c,z,w,F⟩ := P.at_end hu
    refine mem_filter.mpr ⟨F.L.hub,P.fixed_empty F.L,⟨p,mem_shell.mpr ⟨F.vu,F.L.ab⟩⟩,?_⟩
    intro hh
    exact P.different ((P.endAngle _ hu).symm.trans ((P.near_angle hh hn).trans (P.centerAngle _ ha)))
  apply card_le_card
  intro a ha
  obtain ⟨he,hc⟩ := P.claim_clear ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he,card_pos.mp (by omega),fun hn => h ⟨a,ha,hn⟩⟩

lemma short_need :
    (claims X D s t).card + (boundaryPts X X D s t).card <
      distMult (boundaryPts X X D s t) l + lostMiddle X D s t + (starExceptions X D s l).card +
      3*(oneT X X D s t).card + (oneT X X D s t).card.choose 2 + 5*(zeroT X X D s t).card := by
  have := P.saved
  have := P.star_need
  have := P.short_with_loss
  omega

lemma short_need' :
    (claims X D s t).card < lostMiddle X D s t + (starExceptions X D s l).card +
      3*(oneT X X D s t).card + (oneT X X D s t).card.choose 2 + 5*(zeroT X X D s t).card := by
  have h := bound_between (fun _ hx => P.boundary_two hx)
  rw [between_self _ P.M.pos] at h
  have := P.short_need
  omega

lemma long_need :
    4+4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        2*lostMiddle X D s t + 2*(starExceptions X D s l).card + hubRemainder X D s t ≤
      2*(claims X D s t).card + (dualJumps X D s t 1).card := by
  have := P.star_save 1
  have := P.improved P.parts (show (1:ℝ)^2=1 by norm_num)
  omega

lemma no_dual : dualJumps X D s t 1 = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro h
  obtain ⟨_,_⟩ := P.dual h
  have := P.long_need
  have hn := P.short_need'
  have hk : (oneT X X D s t).card = 0 := by omega
  rw [hk,show Nat.choose 0 2 = 0 by decide] at hn
  omega

lemma four : 4 ≤ (claims X D s t).card := by
  by_contra! hn
  have h := P.long_need
  rw [P.no_dual,card_empty] at h
  have k := P.short_need'
  have hh : (oneT X X D s t).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  omega

lemma five : 5 ≤ (claimEnds X D s t).card := by
  have := P.more_ends P.full
  have := P.four
  omega

end ForestPattern
end

section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma spread_floor {i : ℕ} {c r : ℝ} (hi : i ≤ (claimEnds X D s t).card)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (he : r^2+c^2 ≤ 1)
    (hk : 3.1416 ≤ (2+0.707*(i+3:ℝ))*r) : c*D < s := by
  have hd := P.pos
  have hm := P.many_hubs hi P.four
  have he' := P.hub_edges
  have hj := P.positive_components
  have hh : (1:ℝ) ≤ components X D := by exact_mod_cast (show 1 ≤ components X D from hj)
  have hh' : (i:ℝ)+4 ≤ distMult (hubs X D) D+(components X D:ℝ) := by
    exact_mod_cast (show i+4 ≤ distMult (hubs X D) D+components X D by omega)
  have hf : 2+0.707*(i+3:ℝ) ≤ 2*(components X D:ℝ)+0.707*(distMult (hubs X D) D:ℝ) := by
    linarith only [hh,hh']
  have h₁ := (mul_le_mul_of_nonneg_right hf (sqrt_nonneg (D^2-s^2))).trans P.diam_spread
  have h₂ : √(D^2-s^2) < r*D := by
    by_contra! hn
    have h₃ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2+0.707*(i+3:ℝ) by positivity)
    linarith only [h₁,h₃,mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (show π < 3.1416 by linarith only [pi_lt_d20]) hk) hd]
  have h₄ := (sq_lt_sq₀ (sqrt_nonneg _) (mul_nonneg hr hd.le)).mpr h₂
  rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))] at h₄
  apply (sq_lt_sq₀ (mul_nonneg hc hd.le) P.positive.le).mp
  linarith only [h₄,mul_le_mul_of_nonneg_right he (sq_nonneg D)]

lemma limit_pair {i j : ℕ} (hi : i ≤ (claimEnds X D s t).card)
    (hj : j ≤ (claims X D s t).card) : i*α+j*β ≤ π := by
  apply le_of_mul_le_mul_left _ P.pos
  linarith only [P.limited hi hj,sqrt_nonneg (D^2-s^2)]

lemma limit {i : ℕ} (hi : i ≤ (claimEnds X D s t).card) : i*α ≤ π := by
  simpa using P.limit_pair hi (Nat.zero_le _)

lemma nine : (claimEnds X D s t).card ≤ 9 := by
  by_contra! h
  have hn : 10 ≤ (claimEnds X D s t).card := by omega
  have hi := P.limit hn
  have hs : 0.95*D < s := by apply P.spread_floor (r:=0.3) hn <;> norm_num
  have hq : 0.32*D < fanChord D α := by
    apply P.chord_lb (m:=0.987) (k:=1.674) hs.le <;> norm_num
  norm_num at hi
  linarith only [mul_le_mul_of_nonneg_left hi P.pos.le,hq,P.chord_width,
    mul_lt_mul_of_pos_right pi_lt_d20 P.pos,P.pos]

lemma five_span : 5*α ≤ π := by simpa using P.limit P.five

lemma short_chord (ha : 5*α ≤ π) : fanChord D α ≤ 0.623*D := by
  have hx := cos_lower P.left.1.le (show α ≤ 0.629 by linarith only [ha,pi_lt_d20])
    (by norm_num)
  apply (sq_le_sq₀ P.profile.1.le (by have := P.pos;positivity)).mp
  rw [fanChord_sq]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg D),sq_nonneg D]

lemma midpoint_radius {p q : ℝ} (R : Radial D s s (fanChord D α) p q) (ha : 5*α ≤ π) :
    0.95*D ≤ p := by
  apply (sq_le_sq₀ (by have := P.pos;positivity) R.hp).mp
  have h := (sq_le_sq₀ P.profile.1.le (by have := P.pos;positivity)).mpr (P.short_chord ha)
  linarith only [R.outer,h,sq_nonneg D]

lemma ratio_estimate {p q : ℝ} (R : Radial D s s (fanChord D α) p q) {c : ℝ}
    (hc : 2*α*(α+β) ≤ c) :
    D^2-2*s^2+t^2 ≤ c*D*(p-q) := by
  have h₁ := sin_le (add_nonneg P.left.1.le P.right.1.le)
  have h₂ : 2*fanChord D α*sin (α+β) ≤ c*D := by
    linarith only [mul_le_mul_of_nonneg_left h₁ P.profile.1.le,
      mul_le_mul_of_nonneg_right P.chord_width (add_nonneg P.left.1.le P.right.1.le),
      mul_le_mul_of_nonneg_left hc P.pos.le]
  linarith only [P.formula R,mul_le_mul_of_nonneg_right h₂ R.diff.le]

lemma good_ratio : 27*(D^2-s^2) < 50*(s^2-t^2) := by
  obtain ⟨hf,p,q,g,R,_,_⟩ := P.profile
  have hd := P.pos
  have h₁ := P.limit_pair P.five P.four
  norm_num at h₁
  have h₂ : α ≤ 0.629 := by linarith only [P.five_span,pi_lt_d20]
  have h₃ : 2*α*(α+β) ≤ 0.8 := by
    have h₄ : 4*(α+β) ≤ 3.142-α := by linarith only [h₁,pi_lt_d20]
    linarith only [mul_le_mul_of_nonneg_left h₄ P.left.1.le,
      mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 3.142-α-0.629 by linarith only [h₂])]
  have hp := P.midpoint_radius R P.five_span
  have hq : 0.8*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [R.inner,P.major,(sq_le_sq₀ hf.le (by positivity)).mpr (P.short_chord P.five_span),
      sq_nonneg D]
  have h₅ : 0.8*D < 0.46*(p+q) := by linarith only [hd,hp,hq]
  linarith only [P.ratio_estimate R h₃,mul_lt_mul_of_pos_right h₅ R.diff,R.inner,R.outer]

end ForestPattern
end

section
def jointEnds (X : Finset Pt) (D s t : ℝ) :=
  heavy (hubs X D) (claims X D s t) D

lemma claims_sub : claims X D s t ⊆ hubs X D := filter_subset _ _

structure ClaimPair (X : Finset Pt) (D s t : ℝ) (a b c d u : Pt) : Prop
    extends FanEnds X D s a b c where
  L : FanEnds X D s b a d
  R : FanEnds X D s c a u
  hb : b ∈ claims X D s t
  hc' : c ∈ claims X D s t
  cd : dist c d = s
  bu : dist b u = s

lemma HighField.claim_edge (G : HighField X D s t) (F : FanEnds X D s a b c)
    (hb : b ∈ claims X D s t) : ∃ d, FanEnds X D s b a d ∧ dist c d = s := by
  obtain ⟨d,x,i,z,w,H⟩ := G.claim_ends hb F.xu ((dist_comm _ _).trans F.ua)
  obtain rfl := (F.cases H.L.swap.visible_b).resolve_left H.L.ne.symm
  exact ⟨d,H.toFanEnds,(dist_comm _ _).trans (H.swap.uc' G)⟩

lemma HighField.claim_joint (G : HighField X D s t) (ha : a ∈ jointEnds X D s t) :
    ∃ b c d u, ClaimPair X D s t a b c d u := by
  obtain ⟨hh,h⟩ := mem_heavy.mp ha
  obtain ⟨b,hb,c,hc,hn⟩ := one_lt_card.mp h
  have L : FanEnds X D s a b c :=
    ⟨G.toTop,hh,G.hub_visible (claims_sub (shell_sub hb)) (mem_shell.mp hb).2,
      G.hub_visible (claims_sub (shell_sub hc)) (mem_shell.mp hc).2,hn⟩
  obtain ⟨d,F,hcd⟩ := G.claim_edge L (shell_sub hb)
  obtain ⟨u,K,hbu⟩ := G.claim_edge L.rev (shell_sub hc)
  exact ⟨b,c,d,u,L,F,K,shell_sub hb,shell_sub hc,hcd,hbu⟩

namespace ClaimPair
variable (J : ClaimPair X D s t a b c d u) (G : HighField X D s t)
include J

lemma swap : ClaimPair X D s t a c b u d := ⟨J.rev,J.R,J.L,J.hc',J.hb,J.bu,J.cd⟩

lemma edge : FanEdge X D s a b c d :=
  ⟨J.xu,J.xa,J.xc,J.L.xc,J.ua,J.uc,J.L.uc,J.cd,J.ne.symm,J.L.ne.symm⟩

lemma marked : a ∈ claimEnds X D s t :=
  mem_linked.mpr ⟨J.vu,b,J.hb,J.ua⟩

lemma hub_shell : shell (hubs X D) a D = {b,c} := by
  symm
  apply eq_of_subset_of_card_le _ (by simpa [J.ne] using J.hubs_two a)
  rw [insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_shell.mpr ⟨J.L.vu,J.ua⟩,mem_shell.mpr ⟨J.R.vu,J.uc⟩⟩

include G

lemma exact_a (hx : x ∈ X) (hax : dist a x = D) : x = b ∨ x = c := by
  obtain ⟨_,_,_,_,_,_,F⟩ := G.at_end J.marked
  by_cases h : x ∈ visible X a D
  · exact J.cases h
  have hm := mem_middleD.mpr (show x ∈ X ∧ dist a x = D ∧ x ∉ visible X a D from ⟨hx,hax,h⟩)
  rw [G.fixed_empty F.L] at hm
  exact (notMem_empty _ hm).elim

lemma exact_b (hx : x ∈ X) (hbx : dist b x = D) : x = a ∨ x = d := by
  by_cases h : x ∈ visible X b D
  · exact J.L.cases h
  have hm := mem_middleD.mpr (show x ∈ X ∧ dist b x = D ∧ x ∉ visible X b D from ⟨hx,hbx,h⟩)
  rw [(G.claim_clear J.hb).1] at hm
  exact (notMem_empty _ hm).elim

lemma target (F : FanSeat X D s t b a z) : dist z d = t := by
  obtain ⟨x,hx,hbx,hzx⟩ := F.exists_t
  obtain rfl := (J.exact_b G hx hbx).resolve_left (fun h => G.lt.ne (hzx.symm.trans (h.symm ▸ F.za)))
  exact hzx

end ClaimPair
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def VertexCoverD (C : Finset Pt) (D : ℝ) (A : Finset Pt) :=
  ∀ ⦃x y⦄, x ∈ C → y ∈ C → dist x y = D → x ∈ A ∨ y ∈ A

lemma VertexCoverD.edge_count (H : VertexCoverD C D A) (hd : 0 < D) (hs : A ⊆ C) :
    distMult C D + distMult A D = betweenCount A C D := by
  have he : distMult (C \ A) D = 0 := by
    apply empty_mult hd
    intro x hx y hy hxy
    exact (H (sdiff_subset hx) (sdiff_subset hy) hxy).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  have hh := between_sum C A A D hs
  rw [between_self _ hd,between_comm (C \ A),between_comm C] at hh
  rw [split_mult hs hd]
  omega
lemma Top.spine_cover (G : Top X D s) (hs : A ⊆ spine X D)
    (hc : VertexCoverD (spine X D) D A) :
    (hubs X D).card + components X D + distMult A D ≤ 2*A.card := by
  have h := hc.edge_count G.pos hs
  rw [G.spine_edges] at h
  have hh : betweenCount A (spine X D) D ≤ A.card*2 :=
    bound_between (fun _ hx => G.spine_two (spine_X (hs hx)))
  omega

lemma HighField.twin_limit (P : HighField X D s t)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ rest X D)
    (hab : dist a b = s) (hax : dist a x = s) (hbx : t ≤ dist b x) :
    (hubs X D).card + components X D ≤ 8 := by
  let V := shell (spine X D) a D ∪ shell (spine X D) b D
  have hs : V ⊆ spine X D := union_subset shell_sub shell_sub
  have hv : VertexCoverD (spine X D) D V := by
    intro u v hu hv huv
    have h₁ := (P.rest_limit hx (spine_X hu)).trans_lt P.gap
    have h₂ := (P.rest_limit hx (spine_X hv)).trans_lt P.gap
    have := h₁.ne
    have := h₂.ne
    simp only [V,mem_union,mem_shell,hu,hv,true_and]
    rcases P.cover ha hb (rest_sub hx) hab hax hbx (spine_X hu) (spine_X hv)
      huv with h|h|h|h|h|h <;> tauto
  have hh := P.spine_cover hs hv
  have hk : V.card ≤ 2+2 := (card_union_le _ _).trans (Nat.add_le_add (P.spine_two ha) (P.spine_two hb))
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
variable {α β γ : ℝ}

section
namespace ClaimPair
variable (J : ClaimPair X D s t a b c d u) (P : ForestPattern X D s t l α β)
include J P

lemma equal : dist a d = dist a u := by
  rw [J.L.chord_eq,J.R.chord_eq,P.centerAngle b J.hb,P.centerAngle c J.hc']

lemma no_front : ¬FrontSeat X D s t b a := by
  intro h
  obtain ⟨x,z,F,M⟩ := J.rev.forward P.toHighField h
  have ex := (J.swap.exact_b P.toHighField F.xc F.ac).resolve_left F.ne.symm
  subst x
  have hi : ArcProfile D s t (dist a u) := by
    obtain ⟨e,he,ht,hk⟩ := J.swap.edge.orientation P.toTop
    have hh := J.edge.next_r P.toTop P.positive (sign_neg he)
      (by rwa [turn_swap,neg_mul,mul_neg,neg_neg])
    apply F.forest_profile P.toHighField J.cd (J.equal P) (J.target P.toHighField M)
    exact Spin.opposed hk (spin_neg.mp hh) he
  obtain ⟨_,_,_,_,_,_,K⟩ := P.at_end J.marked
  have he := F.ends.angle_eq K.L.ends (hi.unique (K.profile P.toHighField))
  exact P.different ((P.endAngle a J.marked).symm.trans (he.symm.trans (P.centerAngle c J.hc')))

lemma no_double (haz : dist a z = s) (hzd : dist z d = t) (hzu : dist z u = t) : False := by
  obtain ⟨_,p,q,_,R,_,_⟩ := P.profile
  have hn : d ≠ u := by rintro rfl;exact P.gap.ne (J.cd.symm.trans J.R.uc)
  have hw : dist b c = fanChord D α := by rw [J.chord_eq,P.endAngle _ J.marked]
  have hi := P.product J.edge
  rw [hw] at hi
  have ho := R.outer
  rw [← hw] at ho
  have ht := midpoint_equation P.positive P.tpos P.lt R.hp haz rfl (J.equal P).symm hn hzd hzu
    J.ua J.uc J.ne J.L.uc J.bu J.cd J.R.uc ho
  exact P.good_ratio.not_ge (midpoint_upper P.pos P.positive P.gap
    (P.midpoint_radius R P.five_span) R.outer hi dist_nonneg P.profile.1.le
    (ht.resolve_right ((sq_lt_sq₀ P.positive.le P.pos.le).mpr P.gap).not_ge))

lemma no_nodes (hz : z ∈ lastLayer X D s) (F : FanSeat X D s t b a z) :
    tDegree X D s t z = 0 := by
  have hd := J.target P.toHighField F
  obtain ⟨e,R⟩ := P.reach hz J.xu (pin_outer J.L.V.right) F.za hd
  by_contra h
  obtain ⟨x,hx,hzx⟩ := tDegree_pos.mp (Nat.pos_of_ne_zero h)
  have hcx := (R.outside (R.reverse_side J.L.U J.L.V hx hzx) hx hzx J.V.flip J.cd.le).1
  have hxd := P.shared_far J.xc (last_rest hz) (outer_ne_last (pin_outer J.L.V.right) hx)
    hd hzx J.cd hcx
  have h₁ := P.twin_limit J.xc J.L.xc (last_rest hx) J.cd hcx hxd
  have h₂ := P.many_hubs P.five P.four
  omega

end ClaimPair
end

section
namespace ClaimPair
variable (J : ClaimPair X D s t a b c d u) (P : ForestPattern X D s t l α β)
include J P

lemma lone (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z) :
    (shell (outer X D s) z s).card ≤ 1 := by
  by_contra! h
  exact J.no_front P ⟨z,P.heavy_last hz h,F⟩

lemma sole_t (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z)
    (hx : x ∈ outer X D s) (hzx : dist z x = t) : x = d := by
  obtain ⟨e,R⟩ := P.reach (single_last hz) J.xu hx F.za hzx
  have ho := J.lone P hz F
  have hh : SameFan X D a x := by
    by_contra h
    obtain ⟨i,j,K⟩ := R.next_jump ho h
    have S := (P.seam_outer J.U.left).mp K.seam
    have hn := (mem_sdiff.mp (P.seam_leaf S J.vu)).2
    rcases J.exact_a P.toHighField (active_sub S.right) (P.base_pin S.toBase) with h'|h'
    · exact hn (h'.symm ▸ J.L.vu)
    · exact hn (h'.symm ▸ J.R.vu)
  obtain ⟨i,U,X'⟩ := hh
  have hn := R.face.bc.symm
  rcases J.exact_a P.toHighField (active_sub U.left) ((dist_comm a i).trans (P.base_pin U)) with hi|hi
  · subst i
    exact (J.exact_b P.toHighField (outer_X hx) (P.base_pin X')).resolve_left hn
  subst i
  have hu := (J.swap.exact_b P.toHighField (outer_X hx) (P.base_pin X')).resolve_left hn
  exact (J.no_double P F.az (J.target P.toHighField F) (hu ▸ hzx)).elim

lemma positive (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z) (e : ℝ) :
    z ∉ bareLayer X D s t ∧ 1 ≤ layerSlack X D s t e z := by
  constructor
  · intro h
    have k := bare_no_t h (Subset.refl X)
    exact notMem_empty d (k ▸ (show d ∈ shell X z t from
      mem_shell.mpr ⟨J.L.xc,J.target P.toHighField F⟩))
  have ht : (shell (outer X D s) z t).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact (J.sole_t P hz F (shell_sub hx) (mem_shell.mp hx).2).trans
      (J.sole_t P hz F (shell_sub hy) (mem_shell.mp hy).2).symm
  have hk := single_charge hz t
  rw [nodes,J.no_nodes P (single_last hz) F] at hk
  have := F.paid_one.trans (layerPrice_ge hz t)
  have := J.lone P hz F
  unfold layerSlack
  omega

lemma only (hz : z ∈ singleEnd X D s) (F : FanSeat X D s t b a z)
    (K : FanSeat X D s t p q z) : a = q ∧ b = p := by
  have hq := card_le_one.mp (J.lone P hz F) _ (mem_shell.mpr ⟨pin_outer J.U.left,F.za⟩)
    _ (mem_shell.mpr ⟨pin_outer K.base.right,K.za⟩)
  subst q
  refine ⟨rfl,?_⟩
  rcases J.exact_a P.toHighField K.xu K.au with hp|hp
  · exact hp.symm
  subst p
  exact (J.no_double P F.az (J.target P.toHighField F) (J.swap.target P.toHighField K)).elim

end ClaimPair
end

section
def paidJoints (X : Finset Pt) (D s t : ℝ) :=
  (links (hubs X D) (jointEnds X D s t) D).filter fun o =>
    ∃ z ∈ singleEnd X D s, FanSeat X D s t o.1 o.2 z

def otherSavings (X : Finset Pt) (D s t e : ℝ) :=
  (lastLayer X D s \ bareLayer X D s t).filter fun z => 1 ≤ layerSlack X D s t e z

lemma HighField.joint_at (G : HighField X D s t) (ha : a ∈ jointEnds X D s t)
    (hb : b ∈ hubs X D) (hba : dist b a = D) : ∃ c d u, ClaimPair X D s t a b c d u := by
  obtain ⟨i,j,d,u,J⟩ := G.claim_joint ha
  rcases J.exact_a G (hubs_X hb) ((dist_comm _ _).trans hba) with h|h
  · subst i;exact ⟨_,_,_,J⟩
  subst j;exact ⟨_,_,_,J.swap⟩

lemma HighField.joint_count (G : HighField X D s t) :
    2*(claims X D s t).card ≤ (claimEnds X D s t).card + (jointEnds X D s t).card := by
  have h : betweenCount (claims X D s t) (hubs X D) D = 2*(claims X D s t).card := by
    have hh := sum_congr (s₁:=claims X D s t) rfl (fun _ ha => (G.claim_clear ha).2)
    rw [sum_const,smul_eq_mul,mul_comm] at hh
    exact hh
  rw [← h,between_comm,claimEnds,linked_count,jointEnds,heavy,card_filter,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have := (card_le_card (shell_mono (x:=a) (l:=D) (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)))).trans
    (G.hubs_two a)
  split <;> split <;> omega

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma joint_prices : 2*(jointEnds X D s t).card ≤
    (paidJoints X D s t).card + hubRemainder X D s t := by
  have h : (paidJoints X D s t).card =
      ∑ a ∈ jointEnds X D s t, ∑ b ∈ shell (hubs X D) a D, insidePrice X D s t b a := by
    rw [paidJoints,← flags_card,sum_links_right]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,_,J⟩ := P.joint_at ha (shell_sub hb) ((dist_comm _ _).trans (mem_shell.mp hb).2)
    exact (if_neg (J.no_front P)).symm
  rw [h]
  have hi : (∑ a ∈ jointEnds X D s t, insideSlack X D s t a) ≤ hubRemainder X D s t :=
    sum_le_sum_of_subset (show jointEnds X D s t ⊆ hubs X D from heavy_sub)
  apply le_trans _ (Nat.add_le_add_left hi _)
  rw [← sum_add_distrib,← show (∑ _a ∈ jointEnds X D s t, 2) = 2*(jointEnds X D s t).card by
    rw [sum_const,smul_eq_mul,mul_comm]]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨_,_,_,_,J⟩ := P.claim_joint ha
  have hh : (shell (hubs X D) a D).card = 2 := by simp [J.hub_shell,J.ne]
  unfold insideSlack
  omega

lemma joint_pay (e : ℝ) : (paidJoints X D s t).card ≤ (otherSavings X D s t e).card := by
  apply relation_bound (fun o z => z ∈ singleEnd X D s ∧ FanSeat X D s t o.1 o.2 z)
  · rintro ⟨b,a⟩ h
    obtain ⟨hm,z,hz,F⟩ := mem_filter.mp h
    obtain ⟨hb,ha,hba⟩ := mem_links.mp hm
    obtain ⟨_,_,_,J⟩ := P.joint_at ha hb hba
    have hh := J.positive P hz F e
    exact ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨single_last hz,hh.1⟩,hh.2⟩,hz,F⟩
  rintro ⟨b,a⟩ h ⟨i,j⟩ _ z _ ⟨hz,F⟩ ⟨_,K⟩
  obtain ⟨hb,ha,hba⟩ := mem_links.mp (mem_filter.mp h).1
  obtain ⟨_,_,_,J⟩ := P.joint_at ha hb hba
  obtain ⟨he,hf⟩ := J.only P hz F K
  exact Prod.ext hf he

lemma both_savings (e : ℝ) :
    2*(starExceptions X D s l).card + 2*(jointEnds X D s t).card ≤
      layerRemainder X D s t e + hubRemainder X D s t := by
  have h₁ := sum_le_sum (fun w hw => bare_save (X:=X) (D:=D) (s:=s) (t:=t) (w:=w) hw e)
  rw [sum_const,smul_eq_mul,mul_comm] at h₁
  have h₂ : (otherSavings X D s t e).card ≤
      ∑ z ∈ lastLayer X D s \ bareLayer X D s t, layerSlack X D s t e z :=
    sum_lower _ (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have h₃ := sum_sdiff (f:=layerSlack X D s t e) (bare_sub (X:=X) (D:=D) (s:=s) (t:=t))
  have := P.joint_pay e
  have := P.joint_prices
  have := P.star_bound
  unfold layerRemainder
  omega

end ForestPattern
end

section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma need_joint :
    2+2*(zeroT X X D s t).card + (oneT X X D s t).card +
      lostMiddle X D s t + (starExceptions X D s l).card + (jointEnds X D s t).card ≤
        (claims X D s t).card := by
  have h := P.improved P.parts (show (1:ℝ)^2=1 by norm_num)
  rw [P.no_dual,card_empty] at h
  have := P.both_savings 1
  omega

lemma need_two :
    2*(zeroT X X D s t).card + (oneT X X D s t).card +
      lostMiddle X D s t + (starExceptions X D s l).card = 2 := by
  have := P.need_joint
  have := P.joint_count
  have := P.four
  have := P.nine
  have := P.short_need'
  by_cases k : (oneT X X D s t).card < 2
  · have h := Nat.choose_eq_zero_of_lt k
    omega
  omega

lemma eight : 8 ≤ (claimEnds X D s t).card := by
  have := P.need_two
  have := P.need_joint
  have := P.joint_count
  have := P.four
  omega

lemma small_loss : (boundaryPts X X D s t).card < distMult (boundaryPts X X D s t) l + 4 := by
  have := P.need_two
  have := P.four
  have := P.short_need
  by_cases h : (oneT X X D s t).card < 2
  · have := Nat.choose_eq_zero_of_lt h
    omega
  have k : (oneT X X D s t).card = 2 := by omega
  have h' : (oneT X X D s t).card.choose 2 = 1 := by rw [k];decide
  omega

lemma upper_chord : fanChord D α ≤ 0.393*D := by
  have h := P.limit P.eight
  norm_num at h
  have k : α ≤ 0.393 := by linarith only [h,pi_lt_d20]
  linarith only [P.chord_width,mul_le_mul_of_nonneg_left k P.pos.le]

lemma very_high : 0.96*D < s := by
  by_contra! hn
  have hd := P.pos
  have hp := (sq_le_sq₀ P.positive.le (by positivity)).mpr hn
  have h₁ : 0.28*D ≤ √(D^2-s^2) := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [hp]
  obtain ⟨a,u,v,b,c,z,w,F⟩ := P.both
  have hu : dist u v ≤ D*β := by
    rw [← P.centerAngle _ F.marked]
    exact F.toFanEnds.chord
  have hb : dist a b ≤ 0.393*D := by
    rw [F.L.ends.chord_eq,P.endAngle _ F.left_end]
    exact P.upper_chord
  have h₂ : 0.099*D ≤ D*β := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hp,F.toFanEnds.benefit F.L.ends,
      mul_le_mul hu hb dist_nonneg (dist_nonneg.trans hu),sq_nonneg D]
  have h₃ := P.limited P.eight P.four
  norm_num at h₃
  linarith only [h₁,h₂,h₃,P.fan_lb,P.chord_width,mul_lt_mul_of_pos_right pi_lt_d20 hd,hd]

end ForestPattern
end

section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma steep : 1.6*D*l < s^2-t^2 := by
  obtain ⟨hf,p,q,g,R,_,_⟩ := P.profile
  have hd := P.pos
  have hs := P.positive
  have hh := (sq_le_sq₀ hf.le (by positivity)).mpr P.upper_chord
  have he := (sq_lt_sq₀ (by positivity) hs.le).mpr P.very_high
  have hp : 0.98*D ≤ p := by
    apply (sq_le_sq₀ (by positivity) R.hp).mp
    linarith only [hh,R.outer,sq_pos_of_pos hd]
  have hq : 0.938*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [hh,R.inner,he,sq_pos_of_pos hd]
  have hm := P.limit_pair P.eight P.four
  norm_num at hm
  have hi : 2*α*(α+β) ≤ 0.31 := by
    linarith only [mul_le_mul_of_nonneg_left
      (show 4*(α+β) ≤ 3.142-4*α by linarith only [hm,pi_lt_d20]) P.left.1.le,
      sq_nonneg (4*α-1.571)]
  have hk : 1.6*D < p+q-0.31*D := by linarith only [hp,hq,hd]
  linarith only [P.ratio_estimate R hi,R.outer,R.inner,mul_lt_mul_of_pos_right hk R.diff,
    mul_le_mul_of_nonneg_left (P.offset R).2 hd.le]

lemma side_t (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t)
    (hx : x ∈ rest X D) (hzx : dist z x = l) : dist x b ≤ t := by
  apply P.cap_t (rest_sub hx) F.xb
  apply (P.rest_limit hx F.xb).lt_of_ne
  intro hxb
  have hc : dist x c ≤ t := by
    apply P.cap_t (rest_sub hx) F.xc
    apply (P.rest_limit hx F.xc).lt_of_ne
    intro hxc
    exact ne_of_length hzx P.M.pos (P.long_unique P.strong_ratio F.xb F.xc F.xz (rest_sub hx)
      F.ne F.zb F.zc hxb hxc)
  have hc' : dist b c ≤ 0.393*D := by
    rw [F.ends.chord_eq,P.endAngle _ ha]
    exact P.upper_chord
  have h := along_eq z x b
  have k := along_eq z x c
  have h₁ := coords_dist z x c b
  rw [hzx,F.zb,hxb] at h
  rw [hzx,F.zc] at k
  rw [hzx,dist_comm c b] at h₁
  have hu : along z x c-along z x b ≤ l*dist b c := by
    apply le_of_sq_le_sq _ (mul_nonneg P.M.pos.le dist_nonneg)
    rw [mul_pow]
    linarith only [h₁,sq_nonneg (turn z x c-turn z x b)]
  linarith only [h,k,sq_cap hc,hu,mul_le_mul_of_nonneg_left hc' P.M.pos.le,P.steep,
    mul_pos P.pos P.M.pos]

lemma end_unused (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t)
    (hx : x ∈ rest X D) (hzx : dist z x = l) : x ∈ unused X D s := by
  refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
  obtain ⟨_,hv⟩ := mem_rim.mp h
  obtain ⟨u,hu,hxu⟩ := active_support hv
  have hux := active_sub hu
  have hb := P.side_t F ha hx hzx
  have hc := P.side_t F.swap ha hx hzx
  have hu' : dist z u ≤ t := by
    apply P.cap_t F.xz hux
    apply (P.rest_limit F.hz hux).lt_of_ne
    intro hzu
    have hk : ({b,c} : Finset Pt) = shell X z s := by
      apply eq_of_subset_of_card_le (insert_subset (mem_shell.mpr ⟨F.xb,F.zb⟩)
        (singleton_subset_iff.mpr (mem_shell.mpr ⟨F.xc,F.zc⟩)))
      simp [F.support_size,F.ne]
    have h' : u ∈ ({b,c} : Finset Pt) := hk.symm ▸ mem_shell.mpr ⟨hux,hzu⟩
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl <;> linarith only [hxu,hb,hc,P.lt]
  have hq := cross_product_lower hzx F.zb hxu hu' hb
  linarith only [hq,mul_le_mul_of_nonneg_left (P.bound _ F.xb _ hux) P.M.pos.le,P.steep,
    mul_pos P.pos P.M.pos]

end ForestPattern
end

section
lemma steep_narrow {h A B Y Z : ℝ} (hd : 0 < D) (hl : 0 < l) (hr : 0 < r)
    (hh : 0.28*D < h) (ha : A^2 ≤ r^2*D^2) (hb : 4*B^2 = r^2*h^2)
    (hy : Y^2 + Z^2 = r^2*l^2)
    (he : 0.8*D*l*r^2 ≤ A*Y+B*Z) (hf : 0.8*D*l*r^2 ≤ A*Y-B*Z) :
    0 < A*Y ∧ 4*Z^2 < r^2*l^2 := by
  have hp : 0 < D*l*r^2 := by positivity
  have hm : 0 < A*Y := by linarith only [hp,he,hf]
  refine ⟨hm,?_⟩
  by_contra! hn
  have hx : A*Y ≤ 0.869*D*l*r^2 := by
    apply (sq_le_sq₀ hm.le (by positivity)).mp
    rw [mul_pow]
    have k := mul_le_mul ha (show Y^2 ≤ 0.75*(r^2*l^2) by linarith only [hy,hn])
      (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [k,sq_pos_of_pos hp]
  have hz : 0.07*D*l*r^2 ≤ |B*Z| := by
    apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
    rw [sq_abs,mul_pow B]
    have hk : 4*(0.14*r*D)^2 ≤ 4*B^2 := by
      linarith only [hb,mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (by positivity) (show 0 ≤ h by linarith only [hd,hh])).mpr hh.le) (sq_nonneg r)]
    linarith only [mul_le_mul hk hn (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))]
  rcases le_total 0 (B*Z) with hk|hk
  · rw [abs_of_nonneg hk] at hz
    linarith only [he,hf,hx,hz,hp]
  rw [abs_of_nonpos hk] at hz
  linarith only [he,hf,hx,hz,hp]

lemma steep_short {A Y Z U V L : ℝ} (hl : 0 < L)
    (hy : Y^2+Z^2 = L) (hu : U^2+V^2 = L) (h₁ : 0 < A*Y ∧ 4*Z^2 < L)
    (h₂ : 0 < A*U ∧ 4*V^2 < L) : L < 2*(Y*U+Z*V) := by
  have h : 0 < Y*U := pos_of_mul_pos_right (show 0 < A^2*(Y*U) by
    linarith only [mul_pos h₁.1 h₂.1]) (sq_nonneg _)
  have k : 3*L/4 < Y*U := by
    apply (sq_lt_sq₀ (by positivity) h.le).mp
    rw [mul_pow]
    have hk : 3*L/4 < Y^2 := by linarith only [hy,h₁.2]
    have hj : 3*L/4 < U^2 := by linarith only [hu,h₂.2]
    rw [sq (3*L/4)]
    exact mul_lt_mul hk hj.le (by positivity) (by linarith only [hl,hk])
  linarith only [k,h₁.2,h₂.2,sq_nonneg (Z+V)]

namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma end_axis (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t)
    (hx : x ∈ rest X D) (hzx : dist z x = l) :
    0 < along z a b*along z a x ∧ 4*turn z a x^2 < dist z a^2*l^2 := by
  have h₁ := P.side_t F ha hx hzx
  have h₂ := P.side_t F.swap ha hx hzx
  have h₃ := along_eq z x b
  have h₄ := along_eq z x c
  rw [hzx,F.zb] at h₃
  rw [hzx,F.zc] at h₄
  have h₅ : 0.8*D*l ≤ along z b x := by
    rw [along_commute]
    linarith only [P.steep,sq_nonneg l,h₃,sq_cap h₁]
  have h₆ : 0.8*D*l ≤ along z c x := by
    rw [along_commute]
    linarith only [P.steep,sq_nonneg l,h₄,sq_cap h₂]
  have hc := coords z a b
  rw [F.zb] at hc
  have hh : 0.28*D < dist b c := by
    rw [F.ends.chord_eq,P.endAngle a ha]
    exact P.fan_lb
  have hk := coords z a x
  rw [hzx] at hk
  refine steep_narrow P.pos P.M.pos (dist_pos.mpr F.az.symm) hh ?_
    (symmetric_chord F.ne F.az.symm F.zb F.zc F.ab F.ac) hk ?_ ?_
  · linarith only [hc,sq_nonneg (turn z a b),mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le) (sq_nonneg (dist z a))]
  · linarith only [coord_dot z a b x,mul_le_mul_of_nonneg_right h₅ (sq_nonneg (dist z a))]
  obtain ⟨he,hf⟩ := diam_side F.ne F.az.symm F.zb F.zc F.ab F.ac
  rw [he,hf]
  linarith only [coord_dot z a c x,mul_le_mul_of_nonneg_right h₆ (sq_nonneg (dist z a))]

end ForestPattern
end

section
namespace ForestPattern
variable (P : ForestPattern X D s t l α β)
include P

lemma end_one (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t) :
    (shell (boundaryPts X X D s t) z l).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  have hk := coords z a x
  have hj := coords z a y
  rw [hzx] at hk
  rw [hzy] at hj
  have hd := sq_pos_of_pos (dist_pos.mpr F.az.symm)
  have hh := steep_short (mul_pos hd (sq_pos_of_pos P.M.pos)) hk hj
    (P.end_axis F ha (boundary_sub hx) hzx) (P.end_axis F ha (boundary_sub hy) hzy)
  rw [coord_dot] at hh
  have ha' := along_eq z x y
  rw [hzx,hzy] at ha'
  by_contra hn
  have h := (sq_le_sq₀ P.M.pos.le dist_nonneg).mpr
    (P.M.le (rest_sub (boundary_sub hx)) (rest_sub (boundary_sub hy)) hn)
  have h' : l^2 < 2*along z x y := lt_of_mul_lt_mul_left
    (show dist z a^2*l^2 < dist z a^2*(2*along z x y) by linarith only [hh]) hd.le
  linarith only [ha',h,h']

lemma few_ends : (claimEnds X D s t).card + 2*distMult (boundaryPts X X D s t) l ≤
    2*(boundaryPts X X D s t).card := by
  let V := boundaryPts X X D s t
  let W := V.filter (fun z => (shell V z l).card ≤ 1)
  have h₁ : (claimEnds X D s t).card ≤ W.card := by
    apply relation_bound (fun a z => ∃ b c, FixedCorner X D s a b c z)
    · intro a ha
      obtain ⟨_,_,_,_,z,_,F⟩ := P.at_end ha
      exact ⟨z,mem_filter.mpr ⟨mem_union_left _ F.L.wz,P.end_one F.L ha⟩,_,_,F.L⟩
    rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
    exact F.same_hub K
  have h₂ : W.card + betweenCount V V l ≤ 2*V.card := by
    rw [show W = V.filter (fun z => (shell V z l).card ≤ 1) from rfl,
      card_filter,betweenCount,← sum_add_distrib,
      ← show (∑ _a ∈ V, 2) = 2*V.card by rw [sum_const,smul_eq_mul,mul_comm]]
    apply sum_le_sum
    intro z hz
    have h : (shell V z l).card ≤ 2 := P.boundary_two hz
    split <;> omega
  rw [between_self _ P.M.pos] at h₂
  exact le_trans (Nat.add_le_add_right h₁ _) h₂

lemma impossible : False := by
  have := P.few_ends
  have := P.small_loss
  have := P.eight
  omega

end ForestPattern

theorem HighThird.few_components (G : HighThird X D s t) : components X D ≤ 2 := by
  by_contra! h
  obtain ⟨l,M⟩ := G.minimal
  have H : HighSmall X D s t l := ⟨G.field h,M⟩
  obtain ⟨_,_,P⟩ := H.forest_pattern h
  exact P.impossible
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma inner_am {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : Pt) :
    2*a*b*inner ℝ u v ≤ a^2*‖u‖^2+b^2*‖v‖^2 := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm u v)
  linarith only [sq_nonneg (a*‖u‖-b*‖v‖),mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)]

lemma two_blue_bound (hl : 0 < l) (ht : 0 < t)
    (hu : ‖u‖ = l) (hv : ‖v‖ = l) (hp : ‖p‖ ≤ t) (hq : ‖q‖ ≤ t)
    (ha : √3*l ≤ ‖u-v‖) (hb : ‖p-q‖ ≤ t) :
    inner ℝ u p + inner ℝ v q ≤ √3*t*l := by
  have h₁ := inner_am (a:=√3*t) (b:=l) (by positivity) hl.le (u+v) (p+q)
  have h₂ := inner_am (a:=t) (b:=√3*l) ht.le (by positivity) (u-v) (p-q)
  rw [inner_add_left,inner_add_right,inner_add_right,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₁
  rw [inner_sub_left,inner_sub_right,inner_sub_right,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₂
  have h₃ : ‖u+v‖^2+‖u-v‖^2 = 4*l^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,hu,hv]
    ring
  have h₄ : ‖p+q‖^2+‖p-q‖^2 ≤ 4*t^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real]
    linarith only [(sq_le_sq₀ (norm_nonneg _) ht.le).mpr hp,(sq_le_sq₀ (norm_nonneg _) ht.le).mpr hq]
  have h₅ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr ha
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₅
  apply le_of_mul_le_mul_left _ (show 0 < √3*t*l by positivity)
  rw [← sq,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [h₁,h₂,congrArg (fun v => t^2*v) h₃,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg l),mul_le_mul_of_nonneg_left h₅ (sq_nonneg t),
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) ht.le).mpr hb) (sq_nonneg l)]

lemma BlueContact.outward (F : BlueContact X D s t l x w p) :
    √3*t*l < 2 * inner ℝ (w-x) (x-p) := by
  rw [← neg_sub p x,inner_neg_right,← along]
  have h := along_eq x w p
  rw [F.xw,F.wp] at h
  linarith only [h,F.margin,sq_cap F.upper]

lemma BlueContact.unique_of_close (F : BlueContact X D s t l x w p)
    (K : BlueContact X D s t l x z q) (hh : dist p q ≤ t) : w = z := by
  by_contra hn
  have hwq := F.cap_t F.wx K.hp ((F.rest_limit (rim_sub F.hw) K.hp).lt_of_ne
    (fun he => hn (F.distinct F.hx F.wx K.wx K.hp F.xw K.xw he K.wp)))
  have hzp := F.cap_t K.wx F.hp ((F.rest_limit (rim_sub K.hw) F.hp).lt_of_ne
    (fun he => hn (F.distinct F.hx F.wx K.wx F.hp F.xw K.xw F.wp he)))
  have h : √3*l ≤ dist w z := by
    apply le_of_mul_le_mul_right _ F.tpos
    linarith only [F.margin,cross_product_lower rfl F.wp K.wp hwq hzp,
      mul_le_mul_of_nonneg_left hh (dist_nonneg (x:=w) (y:=z)),sq_nonneg l]
  have hk := two_blue_bound (u:=w-x) (v:=z-x) (p:=x-p) (q:=x-q) F.M.pos F.tpos
    (by rw [← dist_eq_norm,dist_comm,F.xw]) (by rw [← dist_eq_norm,dist_comm,K.xw])
    (by rw [← dist_eq_norm];exact F.upper) (by rw [← dist_eq_norm];exact K.upper)
    (by rw [sub_sub_sub_cancel_right,← dist_eq_norm];exact h)
    (by rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm];exact hh)
  linarith only [F.outward,K.outward,hk]
end

section
lemma BlueContact.point_angle (F : BlueContact X D s t l x w p)
    (hy : y ∈ unused X D s) (hxy : dist x y = l) :
    |bearing x p y| < 2*π/3 := by
  have h := F.height_bound hy hxy
  have h₁ := bearing_cos x p y
  rw [hxy,along,← neg_sub x p,← out_scale F.len,inner_neg_left,real_inner_smul_left] at h₁
  by_contra! hh
  have h₂ := cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (abs_le.mpr (bearing_range x p y)) hh
  rw [cos_abs,show 2*π/3=π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h F.len.le,
    mul_le_mul_of_nonneg_right h₂ (mul_pos F.len F.M.pos).le,mul_pos F.len F.M.pos]

lemma BlueContact.four (F : BlueContact X D s t l x w p) :
    (shell (unused X D s) x l).card ≤ 4 := by
  by_contra! hh
  obtain ⟨y,hy,z,hz,h⟩ := packed_span F.M (card_pos.mp
    (show 0 < (shell (unused X D s) x l).card by omega)) (dist_pos.mp F.len) (shell_mono unused_subset)
  have h' : 5 ≤ ((shell (unused X D s) x l).card:ℝ) := by exact_mod_cast hh
  have h₁ := abs_lt.mp (F.point_angle (shell_sub hy) (mem_shell.mp hy).2)
  have h₂ := abs_lt.mp (F.point_angle (shell_sub hz) (mem_shell.mp hz).2)
  linarith only [h,h₁.1,h₂.2,mul_le_mul_of_nonneg_right h' (show 0 ≤ π/3 by positivity)]

lemma strict_normals (hn : ‖u‖ = 1) (hm : ‖v‖ = 1)
    (hc : |inner ℝ u v| ≤ 0.7) (hw : ‖w‖ = l) (hl : 0 < l)
    (h₁ : inner ℝ u w ≤ l/4) (h₂ : inner ℝ v w ≤ l/4) :
    inner ℝ (u+v) w < 0 := by
  rw [inner_add_left]
  by_contra! h
  have ha : |inner ℝ u w| ≤ l/4 := abs_le.mpr ⟨by linarith only [h,h₂],h₁⟩
  have hb : |inner ℝ v w| ≤ l/4 := abs_le.mpr ⟨by linarith only [h,h₁],h₂⟩
  have hk := plane_gram u v w
  rw [hn,hm,hw] at hk
  have h₃ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hc
  have h₄ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha
  have h₅ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hb
  rw [sq_abs] at h₃ h₄ h₅
  have h₆ := mul_le_mul (mul_le_mul hc ha (abs_nonneg _) (by norm_num)) hb
    (abs_nonneg _) (by positivity)
  rw [← abs_mul,← abs_mul] at h₆
  linarith only [hk,h₄,h₅,mul_le_mul_of_nonneg_left h₃ (sq_nonneg l),
    (abs_le.mp h₆).1,sq_pos_of_pos hl]

lemma BlueContact.three (F : BlueContact X D s t l x w p)
    (K : BlueContact X D s t l x z q) (hn : w ≠ z) :
    (shell (unused X D s) x l).card ≤ 3 := by
  let v := outVector x p + outVector x q
  have h (y) (hy : y ∈ shell (unused X D s) x l) : 0 < along x (-v+x) y := by
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    have ha := F.angle K hn
    rw [along,add_sub_cancel_right,inner_neg_left,neg_pos]
    exact strict_normals F.norm K.norm (by rw [abs_of_nonneg ha.1];exact ha.2)
      (by rw [← dist_eq_norm,dist_comm,hxy]) F.M.pos (F.height_bound hy hxy) (K.height_bound hy hxy)
  by_cases he : (shell (unused X D s) x l).Nonempty
  · apply F.M.half (shell_mono unused_subset) _ h
    obtain ⟨y,hy⟩ := he
    intro he
    have k := h y hy
    rw [← he] at k
    simp [along] at k
  simp [not_nonempty_iff_eq_empty.mp he]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma unit_cost (hx : x ∈ unused X D s) (red : Bool) :
    (shell (unused X D s) x l).card + 2*tariff X D s t l red x ≤ 7 ∧
    ((shell (rim X D s) x l).card ≤ 1 → red = false →
      (shell (unused X D s) x l).card + 2*tariff X D s t l red x ≤ 6) := by
  unfold tariff
  split
  · rename_i h
    obtain ⟨_,p,hp,hxp⟩ := mem_active.mp h.2
    have hh : (shell (unused X D s) x l).card ≤ 3 :=
      G.M.contact_three unused_subset (ne_of_length hxp G.tpos)
        (fun _ hy => (dist_comm _ _).trans_le ((G.unused_le hy hp).trans_eq hxp.symm))
    exact ⟨by omega,fun _ h' => by simp [h'] at h⟩
  by_cases hh : 1 < (shell (rim X D s) x l).card
  · obtain ⟨w,hw,z,hz,hn⟩ := one_lt_card.mp hh
    obtain ⟨_,F⟩ := G.blue hx hw
    obtain ⟨_,K⟩ := G.blue hx hz
    have := F.three K hn
    have := G.blue_two hx
    omega
  by_cases h : (shell (rim X D s) x l).Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨_,F⟩ := G.blue hx hw
    have := F.four
    omega
  have := (card_le_card (shell_mono (x:=x) (l:=l) (unused_subset (D:=D) (s:=s)))).trans (G.M.six x)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

lemma contact_credit (red : Bool) (ha : A ⊆ unused X D s)
    (he : ∀ x ∈ unused X D s, x ∉ A → (shell (rim X D s) x l).card ≤ 1 ∧ red = false) :
    2*(distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l red x) ≤
      6*(unused X D s).card + A.card := by
  let U := unused X D s
  have h (x) (hx : x ∈ U) :
      (shell U x l).card + 2 * tariff X D s t l red x ≤ 6 + if x ∈ A then 1 else 0 := by
    split
    · exact (G.unit_cost hx red).1
    rename_i hn
    exact (G.unit_cost hx red).2 (he x hx hn).1 (he x hx hn).2
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_flag ha,sum_const,smul_eq_mul,
    ← show betweenCount U U l = ∑ x ∈ U, (shell U x l).card from rfl,
    between_self _ G.M.pos,← mul_add,mul_comm (U.card)] at hh
  exact hh

lemma red_nine (hm : (unused X D s).card ≤ 9) :
    distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l true x ≤
      3*(unused X D s).card + 4 := by
  have := G.contact_credit true (Subset.refl _) (fun _ hx hn => (hn hx).elim)
  omega

lemma blue_five (hm : (zeroT X X D s t).card ≤ 5)
    (hs : ∀ x ∈ unused X D s, x ∈ active X t → (shell (rim X D s) x l).card ≤ 1) :
    distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l false x ≤
      3*(unused X D s).card + 2 := by
  have := G.contact_credit false (A:=zeroT X X D s t) (filter_subset _ _) (fun x hx hn =>
    ⟨hs x hx (Classical.byContradiction fun h => hn ((zero_iff hx).mpr h)),rfl⟩)
  omega

end StrongField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma FixedCorner.narrow_radial (F : FixedCorner X D s a b c z)
    (hs : 0.935*D ≤ s) (hw : widthD X D a ≤ 0.35*D) :
    dist a z ≤ 1.02*(D-s) := by
  have h₁ := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have h₂ : (1.961*s)^2 ≤ 4*s^2-dist b c^2 := by
    have hd := F.pos
    linarith only [(sq_le_sq₀ (by positivity) F.positive.le).mpr hs,sq_cap (F.ends.chord.trans hw),
      sq_nonneg D]
  have h₃ : 1.961*s*dist a z ≤ D^2-s^2-dist a z^2 := by
    apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) F.positive.le) dist_nonneg)
      (sub_nonneg.mpr F.gap_sq.le)).mp
    rw [mul_pow,h₁]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 1.961*s by linarith only [F.positive])
  linarith only [h₃,(sq_lt_sq₀ (sub_pos.mpr F.gap).le dist_nonneg).mpr F.radial,
    mul_pos F.positive (sub_pos.mpr F.gap)]

lemma Top.nine_fixed (T : Top X D s) (hn : 9 ≤ (fixedHubs X D s).card) :
    ∃ a b c z, FixedCorner X D s a b c z ∧ widthD X D a ≤ 0.35*D := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image (fixedHubs X D s) (widthD X D)
    (card_pos.mp (by omega))
  obtain ⟨_,b,c,z,F⟩ := mem_filter.mp ha
  refine ⟨a,b,c,z,F,?_⟩
  have hh := (sum_le_sum hmin).trans (sum_le_sum_of_subset_of_nonneg fixed_sub
    (f:=widthD X D) (fun x _ _ => widthD_nonneg x T.pos))
  rw [sum_const,nsmul_eq_mul] at hh
  have h : (9:ℝ) ≤ (fixedHubs X D s).card := by exact_mod_cast hn
  have hi : 0 ≤ 2*(components X D:ℝ)*√(D^2-s^2) := by positivity
  linarith only [T.span,hh,mul_le_mul_of_nonneg_right h (widthD_nonneg (X:=X) a T.pos),hi,
    mul_lt_mul_of_pos_right Real.pi_lt_d20 T.pos,T.pos]

lemma HighSmall.large_layer (G : HighSmall X D s t l)
    (hm : 10 ≤ (unused X D s).card) (hs : 0.935*D ≤ s)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) : l ≤ 1.02*(D-s) := by
  have he : (1:ℝ)^2=1 := by norm_num
  have hn : 9 ≤ (fixedHubs X D s).card := by
    have := G.refined_s he
    have := G.pair_cost h he
    have := G.many
    have := G.isolated_bound
    have := G.few_components
    omega
  obtain ⟨_,_,_,_,F,hw⟩ := G.nine_fixed hn
  exact (G.M.le F.xa F.xz F.az).trans (F.narrow_radial hs hw)
end

section
lemma span_narrow {c : ℝ} (hD : 0 < D) (hs : 0.935*D ≤ s) (hg : s < D)
    (hc : 0 ≤ c) (h : c*√(D^2-s^2) ≤ π*D) :
    1.935*c^2*(D-s) ≤ 3.142^2*D := by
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

lemma high_ten {m : ℝ} (hm : 10 ≤ m) (hg : s < D)
    (h : 1.935*(0.707*m+2)^2*(D-s) ≤ 3.142^2*D) :
    D + (m-2)*(1.02*(D-s)) < 1.732*(s-1.02*(D-s)) := by
  have k : 3.142^2*(1.732+(m-2+1.732)*1.02) < 0.732*1.935*(0.707*m+2)^2 := by
    linarith only [sq_nonneg (m-10),hm]
  linarith only [mul_lt_mul_of_pos_right k (sub_pos.mpr hg),h]

lemma rough_ten {m : ℝ} (hm : 10 ≤ m) (hg : s < D)
    (h : 1.866*(0.707*m+1.293)^2*(D-s) ≤ 3.142^2*D) :
    D + (m-2)*(0.77*(D-s)) < 1.732*(s-0.77*(D-s)) := by
  have k : 3.142^2*(1.732+(m-2+1.732)*0.77) < 0.732*1.866*(0.707*m+1.293)^2 := by
    linarith only [sq_nonneg (m-10),hm]
  linarith only [mul_lt_mul_of_pos_right k (sub_pos.mpr hg),h]

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma broad_ten (hm : 10 ≤ (unused X D s).card) :
    D + (((unused X D s).card:ℝ)-2)*l < 1.732*min t (s-l) := by
  have hm' : (10:ℝ) ≤ (unused X D s).card := by exact_mod_cast hm
  have hh : 0 ≤ ((unused X D s).card:ℝ)-2 := by linarith only [hm']
  have hj : (1:ℝ) ≤ components X D := by exact_mod_cast G.positive_components
  by_cases h : 7*(D^2-s^2) < 12*(s^2-t^2)
  · have h' : (unused X D s).card + 1 ≤ distMult (hubs X D) D + components X D := by
      have := G.few_unused h
      omega
    have h₁ : ((unused X D s).card:ℝ) + 1 ≤ (distMult (hubs X D) D:ℝ) + components X D :=
      by exact_mod_cast h'
    have k : 0.707*((unused X D s).card:ℝ)+2 ≤
        2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by linarith only [h₁,hj]
    have hk := (mul_le_mul_of_nonneg_right k (sqrt_nonneg _)).trans G.diam_spread
    have hn : 0.935*D ≤ s := by
      have h₂ := span_scaled G.pos G.lower G.gap (by positivity) hk
      have h₃ : 9.07^2 ≤ (0.707*((unused X D s).card:ℝ)+2)^2 :=
        (sq_le_sq₀ (by norm_num) (by positivity)).mpr (by linarith only [hm'])
      linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr G.gap.le),G.pos]
    have hl := G.large_layer hm hn h
    have hw : s-1.02*(D-s) ≤ min t (s-l) :=
      le_min (by linarith only [G.height,G.gap]) (by linarith only [hl])
    linarith only [high_ten hm' G.gap (span_narrow G.pos hn G.gap (by positivity) hk),
      hw,mul_le_mul_of_nonneg_left hl hh]
  have h' : (unused X D s).card + 1 ≤ distMult (hubs X D) D + 2*components X D := by
    have := G.unused_rough
    omega
  have h₁ : ((unused X D s).card:ℝ) + 1 ≤ (distMult (hubs X D) D:ℝ) + 2*components X D :=
    by exact_mod_cast h'
  have k : 0.707*((unused X D s).card:ℝ)+1.293 ≤
      2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by linarith only [h₁,hj]
  have hk := (mul_le_mul_of_nonneg_right k (sqrt_nonneg _)).trans G.diam_spread
  obtain ⟨hl,hl'⟩ := G.minor (not_lt.mp h)
  have hw : s-0.77*(D-s) ≤ min t (s-l) := le_min hl'.le (by linarith only [hl])
  linarith only [rough_ten hm' G.gap (span_scaled G.pos G.lower G.gap (by positivity) hk),
    hw,mul_le_mul_of_nonneg_left hl.le hh]

end StrongField
end

section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma six_zeros (hz : 6 ≤ (zeroT X X D s t).card)
    (hm : (unused X D s).card ≤ 9) :
    D + (((unused X D s).card:ℝ)-2)*l < 1.732*min t (s-l) := by
  have h : 14 ≤ distMult (hubs X D) D + 3*components X D := by
    have := G.loss_limit
    have := G.terminal_count
    have := card_le_card (show claims X D s t ⊆ hubs X D from filter_subset _ _)
    have := card_le_card (show clashes X X D s t ⊆ terminalDirs X D from clashes_sub)
    have := G.hub_edges
    omega
  have hj : (components X D:ℝ) ≤ 2 := by exact_mod_cast G.few_components
  have h' : (14:ℝ) ≤ distMult (hubs X D) D + 3*(components X D:ℝ) := by exact_mod_cast h
  have k : 9.6 ≤ 2*(components X D:ℝ)+0.707*(distMult (hubs X D) D : ℝ) := by
    linarith only [hj,h']
  have hk := span_scaled G.pos G.lower G.gap (by norm_num : (0:ℝ) ≤ 9.6)
    ((mul_le_mul_of_nonneg_right k (sqrt_nonneg _)).trans G.diam_spread)
  have h₁ : ((unused X D s).card:ℝ) ≤ 9 := by exact_mod_cast hm
  have h₂ : s-7/6*(D-s) ≤ min t (s-l) :=
    le_min (by linarith only [G.height,G.gap]) (by linarith only [G.L.fraction])
  linarith only [h₂,G.pos,hk,G.L.fraction,mul_le_mul_of_nonneg_right h₁ G.M.pos.le]

lemma weight_from_span (h : D + (((unused X D s).card:ℝ)-2)*l < 1.732*min t (s-l))
    (red : Bool) : distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l red x ≤
      3*(unused X D s).card := by
  by_contra! he
  obtain ⟨A,ha,hg,hc,h₂⟩ := small_block G.M.pos (fun _ hx => G.tariff_two hx) he
  apply hg.not_ge
  apply G.contact_total ha
  intro x hx y hy
  have h₁ := (hc.width G.M.pos h₂ hx hy).1
  have h₃ : (A.card:ℝ) ≤ (unused X D s).card := by exact_mod_cast card_le_card ha
  linarith only [h,h₁,mul_le_mul_of_nonneg_right h₃ G.M.pos.le]

lemma raw_two (hs : ∀ x ∈ unused X D s, x ∈ active X t → (shell (rim X D s) x l).card ≤ 1) :
    distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l ≤
      3*(unused X D s).card + 2 := by
  suffices distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l false x ≤
      3*(unused X D s).card + 2 by simpa [tariff,betweenCount] using this
  by_cases h : (zeroT X X D s t).card ≤ 5
  · exact G.blue_five h hs
  apply le_trans _ (Nat.le_add_right _ 2)
  apply G.weight_from_span
  rcases le_or_gt (unused X D s).card 9 with hm|hm
  · exact G.six_zeros (by omega) hm
  exact G.broad_ten hm

lemma red_four :
    distMult (unused X D s) l + betweenCount (zeroT X X D s t) (rim X D s) l ≤
      (unused X D s).card + 2*(zeroT X X D s t).card + 4 := by
  let Z := zeroT X X D s t
  let U := unused X D s
  have hs : Z ⊆ U := filter_subset _ _
  let f := tariff X D s t l true
  have h₁ : ∑ x ∈ Z, f x = betweenCount Z (rim X D s) l := by
    apply sum_congr rfl
    intro x hx
    simp [f,tariff,(zero_iff (hs hx)).mp hx]
  have h₂ : ∑ x ∈ U \ Z, f x = (U \ Z).card * 2 := by
    have h : ∑ x ∈ U \ Z, f x = ∑ _x ∈ U \ Z, 2 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
      have h : x ∈ active X t := Classical.byContradiction fun he => hz ((zero_iff hx).mpr he)
      simp [f,tariff,h]
    simpa using h
  have h : distMult U l + ∑ x ∈ U, f x ≤ 3*U.card + 4 := by
    rcases le_or_gt U.card 9 with hm|hm
    · exact G.red_nine hm
    exact (G.weight_from_span (G.broad_ten hm) true).trans (Nat.le_add_right _ _)
  rw [← sum_sdiff hs,h₁,h₂] at h
  change distMult U l + betweenCount Z (rim X D s) l ≤ U.card + 2*Z.card + 4
  have := card_sdiff_add_card_eq_card hs
  omega

end StrongField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma MidRay.trough_side (H : MidRay e z a x b) (hu : z ≠ u)
    (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b) :
    dist z u*along z a b < -(dist z b * along z u a) := by
  let y := z + (z-u)
  have he : y-z = -(u-z) := by unfold y;abel
  have hd : dist z y = dist z u := by
    rw [dist_comm z y,dist_comm z u,dist_eq_norm,dist_eq_norm,he,norm_neg]
  have hn := dist_pos.mp (hd.symm ▸ dist_pos.mpr hu : 0 < dist z y)
  have hp (v : Pt) : rayProj z y v = -rayProj z u v := by
    rw [rayProj,rayProj,along,along,he,inner_neg_left,neg_div]
  have hk := (H.peak (u:=y) (by rw [hp,hp];exact neg_le_neg ha)
    (by rw [hp,hp];exact neg_le_neg hb) hn).rev.farther
  rw [rayProj,rayProj,div_lt_div_iff₀ (dist_pos.mpr H.span.ac) (dist_pos.mpr hn),hd,
    along_commute z a y,along,along,he,inner_neg_left] at hk
  unfold along
  linarith only [hk]

lemma StrongField.trough_loss (G : StrongField X D s t l)
    (hr : s-l ≤ r) (ht : r ≤ t) :
    D*(t^2-r^2) < (D-t)*(t^2+D*t-D^2) := by
  have hd := G.pos
  have he : 0 ≤ t-r := sub_nonneg.mpr ht
  have ha : t-r ≤ 0.134*l := by linarith only [G.separation,hr]
  have hb : t+r ≤ 2*D := by linarith only [G.gap,G.lt,ht]
  have hk : t^2-r^2 ≤ 0.268*D*l := by
    linarith only [mul_le_mul_of_nonneg_right hb he,mul_le_mul_of_nonneg_left ha hd.le]
  have h₀ : 1.5*l ≤ D-t := by linarith only [G.separation,G.L.fraction,G.M.pos]
  have h₁ : 0.25*D^2 ≤ t^2+D*t-D^2 := by
    linarith only [mul_le_mul_of_nonneg_left G.lower_t hd.le,
      (sq_le_sq₀ (by positivity) G.tpos.le).mpr G.lower_t,sq_nonneg D]
  linarith only [mul_le_mul_of_nonneg_left hk hd.le,
    mul_le_mul h₀ h₁ (by positivity) (sub_nonneg.mpr (G.lt.trans G.gap).le),
    mul_pos G.M.pos (sq_pos_of_pos hd)]

lemma StrongField.partial_hollow (G : StrongField X D s t l) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : s-l ≤ dist z a) (ha' : dist z a ≤ t) (hzb : dist z b = t)
    (hx : dist z x ≤ t) (hu' : dist z u ≤ t)
    (hua : dist u a ≤ s) (hux : dist u x = D) (hab : s ≤ dist a b) : False := by
  by_cases hb' : dist u b = D
  · have h₀ : dist u a ≤ t := by
      rcases hab.eq_or_lt with k|k
      · exact G.mixed hb hu ha ((dist_comm _ _).trans hb') ((dist_comm _ _).trans k.symm)
      have h' : dist a b = D := Classical.byContradiction fun hn => k.not_ge (G.cap _ ha _ hb hn)
      exact G.shared hu ha hb ((dist_comm _ _).trans hb') ((dist_comm _ _).trans h')
    have hr : 0 < s-l := by linarith only [G.length.1,G.pos]
    have hd : D-t ≤ dist z u := by linarith only [hux,dist_triangle u z x,dist_comm u z,hx]
    have hn := dist_pos.mp ((sub_pos.mpr (G.lt.trans G.gap)).trans_le hd)
    have hs := hu'.trans G.lt.le
    have h₁ := (strong_ray_limit G.M.pos hr (hza.trans ha') G.third_gap
      (by linarith only [hd,G.third_gap] : l ≤ dist z u) hs hza hua).2
    have h₂ := ray_above G.tpos hzb.ge (hs.trans G.gap.le) hb'.le
    have hh := ray_below G.tpos H.left.ac hx (hs.trans G.gap.le) hux.ge
    have hp : 0 < 2*t := by linarith only [G.tpos]
    have hi := H.trough_side hn (le_of_mul_le_mul_left (hh.trans h₁) hp)
      (le_of_mul_le_mul_left (hh.trans h₂) hp)
    have h₃ := along_eq z a b
    rw [hzb] at hi h₃
    have h₄ : 0 ≤ dist z a^2+t^2-D^2 := by
      linarith only [(sq_le_sq₀ hr.le dist_nonneg).mpr hza,
        (sq_le_sq₀ hr.le G.tpos.le).mpr (hza.trans ha'),
        (sq_lt_sq₀ (show 0 ≤ 0.709*D by have := G.pos;positivity) hr.le).mpr G.length.1,
        sq_nonneg D]
    linarith only [hi,congrArg (fun v => dist z u*v) h₃,
      congrArg (fun v => t*v) (along_eq z u a),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ ha _ hb)) (dist_nonneg (x:=z) (y:=u)),
      mul_le_mul_of_nonneg_right hd h₄,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (sub_nonneg.mpr (G.lt.trans G.gap).le)
        dist_nonneg).mpr hd) G.tpos.le,
      mul_le_mul_of_nonneg_left (sq_cap h₀) G.tpos.le,G.trough_loss hza ha']
  exact G.hollow H hza ha' ((hza.trans ha').trans_eq hzb.symm) hx hu' hua
    (G.cap _ hu _ hb hb') hux
end

section

def SpareDiameter (X : Finset Pt) (D : ℝ) (a b : Pt) : Prop :=
  ∃ x ∈ X, ∃ u ∈ X, dist x u = D ∧ x ≠ b ∧ u ≠ b ∧ dist a x ≠ D ∧ dist a u ≠ D

lemma Top.side_cost (G : Top X D s)
    (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ outer X D s) (hu : u ∈ outer X D s)
    (h : Spin e a b x) (k : Spin e a x u) (hax : dist a x ≤ s)
    (hab : s ≤ dist a b) (hxu : dist x u = D) : False := by
  have H := G.outer_held
  have hh := H.outer_cost hb hx hu ha (H.mid_spin ha hb hx hu h k) (H.spin ha hb hx hu h k).rot
  rw [dist_comm b a,dist_comm x a,hxu] at hh
  linarith only [hh,G.bound _ (outer_X hb) _ (outer_X hu),hax,hab]

lemma Top.spare_cross (G : Top X D s)
    (ha : a ∈ outer X D s) (hb : b ∈ X) (hx : x ∈ active X D) (hu : u ∈ active X D)
    (he : e^2=1) (h : Spin e z a b) (hab : s ≤ dist a b) (hxu : dist x u = D)
    (hxb : x ≠ b) (hub : u ≠ b) (hax : dist a x ≤ s) (hau : dist a u ≤ s) :
    Spin e a x b ∨ Spin e a u b := by
  have xa : a ≠ x := by rintro rfl;linarith only [hau,hxu,G.gap]
  have ua : a ≠ u := by rintro rfl;linarith only [hax,hxu,dist_comm x a,G.gap]
  by_contra! hn
  by_cases hv : b ∈ active X D
  · have hx' := pin_outer (s:=s) hx
    have hu' := pin_outer (s:=s) hu
    have hb' := pin_outer (s:=s) hv
    have h₁ := (G.outer_held.spin_or he ha hb' hx' h.bc xa hxb.symm).resolve_right hn.1
    have h₂ := (G.outer_held.spin_or he ha hb' hu' h.bc ua hub.symm).resolve_right hn.2
    rcases G.outer_held.spin_or he ha hx' hu' xa ua (ne_of_length hxu G.pos) with k|k
    · exact G.side_cost ha hb' hx' hu' h₁ k hax hab hxu
    exact G.side_cost ha hb' hu' hx' h₂ k hau hab ((dist_comm _ _).trans hxu)
  have hr := mem_rest.mpr ⟨hb,hv⟩
  have h₁ : 0 ≤ e*turn a b x := by
    by_contra! k
    exact hn.1 (by rwa [Spin,turn_swap,mul_neg,neg_pos])
  have h₂ : 0 ≤ e*turn a b u := by
    by_contra! k
    exact hn.2 (by rwa [Spin,turn_swap,mul_neg,neg_pos])
  rcases side_opposite he h.bc (hax.trans hab) ((G.rest_limit hr (active_sub hx)).trans hab)
    (hau.trans hab) ((G.rest_limit hr (active_sub hu)).trans hab)
    h₁ h₂ ((G.bound _ (outer_X ha) _ hb).trans_eq hxu.symm) with k|k|k|k
  · exact xa k.symm
  · exact hxb k
  · exact ua k.symm
  exact hub k

lemma BlueContact.outer (F : BlueContact X D s t l x w p) : p ∈ outer X D s := by
  by_cases h : p ∈ active X D
  · exact pin_outer h
  exact inner_outer (mem_pin (mem_rest.mpr ⟨F.hp,h⟩) (rim_sub F.hw) ((dist_comm _ _).trans F.wp))
end

section
lemma StrongField.spare_support (G : StrongField X D s t l)
    (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ X)
    (hza : s-l ≤ dist z a) (hzb : dist z b = t) (hs : SpareDiameter X D a b) :
    dist a b ≤ t := by
  have ha' := G.unused_le hz (outer_X ha)
  have hb' := G.unused_le hz hb
  apply G.cap_t (outer_X ha) hb
  by_contra! hh
  have hi := G.length.1
  have hd := G.pos
  have hp : 0 < s-l := by linarith only [hi,hd]
  have hs' : dist a b^2 ≤ 2*(s-l)^2 := by
    linarith only [sq_cap (G.bound _ (outer_X ha) _ hb),
      (sq_lt_sq₀ (by positivity) hp.le).mpr hi,sq_nonneg D]
  have h₁ := ray_acute hza ((hza.trans ha').trans_eq hzb.symm) hs' hp
  have h₂ := ha'.trans_lt (G.lt.trans_le hh)
  have h₃ := hb'.trans_lt (G.lt.trans_le hh)
  obtain ⟨e,he,h⟩ := dir_of_ne (near_nonflat h₂ h₃ (hp.trans_le hza)
    (G.tpos.trans_eq hzb.symm) h₁)
  have h : Spin e z a b := h
  have aux (x u : Pt) (hx : x ∈ X) (hu : u ∈ X) (hux : dist u x = D)
      (hax : dist a x ≤ s) (hau : dist a u ≤ s) (k : Spin e a x b) : False := by
    have H : MidRay e z a x b := by
      by_cases hv : b ∈ active X D
      · obtain ⟨hl,hr⟩ := G.arc_split ha (pin_outer hv) (unused_subset hz) hx h k
        exact ⟨he,hl,hr,h,h₁⟩
      exact near_middle he h k h₂.le h₃.le (hax.trans hh)
        ((G.rest_limit (mem_rest.mpr ⟨hb,hv⟩) hx).trans hh) h₁
    exact G.partial_hollow H (outer_X ha) hb hu hza ha' hzb (G.unused_le hz hx)
      (G.unused_le hz hu) ((dist_comm _ _).trans_le hau) hux hh
  obtain ⟨x,hx,u,hu,hxu,hxb,hub,hx',hu'⟩ := hs
  have hax := G.cap _ (outer_X ha) _ hx hx'
  have hau := G.cap _ (outer_X ha) _ hu hu'
  rcases G.spare_cross ha hb (mem_pin hx hu hxu) (mem_pin' hx hu hxu)
      he h hh hxu hxb hub hax hau with k|k
  · exact aux x u hx hu ((dist_comm _ _).trans hxu) hax hau k
  exact aux u x hu hx hxu hau hax k

lemma HighField.pin_step (G : HighField X D s t) (L : Step (active X D) e a x) :
    dist a x ≤ t := by
  obtain ⟨b,B⟩ := G.pins_paired.tip (sign_neg L.sign) L.left
  obtain ⟨p,hp,hk,hxp⟩ := G.space B.toBase L.sign x
  have hh := G.cap _ (active_sub B.left) _ (active_sub hp) (fun h =>
    hk.skew (spin_neg.mp (B.last (G.pin_base (active_sub B.left) (active_sub hp) h) hk.bc)))
  have h₃ := L.side hp hk.ab hxp.symm
  have hb : dist a p < dist a b := by rw [G.base_pin B.toBase];exact hh.trans_lt G.gap
  exact G.cap_t (active_sub L.left) (active_sub L.right)
    (((G.pins_paired.toMutual.incline_dir B.left L.right hp B.right h₃ hk
      ⟨b,B.right,hb⟩).resolve_right hb.asymm).trans_le hh)

lemma HighField.pin_centers (G : HighField X D s t)
    (hz : z ∈ rest X D) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b ≤ t := by
  by_cases hn : a = b
  · rw [hn,dist_self];exact G.tpos.le
  obtain ⟨_,J⟩ := G.join_s hz ha hb hn hza hzb
  rcases J.fan_or_step with ⟨_,L,K⟩|L
  · exact G.shared (active_sub ha) (active_sub hb) (active_sub L.left) (G.base_pin L) (G.base_pin K)
  exact G.pin_step L
end

section
def Spacious (X : Finset Pt) (D : ℝ) := ∀ a ∈ X, ∀ b ∈ X, SpareDiameter X D a b

lemma HighThird.center_inside (G : HighThird X D s t) (H : Spacious X D)
    (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ rest X D)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b < t := by
  by_contra! h
  obtain ⟨p,hp,q,hq,hpq,_,_,h₁,h₂⟩ := H a ha b (rest_sub hb)
  have hn (x y : Pt) (hx : x ∈ rest X D) (hy : y ∈ X) : dist x y ≠ D :=
    (G.rest_limit hx hy).trans_lt G.gap |>.ne
  rcases G.cover (rest_sub hz) ha (rest_sub hb) hza hzb h hp hq hpq with k|k|k|k|k|k
  · exact hn _ _ hz hp k
  · exact hn _ _ hz hq k
  · exact h₁ k
  · exact h₂ k
  · exact hn _ _ hb hp k
  exact hn _ _ hb hq k

lemma HighField.room_centers (G : HighField X D s t) (H : Spacious X D)
    (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b ≤ t := by
  by_cases va : a ∈ active X D
  · by_cases vb : b ∈ active X D
    · exact G.pin_centers hz va vb hza hzb
    exact (G.center_inside H hz ha (mem_rest.mpr ⟨hb,vb⟩) hza hzb).le
  rw [dist_comm]
  exact (G.center_inside H hz hb (mem_rest.mpr ⟨ha,va⟩) hzb hza).le

lemma RimGap.short_one_room (K : RimGap X D s t l) (G : HighField X D s t) (H : Spacious X D)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := K.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := K.next (rim_subset hy) ha (K.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => K.sharp hxy hxa h hxb hyb (G.room_centers H (rim_sub hx) ha hb hxa hxb)))
    exact hn (K.long_unique K.strong_ratio (rim_subset hx) (rim_subset hy) ha hb
      (ne_of_length hxy K.M.pos) ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans e)
        ((dist_comm _ _).trans hxb) ((dist_comm _ _).trans hyb))
  exact card_le_one.mpr (fun a ha c hc => (h a ha).trans (h c hc).symm)

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma simple_bound_room (hj : Spacious X D) :
    distMult (rim X D s) l + (rimOwners X D s).card ≤ (simpleRim X D s).card := by
  have hh : links (rim X D s) (rim X D s) l ⊆ links (simpleRim X D s) (simpleRim X D s) l := by
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact mem_links.mpr ⟨mem_filter.mpr ⟨ha,G.rimGap.short_one_room G.toHighField hj ha hb h⟩,
      mem_filter.mpr ⟨hb,G.rimGap.short_one_room G.toHighField hj hb ha ((dist_comm _ _).trans h)⟩,h⟩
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

lemma leaf_only_room (ha : a ∈ tipsD X D) (hb : b ∈ X)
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
    have h₃ := (G.rimGap.projection hwa hwy ht).1
    have hl := G.M.pos
    have hs := G.positive
    have hp : Real.sqrt 3*s*l < along w a y - along w a b := by
      linarith only [h₁,h₃,G.L.small]
    have hk := (sq_lt_sq₀ (by positivity) ((by positivity :
      0 ≤ Real.sqrt 3*s*l).trans hp.le)).mpr hp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hk
    linarith only [hk,h₂,sq_nonneg (turn w a b-turn w a y),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hb _ hy)) (sq_nonneg l),
      mul_le_mul_of_nonneg_right G.major (sq_nonneg l),sq_nonneg (s*l)]
  have hby := G.cap _ hb _ hy (fun hh => ht'
    (G.shared xa hy hb ((dist_comm _ _).trans hab) hh))
  have he := G.next xa hy hay (lt_of_not_ge ht')
  exact G.L.no_common hab haw hwb he hby hwy

lemma leaf_owner_room (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    b ∈ rimOwners X D s ∧ w ∈ simpleRim X D s := by
  have hwb := G.forced hb hw hab haw
  have he : w ∈ simpleRim X D s := by
    refine mem_filter.mpr ⟨mem_rim.mpr ⟨hw,mem_pin (rest_sub hw) hb hwb⟩,card_le_one.mpr ?_⟩
    intro y hy z hz
    exact (G.leaf_only_room ha hb hab hw haw (shell_sub hy) (mem_shell.mp hy).2).trans
      (G.leaf_only_room ha hb hab hw haw (shell_sub hz) (mem_shell.mp hz).2).symm
  exact ⟨mem_linked.mpr ⟨hb,w,he,(dist_comm _ _).trans hwb⟩,he⟩

end StrongField

lemma StrongField.leaf_rest_room (G : StrongField X D s t l) :
    betweenCount (active X D) (rest X D) l ≤
      (nearHubs X D l).card + (rimOwners X D s).card + leafSum X (tipsD X D) D := by
  let A := linked (tipsD X D) (rest X D) l
  have hs : A ⊆ tipsD X D := linked_sub
  have h : linked (active X D) A D ⊆ rimOwners X D s := by
    intro b hb
    obtain ⟨hb,a,ha,hba⟩ := mem_linked.mp hb
    obtain ⟨ha,w,hw,haw⟩ := mem_linked.mp ha
    exact (G.leaf_owner_room ha (active_sub hb) ((dist_comm _ _).trans hba) hw haw).1
  have hh : leafSum X A D ≤ leafSum X (tipsD X D) D := sum_le_sum fun _ _ => surplus_mono hs
  have he : betweenCount (active X D) (rest X D) l = A.card + (nearHubs X D l).card := by
    rw [between_sum _ _ _ _ hubs_pin,G.smallGap.rest_count hubs_pin,
      G.smallGap.rest_count (show (active X D \ hubs X D) ⊆ active X D from tipsD_sub)]
    rfl
  have := leafSum_count hs
  have := card_le_card h
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma BlueContact.inherit_t_room (F : BlueContact X D s t l x w p)
    (hj : Spacious X D) (hq : q ∈ X) (hxq : dist x q = t) : dist w q = s := by
  apply F.next F.wx hq (F.rest_limit (rim_sub F.hw) hq)
  by_contra! hwq
  have hp := F.spare_support F.hx F.outer hq F.lower hxq (hj p F.hp q hq)
  have ha := along_eq x w p
  have hb := along_eq x w q
  have hc := along_eq x p q
  have hd := coord_dot x w p q
  have he := coords x w p
  rw [F.xw,F.wp] at ha
  rw [F.xw,hxq] at hb
  rw [hxq] at hc
  rw [F.xw] at hd he
  have hl := F.M.pos
  have ht := F.tpos
  have h₁ : √3*t*l < -(2*along x w p) := by linarith only [F.margin,sq_cap F.upper,ha]
  have h₂ : l^2 ≤ 2*along x w q := by linarith only [hb,sq_cap hwq]
  have h₃ := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ √3*t*l).trans h₁.le)).mpr h₁
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),neg_sq] at h₃
  have h₄ : 2*|turn x w p| ≤ l*t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs,mul_pow]
    linarith only [h₃,he,mul_le_mul_of_nonneg_left (sq_cap F.upper) (sq_nonneg l)]
  have h₅ := mul_le_mul h₄ (turn_bound F.xw hxq) (abs_nonneg _) (mul_pos hl ht).le
  rw [mul_assoc,← abs_mul,← sq] at h₅
  have h₆ : 1 < √3 := by nlinarith only [sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₇ : t*l < -(2*along x w p) := by
    linarith only [h₁,mul_lt_mul_of_pos_right h₆ (mul_pos ht hl)]
  have hh : dist x p^2 < t^2-0.5*t*l := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
    linarith only [hd,h₅,le_abs_self (turn x w p*turn x w q),
      mul_le_mul_of_nonneg_left (show dist x p^2 ≤ 2*along x p q by
        linarith only [hc,sq_cap hp]) (sq_nonneg l),
      mul_lt_mul_of_pos_right h₇ (sq_pos_of_pos hl),
      mul_le_mul_of_nonneg_left h₂ (le_trans (mul_pos ht hl).le h₇.le)]
  have h₈ : t-0.134*l ≤ dist x p := by linarith only [F.lower,F.separation]
  have h₉ : 0 ≤ t-0.134*l := by linarith only [F.lengths,ht]
  linarith only [hh,(sq_le_sq₀ h₉ dist_nonneg).mpr h₈,sq_nonneg l,mul_pos ht hl]

lemma StrongField.red_single_room (G : StrongField X D s t l) (hj : Spacious X D)
    (hx : x ∈ unused X D s) (he : x ∈ active X t) : (shell (rim X D s) x l).card ≤ 1 := by
  obtain ⟨_,q,hq,hxq⟩ := mem_active.mp he
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨_,F⟩ := G.blue hx hy
  obtain ⟨_,K⟩ := G.blue hx hz
  exact G.distinct hx F.wx K.wx hq F.xw K.xw (F.inherit_t_room hj hq hxq) (K.inherit_t_room hj hq hxq)

lemma StrongField.shortage_room (G : StrongField X D s t l) (hj : Spacious X D) :
    1 + missV X D s ≤ (nearHubs X D l).card + distMult (active X D) l + leafSum X (tipsD X D) D := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.many
  have := G.raw_corners
  have := Top.corner_complement (X:=X) (D:=D) (s:=s)
  have := G.leaf_rest_room
  have := G.raw_two (fun _ hx h => G.red_single_room hj hx h)
  have := G.simple_bound_room hj
  have := card_rest X D
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  omega

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma selected_room (hj : Spacious X D) : ∃ a b c z y, SelectedHub X D s l a b c z y := by
  let A := nearHubs X D l
  let B := closeLeaves X D l
  let R := linked (active X D) B D
  have hs : A ⊆ hubs X D := linked_sub
  have hb : B ⊆ tipsD X D := G.close_tips
  have h₀ : Disjoint (A \ R) B := by
    apply disjoint_left.mpr
    exact fun _ hx hy => (mem_sdiff.mp (hb hy)).2 (hs (mem_sdiff.mp hx).1)
  have he : ∃ a ∈ A \ R, (shell (outer X D s) a s).Nonempty := by
    by_contra! hn
    have h₁ : (A \ R) ∪ B ⊆ active X D :=
      union_subset ((sdiff_subset.trans hs).trans hubs_pin) (hb.trans tipsD_sub)
    have hh := G.closed_loss h₁ (fun x hx => (mem_union.mp hx).elim
      (fun h => by simpa using hn x h) G.close_silent)
    rw [card_union_of_disjoint h₀] at hh
    have hk : A.card ≤ (A \ R).card + R.card := by
      have := card_le_card (show A ⊆ (A \ R) ∪ R from
        fun x hx => mem_union.mpr (if h : x ∈ R then .inr h else .inl (mem_sdiff.mpr ⟨hx,h⟩)))
      exact this.trans (card_union_le _ _)
    have hk' := G.close_edges
    change distMult (active X D) l + R.card ≤ B.card at hk'
    have hm := G.shortage_room hj
    change 1 + missV X D s ≤ A.card + distMult (active X D) l + leafSum X (tipsD X D) D at hm
    have := G.surplus_loss
    omega
  obtain ⟨a,ha,y,hy⟩ := he
  obtain ⟨ha,hnot⟩ := mem_sdiff.mp ha
  obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  have F := G.shortest_corner L hz haz
  refine ⟨a,b,c,z,y,F,haz,?_,shell_sub hy,(mem_shell.mp hy).2⟩
  refine (G.M.le F.xb F.xc F.ne).lt_of_ne fun hn => hnot ?_
  exact mem_linked.mpr ⟨F.va,b,mem_pin F.vb F.vc hn.symm,F.ab⟩

lemma fixed_base_room (hj : Spacious X D) (F : FixedCorner X D s a b c z) :
    l < dist b c := by
  obtain ⟨u,v,w,p,q,H⟩ := G.selected_room hj
  have he := corner_sq H.ne H.az H.ab H.ac H.zb H.zc
  rw [H.short_leg] at he
  have hh := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hs := (sq_le_sq₀ G.M.pos.le dist_nonneg).mpr (G.M.le F.xa F.xz F.az)
  have h₁ : 0 ≤ D^2-s^2-dist a z^2 := by linarith only [F.gap_sq]
  have h₂ : D^2-s^2-dist a z^2 ≤ D^2-s^2-l^2 := by linarith only [hs]
  have h₃ := (sq_le_sq₀ h₁ (h₁.trans h₂)).mpr h₂
  have hp : 0 ≤ 4*s^2-dist b c^2 := by linarith only [sq_cap F.cap_bc,sq_nonneg s]
  have h₄ : dist v w^2 ≤ dist b c^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos G.M.pos)
    linarith only [he,hh,h₃,mul_le_mul_of_nonneg_left hs hp]
  exact H.long_base.trans_le ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h₄)

end StrongField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma StrongField.side_long_room (G : StrongField X D s t l)
    (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) (hy : y ∈ outer X D s)
    (hay : dist a y = s) : l < dist b y := by
  have hn : b ≠ y := fun h => G.gap.ne (hay.symm.trans (h ▸ hab))
  refine (G.M.le hb (outer_X hy) hn).lt_of_ne fun k => ?_
  have hv := mem_pin' ha hb hab
  rcases mem_union.mp hy with hy|hy
  · have h := G.same hv hy k.symm ha ((dist_comm _ _).trans hab)
    exact G.gap.ne (hay.symm.trans ((dist_comm _ _).trans h))
  by_cases h : b ∈ hubs X D
  · obtain ⟨u,v,_,_,L⟩ := G.fan_ends h (show (1:ℝ)^2=1 by norm_num)
    have F := G.shortest_corner L (inner_rest hy) k.symm
    exact (mem_sdiff.mp F.yz).2 hy
  have hl := (G.leaf_owner_room (mem_sdiff.mpr ⟨hv,h⟩) ha ((dist_comm _ _).trans hab)
    (inner_rest hy) k.symm).2
  obtain ⟨_,x,hx,hyx⟩ := mem_active.mp hy
  exact active_ne_rest (mem_pin ha hb hab) hx
    (simple_unique hl ha (rest_sub hx) ((dist_comm _ _).trans hay) hyx)

lemma FixedCorner.side_gap_room (F : FixedCorner X D s a b c z)
    (G : StrongField X D s t l)
    (haz : dist a z = l) (hy : y ∈ outer X D s) (hay : dist a y = s)
    (ht : turn a b z * turn a b y ≤ 0) :
    2*l^2 < D^2-2*s^2+t^2 := by
  have hb := G.side_long_room F.xa F.xb F.ab hy hay
  have h₁ := along_eq a b z
  have h₂ := along_eq a b y
  have h₃ := along_eq a z y
  have h₄ := coords a b z
  have h₅ := coords a b y
  have h₆ := coord_dot a b z y
  rw [F.ab,haz,dist_comm b z,F.zb] at h₁
  rw [F.ab,hay] at h₂
  rw [haz,hay] at h₃
  rw [F.ab,haz] at h₄
  rw [F.ab,hay] at h₅
  rw [F.ab] at h₆
  have hA := F.proj_pos
  have hB : 0 < along a b y := by
    linarith only [h₂,sq_cap (F.bound _ F.xb _ (outer_X hy)),sq_pos_of_pos F.positive]
  have hU : 0 < D^2-along a b y-along a b z := by
    linarith only [h₁,h₂,(sq_lt_sq₀ G.M.pos.le dist_nonneg).mpr hb]
  have hT : turn a b z^2 ≤ turn a b y^2 := by
    linarith only [h₄,h₅,mul_pos hU (add_pos hU (add_pos hB hB)),
      congrArg (fun v => D^2*v) h₁]
  have hTT : turn a b z^2 ≤ -(turn a b z*turn a b y) := by
    apply (sq_le_sq₀ (sq_nonneg _) (neg_nonneg.mpr ht)).mp
    rw [neg_sq,mul_pow,pow_two (turn a b z^2)]
    exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)
  have h₇ : l^2 < along a b z-along a z y := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    linarith only [hTT,h₄,h₆,mul_pos hU hA]
  have hyz := G.cap_t F.xz (outer_X hy) (F.away (outer_X hy) hay.le)
  linarith only [h₁,h₃,h₇,sq_cap hyz]

lemma StrongField.leg_gap_room (G : StrongField X D s t l) (hj : Spacious X D) :
    2*l^2 < D^2-2*s^2+t^2 := by
  obtain ⟨a,b,c,z,y,F⟩ := G.selected_room hj
  by_cases h : turn a b z * turn a b y ≤ 0
  · exact F.side_gap_room G F.short_leg F.hy F.ay h
  apply F.swap.side_gap_room G F.short_leg F.hy F.ay
  have ht := (diam_side F.ne F.az F.ab F.ac F.zb F.zc).2
  rw [turn_swap a z b,turn_swap a z c] at ht
  by_contra! he
  have hb := mul_pos (not_le.mp h) he
  rw [mul_mul_mul_comm] at hb
  have heq : turn a b z = -turn a c z := by linarith only [ht]
  rw [heq,neg_mul,← sq] at hb
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (F.same F.hy F.ay).le)) hb

lemma StrongField.fixed_closed_room (G : StrongField X D s t l) (hj : Spacious X D)
    (ha : a ∈ fixedHubs X D s) : shell (closeLeaves X D l) a D = ∅ := by
  obtain ⟨_,b,c,z,F⟩ := mem_filter.mp ha
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hu,v,hv,huv⟩ := mem_active.mp hu
  have hav := (dist_comm _ _).trans (G.same hu hv huv F.xa ((dist_comm _ _).trans hau))
  have hn := ne_of_length huv G.M.pos
  have hh := G.fixed_base_room hj F
  rcases G.no_extra F (active_sub hu) hau with rfl|rfl <;>
    rcases G.no_extra F (active_sub hv) hav with rfl|rfl
  · exact hn rfl
  · exact hh.ne huv.symm
  · exact hh.ne (huv.symm.trans (dist_comm _ _))
  · exact hn rfl

lemma FixedCorner.no_twin_room (F : FixedCorner X D s a b c z)
    (haz : dist a z = l) (G : StrongField X D s t l) (hj : Spacious X D)
    (hxz : dist x z = l) (hxb : dist x b = t) (hxc : dist x c = t) : False := by
  have h₁ := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hzx := (dist_comm _ _).trans hxz
  have h₂ := corner_sq F.ne (ne_of_length hzx G.M.pos) F.zb F.zc hxb hxc
  rw [haz] at h₁
  rw [hzx] at h₂
  have hp : 0 < s^2-t^2+l^2 := by
    linarith only [(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg l]
  have hh : s^2-t^2+l^2 < D^2-s^2-l^2 := by linarith only [G.leg_gap_room hj]
  linarith only [h₁,h₂,(sq_lt_sq₀ hp.le (hp.trans hh).le).mpr hh]

lemma StrongField.rich_link_room (G : StrongField X D s t l) (hj : Spacious X D)
    (hx : x ∈ unused X D s) (hh : 2 ≤ (shell X x t).card) (hz : z ∈ shell (rim X D s) x l) :
    z ∈ (rim X D s \ simpleRim X D s) \ nearCorners X D s l := by
  obtain ⟨p,H⟩ := G.blue hx hz
  have h : shell X x t ⊆ shell X z s := by
    intro q hq
    obtain ⟨hq,hxq⟩ := mem_shell.mp hq
    exact mem_shell.mpr ⟨hq,H.inherit_t_room hj hq hxq⟩
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨H.hw,fun he => ?_⟩,fun he => ?_⟩
  · have := (hh.trans (card_le_card h)).trans (mem_filter.mp he).2
    omega
  obtain ⟨_,a,b,c,F,haz⟩ := mem_filter.mp he
  have eq := eq_of_subset_of_card_le h (F.support_size.le.trans hh)
  have aux (q : Pt) (hq : q ∈ X) (hzq : dist z q = s) : dist x q = t :=
    (mem_shell.mp (show q ∈ shell X x t from eq.symm ▸ mem_shell.mpr ⟨hq,hzq⟩)).2
  exact F.no_twin_room haz G hj H.xw (aux b F.xb F.zb) (aux c F.xc F.zc)
end

section
lemma Spacious.pair (H : Spacious X D) (ha : a ∈ X) (hb : b ∈ X) :
    ∃ x ∈ X, ∃ y ∈ X, dist x y = D ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  obtain ⟨x,hx,y,hy,hxy,hxb,hyb,hax,hay⟩ := H a ha b hb
  exact ⟨x,hx,y,hy,hxy,by rintro rfl;exact hay hxy,hxb,
    by rintro rfl;exact hax ((dist_comm _ _).trans hxy),hyb⟩

lemma HighField.core_edge (G : HighField X D s t) (H : Spacious X D) :
    distMult (hubs X D) D + 1 ≤ (active (hubs X D) D).card + isolatedD X D := by
  by_cases h : (active (hubs X D) D).Nonempty
  · have he := G.toBad.forest.strict G.pos (active_sub.trans hubs_X) h
    rw [active_eq] at he
    omega
  have hm : distMult (hubs X D) D = 0 := by
    rw [← active_eq (hubs X D) D,not_nonempty_iff_eq_empty.mp h]
    have he := links_twice ∅ G.pos
    simp [links] at he
    exact he
  have hk : (hubs X D).card ≤ 2 := by have := G.few_components;have := G.hub_edges;omega
  obtain ⟨a,ha⟩ := G.has_fixed.mono fixed_sub
  have hp : ∃ b ∈ hubs X D, hubs X D ⊆ {a,b} := by
    by_cases hn : ∃ b ∈ hubs X D, a ≠ b
    · obtain ⟨b,hb,hn⟩ := hn
      have he := eq_of_subset_of_card_le (show ({a,b} : Finset Pt) ⊆ hubs X D from
        insert_subset ha (singleton_subset_iff.mpr hb))
        (by simpa [hn] using hk)
      exact ⟨b,hb,he.ge⟩
    push Not at hn
    exact ⟨a,ha,fun x hx => mem_insert.mpr (.inl (hn x hx).symm)⟩
  obtain ⟨b,hb,hs⟩ := hp
  obtain ⟨x,hx,y,hy,he,h₁,h₂,h₃,h₄⟩ := H.pair (hubs_X ha) (hubs_X hb)
  have hx' : x ∈ tipsD X D := mem_sdiff.mpr ⟨mem_pin hx hy he,
    fun h => by have := hs h;simp [h₁,h₂] at this⟩
  have hy' : y ∈ tipsD X D := mem_sdiff.mpr ⟨mem_pin' hx hy he,
    fun h => by have := hs h;simp [h₃,h₄] at this⟩
  have hp : 0 < (links (tipsD X D) (tipsD X D) D).card :=
    card_pos.mpr ⟨(x,y),mem_links.mpr ⟨hx',hy',he⟩⟩
  rw [links_twice _ G.pos] at hp
  unfold isolatedD
  omega

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma hub_saving_room (hj : Spacious X D) (ha : a ∈ hubs X D) :
    leafSurplus (tipsD X D) D a + leafSurplus (closeLeaves X D l) D a +
      (fanRises X D s t a).card + (fanEchoes X D s t a).card +
      (if a ∈ claims X D s t then 1 else 0) + (clashEnds X D s t a).card +
      2*(if a ∈ active (hubs X D) D then 1 else 0) ≤
      (shell (tipsD X D) a D).card + 1 + 2*(middleD X D a).card +
        (shell (hubs X D) a D).card := by
  have := G.leaf_count ha
  have := G.hubs_two a
  have := G.fan_cost ha
  have h₁ := surplus_mono (D:=D) (a:=a) G.close_tips
  have h₂ := card_le_card (clashes_leaf (X:=X) (D:=D) (s:=s) (t:=t) (a:=a))
  have h₃ := card_le_card (rises_hub (X:=X) (D:=D) (s:=s) (t:=t) (a:=a))
  have h₄ : (fanEchoes X D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.ends_card ha)
  have h₅ : (if a ∈ active (hubs X D) D then 1 else 0) ≤ (shell (hubs X D) a D).card := by
    split
    · rename_i he
      obtain ⟨_,x,hx,hd⟩ := mem_active.mp he
      exact card_pos.mpr ⟨x,mem_shell.mpr ⟨hx,hd⟩⟩
    exact Nat.zero_le _
  have h₆ : (if a ∈ active (hubs X D) D then 1 else 0) ≤ 1 := by split <;> omega
  unfold leafSurplus at *
  split
  · rename_i h
    obtain ⟨he,hh⟩ := G.claim_clear h
    have := card_eq_zero.mpr he
    omega
  by_cases h : (clashEnds X D s t a).Nonempty
  · have ha' := clashes_fix h
    obtain ⟨_,_,_,_,F⟩ := mem_filter.mp ha'
    have := card_eq_zero.mpr (G.fixed_empty F)
    have := card_eq_zero.mpr (G.fixed_closed_room hj ha')
    omega
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  omega

end StrongField
end

section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma hub_total_room (hj : Spacious X D) :
    leafSum X (tipsD X D) D + leafSum X (closeLeaves X D l) D +
      (claims X D s t).card + (clashes X X D s t).card + 2 ≤
      (active X D).card + lostMiddle X D s t := by
  have h := sum_le_sum fun a ha => G.hub_saving_room hj (a:=a) ha
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,G.middle_total] at h
  rw [sum_flag (show active (hubs X D) D ⊆ hubs X D from active_sub)] at h
  have hm := G.core_edge hj
  have he := between_self (hubs X D) G.pos
  have h₀ : (claims X D s t).card = ∑ a ∈ hubs X D, if a ∈ claims X D s t then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show claims X D s t ⊆ hubs X D from
      filter_subset _ _)]
  have h₁ : (rises X D s t).card = ∑ a ∈ hubs X D, (fanRises X D s t a).card := by
    simp only [rises,fanRises,card_filter,sum_fanDirs]
  have h₂ : (echoes X D s t).card = ∑ a ∈ hubs X D, (fanEchoes X D s t a).card := by
    simp only [echoes,fanEchoes,card_filter,sum_fanDirs]
  rw [← h₀,← h₁,← h₂,← clashes_card] at h
  have := G.echo_total
  have := G.few_extras
  have := G.ends_count
  have hi : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  unfold leafSum betweenCount at *
  omega

lemma rest_need_room (hj : Spacious X D) :
    (rest X D).card + 2*(zeroT X X D s t).card +
      (oneT X X D s t).card + 5 ≤ distMult (rest X D) l + (nearHubs X D l).card + (rimOwners X D s).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl] at h
  have := card_rest X D
  have := G.hub_total_room hj
  have := G.leaf_min
  have := G.leaf_rest_room
  have := G.loss_limit
  omega

end StrongField

lemma StrongField.count_rich_room (G : StrongField X D s t l) (hj : Spacious X D) (hs : A ⊆ unused X D s)
    (h : ∀ x ∈ A, 2 ≤ (shell X x t).card) :
    betweenCount A (rim X D s) l + (nearHubs X D l).card + (simpleRim X D s).card ≤
      (rim X D s).card := by
  let E := (rim X D s \ simpleRim X D s) \ nearCorners X D s l
  have he : E ⊆ rim X D s := sdiff_subset.trans sdiff_subset
  have hk : betweenCount A (rim X D s) l ≤ betweenCount A E l := by
    apply sum_le_sum
    intro x hx
    apply card_le_card
    exact fun _ hz => mem_shell.mpr ⟨G.rich_link_room hj (hs hx) (h x hx) hz,(mem_shell.mp hz).2⟩
  rw [between_comm A E] at hk
  have hh : betweenCount E A l ≤ E.card * 1 :=
    bound_between fun _ hz => (card_le_card (shell_mono hs)).trans (G.rimGap.rim_one (he hz))
  have hi : E.card + (nearCorners X D s l).card = (rim X D s \ simpleRim X D s).card :=
    card_sdiff_add_card_eq_card near_multi
  have := card_sdiff_add_card_eq_card (simple_sub (X:=X) (D:=D) (s:=s))
  have := G.near_marks
  omega

lemma StrongField.end_case_room (G : StrongField X D s t l) (hj : Spacious X D) : False := by
  let U := unused X D s
  let W := rim X D s
  let Z := zeroT X X D s t
  let P := oneT X X D s t
  let A := (U \ Z) \ P
  have hz : Z ⊆ U := filter_subset _ _
  have hp : P ⊆ U \ Z := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun h => Nat.one_ne_zero (he.symm.trans (mem_filter.mp h).2)⟩
  have h₀ : ∀ x ∈ U \ Z, 1 ≤ (shell X x t).card := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
    exact Nat.pos_of_ne_zero (fun he => hz (mem_filter.mpr ⟨hx,he⟩))
  have h₁ : betweenCount P W l ≤ P.card * 1 := by
    apply bound_between
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp (hp hx)
    exact G.red_single_room hj hx (Classical.byContradiction fun h => hz ((zero_iff hx).mpr h))
  have h₂ : ∀ x ∈ A, 2 ≤ (shell X x t).card := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_sdiff.mp hx
    have hn : (shell X x t).card ≠ 1 := fun he =>
      hp (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
    have := h₀ x hx
    omega
  have he := G.count_rich_room hj (sdiff_subset.trans sdiff_subset) h₂
  have hh := G.rest_need_room hj
  rw [split_rest X D s G.M.pos,between_sum _ _ _ _ hz,between_sum _ _ _ _ hp] at hh
  have hi : U.card + W.card = (rest X D).card := card_sdiff_add_card_eq_card rim_sub
  have := G.red_four
  have := G.simple_bound_room hj
  unfold A P U Z W at *
  omega

theorem HighSmall.room_weak (G : HighSmall X D s t l) (hj : Spacious X D) :
    s^2-t^2 ≤ Real.sqrt 3*t*l+l^2 := by
  by_contra! h
  exact StrongField.end_case_room ⟨G,h⟩ hj
end

section
def LargeSpine (X : Finset Pt) (D : ℝ) : Prop :=
  ∀ A : Finset Pt, A.card ≤ 3 → ∃ x ∈ spine X D, ∃ y ∈ spine X D,
    dist x y = D ∧ x ∉ A ∧ y ∉ A

lemma Forest.alternate (F : Forest X D) (hd : 0 < D) (hc : C ⊆ X) :
    ∃ B ⊆ C, C.card ≤ 2*B.card ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ D := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hn : C.Nonempty
    · obtain ⟨a,ha,h₀⟩ := F C hc hn
      let R := insert a (shell C a D)
      have hr : R ⊆ C := insert_subset ha shell_sub
      have he : a ∈ R := mem_insert_self _ _
      have hs : C \ R ⊂ C := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ha)).2 he⟩
      obtain ⟨B,hb,hk,hi⟩ := ih _ hs (sdiff_subset.trans hc)
      have hne : a ∉ B := fun h => (mem_sdiff.mp (hb h)).2 he
      have h : ∀ y ∈ B, dist a y ≠ D := by
        intro y hy k
        obtain ⟨hy,hr⟩ := mem_sdiff.mp (hb hy)
        exact hr (mem_insert_of_mem (mem_shell.mpr ⟨hy,k⟩))
      refine ⟨insert a B,insert_subset ha (hb.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem hne]
        have : R.card ≤ 2 := (card_insert_le _ _).trans (by omega)
        have := card_sdiff_add_card_eq_card hr
        omega
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hyy
      · rw [dist_self];exact hd.ne
      · exact h _ hyy
      · rw [dist_comm];exact h _ hxx
      exact hi _ hxx _ hyy
    exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp hn],by simp⟩

lemma LargeSpine.eight (H : LargeSpine X D) (G : Bad X D) : 8 ≤ (spine X D).card := by
  obtain ⟨B,hb,hk,hi⟩ := G.forest.alternate G.pos (show spine X D ⊆ X from spine_X)
  by_contra! hn
  have := card_sdiff_add_card_eq_card hb
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := H (spine X D \ B) (by omega)
  exact hi x (Classical.byContradiction fun h => hx' (mem_sdiff.mpr ⟨hx,h⟩))
    y (Classical.byContradiction fun h => hy' (mem_sdiff.mpr ⟨hy,h⟩)) hxy

lemma LargeSpine.size (H : LargeSpine X D) (G : Top X D s) :
    8 ≤ (hubs X D).card + 2*components X D := G.spine_size ▸ H.eight G.toBad

lemma LargeSpine.spare (H : LargeSpine X D) (G : Top X D s) : Spacious X D := by
  intro a ha b _
  obtain ⟨x,hx,y,hy,hxy,h₁,h₂⟩ := H (insert b (shell (spine X D) a D))
    ((card_insert_le _ _).trans (Nat.succ_le_succ (G.spine_two ha)))
  exact ⟨x,spine_X hx,y,spine_X hy,hxy,fun h => h₁ (mem_insert.mpr (.inl h)),
    fun h => h₂ (mem_insert.mpr (.inl h)),fun h => h₁ (mem_insert_of_mem (mem_shell.mpr ⟨hx,h⟩)),
    fun h => h₂ (mem_insert_of_mem (mem_shell.mpr ⟨hy,h⟩))⟩
end

section
namespace Top
variable (T : Top X D s)
include T

lemma short_sector (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hx : x ∈ active X D) (he : e^2=1) (h : Spin e a b c) (hax : a ≠ x) (hbx : b ≠ x)
    (hca : s ≤ dist c a) (hcb : s ≤ dist c b) (hcx : dist c x ≠ D) :
    Spin e a b x := by
  apply (T.held.spin_or he ha hb hx h.ab hax hbx).resolve_right
  intro k
  have h₁ := (T.held.spin ha hx hb hc k h).rot.rot
  have h₂ := (T.held.mid_spin ha hx hb hc k h).rot.rot
  obtain ⟨y,hy,hcy⟩ := active_support hc
  have hk := T.cap _ (active_sub hc) _ (active_sub hx) hcx
  rcases T.pins_paired.toMutual.incline_dir hc ha hx hb h₁ h₂
      ⟨y,hy,(hk.trans_lt T.gap).trans_eq hcy.symm⟩ with hl|hl
  · exact hl.not_ge (hk.trans hca)
  exact hl.not_ge (hk.trans hcb)

lemma large_triangle (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hab : dist a b = D) (hac : s ≤ dist a c) (hbc : s ≤ dist b c) :
    (spine X D).card ≤ 7 := by
  have hn := ne_of_length hab T.pos
  have na := dist_pos.mp (T.positive.trans_le hac)
  have nb := dist_pos.mp (T.positive.trans_le hbc)
  obtain ⟨e,he,h⟩ := dir_of_ne (T.held.general ha hb hc hn na nb)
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
    have h₁ := T.short_sector ha hb hc hx' he h na nb
      (hac.trans_eq (dist_comm _ _)) (hbc.trans_eq (dist_comm _ _)) hcx
    have h₂ := T.short_sector hb hc ha hx' he h.rot nb (Ne.symm hxc)
      (T.gap.le.trans_eq hab.symm) hac hax
    have h₃ := T.short_sector hc ha hb hx' he h.rot.rot (Ne.symm hxc) na hbc
      (T.gap.le.trans_eq (hab.symm.trans (dist_comm _ _))) hbx
    exact h₂.skew (T.held.mid_spin ha hb hx' hc h₁ h₃.rot)
  have h₀ : S.card ≤ 4 := (card_union_le _ _).trans
    (Nat.add_le_add (T.spine_two (active_sub ha)) (T.spine_two (active_sub hb)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add h₀ (T.spine_two (active_sub hc))))))

end Top

lemma Third.spine_mixed (G : Third X D s t) (h : 8 ≤ (spine X D).card)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = s) : dist b c ≤ t := by
  apply G.cap_t hb hc
  by_contra! hbc
  by_cases hv : c ∈ active X D
  · exact (Nat.not_succ_le_self 7) (h.trans
      (G.large_triangle (mem_pin ha hb hab) (mem_pin' ha hb hab) hv hab hac.ge hbc))
  have h' := mem_rest.mpr ⟨hc,hv⟩
  exact G.no_both h' ha hb hab ((dist_comm _ _).trans hac)
    ((G.rest_limit h' hb).antisymm (hbc.trans_eq (dist_comm _ _)))
end

section
lemma LargeSpine.side (H : LargeSpine X D) (G : Top X D s) (B : Base (active X D) a b)
    (he : e^2=1) (y : Pt) : ∃ x ∈ spine X D, Spin e a x b ∧ x ≠ y := by
  obtain ⟨p,hp,q,hq,hpq,h₁,h₂⟩ := H {a,b,y} card_le_three
  simp only [mem_insert,mem_singleton,not_or] at h₁ h₂
  rcases (G.lens (active_sub B.left) (active_sub B.right) (G.base_pin B)).cut he
      (spine_X hp) (spine_X hq) h₁.1 h₁.2.1 h₂.1 h₂.2.1 hpq.ge with h|h
  · exact ⟨q,hq,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.2,h₂.2.2⟩
  exact ⟨p,hp,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.1,h₁.2.2⟩

lemma LargeSpine.field (H : LargeSpine X D) (G : HighThird X D s t) (h : 3*D^2 ≤ 4*s^2) :
    HighField X D s t := by
  have hs : 0.866*D ≤ s :=
    (sq_le_sq₀ (mul_nonneg (by norm_num) G.pos.le) G.positive.le).mp (by linarith only [h,sq_nonneg D])
  have ht : 0.732*D ≤ t := by linarith only [G.height,hs]
  have hw : D^2 ≤ 2*t^2 := by
    have hd := G.pos
    linarith only [(sq_le_sq₀ (by positivity) G.tpos.le).mpr ht,sq_nonneg D]
  refine ⟨⟨G,h,hw,fun _ _ _ => G.spine_mixed (H.eight G.toBad)⟩,?_⟩
  intro a b e B he y
  obtain ⟨x,hx,k,hn⟩ := H.side G.toTop B he y
  exact ⟨x,spine_sub hx,k,hn⟩
end

section
lemma Top.sector_long (G : Top X D s)
    (hu : u ∈ active X D) (ha : a ∈ active X D) (hx : x ∈ active X D) (hb : b ∈ active X D)
    (h : Spin e u a x) (k : Spin e u x b) (hua : s ≤ dist u a) (hub : s ≤ dist u b) :
    dist u x = D := by
  by_contra hn
  obtain ⟨y,hy,huy⟩ := active_support hu
  have hh := G.cap _ (active_sub hu) _ (active_sub hx) hn
  rcases G.pins_paired.toMutual.incline_dir hu ha hx hb h k
      ⟨y,hy,(hh.trans_lt G.gap).trans_eq huy.symm⟩ with hl|hl
  · exact hl.not_ge (hh.trans hua)
  exact hl.not_ge (hh.trans hub)

lemma Third.after_t (G : Third X D s t) (L : Step (active X D) e a b)
    (hab : t ≤ dist a b) (B : Base (active X D) a u)
    (hx : x ∈ active X D) (ha : a ≠ x) (hb : b ≠ x)
    (hax : dist a x < s) : Spin e a u x := by
  have hau := G.base_pin B
  have h₀ := G.cap_t (active_sub L.left) (active_sub hx) hax
  have hn : u ≠ x := by rintro rfl;linarith only [hau,hax,G.gap]
  apply (G.held.spin_or L.sign L.left B.right hx B.ne ha hn).resolve_right
  intro h
  have hk := hax.trans (G.gap.trans_eq hau.symm)
  rcases G.pins_paired.toMutual.incline_dir L.left L.right hx B.right (L.side hx ha hb)
    h ⟨u,B.right,hk⟩ with h'|h'
  · exact h'.not_ge (h₀.trans hab)
  exact h'.asymm hk

lemma Jump.at_t (J : Jump (active X D) e a b u v) (G : Third X D s t)
    (hab : t ≤ dist a b) (hx : x ∈ active X D) (ha : a ≠ x) (hb : b ≠ x) :
    s ≤ dist a x ∨ s ≤ dist b x := by
  by_contra! h
  have h₁ := G.after_t J.edge hab J.start.toBase hx ha hb h.1
  have h₂ := spin_neg.mp (G.after_t J.edge.rev (hab.trans_eq (dist_comm _ _))
    J.finish.toBase hx hb ha h.2)
  have h₃ := G.held.mid_spin J.edge.left J.edge.right J.start.right hx J.front h₁
  exact J.other.skip hx (G.held.mid_spin J.edge.right J.start.right hx J.finish.right h₃ h₂)

lemma HighField.sector_pair (G : HighField X D s t)
    (L : Step (active X D) e a b) (hx : x ∈ active X D) (hy : y ∈ active X D)
    (hax : dist a x = s) (hxy : dist x y = D) (hby : dist b y = D) (_hb : b ≠ x) :
    ∃ c ∈ active X D, c ≠ y ∧ dist x c = D := by
  have h₀ := G.pin_base (active_sub L.right) (active_sub hy) hby
  have hay := G.mixed (active_sub hx) (active_sub hy) (active_sub L.left) hxy
    ((dist_comm _ _).trans hax)
  have h₁ : Spin e a b y := L.side hy (by rintro rfl;exact G.gap.ne (hax.symm.trans ((dist_comm _ _).trans hxy))) h₀.ne
  have h₂ := (G.held.spin_or L.sign L.left hx hy (ne_of_length hax G.positive)
    h₁.ac (ne_of_length hxy G.pos)).resolve_right (fun h => (G.lt.trans G.gap).not_ge
      ((G.sector_long hy hx L.left L.right h.rot h₁.rot.rot
        (G.gap.le.trans_eq (hxy.symm.trans (dist_comm _ _)))
        (G.gap.le.trans_eq (hby.symm.trans (dist_comm _ _)))).symm.trans_le hay))
  obtain ⟨c,hc,h₃,hca⟩ := G.space h₀.flip L.sign a
  have h₄ := G.held.mid_spin L.right hy hc L.left h₃.rot.rot
    (L.side hc hca.symm h₃.bc.symm).rot
  have h₅ := G.held.mid_spin L.left hx hy hc h₂ h₄.rot.rot
  have h₆ := (G.held.spin L.left hx hy hc h₂ h₄.rot.rot).rot
  exact ⟨c,hc,h₃.ab.symm,G.sector_long hx hy hc L.left h₅ h₆
    (G.gap.le.trans_eq hxy.symm) (hax.ge.trans_eq (dist_comm _ _))⟩
end

section
namespace HighField
variable (G : HighField X D s t)
include G

lemma two_centers_cover (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = D) :
    dist a x = D ∨ dist a y = D ∨ dist b x = D ∨ dist b y = D := by
  have h₁ := (G.rest_limit hz hx).trans_lt G.gap
  have h₂ := (G.rest_limit hz hy).trans_lt G.gap
  exact ((G.cover (rest_sub hz) ha hb hza hzb h hx hy hxy).resolve_left h₁.ne).resolve_left h₂.ne

lemma sector_ban (L : Step (active X D) e a b) (hz : z ∈ rest X D)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (hx : x ∈ active X D) (hb : b ≠ x) (hbx : dist b x ≠ D) (hax : dist a x = s) : False := by
  have hx' := active_sub hx
  have ha' := active_sub L.left
  have hb' := active_sub L.right
  have k (u : Pt) (hu : u ∈ X) (hxu : dist x u = D) : dist b u = D := by
    have h₀ : dist a u ≠ D := ((dist_comm _ _).trans_lt
      ((G.mixed hx' hu ha' hxu ((dist_comm _ _).trans hax)).trans_lt (G.lt.trans G.gap))).ne
    exact (((G.two_centers_cover hz ha' hb' hza hzb h hx' hu hxu).resolve_left
      (hax.trans_ne G.gap.ne)).resolve_left h₀).resolve_left hbx
  obtain ⟨y,hy,hxy⟩ := active_support hx
  have hby := k _ (active_sub hy) hxy
  obtain ⟨c,hc,hn,hxc⟩ := G.sector_pair L hx hy hax hxy hby hb
  exact G.no_four hb' hx' (active_sub hc) (active_sub hy) hb hn
    (k _ (active_sub hc) hxc) hby hxc hxy

lemma no_shared_fan (H : LargeSpine X D) (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : dist z b = s) (h : t ≤ dist a b)
    (P : Base (active X D) u a) (Q : Base (active X D) u b) : False := by
  let A := shell (spine X D) a D
  let B := shell (spine X D) b D
  have hu := G.hubs_spine (hub_of (active_sub P.left) ha hb (dist_pos.mp (G.tpos.trans_le h))
    (G.base_pin P) (G.base_pin Q))
  have h₀ : 0 < (A ∩ B).card := card_pos.mpr ⟨u,mem_inter.mpr
    ⟨mem_shell.mpr ⟨hu,G.base_pin P.flip⟩,mem_shell.mpr ⟨hu,G.base_pin Q.flip⟩⟩⟩
  have hn : (A ∪ B).card ≤ 3 := by
    have := card_union_add_card_inter A B
    have h₁ : A.card ≤ 2 := G.spine_two ha
    have h₂ : B.card ≤ 2 := G.spine_two hb
    omega
  obtain ⟨x,hx,y,hy,hxy,h₁,h₂⟩ := H _ hn
  simp only [A,B,mem_union,mem_shell,hx,hy,true_and,not_or] at h₁ h₂
  rcases G.two_centers_cover hz ha hb hza hzb h (spine_X hx) (spine_X hy) hxy with k|k|k|k
  · exact h₁.1 k
  · exact h₂.1 k
  · exact h₁.2 k
  exact h₂.2 k

lemma sparse_room (H : LargeSpine X D) : SparseSupport X D s t := by
  intro z a b hz ha hb hza hzb
  by_contra! h
  have HS := H.spare G.toTop
  have va : a ∈ active X D := Classical.byContradiction fun hn =>
    (G.center_inside HS hz hb (mem_rest.mpr ⟨ha,hn⟩) hzb hza).not_ge (h.trans_eq (dist_comm _ _))
  have vb : b ∈ active X D := Classical.byContradiction fun hn =>
    (G.center_inside HS hz ha (mem_rest.mpr ⟨hb,hn⟩) hza hzb).not_ge h
  obtain ⟨_,S⟩ := G.join_s hz va vb (dist_pos.mp (G.tpos.trans_le h)) hza hzb
  rcases S.fan_or_step with ⟨_,P,Q⟩|L
  · exact G.no_shared_fan H hz ha hb hza hzb h P Q
  rcases G.pins_paired.shared L with ⟨_,P,Q⟩|⟨u,v,J⟩
  · exact G.no_shared_fan H hz ha hb hza hzb h P.toBase.flip Q.toBase.flip
  let A := insert a (insert b (shell (spine X D) a D ∪ shell (spine X D) b D))
  have hs : A.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (G.spine_two ha) (G.spine_two hb))))))
  have h₁ : ¬ spine X D ⊆ A := fun k => by
    have := (H.eight G.toBad).trans ((card_le_card k).trans hs)
    omega
  obtain ⟨x,hx,hn⟩ := not_subset.mp h₁
  simp only [A,mem_insert,mem_union,mem_shell,hx,true_and,not_or] at hn
  obtain ⟨hxa,hxb,hax,hbx⟩ := hn
  rcases J.at_t G.toThird h (spine_sub hx) (Ne.symm hxa) (Ne.symm hxb) with k|k
  · exact G.sector_ban L hz hza hzb h (spine_sub hx) (Ne.symm hxb) hbx
      ((G.cap _ ha _ (spine_X hx) hax).antisymm k)
  exact G.sector_ban L.rev hz hzb hza (h.trans_eq (dist_comm _ _)) (spine_sub hx)
    (Ne.symm hxa) hax ((G.cap _ hb _ (spine_X hx) hbx).antisymm k)

end HighField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma FanEnds.pair_ratio (F : FanEnds X D s a b c) (K : FanEnds X D s b a d) :
    2*D*cos ((fanAngle (active X D) a+fanAngle (active X D) b)/2) ≤ D+s := by
  have L : FanEdge X D (dist c d) a b c d :=
    ⟨F.xu,F.xa,F.xc,K.xc,F.ua,F.uc,K.uc,rfl,F.ne.symm,K.ne.symm⟩
  have h : dist c d^2 = D^2*(3 - 2*cos (fanAngle (active X D) a) -
      2*cos (fanAngle (active X D) b) +
      2*cos (fanAngle (active X D) a+fanAngle (active X D) b)) := by
    rw [F.angle,K.angle]
    exact L.length F.toTop
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 by
      linarith only [F.angles.1,K.angles.1])
    (show π/2 ≤ π by linarith only [pi_pos]) (by linarith only [F.angles.2,K.angles.2,pi_pos])
  rw [cos_pi_div_two] at hc
  have hh := mul_le_mul_of_nonneg_left (half_angle_lb hc) (sq_nonneg D)
  rw [← h,← mul_pow] at hh
  have hl : D*(2*cos ((fanAngle (active X D) a+fanAngle (active X D) b)/2)-1) ≤ s := by
    nlinarith only [hh,sq_cap (F.diagonal K),F.positive]
  linarith only [hl]

lemma cos_quarter_est {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) :
    2*(2*(1-(x/2)^2/8)^2-1)^2-1 ≤ cos x := by
  have h := cos_lower (by linarith : 0 ≤ x/2) le_rfl (by linarith)
  have hk : (0:ℝ) ≤ 2*(1-(x/2)^2/8)^2-1 := by
    have h₀ : (31:ℝ)/32 ≤ 1-(x/2)^2/8 := by
      linarith only [(sq_le_sq₀ hx zero_le_one).mpr hh]
    linarith only [(sq_le_sq₀ (by norm_num) (le_trans (by norm_num) h₀)).mpr h₀]
  have he := (sq_le_sq₀ hk (hk.trans h)).mpr h
  have hr := cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at hr
  linarith only [he,hr]

lemma Top.pair_floor (T : Top X D s) (hs : s ≤ 0.875*D)
    (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    0.7106*D ≤ widthD X D a + widthD X D b := by
  obtain ⟨c,F⟩ := T.another_end ha (T.hub_visible hb hab)
  obtain ⟨d,K⟩ := T.another_end hb (T.hub_visible ha ((dist_comm _ _).trans hab))
  have h : 0.9375 < cos 0.3553 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.3553) (by norm_num)]
  have hh : 0.3553 ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 := by
    by_contra! k
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (by linarith only [pi_gt_three]) k.le
    linarith only [F.pair_ratio K,mul_lt_mul_of_pos_left (h.trans_le hc) T.pos,hs]
  unfold widthD
  linarith only [mul_le_mul_of_nonneg_left hh T.pos.le]
end
end

end
end Erdos132.First
