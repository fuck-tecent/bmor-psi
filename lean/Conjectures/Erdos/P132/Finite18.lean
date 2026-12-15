import Mathlib
import Conjectures.Erdos.P132.Finite17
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
lemma Forest.price_cover (F : Forest X D) (hd : 0 < D)
    (f : Pt → ℝ) (r : ℝ) (hc : C ⊆ X)
    (h : ∀ a ∈ C, 0 ≤ f a)
    (k : ∀ a ∈ C, ∀ b ∈ C, dist a b = D → r ≤ f a + f b) :
    ∃ A ⊆ C, VertexCoverD C D A ∧ (A.card:ℝ)*r ≤ ∑ a ∈ C, f a := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hn : C.Nonempty
    · obtain ⟨a,ha,h₀⟩ := F C hc hn
      let R := insert a (shell C a D)
      have hr : R ⊆ C := insert_subset ha shell_sub
      have he : a ∈ R := mem_insert_self _ _
      have hs : C \ R ⊂ C := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ha)).2 he⟩
      obtain ⟨B,hb,hk,hi⟩ := ih _ hs (sdiff_subset.trans hc)
        (fun x hx => h x (sdiff_subset hx))
        (fun x hx y hy => k x (sdiff_subset hx) y (sdiff_subset hy))
      have hcov : VertexCoverD C D (B ∪ shell C a D) := by
        intro x y hx hy hxy
        by_cases hp : x ∈ shell C a D
        · exact .inl (mem_union_right _ hp)
        by_cases hq : y ∈ shell C a D
        · exact .inr (mem_union_right _ hq)
        have hxa : x ≠ a := by rintro rfl;exact hq (mem_shell.mpr ⟨hy,hxy⟩)
        have hya : y ≠ a := by
          rintro rfl
          exact hp (mem_shell.mpr ⟨hx,(dist_comm _ _).trans hxy⟩)
        exact (hk (mem_sdiff.mpr ⟨hx,by simp [R,hxa,hp]⟩)
          (mem_sdiff.mpr ⟨hy,by simp [R,hya,hq]⟩) hxy).imp (mem_union_left _) (mem_union_left _)
      refine ⟨_,union_subset (hb.trans sdiff_subset) shell_sub,hcov,?_⟩
      have hdis : Disjoint B (shell C a D) := disjoint_left.mpr
        (fun _ hx hy => (mem_sdiff.mp (hb hx)).2 (mem_insert_of_mem hy))
      rw [card_union_of_disjoint hdis,Nat.cast_add,add_mul,← sum_sdiff hr]
      apply add_le_add hi
      by_cases ht : (shell C a D).Nonempty
      · obtain ⟨b,hb⟩ := ht
        have heq : shell C a D = {b} := eq_of_subset_of_card_le
          (singleton_subset_iff.mpr hb) (by rwa [card_singleton]) |>.symm
        have hn := ne_of_length (mem_shell.mp hb).2 hd
        have he : ∑ x ∈ R, f x = f a + f b := by simp [R,heq,hn]
        rw [he,heq,card_singleton,Nat.cast_one,one_mul]
        exact k a ha b (shell_sub hb) (mem_shell.mp hb).2
      rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero,zero_mul]
      exact sum_nonneg fun _ hx => h _ (hr hx)
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,Subset.rfl,by simp [VertexCoverD],by simp⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma Top.spine_restrict (T : Top X D s) (ha : A ⊆ hubs X D) :
    distMult (spine X D \ A) D + 2*A.card =
      (hubs X D).card + components X D + distMult A D := by
  have hs := ha.trans T.hubs_spine
  have hh := between_sum (spine X D) A A D hs
  have hk : betweenCount A (spine X D) D = A.card * 2 := by
    calc
      _ = ∑ _ ∈ A, 2 := sum_congr rfl (fun _ hx => by
        rw [T.spine_neighbors (hubs_X (ha hx)),T.ends_card (ha hx)])
      _ = _ := by simp
  rw [between_self _ T.pos,between_comm (spine X D \ A),between_comm (spine X D),hk] at hh
  have he := split_mult hs T.pos
  rw [T.spine_edges] at he
  omega

lemma LargeSpine.internal (H : LargeSpine X D) (G : HighThird X D s t)
    (ha : A ⊆ hubs X D) (hc : VertexCoverD (hubs X D) D A) :
    4 ≤ A.card + components X D := by
  have h₁ := hc.edge_count G.pos ha
  have h₂ : betweenCount A (hubs X D) D ≤ A.card * 2 :=
    bound_between (fun x _ => G.hubs_two x)
  have h₃ := H.size G.toTop
  have h₄ := G.hub_edges
  have h₅ := G.few_components
  by_contra! hn
  have hk : distMult (hubs X D \ A) D = 0 := by
    apply empty_mult G.pos
    intro x hx y hy hxy
    exact (hc (sdiff_subset hx) (sdiff_subset hy) hxy).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  have he := G.spine_restrict (show hubs X D \ A ⊆ hubs X D from sdiff_subset)
  have := card_sdiff_add_card_eq_card ha
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := H (hubs X D \ A) (by omega)
  have hi := mult_nonzero G.pos (mem_sdiff.mpr ⟨hx,hx'⟩) (mem_sdiff.mpr ⟨hy,hy'⟩) hxy
  omega

lemma LargeSpine.scale (H : LargeSpine X D) (G : HighThird X D s t) : 0.875*D < s := by
  by_contra! h
  have hd := G.pos
  have hcos : 0.875 < cos 0.505 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.505) (by norm_num)]
  have hs : s < D*cos 0.505 := by linarith only [h,mul_lt_mul_of_pos_left hcos hd]
  have he := G.span_floor (by norm_num : (0:ℝ) ≤ 0.505) (by linarith only [pi_gt_three]) hs
  obtain ⟨A,ha,hc,hw⟩ := G.toBad.forest.price_cover G.pos (widthD X D) (0.7106*D)
    hubs_X (fun a _ => widthD_nonneg a G.pos) (fun _ ha _ hb => G.pair_floor h ha hb)
  have h₁ : (4:ℝ) ≤ A.card + (components X D:ℝ) := by exact_mod_cast H.internal G ha hc
  have h₂ : (1:ℝ) ≤ components X D := by exact_mod_cast G.positive_components
  linarith only [he,hw,mul_le_mul_of_nonneg_right h₁ hd.le,mul_le_mul_of_nonneg_right h₂ hd.le,
    mul_lt_mul_of_pos_right pi_lt_d20 hd,hd]

lemma LargeSpine.high_field (H : LargeSpine X D) (G : HighThird X D s t) :
    HighField X D s t := by
  have hd := G.pos
  apply H.field G
  linarith only [(sq_lt_sq₀ (by positivity) G.positive.le).mpr (H.scale G),sq_nonneg D]

theorem LargeSpine.weak_wide (H : LargeSpine X D) (G : HighThird X D s t) (M : Minimal X l) :
    WeakWide X D s t l := by
  have K := H.high_field G
  have F : HighSmall X D s t l := ⟨K,M⟩
  exact ⟨⟨F,F.room_weak (H.spare G.toTop),K.sparse_room H⟩,
    by linarith only [G.height,H.scale G]⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
open Real

section
namespace ArcProfile
variable {h : ℝ} (A : ArcProfile D s t h)
include A
lemma large_squared (hs : 0.875*D < s) (hr : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    (5/12)*D^2-0.635*(D^2-s^2) ≤ h^2 := by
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
  have hD := R.pos
  by_cases K : 0.42*D^2 ≤ h^2
  · linarith only [K,h₀,sq_nonneg D]
  have h₃ : D^2 ≤ 1.125*p^2 := by linarith only [K,R.outer,sq_nonneg D]
  have hq' : 0.8*p ≤ q := by
    apply (sq_le_sq₀ (by positivity) hq).mp
    linarith only [R.outer,R.inner,K,(sq_lt_sq₀ (by positivity) R.mid.le).mpr hs,sq_nonneg D]
  have h₄ : D^2*(p-q) ≤ 0.625*p*(D^2-s^2) := by
    linarith only [mul_le_mul_of_nonneg_right h₃ R.diff.le,
      mul_le_mul_of_nonneg_left hq' (mul_nonneg hp.le R.diff.le),congrArg (fun r => p*r) R.outer,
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

lemma large_linear (hs : 0.875*D < s) (hr : 12*(s^2-t^2) ≤ 7*(D^2-s^2)) :
    0.645*D^2-0.55*(D^2-s^2) ≤ D*h := by
  have hb := A.large_squared hs hr
  obtain ⟨hh,p,q,g,R,_⟩ := A
  have hD := R.pos
  have h₀ := sub_pos.mpr ((sq_lt_sq₀ R.mid.le R.pos.le).mpr R.gap)
  have h₁ : D^2-s^2 ≤ 0.235*D^2 := by
    linarith only [(sq_lt_sq₀ (by positivity) R.mid.le).mpr hs,sq_nonneg D]
  apply (sq_le_sq₀ (by linarith only [h₁,sq_nonneg D]) (mul_nonneg hD.le hh.le)).mp
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg D),
    mul_le_mul_of_nonneg_right h₁ h₀.le,mul_nonneg (sq_nonneg D) h₀.le,sq_nonneg (D^2)]

end ArcProfile

namespace Top
variable (G : Top X D s) (hs : 0.875*D < s)
include G hs

lemma p_limit : D^2-s^2 ≤ 0.235*D^2 := by
  have hD := G.pos
  linarith only [(sq_lt_sq₀ (by positivity) G.positive.le).mpr hs,sq_nonneg D]

lemma sharp_side (hb : 0.645*D^2-0.55*(D^2-s^2) ≤ D*r) :
    √(D^2-s^2) < r := by
  have hd := G.pos
  have h₀ : 0 < D^2-s^2 := sub_pos.mpr ((sq_lt_sq₀ G.positive.le hd.le).mpr G.gap)
  have h₁ : √(D^2-s^2) < 0.5*D := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt h₀.le]
    linarith only [G.p_limit hs,h₀]
  apply h₁.trans_le
  apply le_of_mul_le_mul_left _ hd
  linarith only [G.p_limit hs,hb,sq_nonneg D]

end Top
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace DoubleWay
variable (H : DoubleWay X D s t a p b q) (G : HighField X D s t)
  (J : Jump (outer X D s) e a p b q) (hj : 0.875*D < s)
include H G J hj

lemma side_sharp (h : 0 < wayCost X D s t a b) :
    a ∈ profileHubs X D s t ∧ 0.645*D^2-0.55*(D^2-s^2) ≤ D*dist b q := by
  obtain ⟨c,z,y,w,F,W,_⟩ := clash_witness (pos_way h)
  obtain ⟨_,v,_,hv,_⟩ := H.pair
  obtain ⟨h₁,h₂,h₃⟩ := F.center_length G W J H.aq ⟨v,hv⟩
  have R := F.forest_profile G H.aq h₁ h₂ h₃
  exact ⟨mem_filter.mpr ⟨F.hub,b,c,z,F.toFixedCorner,R⟩,h₁.symm ▸ R.large_linear hj (H.ratio G J)⟩

lemma same_end_room (h : 0 < wayCost X D s t a b) : 0 < wayCost X D s t p q := by
  have k := H.last
  unfold endCost at k
  rcases cost_split k with k|k
  · exact k
  have h₁ := (H.side_sharp G J hj h).2
  have h₂ := (H.rev.swap.side_sharp G J.rev.swap hj k).2
  rw [dist_comm p a] at h₂
  have hh := mul_lt_mul (G.sharp_side hj h₂) (G.sharp_side hj h₁).le
    (sqrt_pos.mpr (sub_pos.mpr ((sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap))) dist_nonneg
  rw [← sq,sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le)),
    (H.trapezoid G J).product] at hh
  exact (lt_irrefl _ hh).elim

end DoubleWay

namespace HighField
variable (G : HighField X D s t) (hj : 0.875*D < s)
include G hj

lemma dual_bound_room :
    (dualLead X D s t).card ≤
      (insideNext (active X D) (profileHubs X D s t) \ commonNext (active X D) (profileHubs X D s t)).card := by
  apply relation_bound (fun m a => m.1 = a)
  · rintro ⟨a,p⟩ h
    obtain ⟨b,q,J,H⟩ := dual_witness (mem_filter.mp h).1
    have ha := ((dualLead_mem J).mp h).2
    have hp := H.same_end_room G J hj ha
    have K := H.restrict G J
    exact ⟨a,mem_sdiff.mpr ⟨mem_insideNext K.edge (H.side_width G J ha).1
      (H.rev.side_width G J.rev hp).1,K.no_common⟩,rfl⟩
  intro m hm n hn _ _ h k
  exact jumps_fst (dual_sub (mem_filter.mp hm).1) (dual_sub (mem_filter.mp hn).1) (h.trans k.symm)

lemma joint_limit_room (h : (dualJumps X D s t 1).Nonempty) :
    (claims X D s t).card + (dualLead X D s t).card < (profileHubs X D s t).card := by
  obtain ⟨⟨a,p⟩,h⟩ := h
  obtain ⟨b,q,J,H⟩ := dual_witness h
  have hn := card_pos.mp (show 0 < (profileHubs X D s t).card by
    have := H.two G J
    omega)
  have := G.hub_step_limit profile_sub hn
  have := G.dual_bound_room hj
  have := G.claims_next G.profiled
  have h₀ := card_sdiff_add_card_eq_card (show commonNext (active X D) (profileHubs X D s t) ⊆
    insideNext (active X D) (profileHubs X D s t) from filter_subset _ _)
  omega

end HighField

lemma Top.gap_sharp (G : Top X D s) (hs : 0.875*D < s)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (he : r*l = D^2-s^2)
    (h : 0.645*D^2-0.55*(D^2-s^2) ≤ D*r) :
    0.645*D^2+(D^2-s^2) ≤ D*(r+l) := by
  have hd := G.pos
  by_cases hu : r ≤ 0.645*D
  · linarith only [he,h,mul_le_mul_of_nonneg_right hu hl,mul_nonneg hd.le hl]
  have hv : 1.55*l ≤ D := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [he,G.p_limit hs,mul_le_mul_of_nonneg_right (le_of_not_ge hu) hl,sq_nonneg D]
  linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) (sub_nonneg.mpr hv),he,
    mul_nonneg hd.le hl,mul_nonneg hr hl]

lemma DoubleWay.sharp_gap (H : DoubleWay X D s t a p b q)
    (G : HighField X D s t) (J : Jump (outer X D s) 1 a p b q)
    (hs : 0.875*D < s) :
    0.645*D^2+(D^2-s^2) ≤ D*(D*separationAngle (active X D) a) := by
  have K := H.restrict G J
  have hab := G.base_pin K.start.toBase
  have hpq := G.base_pin K.finish.toBase
  have h₁ := along_eq a b q
  have h₂ := along_eq a p b
  rw [hab,H.aq] at h₁
  rw [hab,dist_comm p b,H.bp] at h₂
  have h := (H.trapezoid G J).product
  have h₃ : dist a p+dist b q ≤ D*separationAngle (active X D) a := by
    apply le_of_sq_le_sq _ (mul_nonneg G.pos.le K.gap_positive)
    linarith only [K.gap_cos hab hpq,h₁,h₂,h,
      mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=separationAngle (active X D) a))
        (sq_nonneg D)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ G.pos.le)
  have hh := H.first
  unfold endCost at hh
  rcases cost_split hh with k|k
  · rw [add_comm (dist a p)]
    rw [mul_comm (dist a p)] at h
    exact G.gap_sharp hs dist_nonneg dist_nonneg h (H.side_sharp G J hs k).2
  exact G.gap_sharp hs dist_nonneg dist_nonneg h (H.swap.side_sharp G J.swap hs k).2
end

section
lemma Top.benefit_one (T : Top X D s) (ha : a ∈ active (hubs X D) D) :
    (D^2-s^2)/2 ≤ D*widthD X D a := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  obtain ⟨c,F⟩ := T.another_end (active_sub ha) (T.hub_visible (active_sub hb) hab)
  obtain ⟨d,H⟩ := T.another_end (active_sub hb) (T.hub_visible (active_sub ha) ((dist_comm _ _).trans hab))
  linarith only [F.benefit H,mul_le_mul F.chord (T.bound _ H.xa _ H.xc) dist_nonneg
    (widthD_nonneg _ T.pos)]

lemma Top.active_hubs (G : Top X D s) :
    distMult (hubs X D) D ≤ (active (hubs X D) D).card ∧
      (0 < distMult (hubs X D) D → distMult (hubs X D) D < (active (hubs X D) D).card) := by
  rw [← active_eq (hubs X D) D]
  by_cases h : (active (hubs X D) D).Nonempty
  · have := G.toBad.forest.strict G.pos (active_sub.trans hubs_X) h
    exact ⟨this.le,fun _ => this⟩
  rw [not_nonempty_iff_eq_empty.mp h,empty_mult G.pos (by simp)]
  simp

namespace HighField
variable (G : HighField X D s t)
include G

lemma sharp_sum (hs : 0.875*D < s) (h : (dualJumps X D s t 1).Nonempty)
    {k m : ℕ} (hk : k ≤ (profileHubs X D s t).card)
    (hm : m = 0 ∨ k+m ≤ (active (hubs X D) D).card) :
    k*(0.645*D^2-0.55*(D^2-s^2)) + m*((D^2-s^2)/2) ≤ D*(∑ a ∈ hubs X D, widthD X D a) := by
  obtain ⟨⟨a,p⟩,h⟩ := h
  obtain ⟨b,q,J,H⟩ := dual_witness h
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hk
  have hu : W ⊆ hubs X D := hW.trans profile_sub
  have hv : ∀ x ∈ W, 0.645*D^2-0.55*(D^2-s^2) ≤ D*widthD X D x := by
    intro x hx
    obtain ⟨_,i,j,z,F,R⟩ := mem_filter.mp (hW hx)
    exact (R.large_linear hs (H.ratio G J)).trans (mul_le_mul_of_nonneg_left F.ends.chord G.pos.le)
  have h₁ := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul,hw,← mul_sum] at h₁
  have hl : m ≤ (active (hubs X D) D \ W).card := by
    have := card_le_card (show active (hubs X D) D ⊆ (active (hubs X D) D \ W) ∪ W from
      fun x hx => by
        by_cases hx' : x ∈ W
        · exact mem_union_right _ hx'
        exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩))
    have := card_union_le (active (hubs X D) D \ W) W
    omega
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hl
  have h₂ := sum_le_sum (s:=Y) fun _ hx => G.benefit_one (sdiff_subset (hY hx))
  rw [sum_const,nsmul_eq_mul,hy,← mul_sum] at h₂
  have hh := sum_le_sum_of_subset_of_nonneg (show Y ⊆ hubs X D \ W from
    fun _ hx => mem_sdiff.mpr ⟨active_sub (sdiff_subset (hY hx)),(mem_sdiff.mp (hY hx)).2⟩)
    (f:=widthD X D) (fun a _ _ => widthD_nonneg a G.pos)
  rw [← sum_sdiff hu (f:=widthD X D),mul_add,add_comm (D*_)]
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left hh G.pos.le))

end HighField
end

section
def sharpSeams (X : Finset Pt) (D s : ℝ) :=
  (seams (active X D) 1).filter (fun m => (0.645*D^2+(D^2-s^2)) ≤ D*(D*separationAngle (active X D) m.1))

namespace HighField
variable (G : HighField X D s t)
variable (hw : 0.875*D < s)
include G hw

lemma dual_sharp : (dualJumps X D s t 1).card ≤ (sharpSeams X D s).card := by
  apply relation_bound (fun m n => m.1 = n.1)
  · rintro ⟨a,p⟩ h
    obtain ⟨b,q,J,H⟩ := dual_witness h
    exact ⟨(a,b),mem_filter.mpr ⟨mem_seams.mpr (H.restrict G J).seam,H.sharp_gap G J hw⟩,rfl⟩
  intro m hm n hn _ _ h k
  exact jumps_fst (dual_sub hm) (dual_sub hn) (h.trans k.symm)

lemma sharp_span {k m : ℕ} (hk : k+m ≤ 2*components X D)
    (hl : k ≤ (dualJumps X D s t 1).card) :
    2*D*(∑ a ∈ hubs X D, widthD X D a) + k*(0.645*D^2+(D^2-s^2)) + m*(D^2-s^2) ≤ 2*π*D^2 := by
  obtain ⟨W,hW,hk'⟩ := exists_subset_card_eq (hl.trans (G.dual_sharp hw))
  have hs : W ⊆ seams (active X D) 1 := hW.trans (filter_subset _ _)
  let f : Pt × Pt → ℝ := fun m => D*(D*separationAngle (active X D) m.1)
  have h₁ : ∀ m ∈ W, (0.645*D^2+(D^2-s^2)) ≤ f m :=
    fun _ hm => (mem_filter.mp (hW hm)).2
  have h₀ := sub_nonneg.mpr ((sq_le_sq₀ G.positive.le G.pos.le).mpr G.gap.le)
  have h₂ : ∀ m ∈ seams (active X D) 1 \ W, D^2-s^2 ≤ f m := by
    intro n hn
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (G.seam_width (mem_seams.mp (mem_sdiff.mp hn).1)) G.pos.le,
      mul_le_mul_of_nonneg_right G.slant (sqrt_nonneg (D^2-s^2)),sq_sqrt h₀,h₀]
  have h₃ := sum_le_sum h₁
  have h₄ := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul,hk'] at h₃
  rw [sum_const,nsmul_eq_mul] at h₄
  have h₅ := card_sdiff_add_card_eq_card hs
  rw [G.component_count (by norm_num : (1:ℝ)^2=1),hk'] at h₅
  have h₆ : (m:ℝ) ≤ (seams (active X D) 1 \ W).card := by
    exact_mod_cast (show m ≤ (seams (active X D) 1 \ W).card by omega)
  have h₇ := sum_sdiff hs (f:=f)
  have h₈ : k*(0.645*D^2+(D^2-s^2)) + m*(D^2-s^2) ≤ ∑ m ∈ seams (active X D) 1, f m := by
    linarith only [h₃,h₄,h₇,mul_le_mul_of_nonneg_right h₆ h₀]
  have hu := sum_le_sum_of_subset_of_nonneg (show hubs X D ⊆ active X D from hubs_pin)
    (f:=widthD X D) (fun a _ _ => widthD_nonneg a G.pos)
  unfold widthD at hu ⊢
  unfold f at h₈
  rw [← mul_sum,← mul_sum] at hu
  rw [← mul_sum,← mul_sum] at h₈
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu G.pos.le,h₈,congrArg (fun r => D^2*r) G.pins_paired.full_turn]

lemma no_sharp_four (h : (dualJumps X D s t 1).Nonempty) :
    (dualJumps X D s t 1).card < 4 := by
  have hu : (dualJumps X D s t 1).card ≤ 2*components X D := by
    have k := card_le_card (show sharpSeams X D s ⊆ seams (active X D) 1 from filter_subset _ _)
    rw [G.component_count (by norm_num : (1:ℝ)^2=1)] at k
    exact (G.dual_sharp hw).trans k
  by_contra! hn
  have := dual_both X D s t
  have := G.joint_limit_room hw h
  have h₁ := G.sharp_sum hw h (k:=3) (m:=0) (by omega) (.inl rfl)
  have h₂ := G.sharp_span hw (k:=4) (m:=0) (by omega) hn
  push_cast at h₁ h₂
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right pi_lt_d20 (sq_pos_of_pos G.pos),
    (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap,sq_nonneg D]

end HighField

lemma HighField.dual_limit_room (G : HighField X D s t) (H : LargeSpine X D)
    (h : (dualJumps X D s t 1).Nonempty) :
    (dualJumps X D s t 1).card = 2 ∧ (claims X D s t).card ≤ 1 := by
  have hw := H.scale G.toHighThird
  have hn := card_pos.mpr h
  have ha := G.no_sharp_four hw h
  have hb := dual_both X D s t
  have hc := G.joint_limit_room hw h
  have h₂ : 2 ≤ (dualJumps X D s t 1).card := by omega
  refine ⟨by omega,?_⟩
  by_contra! hk
  have hp : 4 ≤ (profileHubs X D s t).card := by omega
  have hd := mul_lt_mul_of_pos_right pi_lt_d20 (sq_pos_of_pos G.pos)
  have hl := G.p_limit hw
  by_cases hj : 2 ≤ components X D
  · have h₁ := G.sharp_sum hw h hp (m:=0) (.inl rfl)
    have h₃ := G.sharp_span hw (m:=2) (by omega) h₂
    push_cast at h₁ h₃
    linarith only [h₁,h₃,hd,hl,sq_nonneg D]
  have ho := H.size G.toTop
  have hi := G.hub_edges
  have he := G.active_hubs.2 (by omega)
  have h₁ := G.sharp_sum hw h hp (m:=2) (.inr (by omega))
  have hu := G.positive_components
  have h₃ := G.sharp_span hw (m:=0) (by omega) h₂
  push_cast at h₁ h₃
  linarith only [h₁,h₃,hd,hl,sq_nonneg D]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

variable {α β : ℝ}

section
lemma HighField.no_dual_room (G : HighField X D s t) (H : LargeSpine X D)
    (P : AnglePattern X D s t l α α) : dualJumps X D s t 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,p⟩ ha
  obtain ⟨b,q,J,F⟩ := dual_witness ha
  have hs := H.scale G.toHighThird
  have hd := P.pos
  have h₁ := P.profile.large_squared hs (F.ratio G J)
  rw [fanChord_sq] at h₁
  linarith only [h₁,P.p_limit hs,mul_lt_mul_of_pos_left hs hd,
    congrArg (fun x => D*x) (P.equal_ratio rfl),sq_pos_of_pos hd]

lemma WeakWide.equal_angle (P : WeakWide X D s t l) (H : LargeSpine X D)
    (hn : NoMarker X D s t) : ∃ α, AnglePattern X D s t l α α := by
  have hk : MarkerLimit X D s t := Or.inr hn
  have hd := P.dual_limit_room H
  have hf : (claims X D s t).Nonempty := by
    have h := P.improved hk (show (1:ℝ)^2=1 by norm_num)
    apply card_pos.mp
    by_cases ht : (dualJumps X D s t 1).Nonempty
    · have := (hd ht).1
      omega
    rw [not_nonempty_iff_eq_empty.mp ht,card_empty] at h
    omega
  obtain ⟨α,β,A⟩ := P.angle_pattern hf
  have he : α = β := by
    by_contra ht
    exact (show ForestPattern X D s t l α β from ⟨A,hk,hd,ht⟩).impossible
  exact ⟨α,he.symm ▸ A⟩

structure LevelFans (X : Finset Pt) (D s t l α : ℝ) : Prop extends AnglePattern X D s t l α α where
  room : LargeSpine X D
  clean : NoMarker X D s t

lemma WeakWide.level_fans (P : WeakWide X D s t l) (H : LargeSpine X D)
    (hn : NoMarker X D s t) : ∃ α, LevelFans X D s t l α := by
  obtain ⟨α,A⟩ := P.equal_angle H hn
  exact ⟨α,A,H,hn⟩

lemma LevelFans.long_need (P : LevelFans X D s t l α) :
    2+2*(zeroT X X D s t).card + (oneT X X D s t).card +
        lostMiddle X D s t + (starExceptions X D s l).card ≤ (claims X D s t).card := by
  have := P.star_save 1
  have h := P.improved (Or.inr P.clean) (show (1:ℝ)^2=1 by norm_num)
  rw [P.no_dual_room P.room P.toAnglePattern,card_empty] at h
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

variable {α u₀ v₀ : ℝ}

section
structure Tilted (X : Finset Pt) (D s t l : ℝ) : Prop extends WeakWide X D s t l where
  room : LargeSpine X D
  projected : 1.72*s*l ≤ s^2-t^2+l^2
  main : 7*(D^2-s^2) < 12*(s^2-t^2)

namespace AnglePattern
variable (P : AnglePattern X D s t l α α)
include P

lemma square_chord : (fanChord D α)^2 = D*(D-s) := by
  rw [fanChord_sq,P.equal_ratio rfl]
  ring

lemma level_relation (R : Radial D s s (fanChord D α) u₀ v₀) :
    D^2*(s^2-t^2+(u₀-v₀)^2) = 2*(u₀-v₀)*u₀*s^2 := by
  have hh : D^2*(u₀-fanChord D α*sin (α+α)) = u₀*s^2 := by
    rw [P.radial_formula R,P.equal_ratio rfl,sin_add,fanChord]
    have hs := sin_two_mul (α/2)
    have hc := cos_two_mul' (α/2)
    rw [show 2*(α/2)=α by ring] at hs hc
    rw [hs,show cos α = 1 - 2*sin (α/2)^2 by linarith only [hc,sin_sq_add_cos_sq (α/2)]]
    ring
  linarith only [congrArg (fun y => 2*(u₀-v₀)*y) hh,congrArg (fun y => D^2*y) (P.formula R),
    congrArg (fun y => D^2*y) R.outer,congrArg (fun y => D^2*y) R.inner]

lemma level_lower (hs : 0.875*D < s) (R : Radial D s s (fanChord D α) u₀ v₀) :
    0.984*D ≤ u₀ := by
  have hd := P.pos
  apply (sq_le_sq₀ (by positivity) R.hp).mp
  rw [R.outer,P.square_chord]
  linarith only [mul_lt_mul_of_pos_left hs hd,sq_nonneg D]

lemma level_project (R : Radial D s s (fanChord D α) u₀ v₀) {c : ℝ}
    (hc : 1.7 ≤ c) (hu : c*D^2 ≤ 2*s*u₀) :
    c*s*l ≤ s^2-t^2+l^2 := by
  have h : c*s*(u₀-v₀) ≤ s^2-t^2+(u₀-v₀)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [P.level_relation R,mul_le_mul_of_nonneg_right hu (mul_pos P.positive R.diff).le]
  linarith only [h,mul_nonneg (sub_nonneg.mpr (P.offset R).2)
    (show 0 ≤ c*s-((u₀-v₀)+l) by
      linarith only [mul_le_mul_of_nonneg_right hc P.positive.le,R.shorter,P.short,P.lower,P.pos])]

lemma level_scale (hs : 0.875*D < s) : s < 0.91*D := by
  by_contra! hn
  obtain ⟨_,u,v,_,R,_⟩ := P.profile
  have hd := P.pos
  have h₁ : 1.79*D^2 ≤ 2*s*u := by
    linarith only [mul_le_mul hn (P.level_lower hs R) (by positivity) P.positive.le,sq_nonneg D]
  have h₂ := P.level_project R (by norm_num : (1.7:ℝ) ≤ 1.79) h₁
  have ht : 0.9*s ≤ t := by linarith only [hn,P.height,hd]
  have h₃ : 4*s^2-t^2 < (1.79*s)^2 := by
    have hs' := P.positive
    linarith only [(sq_le_sq₀ (by positivity) P.tpos.le).mpr ht,sq_pos_of_pos hs']
  have h₄ := weak_chord P.tpos P.M.pos P.lt P.lengths P.weak
  have hpos := P.positive
  have hl := P.M.pos
  linarith only [h₄,mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hl),
    (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 1.79*s*l).trans h₂)).mpr h₂]

lemma level_angle (hs : 0.875*D < s) : 0.30 < α := by
  by_contra! hn
  have h₁ := cos_le_cos_of_nonneg_of_le_pi P.left.1.le (by linarith only [pi_gt_three]) hn
  have h₂ : 0.955 ≤ cos α := by
    linarith only [h₁,one_sub_sq_div_two_le_cos (x:=0.30)]
  linarith only [P.level_scale hs,P.equal_ratio rfl,mul_le_mul_of_nonneg_left h₂ P.pos.le]

lemma tilted (H : LargeSpine X D) : Tilted X D s t l := by
  obtain ⟨_,u,v,_,R,_⟩ := P.profile
  have hd := P.pos
  have hs := H.scale P.toHighThird
  have hu := P.level_lower hs R
  have h₁ : 1.72*D^2 ≤ 2*s*u := by
    linarith only [mul_le_mul hs.le hu (by positivity) P.positive.le,sq_nonneg D]
  refine ⟨P.toWeakWide,H,P.level_project R (by norm_num) h₁,?_⟩
  have h₂ : 1.72*s*(u-v) ≤ s^2-t^2+(u-v)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [P.level_relation R,mul_le_mul_of_nonneg_right h₁ (mul_pos P.positive R.diff).le]
  have h₃ : u ≤ D := by
    apply (sq_le_sq₀ R.hp hd.le).mp
    linarith only [R.outer,sq_nonneg (fanChord D α)]
  have h₄ : 7*(u+v) < 12*(1.72*s-(u-v)) := by
    linarith only [h₃,R.short,R.diff,hs,hd]
  linarith only [h₂,R.outer,R.inner,mul_lt_mul_of_pos_right h₄ R.diff]

end AnglePattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma CenterMark.projection (F : CenterMark X D s t e z a b p x)
    (G : HighSmall X D s t l) : √3*s*l ≤ s^2-t^2+l^2 := by
  have hn := active_ne_rest F.key.left (last_rest F.hz)
  have hl := G.M.le F.xp F.xz hn
  have h₁ := (dist_comm _ _).trans_le (F.rest_limit (last_rest F.hz) F.xp)
  have h := corner_sq F.neq hn F.px F.pb F.hzx F.zb
  have hr := F.chord_small (dist_pos.mpr hn) h₁ F.cap_xb h
  have h₂ : √3*s*dist p z ≤ s^2-t^2+dist p z^2 := by
    have hs := G.positive
    apply (sq_le_sq₀ (by positivity) (by
      linarith only [(sq_lt_sq₀ G.tpos.le hs.le).mpr G.lt,sq_nonneg (dist p z)])).mp
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h,mul_le_mul_of_nonneg_right (sq_cap F.cap_xb) (sq_nonneg (dist p z))]
  have h₃ : 1.5 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₄ : dist p z + l ≤ √3*s := by
    linarith only [mul_le_mul_of_nonneg_right h₃ G.positive.le,hr,G.lower_t,G.lower,G.width,G.pos]
  linarith only [h₂,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₄)]

lemma HighThird.tilted (G : HighThird X D s t) (H : LargeSpine X D) (M : Minimal X l) :
    Tilted X D s t l := by
  have W := H.weak_wide G M
  by_cases hn : NoMarker X D s t
  · obtain ⟨_,P⟩ := W.equal_angle H hn
    exact P.tilted H
  unfold NoMarker at hn
  push Not at hn
  obtain ⟨e,z,a,b,p,x,F,_⟩ := hn
  have h : 1.72 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact ⟨W,H,by linarith only [F.projection W.toHighSmall,
    mul_le_mul_of_nonneg_right h (mul_pos G.positive M.pos).le],F.large⟩

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma high_s : 0.875*D < s := G.room.scale G.toHighThird

lemma length : 0.729*D < s-l ∧ l < 0.146*D := by
  constructor <;> linarith only [G.high_s,G.L.fraction,G.pos]

lemma separation : t+0.77*l < s := by
  by_contra! hn
  have h : s-t ≤ 0.77*l := by linarith only [hn]
  linarith only [G.projected,mul_le_mul_of_nonneg_right h (add_nonneg G.positive.le G.tpos.le),
    mul_lt_mul_of_pos_right (show 0.77*(s+t)+l < 1.72*s by
      linarith only [G.lt,G.high_s,G.length.2,G.pos]) G.M.pos]

lemma wide : 1.35*D*l < s^2-t^2 := by
  linarith only [G.projected,mul_lt_mul_of_pos_right G.high_s G.M.pos,
    mul_lt_mul_of_pos_right G.length.2 G.M.pos,mul_pos G.pos G.M.pos]

lemma spare : Spacious X D := G.room.spare G.toTop

lemma short_gap : l*D < s^2-t^2 := by linarith only [G.wide,mul_pos G.pos G.M.pos]

end Tilted
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma Tilted.hollow (G : Tilted X D s t l) (H : MidRay e z a x b)
    (ha : s-l ≤ dist z a) (ha' : dist z a ≤ t) (hb : s-l ≤ dist z b)
    (hx : dist z x ≤ t) (hu : dist z u ≤ t)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) (hux : dist u x = D) : False := by
  have hr : 0 < s-l := by linarith only [G.length.1,G.pos]
  have hd : 3*l < 2*dist z u := by
    linarith only [G.L.fraction,G.separation,G.M.pos,hux,dist_triangle u z x,dist_comm u z,hx]
  have hd' : l ≤ dist z u := by linarith only [hd,G.M.pos]
  have hs := hu.trans G.lt.le
  obtain ⟨ha₁,ha₂⟩ := strong_ray_limit G.M.pos hr (ha.trans ha') G.third_gap hd' hs ha hua
  obtain ⟨hb₁,hb₂⟩ := strong_ray_limit G.M.pos hr (ha.trans ha') G.third_gap hd' hs hb hub
  have hh := ray_below G.tpos H.left.ac hx (hs.trans G.gap.le) hux.ge
  have hp : 0 < 2*t := by linarith only [G.tpos]
  exact hd.not_ge (H.trough_bound (dist_pos.mp (G.M.pos.trans_le hd'))
    (le_of_mul_le_mul_left (hh.trans ha₂) hp) (le_of_mul_le_mul_left (hh.trans hb₂) hp)
    ha₁ hb₁ G.M.pos.le)

lemma Tilted.trough_loss (G : Tilted X D s t l)
    (hr : s-l ≤ r) (ht : r ≤ t) :
    D*(t^2-r^2) < (D-t)*(t^2+D*t-D^2) := by
  have hd := G.pos
  have he : 0 ≤ t-r := sub_nonneg.mpr ht
  have ha : t-r ≤ 0.23*l := by linarith only [G.separation,hr]
  have hb : t+r ≤ 2*D := by linarith only [G.gap,G.lt,ht]
  have hk : t^2-r^2 ≤ 0.46*D*l := by
    linarith only [mul_le_mul_of_nonneg_right hb he,mul_le_mul_of_nonneg_left ha hd.le]
  have h₀ : 1.6*l ≤ D-t := by linarith only [G.separation,G.L.fraction,G.M.pos]
  have h₁ : 0.31*D^2 ≤ t^2+D*t-D^2 := by
    linarith only [mul_le_mul_of_nonneg_left G.wide_t.le hd.le,
      (sq_le_sq₀ (by positivity) G.tpos.le).mpr G.wide_t.le,sq_nonneg D]
  linarith only [mul_le_mul_of_nonneg_left hk hd.le,
    mul_le_mul h₀ h₁ (by positivity) (sub_nonneg.mpr (G.lt.trans G.gap).le),
    mul_pos G.M.pos (sq_pos_of_pos hd)]

lemma Tilted.partial_hollow (G : Tilted X D s t l) (H : MidRay e z a x b)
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
        (sq_lt_sq₀ (show 0 ≤ 0.729*D by have := G.pos;positivity) hr.le).mpr G.length.1,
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

lemma Tilted.spare_support (G : Tilted X D s t l)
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
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma contact_turn (h : dist x q = t) (hv : dist p q ≤ t) :
    dist x p^2 ≤ 2*along x q p ∧
    4*turn x q p^2 ≤ dist x p^2*(4*t^2-dist x p^2) := by
  have a := along_eq x q p
  have b := coords x q p
  rw [h,dist_comm q p] at a
  rw [h] at b
  have ha : dist x p^2 ≤ 2*along x q p := by linarith only [a,sq_cap hv]
  exact ⟨ha,by linarith only [b,(sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans ha)).mpr ha]⟩

set_option maxHeartbeats 600000 in
lemma limiting_turn (ht : 0 < t) (hl : 0 < l) (hs : 0 < s) (hlt : l < t)
    (h : dist x q = t) (hu : dist x p ≤ t) (hv : dist p q ≤ t)
    (h₁ : dist x w = l) (h₂ : dist w q ≤ t) (h₃ : dist w p = s)
    (hq : √3*s*l ≤ s^2-t^2+l^2) (hw : l^2 < s^2-t^2) :
    √3*s*l = s^2-t^2+l^2 ∧ dist x p = t ∧ dist p q = t ∧ dist w q = t := by
  obtain ⟨hp,hp'⟩ := contact_turn h hv
  obtain ⟨ha,ha'⟩ := contact_turn h h₂
  rw [h₁] at ha ha'
  have he := coord_dot x q w p
  have hf := along_eq x w p
  rw [h] at he
  rw [h₁,h₃] at hf
  have hk := mul_le_mul ha hp (sq_nonneg _) ((sq_nonneg _).trans ha)
  have hlt' := (sq_lt_sq₀ hl.le ht.le).mpr hlt
  have hy : t^2*(2*(s^2-t^2)-l^2) ≤ -4*turn x q w*turn x q p := by
    linarith only [he,hk,congrArg (fun v => t^2*v) hf,
      mul_nonneg (sub_nonneg.mpr (sq_cap hu)) (show 0 ≤ 2*t^2-l^2 by linarith only [hlt',sq_nonneg t])]
  have hz : 4*turn x q p^2 ≤ 3*(t^2)^2 := by
    linarith only [hp',mul_nonneg (sub_nonneg.mpr (sq_cap hu))
      (show 0 ≤ 3*t^2-dist x p^2 by linarith only [sq_cap hu,sq_nonneg t])]
  have hsq : (-4*turn x q w*turn x q p)^2 ≤ (t^2)^2*(3*l^2*(4*t^2-l^2)) := by
    linarith only [mul_le_mul ha' hz (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (by linarith only [hlt',sq_pos_of_pos ht]))]
  have hp₀ : 0 ≤ t^2*(2*(s^2-t^2)-l^2) := mul_nonneg (sq_nonneg _)
    (by linarith only [hw,sq_nonneg l])
  have hq' := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ √3*s*l).trans hq)).mpr hq
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hq'
  have heq : t^2*(2*(s^2-t^2)-l^2) = -4*turn x q w*turn x q p := by
    apply hy.antisymm
    apply (sq_le_sq₀ (hp₀.trans hy) hp₀).mp
    linarith only [hsq,mul_le_mul_of_nonneg_left hq' (sq_nonneg (t^2))]
  rw [← heq,mul_pow] at hsq
  have hz' := le_of_mul_le_mul_left hsq (sq_pos_of_pos (sq_pos_of_pos ht))
  have heq' : dist x p = t := by
    apply hu.eq_of_not_lt
    intro hn
    linarith only [he,hk,heq,congrArg (fun v => t^2*v) hf,
      mul_pos (sub_pos.mpr ((sq_lt_sq₀ dist_nonneg ht.le).mpr hn))
        (show 0 < 2*t^2-l^2 by linarith only [hlt',sq_pos_of_pos ht])]
  rw [heq'] at hf hp hk
  have hprod : (2*along x q w)*(2*along x q p) ≤ l^2*t^2 := by
    linarith only [he,heq,congrArg (fun v => t^2*v) hf]
  have hpa : 2*along x q p ≤ t^2 := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right ha ((sq_nonneg _).trans hp)).trans hprod) (sq_pos_of_pos hl)
  have hwa : 2*along x q w ≤ l^2 := le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hp ((sq_nonneg _).trans ha)).trans hprod) (sq_pos_of_pos ht)
  refine ⟨?_,heq',?_,?_⟩
  · apply hq.antisymm
    apply (sq_le_sq₀ ((by positivity : 0 ≤ √3*s*l).trans hq) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hz']
  · have h' := along_eq x q p
    rw [h,heq',dist_comm q p] at h'
    exact hv.antisymm ((sq_le_sq₀ ht.le dist_nonneg).mp (by linarith only [hpa,h']))
  have h' := along_eq x q w
  rw [h,h₁,dist_comm q w] at h'
  exact h₂.antisymm ((sq_le_sq₀ ht.le dist_nonneg).mp (by linarith only [hwa,h']))
end

section
structure SupportLeg (X : Finset Pt) (D s t l : ℝ) (x w p : Pt) : Prop
    extends Tilted X D s t l where
  hx : x ∈ unused X D s
  hw : w ∈ rim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

lemma Tilted.leg (N : Tilted X D s t l) (hx : x ∈ unused X D s)
    (hw : w ∈ shell (rim X D s) x l) : ∃ p, SupportLeg X D s t l x w p := by
  obtain ⟨hw,hxw⟩ := mem_shell.mp hw
  obtain ⟨p,hp,hwp⟩ := (mem_active.mp (mem_rim.mp hw).2).2
  exact ⟨p,N,hx,hw,hp,hxw,hwp⟩

namespace SupportLeg
variable (F : SupportLeg X D s t l x w p)
include F

lemma xx : x ∈ X := unused_subset F.hx

lemma wx : w ∈ X := rim_subset F.hw

lemma lower : s-l ≤ dist x p := by
  linarith only [dist_triangle w x p,dist_comm w x,F.xw,F.wp]

lemma upper : dist x p ≤ t := F.unused_le F.hx F.hp

lemma len : 0 < dist x p := by linarith only [F.lower,F.length.1,F.pos]

lemma outer : p ∈ outer X D s := by
  by_cases h : p ∈ active X D
  · exact pin_outer h
  exact inner_outer (mem_pin (mem_rest.mpr ⟨F.hp,h⟩) (rim_sub F.hw) ((dist_comm _ _).trans F.wp))

lemma large : 0.95*t ≤ dist x p := by
  linarith only [F.lower,F.separation,F.wide_t,F.length.2,F.pos]

lemma compare (hb : b ∈ X) (hxb : dist x b = t) : dist p b ≤ t :=
  F.spare_support F.hx F.outer hb F.lower hxb (F.spare p F.hp b hb)

lemma forward (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t)
    (h : √3*s*l ≤ s^2-t^2+l^2) :
    √3*s*l = s^2-t^2+l^2 ∧ dist x p = t ∧ dist p b = t ∧ dist w b = t :=
  limiting_turn F.tpos F.M.pos F.positive F.lengths hxb F.upper (F.compare hb hxb)
    F.xw hwb F.wp h (by linarith only [F.short_gap,mul_lt_mul_of_pos_left (F.lengths.trans (F.lt.trans F.gap)) F.M.pos])

lemma tilt : 0.78*l*t ≤ -along x w p := by
  have h₁ := along_eq x w p
  rw [F.xw,F.wp] at h₁
  have h₂ : 1.56*t+2*l ≤ 1.72*s := by
    linarith only [F.length.2,F.separation,F.wide_t,F.pos]
  linarith only [h₁,F.projected,mul_le_mul_of_nonneg_right h₂ F.M.pos.le,sq_cap F.upper]

lemma direction (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t) :
    0.45*l*t ≤ |turn x w p| ∧ 0 < turn x w p*turn x w b := by
  have h₁ := along_eq x w b
  rw [F.xw,hxb] at h₁
  have h₂ : 0 ≤ along x w b := by linarith only [h₁,sq_cap hwb,sq_nonneg l]
  have ht := F.tpos
  have hl := F.M.pos
  have h₃ := coord_dot x w p b
  rw [F.xw] at h₃
  have h₄ := along_eq x p b
  rw [hxb] at h₄
  have h₅ : 0.45*(l*t)^2 < turn x w p*turn x w b := by
    have h₆ : 0.9*t^2 < 2*along x p b := by
      linarith only [h₄,sq_cap (F.compare hb hxb),sq_pos_of_pos ht,
        (sq_le_sq₀ (by positivity) dist_nonneg).mpr F.large]
    linarith only [h₃,mul_lt_mul_of_pos_left h₆ (sq_pos_of_pos hl),
      mul_nonpos_of_nonpos_of_nonneg (show along x w p ≤ 0 by
        linarith only [F.tilt,mul_pos hl ht]) h₂]
  refine ⟨?_,lt_trans (by positivity) h₅⟩
  apply le_of_mul_le_mul_right _ (mul_pos hl ht)
  have h₆ := mul_le_mul_of_nonneg_left (turn_bound F.xw hxb) (abs_nonneg (turn x w p))
  rw [← abs_mul] at h₆
  linarith only [h₅,h₆,le_abs_self (turn x w p*turn x w b)]

lemma cone (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t) :
    -along x w p ≤ 0.9*l*t ∧ |turn x w p| ≤ 0.63*l*t := by
  have ht := F.tpos
  have hl := F.M.pos
  have h₁ := coords x w p
  rw [F.xw] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (sq_cap F.upper) (sq_nonneg l)
  constructor
  · have h₃ := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (F.direction hb hxb hwb).1
    rw [sq_abs] at h₃
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₁,h₂,h₃,sq_nonneg (l*t)]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  have h₃ := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.78*l*t).trans F.tilt)).mpr F.tilt
  linarith only [h₁,h₂,h₃,sq_nonneg (l*t)]

end SupportLeg

lemma SupportLeg.pinched (F : SupportLeg X D s t l x w p) (G : SupportLeg X D s t l x w q)
    (hb : b ∈ X) (hxb : dist x b = t) (hwb : dist w b ≤ t) :
    dist p q < 0.28*D := by
  have ht := F.tpos
  have hl := F.M.pos
  obtain ⟨hp,hs⟩ := F.direction hb hxb hwb
  obtain ⟨hq,hk⟩ := G.direction hb hxb hwb
  obtain ⟨h₁,h₂⟩ := F.cone hb hxb hwb
  obtain ⟨h₃,h₄⟩ := G.cone hb hxb hwb
  have hpq := mul_pos hs hk
  rw [mul_mul_mul_comm,← sq] at hpq
  have h₅ := pos_of_mul_pos_left hpq (sq_nonneg _)
  have h₆ : (turn x w p-turn x w q)^2 ≤ (0.18*l*t)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg (|turn x w p|-|turn x w q|)) (by positivity :
      0 ≤ 0.18*l*t)).mpr (abs_le.mpr ⟨by linarith only [hp,h₄],by linarith only [hq,h₂]⟩)
    rw [sq_abs,sub_sq,sq_abs,sq_abs,mul_assoc,← abs_mul,abs_of_pos h₅] at h
    linarith only [h]
  have h₇ : (along x w p-along x w q)^2 ≤ (0.12*l*t)^2 := by
    rw [sq_le_sq]
    rw [abs_of_nonneg (by positivity : 0 ≤ 0.12*l*t)]
    exact abs_le.mpr ⟨by linarith only [G.tilt,h₁],by linarith only [F.tilt,h₃]⟩
  have h₈ := coords_dist x w p q
  rw [F.xw] at h₈
  have hd := F.pos
  apply (sq_lt_sq₀ dist_nonneg (by positivity)).mp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
  linarith only [h₆,h₇,h₈,mul_lt_mul_of_pos_left
    ((sq_lt_sq₀ ht.le hd.le).mpr (F.lt.trans F.gap)) (sq_pos_of_pos hl),sq_nonneg (l*t)]
end

section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma sharper (h : 0.91*D < s) : √3*s*l ≤ s^2-t^2+l^2 := by
  by_cases hn : NoMarker X D s t
  · obtain ⟨_,P⟩ := G.equal_angle G.room hn
    exact (h.asymm (P.level_scale G.high_s)).elim
  unfold NoMarker at hn
  push Not at hn
  obtain ⟨_,_,_,_,_,_,F,_⟩ := hn
  exact F.projection G.toHighSmall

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
  have hd := G.pos
  rcases le_or_gt s (0.91*D) with h|h
  · apply G.sharp_at hxy hxa hya hxb hyb hab (by norm_num : (0:ℝ) ≤ 1.021)
    · linarith only [(sq_le_sq₀ (by positivity)
        ((by positivity : 0 ≤ 1.72*s*l).trans G.projected)).mpr G.projected,sq_nonneg (s*l)]
    linarith only [mul_le_mul_of_nonneg_left h hd.le,G.reserve_scale,G.wide,
      mul_lt_mul_of_pos_left G.gap hl,(sq_lt_sq₀ hs.le hd.le).mpr G.gap,sq_nonneg D]
  apply G.sharp_at hxy hxa hya hxb hyb hab (by norm_num : (0:ℝ) ≤ 1)
  · have he := (sq_le_sq₀ (by positivity)
      ((by positivity : 0 ≤ √3*s*l).trans (G.sharper h))).mpr (G.sharper h)
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
    linarith only [he]
  linarith only [G.short_gap,mul_lt_mul_of_pos_left G.gap hl]

end Tilted
end

section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma rim_single
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := G.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := G.next (rim_subset hy) ha (G.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => G.sharp hxy hxa h hxb hyb (G.room_centers G.spare (rim_sub hx) ha hb hxa hxb)))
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
      linarith only [h₁,h₃,G.L.small,G.projected,sq_cap ht,
        mul_le_mul_of_nonneg_right h₄ (mul_pos hs hl).le,mul_pos hs hl]
    have hk := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ 1.7*s*l).trans hp.le)).mpr hp
    linarith only [hk,h₂,sq_nonneg (turn w a b-turn w a y),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hb _ hy)) (sq_nonneg l),
      mul_le_mul_of_nonneg_right G.major (sq_nonneg l),sq_nonneg (s*l)]
  have hby := G.cap _ hb _ hy (fun hh => ht'
    (G.shared xa hy hb ((dist_comm _ _).trans hab) hh))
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
    betweenCount (active X D) (rest X D) l ≤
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
  have := card_le_card h
  omega

end Tilted
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma Top.leaf_surplus (G : Top X D s) :
    leafSum X (tipsD X D) D + (active (hubs X D) D).card ≤ extrasD X D + (hubs X D).card := by
  have h : ∀ a ∈ hubs X D, leafSurplus (tipsD X D) D a +
      (if a ∈ active (hubs X D) D then 1 else 0) ≤ (middleD X D a).card + 1 := by
    intro a ha
    have := G.leaf_count ha
    unfold leafSurplus
    split
    · rename_i he
      obtain ⟨_,x,hx,hd⟩ := mem_active.mp he
      have : 0 < (shell (hubs X D) a D).card := card_pos.mpr ⟨x,mem_shell.mpr ⟨hx,hd⟩⟩
      omega
    omega
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_flag (show active (hubs X D) D ⊆ hubs X D from active_sub),
    G.middle_total,sum_const,smul_eq_mul,Nat.mul_one] at hh
  exact hh

lemma HighSmall.pin_short (G : HighSmall X D s t l) :
    distMult (active X D) l ≤ leafSum X (tipsD X D) D :=
  G.leaf_min.trans (sum_le_sum fun _ _ => surplus_mono G.close_tips)

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma few : (unused X D s).card + extrasD X D + 1 ≤
    (fixedHubs X D s).card + isolatedD X D := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := G.refined_s he
  have := G.pair_cost G.main he
  have := G.many
  omega

lemma internal : distMult (hubs X D) D + 1 ≤ (active (hubs X D) D).card := by
  have := G.room.size G.toTop
  have := G.few_components
  have := G.hub_edges
  exact G.active_hubs.2 (by omega)

lemma needed :
    (unused X D s).card + (hubs X D).card + 3 + 2*isolatedD X D +
      (rim X D s \ simpleRim X D s).card ≤
    distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l +
      extrasD X D + (nearHubs X D l).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.pin_short
  have := G.leaf_surplus
  have := G.internal
  have := G.hub_edges
  have := G.leaf_rest
  have := G.simple_bound
  have := card_rest X D
  have := G.hub_bound
  have := card_sdiff_add_card_eq_card (show simpleRim X D s ⊆ rim X D s from simple_sub)
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  unfold extrasD at *
  omega

lemma need_four :
    2*(unused X D s).card + 4 + isolatedD X D + (hubs X D).card ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l +
        (fixedHubs X D s).card := by
  have := G.few
  have := G.needed
  have := G.near_marks
  have := card_le_card (near_multi (X:=X) (D:=D) (s:=s) (l:=l))
  omega

lemma four_more :
    2*(unused X D s).card + 4 + isolatedD X D ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l := by
  have := G.need_four
  have := card_le_card (fixed_sub (X:=X) (D:=D) (s:=s))
  omega

end Tilted
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma middle_projection (M : Minimal X l) (ht : 0 < t)
    (hy : y ∈ X) (hz : z ∈ X) (hn : y ≠ z)
    (hxy : dist x y = l) (hxz : dist x z = l) (hxp : dist x p = t)
    (hyp : dist y p ≤ t) (hzp : dist z p ≤ t)
    (he : e^2=1) (ha : 0 < e*turn x z p) (hb : 0 < e*turn x y p)
    (hc : 0 < e*turn x z y) : 0.8*l*t < along x y p := by
  have hl := M.pos
  have h₁ := along_eq x y p
  have h₂ := along_eq x z p
  have h₃ := along_eq x z y
  have h₄ := coord_cross x z y p
  rw [hxy,hxp] at h₁
  rw [hxz,hxp] at h₂
  rw [hxz,hxy,dist_comm z y] at h₃
  rw [hxz] at h₄
  have h₅ : along x z y ≤ l^2/2 := by
    linarith only [h₃,(sq_le_sq₀ hl.le dist_nonneg).mpr (M.le hy hz hn)]
  have h₆ : e*turn x z p ≤ l*t := by
    apply (sq_le_sq₀ ha.le (by positivity)).mp
    rw [mul_pow,he,one_mul]
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (turn_bound hxz hxp)
    rwa [sq_abs] at h
  have h₇ : e*turn x y p ≤ l*t/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
    linarith only [congrArg (fun v => e*v) h₄,mul_le_mul_of_nonneg_right h₅ ha.le,
      mul_le_mul_of_nonneg_left h₆ (sq_nonneg l),
      mul_nonneg hc.le (show 0 ≤ along x z p by linarith only [h₂,sq_cap hzp,sq_nonneg l])]
  have h₈ := (sq_le_sq₀ hb.le (by positivity)).mpr h₇
  rw [mul_pow,he,one_mul] at h₈
  have h₉ := coords x y p
  rw [hxy,hxp] at h₉
  apply (sq_lt_sq₀ (by positivity) (by linarith only [h₁,sq_cap hyp,sq_nonneg l])).mp
  linarith only [h₈,h₉,sq_pos_of_pos (mul_pos hl ht)]

namespace WeakWide
variable (G : WeakWide X D s t l)
include G

lemma full_projection (hx : x ∈ oneT X X D s t) (hy : y ∈ oneT X X D s t)
    (hp : p ∈ X) (hxp : dist x p = t) (hxy : dist x y = l)
    (h : 4 ≤ (shell (boundaryPts X X D s t) x l).card) :
    0.8*l*t < along x y p := by
  let W := shell (boundaryPts X X D s t) x l
  have hh : (W.filter (fun z => ¬ dist z p ≤ t)).card ≤ 2 := by
    apply circles_bound (ne_of_length hxp G.tpos) (r:=l) (s:=s)
    · exact fun _ hz => (mem_shell.mp (mem_filter.mp hz).1).2
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hr := boundary_sub (shell_sub hz)
    exact (dist_comm _ _).trans (G.next (rest_sub hr) hp
      (G.rest_limit hr hp) (lt_of_not_ge hz'))
  have hk := card_filter_add_card_filter_not (s:=W) (fun z => dist z p ≤ t)
  change 4 ≤ W.card at h
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1 < (W.filter (fun z => dist z p ≤ t)).card by omega)
  have hu := one_sub hx
  have hv := one_sub hy
  have hu' : InDisks X (dist x p) x := by rw [hxp];exact fun _ ha => G.unused_le hu ha
  have hv' := G.unused_le hv hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (shell X y t).card by
    rw [(mem_filter.mp hy).2];decide)
  obtain ⟨hq,hyq⟩ := mem_shell.mp hq
  obtain ⟨e,he,H⟩ := dir_of_ne (left_ne_zero_of_mul
    (G.dot le_rfl le_rfl hp hq hxy hxp hv' (G.unused_le hu hq) hyq).ne')
  have hz : ∃ z ∈ W.filter (fun z => dist z p ≤ t), 0 < e*turn x z p := by
    by_contra! hf
    have neg (z) (hz : z ∈ W.filter (fun z => dist z p ≤ t)) : 0 < -e*turn x z p := by
      obtain ⟨hz,hk⟩ := mem_filter.mp hz
      have h' := G.support_side (unused_sub hu) (shell_sub hz) hp hxp.ge hu'
        (hk.trans_eq hxp.symm) (mem_shell.mp hz).2
      rw [neg_mul,neg_pos]
      exact (hf _ (mem_filter.mpr ⟨hz,hk⟩)).lt_of_ne
        (mul_ne_zero (by intro hh;rw [hh] at he;norm_num at he) h')
    exact hn (G.single_side (sign_neg he) (unused_sub hu) hp hxp.ge hu' (mem_filter.mp ha).1
      (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans_eq hxp.symm)
      ((mem_filter.mp hb).2.trans_eq hxp.symm) (neg _ ha) (neg _ hb))
  obtain ⟨z,hz,h₁⟩ := hz
  obtain ⟨hz,hzp⟩ := mem_filter.mp hz
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have hne : y ≠ z := by
    rw [← remainder_eq] at hz
    exact ne_of_mem_of_not_mem hy (mem_sdiff.mp hz).2
  apply middle_projection G.M G.tpos (unused_subset hv) (rest_sub (boundary_sub hz)) hne hxy hxz
    hxp hv' hzp he h₁ H
  have h₂ := G.extreme he (unused_sub hu) hz (unused_sub hv) hp hxp.ge hu' hxz hxy
    (hzp.trans_eq hxp.symm) (hv'.trans_eq hxp.symm) h₁
  have h₃ := same_side_ne G.M.pos hxy hxz (signed_product he H h₁) hne
  rw [turn_swap x z y,mul_neg,neg_pos]
  exact (not_lt.mp h₂).lt_of_ne
    (mul_ne_zero (by intro hh;rw [hh] at he;norm_num at he) h₃)

end WeakWide
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace WeakWide
variable (G : WeakWide X D s t l)
include G

lemma singles_apart (hx : x ∈ oneT X X D s t) (hy : y ∈ oneT X X D s t)
    (h : 4 ≤ (shell (boundaryPts X X D s t) x l).card)
    (k : 4 ≤ (shell (boundaryPts X X D s t) y l).card) :
    dist x y ≠ l := by
  intro hxy
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (shell X x t).card by
    rw [(mem_filter.mp hx).2];decide)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (shell X y t).card by
    rw [(mem_filter.mp hy).2];decide)
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hyq⟩ := mem_shell.mp hq
  have h₁ := G.full_projection hx hy hp hxp hxy h
  have h₂ := G.full_projection hy hx hq hyq ((dist_comm _ _).trans hxy) k
  rw [along_rev,hxy] at h₂
  have h₃ : l*dist p q < along x y p - along x y q := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (G.bound _ hp _ hq) G.M.pos.le,
      mul_lt_mul_of_pos_left G.wide_t G.M.pos,mul_lt_mul_of_pos_left G.width G.M.pos,
      mul_pos G.M.pos G.pos]
  have h₄ := coords_dist x y p q
  have hl := mul_nonneg G.M.pos.le (dist_nonneg (x:=p) (y:=q))
  rw [hxy] at h₄
  linarith only [h₄,(sq_lt_sq₀ hl (hl.trans h₃.le)).mpr h₃,sq_nonneg (turn x y p-turn x y q)]

lemma single_count (h : (oneT X X D s t).card ≤ 2) :
    distMult (oneT X X D s t) l + betweenCount (oneT X X D s t) (boundaryPts X X D s t) l ≤
      (oneT X X D s t).card * 4 := by
  have h₁ := mult_all (W:=oneT X X D s t) l
  have hn : (oneT X X D s t).card.choose 2 ≤ 1 := by
    interval_cases (oneT X X D s t).card <;> decide
  have hh := bound_between (fun _ hx => G.single_four hx)
  by_contra! k
  have hp (a : Pt) (ha : a ∈ oneT X X D s t) :
      4 ≤ (shell (boundaryPts X X D s t) a l).card := by
    by_contra! he
    have hv : betweenCount (oneT X X D s t) (boundaryPts X X D s t) l <
        ∑ _ ∈ oneT X X D s t, (4:ℕ) :=
      sum_lt_sum (fun _ hx => G.single_four hx) ⟨a,ha,he⟩
    rw [sum_const,smul_eq_mul] at hv
    omega
  have he := empty_mult G.M.pos (fun _ hx _ hy => G.singles_apart hx hy (hp _ hx) (hp _ hy))
  omega

lemma short_two (h : (oneT X X D s t).card ≤ 2) :
    distMult (rest X D) l + (boundaryPts X X D s t).card ≤
      distMult (boundaryPts X X D s t) l + (rest X D).card +
      3*(oneT X X D s t).card + 5*(zeroT X X D s t).card := by
  have := G.single_count h
  have := erase_short G.M
    (zero_sub.trans unused_sub : zeroT X X D s t ⊆ rest X D) rest_sub
  have hh := split_mult (first_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)) G.M.pos
  rw [remainder_eq] at hh
  have := boundary_size (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)
  omega

end WeakWide
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma between_double_le (hs : A ⊆ B) (hd : 0 < D) :
    betweenCount A B D ≤ distMult A D + distMult B D := by
  rw [between_comm,between_sum B A _ _ hs,between_self _ hd,between_comm,split_mult hs hd]
  omega

lemma HighField.claim_degree (G : HighField X D s t) (h : claimEnds X D s t ⊆ A)
    (k : A ⊆ hubs X D) : betweenCount (claims X D s t) A D = 2*(claims X D s t).card := by
  calc
    _ = ∑ _ ∈ claims X D s t, 2 := by
      apply sum_congr rfl
      intro a ha
      have he : shell A a D = shell (hubs X D) a D := by
        apply Subset.antisymm (shell_mono k)
        intro b hb
        obtain ⟨hb,hb'⟩ := mem_shell.mp hb
        exact mem_shell.mpr ⟨h (mem_linked.mpr ⟨hb,a,ha,(dist_comm _ _).trans hb'⟩),hb'⟩
      rw [he,(G.claim_clear ha).2]
    _ = _ := by simp [mul_comm]

lemma HighField.claim_small (G : HighField X D s t) (h : (claims X D s t).Nonempty) :
    (claims X D s t).card < distMult (hubs X D) D := by
  have ha := G.toBad.forest.strict G.pos (claims_sub.trans hubs_X) h
  have hh := between_double_le (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)) G.pos
  rw [G.claim_degree claimEnds_sub (Subset.refl _)] at hh
  omega

lemma HighField.extra_ends (G : HighField X D s t)
    (h : distMult (hubs X D) D < 2*(claims X D s t).card) :
    (claims X D s t).card + 2 ≤ (claimEnds X D s t).card := by
  let U := claims X D s t ∪ claimEnds X D s t
  let C := active (claims X D s t) D
  have hu : U ⊆ hubs X D := union_subset claims_sub claimEnds_sub
  have hc : C ⊆ claims X D s t ∩ claimEnds X D s t := by
    intro x hx
    obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
    exact mem_inter.mpr ⟨hx,mem_linked.mpr ⟨claims_sub hx,y,hy,hxy⟩⟩
  have h₁ := between_double_le (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)) G.pos
  rw [G.claim_degree claimEnds_sub (Subset.refl _),← active_eq (claims X D s t)] at h₁
  have hn : C.Nonempty := by
    by_contra! hn
    have h' : distMult C D = 0 := empty_mult G.pos (by simp [hn])
    unfold C at h'
    omega
  have hi : claims X D s t ⊆ U := subset_union_left
  have h₂ := between_double_le hi G.pos
  rw [G.claim_degree subset_union_right hu,← active_eq (claims X D s t)] at h₂
  have he := G.toBad.forest.strict G.pos (hu.trans hubs_X) (hn.mono (active_sub.trans hi))
  have hf := G.toBad.forest.strict G.pos ((active_sub.trans hi).trans (hu.trans hubs_X)) hn
  have hg := card_le_card hc
  have hh := card_union_add_card_inter (claims X D s t) (claimEnds X D s t)
  unfold U C at *
  omega

namespace LevelFans
variable {α : ℝ} (P : LevelFans X D s t l α)
include P

lemma wide : 0.875*D < s := P.room.scale P.toHighThird
lemma narrow : s < 0.91*D := P.level_scale P.wide
lemma opening : 0.30 < α := P.level_angle P.wide

lemma paired (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    0.60*D ≤ widthD X D a + widthD X D b := by
  obtain ⟨c,F⟩ := P.another_end ha (P.hub_visible hb hab)
  obtain ⟨d,K⟩ := P.another_end hb (P.hub_visible ha ((dist_comm _ _).trans hab))
  have hh : α ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 := by
    by_contra! h
    have hc := cos_lt_cos_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (show α ≤ π by linarith only [P.left.2,pi_pos]) h
    linarith only [F.pair_ratio K,mul_lt_mul_of_pos_left hc P.pos,P.equal_ratio rfl]
  unfold widthD
  linarith only [mul_lt_mul_of_pos_left (P.opening.trans_le hh) P.pos]

lemma seven : (hubs X D).card ≤ 7 := by
  obtain ⟨A,ha,hc,hw⟩ := P.toBad.forest.price_cover P.pos (widthD X D) (0.60*D)
    hubs_X (fun a _ => widthD_nonneg a P.pos) (fun _ ha _ hb => P.paired ha hb)
  have hs : 0.414*D ≤ √(D^2-s^2) := by
    have hd := P.pos
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [(sq_lt_sq₀ P.positive.le (by positivity)).mpr P.narrow,sq_nonneg D]
  have he := hc.edge_count P.pos ha
  have h₁ : betweenCount A (hubs X D) D ≤ A.card*2 := bound_between (fun a _ => P.hubs_two a)
  have := P.hub_edges
  have := P.positive_components
  have := P.few_components
  by_contra! hn
  have h₂ : (5:ℝ) ≤ A.card + (components X D:ℝ) := by
    exact_mod_cast (show 5 ≤ A.card + components X D by omega)
  have h₃ : (1:ℝ) ≤ components X D := by exact_mod_cast P.positive_components
  linarith only [P.span,hw,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (components X D)),
    mul_le_mul_of_nonneg_right h₂ P.pos.le,mul_le_mul_of_nonneg_right h₃ P.pos.le,
    mul_lt_mul_of_pos_right pi_lt_d20 P.pos,P.pos]

lemma marked_five : (claims X D s t).card ≤ 5 := by
  have := P.seven
  have := P.hub_edges
  have := P.isolated_lt (P.full.mono claims_sub)
  have := P.claim_small P.full
  omega

lemma two_more (h : 4 ≤ (claims X D s t).card) :
    (claims X D s t).card+2 ≤ (claimEnds X D s t).card := by
  apply P.extra_ends
  have := P.seven
  have := P.hub_edges
  have := P.isolated_bound
  omega

end LevelFans
end

section
namespace LevelFans
variable {α : ℝ} (P : LevelFans X D s t l α)
include P

lemma field : Tilted X D s t l := P.tilted P.room

lemma isolated_corner (F : FixedCorner X D s a b c z) (ha : a ∈ claimEnds X D s t) :
    (shell (boundaryPts X X D s t) z l).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  rcases mem_union.mp hx with h|h
  · have := P.field.rim_single F.wz h hzx
    rw [F.support_size] at this
    omega
  obtain ⟨hu,hh⟩ := mem_heavy.mp h
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp hh
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hxq⟩ := mem_shell.mp hq
  have hb : SupportLeg X D s t l x z b := ⟨P.field,hu,F.wz,F.xb,(dist_comm _ _).trans hzx,F.zb⟩
  have hc : SupportLeg X D s t l x z c := ⟨P.field,hu,F.wz,F.xc,(dist_comm _ _).trans hzx,F.zc⟩
  have hk : 0.28*D < dist b c := by
    rw [F.ends.chord_eq,P.endAngle _ ha]
    exact P.fan_lb
  rcases P.available F.hz (unused_sub hu) hp hq hn hxp hxq with h|h
  · exact hk.asymm (hb.pinched hc hp hxp h)
  exact hk.asymm (hb.pinched hc hq hxq h)

lemma few_ends : 2*(claimEnds X D s t).card + 2*distMult (boundaryPts X X D s t) l ≤
    2*(boundaryPts X X D s t).card := by
  let V := boundaryPts X X D s t
  let W := V.filter (fun z => (shell V z l).card = 0)
  have h₁ : (claimEnds X D s t).card ≤ W.card := by
    apply relation_bound (fun a z => ∃ b c, FixedCorner X D s a b c z)
    · intro a ha
      obtain ⟨_,_,_,_,z,_,F⟩ := P.at_end ha
      exact ⟨z,mem_filter.mpr ⟨mem_union_left _ F.L.wz,P.isolated_corner F.L ha⟩,_,_,F.L⟩
    rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
    exact F.same_hub K
  have h₂ : W.card + W.card + betweenCount V V l ≤ 2*V.card := by
    rw [show W = V.filter (fun z => (shell V z l).card = 0) from rfl,
      card_filter,betweenCount,← sum_add_distrib,← sum_add_distrib,
      ← show (∑ _a ∈ V, 2) = 2*V.card by rw [sum_const,smul_eq_mul,mul_comm]]
    apply sum_le_sum
    intro z hz
    have h : (shell V z l).card ≤ 2 := P.boundary_two hz
    split <;> omega
  rw [between_self _ P.M.pos] at h₂
  unfold W V at *
  omega

lemma five_claims : (claims X D s t).card = 5 := by
  have h := P.long_need
  have k := P.marked_five
  by_contra! hn
  have := P.field.short_two (by omega)
  have := P.few_ends
  have := P.star_need
  have := P.more_ends P.full
  by_cases hc : 4 ≤ (claims X D s t).card
  · have := P.two_more hc
    omega
  omega

lemma seven_ends : 7 ≤ (claimEnds X D s t).card := by
  have := P.five_claims
  have := P.two_more (by omega)
  omega

lemma above : 0.882*D < s := by
  by_contra! hn
  have hd := P.pos
  have hs : 0.47*D ≤ √(D^2-s^2) := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))]
    linarith only [(sq_le_sq₀ P.positive.le (by positivity)).mpr hn,sq_nonneg D]
  have ha : 0.34*D ≤ D*α := by
    apply le_trans _ P.chord_width
    apply (sq_le_sq₀ (by positivity) P.profile.1.le).mp
    rw [P.square_chord]
    linarith only [mul_le_mul_of_nonneg_left hn hd.le,sq_nonneg D]
  have h := P.partial_angle (claimEnds_sub (X:=X) (D:=D) (s:=s) (t:=t))
  rw [sum_congr rfl P.endAngle,sum_const,nsmul_eq_mul] at h
  have h₁ : (7:ℝ) ≤ (claimEnds X D s t).card := by exact_mod_cast P.seven_ends
  have h₂ : (1:ℝ) ≤ components X D := by exact_mod_cast P.positive_components
  linarith only [h,ha,hs,mul_le_mul_of_nonneg_right h₁ (mul_pos hd P.left.1).le,
    mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (D^2-s^2)),mul_lt_mul_of_pos_right pi_lt_d20 hd,hd]

lemma strong : √3*s*l < s^2-t^2+l^2 := by
  obtain ⟨_,u,v,_,R,_⟩ := P.profile
  have hd := P.pos
  have h₁ : 1.733*D^2 ≤ 2*s*u := by
    linarith only [mul_le_mul P.above.le (P.level_lower P.wide R) (by positivity) P.positive.le,
      sq_nonneg D]
  have h₂ : √3 < 1.733 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [P.level_project R (by norm_num) h₁,
    mul_lt_mul_of_pos_right h₂ (mul_pos P.positive P.M.pos)]

end LevelFans
end

section
def touchedU (X : Finset Pt) (D s t : ℝ) := unused X D s \ zeroT X X D s t

lemma touched_sub : touchedU X D s t ⊆ unused X D s := sdiff_subset

lemma touched_degree (hx : x ∈ touchedU X D s t) : 0 < (shell X x t).card :=
  Nat.pos_of_ne_zero (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨touched_sub hx,h⟩))

lemma touched_contact (hx : x ∈ touchedU X D s t) : ∃ p ∈ X, dist x p = t := by
  obtain ⟨p,hp⟩ := card_pos.mp (touched_degree hx)
  exact ⟨p,mem_shell.mp hp⟩

lemma touched_single : oneT X X D s t ⊆ touchedU X D s t :=
  fun _ hx => mem_sdiff.mpr ⟨one_sub hx,(mem_sdiff.mp (first_sub hx)).2⟩

namespace WeakWide
variable (G : WeakWide X D s t l)
include G

lemma touched_dot (hx : x ∈ touchedU X D s t) (hp : p ∈ X) (hxp : dist x p = t)
    (hy : y ∈ shell (touchedU X D s t) x l) (ha : a ∈ X) (hya : dist y a = t) :
    0 < turn x y p * turn x y a :=
  G.dot le_rfl le_rfl hp ha (mem_shell.mp hy).2 hxp (G.unused_le (touched_sub (shell_sub hy)) hp)
    (G.unused_le (touched_sub hx) ha) hya

lemma touched_extreme (he : e^2=1) (hx : x ∈ touchedU X D s t) (hp : p ∈ X)
    (hxp : dist x p = t) (hy : y ∈ shell (touchedU X D s t) x l)
    (hz : z ∈ shell (touchedU X D s t) x l)
    (h : 0 < e*turn x y p) (k : 0 < e*turn x z y) : False := by
  obtain ⟨a,ha,hya⟩ := touched_contact (shell_sub hy)
  exact (G.unused_le (touched_sub (shell_sub hz)) ha).not_gt
    (G.far_contact he hp ha hxp.ge le_rfl hya (mem_shell.mp hy).2 (mem_shell.mp hz).2
      ((G.unused_le (touched_sub (shell_sub hy)) hp).trans_eq hxp.symm)
      ((G.unused_le (touched_sub (shell_sub hz)) hp).trans_eq hxp.symm)
      (G.touched_dot hx hp hxp hy ha hya) h k)

lemma touched_two (hx : x ∈ touchedU X D s t) : (shell (touchedU X D s t) x l).card ≤ 2 := by
  obtain ⟨p,hp,hxp⟩ := touched_contact hx
  apply two_signed (fun y e => 0 < e*turn x y p)
  · intro y hy
    obtain ⟨a,ha,hya⟩ := touched_contact (shell_sub hy)
    exact dir_of_ne (left_ne_zero_of_mul (G.touched_dot hx hp hxp hy ha hya).ne')
  intro y hy z hz e he h k
  by_contra hn
  have hh := same_side_ne G.M.pos (mem_shell.mp hy).2 (mem_shell.mp hz).2 (signed_product he h k) hn
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hh).lt_or_gt with hu|hu
  · exact G.touched_extreme he hx hp hxp hy hz h (by rwa [turn_swap,mul_neg,neg_pos])
  exact G.touched_extreme he hx hp hxp hz hy k hu

lemma touched_edges : distMult (touchedU X D s t) l ≤ (touchedU X D s t).card := by
  have := cap_mult G.M.pos (fun _ hx => G.touched_two hx)
  omega

lemma erased_zeros :
    distMult (unused X D s) l + betweenCount (zeroT X X D s t) (rim X D s) l ≤
       (unused X D s).card + 5*(zeroT X X D s t).card := by
  have he : rest X D \ zeroT X X D s t = rim X D s ∪ touchedU X D s t := by
    ext x
    simp only [mem_union,touchedU,mem_sdiff,unused]
    by_cases h : x ∈ rim X D s
    · have hh : x ∉ zeroT X X D s t := fun hx => (mem_sdiff.mp (zero_sub hx)).2 h
      simp [h,rim_sub h,hh]
    simp [h]
  have h := erase_short G.M (zero_sub.trans unused_sub : zeroT X X D s t ⊆ rest X D) rest_sub
  rw [split_rest X D s G.M.pos,between_sum _ _ (zeroT X X D s t) _ zero_sub,he] at h
  have hs : touchedU X D s t ⊆ rim X D s ∪ touchedU X D s t := subset_union_right
  have hh := split_mult hs G.M.pos
  rw [show (rim X D s ∪ touchedU X D s t) \ touchedU X D s t = rim X D s by
    ext z
    have hn : z ∈ touchedU X D s t → z ∉ rim X D s := fun hz => (mem_sdiff.mp (touched_sub hz)).2
    simp only [mem_sdiff,mem_union];tauto] at hh
  have hi := G.touched_edges
  have := card_sdiff_add_card_eq_card (zero_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t))
  unfold touchedU at *
  omega

end WeakWide
end

section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma strict_pass (h : √3*s*l < s^2-t^2+l^2)
    (hx : x ∈ touchedU X D s t) (hw : w ∈ shell (rim X D s) x l)
    (hb : b ∈ X) (hxb : dist x b = t) : dist w b = s := by
  obtain ⟨p,F⟩ := G.leg (touched_sub hx) hw
  apply G.next F.wx hb (G.rest_limit (rim_sub F.hw) hb)
  exact lt_of_not_ge fun hwb => h.ne (F.forward hb hxb hwb h.le).1

lemma strict_count (h : √3*s*l < s^2-t^2+l^2) :
    betweenCount (touchedU X D s t) (rim X D s) l ≤ 2*(oneT X X D s t).card := by
  have hh : betweenCount (oneT X X D s t) (rim X D s) l ≤ (oneT X X D s t).card * 2 := by
    apply bound_between
    intro x hx
    obtain ⟨p,hp,hxp⟩ := touched_contact (touched_single hx)
    apply circles_bound (ne_of_length hxp G.tpos) (r:=l) (s:=s)
    · exact fun _ hw => (mem_shell.mp hw).2
    exact fun _ hw => (dist_comm _ _).trans (G.strict_pass h (touched_single hx) hw hp hxp)
  have hk : betweenCount (touchedU X D s t \ oneT X X D s t) (rim X D s) l = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx,hk⟩ := mem_sdiff.mp hx
    have h₁ : (shell X x t).card ≠ 1 := fun he => hk (mem_filter.mpr ⟨touched_sub hx,he⟩)
    have := touched_degree hx
    obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp (show 1 < (shell X x t).card by omega)
    obtain ⟨hp,hxp⟩ := mem_shell.mp hp
    obtain ⟨hq,hxq⟩ := mem_shell.mp hq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    exact G.no_shared (rim_sub (shell_sub hw)) (unused_sub (touched_sub hx)) hp hq hn hxp hxq
      (G.strict_pass h hx hw hp hxp) (G.strict_pass h hx hw hq hxq)
  rw [between_sum _ _ _ _ touched_single,hk,zero_add,mul_comm]
  exact hh

lemma strict_cost (h : √3*s*l < s^2-t^2+l^2) :
    distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l ≤
      (unused X D s).card + 2*(oneT X X D s t).card + 5*(zeroT X X D s t).card := by
  have hh := G.strict_count h
  unfold touchedU at hh
  rw [between_sum _ _ (zeroT X X D s t) _ zero_sub]
  have := G.erased_zeros
  omega

end Tilted

lemma HighField.multi_count (P : HighField X D s t) :
    (claimEnds X D s t).card ≤ (rim X D s \ simpleRim X D s).card := by
  apply relation_bound (fun a z => ∃ b c, FixedCorner X D s a b c z)
  · intro a ha
    obtain ⟨_,_,_,_,z,_,F⟩ := P.at_end ha
    have hn : z ∉ simpleRim X D s := fun h => by
      have := (mem_filter.mp h).2
      have := F.L.support_size
      omega
    exact ⟨z,mem_sdiff.mpr ⟨F.L.wz,hn⟩,_,_,F.L⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
  exact F.same_hub K

lemma LevelFans.impossible {α : ℝ} (P : LevelFans X D s t l α) : False := by
  have := P.five_claims
  have := P.seven_ends
  have := P.long_need
  have := P.multi_count
  have := P.field.strict_cost P.strong
  have := P.field.simple_bound
  have h := P.star_need
  rw [split_rest X D s P.M.pos] at h
  have := card_sdiff_add_card_eq_card (show simpleRim X D s ⊆ rim X D s from simple_sub)
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  omega

theorem HighThird.must_mark (G : HighThird X D s t) (H : LargeSpine X D) :
    ∃ e z a b p x, CenterMark X D s t e z a b p x ∧ z ∉ fixedY X D s := by
  by_contra! h
  obtain ⟨l,M⟩ := G.minimal
  obtain ⟨α,F⟩ := (H.weak_wide G M).level_fans H (fun _ _ _ _ _ _ => h _ _ _ _ _ _)
  exact F.impossible
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
structure MarkFrame (X : Finset Pt) (D s t e : ℝ) (p a x b : Pt) : Prop
    extends HighField X D s t where
  room : LargeSpine X D
  key : Base (active X D) p a
  leaf : p ∈ tipsD X D
  vx : x ∈ active X D
  vb : b ∈ active X D
  px : dist p x = s
  pb : dist p b = s
  lowerX : t ≤ dist x b
  upperX : dist x b ≤ s
  sign : e^2=1
  left : Spin e p x a
  right : Spin e p a b
  annex : ∀ u ∈ X, dist a u = D → u = p ∨ dist x u = D ∨ dist b u = D

namespace CenterMark
variable (F : CenterMark X D s t e z a b p x) (G : WeakField X D s t l)
  (H : LargeSpine X D) (hn : z ∉ fixedY X D s)
include F

lemma annex (hu : u ∈ X) (hau : dist a u = D) (hn : u ≠ p)
    (hx : dist x u ≠ D) (hb : dist b u ≠ D) : False := by
  have k := (F.s_center F.axis.rev hu F.xb F.za ((dist_comm _ _).trans hau)
    F.zb.ge F.hzx.ge ((dist_comm _ _).trans_le (F.cap _ F.xb _ hu hb))
    ((dist_comm _ _).trans_le (F.cap _ F.hx _ hu hx))
    (F.rest_limit (last_rest F.hz) hu)).1
  have hab := F.mixed F.xp F.xa F.xb F.pa F.pb
  exact F.unequal_partners F.xa hu F.xp hn hau (F.base_pin F.key.flip)
    F.hb F.face.bc (hab.trans F.lt.le) (by rw [dist_comm b u,dist_comm b p,k,F.pb])

include G H hn

lemma both_pins : x ∈ active X D ∧ b ∈ active X D := by
  have hxb := G.shared_far F.xp (last_rest F.hz) F.neq F.hzx F.zb F.px F.pb
  have hp := F.p_tip hn
  have limit (y : Pt) (hy : y ∈ X) (h : ∀ i ∈ X, ∀ j ∈ X, dist i j = D →
      dist p i = D ∨ dist p j = D ∨ dist y i = D ∨ dist y j = D) : False := by
    obtain ⟨i,hi,j,hj,hij,hin,hjn⟩ := H (insert a (shell (spine X D) y D))
      ((card_insert_le _ _).trans (Nat.succ_le_succ (G.spine_two hy)))
    simp only [mem_insert,mem_shell,hi,hj,true_and,not_or] at hin hjn
    rcases h i (spine_X hi) j (spine_X hj) hij with k|k|k|k
    · exact hin.1 (tipsD_unique hp (spine_X hi) F.xa k F.pa)
    · exact hjn.1 (tipsD_unique hp (spine_X hj) F.xa k F.pa)
    · exact hin.2 k
    exact hjn.2 k
  constructor
  · by_contra hx
    apply limit b F.xb
    intro i hi j hj hij
    have hu := mem_rest.mpr (show x ∈ X ∧ x ∉ active X D from ⟨F.hx,hx⟩)
    have := (G.rest_limit hu hi).trans_lt G.gap |>.ne
    have := (G.rest_limit hu hj).trans_lt G.gap |>.ne
    have := G.cover F.xp F.hx F.xb F.px F.pb hxb hi hj hij
    tauto
  by_contra hb
  apply limit x F.hx
  intro i hi j hj hij
  have hu := mem_rest.mpr (show b ∈ X ∧ b ∉ active X D from ⟨F.xb,hb⟩)
  have := (G.rest_limit hu hi).trans_lt G.gap |>.ne
  have := (G.rest_limit hu hj).trans_lt G.gap |>.ne
  have := G.cover F.xp F.hx F.xb F.px F.pb hxb hi hj hij
  tauto

lemma frame : ∃ f, MarkFrame X D s t f p a x b := by
  obtain ⟨vx,vb⟩ := F.both_pins G H hn
  have hpx := ne_of_length F.px G.positive
  have hpb := ne_of_length F.pb G.positive
  have hxa : x ≠ a := by rintro rfl;exact G.gap.ne (F.px.symm.trans F.pa)
  obtain ⟨f,hf,h⟩ := dir_of_ne (G.held.general F.key.left vx F.va hpx F.key.ne hxa)
  have h : Spin f p x a := h
  have k : Spin f p a b := by
    apply (G.held.spin_or hf F.key.left F.va vb F.key.ne hpb F.face.bc).resolve_right
    intro hb
    rcases G.held.spin_or hf F.key.left vx vb hpx hpb F.neq with hu|hu
    · exact G.gap.ne (F.pb.symm.trans (G.sector_long F.key.left vx vb F.va hu hb F.px.ge
        (G.gap.le.trans_eq F.pa.symm)))
    exact G.gap.ne (F.px.symm.trans (G.sector_long F.key.left vb vx F.va hu h F.pb.ge
      (G.gap.le.trans_eq F.pa.symm)))
  exact ⟨f,G.toHighField,H,F.key,F.p_tip hn,vx,vb,F.px,F.pb,
    G.shared_far F.xp (last_rest F.hz) F.neq F.hzx F.zb F.px F.pb,F.cap_xb,hf,h,k,
    fun u hu hau => by by_contra! h;exact F.annex hu hau h.1 h.2.1 h.2.2⟩

end CenterMark

lemma MarkFrame.swap (F : MarkFrame X D s t e p a x b) :
    MarkFrame X D s t (-e) p a b x :=
  ⟨F.toHighField,F.room,F.key,F.leaf,F.vb,F.vx,F.pb,F.px,F.lowerX.trans_eq (dist_comm _ _),
    (dist_comm _ _).trans_le F.upperX,sign_neg F.sign,F.right.rev,F.left.rev,
    fun u hu h => (F.annex u hu h).imp_right Or.symm⟩
end

section
def pinFlank (X : Finset Pt) (D e : ℝ) (p x : Pt) :=
  (spine X D).filter fun y => Spin e p y x

def flankEdge (X : Finset Pt) (D e : ℝ) (p x b : Pt) :=
  pinFlank X D e p x \ shell (spine X D) b D

lemma pinFlank_sub : pinFlank X D e p x ⊆ spine X D := filter_subset _ _

namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma pa : dist p a = D := F.base_pin F.key
lemma px_b : Spin e p x b := F.held.spin F.key.left F.vx F.key.right F.vb F.left F.right

lemma left_of (hy : y ∈ active X D) (h : Spin e p y a) (hn : y ≠ x) :
    Spin e p y x := by
  apply (F.held.spin_or F.sign F.key.left hy F.vx h.ab F.left.ab hn).resolve_right
  intro k
  have hd := F.sector_long F.key.left F.vx hy F.key.right k h F.px.ge (F.gap.le.trans_eq F.pa.symm)
  exact h.bc (tipsD_unique F.leaf (active_sub hy) (active_sub F.key.right) hd F.pa)

lemma partition (hy : y ∈ spine X D) (hp : y ≠ p) (ha : y ≠ a) (hx : y ≠ x) (hb : y ≠ b) :
    y ∈ pinFlank X D e p x ∨ y ∈ pinFlank X D (-e) p b := by
  rcases F.held.spin_or F.sign F.key.left (spine_sub hy) F.key.right hp.symm F.key.ne ha with k|k
  · exact .inl (mem_filter.mpr ⟨hy,F.left_of (spine_sub hy) k hx⟩)
  exact .inr (mem_filter.mpr ⟨hy,F.swap.left_of (spine_sub hy) k.rev hb⟩)

lemma b_partner (hy : y ∈ active X D) (hby : dist b y = D) : Spin e p y x := by
  have hp : p ≠ y := by rintro rfl;exact F.gap.ne (F.pb.symm.trans ((dist_comm _ _).trans hby))
  have ha : a ≠ y := by
    rintro rfl
    have h := F.mixed (active_sub F.key.left) (active_sub F.key.right) (active_sub F.vb) F.pa F.pb
    exact (h.trans_lt (F.lt.trans F.gap)).ne ((dist_comm _ _).trans hby)
  apply F.left_of hy _ (fun h => (F.upperX.trans_lt F.gap).ne ((dist_comm _ _).trans (h ▸ hby)))
  exact spin_neg.mp (F.key.cross (F.pin_base (active_sub F.vb) (active_sub hy) hby)
    (sign_neg F.sign) F.right.rev hp ha)

lemma left_long (hy : y ∈ pinFlank X D e p x) : s ≤ dist b y := by
  have vy := spine_sub (pinFlank_sub hy)
  have py := (mem_filter.mp hy).2
  have h₁ := F.held.spin F.key.left vy F.vx F.vb py F.px_b
  have h₂ := F.held.mid_spin F.key.left vy F.vx F.vb py F.px_b
  by_contra! hn
  obtain ⟨u,hu,hbu⟩ := active_support F.vb
  rcases F.pins_paired.toMutual.incline_dir F.vb F.key.left vy F.vx h₁.rot.rot h₂.rot.rot
    ⟨u,hu,(hn.trans F.gap).trans_eq hbu.symm⟩ with k|k
  · exact hn.not_ge (((dist_comm _ _).trans F.pb).symm.trans_le k.le)
  exact k.not_ge ((F.cap_t (active_sub F.vb) (active_sub vy) hn).trans
    (F.lowerX.trans_eq (dist_comm _ _)))

lemma left_upper (hy : y ∈ pinFlank X D e p x) : dist x y ≠ D := by
  intro h
  have h₁ := spin_neg.mp (F.swap.b_partner (spine_sub (pinFlank_sub hy)) h)
  have h₂ := (mem_filter.mp hy).2
  exact h₁.skew (F.held.spin F.key.left (spine_sub (pinFlank_sub hy)) F.vx F.vb h₂ F.px_b)

lemma left_subset : shell (spine X D) b D ⊆ pinFlank X D e p x := by
  intro y hy
  exact mem_filter.mpr ⟨shell_sub hy,F.b_partner (spine_sub (shell_sub hy)) (mem_shell.mp hy).2⟩

lemma left_price (hy : y ∈ flankEdge X D e p x b) : dist b y = s ∧ dist x b < s := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have vy := spine_sub (pinFlank_sub hy)
  have hby : dist b y ≠ D := fun k => hn (mem_shell.mpr ⟨pinFlank_sub hy,k⟩)
  refine ⟨(F.cap _ (active_sub F.vb) _ (active_sub vy) hby).antisymm (F.left_long hy),?_⟩
  by_contra! h
  have py := (mem_filter.mp hy).2
  exact hby (F.sector_long F.vb F.key.left vy F.vx
    (F.held.spin F.key.left vy F.vx F.vb py F.px_b).rot.rot
    (F.held.mid_spin F.key.left vy F.vx F.vb py F.px_b).rot.rot
    (F.pb.ge.trans_eq (dist_comm _ _)) (h.trans_eq (dist_comm _ _)))

lemma last_left (hy : y ∈ flankEdge X D e p x b) (hu : u ∈ pinFlank X D e p x)
    (hn : u ≠ y) : Spin e p u y := by
  have vy := spine_sub (pinFlank_sub (sdiff_subset hy))
  have vu := spine_sub (pinFlank_sub hu)
  have py := (mem_filter.mp (sdiff_subset hy)).2
  have pu := (mem_filter.mp hu).2
  apply (F.held.spin_or F.sign F.key.left vu vy pu.ab py.ab hn).resolve_right
  intro h
  have kb := F.held.spin F.key.left vu F.vx F.vb pu F.px_b
  have hk := F.sector_long F.vb F.key.left vy vu
    (F.held.spin F.key.left vy vu F.vb h kb).rot.rot
    (F.held.mid_spin F.key.left vy vu F.vb h kb).rot.rot (F.pb.ge.trans_eq (dist_comm _ _))
    (F.left_long hu)
  exact F.gap.ne ((F.left_price hy).1.symm.trans hk)

lemma left_one : (flankEdge X D e p x b).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy u hu
  by_contra hn
  exact (F.last_left hy (sdiff_subset hu) (Ne.symm hn)).skew (F.last_left hu (sdiff_subset hy) hn)

end MarkFrame
end

section
namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma flank_before (hy : y ∈ pinFlank X D e p x) : Spin e p y a :=
  F.held.spin F.key.left (spine_sub (pinFlank_sub hy)) F.vx F.key.right
    (mem_filter.mp hy).2 F.left

lemma separated (hy : y ∈ pinFlank X D e p x) (hu : u ∈ pinFlank X D (-e) p b) :
    Spin e p y u :=
  F.held.spin F.key.left (spine_sub (pinFlank_sub hy)) F.key.right (spine_sub (pinFlank_sub hu))
    (F.flank_before hy) (spin_neg.mp (F.swap.flank_before hu))

lemma edge_partner (hy : y ∈ flankEdge X D e p x b)
    (hu : u ∈ spine X D) (hyu : dist y u = D) : dist x u = D := by
  have hy' := sdiff_subset hy
  have vy := pinFlank_sub hy'
  have hb := (F.left_price hy).1
  have hby := hb.trans_ne F.gap.ne
  have hxy := F.left_upper hy'
  have hpy : dist p y ≠ D := fun h => (F.flank_before hy').bc
    (tipsD_unique F.leaf (spine_X vy) (active_sub F.key.right) h F.pa)
  have hpu : dist p u ≠ D := by
    intro h
    have h' := tipsD_unique F.leaf (spine_X hu) (active_sub F.key.right) h F.pa
    subst u
    rcases F.annex _ (spine_X vy) ((dist_comm _ _).trans hyu) with k|k|k
    · exact (F.flank_before hy').ab k.symm
    · exact hxy k
    exact hby k
  have hbu : dist b u ≠ D := ((dist_comm _ _).trans_lt
    ((F.mixed (spine_X vy) (spine_X hu) (active_sub F.vb) hyu ((dist_comm _ _).trans hb)).trans_lt
      (F.lt.trans F.gap))).ne
  rcases F.cover (active_sub F.key.left) (active_sub F.vx) (active_sub F.vb) F.px F.pb F.lowerX
    (spine_X vy) (spine_X hu) hyu with k|k|k|k|k|k <;> tauto

lemma edge_first (hy : y ∈ flankEdge X D e p x b) :
    ∃ u ∈ pinFlank X D (-e) p b, dist y u = D ∧ dist x u = D ∧
      ∀ v ∈ pinFlank X D (-e) p b, u ≠ v → Spin e p u v := by
  have hy' := sdiff_subset hy
  have vy := spine_sub (pinFlank_sub hy')
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (shell (spine X D) y D).card by
    rw [F.spine_degree vy];omega)
  obtain ⟨hu,hyu⟩ := mem_shell.mp hu
  have hxu := F.edge_partner hy hu hyu
  have hu' := F.swap.left_subset (mem_shell.mpr ⟨hu,hxu⟩)
  refine ⟨u,hu',hyu,hxu,?_⟩
  intro v hv hn
  have hvs := pinFlank_sub hv
  have vu := spine_sub hu
  have vv := spine_sub hvs
  apply (F.held.spin_or F.sign F.key.left vu vv (F.separated hy' hu').ac
    (F.separated hy' hv).ac hn).resolve_right
  intro k
  have h₁ := F.held.mid_spin F.key.left vy F.vb vv
    (F.held.spin F.key.left vy F.key.right F.vb (F.flank_before hy') F.right)
    (spin_neg.mp (mem_filter.mp hv).2)
  have h₂ := F.held.mid_spin F.key.left vy vv vu (F.separated hy' hv) k
  have hyv := F.sector_long vy F.vb vv vu h₁ h₂ ((F.left_price hy).1.ge.trans_eq (dist_comm _ _))
    (F.gap.le.trans_eq hyu.symm)
  exact F.no_four (active_sub F.vx) (active_sub vy) (spine_X hu) (spine_X hvs)
    (mem_filter.mp hy').2.bc.symm hn hxu (F.edge_partner hy hvs hyv) hyu hyv

lemma edge_lone (hy : y ∈ flankEdge X D e p x b) :
    flankEdge X D (-e) p b x = ∅ := by
  obtain ⟨u,hu,_,hxu,hf⟩ := F.edge_first hy
  apply eq_empty_of_forall_notMem
  intro v hv
  have hn : u ≠ v := by
    rintro rfl
    exact (mem_sdiff.mp hv).2 (mem_shell.mpr ⟨pinFlank_sub hu,hxu⟩)
  exact (hf v (sdiff_subset hv) hn).skew (spin_neg.mp (F.swap.last_left hv hu hn))

end MarkFrame
end

section
namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma flank_size : (pinFlank X D e p x).card =
    (shell (spine X D) b D).card + (flankEdge X D e p x b).card := by
  have := card_sdiff_add_card_eq_card F.left_subset
  unfold flankEdge
  omega

lemma total_spine :
    (spine X D).card ≤ 4 + (pinFlank X D e p x).card + (pinFlank X D (-e) p b).card := by
  let C : Finset Pt := {p,a,x,b}
  have hs : spine X D ⊆ C ∪ pinFlank X D e p x ∪ pinFlank X D (-e) p b := by
    intro u hu
    by_cases h : u ∈ C
    · exact mem_union_left _ (mem_union_left _ h)
    simp only [C,mem_insert,mem_singleton,not_or] at h
    exact mem_union.mpr ((F.partition hu h.1 h.2.1 h.2.2.1 h.2.2.2).imp_left (mem_union_right _))
  have hk : C.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_three)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hk le_rfl)) le_rfl))

lemma count_all :
    (spine X D).card ≤ 8 + (flankEdge X D e p x b).card + (flankEdge X D (-e) p b x).card := by
  have := F.total_spine
  have := F.flank_size
  have := F.swap.flank_size
  have := F.spine_two (active_sub F.vx)
  have := F.spine_two (active_sub F.vb)
  omega

lemma edge_thin (hy : y ∈ flankEdge X D e p x b) :
    (shell (spine X D) y D).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra h
  obtain ⟨hi,hyi⟩ := mem_shell.mp hi
  obtain ⟨hj,hyj⟩ := mem_shell.mp hj
  exact F.no_four (spine_X (pinFlank_sub (sdiff_subset hy))) (active_sub F.vx)
    (spine_X hi) (spine_X hj) (mem_filter.mp (sdiff_subset hy)).2.bc h hyi hyj
    (F.edge_partner hy hi hyi) (F.edge_partner hy hj hyj)

lemma no_same (hu : u ∈ pinFlank X D e p x) (hv : v ∈ pinFlank X D e p x) :
    dist u v ≠ D := by
  intro h
  have H := F.flank_before hv
  exact H.skew (F.key.cross (F.pin_base (spine_X (pinFlank_sub hu)) (spine_X (pinFlank_sub hv)) h)
    F.sign (F.flank_before hu) H.ab H.bc.symm)

lemma split_ban (hx : x ∈ spine X D) (hy : y ∈ flankEdge X D e p x b)
    (hi : i ∈ pinFlank X D e p x) (hj : j ∈ pinFlank X D (-e) p b) (hin : i ≠ y) :
    dist i j ≠ D := by
  intro h
  obtain ⟨u,hu,hyu,hxu,hf⟩ := F.edge_first hy
  have vy := pinFlank_sub (sdiff_subset hy)
  have vi := pinFlank_sub hi
  have vj := pinFlank_sub hj
  have vu := pinFlank_sub hu
  have hiy := F.last_left hy hi hin
  have hiu := F.separated hi hu
  have hn : u ≠ j := by
    rintro rfl
    have hh : ({i,y,x} : Finset Pt) ⊆ shell (spine X D) u D := by
      rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_shell.mpr ⟨vi,(dist_comm _ _).trans h⟩,mem_shell.mpr ⟨vy,(dist_comm _ _).trans hyu⟩,
        mem_shell.mpr ⟨hx,(dist_comm _ _).trans hxu⟩⟩
    have hc := (card_le_card hh).trans (F.spine_two (spine_X vu))
    simp [hin,(mem_filter.mp hi).2.bc,(mem_filter.mp (sdiff_subset hy)).2.bc] at hc
  have h₁ := F.held.mid_spin F.key.left (spine_sub vi) (spine_sub vy) (spine_sub vj)
    hiy (F.separated (sdiff_subset hy) hj)
  have h₂ := F.held.mid_spin F.key.left (spine_sub vi) (spine_sub vu) (spine_sub vj)
    hiu (hf _ hj hn)
  exact h₂.skew ((F.pin_base (spine_X vi) (spine_X vj) h).cross
    (F.pin_base (spine_X vy) (spine_X vu) hyu) F.sign h₁ hiu.bc hn.symm)

end MarkFrame
end

section
namespace MarkFrame
variable (F : MarkFrame X D s t e p a x b)
include F

lemma edge_cover (hx : x ∈ spine X D) (hy : y ∈ flankEdge X D e p x b) :
    VertexCoverD (spine X D) D ({a,x,b,y} ∩ spine X D) := by
  intro i j hi hj hij
  simp only [mem_inter,hi,hj,and_true,mem_insert,mem_singleton]
  by_contra! h
  obtain ⟨⟨ia,ix,ib,iy⟩,⟨ja,jx,jb,jy⟩⟩ := h
  have ip : i ≠ p := by
    rintro rfl
    exact ja (tipsD_unique F.leaf (spine_X hj) (active_sub F.key.right) hij F.pa)
  have jp : j ≠ p := by
    rintro rfl
    exact ia (tipsD_unique F.leaf (spine_X hi) (active_sub F.key.right) ((dist_comm _ _).trans hij) F.pa)
  rcases F.partition hi ip ia ix ib with h|h <;> rcases F.partition hj jp ja jx jb with k|k
  · exact F.no_same h k hij
  · exact F.split_ban hx hy h k iy hij
  · exact F.split_ban hx hy k h jy ((dist_comm _ _).trans hij)
  exact F.swap.no_same h k hij

lemma edge_seven (hy : y ∈ flankEdge X D e p x b) :
    (hubs X D).card + components X D ≤ 7 := by
  by_cases hx : x ∈ spine X D
  case neg =>
    have he := F.spine_degree F.vx
    rw [if_neg (fun h => hx (F.hubs_spine h))] at he
    have hk := F.swap.flank_size
    rw [F.edge_lone hy,card_empty] at hk
    have := F.flank_size
    have := F.left_one
    have := F.spine_two (active_sub F.vb)
    have := F.total_spine
    have := F.spine_size
    have := F.positive_components
    omega
  let A := ({a,x,b,y} : Finset Pt) ∩ spine X D
  have ha : A ⊆ spine X D := inter_subset_right
  have hc : A.card ≤ 4 := (card_le_card (show A ⊆ {a,x,b,y} from inter_subset_left)).trans
    ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_three))
  have h₁ := (F.edge_cover hx hy).edge_count F.pos ha
  rw [F.spine_edges] at h₁
  have hya : y ∈ A := mem_inter.mpr ⟨by simp,pinFlank_sub (sdiff_subset hy)⟩
  have h₂ : betweenCount (A.erase y) (spine X D) D ≤ (A.erase y).card*2 :=
    bound_between (fun _ hu => F.spine_two (spine_X (ha (mem_of_mem_erase hu))))
  have h₃ : betweenCount (A.erase y) (spine X D) D + (shell (spine X D) y D).card =
      betweenCount A (spine X D) D := sum_erase_add _ _ hya
  have := card_erase_add_one hya
  have := F.edge_thin hy
  change (hubs X D).card + components X D + distMult A D = betweenCount A (spine X D) D at h₁
  omega

lemma seven : (hubs X D).card + components X D ≤ 7 := by
  by_cases h : (flankEdge X D e p x b).Nonempty
  · obtain ⟨_,hy⟩ := h;exact F.edge_seven hy
  by_cases k : (flankEdge X D (-e) p b x).Nonempty
  · obtain ⟨_,hy⟩ := k;exact F.swap.edge_seven hy
  have hh := F.count_all
  rw [not_nonempty_iff_eq_empty.mp h,not_nonempty_iff_eq_empty.mp k,card_empty,F.spine_size] at hh
  have := F.positive_components
  omega

end MarkFrame
end

section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma tilt_notch (J : Jump (outer X D s) e a p b q) (h : dist b p = s)
    (hc : 0 < cutSum X D s t e a p) : a ∈ active X D ∧ b ∈ tipsD X D := by
  obtain ⟨z,F,hz⟩ := cutSum_pos hc
  obtain ⟨_,H⟩ := (F.center_or J).resolve_left (fun k => k.1.ne h)
  exact ⟨H.va,H.p_tip hz⟩

lemma tilt_cut (J : Jump (outer X D s) e a p b q) (h : dist b p = s) :
    cutSum X D s t e a p ≤ 1 := by
  have H := (cutSum_le X D s t e a p).trans (bandSum_limit J)
  rw [flagN_off (not_lt.mpr (G.lt.le.trans_eq h.symm)),add_zero] at H
  exact H.trans (flagN_le _)

lemma tilt_non (J : Jump (outer X D s) e a p b q) (h : dist b p ≠ s)
    (hs : HasSlot X D s a p) : cutSum X D s t e a p = 0 := by
  by_contra! hn
  obtain ⟨_,F,_⟩ := cutSum_pos (Nat.pos_of_ne_zero hn)
  exact ((F.center_or J).resolve_right (fun ⟨_,H⟩ => h H.pb)).2 hs

lemma tilt_single (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s) :
    slotCost X D s t e a p ≤ 2 +
      flagN (dist a q < t ∧ ¬HasSlot X D s a p) := by
  have H := (G.paid_slot J h).1
  have hh := G.tilt_cut J h
  by_cases hs : HasSlot X D s a p
  · rw [flagN_of hs,G.tilt_non J.rev (by rwa [dist_comm]) (slot_flip.mpr hs)] at H
    omega
  rw [flagN_off hs] at H
  have hc := (cutSum_le X D s t (-e) p a).trans (bandSum_limit J.rev)
  rw [dist_comm q a] at hc
  have h₁ := flagN_le (p ∈ active X D)
  have h₂ := flagN_mono (P:=dist a q < t) (fun hk => And.intro hk hs)
  omega

lemma tilt_both (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    slotCost X D s t e a p ≤ cutSum X D s t e a p + cutSum X D s t (-e) p a := by
  obtain ⟨_,_,E⟩ := G.paid_slot J h
  suffices ¬ 0 < (∑ z ∈ lastLayer X D s, openWeight X D s t e a p z) by omega
  intro hm
  obtain ⟨z,⟨hz,Z,ht⟩,_⟩ := (openSum_cases X D s t e a p).resolve_left hm.ne'
  obtain ⟨w,hw,hzw⟩ := tDegree_pos.mp ht
  have F : SlotInner X D s t e z a p b q := ⟨G.toHighRay,hz,Z,J⟩
  exact G.main.not_ge (F.squeeze h ((dist_comm _ _).trans k) hw hzw)

lemma tilt_pay (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    2*(cutSum X D s t e a p + cutSum X D s t e b q + endCost X D s t a b) ≤
      3*(flagN (a ∈ active X D)+flagN (b ∈ active X D)) := by
  have h₁ := G.tilt_cut J h
  have h₂ := G.tilt_cut J.swap k
  have h₃ := endCost_cap X D s t a b
  by_cases hn : a ∈ active X D ∧ b ∈ active X D
  · rw [flagN_of hn.1,flagN_of hn.2]
    by_cases hc : 0 < cutSum X D s t e a p ∧ 0 < cutSum X D s t e b q
    · have hb := (G.tilt_notch J h hc.1).2
      have ha := (G.tilt_notch J.swap k hc.2).2
      have no {i j : Pt} (hi : i ∈ tipsD X D) : wayCost X D s t i j = 0 := by
        by_contra! hw
        obtain ⟨_,_,_,_,L,_,_⟩ := clash_witness (pos_way (Nat.pos_of_ne_zero hw))
        exact (mem_sdiff.mp hi).2 L.hub
      rw [endCost,no ha,no hb]
      omega
    omega
  have h₄ : ¬ 0 < cutSum X D s t e a p := fun r => by
    obtain ⟨u,v⟩ := G.tilt_notch J h r
    exact hn ⟨u,tipsD_sub v⟩
  have h₅ : ¬ 0 < cutSum X D s t e b q := fun r => by
    obtain ⟨u,v⟩ := G.tilt_notch J.swap k r
    exact hn ⟨tipsD_sub v,u⟩
  have h₆ : ¬ 0 < endCost X D s t a b := fun r => hn (endCost_pins r)
  omega

end Tilted
end

section
def TiltPaid (X : Finset Pt) (D s t e : ℝ) (a p b q : Pt) : Prop :=
  2*(slotCost X D s t e a p + slotCost X D s t e b q +
    endCost X D s t a b + endCost X D s t p q) ≤
  3*(flagN (a ∈ active X D) + flagN (p ∈ active X D) + flagN (b ∈ active X D) + flagN (q ∈ active X D)) +
    4*flagN (dist b p < t) + 4*flagN (dist a q < t)

lemma TiltPaid.swap (H : TiltPaid X D s t e a p b q) : TiltPaid X D s t e b q a p := by
  unfold TiltPaid at *
  rw [endCost_swap X D s t b,endCost_swap X D s t q]
  omega

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma tilt_one
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s)
    (hc : 0 < endCost X D s t a b + endCost X D s t p q) :
    TiltPaid X D s t e a p b q := by
  obtain ⟨ha,hb,hp,hq⟩ := G.single_pins J k hc
  have h₁ := G.tilt_single J h k
  have h₂ := G.tilt_single J.rev.swap ((dist_comm _ _).trans h) (by rwa [dist_comm])
  rw [slotCost_rev,dist_comm q a,slot_flip] at h₂
  unfold TiltPaid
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

lemma tilt_paid
    (J : Jump (outer X D s) e a p b q) : TiltPaid X D s t e a p b q := by
  rcases eq_or_ne (endCost X D s t a b + endCost X D s t p q) 0 with hh|hh
  · have h₁ := slotCost_le (t:=t) J
    have h₂ := slotCost_le (t:=t) J.swap
    rw [dist_comm q a] at h₁
    rw [dist_comm p b] at h₂
    unfold TiltPaid
    omega
  have hc := Nat.pos_of_ne_zero hh
  by_cases h : dist b p = s
  · by_cases k : dist a q = s
    · have h₁ := G.tilt_both J h k
      have h₂ := G.tilt_both J.swap k h
      have h₃ := G.tilt_pay J h k
      have h₄ := G.tilt_pay J.rev ((dist_comm _ _).trans k) ((dist_comm _ _).trans h)
      unfold TiltPaid
      omega
    exact G.tilt_one J h k hc
  have k : dist a q = s := by
    rcases cost_split hc with L|L
    · rcases G.with_end J L with R|R|R
      · exact R.1
      · exact R.1
      exact (h R.1).elim
    have h' : dist p b ≠ s := by rwa [dist_comm]
    exact (dist_comm _ _).trans (G.one_side J.rev h' L).1
  rw [endCost_swap X D s t a b,endCost_swap X D s t p q] at hc
  exact (G.tilt_one J.swap k h hc).swap

end Tilted
end

section
namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma tilt_gaps (he : e^2=1) :
    2*((∑ z ∈ lastLayer X D s, cleanTotal X D s t e z) +
      ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*components X D+2*(shortJumps (outer X D s) e t).card) +
      4*components X D := by
  let f := fun m : Pt × Pt => slotCost X D s t e m.1 m.2
  let g := jumpBase X D s t e
  let d := fun m : Pt × Pt => flagN (m.1 ∈ active X D) + flagN (m.2 ∈ active X D)
  let m' := mates (outer X D s) e
  have h : ∀ m ∈ allJumps X D s e, 2*(f m + f (m' m) + payEnds X D s t e m) ≤
      2*(g m + g (m' m)) + (d m + d (m' m)) := by
    rintro ⟨a,p⟩ hm
    obtain ⟨_,_,b,q,J⟩ := mem_jumps.mp hm
    have F : Jump (outer X D s) e a p b q := J
    have H := G.tilt_paid F
    have h' := facing_eq F.end_right
    simp only [f,g,m',jumpBase,payEnds,d,mates_eq F,
      facing_eq F.start,facing_eq F.finish,h']
    unfold TiltPaid at H
    omega
  have hk := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,G.end_total he] at hk
  unfold m' at hk
  rw [sum_mates _ _ _ _ f,sum_mates _ _ _ _ g,sum_mates _ _ _ _ d] at hk
  have hd : (∑ m ∈ allJumps X D s e, d m) = 4*components X D := by
    unfold d
    rw [sum_add_distrib,(G.jump_sides he).1,(G.jump_sides he).2]
    omega
  have hf : (∑ m ∈ allJumps X D s e, f m) = ∑ z ∈ lastLayer X D s, cleanTotal X D s t e z :=
    Top.sum_slots _ _ _ _ _
  have hg : (∑ m ∈ allJumps X D s e, g m) ≤ 4*components X D+2*(shortJumps (outer X D s) e t).card :=
    G.jumpBase_sum he t
  omega

set_option maxHeartbeats 600000 in
lemma tilt_raw (he : e^2=1) :
    2*(2*(distMult X s + distMult X t) + 4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + layerRemainder X D s t e +
        ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
        2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) +
      4*components X D := by
  have k := sum_le_sum (fun _ hz => G.local_price he hz)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.tilt_gaps he
  have hp := G.price_total
  unfold layerRemainder
  omega

set_option maxHeartbeats 600000 in
lemma tilt_weak (he : e^2=1) :
    2*(4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        layerRemainder X D s t e + hubRemainder X D s t) ≤
      4*(claims X D s t).card + 4*components X D := by
  have := G.tilt_raw he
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

lemma price :
    2 + 2*(zeroT X X D s t).card + (oneT X X D s t).card +
      lostMiddle X D s t ≤ (claims X D s t).card + components X D := by
  have := G.tilt_weak (show (1:ℝ)^2=1 by norm_num)
  omega

lemma three (hm : (hubs X D).card + components X D ≤ 7) :
    2*(zeroT X X D s t).card + (oneT X X D s t).card ≤ 3 := by
  have hp := G.price
  have := G.few_components
  have := G.hub_edges
  have := G.positive_components
  have := G.loss_limit
  have := card_le_card (clashes_sub (X:=X) (A:=X) (D:=D) (s:=s) (t:=t))
  have := G.terminal_count
  rcases (claims X D s t).eq_empty_or_nonempty with h|h
  · rw [h,card_empty] at hp
    omega
  have := G.claim_small h
  omega

end Tilted
end
end

end
end Erdos132.First
