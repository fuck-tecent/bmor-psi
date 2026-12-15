import Mathlib
import Conjectures.Erdos.P132.Finite18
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
lemma acute_pair (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hk : 0 < inner ℝ u v) (hx : ‖x‖ = 1)
    (h₁ : inner ℝ u v ≤ inner ℝ u x) (h₂ : inner ℝ u v ≤ inner ℝ v x) :
    ‖u+v‖^2/2 ≤ inner ℝ (u+v) x := by
  have h := plane_gram u v x
  rw [hu,hv,hx] at h
  have h' := gram_floor (lt_trans (by norm_num : -(1/2:ℝ) < 0) hk) h₁ h₂ (by linarith only [h])
  have k := norm_add_sq_real u v
  rw [hu,hv] at k
  rw [inner_add_left]
  linarith only [h',k]

lemma acute_pole (N : Finset Pt) (hh : ∀ x ∈ N, ‖x‖ = 1)
    (hp : ∀ x ∈ N, ∀ y ∈ N, 0 < inner ℝ x y) :
    ∃ g : Pt, 2 < ‖g‖^2 ∧ ∀ x ∈ N, ‖g‖^2/2 ≤ inner ℝ g x := by
  by_cases h : N.Nonempty
  · obtain ⟨⟨u,v⟩,hm,k⟩ := exists_min_image (N ×ˢ N) (fun o => inner ℝ o.1 o.2)
      (h.product h)
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    have hf (x) (hx : x ∈ N) : ‖u+v‖^2/2 ≤ inner ℝ (u+v) x :=
      acute_pair (hh u hu) (hh v hv) (hp u hu v hv) (hh x hx)
        (k (u,x) (mem_product.mpr ⟨hu,hx⟩)) (k (v,x) (mem_product.mpr ⟨hv,hx⟩))
    refine ⟨u+v,?_,hf⟩
    rw [norm_add_sq_real,hh u hu,hh v hv]
    linarith only [hp u hu v hv]
  obtain ⟨g,hg⟩ := exists_ne (0:Pt)
  refine ⟨(2*‖g‖⁻¹:ℝ) • g,?_,fun x hx => (h ⟨x,hx⟩).elim⟩
  have k := norm_pos_iff.mpr hg
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_assoc,inv_mul_cancel₀ k.ne']
  norm_num

lemma acute_tilt (hl : 0 < l) (hx : ‖x‖ = 1) (hy : ‖y‖ = l) (hg : 2 < ‖u‖^2)
    (ha : ‖u‖^2/2 ≤ inner ℝ u x) (hb : 0.78*l ≤ inner ℝ y x) : 0 < inner ℝ u y := by
  by_contra! h
  have H := inner_am (a:=1) (b:=2*l) zero_le_one (by positivity) (l • u + (1.5:ℝ) • y) x
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hl,abs_of_pos (show (0:ℝ)<1.5 by norm_num),hx,hy,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right] at H
  linarith only [H,mul_le_mul_of_nonneg_left h hl.le,mul_le_mul_of_nonneg_left ha (sq_nonneg l),
    mul_le_mul_of_nonneg_left hb hl.le,mul_lt_mul_of_pos_left hg (sq_pos_of_pos hl),sq_pos_of_pos hl]

lemma out_acute (hr : 0 < r) (hp : r ≤ dist x p) (hq : r ≤ dist x q)
    (hd : dist p q ≤ 1.4*r) : 0 < inner ℝ (outVector x p) (outVector x q) := by
  have hp' := hr.trans_le hp
  have hq' := hr.trans_le hq
  have h := norm_sub_sq_real (x-p) (x-q)
  rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm q p,← dist_eq_norm x p,← dist_eq_norm x q] at h
  rw [outVector,outVector,real_inner_smul_left,real_inner_smul_right]
  apply mul_pos (by positivity)
  apply mul_pos (by positivity)
  linarith only [h,sq_cap hd,(sq_le_sq₀ hr.le hp'.le).mpr hp,(sq_le_sq₀ hr.le hq'.le).mpr hq,
    sq_pos_of_pos hr]
end

section
lemma SupportLeg.out_tilt (F : SupportLeg X D s t l x w p) :
    0.78*l ≤ inner ℝ (w-x) (outVector x p) := by
  apply le_of_mul_le_mul_left _ F.len
  rw [← real_inner_smul_right,out_scale F.len,← neg_sub p x,inner_neg_right,← along]
  linarith only [F.tilt,mul_le_mul_of_nonneg_left F.upper F.M.pos.le]

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma at_most_three (hx : x ∈ unused X D s) : (shell (rim X D s) x l).card ≤ 3 := by
  let S := X.filter (fun p => s-l ≤ dist x p)
  have hs : 0 < s-l := by linarith only [G.length.1,G.pos]
  obtain ⟨u,hu,h⟩ := acute_pole (S.image (outVector x)) (by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact out_norm (hs.trans_le (mem_filter.mp hp).2)) (by
    intro y hy z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hxp⟩ := mem_filter.mp hp
    obtain ⟨hq,hxq⟩ := mem_filter.mp hq
    exact out_acute hs hxp hxq (by linarith only [G.length.1,G.pos,G.bound _ hp _ hq]))
  apply G.M.half (shell_mono rim_subset) (p:=u+x)
  · intro he
    have hn : u = 0 := by rw [← add_left_inj x,zero_add];exact he.symm
    norm_num [hn] at hu
  intro w hw
  obtain ⟨p,F⟩ := G.leg hx hw
  rw [along,add_sub_cancel_right]
  exact acute_tilt G.M.pos (out_norm F.len) (by rw [← dist_eq_norm,dist_comm,F.xw]) hu
    (h _ (mem_image_of_mem _ (mem_filter.mpr ⟨F.hp,F.lower⟩))) F.out_tilt

lemma cross_three (ha : A ⊆ unused X D s) :
    betweenCount A (rim X D s) l ≤ A.card*3 :=
  bound_between (fun _ hx => G.at_most_three (ha hx))

lemma at_least_three : 3 ≤ (unused X D s).card := by
  have := G.four_more
  have := G.cross_three (Subset.refl _)
  have h := mult_all (W:=unused X D s) l
  by_contra! k
  have h₂ : (unused X D s).card.choose 2 ≤ 1 :=
    (Nat.choose_le_choose 2 (Nat.le_of_lt_succ k)).trans (by decide)
  omega

lemma tight (hm : (hubs X D).card + components X D ≤ 7)
    (h : √3*s*l ≤ s^2-t^2+l^2) : √3*s*l = s^2-t^2+l^2 := by
  apply h.eq_or_lt.resolve_right
  intro k
  have := G.three hm
  have := G.strict_cost k
  have h₁ := G.strict_count k
  have h₂ := G.cross_three (zero_sub (C:=X) (t:=t))
  have h₃ := G.four_more
  have := G.at_least_three
  have h₄ : (unused X D s).card = 3 := by omega
  have h₅ := mult_all (W:=unused X D s) l
  rw [h₄] at h₅
  norm_num [Nat.choose] at h₅
  rw [between_sum _ _ (zeroT X X D s t) _ zero_sub] at h₃
  unfold touchedU at h₁
  omega

end Tilted
end

section
lemma Top.all_multi (T : Top X D s) (he : e^2=1) :
    2*distMult X s + 2*(unused X D s).card + 2*extrasD X D + 2*missVV X D s e +
      2*missVR X D s e + (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*isolatedD X D + 2*(rim X D s \ simpleRim X D s).card := by
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => T.rest_two (rim_sub (single_sub hz)))
  have h₀ : cornersY X D s ⊆ rim X D s \ simpleRim X D s := by
    intro z hz
    obtain ⟨hz,hw⟩ := mem_heavy.mp hz
    refine mem_sdiff.mpr ⟨single_sub hz,fun hn => ?_⟩
    have := hw.trans ((card_le_card (shell_mono active_sub)).trans (mem_filter.mp hn).2)
    omega
  have := card_le_card h₀
  have := T.split_outer
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  have := T.vv_limit he
  have := T.hub_edges
  have := T.hub_bound
  unfold missVR missVV extrasD
  omega

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma five_more (he : e^2=1) (ha : (openSteps X D s e).Nonempty) :
    2*(unused X D s).card + 5 + isolatedD X D ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l := by
  have := G.all_multi he
  have := G.needed
  have := card_pos.mpr ha
  have := G.many
  have := card_le_card (show nearHubs X D l ⊆ hubs X D from linked_sub)
  omega

lemma edge_budget :
    (unused X D s).card ≤ 5 ∧ 2*(zeroT X X D s t).card + (oneT X X D s t).card ≤ 3 ∧
    2*(unused X D s).card + 5 + isolatedD X D ≤
      distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l ∧
    √3*s*l = s^2-t^2+l^2 := by
  obtain ⟨e,z,a,b,p,x,F,hz⟩ := G.must_mark G.room
  obtain ⟨f,N⟩ := F.frame G.toWeakField G.room hz
  obtain ⟨i,j,J⟩ := F.jump
  have hs := G.three N.seven
  refine ⟨?_,hs,G.five_more J.edge.sign ⟨_,J.mem F.va N.vb⟩,
    G.tight N.seven (F.projection G.toHighSmall)⟩
  have hh := G.room.size G.toTop
  have := G.few_components
  have := G.positive_components
  have := G.isolated_lt (card_pos.mp (by omega))
  have := G.few
  have := card_le_card (fixed_sub (X:=X) (D:=D) (s:=s))
  have := N.seven
  omega

end Tilted
end

section
lemma equi_max (ht : 0 < t) (hxp : dist x p = t) (hxq : dist x q = t)
    (hpq : dist p q = t) (hyp : dist y p ≤ t) (hyq : dist y q ≤ t) :
    0.865*dist x y*t ≤ along x y p ∨ 0.865*dist x y*t ≤ along x y q := by
  have hp := along_eq x y p
  have hq := along_eq x y q
  have hu := along_eq x p q
  rw [hxp] at hp
  rw [hxq] at hq
  rw [hxp,hxq,hpq] at hu
  have hk : along x p q = t^2/2 := by linarith only [hu]
  have hm := plane_gram (y-x) (p-x) (q-x)
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm y x,dist_comm p x,dist_comm q x,
    hxp,hxq,← along,← along,← along,hk] at hm
  have he : 4*(along x y p^2 + along x y q^2 - along x y p * along x y q) =
      3*(dist x y*t)^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos ht).ne'
    linarith only [hm]
  have ha : 0 ≤ along x y p := by linarith only [hp,sq_cap hyp,sq_nonneg (dist x y)]
  have hb : 0 ≤ along x y q := by linarith only [hq,sq_cap hyq,sq_nonneg (dist x y)]
  rcases le_total (along x y p) (along x y q) with h|h
  · right
    apply (sq_le_sq₀ (by positivity) hb).mp
    linarith only [he,mul_le_mul_of_nonneg_left h ha,sq_nonneg (dist x y*t)]
  left
  apply (sq_le_sq₀ (by positivity) ha).mp
  linarith only [he,mul_le_mul_of_nonneg_left h hb,sq_nonneg (dist x y*t)]

def richLegs (X : Finset Pt) (D s t l : ℝ) :=
  linked (innerCorners X X D s t) (rim X D s) l

lemma rich_sub : richLegs X D s t l ⊆ innerCorners X X D s t := linked_sub

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma rich_triangle (hx : x ∈ richLegs X D s t l) :
    ∃ p ∈ X, ∃ q ∈ X, dist x p = t ∧ dist x q = t ∧ dist p q = t := by
  obtain ⟨hx,w,hw,hxw⟩ := mem_linked.mp hx
  obtain ⟨hx,hh⟩ := mem_heavy.mp hx
  obtain ⟨p,F⟩ := G.leg hx (mem_shell.mpr ⟨hw,hxw⟩)
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hh
  obtain ⟨ha,hxa⟩ := mem_shell.mp ha
  obtain ⟨hb,hxb⟩ := mem_shell.mp hb
  have h := G.edge_budget.2.2.2.le
  rcases G.available (rim_sub hw) (unused_sub hx) ha hb hn hxa hxb with k|k
  · obtain ⟨_,hu,hv,_⟩ := F.forward ha hxa k h
    exact ⟨p,F.hp,a,ha,hu,hxa,hv⟩
  obtain ⟨_,hu,hv,_⟩ := F.forward hb hxb k h
  exact ⟨p,F.hp,b,hb,hu,hxb,hv⟩

lemma rich_forward (hx : x ∈ richLegs X D s t l) (hy : y ∈ unused X D s) :
    ∃ p ∈ X, 0.865*dist x y*t ≤ along x y p := by
  obtain ⟨p,hp,q,hq,hxp,hxq,hpq⟩ := G.rich_triangle hx
  rcases equi_max G.tpos hxp hxq hpq (G.unused_le hy hp) (G.unused_le hy hq) with h|h
  · exact ⟨p,hp,h⟩
  exact ⟨q,hq,h⟩

lemma rich_far (hx : x ∈ richLegs X D s t l) (hy : y ∈ richLegs X D s t l)
    (hn : x ≠ y) : 2*l < dist x y := by
  by_contra! h
  obtain ⟨p,hp,h₁⟩ := G.rich_forward hx (heavy_sub (rich_sub hy))
  obtain ⟨q,hq,h₂⟩ := G.rich_forward hy (heavy_sub (rich_sub hx))
  rw [dist_comm y x,along_rev] at h₂
  have ha := dist_pos.mpr hn
  have h₃ : dist x y*dist p q < along x y p - along x y q := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (G.bound _ hp _ hq) ha.le,
      mul_lt_mul_of_pos_left G.wide_t ha,mul_lt_mul_of_pos_left G.length.2 ha,
      mul_le_mul_of_nonneg_left h ha.le,mul_pos ha G.pos]
  have hl := mul_nonneg ha.le (dist_nonneg (x:=p) (y:=q))
  linarith only [coords_dist x y p q,(sq_lt_sq₀ hl (hl.trans h₃.le)).mpr h₃,
    sq_nonneg (turn x y p-turn x y q)]

end Tilted
end

section
lemma touched_inner : touchedU X D s t \ oneT X X D s t = innerCorners X X D s t := by
  ext x
  simp only [touchedU,zeroT,oneT,mem_sdiff,mem_filter,innerCorners,mem_heavy]
  by_cases h : x ∈ unused X D s <;> simp only [h,true_and,false_and,not_false_eq_true]
  omega

lemma rich_touched : richLegs X D s t l ⊆ touchedU X D s t :=
  rich_sub.trans (by rw [← touched_inner];exact sdiff_subset)

lemma rich_boundary : richLegs X D s t l ⊆ boundaryPts X X D s t :=
  rich_sub.trans subset_union_right

lemma rich_size :
    (richLegs X D s t l).card + (oneT X X D s t).card ≤ (touchedU X D s t).card := by
  have h := card_le_card (rich_sub (X:=X) (D:=D) (s:=s) (t:=t) (l:=l))
  rw [← touched_inner] at h
  have := card_sdiff_add_card_eq_card (touched_single (X:=X) (D:=D) (s:=s) (t:=t))
  omega

namespace Tilted
variable (G : Tilted X D s t l)
include G

lemma to_rich (A : Finset Pt) :
    betweenCount A (richLegs X D s t l) l ≤ A.card := by
  rw [← Nat.mul_one A.card]
  apply bound_between
  intro x _
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  by_contra hn
  linarith only [G.rich_far hy hz hn,hxy,hxz,dist_triangle y x z,dist_comm y x]

lemma from_rich :
    betweenCount (richLegs X D s t l) (rim X D s) l +
    betweenCount (richLegs X D s t l) (innerCorners X X D s t) l ≤
    (richLegs X D s t l).card * 2 := by
  have he : Disjoint (rim X D s) (innerCorners X X D s t) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (innerCorners_sub hb)).2 ha
  have h : betweenCount (richLegs X D s t l) (boundaryPts X X D s t) l ≤
      (richLegs X D s t l).card*2 := bound_between (fun _ hx => G.boundary_two (rich_boundary hx))
  unfold betweenCount boundaryPts shell at *
  rw [← sum_add_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ => ?_)) h
  rw [filter_union,card_union_of_disjoint (he.mono (filter_subset _ _) (filter_subset _ _))]

lemma from_single :
    betweenCount (oneT X X D s t) (rim X D s) l ≤ (oneT X X D s t).card*2 := by
  apply bound_between
  intro x hx
  obtain ⟨p,hp,hxp⟩ := touched_contact (touched_single hx)
  apply circles_bound (ne_of_length hxp G.tpos) (r:=l) (s:=s)
  · exact fun _ hw => (mem_shell.mp hw).2
  intro w hw
  obtain ⟨q,F⟩ := G.leg (one_sub hx) hw
  rw [dist_comm]
  apply G.next F.wx hp (G.rest_limit (rim_sub F.hw) hp)
  by_contra! k
  obtain ⟨_,h₁,h₂,_⟩ := F.forward hp hxp k G.edge_budget.2.2.2.le
  have h₃ := card_le_one.mp (mem_filter.mp hx).2.le
    q (mem_shell.mpr ⟨F.hp,h₁⟩) p (mem_shell.mpr ⟨hp,hxp⟩)
  exact (ne_of_length h₂ G.tpos) h₃

lemma touched_price :
    2*(distMult (touchedU X D s t) l + betweenCount (touchedU X D s t) (rim X D s) l) ≤
      2*(touchedU X D s t).card + 5*(oneT X X D s t).card + 2*(richLegs X D s t l).card := by
  have h := between_sum (touchedU X D s t) (touchedU X D s t) _ l (rich_touched (l:=l))
  rw [between_self _ G.M.pos,between_comm (richLegs _ _ _ _ _),
    between_sum _ _ _ _ touched_single,touched_inner,between_comm (innerCorners _ _ _ _ _)] at h
  have h₁ := between_sum (touchedU X D s t) (rim X D s) _ l touched_single
  rw [touched_inner,between_restrict (innerCorners _ _ _ _ _)] at h₁
  have h₂ : betweenCount (touchedU X D s t \ richLegs X D s t l) (touchedU X D s t) l ≤
      (touchedU X D s t \ richLegs X D s t l).card*2 :=
    bound_between (fun _ hx => G.touched_two (sdiff_subset hx))
  have := card_sdiff_add_card_eq_card (rich_touched (X:=X) (D:=D) (s:=s) (t:=t) (l:=l))
  have := G.from_single
  have := G.from_rich
  have := G.to_rich (oneT X X D s t)
  unfold richLegs at *
  omega

end Tilted
end

section
lemma Tilted.impossible (G : Tilted X D s t l) : False := by
  obtain ⟨_,hs,h,_⟩ := G.edge_budget
  have h₁ := G.touched_price
  have h₂ := rich_size (X:=X) (D:=D) (s:=s) (t:=t) (l:=l)
  have h₃ := G.cross_three (zero_sub (C:=X) (t:=t))
  have h₄ := card_sdiff_add_card_eq_card (rich_touched (X:=X) (D:=D) (s:=s) (t:=t) (l:=l))
  have h₅ := card_sdiff_add_card_eq_card (zero_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t))
  have h₆ : (zeroT X X D s t).card ≤ 1 := by omega
  have h₇ := mult_all (W:=zeroT X X D s t) l
  rw [Nat.choose_eq_zero_of_lt (by omega : (zeroT X X D s t).card < 2)] at h₇
  have ha : betweenCount (touchedU X D s t \ richLegs X D s t l) (zeroT X X D s t) l ≤
      (touchedU X D s t \ richLegs X D s t l).card * 1 :=
    bound_between fun _ _ => (card_le_card shell_sub).trans h₆
  have hb := G.to_rich (zeroT X X D s t)
  rw [between_comm] at hb
  rw [split_mult (zero_sub (C:=X) (t:=t)) G.M.pos,
    between_sum _ _ (zeroT X X D s t) _ zero_sub,between_comm (zeroT X X D s t),
    ← show touchedU X D s t = unused X D s \ zeroT X X D s t from rfl] at h
  rcases eq_or_ne (zeroT X X D s t).card 0 with he|he
  · have hk : betweenCount (touchedU X D s t) (zeroT X X D s t) l ≤
        (touchedU X D s t).card * 0 :=
      bound_between fun _ _ => (card_le_card shell_sub).trans he.le
    unfold touchedU at *
    omega
  rw [between_sum _ _ _ _ (rich_touched (l:=l))] at h
  unfold touchedU at *
  omega

theorem HighThird.small_spine (G : HighThird X D s t) : ¬LargeSpine X D := by
  intro H
  obtain ⟨l,M⟩ := G.minimal
  exact (G.tilted H M).impossible

theorem HighThird.three_cover (G : HighThird X D s t) :
    ∃ A ⊆ spine X D, A.card ≤ 3 ∧ VertexCoverD (spine X D) D A := by
  have h := G.small_spine
  unfold LargeSpine at h
  push Not at h
  obtain ⟨A,ha,h⟩ := h
  refine ⟨A ∩ spine X D,inter_subset_right,(card_le_card inter_subset_left).trans ha,?_⟩
  intro x y hx hy hxy
  simp only [mem_inter,hx,hy,and_true]
  exact or_iff_not_imp_left.mpr (h x hx y hy hxy)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma Top.leaf_neighbor (G : Top X D s) (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) : b ∈ spine X D := by
  have h : 0 < (shell (spine X D) a D).card := by rw [G.spine_degree (tipsD_sub ha)]; omega
  obtain ⟨c,hc⟩ := card_pos.mp h
  obtain ⟨hc,hac⟩ := mem_shell.mp hc
  rwa [tipsD_unique ha hb (spine_X hc) hab hac]

lemma Top.cover_tips (G : Top X D s) (H : VertexCoverD (spine X D) D A) :
    isolatedD X D ≤ (A ∩ tipsD X D).card := by
  have K : VertexCoverD (tipsD X D) D (A ∩ tipsD X D) := by
    intro a b ha hb hab
    rcases H (G.leaf_neighbor hb (active_sub (tipsD_sub ha)) ((dist_comm _ _).trans hab))
        (G.leaf_neighbor ha (active_sub (tipsD_sub hb)) hab) hab with h|h
    · exact Or.inl (mem_inter.mpr ⟨h,ha⟩)
    exact Or.inr (mem_inter.mpr ⟨h,hb⟩)
  have k := K.edge_count G.pos inter_subset_right
  have h : betweenCount (A ∩ tipsD X D) (tipsD X D) D ≤
      ∑ _a ∈ A ∩ tipsD X D, 1 := by
    apply sum_le_sum
    intro a ha
    exact (card_le_card (shell_mono (tipsD_sub.trans active_sub))).trans_eq
      (tipsD_one (mem_inter.mp ha).2)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  unfold isolatedD
  omega

lemma HighThird.six_edges (G : HighThird X D s t) :
    (hubs X D).card + components X D + isolatedD X D ≤ 6 := by
  obtain ⟨A,ha,hc,H⟩ := G.three_cover
  have k := H.edge_count G.pos ha
  rw [G.spine_edges] at k
  have h : betweenCount A (spine X D) D + (∑ a ∈ A, if a ∈ A ∩ tipsD X D then 1 else 0) =
      ∑ _a ∈ A, 2 := by
    unfold betweenCount
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a hx
    have hh := spine_sub (ha hx)
    rw [G.spine_degree hh]
    by_cases hu : a ∈ hubs X D <;> simp [hx,tipsD,hh,hu]
  rw [sum_flag inter_subset_left] at h
  simp only [sum_const,smul_eq_mul] at h
  have := G.cover_tips H
  omega

lemma HighThird.five_unused (G : HighThird X D s t) :
    (unused X D s).card + extrasD X D ≤ 5 := by
  have := G.six_edges
  have := G.unused_rough
  have := G.hub_edges
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
structure Pocket (X : Finset Pt) (D s t l : ℝ) : Prop extends HighThird X D s t where
  M : Minimal X l
  margin : √3*t*l+l^2 < s^2-t^2
  scale : 0.58*D ≤ t ∨ (0.75*D ≤ s ∧ 0.53*D ≤ t ∧ t ≤ 0.58*D ∧ l ≤ 0.18*D)

namespace Pocket
variable (N : Pocket X D s t l)
include N

lemma separation : t+0.866*l < s := by
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hl := N.M.pos
  have hp := N.tpos
  apply (sq_lt_sq₀ (by positivity) N.positive.le).mp
  linarith only [N.margin,mul_le_mul_of_nonneg_right ht (mul_pos hp hl).le,sq_nonneg l]

lemma strict_q : Real.sqrt 3*s*l < s^2-t^2+l^2 := by
  have h : √3 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hp := N.M.pos
  by_cases he : s ≤ t+l
  · have hh := mul_le_mul_of_nonneg_left he (mul_nonneg (sqrt_nonneg 3) hp.le)
    linarith only [N.margin,hh,mul_lt_mul_of_pos_right h (sq_pos_of_pos hp)]
  have ht : 0 < s-l := by linarith only [N.tpos,not_le.mp he]
  linarith only [(sq_lt_sq₀ N.tpos.le ht.le).mpr (show t < s-l by linarith only [not_le.mp he]),
    mul_lt_mul_of_pos_right h (mul_pos N.positive hp)]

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

lemma rimGap : RimGap X D s t l := by
  refine ⟨N.toThird,N.M,N.strict_q,?_⟩
  have h : 1.732 ≤ √3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  rcases N.scale with k|⟨hs,_,ht,hl⟩
  · linarith only [N.margin,mul_le_mul_of_nonneg_right h (mul_pos N.tpos N.M.pos).le,
      mul_le_mul_of_nonneg_right k N.M.pos.le,mul_pos N.M.pos N.pos,sq_nonneg l]
  linarith only [mul_le_mul_of_nonneg_right hl N.pos.le,sq_pos_of_pos N.pos,
    (sq_le_sq₀ (by linarith only [N.pos]) N.positive.le).mpr hs,
    (sq_le_sq₀ N.tpos.le (N.tpos.le.trans ht)).mpr ht]

lemma L : Thin D s l := by
  refine ⟨N.positive,N.gap,N.M.pos,?_⟩
  have r := sqrt_nonneg (3:ℝ)
  have h : √3*l ≤ 2*(D-s) := by
    have hs : √3*l < 2*(s-t) := by
      by_contra! hn
      have hv := (sq_le_sq₀ (mul_nonneg (by norm_num) (sub_pos.mpr N.lt).le) (mul_nonneg r N.M.pos.le)).mpr hn
      rw [mul_pow (√3),sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hv
      linarith only [hv,mul_le_mul_of_nonneg_right hn N.tpos.le,N.margin,sq_nonneg l]
    linarith only [hs,N.height]
  have hh : 0 ≤ 2*s-D := by linarith only [N.high,N.pos]
  linarith only [N.margin,(sq_le_sq₀ hh N.tpos.le).mpr N.height,
    mul_le_mul_of_nonneg_right h (sub_pos.mpr N.lt).le,
    mul_le_mul_of_nonneg_left (show s-t ≤ D-s by linarith only [N.height]) (sub_pos.mpr N.gap).le]

lemma short : t+l < D := by linarith only [N.separation,N.height,N.M.pos]

lemma length : 0.555*D < s-l ∧ s ≤ 1.44*(s-l) ∧ l < 0.42*t := by
  have h : 1.732 ≤ √3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  rcases N.scale with k|⟨hs,ht,_,hl⟩
  case inr => exact ⟨by linarith only [hs,hl,N.pos],by linarith only [hs,hl,N.pos],
    by linarith only [ht,hl,N.pos]⟩
  have hh := mul_le_mul_of_nonneg_right h (mul_pos N.tpos N.M.pos).le
  have h1 : l < 0.42*t := by
    by_contra! hl
    have ht : s ≤ 1.363*t := by linarith only [k,N.tpos,N.height]
    linarith only [N.margin,hh,(sq_le_sq₀ N.positive.le (N.positive.le.trans ht)).mpr ht,
      mul_le_mul_of_nonneg_left hl N.tpos.le,
      (sq_le_sq₀ (by linarith only [N.tpos]) N.M.pos.le).mpr hl,sq_nonneg t]
  have h2 : l+0.959*t < s := by
    apply (sq_lt_sq₀ (by linarith only [N.M.pos,N.tpos]) N.positive.le).mp
    linarith only [N.margin,hh,mul_lt_mul_of_pos_left h1 N.tpos,sq_nonneg t]
  exact ⟨by linarith only [k,h2,N.pos],by linarith only [h2,h1,N.tpos],h1⟩

end Pocket
end

section
structure PocketLeg (X : Finset Pt) (D s t l : ℝ) (x w p : Pt) : Prop
    extends Pocket X D s t l where
  hx : x ∈ unused X D s
  hw : w ∈ rim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

lemma Pocket.blue (N : Pocket X D s t l) (hx : x ∈ unused X D s)
    (hw : w ∈ shell (rim X D s) x l) : ∃ p, PocketLeg X D s t l x w p := by
  obtain ⟨hw,hxw⟩ := mem_shell.mp hw
  obtain ⟨p,hp,hwp⟩ := (mem_active.mp (mem_rim.mp hw).2).2
  exact ⟨p,N,hx,hw,hp,hxw,hwp⟩

namespace PocketLeg
variable (F : PocketLeg X D s t l x w p)
include F

lemma xx : x ∈ X := unused_subset F.hx
lemma wx : w ∈ X := rim_subset F.hw
lemma lower : s-l ≤ dist x p := by
  linarith only [dist_triangle w x p,dist_comm w x,F.xw,F.wp]

lemma upper : dist x p ≤ t := F.unused_le F.hx F.hp
lemma len : 0 < dist x p := by linarith only [F.lower,F.length.1,F.pos]
lemma norm : ‖outVector x p‖ = 1 := out_norm F.len

end PocketLeg

lemma PocketLeg.outward (F : PocketLeg X D s t l x w p) :
    √3*t*l < 2 * inner ℝ (w-x) (x-p) := by
  rw [← neg_sub p x,inner_neg_right,← along]
  have h := along_eq x w p
  rw [F.xw,F.wp] at h
  linarith only [h,F.margin,sq_cap F.upper]

lemma PocketLeg.unique_of_close (F : PocketLeg X D s t l x w p)
    (K : PocketLeg X D s t l x z q) (hh : dist p q ≤ t) : w = z := by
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

namespace PocketLeg
variable (F : PocketLeg X D s t l x w p) (K : PocketLeg X D s t l x z q)
include F K

lemma far (hn : w ≠ z) : s ≤ dist p q := by
  by_contra! h
  exact hn (F.unique_of_close K (F.cap_t F.hp K.hp h))

lemma inner_upper (hn : w ≠ z) :
    inner ℝ (outVector x p) (outVector x q) < 0.5 ∧
    (s-l < 0.578*D → inner ℝ (outVector x p) (outVector x q) ≤ 0.35) := by
  have h := along_eq x p q
  rw [← out_pair F.len K.len] at h
  have h₁ : dist x p ^2+dist x q ^2 ≤ t^2+dist x p*dist x q := by
    linarith only [mul_le_mul_of_nonneg_left F.upper F.len.le,mul_le_mul_of_nonneg_left K.upper K.len.le,
      mul_nonneg (sub_nonneg.mpr F.upper) (sub_nonneg.mpr K.upper)]
  have h₂ := (sq_le_sq₀ F.positive.le dist_nonneg).mpr (F.far K hn)
  constructor
  · apply lt_of_mul_lt_mul_left _ (mul_nonneg F.len.le K.len.le)
    linarith only [h,h₁,h₂,(sq_lt_sq₀ F.tpos.le F.positive.le).mpr F.lt]
  intro hh
  have hs : 0.707*D < s := by
    apply (sq_lt_sq₀ (by linarith only [F.pos]) F.positive.le).mp
    linarith only [F.strong_ratio,sq_nonneg D]
  have h₃ : 0.21*t < l := by linarith only [hs,hh,F.separation,F.pos]
  have h₄ : 1.18*t ≤ s := by linarith only [F.separation,h₃,F.tpos]
  apply le_of_mul_le_mul_left _ (mul_pos F.len K.len)
  linarith only [h,h₁,h₂,(sq_le_sq₀ (by linarith only [F.tpos]) F.positive.le).mpr h₄,
    mul_le_mul F.upper K.upper K.len.le F.tpos.le,sq_nonneg t]

lemma inner_lower (hr : 0 ≤ r) (hd : dist p q^2 < 2*(1+r)*(s-l)^2) :
    -r < inner ℝ (outVector x p) (outVector x q) := by
  have h := along_eq x p q
  rw [← out_pair F.len K.len] at h
  have hl : 0 ≤ s-l := by linarith only [F.pos,F.length.1]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg F.len.le K.len.le)
  linarith only [h,hd,sq_nonneg (dist x p-dist x q),mul_le_mul_of_nonneg_left
    (mul_le_mul F.lower K.lower hl F.len.le) (show 0 ≤ 1+r by positivity)]

lemma inner_large (hd : 0.578*D ≤ s-l) : -0.5 < inner ℝ (outVector x p) (outVector x q) := by
  apply F.inner_lower K (by norm_num)
  linarith only [sq_cap (F.bound _ F.hp _ K.hp),sq_pos_of_pos F.pos,
    (sq_le_sq₀ (by linarith only [F.pos]) (by linarith only [hd,F.pos])).mpr hd]

lemma inner_small : -0.65 < inner ℝ (outVector x p) (outVector x q) := by
  apply F.inner_lower K (by norm_num)
  linarith only [sq_cap (F.bound _ F.hp _ K.hp),sq_pos_of_pos F.pos,
    (sq_lt_sq₀ (by linarith only [F.pos]) (by linarith only [F.length.1,F.pos])).mpr F.length.1]

lemma inner_middle (hd : dist p q ≠ D) : -0.1 < inner ℝ (outVector x p) (outVector x q) := by
  apply F.inner_lower K (by norm_num)
  linarith only [sq_cap (F.cap _ F.hp _ K.hp hd),sq_pos_of_pos F.positive,
    (sq_le_sq₀ F.positive.le (F.positive.le.trans F.length.2.1)).mpr F.length.2.1]

end PocketLeg
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma pocket_gram_large {a b c : ℝ} (h : a^2+b^2+c^2 = 1+2*a*b*c)
    (ha : |a| < 0.5) (hb : |b| < 0.5) (hc : |c| < 0.5) : False := by
  have h₁ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr ha
  have h₂ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr hb
  have h₃ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr hc
  rw [sq_abs] at h₁ h₂ h₃
  have hh := mul_le_mul (mul_le_mul ha.le hb.le (abs_nonneg _) (by norm_num))
    hc.le (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at hh
  linarith only [h,h₁,h₂,h₃,hh,neg_le_abs (a*b*c)]

lemma pocket_gram_small {a b c : ℝ} (h : a^2+b^2+c^2 = 1+2*a*b*c)
    (ha : -0.1 < a) (hb : -0.65 < b) (hc : -0.65 < c)
    (h₁ : a ≤ 0.35) (h₂ : b ≤ 0.35) (h₃ : c ≤ 0.35) : False := by
  have h1 := sub_nonneg.mpr ha.le
  have h2 := sub_nonneg.mpr h₁
  have h3 := sub_nonneg.mpr hb.le
  have h4 := sub_nonneg.mpr h₂
  have h5 := sub_nonneg.mpr hc.le
  have h6 := sub_nonneg.mpr h₃
  linarith only [h,mul_nonneg h1 h2,mul_nonneg h3 h4,mul_nonneg h5 h6,
    mul_nonneg (mul_nonneg h1 h3) h5,
    mul_nonneg (mul_nonneg h2 h3) h5,
    mul_nonneg (mul_nonneg h1 h4) h5,
    mul_nonneg (mul_nonneg h2 h4) h5,
    mul_nonneg (mul_nonneg h1 h3) h6,
    mul_nonneg (mul_nonneg h2 h3) h6,
    mul_nonneg (mul_nonneg h1 h4) h6,
    mul_nonneg (mul_nonneg h2 h4) h6]

lemma Pocket.blue_two (N : Pocket X D s t l) (hx : x ∈ unused X D s) :
    (shell (rim X D s) x l).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,h₁,h₂,h₃⟩ := choose_three h
  obtain ⟨a,F⟩ := N.blue hx hu
  obtain ⟨b,K⟩ := N.blue hx hv
  obtain ⟨c,H⟩ := N.blue hx hw
  have ht := plane_gram (outVector x a) (outVector x b) (outVector x c)
  rw [F.norm,K.norm,H.norm] at ht
  obtain ⟨ha,ha'⟩ := F.inner_upper K h₁
  obtain ⟨hb,hb'⟩ := F.inner_upper H h₂
  obtain ⟨hc,hc'⟩ := K.inner_upper H h₃
  by_cases hd : 0.578*D ≤ s-l
  · exact pocket_gram_large (by linarith only [ht])
      (abs_lt.mpr ⟨F.inner_large K hd,ha⟩) (abs_lt.mpr ⟨F.inner_large H hd,hb⟩)
      (abs_lt.mpr ⟨K.inner_large H hd,hc⟩)
  have hd' := lt_of_not_ge hd
  by_cases hab : dist a b = D
  · by_cases hac : dist a c = D
    · exact pocket_gram_small (by linarith only [ht])
        (K.inner_middle H (N.no_triangle F.hp K.hp H.hp hab hac)) (F.inner_small K) (F.inner_small H)
        (hc' hd') (ha' hd') (hb' hd')
    exact pocket_gram_small (by linarith only [ht]) (F.inner_middle H hac) (F.inner_small K)
      (K.inner_small H) (hb' hd') (ha' hd') (hc' hd')
  exact pocket_gram_small (by linarith only [ht]) (F.inner_middle K hab) (F.inner_small H)
    (K.inner_small H) (ha' hd') (hb' hd') (hc' hd')
end

section
lemma mult_five (hl : 0 < l) (hw : A.card ≤ 5) : distMult A l ≤ A.card+2 := by
  by_contra! h
  have k (x) (hx : x ∈ A) : 3 ≤ (shell A x l).card := by
    have := card_erase_add_one hx
    have := mult_four (W:=A.erase x) hl (by omega)
    rw [mult_add hx hl,shell_erase hl] at h
    omega
  have hk : distMult A l ≤ A.card := by
    apply hopf_pannwitz_aux _ _ rfl _ hl
    intro x hx y hy
    by_contra! hxy
    have hn : x ≠ y := ne_of_apply_ne (dist x) (by
      rw [dist_self];linarith only [hxy,hl])
    have hb : shell A x l ∪ shell A y l ⊆ (A.erase x).erase y := by
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨hz,hxz⟩ := mem_shell.mp hz
        exact mem_erase.mpr ⟨fun e => hxy.ne' (e ▸ hxz),mem_erase.mpr ⟨(ne_of_length hxz hl).symm,hz⟩⟩
      obtain ⟨hz,hyz⟩ := mem_shell.mp hz
      exact mem_erase.mpr ⟨(ne_of_length hyz hl).symm,mem_erase.mpr
        ⟨fun e => hxy.ne' (by rw [← e,dist_comm,hyz]),hz⟩⟩
    have hh : (shell A x l ∩ shell A y l).card ≤ 2 :=
      circles_bound hn (fun _ hz => (mem_shell.mp (mem_inter.mp hz).1).2)
        (fun _ hz => (mem_shell.mp (mem_inter.mp hz).2).2)
    have := card_le_card hb
    have := card_erase_add_one hx
    have := card_erase_add_one (mem_erase.mpr ⟨hn.symm,hy⟩)
    have := k x hx
    have := k y hy
    have := card_union_add_card_inter (shell A x l) (shell A y l)
    omega
  omega
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma chord_projection {A B U V : ℝ}
    (ha : U^2+A^2 = l^2*s^2) (hb : V^2+B^2 = l^2*s^2)
    (hv : 2*V=l^2) (hd : l^2*s^2 ≤ 2*(U*V+A*B))
    (hl : 0 < l) (hs : 0 < s) (hu : U ≤ s^2) :
    4*U^2-2*l^2*U+l^4 ≤ 3*l^2*s^2 := by
  have h : l^2*(s^2-U) ≤ 2*A*B := by
    linarith only [hd,congrArg (fun x => U*x) hv]
  have hn := mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hu)
  have hh := (sq_le_sq₀ hn (hn.trans h)).mpr h
  have he : (2*A*B)^2 = 4*(l^2*s^2-U^2)*(l^2*s^2-l^4/4) := by
    rw [mul_pow,mul_pow,show A^2 = l^2*s^2-U^2 by linarith only [ha],
      show B^2 = l^2*s^2-l^4/4 by linarith only [hb,congrArg (fun x => x^2) hv]]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < l^2*s^2 by positivity)
  linarith only [hh,he]

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma sharp (hxy : dist x y = l) (hxa : dist x a = s) (hya : dist y a ≤ t)
    (hxb : dist x b = s) (hyb : dist y b = s) (hab : dist a b ≤ s) : False := by
  have h₁ := along_eq x y a
  have h₂ := along_eq x y b
  have h₃ := along_eq x a b
  have ha := coords x y a
  have hb := coords x y b
  have hu := along_upper x y a
  have hd := coord_dot x y a b
  rw [hxy,hxa] at h₁ ha hu
  rw [hxy,hxb] at h₂ hb
  rw [hyb] at h₂
  rw [hxa,hxb] at h₃
  rw [hxy] at hd
  have hls : l < s := by linarith only [G.length.1,G.pos]
  have hk := chord_projection ha hb (by linarith only [h₂])
    (by linarith only [hd,mul_le_mul_of_nonneg_left (sq_cap hab) (sq_nonneg l),
      congrArg (fun v => v*l^2) h₃]) G.M.pos G.positive
    (by linarith only [hu,mul_lt_mul_of_pos_right hls G.positive])
  have hl := G.M.pos
  have ht := G.tpos
  have h : √3*t*l < s^2-t^2-l^2 := by linarith only [G.margin]
  have j := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ √3*t*l).trans h.le)).mpr h
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at j
  have hn : 0 ≤ s^2-t^2+l^2/2 := by linarith only [h,show 0 ≤ √3*t*l by positivity,sq_nonneg l]
  have hm : s^2-t^2+l^2/2 ≤ 2*along x y a-l^2/2 := by linarith only [h₁,sq_cap hya]
  linarith only [hk,j,(sq_le_sq₀ hn (hn.trans hm)).mpr hm]

lemma rim_single
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : dist x y = l) :
    (shell X x s).card ≤ 1 := by
  obtain ⟨b,hb,hxb,hyb⟩ := G.rimGap.rim_common hx hy hxy
  have h (a) (ha : a ∈ shell X x s) : a = b := by
    obtain ⟨ha,hxa⟩ := mem_shell.mp ha
    by_contra hn
    have e := G.next (rim_subset hy) ha (G.rest_limit (rim_sub hy) ha)
      (lt_of_not_ge (fun h => G.sharp hxy hxa h hxb hyb (G.cap _ ha _ hb (fun hh => G.no_both (rim_sub hx) ha hb hh hxa hxb))))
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
    obtain ⟨a,ha,hxa,hya⟩ := G.rimGap.rim_common (simple_sub hx) (simple_sub hy) hxy
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans hya⟩
  rw [between_comm] at h
  have hi : betweenCount (simpleRim X D s) X s ≤ (simpleRim X D s).card * 1 :=
    bound_between (fun _ hx => (mem_filter.mp hx).2)
  omega
end Pocket
end

section
namespace Pocket
variable (G : Pocket X D s t l)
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
      linarith only [h₁,h₃,G.L.small,G.strict_q,sq_cap ht,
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
end Pocket

lemma Pocket.close_tips (G : Pocket X D s t l) : closeLeaves X D l ⊆ tipsD X D := by
  intro a ha
  obtain ⟨ha,b,hb,h⟩ := mem_active.mp ha
  exact G.tip ha hb h

lemma Pocket.close_edges (G : Pocket X D s t l) :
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

lemma Pocket.leaf_min (G : Pocket X D s t l) :
    distMult (active X D) l ≤ leafSum X (closeLeaves X D l) D := by
  have := G.close_edges
  have := leafSum_count G.close_tips
  omega

lemma Pocket.pin_short (G : Pocket X D s t l) :
    distMult (active X D) l ≤ leafSum X (tipsD X D) D :=
  G.leaf_min.trans (sum_le_sum fun _ _ => surplus_mono G.close_tips)

lemma Pocket.near_marks (G : Pocket X D s t l) :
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
lemma Third.one_lock (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (J : Jump (outer X D s) e a p b q)
    (hm : (a,p) ∈ pairedMarks X D s e) (hn : (b,q) ∈ pairedMarks X D s e) : False := by
  obtain ⟨_,z,hz,Z⟩ := mem_filter.mp (mem_inter.mp hm).1
  obtain ⟨_,w,hw,W⟩ := mem_filter.mp (mem_inter.mp hn).1
  have P : PairedGap D s a p b q :=
    ⟨G.positive,G.gap,Z.ne,G.outer_D Z.va J.start.toBase,G.outer_D Z.vb J.finish.toBase,
      J.swap.marked hn,(dist_comm _ _).trans (J.marked hm),Z.limit,W.limit⟩
  have k := P.ratio Z.za Z.zb (G.rest_limit Z.hz W.ha) W.za W.zb (G.rest_limit W.hz Z.ha)
  linarith only [k,h,sq_cap (G.single_le hz W.hz)]

lemma Third.lock_limit (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (e : ℝ) :
    2*(pairedMarks X D s e).card ≤ (openSteps X D s e).card := by
  have h' : (pairedMarks X D s e).card ≤ (openSteps X D s e \ pairedMarks X D s e).card := by
    apply relation_bound (fun m n => Jump (outer X D s) e m.1 m.2 n.1 n.2)
    · rintro ⟨a,p⟩ hm
      obtain ⟨ha,hp,b,q,J⟩ := mem_jumps.mp (pairedMarks_sub hm)
      exact ⟨(b,q),mem_sdiff.mpr ⟨J.swap.mem (G.pin_partner ha J.start.toBase)
        (G.pin_partner hp J.finish.toBase),G.one_lock h J hm⟩,J⟩
    intro m _ n _ o _ J K
    exact Prod.ext (J.swap.unique K.swap).1 (J.swap.unique K.swap).2
  have k : (openSteps X D s e \ pairedMarks X D s e).card + (pairedMarks X D s e).card =
      (openSteps X D s e).card := card_sdiff_add_card_eq_card pairedMarks_sub
  omega

lemma Third.lock_cost (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) (he : e^2=1) :
    2*(openCorners X D s e).card ≤ (openSteps X D s e).card + 2*missVV X D s e := by
  let M := markedSteps (outer X D s) e s (active X D) (active X D)
  have h₁ := card_union_add_card_inter (openCorners X D s e) M
  have h₂ := card_le_card (show openCorners X D s e ∪ M ⊆ openSteps X D s e from
    union_subset openCorners_sub markedSteps_sub)
  have h₃ := G.lock_limit h e
  have h₄ := G.vv_count he
  have h₅ : (crosses X D s e (active X D)).card ≤ M.card := G.cross_bound _ _
  unfold pairedMarks at h₃
  unfold M at *
  unfold missVV
  omega

lemma Third.lock_unused (G : Third X D s t)
    (h : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    (unused X D s).card + extrasD X D + 1 ≤ distMult (hubs X D) D + components X D := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := G.refined_s he
  have := G.lock_cost h he
  have := card_le_card (show fixedHubs X D s ⊆ hubs X D from fixed_sub)
  have := G.many
  have := G.hub_edges
  omega

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma shortage : 3 + missV X D s + (unused X D s).card ≤ (nearHubs X D l).card +
    2*leafSum X (tipsD X D) D + distMult (unused X D s) l := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.many
  have := G.raw_corners
  have := Top.corner_complement (X:=X) (D:=D) (s:=s)
  have := G.leaf_rest
  have := bound_between (fun _ hx => G.blue_two hx)
  have := G.pin_short
  have := G.simple_bound
  have := card_rest X D
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  omega

lemma near : (nearHubs X D l).Nonempty := by
  have := G.shortage
  have := G.surplus_loss
  have := mult_five (A:=unused X D s) G.M.pos ((Nat.le_add_right ..).trans G.five_unused)
  exact card_pos.mp (by omega)

lemma bottom : D-s < l := by
  obtain ⟨a,ha⟩ := G.near
  obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  exact (G.shortest_corner L hz haz).radial.trans_eq haz

lemma regime : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have h : 1.71 ≤ √3 := by nlinarith only [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have ht : 0.58*D ≤ t := G.scale.resolve_right (fun ⟨_,_,k,m⟩ => by
    linarith only [k,m,G.bottom,G.height,G.pos])
  have hi : 7*(D+s) < 12*(1.71*t+(D-s)) := by linarith only [ht,G.height,G.pos]
  have hd := sub_pos.mpr G.gap
  linarith only [mul_lt_mul_of_pos_right hi hd,G.margin,
    mul_le_mul_of_nonneg_right h (mul_pos G.tpos G.M.pos).le,
    mul_lt_mul_of_pos_left G.bottom G.tpos,(sq_lt_sq₀ hd.le G.M.pos.le).mpr G.bottom]

lemma unused : (unused X D s).card + extrasD X D + components X D ≤ 5 := by
  have := G.lock_unused G.regime
  have := G.six_edges
  have := G.hub_edges
  omega

end Pocket
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma Top.corner_weight (T : Top X D s) (he : e^2=1) :
    2*distMult X s + 2*(Erdos132.First.unused X D s).card + 2*extrasD X D + 2*missVV X D s e +
      2*missVR X D s e + (insideSteps X D s e).card + (openSteps X D s e).card ≤
      2*X.card + 2*isolatedD X D + 2*(cornersY X D s).card := by
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => T.rest_two (rim_sub (single_sub hz)))
  have := T.split_outer
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  have := T.vv_limit he
  have := T.hub_edges
  have := T.hub_bound
  unfold missVR missVV extrasD
  omega

lemma Top.multi_weight (T : Top X D s) : 2*(cornersY X D s).card +
    betweenCount (active X D) (innerEnds X D s) s ≤
      2*(rim X D s \ simpleRim X D s).card := by
  let W := rim X D s \ simpleRim X D s
  have h : betweenCount (active X D) (innerEnds X D s) s ≤
      2*(W ∩ innerEnds X D s).card := by
    have k : linked (innerEnds X D s) (active X D) s ⊆ W ∩ innerEnds X D s := by
      intro x hx
      obtain ⟨hx,a,ha,hxa⟩ := mem_linked.mp hx
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨inner_sub hx,fun hs => ?_⟩,hx⟩
      obtain ⟨b,hb,hxb⟩ := active_support hx
      exact active_ne_rest ha (inner_rest hb) (card_le_one.mp (mem_filter.mp hs).2 a
        (mem_shell.mpr ⟨active_sub ha,hxa⟩) b (mem_shell.mpr ⟨inner_X hb,hxb⟩))
    rw [between_comm,between_restrict]
    have := bound_between (A:=linked (innerEnds X D s) (active X D) s)
      (fun _ hx => T.rest_two (inner_rest (linked_sub hx)))
    have := card_le_card k
    omega
  have k : cornersY X D s ⊆ W \ (W ∩ innerEnds X D s) := by
    intro z hz
    obtain ⟨hz,hw⟩ := mem_heavy.mp hz
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨single_sub hz,?_⟩,
      fun hn => (mem_sdiff.mp hz).2 (mem_inter.mp hn).2⟩
    intro hn
    have := hw.trans ((card_le_card (shell_mono active_sub)).trans (mem_filter.mp hn).2)
    omega
  have := card_le_card k
  have := card_sdiff_add_card_eq_card (show W ∩ innerEnds X D s ⊆ W from inter_subset_left)
  change _ ≤ 2*W.card
  omega

lemma Top.multi_floor (T : Top X D s) (he : e^2=1) :
    2*(Erdos132.First.unused X D s).card + 2*extrasD X D + 2 + 2*components X D +
      2*missVV X D s e + missVR X D s e + (insideSteps X D s e).card +
      (borderSteps X D s e).card ≤
      2*isolatedD X D + 2*(rim X D s \ simpleRim X D s).card := by
  have := T.corner_weight he
  have := T.multi_weight
  have := T.open_count he
  have := T.many
  unfold missVR at *
  omega

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma mass : (active X D).card + (Erdos132.First.unused X D s).card +
      (rim X D s \ simpleRim X D s).card + 1 ≤
    distMult (Erdos132.First.unused X D s) l + 2*(Erdos132.First.unused X D s).card +
      2*leafSum X (tipsD X D) D + (nearHubs X D l).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.pin_short
  have := G.leaf_rest
  have := G.simple_bound
  have := card_rest X D
  have := card_sdiff_add_card_eq_card (show simpleRim X D s ⊆ rim X D s from simple_sub)
  have hi : (Erdos132.First.unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  have := bound_between (fun _ hx => G.blue_two hx)
  omega

lemma shape (he : e^2=1) :
    (hubs X D).card = 5 ∧ components X D = 1 ∧ isolatedD X D = 0 ∧
    extrasD X D = 0 ∧ (Erdos132.First.unused X D s).card = 4 ∧ (nearHubs X D l).card = 5 ∧
    (active X D).card = 7 ∧ distMult (active X D) s = 6 ∧ distMult X D = 6 ∧
    distMult (hubs X D) D = 4 ∧ distMult (Erdos132.First.unused X D s) l = 5 := by
  have := G.unused
  have := G.positive_components
  have h := mult_four (W:=Erdos132.First.unused X D s) G.M.pos (by omega)
  have := G.mass
  have := G.multi_floor he
  have := G.six_edges
  have := G.hub_edges
  have := G.component_edges
  have := G.few_components
  have := G.active_hubs
  have := G.leaf_surplus
  have := G.hub_bound
  have := G.open_count he
  have := G.vv_limit he
  have := G.lock_unused G.regime
  have := card_le_card (show nearHubs X D l ⊆ hubs X D from linked_sub)
  unfold missVV extrasD at *
  omega

end Pocket
end

section
structure Strand (C : Finset Pt) (D : ℝ) (a : Pt) : Prop where
  forest : Forest C D
  pos : 0 < D
  edges : distMult C D + 1 = C.card
  two : ∀ x ∈ C, (shell C x D).card ≤ 2
  root : a ∈ C
  one : (shell C a D).card ≤ 1

lemma Strand.tail (S : Strand C D a) (h : 2 ≤ C.card) :
    ∃ b, dist a b = D ∧ Strand (C.erase a) D b := by
  have hc := card_erase_add_one S.root
  have hh := S.forest.strict S.pos (erase_subset a C) (card_pos.mp (by omega))
  have he := S.edges
  rw [mult_add S.root S.pos,shell_erase S.pos] at he
  have := S.one
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (shell C a D).card by omega)
  obtain ⟨hb,hab⟩ := mem_shell.mp hb
  refine ⟨b,hab,S.forest.subset (erase_subset _ _),S.pos,by omega,fun x hx =>
    (card_le_card (shell_mono (erase_subset _ _))).trans (S.two x (mem_erase.mp hx).2),
    mem_erase.mpr ⟨(ne_of_length hab S.pos).symm,hb⟩,?_⟩
  have hi : shell (C.erase a) b D ⊆ (shell C b D).erase a := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp (shell_sub hx)).1,shell_mono (erase_subset _ _) hx⟩
  have := card_erase_add_one (show a ∈ shell C b D from
    mem_shell.mpr ⟨S.root,(dist_comm _ _).trans hab⟩)
  exact (card_le_card hi).trans (by have := S.two b hb; omega)

lemma Pocket.full (G : Pocket X D s t l) : spine X D = active X D := by
  obtain ⟨h₁,h₂,_,_,_,_,h₃,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  apply eq_of_subset_of_card_le spine_sub
  rw [G.spine_size,h₁,h₂,h₃]

lemma Pocket.start (G : Pocket X D s t l) : ∃ a, Strand (active X D) D a := by
  obtain ⟨_,_,_,_,_,_,hv,_,he,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  obtain ⟨a,ha,h⟩ := G.toBad.forest (active X D) active_sub (card_pos.mp (by omega))
  refine ⟨a,G.toBad.forest.subset active_sub,G.pos,by rw [active_eq,he,hv],?_,ha,h⟩
  exact fun x hx => (by rw [← G.full];exact G.spine_two (active_sub hx))

lemma Pocket.marked (G : Pocket X D s t l) : hubs X D ⊆ nearHubs X D l := by
  obtain ⟨h,_,_,_,_,k,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  exact (eq_of_subset_of_card_le (show nearHubs X D l ⊆ hubs X D from linked_sub)
    (by omega)).symm.subset

lemma Pocket.ends (G : Pocket X D s t l) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hc : c ∈ active X D) (hn : b ≠ c) (hab : dist a b = D) (hac : dist a c = D) :
    FanEnds X D s a b c := by
  have he := G.spine_neighbors (active_sub ha)
  rw [G.full] at he
  exact ⟨G.toTop,hub_of (active_sub ha) (active_sub hb) (active_sub hc) hn hab hac,
    he ▸ mem_shell.mpr ⟨hb,hab⟩,he ▸ mem_shell.mpr ⟨hc,hac⟩,hn⟩

lemma Pocket.near_angle (G : Pocket X D s t l) (ha : a ∈ nearHubs X D l)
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
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma Top.some_fan_edge (G : Top X D s) (h : 2*components X D < distMult (active X D) s) :
    ∃ a b x y, FanEdge X D s a b x y := by
  have he : (1:ℝ)^2=1 := by norm_num
  have k := (card_le_card (G.vv_cover he)).trans (card_union_le _ _)
  rw [links_twice _ G.positive] at k
  have := card_union_le (crosses X D s 1 (active X D)) (crosses X D s (-1) (active X D))
  have := G.cross_equal 1
  have hh : (crosses X D s 1 (active X D)).card ≤ (openSteps X D s 1).card :=
    (G.cross_bound _ _).trans (card_le_card markedSteps_sub)
  have := G.open_count he
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (fanLinks X D s).card by omega)
  obtain ⟨a,b,F⟩ := (mem_filter.mp ho).2
  exact ⟨a,b,_,_,F⟩

namespace Pocket
variable (G : Pocket X D s t l)
include G

lemma some_edge : ∃ a b x y, FanEdge X D s a b x y := by
  obtain ⟨_,hj,_,_,_,_,_,hs,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
  exact G.some_fan_edge (by omega)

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

lemma double (F : FanEnds X D s a b c) : dist b c < s := by
  obtain ⟨u,v,z,w,K⟩ := G.some_edge
  have L := G.ends (hubs_pin K.hub) (hubs_pin K.swap.hub) (mem_pin' K.ha K.hx K.ax)
    K.xb.symm K.ab K.ax
  have M := G.ends (hubs_pin K.swap.hub) (hubs_pin K.hub) (mem_pin' K.hb K.hy K.by')
    K.swap.xb.symm K.swap.ab K.by'
  have h := G.product K
  rw [← G.chord F L,← G.chord F M] at h
  apply (sq_lt_sq₀ dist_nonneg G.positive.le).mp
  linarith only [h,G.strong_ratio]

lemma four (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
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

end Pocket
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma mult_insert_sum (ha : a ∉ C) (hs : 0 < s) :
    distMult (insert a C) s = distMult C s + ∑ b ∈ C, if dist a b = s then 1 else 0 := by
  rw [mult_add (mem_insert_self _ _) hs,erase_insert ha,← card_filter]
  rfl

lemma Strand.seven (S : Strand C D a) (h : C.card = 7) :
    ∃ b c d p q u, C = {a,b,c,d,p,q,u} ∧
      a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧ p ∈ C ∧ q ∈ C ∧ u ∈ C ∧
      dist a b = D ∧ dist b c = D ∧ dist c d = D ∧ dist d p = D ∧ dist p q = D ∧ dist q u = D ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ p ∧ a ≠ q ∧ a ≠ u ∧ b ≠ c ∧ b ≠ d ∧ b ≠ p ∧ b ≠ q ∧ b ≠ u ∧ c ≠ d ∧ c ≠ p ∧ c ≠ q ∧ c ≠ u ∧ d ≠ p ∧ d ≠ q ∧ d ≠ u ∧ p ≠ q ∧ p ≠ u ∧ q ≠ u := by
  have Sa := S
  have ha := S.root
  have ka := h
  obtain ⟨b,eab,Sb⟩ := Sa.tail (by rw [ka];decide)
  have kb : (C.erase a).card = 6 := by
    have := card_erase_add_one Sa.root
    omega
  have h' := Sb.root
  simp only [mem_erase] at h'
  obtain ⟨nab',hb⟩ := h'
  obtain ⟨c,ebc,Sc⟩ := Sb.tail (by rw [kb];decide)
  have kc : ((C.erase a).erase b).card = 5 := by
    have := card_erase_add_one Sb.root
    omega
  have h' := Sc.root
  simp only [mem_erase] at h'
  obtain ⟨nbc',nac',hc⟩ := h'
  obtain ⟨d,ecd,Sd⟩ := Sc.tail (by rw [kc];decide)
  have kd : (((C.erase a).erase b).erase c).card = 4 := by
    have := card_erase_add_one Sc.root
    omega
  have h' := Sd.root
  simp only [mem_erase] at h'
  obtain ⟨ncd',nbd',nad',hd⟩ := h'
  obtain ⟨p,edp,Sp⟩ := Sd.tail (by rw [kd];decide)
  have kp : ((((C.erase a).erase b).erase c).erase d).card = 3 := by
    have := card_erase_add_one Sd.root
    omega
  have h' := Sp.root
  simp only [mem_erase] at h'
  obtain ⟨ndp',ncp',nbp',nap',hp⟩ := h'
  obtain ⟨q,epq,Sq⟩ := Sp.tail (by rw [kp];decide)
  have kq : (((((C.erase a).erase b).erase c).erase d).erase p).card = 2 := by
    have := card_erase_add_one Sp.root
    omega
  have h' := Sq.root
  simp only [mem_erase] at h'
  obtain ⟨npq',ndq',ncq',nbq',naq',hq⟩ := h'
  obtain ⟨u,equ,Su⟩ := Sq.tail (by rw [kq])
  have ku : ((((((C.erase a).erase b).erase c).erase d).erase p).erase q).card = 1 := by
    have := card_erase_add_one Sq.root
    omega
  have h' := Su.root
  simp only [mem_erase] at h'
  obtain ⟨nqu',npu',ndu',ncu',nbu',nau',hu⟩ := h'
  have he : C = {a,b,c,d,p,q,u} := by
    have hu' : ((((((C.erase a).erase b).erase c).erase d).erase p).erase q) = {u} := eq_of_subset_of_card_le (singleton_subset_iff.mpr Su.root) (by rw [card_singleton,ku]) |>.symm
    have h5 := insert_erase Sq.root
    rw [hu'] at h5
    have h4 := insert_erase Sp.root
    rw [← h5] at h4
    have h3 := insert_erase Sd.root
    rw [← h4] at h3
    have h2 := insert_erase Sc.root
    rw [← h3] at h2
    have h1 := insert_erase Sb.root
    rw [← h2] at h1
    have h0 := insert_erase Sa.root
    rw [← h1] at h0
    exact h0.symm
  exact ⟨b,c,d,p,q,u,he,ha,hb,hc,hd,hp,hq,hu,eab,ebc,ecd,edp,epq,equ,
    nab'.symm,nac'.symm,nad'.symm,nap'.symm,naq'.symm,nau'.symm,nbc'.symm,nbd'.symm,nbp'.symm,nbq'.symm,nbu'.symm,ncd'.symm,ncp'.symm,ncq'.symm,ncu'.symm,ndp'.symm,ndq'.symm,ndu'.symm,npq'.symm,npu'.symm,nqu'.symm⟩

set_option maxHeartbeats 600000 in
lemma seven_frequency (hp' : 0 < s)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nap : a ≠ p) (naq : a ≠ q) (nau : a ≠ u)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbp : b ≠ p) (nbq : b ≠ q) (nbu : b ≠ u)
    (ncd : c ≠ d) (ncp : c ≠ p) (ncq : c ≠ q) (ncu : c ≠ u)
    (ndp : d ≠ p) (ndq : d ≠ q) (ndu : d ≠ u)
    (npq : p ≠ q) (npu : p ≠ u)
    (nqu : q ≠ u)
    (xab : dist a b ≠ s) (xac : dist a c ≠ s) (xaq : dist a q ≠ s)
    (xbc : dist b c ≠ s) (xbd : dist b d ≠ s) (xbu : dist b u ≠ s)
    (xcd : dist c d ≠ s) (xcp : dist c p ≠ s)
    (xdp : dist d p ≠ s) (xdq : dist d q ≠ s)
    (xpq : dist p q ≠ s) (xpu : dist p u ≠ s)
    (xqu : dist q u ≠ s)
    (tad : dist a d = s) (tbp : dist b p = s) (tcq : dist c q = s) (tdu : dist d u = s)
    (k₁ : dist b q = dist a p) (k₂ : dist c u = dist a p) :
    distMult {a,b,c,d,p,q,u} s ≠ 6 := by
  have N0 : a ∉ ({b,c,d,p,q,u} : Finset Pt) := by simp [nab,nac,nad,nap,naq,nau]
  have N1 : b ∉ ({c,d,p,q,u} : Finset Pt) := by simp [nbc,nbd,nbp,nbq,nbu]
  have N2 : c ∉ ({d,p,q,u} : Finset Pt) := by simp [ncd,ncp,ncq,ncu]
  have N3 : d ∉ ({p,q,u} : Finset Pt) := by simp [ndp,ndq,ndu]
  have N4 : p ∉ ({q,u} : Finset Pt) := by simp [npq,npu]
  have N5 : q ∉ ({u} : Finset Pt) := by simp [nqu]
  have h : distMult {u} s = 0 := empty_mult hp' (by simp [hp'.ne])
  rw [mult_insert_sum N0 hp',
    mult_insert_sum N1 hp',
    mult_insert_sum N2 hp',
    mult_insert_sum N3 hp',
    mult_insert_sum N4 hp',
    mult_insert_sum N5 hp',h]
  simp only [sum_insert N1,sum_insert N2,sum_insert N3,sum_insert N4,sum_insert N5,sum_singleton,k₁,k₂,
    xab,xac,xaq,xbc,xbd,xbu,xcd,xcp,xdp,xdq,xpq,xpu,xqu,
    tad,tbp,tcq,tdu,if_true]
  split_ifs <;> decide
end

section
set_option maxHeartbeats 600000 in
theorem Pocket.impossible (G : Pocket X D s t l) : False := by
  obtain ⟨_,_,_,_,_,_,hv,hm,_⟩ := G.shape (by norm_num : (1:ℝ)^2=1)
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
  have h₀ := G.four ha hb hd hp nap eab edp tad tbp
  have h₁ := G.four hb hc hp hq nbq ebc epq tbp tcq
  have h₂ := G.four hc hd hq hu ncu ecd equ tcq tdu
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
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
structure ShortThird (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t where
  small_t : t ≤ 0.58*D

structure FlatFour (X : Finset Pt) (D s t : ℝ) (a b c d : Pt) : Prop extends
    ShortThird X D s t, TwoBars X D a b c d where
  main : dist a c = s
  left : dist a d = s
  right : dist b c = s
  short : dist b d ≤ t

namespace ShortThird
variable (G : ShortThird X D s t)
include G

lemma small_s : s ≤ 0.79*D := by linarith only [G.height,G.small_t]

lemma short_sq : s^2+t^2 < D^2 := by
  linarith only [(sq_le_sq₀ G.positive.le (G.positive.le.trans G.small_s)).mpr G.small_s,
    (sq_le_sq₀ G.tpos.le (G.tpos.le.trans G.small_t)).mpr G.small_t,sq_pos_of_pos G.pos]

lemma tight (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hac : dist a c ≤ s) (had : dist a d ≤ s) (hbc : dist b c ≤ s) (hbd : dist b d ≤ t) :
    dist a c = s ∧ dist a d = s ∧ dist b c = s := by
  have h := four_le a b c d
  rw [hab,hcd] at h
  refine ⟨G.next ha hc hac ?_,G.next ha hd had ?_,G.next hb hc hbc ?_⟩ <;>
    by_contra! k <;> linarith only [G.short_sq,h,sq_cap hac,sq_cap had,sq_cap hbc,sq_cap hbd,sq_cap k]

lemma form : ∃ a b c d, FlatFour X D s t a b c d := by
  obtain ⟨a,b,c,d,L⟩ := G.loose
  by_cases hk : dist b d ≤ t
  · obtain ⟨h,i,j⟩ := G.tight L.ha L.hb L.hc L.hd L.ab L.cd L.ac_le L.ad_le L.bc_le hk
    exact ⟨a,b,c,d,G,L.toTwoBars,h,i,j,hk⟩
  have m := G.next L.hb L.hd L.bd_le (lt_of_not_ge hk)
  by_cases hl : dist b c ≤ t
  · obtain ⟨h,i,j⟩ := G.tight L.ha L.hb L.hd L.hc L.ab ((dist_comm _ _).trans L.cd)
      L.ad_le L.ac_le L.bd_le hl
    exact ⟨a,b,d,c,G,⟨L.ha,L.hb,L.hd,L.hc,L.ab,(dist_comm _ _).trans L.cd,
      L.ad,L.ac,L.bd,L.bc⟩,h,i,j,hl⟩
  have n := G.next L.hb L.hc L.bc_le (lt_of_not_ge hl)
  by_cases hi : dist a d ≤ t
  · obtain ⟨h,i,j⟩ := G.tight L.hb L.ha L.hc L.hd ((dist_comm _ _).trans L.ab) L.cd
      L.bc_le L.bd_le L.ac_le hi
    exact ⟨b,a,c,d,G,⟨L.hb,L.ha,L.hc,L.hd,(dist_comm _ _).trans L.ab,L.cd,
      L.bc,L.bd,L.ac,L.ad⟩,h,i,j,hi⟩
  have k := G.next L.ha L.hd L.ad_le (lt_of_not_ge hi)
  have p := rhombus (D:=s) (ne_of_length L.ab G.pos) (ne_of_length L.cd G.pos)
  have hq : dist a c ≤ t := by
    refine G.cap_t L.ha L.hc (L.ac_le.lt_of_ne ?_)
    intro he
    have h := p he k n m
    rw [L.ab,L.cd] at h
    linarith only [G.strong_ratio,h]
  exact ⟨b,a,d,c,G,⟨L.hb,L.ha,L.hd,L.hc,(dist_comm _ _).trans L.ab,
    (dist_comm _ _).trans L.cd,L.bd,L.bc,L.ad,L.ac⟩,m,n,k,hq⟩

end ShortThird

namespace FlatFour
variable (F : FlatFour X D s t a b c d)
include F

lemma gap_pair : PairedGap D s a c b d :=
  ⟨F.positive,F.gap,F.ac,F.ab,F.cd,F.left,(dist_comm _ _).trans F.right,F.main.le,
    F.short.trans F.lt.le⟩

lemma product_eq : s * dist b d = D^2-s^2 := by simpa only [F.main] using F.gap_pair.product

lemma large_s : 0.7512*D < s := by
  by_contra! h
  linarith only [F.product_eq,mul_le_mul h (F.short.trans F.small_t) dist_nonneg
    (F.positive.le.trans h),(sq_le_sq₀ F.positive.le (F.positive.le.trans h)).mpr h,
    sq_pos_of_pos F.pos]

lemma large_t : 0.53*D < t := by
  by_contra! hl
  have h : s ≤ 0.765*D := by linarith only [F.height,hl]
  linarith only [F.product_eq,mul_le_mul h (F.short.trans hl) dist_nonneg
    (F.positive.le.trans h),(sq_le_sq₀ F.positive.le (F.positive.le.trans h)).mpr h,
    sq_pos_of_pos F.pos]

lemma sep (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) : 0.18*D < dist x y := by
  obtain ⟨l,M⟩ := F.minimal
  apply lt_of_lt_of_le _ (M.le hx hy hn)
  by_contra! hl
  have h : √3 ≤ 1.74 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hs := F.large_s
  have ht := F.small_t
  refine Pocket.impossible (X:=X) (D:=D) (s:=s) (t:=t) (l:=l)
    ⟨F.toHighThird,M,?_,.inr ⟨by linarith only [hs,F.pos],F.large_t.le,ht,hl⟩⟩
  have h₁ := mul_le_mul ht hl M.pos.le (F.tpos.le.trans ht)
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos F.tpos M.pos).le,h₁,
    (sq_le_sq₀ M.pos.le (M.pos.le.trans hl)).mpr hl,
    (sq_le_sq₀ F.tpos.le (F.tpos.le.trans ht)).mpr ht,
    (sq_lt_sq₀ (by linarith only [F.pos]) F.positive.le).mpr hs,sq_pos_of_pos F.pos]

end FlatFour
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace Top
variable (G : Top X D s)
include G

lemma long_flat (h : s ≤ 0.8*D) (hx : x ∈ rest X D) (hy : y ∈ rest X D)
    (hxy : dist x y = s) (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) :
    s^2 < turn x y a-turn x y b ∨ s^2 < turn x y b-turn x y a := by
  have hl := long_tilt hxy hab (G.rest_limit hx hb) (G.rest_limit hy ha)
  have hk := long_tilt hxy ((dist_comm _ _).trans hab) (G.rest_limit hx ha) (G.rest_limit hy hb)
  have he := coords_dist x y a b
  rw [hxy,hab] at he
  have h₁ : 25*s^2 ≤ 16*D^2 := by
    linarith only [(sq_le_sq₀ G.positive.le (G.positive.le.trans h)).mpr h]
  have h₂ := mul_nonneg
    (show 0 ≤ 23*s^2-32*(along x y a-along x y b) by linarith only [h₁,hk])
    (show 0 ≤ 23*s^2+32*(along x y a-along x y b) by linarith only [h₁,hl])
  by_contra! hh
  linarith only [h₂,he,mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2),
    sq_pos_of_pos (sq_pos_of_pos G.positive),mul_le_mul_of_nonneg_left h₁ (sq_nonneg s)]

lemma no_small_inner (h : s ≤ 0.8*D) (hx : x ∈ rest X D) (hy : y ∈ rest X D) :
    dist x y ≠ s := by
  intro hxy
  obtain ⟨a,b,c,d,F⟩ := G.loose
  have k (u v : Pt) (huv : dist u v ≤ s) : turn x y u-turn x y v ≤ s^2 :=
    (normal_span hxy _ _).trans (by rw [sq];exact mul_le_mul_of_nonneg_left huv G.positive.le)
  rcases G.long_flat h hx hy hxy F.ha F.hb F.ab with h₁|h₁ <;>
    rcases G.long_flat h hx hy hxy F.hc F.hd F.cd with h₂|h₂ <;>
    linarith only [h₁,h₂,k _ _ F.ac_le,k _ _ F.ad_le,k _ _ F.bc_le,k _ _ F.bd_le,
      k c a ((dist_comm _ _).trans_le F.ac_le),k c b ((dist_comm _ _).trans_le F.bc_le),
      k d a ((dist_comm _ _).trans_le F.ad_le),k d b ((dist_comm _ _).trans_le F.bd_le)]

lemma small_rest (h : s ≤ 0.8*D) : distMult (rest X D) s = 0 :=
  empty_mult G.positive fun _ hx _ hy => G.no_small_inner h hx hy

lemma small_support (h : s ≤ 0.8*D) (hx : x ∈ rim X D s) :
    ∃ a ∈ active X D, dist x a = s := by
  obtain ⟨_,a,ha,hxa⟩ := mem_active.mp (mem_rim.mp hx).2
  exact ⟨a,Classical.byContradiction fun hn =>
    G.no_small_inner h (rim_sub hx) (mem_rest.mpr ⟨ha,hn⟩) hxa,hxa⟩

end Top

lemma FlatFour.flip (F : FlatFour X D s t a b c d) : FlatFour X D s t c d a b :=
  ⟨F.toShortThird,⟨F.hc,F.hd,F.ha,F.hb,F.cd,F.ab,F.ac.symm,F.bc.symm,F.ad.symm,F.bd.symm⟩,
    (dist_comm _ _).trans F.main,(dist_comm _ _).trans F.right,(dist_comm _ _).trans F.left,
    (dist_comm _ _).trans_le F.short⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}

section
structure FlatShape (R M H : ℝ) : Prop where
  lower : 0.7512 < R
  upper : R ≤ 0.79
  width : 2*R*M = 1-R^2
  high : 0 ≤ H
  metric : (R/2+M)^2 + H^2 = 1

def flatA (R i j : ℝ) := (i + R/2)^2 + j^2
def flatD (M H i j : ℝ) := (i + M)^2 + (j-H)^2
def sqDiff (i j v w : ℝ) := (i-v)^2+(j-w)^2

structure FlatPlane (X : Finset Pt) (D s t : ℝ) (a b c d : Pt)
    (R M H : ℝ) (U V : Pt → ℝ) : Prop extends FlatFour X D s t a b c d where
  shape : FlatShape R M H
  size_s : R*D = s
  distance : ∀ x y, sqDiff (U x) (V x) (U y) (V y) * D^2 = dist x y^2
  ua : U a = -(R/2)
  uc : U c = R/2
  ub : U b = M
  ud : U d = -M
  va0 : V a = 0
  vc0 : V c = 0
  vbH : V b = H
  vdH : V d = H

lemma FlatFour.plane (F : FlatFour X D s t a b c d) :
    ∃ R M H U V, FlatPlane X D s t a b c d R M H U V := by
  obtain ⟨T,ht⟩ := positive_axis F.ac b
  obtain ⟨_,h₁,h₂,h₃,_,_,_⟩ := F.gap_pair.coordinates T
  rw [F.main] at h₃
  have hx := T.metric a b
  rw [F.ab,T.left,T.start,F.main] at hx
  have hp := F.pos
  refine ⟨s/D,T.u b/D,T.v b/D,fun x => T.u x/D,fun x => T.v x/D,F,
    ⟨(lt_div_iff₀ hp).mpr F.large_s,(div_le_iff₀ hp).mpr F.small_s,
      ?_,div_nonneg ht hp.le,?_⟩,div_mul_cancel₀ _ hp.ne',?_,?_,?_,rfl,?_,?_,?_,rfl,?_⟩
  · field_simp
    linarith only [h₃]
  · field_simp
    linarith only [hx]
  · intro x y
    rw [T.metric]
    dsimp [sqDiff]
    field_simp
  · rw [T.left,F.main]; ring
  · rw [T.right,F.main]; ring
  · rw [h₁,neg_div]
  · rw [T.start,zero_div]
  · rw [T.finish,zero_div]
  · rw [h₂]

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma flip : FlatPlane X D s t c d a b R M H (fun x => -U x) V :=
  ⟨F.toFlatFour.flip,F.shape,F.size_s,fun x y => by rw [← F.distance];unfold sqDiff;ring,
    by rw [F.uc],by rw [F.ua,neg_neg],by rw [F.ud,neg_neg],by rw [F.ub],
    F.vc0,F.va0,F.vdH,F.vbH⟩

lemma distA (x : Pt) : flatA R (U x) (V x)*D^2 = dist x a^2 := by
  rw [← F.distance,F.ua,F.va0]; unfold sqDiff flatA;ring

lemma distC (x : Pt) : flatA R (-U x) (V x)*D^2 = dist x c^2 := by
  rw [← F.distance,F.uc,F.vc0]; unfold sqDiff flatA;ring

lemma distD (x : Pt) : flatD M H (U x) (V x)*D^2 = dist x d^2 := by
  rw [← F.distance,F.ud,F.vdH]; unfold sqDiff flatD;ring

lemma distB (x : Pt) : flatD M H (-U x) (V x)*D^2 = dist x b^2 := by
  rw [← F.distance,F.ub,F.vbH]; unfold sqDiff flatD;ring

lemma short_of {k : ℝ} (h : k * D^2 = dist x y^2) (hk : dist x y ≤ t) :
    k ≤ 0.58^2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos F.pos)
  rw [← mul_pow,h]
  exact sq_cap (hk.trans F.small_t)

lemma mid_of {k : ℝ} (h : k * D^2 = dist x y^2) (hk : dist x y = s) :
    k = R^2 := by
  apply mul_right_cancel₀ (sq_pos_of_pos F.pos).ne'
  rw [← mul_pow,h,hk,F.size_s]

lemma far_of {k : ℝ} (h : k * D^2 = dist x y^2) (hk : dist x y = D) :
    k = 1 := by
  apply mul_right_cancel₀ (sq_pos_of_pos F.pos).ne'
  rw [h,hk,one_mul]

lemma wide_of {k : ℝ} (h : k * D^2 = dist x y^2) (hx : x ∈ X) (hy : y ∈ X) :
    k ≤ 1 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos F.pos)
  rw [h,one_mul]
  exact sq_cap (F.bound _ hx _ hy)

lemma identify (hx : x ∈ X) (hy : y ∈ X) (h : sqDiff (U x) (V x) (U y) (V y) ≤ 0.18^2) :
    x = y := by
  by_contra hn
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg D)
  rw [F.distance,← mul_pow] at hh
  exact (F.sep hx hy hn).not_ge ((sq_le_sq₀ dist_nonneg (by linarith only [F.pos])).mp hh)

end FlatPlane
end
end

section
variable {R M H i j u v : ℝ}

section
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma pos : 0 < R := by linarith only [F.lower]
lemma balance : M^2+H^2 = 1/2+R^2/4 := by linarith only [F.width,F.metric]
lemma R₂ : 0.7512^2 ≤ R^2 ∧ R^2 ≤ 0.79^2 :=
  ⟨(sq_le_sq₀ (by norm_num) F.pos.le).mpr F.lower.le,
    (sq_le_sq₀ F.pos.le (by norm_num)).mpr F.upper⟩
lemma lowM : 0.2375 ≤ M := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.width,F.upper,F.R₂.2]
lemma highM : M ≤ 0.2901 := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.width,F.lower,F.R₂.1]
lemma lowH : 0.746 ≤ H := by
  apply (sq_le_sq₀ (by norm_num) F.high).mp
  linarith only [F.balance,F.R₂.1,(sq_le_sq₀ (by linarith only [F.lowM]) (by norm_num)).mpr F.highM]
lemma highH : H ≤ 0.775 := by
  apply (sq_le_sq₀ F.high (by norm_num)).mp
  linarith only [F.balance,F.R₂.2,(sq_le_sq₀ (by norm_num) (by linarith only [F.lowM])).mpr F.lowM]
lemma height : H ≤ R := by
  apply (sq_le_sq₀ F.high F.pos.le).mp
  linarith only [F.balance,F.width,sq_nonneg (R/2-M)]
lemma slope : 1.29-1.335*R ≤ M := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.width,sq_nonneg (1.67*R-1.29)]
lemma roof : H ≤ 0.75*R+0.19 := by
  apply (sq_le_sq₀ F.high (by linarith only [F.pos])).mp
  linarith only [F.balance,(sq_le_sq₀ (by linarith only [F.upper])
    (by linarith only [F.lowM])).mpr F.slope,sq_nonneg (R-0.75),F.lower,F.upper]

lemma slope_sum :
    0.255*(R-2*M)+0.9*H < R^2+0.1636 := by
  linarith only [F.slope,F.roof,sq_nonneg (R-0.805425)]

lemma gap_side (ha : flatA R i j = R^2) (hc : flatA R (-i) j ≤ 0.58^2) :
    0.151 ≤ i ∧ R-0.61 ≤ i := by
  unfold flatA at ha hc
  constructor <;> apply le_of_mul_le_mul_left _ F.pos
  · linarith only [ha,hc,sq_nonneg (R-0.7512),F.lower]
  linarith only [ha,hc,mul_nonneg (show 0 ≤ R-0.7512 by linarith only [F.lower])
    (show 0 ≤ 0.79-R by linarith only [F.upper]),F.lower,F.upper]

lemma narrow (ha : flatA R i j = R^2) (hc : flatA R (-i) j ≤ 0.58^2)
    (hd : flatD M H i j ≤ 0.58^2) :
    (0.151 ≤ i ∧ i ≤ 0.255) ∧ (0.45 ≤ j ∧ j ≤ 0.55) := by
  have h := (F.gap_side ha hc).1
  unfold flatA at ha hc
  unfold flatD at hd
  have ht : i + 0.7*j ≤ 0.721*R := by
    by_contra! he
    have hx : 1.221*R < i+R/2+0.7*j := by linarith only [he]
    linarith only [ha,sq_pos_of_pos F.pos,sq_nonneg (0.7*(i+R/2)-j),
      (sq_lt_sq₀ (by linarith only [F.pos]) (by linarith only [hx,F.pos])).mpr hx]
  have hj : 0.45 ≤ j := by
    by_contra! hj
    have hi : i ≤ 0.255+0.7*(0.45-j) := by linarith only [F.upper,ht]
    linarith only [F.slope_sum,ha,hd,F.balance,
      mul_le_mul_of_nonneg_left hi (show 0 ≤ R-2*M by linarith only [F.lower,F.highM]),
      mul_nonneg (show 0 ≤ 2*H-0.7*(R-2*M) by linarith only [F.lowH,F.lowM,F.upper])
        (sub_nonneg.mpr hj.le)]
  refine ⟨⟨h,by linarith only [ht,hj,F.upper]⟩,hj,(sq_le_sq₀
    (by linarith only [hj]) (by norm_num)).mp ?_⟩
  linarith only [ha,hc,F.R₂.2,(sq_le_sq₀ (by norm_num) (by linarith only [h])).mpr h]

lemma exclude_right (ha : flatA R (-i) j ≤ 0.58^2) (hd : flatD M H i j ≤ 0.58^2)
    (hb : flatD M H (-i) j = R^2) : False := by
  unfold flatA at ha
  unfold flatD at hd hb
  have h : i ≤ -0.196 := by
    apply le_of_mul_le_mul_left _ (show 0 < M by linarith only [F.lowM])
    linarith only [hd,hb,F.R₂.1,F.highM]
  have h₁ : 0.16 ≤ j := by
    by_contra! k
    linarith only [hd,sq_nonneg (i+M),sq_nonneg (j-H+0.586),F.lowH,k]
  linarith only [ha,sq_nonneg (-i+R/2-0.571),sq_nonneg (j-0.16),F.lower,h,h₁]

end FlatShape
end

section
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma span : R*(R+2*M) = 1 := by linarith only [F.width]

lemma upper_span : R+2*M ≤ 1.33121 := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.span,F.lower]

lemma lower_span : 1.2658 ≤ R+2*M := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.span,F.upper]

lemma secant :
    R^2 ≤ (0.7512+0.79)*R-0.7512*0.79 ∧
    (R+2*M)^2 ≤ (1.33121+1.2658)*(R+2*M)-1.33121*1.2658 ∧
    R+(0.7512*0.79)*(R+2*M) ≤ 0.7512+0.79 := by
  have h := mul_nonneg (sub_nonneg.mpr F.lower.le) (sub_nonneg.mpr F.upper)
  constructor
  · linarith only [h]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr F.lower_span) (sub_nonneg.mpr F.upper_span)]
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [F.span,h]

lemma tangent (u : ℝ) : 2*u-R ≤ u^2*(R+2*M) := by
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [sq_nonneg (R-u),congrArg (fun x => u^2*x) F.span]

lemma short_pos (ha : flatA R i j = 1) (hd : flatD M H i j = R^2)
    (hc : flatA R (-i) j = (2*M)^2) :
    (0.44 ≤ i ∧ i ≤ 0.49) ∧ (0.465 ≤ j ∧ j ≤ 0.58) := by
  unfold flatA at ha hc
  unfold flatD at hd
  have h : 2*R*i+R^2+(R+2*M)^2 = 3 := by linarith only [ha,hc,F.width]
  obtain ⟨h₁,h₂,h₃⟩ := F.secant
  have hl : 0.44 ≤ i := by
    apply le_of_mul_le_mul_left _ F.pos
    linarith only [h,h₁,h₂,h₃,F.lower]
  have hu : i ≤ 0.49 := by
    apply le_of_mul_le_mul_left _ F.pos
    linarith only [h,F.upper,F.tangent 0.79,sq_nonneg (R-0.79),sq_nonneg (R+2*M-1.2658)]
  have hp : 0 < j := by
    by_contra! hj
    linarith only [hd,F.R₂.2,sq_nonneg (i+M-0.67),sq_nonneg (j-H+0.74),hl,F.lowM,hj,F.lowH]
  refine ⟨⟨hl,hu⟩,(sq_le_sq₀ (by norm_num) hp.le).mp ?_,(sq_le_sq₀ hp.le (by norm_num)).mp ?_⟩
  · have hk : i+R/2 ≤ 0.885 := by linarith only [hu,F.upper]
    linarith only [ha,(sq_le_sq₀ (by linarith only [hl,F.lower]) (by norm_num)).mpr hk]
  linarith only [ha,sq_nonneg (i+R/2-0.8156),hl,F.lower]

set_option maxHeartbeats 700000 in
lemma tall_eq (ha : flatA R i j = 1) (hd : flatD M H i j = 1) :
    4*R^2*i^2+2*R*i+R^2+(R+2*M)^2 = 4 := by
  unfold flatA at ha
  unfold flatD at hd
  have h : 2*H*j = 1/2-(R-2*M)*i := by linarith only [ha,hd,F.balance]
  have h₁ : 4*H^2+(R-2*M)^2 = 4*R^2 := by linarith only [F.metric,F.width]
  have h₂ : 4*H^2*R-(R-2*M) = 2*R := by
    linarith only [congrArg (fun x => R*x) F.metric,congrArg (fun x => (R+2*M)*x) F.span]
  have h₃ : 1/4+H^2*(R^2-4) = R^2+(R+2*M)^2-4 := by
    linarith only [congrArg (fun x => x^2) F.span,congrArg (fun x => (R^2-4)*x) F.metric]
  linarith only [congrArg (fun x => x^2) h,congrArg (fun x => i^2*x) h₁,
    congrArg (fun x => i*x) h₂,h₃,congrArg (fun x => H^2*x) ha]

lemma tall_pos (ha : flatA R i j = 1) (hd : flatD M H i j = 1)
    (hb : flatD M H (-i) j ≤ 1) :
    (0.58 ≤ i ∧ i ≤ 0.59) ∧ (0.19 ≤ j ∧ j ≤ 0.28) := by
  have he := F.tall_eq ha hd
  unfold flatA at ha
  unfold flatD at hd hb
  have hi : 0 ≤ i := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < M by linarith only [F.lowM])
    linarith only [hd,hb]
  have hl : 0.58 ≤ i := by
    by_contra! k
    obtain ⟨h₁,h₂,h₃⟩ := F.secant
    linarith only [he,h₁,h₂,h₃,F.upper,mul_lt_mul_of_pos_left k F.pos,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hi (by norm_num)).mpr k.le) (sq_nonneg R)]
  have hu : i ≤ 0.59 := by
    by_contra! k
    linarith only [he,F.tangent 0.75,sq_nonneg (R-0.75),sq_nonneg (R+2*M-1.33),F.lower,
      mul_lt_mul_of_pos_left k F.pos,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by norm_num) hi).mpr k.le) (sq_nonneg R)]
  have h : 2*H*j = 1/2-(R-2*M)*i := by linarith only [ha,hd,F.balance]
  have h₀ : 0 < H := by linarith only [F.lowH]
  refine ⟨⟨hl,hu⟩,le_of_mul_le_mul_left ?_ h₀,le_of_mul_le_mul_left ?_ h₀⟩
  · linarith only [h,F.highH,mul_le_mul (show R-2*M ≤ 0.315 by linarith only [F.upper,F.lowM])
      hu hi (by norm_num)]
  linarith only [h,F.lowH,mul_le_mul (show 0.171 ≤ R-2*M by linarith only [F.lower,F.highM])
    hl (by norm_num) (by linarith only [F.lower,F.highM])]

end FlatShape
end

section
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma no_tall (ha : flatA R i j = R^2) (hc : flatA R (-i) j ≤ 0.58^2)
    (hd : flatD M H i j ≤ 0.58^2) (hu : 0.58 ≤ u) (hv : v ≤ 0.28) :
    R^2 < sqDiff i j (-u) v := by
  obtain ⟨⟨hi,_⟩,hj,_⟩ := F.narrow ha hc hd
  have hi' := (F.gap_side ha hc).2
  unfold sqDiff
  by_cases h : R-0.59 ≤ i
  · have hl : R-0.01 ≤ i- -u := by linarith only [hu,h]
    linarith only [(sq_le_sq₀ (by linarith only [F.lower]) (by linarith only [hi,hu])).mpr hl,
      sq_nonneg (j-v-0.17),hj,hv,F.upper]
  have hx : i+R/2 ≤ 1.5*R-0.59 := by linarith only [not_le.mp h]
  have hk : 0.5 ≤ j := by
    unfold flatA at ha
    apply (sq_le_sq₀ (by norm_num) (by linarith only [hj])).mp
    linarith only [ha,(sq_le_sq₀ (by linarith only [hi,F.lower])
      (by linarith only [F.lower])).mpr hx,F.secant.1,F.upper,F.lower]
  have hl : R-0.03 ≤ i- -u := by linarith only [hi',hu]
  linarith only [(sq_le_sq₀ (by linarith only [F.lower]) (by linarith only [hi,hu])).mpr hl,
    sq_nonneg (j-v-0.22),hk,hv,F.upper]

lemma core_u (ha : flatA R i j ≤ 0.58^2) (hd : flatD M H i j ≤ 0.58^2) :
    i ≤ 0.115 := by
  unfold flatA at ha
  unfold flatD at hd
  linarith only [ha,hd,sq_nonneg (i+R/2-0.495),sq_nonneg (j-0.32),
    sq_nonneg (i+M-0.385),sq_nonneg (j-H+0.43),F.lowH,F.slope,F.upper]

lemma core (ha : flatA R i j ≤ 0.58^2) (hc : flatA R (-i) j ≤ 0.58^2)
    (hd : flatD M H i j ≤ 0.58^2) (hb : flatD M H (-i) j ≤ 0.58^2) :
    (-0.115 ≤ i ∧ i ≤ 0.115) ∧ (0.216 ≤ j ∧ j ≤ 0.445) := by
  refine ⟨⟨neg_le.mp (F.core_u hc hb),F.core_u ha hd⟩,?_⟩
  unfold flatA at ha hc
  unfold flatD at hd hb
  constructor
  · linarith only [hd,hb,sq_nonneg i,sq_nonneg (j-H+0.53),sq_nonneg (M-0.2375),
      F.lowM,F.lowH]
  linarith only [ha,hc,F.R₂.1,sq_nonneg i,sq_nonneg (j-0.445)]

lemma center_A {L : ℝ} (ha : flatA R i j = L) (hc : flatA R (-i) j = L) :
    i = 0 ∧ j^2+R^2/4 = L := by
  unfold flatA at ha hc
  have he : i = 0 := by
    apply mul_left_cancel₀ F.pos.ne'
    linarith only [ha,hc]
  rw [he] at ha
  exact ⟨he,by linarith only [ha]⟩

lemma center_B {L : ℝ} (hb : flatD M H (-i) j = L) (hd : flatD M H i j = L) :
    i = 0 ∧ (j-H)^2+M^2 = L := by
  unfold flatD at hd hb
  have he : i = 0 := by
    apply mul_left_cancel₀ (show 0 < M by linarith only [F.lowM]).ne'
    linarith only [hd,hb]
  rw [he] at hd
  exact ⟨he,by linarith only [hd]⟩

lemma upper_axis (ha : flatA R i j = 1) (hc : flatA R (-i) j = 1)
    (hd : flatD M H i j ≤ 1) : i = 0 ∧ 0.91 ≤ j ∧ j ≤ 0.93 := by
  obtain ⟨rfl,h⟩ := F.center_A ha hc
  unfold flatD at hd
  have hj : 0 ≤ j := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,hd]
  exact ⟨rfl,(sq_le_sq₀ (by norm_num) hj).mp (by linarith only [h,F.R₂.2]),
    (sq_le_sq₀ hj (by norm_num)).mp (by linarith only [h,F.R₂.1])⟩

lemma lower_axis (hb : flatD M H (-i) j = 1) (hd : flatD M H i j = 1)
    (ha : flatA R i j ≤ 1) : i = 0 ∧ -0.22 ≤ j ∧ j ≤ -0.193 := by
  obtain ⟨rfl,h⟩ := F.center_B hb hd
  unfold flatA at ha
  have hj : j ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,ha,sq_nonneg (H-0.746),F.lowH,F.R₂.2]
  have h₀ := sub_nonneg.mpr hj
  refine ⟨rfl,?_,?_⟩
  · have hh : H-j ≤ H+0.22 := by
      apply (sq_le_sq₀ h₀ (by linarith only [F.lowH])).mp
      linarith only [F.balance,h,F.lowH,F.R₂.1]
    linarith only [hh]
  have hh : H+0.193 ≤ H-j := by
    apply (sq_le_sq₀ (by linarith only [F.lowH]) h₀).mp
    linarith only [F.balance,h,F.highH,F.R₂.2]
  linarith only [hh]

end FlatShape
end
end

section
lemma equal_triangle_x {R x y a b : ℝ} (hr : 0 < R) (ha : a^2+b^2=R^2)
    (hx : x^2+y^2=R^2) (hy : (x-a)^2+(y-b)^2=R^2) : (2*x-a)^2=3*b^2 := by
  have h : 2*b*y = R^2-2*a*x := by linarith only [ha,hx,hy]
  apply mul_left_cancel₀ (sq_pos_of_pos hr).ne'
  linarith only [congrArg (fun u => u^2) h,congrArg (fun u => b^2*u) hx,
    congrArg (fun u => x^2*u) ha,congrArg (fun u => R^2*u) ha]

variable {R M H i j u v : ℝ}
namespace FlatShape
variable (F : FlatShape R M H)
include F

lemma ac_height (ha : flatA R i j = R^2) (hc : flatA R (-i) j = R^2)
    (hd : flatD M H i j ≤ 1) : 0.65 ≤ j := by
  obtain ⟨rfl,h⟩ := F.center_A ha hc
  unfold flatD at hd
  have hj : 0 ≤ j := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,hd,F.R₂.1]
  exact (sq_le_sq₀ (by norm_num) hj).mp (by linarith only [F.R₂.1,h])

lemma bd_height (hb : flatD M H (-i) j = R^2) (hd : flatD M H i j = R^2)
    (ha : flatA R i j ≤ 1) : i = 0 ∧ 0 < j ∧ j ≤ 0.06 := by
  obtain ⟨rfl,h⟩ := F.center_B hb hd
  unfold flatA at ha
  have hj : j ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < H by linarith only [F.lowH])
    linarith only [F.balance,h,ha,sq_nonneg (H-0.746),F.lowH,F.R₂.1]
  have h₀ := sub_nonneg.mpr hj
  have h₁ : H-j < H := (sq_lt_sq₀ h₀ F.high).mp (by linarith only [F.balance,h,F.R₂.2])
  have h₂ : H-0.06 ≤ H-j := by
    apply (sq_le_sq₀ (by linarith only [F.lowH]) h₀).mp
    linarith only [F.balance,h,F.lowH,F.R₂.1]
  exact ⟨rfl,by linarith only [h₁],by linarith only [h₂]⟩

lemma ad_width (ha : flatA R i j = R^2) (hd : flatD M H i j = R^2)
    (hc : flatA R (-i) j ≤ R^2) : 0.3 ≤ i := by
  unfold flatA at ha hc
  unfold flatD at hd
  have h := equal_triangle_x F.pos (a:=R/2-M) (b:=H) (by linarith only [F.width,F.metric])
    ha (by linarith only [hd])
  have hi : 0 ≤ i := by
    apply nonneg_of_mul_nonneg_left _ F.pos
    linarith only [ha,hc]
  have hh : 1.29 ≤ 2*(i+R/2)-(R/2-M) := by
    apply (sq_le_sq₀ (by norm_num) (by linarith only [hi,F.lower,F.lowM])).mp
    linarith only [h,(sq_le_sq₀ (by norm_num) F.high).mpr F.lowH]
  linarith only [hh,F.upper,F.highM]

end FlatShape
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}

section
lemma Top.triangle_cover (T : Top X D s) (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hc : c ∈ active X D) (hab : dist a b = D) (hac : s ≤ dist a c) (hbc : s ≤ dist b c)
    (hx' : x ∈ active X D) (hxc : x ≠ c) :
    dist a x = D ∨ dist b x = D ∨ dist c x = D := by
  have hn := ne_of_length hab T.pos
  have na := dist_pos.mp (T.positive.trans_le hac)
  have nb := dist_pos.mp (T.positive.trans_le hbc)
  obtain ⟨e,he,h⟩ := dir_of_ne (T.held.general ha hb hc hn na nb)
  have h : Spin e a b c := h
  by_contra! hh
  obtain ⟨hax,hbx,hcx⟩ := hh
  have na : a ≠ x := by rintro rfl;exact hbx ((dist_comm _ _).trans hab)
  have nb : b ≠ x := by rintro rfl;exact hax hab
  have h₁ := T.short_sector ha hb hc hx' he h na nb
    (hac.trans_eq (dist_comm _ _)) (hbc.trans_eq (dist_comm _ _)) hcx
  have h₂ := T.short_sector hb hc ha hx' he h.rot nb (Ne.symm hxc)
    (T.gap.le.trans_eq hab.symm) hac hax
  have h₃ := T.short_sector hc ha hb hx' he h.rot.rot (Ne.symm hxc) na hbc
    (T.gap.le.trans_eq (hab.symm.trans (dist_comm _ _))) hbx
  exact h₂.skew (T.held.mid_spin ha hb hx' hc h₁ h₃.rot)

def quadPts (a b c d : Pt) : Finset Pt := {a,b,c,d}
def quadNew (X : Finset Pt) (D : ℝ) (a b c d : Pt) := active X D \ quadPts a b c d

lemma quad_sub : quadNew X D a b c d ⊆ active X D := sdiff_subset
lemma quad_X : quadNew X D a b c d ⊆ X := quad_sub.trans active_sub
lemma quad_rev (hx : x ∈ quadNew X D a b c d) : x ∈ quadNew X D c d a b := by
  simp only [quadNew,quadPts,mem_sdiff,mem_insert,mem_singleton] at hx ⊢
  tauto

namespace FlatFour
variable (F : FlatFour X D s t a b c d)
include F

lemma aV : a ∈ active X D := mem_pin F.ha F.hb F.ab
lemma bV : b ∈ active X D := mem_pin' F.ha F.hb F.ab
lemma cV : c ∈ active X D := F.flip.aV
lemma dV : d ∈ active X D := F.flip.bV

lemma base_sub : quadPts a b c d ⊆ active X D :=
  insert_subset F.aV (insert_subset F.bV (insert_subset F.cV (singleton_subset_iff.mpr F.dV)))

lemma base_size : (quadPts a b c d).card = 4 := by
  have h₁ := ne_of_length F.ab F.pos
  have h₂ := ne_of_length F.cd F.pos
  simp [quadPts,h₁,h₂,F.ac,F.ad,F.bc,F.bd]

lemma base_mult (r : ℝ) (hr : 0 < r) :
    distMult (quadPts a b c d) r =
    (if D=r then 1 else 0) + (if s=r then 1 else 0) +
      (if dist b d=r then 1 else 0) + (if D=r then 1 else 0) +
      (if s=r then 1 else 0) + (if s=r then 1 else 0) := by
  have hn : a ∉ ({b,c,d} : Finset Pt) := by simp [ne_of_length F.ab F.pos,F.ac,F.ad]
  have hm : b ∉ ({c,d} : Finset Pt) := by simp [F.bc,F.bd]
  have hk : c ∉ ({d} : Finset Pt) := by simp [ne_of_length F.cd F.pos]
  have h : distMult {d} r = 0 := empty_mult hr (by simp [hr.ne])
  unfold quadPts
  rw [mult_insert_sum hn hr,mult_insert_sum hm hr,mult_insert_sum hk hr,h]
  simp only [sum_insert hm,sum_insert hk,sum_singleton,F.ab,F.cd,F.main,F.left,F.right]
  omega

lemma base_D : distMult (quadPts a b c d) D = 2 := by
  rw [F.base_mult D F.pos]
  simp [F.gap.ne,(F.short.trans_lt (F.lt.trans F.gap)).ne]

lemma base_s : distMult (quadPts a b c d) s = 3 := by
  rw [F.base_mult s F.positive]
  simp [F.gap.ne',(F.short.trans_lt F.lt).ne]

lemma exclude_a (hx : x ∈ quadNew X D a b c d) : dist x a ≠ s := by
  intro h
  have k : ({c,d} : Finset Pt) ⊆ shell (active X D) a s :=
    insert_subset (mem_shell.mpr ⟨F.cV,F.main⟩)
      (singleton_subset_iff.mpr (mem_shell.mpr ⟨F.dV,F.left⟩))
  have e := eq_of_subset_of_card_le k ((F.two F.positive F.gap F.aV).trans_eq
    (card_pair (ne_of_length F.cd F.pos)).symm)
  have h' : x ∈ ({c,d} : Finset Pt) := e.symm ▸ mem_shell.mpr ⟨quad_sub hx,(dist_comm _ _).trans h⟩
  exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_insert_of_mem h'))

lemma cover (hx : x ∈ quadNew X D a b c d) :
    dist x a = D ∨ dist x c = D ∨ (dist x b = D ∧ dist x d = D) := by
  have h := (mem_sdiff.mp hx).2
  simp only [quadPts,mem_insert,mem_singleton,not_or] at h
  have k := F.triangle_cover F.aV F.bV F.cV F.ab F.main.ge F.right.ge (quad_sub hx) h.2.2.1
  have k' := F.triangle_cover F.cV F.dV F.aV F.cd F.flip.main.ge F.flip.right.ge (quad_sub hx) h.1
  rw [dist_comm x a,dist_comm x b,dist_comm x c,dist_comm x d]
  tauto

lemma extra_step (hx : x ∈ quadNew X D a b c d) (hxa : dist x a = D)
    (hxc : dist x c ≠ D) (hxd : dist x d ≠ D) : dist x d = s := by
  have hl := F.cap _ (quad_X hx) _ F.hc hxc
  exact (F.tight F.ha (quad_X hx) F.hd F.hc ((dist_comm _ _).trans hxa) ((dist_comm _ _).trans F.cd)
    F.left.le F.main.le (F.cap _ (quad_X hx) _ F.hd hxd)
    (F.cap_t (quad_X hx) F.hc (hl.lt_of_ne (F.flip.exclude_a (quad_rev hx))))).2.2

end FlatFour
end

section
def flatJoin (X : Finset Pt) (D : ℝ) (a b c d : Pt) :=
  heavy (quadNew X D a b c d) (quadPts a b c d) D

def flatLeaf (X : Finset Pt) (D s : ℝ) (a b c d : Pt) :=
  (quadNew X D a b c d).filter fun x => dist x a = D ∧ dist x c ≠ D ∧ dist x d = s

lemma quad_flip : quadPts c d a b = quadPts a b c d := by
  ext x
  simp only [quadPts,mem_insert,mem_singleton]
  tauto

lemma join_flip (hx : x ∈ flatJoin X D a b c d) : x ∈ flatJoin X D c d a b :=
  mem_heavy.mpr ⟨quad_rev (heavy_sub hx),by rw [quad_flip];exact (mem_heavy.mp hx).2⟩

lemma flatLeaf_sub : flatLeaf X D s a b c d ⊆ quadNew X D a b c d := filter_subset _ _

lemma two_in_shell {r : ℝ} (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b)
    (hxa : dist x a = r) (hxb : dist x b = r) : 2 ≤ (shell C x r).card :=
  one_lt_card.mpr ⟨a,mem_shell.mpr ⟨ha,hxa⟩,b,mem_shell.mpr ⟨hb,hxb⟩,hn⟩

namespace FlatFour
variable (F : FlatFour X D s t a b c d)
include F

lemma joins : (flatJoin X D a b c d).card ≤ 1 := by
  let E := quadNew X D a b c d
  let A := quadPts a b c d
  have h (x) (hx : x ∈ E) : 1+(if x ∈ flatJoin X D a b c d then 1 else 0) ≤
      (shell A x D).card := by
    split
    · rename_i hi
      exact (mem_heavy.mp hi).2
    apply card_pos.mpr
    rcases F.cover hx with k|k|k
    · exact ⟨a,mem_shell.mpr ⟨by simp [A,quadPts],k⟩⟩
    · exact ⟨c,mem_shell.mpr ⟨by simp [A,quadPts],k⟩⟩
    exact ⟨b,mem_shell.mpr ⟨by simp [A,quadPts],k.1⟩⟩
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,sum_flag (show flatJoin X D a b c d ⊆ E from heavy_sub)] at k
  change E.card + _ ≤ betweenCount E A D at k
  have h₁ := split_mult F.base_sub F.pos
  rw [F.base_D,between_comm (quadPts a b c d)] at h₁
  have h₂ := F.toBad.forest.strict F.pos (show active X D ⊆ X from active_sub) ⟨a,F.aV⟩
  have h₃ := card_sdiff_add_card_eq_card F.base_sub
  rw [F.base_size] at h₃
  unfold E A quadNew at k
  omega

lemma classify (hx : x ∈ quadNew X D a b c d) :
    x ∈ flatLeaf X D s a b c d ∨ x ∈ flatLeaf X D s c d a b ∨ x ∈ flatJoin X D a b c d := by
  by_cases hxa : dist x a = D
  · by_cases hxc : dist x c = D
    · exact .inr (.inr (mem_heavy.mpr ⟨hx,
        two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.ac hxa hxc⟩))
    by_cases hxd : dist x d = D
    · exact .inr (.inr (mem_heavy.mpr ⟨hx,
        two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.ad hxa hxd⟩))
    exact .inl (mem_filter.mpr ⟨hx,hxa,hxc,F.extra_step hx hxa hxc hxd⟩)
  by_cases hxc : dist x c = D
  · by_cases hxb : dist x b = D
    · exact .inr (.inr (mem_heavy.mpr ⟨hx,
        two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.bc.symm hxc hxb⟩))
    exact .inr (.inl (mem_filter.mpr ⟨quad_rev hx,hxc,hxa,F.flip.extra_step (quad_rev hx) hxc hxa hxb⟩))
  obtain ⟨hxb,hxd⟩ := ((F.cover hx).resolve_left hxa).resolve_left hxc
  exact .inr (.inr (mem_heavy.mpr ⟨hx,
    two_in_shell (by simp [quadPts]) (by simp [quadPts]) F.bd hxb hxd⟩))

set_option maxHeartbeats 500000 in
lemma joined_cases (hx : x ∈ flatJoin X D a b c d) :
    (dist x b = D ∧ dist x d = D) ∨ (dist x a = D ∧ dist x c = D) ∨
    (dist x a = D ∧ dist x d = D) ∨ (dist x c = D ∧ dist x b = D) := by
  obtain ⟨hx,h⟩ := mem_heavy.mp hx
  have m : ∀ y ∈ shell (quadPts a b c d) x D,
      (y=a ∧ dist x a = D) ∨ (y=b ∧ dist x b = D) ∨
      (y=c ∧ dist x c = D) ∨ (y=d ∧ dist x d = D) := by
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    simp only [quadPts,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> tauto
  obtain ⟨y,hy,z,hz,hn⟩ := one_lt_card.mp h
  have h₁ : dist x a = D → dist x b = D → False := fun k k' =>
    F.no_triangle (quad_X hx) F.ha F.hb k k' F.ab
  have h₂ : dist x c = D → dist x d = D → False := fun k k' =>
    F.no_triangle (quad_X hx) F.hc F.hd k k' F.cd
  rcases m y hy with ⟨rfl,hy'⟩|⟨rfl,hy'⟩|⟨rfl,hy'⟩|⟨rfl,hy'⟩ <;>
    rcases m z hz with ⟨rfl,hz'⟩|⟨rfl,hz'⟩|⟨rfl,hz'⟩|⟨rfl,hz'⟩
  · exact (hn rfl).elim
  · exact (h₁ hy' hz').elim
  · exact .inr <| .inl ⟨hy',hz'⟩
  · exact .inr <| .inr <| .inl ⟨hy',hz'⟩
  · exact (h₁ hz' hy').elim
  · exact (hn rfl).elim
  · exact .inr <| .inr <| .inr ⟨hz',hy'⟩
  · exact .inl ⟨hy',hz'⟩
  · exact .inr <| .inl ⟨hz',hy'⟩
  · exact .inr <| .inr <| .inr ⟨hy',hz'⟩
  · exact (hn rfl).elim
  · exact (h₂ hy' hz').elim
  · exact .inr <| .inr <| .inl ⟨hz',hy'⟩
  · exact .inl ⟨hz',hy'⟩
  · exact (h₂ hz' hy').elim
  · exact (hn rfl).elim

end FlatFour
end
end

section
abbrev Cell (i j a b c d : ℝ) := (a ≤ i ∧ i ≤ b) ∧ (c ≤ j ∧ j ≤ d)

abbrev leafCell (i j : ℝ) := Cell i j 0.44 0.49 0.465 0.58
abbrev tallCell (i j : ℝ) := Cell i j 0.58 0.59 0.19 0.28
abbrev topCell (i j : ℝ) := Cell i j 0 0 0.91 0.93
abbrev lowCell (i j : ℝ) := Cell i j 0 0 (-0.22) (-0.193)
abbrev sideCell (i j : ℝ) := Cell i j 0.151 0.255 0.45 0.55
abbrev coreCell (i j : ℝ) := Cell i j (-0.115) 0.115 0.216 0.445
abbrev pinCell (i j : ℝ) := Cell i j 0.2375 0.2901 0.746 0.775

section

variable {i j x y a b c d p q u v t : ℝ}

lemma flip_cell (h : Cell (-i) j a b c d) : Cell i j (-b) (-a) c d :=
  ⟨⟨neg_le.mp h.1.2,le_neg.mp h.1.1⟩,h.2⟩

def cellHigh (a b p q : ℝ) := (max (b-p) (q-a))^2
def cellLow (a b p q : ℝ) := (max (max (a-q) (p-b)) 0)^2

lemma cell_high_one (hi : a ≤ i ∧ i ≤ b) (hx : p ≤ x ∧ x ≤ q) :
    (i-x)^2 ≤ cellHigh a b p q := by
  rw [← sq_abs]
  have h : |i-x| ≤ max (b-p) (q-a) := by
    apply abs_le.mpr
    constructor
    · linarith only [le_max_right (b-p) (q-a),hi.1,hx.2]
    exact (sub_le_sub hi.2 hx.1).trans (le_max_left _ _)
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h

lemma cell_low_one (hi : a ≤ i ∧ i ≤ b) (hx : p ≤ x ∧ x ≤ q) :
    cellLow a b p q ≤ (i-x)^2 := by
  rw [← sq_abs]
  apply (sq_le_sq₀ (le_max_right _ _) (abs_nonneg _)).mpr
  exact max_le (max_le ((sub_le_sub hi.1 hx.2).trans (le_abs_self _))
    (by linarith only [neg_le_abs (i-x),hi.2,hx.1])) (abs_nonneg _)

lemma cell_high (hi : Cell i j a b c d) (hx : Cell x y p q u v)
    (h : cellHigh a b p q + cellHigh c d u v ≤ t) : sqDiff i j x y ≤ t :=
  (add_le_add (cell_high_one hi.1 hx.1) (cell_high_one hi.2 hx.2)).trans h

lemma cell_low (hi : Cell i j a b c d) (hx : Cell x y p q u v)
    (h : t < cellLow a b p q + cellLow c d u v) : t < sqDiff i j x y :=
  h.trans_le (add_le_add (cell_low_one hi.1 hx.1) (cell_low_one hi.2 hx.2))

end
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma far_short (h : sqDiff (U x) (V x) (U y) (V y) ≤ 0.7512^2) : dist x y < s := by
  apply (sq_lt_sq₀ dist_nonneg F.positive.le).mp
  rw [← F.distance,← F.size_s,mul_pow]
  exact mul_lt_mul_of_pos_right (h.trans_lt
    ((sq_lt_sq₀ (by norm_num) F.shape.pos.le).mpr F.shape.lower)) (sq_pos_of_pos F.pos)

lemma far_long (h : 0.79^2 < sqDiff (U x) (V x) (U y) (V y)) : s < dist x y := by
  apply (sq_lt_sq₀ F.positive.le dist_nonneg).mp
  rw [← F.distance,← F.size_s,mul_pow]
  exact mul_lt_mul_of_pos_right (F.shape.R₂.2.trans_lt h) (sq_pos_of_pos F.pos)

lemma no_pair (hx : x ∈ X) (hy : y ∈ X)
    (h : 0.79^2 < sqDiff (U x) (V x) (U y) (V y))
    (k : sqDiff (U x) (V x) (U y) (V y) ≤ 0.99^2) : False := by
  have he : dist x y = D := Classical.byContradiction fun hn =>
    (F.far_long h).not_ge (F.cap _ hx _ hy hn)
  rw [F.far_of (F.distance _ _) he] at k
  norm_num at k

lemma b_box : pinCell (U b) (V b) := by
  rw [F.ub,F.vbH]
  exact ⟨⟨F.shape.lowM,F.shape.highM⟩,F.shape.lowH,F.shape.highH⟩

lemma leaf_box (hx : x ∈ flatLeaf X D s a b c d) : leafCell (U x) (V x) := by
  obtain ⟨hx,hxa,hxc,hxd⟩ := mem_filter.mp hx
  have hn : a ≠ d := F.ad
  have H' : PairedGap D s a d x c :=
    ⟨F.positive,F.gap,hn,(dist_comm _ _).trans hxa,(dist_comm _ _).trans F.cd,F.main,
      (dist_comm _ _).trans hxd,F.left.le,F.cap _ (quad_X hx) _ F.hc hxc⟩
  have h := H'.product
  rw [F.left,← F.product_eq] at h
  have k := mul_left_cancel₀ F.positive.ne' h
  refine F.shape.short_pos (F.far_of (F.distA _) hxa) (F.mid_of (F.distD _) hxd) ?_
  apply mul_right_cancel₀ (sq_pos_of_pos F.pos).ne'
  rw [F.distC,k,← F.distance,F.ub,F.ud,F.vbH,F.vdH]
  unfold sqDiff
  ring

lemma tall_box (hx : x ∈ X) (hxa : dist x a = D) (hxd : dist x d = D) :
    tallCell (U x) (V x) :=
  F.shape.tall_pos (F.far_of (F.distA _) hxa) (F.far_of (F.distD _) hxd)
    (F.wide_of (F.distB _) hx F.hb)

lemma top_box (hx : x ∈ X) (hxa : dist x a = D) (hxc : dist x c = D) :
    topCell (U x) (V x) := by
  obtain ⟨h,k⟩ := F.shape.upper_axis (F.far_of (F.distA _) hxa) (F.far_of (F.distC _) hxc)
    (F.wide_of (F.distD _) hx F.hd)
  exact ⟨⟨h.ge,h.le⟩,k⟩

lemma low_box (hx : x ∈ X) (hxb : dist x b = D) (hxd : dist x d = D) :
    lowCell (U x) (V x) := by
  obtain ⟨h,k⟩ := F.shape.lower_axis (F.far_of (F.distB _) hxb) (F.far_of (F.distD _) hxd)
    (F.wide_of (F.distA _) hx F.ha)
  exact ⟨⟨h.ge,h.le⟩,k⟩

end FlatPlane
end

end
end Erdos132.First
