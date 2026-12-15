import Mathlib
import Conjectures.Erdos.P132.Finite09
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
structure Inward (X C : Finset Pt) (D s t l : ℝ) (a x y : Pt) : Prop where
  ha : a ∈ arcEnds X C D s t
  hx : x ∈ rim X D s
  hy : y ∈ unused X D s
  fit : ∃ b c, Inset X C D s s a b c x
  xy : dist x y = l

def SeparatedEnds (X C : Finset Pt) (D s t l r : ℝ) :=
  ∀ ⦃a x y b u v⦄, Inward X C D s t l a x y → Inward X C D s t l b u v →
    a ≠ b → r < dist y v

def foot (X C : Finset Pt) (D s t l : ℝ) := linked (unused X D s) (endRim X C D s t) l

lemma foot_sub : foot X C D s t l ⊆ unused X D s := linked_sub

namespace Inward
variable (F : Inward X C D s t l a x y)
include F

lemma on_spoke (P : Spoke X C D s a b c) : Inset X C D s s a b c x := by
  obtain ⟨_,_,J⟩ := F.fit
  exact (P.must_mark (rim_subset F.hx) J.thin).1

lemma same (J : Inward X C D s t l a u v) : x = u := by
  obtain ⟨_,_,F⟩ := F.fit
  obtain ⟨_,_,J⟩ := J.fit
  exact F.unique J

lemma same_foot (K : HighAngle X C D s t l) (J : Inward X C D s t l a u v) : y = v := by
  rw [← F.same J] at J
  exact card_le_one.mp (K.rim_one F.hx) _ (mem_shell.mpr ⟨F.hy,F.xy⟩)
    _ (mem_shell.mpr ⟨J.hy,J.xy⟩)

end Inward

lemma inward_of_link (hx : x ∈ endRim X C D s t) (hy : y ∈ unused X D s) (he : dist y x = l) :
    ∃ a, Inward X C D s t l a x y := by
  obtain ⟨hx,a,ha,h⟩ := mem_filter.mp hx
  exact ⟨a,ha,hx,hy,h,(dist_comm _ _).trans he⟩

lemma inward_of_foot (hy : y ∈ foot X C D s t l) :
    ∃ a x, Inward X C D s t l a x y := by
  obtain ⟨hy,x,hx,e⟩ := mem_linked.mp hy
  obtain ⟨a,F⟩ := inward_of_link hx hy e
  exact ⟨a,x,F⟩

lemma SeparatedEnds.count (h : SeparatedEnds X C D s t l r) (hr : 0 ≤ r) :
    betweenCount (endRim X C D s t) (unused X D s) l ≤ (foot X C D s t l).card := by
  have hi (y) (hy : y ∈ foot X C D s t l) : (shell (endRim X C D s t) y l).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx u hu
    obtain ⟨a,F⟩ := inward_of_link (shell_sub hx) (foot_sub hy) (mem_shell.mp hx).2
    obtain ⟨b,J⟩ := inward_of_link (shell_sub hu) (foot_sub hy) (mem_shell.mp hu).2
    by_cases hn : a = b
    · subst b;exact F.same J
    exact ((h F J hn).not_ge ((dist_self _).le.trans hr)).elim
  rw [between_comm,between_restrict]
  unfold foot at hi ⊢
  simpa only [Nat.mul_one] using bound_between hi

lemma SeparatedEnds.pair (h : SeparatedEnds X C D s t l r) (K : HighAngle X C D s t l)
    (hy : y ∈ foot X C D s t l) (hv : v ∈ foot X C D s t l) (hn : y ≠ v) : r < dist y v := by
  obtain ⟨a,x,F⟩ := inward_of_foot hy
  obtain ⟨b,u,J⟩ := inward_of_foot hv
  exact h F J (by rintro rfl;exact hn (F.same_foot K J))

lemma HighAngle.foot_degree (K : HighAngle X C D s t l) (hy : y ∈ foot X C D s t l) :
    (shell (unused X D s) y l).card ≤ 4 := by
  obtain ⟨_,_,F⟩ := inward_of_foot hy
  exact K.M.outer_four unused_subset (rim_subset F.hx) (fun hx => (mem_sdiff.mp hx).2 F.hx)
    F.xy (K.rim_one F.hx)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β : ℝ}

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma foot_upper (h : ¬ LowAngle s t l) :
    betweenCount (endRim X C D s t) (unused X D s) l ≤ (arcEnds X C D s t).card := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  rw [← P.endRim_size P.H]
  exact K.short_rim_le endRim_sub

lemma distinct_budget (h : ¬ LowAngle s t l) (S : SeparatedEnds X C D s t l 0) :
    (arcEnds X C D s t).card + 6 ≤ 2*(fullArcs X C D s t).card := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  have N := P.net P.H P.M
  have := N.some_debt (foot_sub (C:=C) (t:=t) (l:=l)) (fun _ hx => K.foot_degree hx)
  have := N.total
  have := S.count le_rfl
  have := P.foot_upper h
  have := P.high_budget h
  omega

lemma independent_budget (h : ¬ LowAngle s t l) (S : SeparatedEnds X C D s t l r)
    (hr : l ≤ r) {k : ℕ} (hk : 2 ≤ k)
    (hb : ∀ x ∈ spare (unused X D s) l, (shell (foot X C D s t l) x l).card ≤ k) :
    (k+2)*(arcEnds X C D s t).card + 6*k ≤ 2*k*(fullArcs X C D s t).card := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  have N := P.net P.H P.M
  have hd := N.independent_debt hk foot_sub (fun _ hx => K.foot_degree hx)
    (fun _ hx _ hy he => (S.pair K hx hy (ne_of_length he P.M.pos)).not_ge (he.le.trans hr)) hb
  have ha := Nat.mul_le_mul_left (k+2) (S.count (P.M.pos.le.trans hr))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  have he := Nat.mul_le_mul_left j (P.foot_upper h)
  have ht := congrArg (fun n => k*n) N.total
  have hi := Nat.mul_le_mul_left k (P.high_budget h)
  subst k
  ring_nf at hd ha he ht hi ⊢
  omega

lemma no_near (h : ¬ LowAngle s t l) (S : SeparatedEnds X C D s t l l) :
    14 ≤ (arcEnds X C D s t).card := by
  have hh := P.independent_budget h S le_rfl (k:=5) (by decide) (by
    intro x hx
    exact (card_le_card (shell_mono foot_sub)).trans
      (Nat.le_of_lt_succ (mem_filter.mp hx).2))
  have := P.grows
  omega

lemma no_far (h : ¬ LowAngle s t l) (S : SeparatedEnds X C D s t l (2*l)) : False := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  have hh := P.independent_budget h S (by linarith only [P.M.pos]) (k:=2) le_rfl (by
    intro x _
    refine le_trans (card_le_one.mpr ?_) (by decide : 1 ≤ 2)
    intro y hy z hz
    by_contra hn
    have ht := S.pair K (shell_sub hy) (shell_sub hz) hn
    linarith only [ht,dist_triangle y x z,dist_comm y x,(mem_shell.mp hy).2,(mem_shell.mp hz).2])
  have := P.grows
  omega

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β : ℝ}
open Real

section
def angleError (α : ℝ) (p q a b c : Pt) :=
  (along p q c-along p q a)-cos α*(along p q b-along p q a)+sin α*(turn p q b-turn p q a)

lemma Spoke.angle_error (F : Spoke X C D s a b c)
    (h : 0 < turn a b c) (ha : opening C D a = α) (p q : Pt) :
    angleError α p q a b c = 0 := by
  have h₁ := bend_cos a b c
  have h₂ := bend_sin h.le
  rw [← F.angle,ha,F.ab,F.ac,← pow_two] at h₁ h₂
  have he : dist a b^2*(along p q c-along p q a) =
      along a b c*(along p q b-along p q a)-turn a b c*(turn p q b-turn p q a) := by
    simp only [dist_sq_pt,along,inner_pt,turn,det2,PiLp.sub_apply]
    ring
  rw [F.ab,← h₁,← h₂] at he
  apply mul_left_cancel₀ (sq_pos_of_pos F.pos).ne'
  unfold angleError
  linarith only [he]

lemma Walk.cancellation {f : ℕ → Pt} (A : Walk C f) (g : Pt → ℝ) (k : ℕ) :
    ∑ i ∈ range C.card, (g (f (i+k))-g (f i)) = 0 := by
  rw [sum_sub_distrib,roll (fun i => g (f i)) (fun i => by rw [A.period i]) k,sub_self]

lemma Walk.error_sum {f : ℕ → Pt} (A : Walk C f) (p q : Pt) (α : ℝ) (k : ℕ) :
    ∑ i ∈ range C.card, angleError α p q (f i) (f (i+k)) (f (i+(k+1))) = 0 := by
  unfold angleError
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    A.cancellation,A.cancellation,A.cancellation]
  ring

lemma Wheel.spoke_at (G : Wheel X C D s) {f : ℕ → Pt} (A : Walk C f) (i : ℕ) :
    Spoke X C D s (f i) (f (i+C.card/2)) (f (i+(C.card/2+1))) ∧
      0 < turn (f i) (f (i+C.card/2)) (f (i+(C.card/2+1))) := by
  have := G.seven
  refine ⟨⟨G,A.mem _,A.mem _,A.mem _,?_,G.step_D A i,?_⟩,A.order (by omega) (by omega) (by omega)⟩
  · rw [← add_assoc];exact (A.inc _).1
  have h := A.forward (j:=C.card/2+1) i (by omega) (by omega)
  exact (G.diam_iff (A.mem _) (A.mem _) h.1).mpr (Or.inr h.2)

lemma Wheel.last_angle (G : Wheel X C D s) (ha : a ∈ C) (hl : 0 < α) (hr : α < π/3)
    (hh : ∀ b ∈ C, b ≠ a → opening C D b = α) : opening C D a = α := by
  obtain ⟨f,A,rfl⟩ := G.held_core.walk G.two_vertices ha
  let k := C.card/2
  have ht := A.error_sum (f 0) (f (0+k)) α k
  rw [sum_eq_single 0] at ht
  · obtain ⟨F,_⟩ := G.spoke_at A 0
    have he := bend_cos (f 0) (f (0+k)) (f (0+(k+1)))
    unfold k at he ht
    rw [← F.angle,F.ab,F.ac] at he
    have hb : along (f 0) (f (0+C.card/2)) (f 0) = 0 := by simp [along]
    unfold angleError at ht
    rw [hb,along_last,F.ab] at ht
    simp only [turn,det2,sub_self,PiLp.zero_apply,mul_zero,sub_zero] at ht
    apply injOn_cos ⟨F.angle_pos.le,by linarith only [F.narrow,pi_pos]⟩
      ⟨hl.le,by linarith only [hr,pi_pos]⟩
    apply mul_right_cancel₀ (sq_pos_of_pos F.pos).ne'
    linarith only [he,ht]
  · intro i hi hn
    obtain ⟨F,e⟩ := G.spoke_at A i
    have hp := mem_range.mp hi
    exact F.angle_error e (hh _ (A.mem _) (by simpa using (A.forward 0 (j:=i) (by omega) hp).1.symm)) _ _
  intro h
  exact (h (mem_range.mpr (by have := G.seven;omega))).elim
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma last_two : (arcEnds X C D s t).card + 2 ≤ C.card := by
  by_contra! h
  apply P.not_regular
  intro a ha
  by_cases hn : a ∈ arcEnds X C D s t
  · exact P.endAngle _ hn
  have he : (C \ arcEnds X C D s t).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card (end_sub (X:=X) (C:=C) (D:=D) (s:=s) (t:=t))
    omega
  exact P.last_angle ha P.left.1 P.left.2 (fun b hb hba =>
    P.endAngle b (by
      by_contra hh
      exact hba (card_le_one.mp he _ (mem_sdiff.mpr ⟨hb,hh⟩) _ (mem_sdiff.mpr ⟨ha,hn⟩))))

lemma high_nine_or_more (h : ¬ LowAngle s t l) : 9 ≤ C.card := by
  have := P.last_two
  have := P.parity
  have := P.high_many h
  omega

lemma sum_small (h : ¬ LowAngle s t l) (hn : α ≠ β) : α+β ≤ 0.629 := by
  have h₁ : 5 ≤ ((arcEnds X C D s t).card:ℝ) := by
    exact_mod_cast (show 5 ≤ (arcEnds X C D s t).card by have := P.high_many h;omega)
  have h₂ : 5 ≤ ((fullArcs X C D s t).card:ℝ) := by exact_mod_cast (P.high_many h).1
  linarith only [P.total_angle hn,mul_le_mul_of_nonneg_right h₁ P.left.1.le,
    mul_le_mul_of_nonneg_right h₂ P.right.1.le,pi_lt_d20]

lemma more_ends (h : ¬ LowAngle s t l) (hn : α ≠ β) :
    (fullArcs X C D s t).card + 2 ≤ (arcEnds X C D s t).card := by
  have h₀ : 5 ≤ ((arcEnds X C D s t).card:ℝ) := by
    exact_mod_cast (show 5 ≤ (arcEnds X C D s t).card by have := P.high_many h;omega)
  have h₁ := (mul_le_mul_of_nonneg_right h₀ P.left.1.le).trans P.end_sum
  have he := P.crowded (full_sub (X:=X) (C:=C) (D:=D) (s:=s) (t:=t)) lost_sub
    (fun _ _ _ => P.middle_loss hn (P.high_nine_or_more h) h₁
      (by linarith only [P.sum_small h hn]))
  have := P.joint_budget P.H P.M
  unfold arcEnds
  omega

lemma not_tight (h : ¬ LowAngle s t l)
    (hd : Disjoint (arcEnds X C D s t) (tightMarks X C D l)) :
    (arcEnds X C D s t).card + 6 ≤ 2*(fullArcs X C D s t).card := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  by_cases hi : Disjoint (arcEnds X C D s t) (innerMarks X C D s t)
  · have hj := apart_sum end_sub (union_subset tight_sub innerMarks_sub) (disjoint_union_right.mpr ⟨hd,hi⟩)
    rw [card_union_of_disjoint P.separated_marks] at hj
    have := K.short_total
    have := P.unused_bound P.H
    have := P.third_count P.H
    have := P.slot_busy P.H
    have := P.total_cost P.H P.M
    have := P.both_count P.H
    have := P.H.many_t
    have := P.sizes
    have := P.many
    have := P.edges
    have := solo_add (X:=X) (C:=C) (D:=D) (s:=s)
    have := P.grows
    have := P.foot_upper h
    have := K.budget_u
    omega
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hi
  obtain ⟨_,x,hx,b,c,J⟩ := mem_filter.mp hb
  obtain ⟨z,hz,F⟩ := P.marked ha J.toSpoke
  obtain ⟨p,q,v,S,T,he,_⟩ := P.overlap_bound F hz hx J (P.endAngle _ ha)
  have hj : betweenCount (endRim X C D s t) (unused X D s) l ≤
      (exposedU X C D s t).card := by
    apply matched_count
    intro u hu y hy e
    obtain ⟨_,d,hd,_,_,I⟩ := mem_filter.mp hy
    rw [← P.endAngle _ hd,← I.chord_eq] at S T
    exact I.matched_of_le P.H S T hu (e.le.trans he)
  have := P.high_budget h
  have := P.foot_upper h
  have := K.budget_u
  omega

end Pattern
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma sharp_when_tight {p q : ℝ} (R : Radial D s s (fanChord D α) p q)
    (h : ¬ LowAngle s t l)
    (hn : ¬ Disjoint (arcEnds X C D s t) (tightMarks X C D l)) :
    Real.sqrt 3*s < 2*(p-fanChord D α*sin (α+β)) := by
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hn
  obtain ⟨_,_,F⟩ := P.spoke (end_sub ha)
  obtain ⟨_,_,J,he⟩ := P.tight_in P.M hb F
  have hh : l = p-q := by
    rw [← P.endAngle _ ha,← F.chord_eq] at R
    exact he.symm.trans (J.height R)
  have ht : Real.sqrt 3*s*l < s^2-t^2+l^2 := lt_of_not_ge h
  rw [hh] at ht
  apply lt_of_mul_lt_mul_right _ R.diff.le
  linarith only [ht,R.peak,P.formula R]

lemma simple_chord (ha : α ≤ r) : fanChord D α ≤ r*D := by
  have he := sin_le (show 0 ≤ α/2 by linarith only [P.left.1])
  unfold fanChord
  linarith only [mul_le_mul_of_nonneg_left he P.pos.le,mul_le_mul_of_nonneg_right ha P.pos.le]

lemma first_width (h : ¬ LowAngle s t l)
    (hn : ¬ Disjoint (arcEnds X C D s t) (tightMarks X C D l)) :
    fanChord D α ≤ 0.36*D := by
  by_cases he : α = β
  · have hm : 9 ≤ (C.card:ℝ) := by exact_mod_cast P.high_nine_or_more h
    exact P.simple_chord (by linarith only [P.equal_le he,pi_lt_d20,mul_le_mul_of_nonneg_right hm P.left.1.le])
  have hx : 5*α ≤ π := by
    have h₁ : 6 ≤ ((arcEnds X C D s t).card:ℝ) := by exact_mod_cast (P.high_many h).2
    linarith only [P.end_sum,mul_le_mul_of_nonneg_right h₁ P.left.1.le,P.left.1]
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  have hc : 0.8 ≤ cos (α+β) :=
    le_trans (by norm_num)
      (cos_lower (by linarith only [P.left.1,P.right.1]) (P.sum_small h he) (by norm_num))
  have ht : 2*p*fanChord D α*sin (α+β) =
      D^2-s^2+(fanChord D α)^2+(fanChord D α)^2*cos (α+β) := by
    rw [P.relation_sin,P.radial_formula R,fanChord,
      show α/2+β=(α+β)-α/2 by ring,sin_sub]
    ring
  have h₂ : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₃ : 1.732*s*p < 2*p^2-(D^2-s^2)-1.8*(fanChord D α)^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_left hc (sq_nonneg (fanChord D α)),
      mul_lt_mul_of_pos_left (P.sharp_when_tight R h hn) R.positive,
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg P.positive.le R.hp)]
  have hp : 0 ≤ D-p := sub_nonneg.mpr ((sq_le_sq₀ R.hp P.pos.le).mp
    (by linarith only [R.outer,sq_nonneg (fanChord D α)]))
  have h₄ : 1.732*s*(D-p) ≤ 0.223*(fanChord D α)^2 := by
    have h₅ : 1.732*s ≤ 0.892*(D+p) := by linarith only [P.gap,P.midpoint_radius R hx,P.pos]
    linarith only [mul_le_mul_of_nonneg_right h₅ hp,R.outer]
  apply (sq_le_sq₀ hf.le (by have := P.pos;positivity)).mp
  linarith only [h₃,h₄,R.outer,sq_nonneg D,mul_pos (sub_pos.mpr P.gap)
    (show 0 < s-0.732*D by linarith only [P.four_fifths,P.pos])]

end Pattern
end
end

section
variable {u v n w : Pt} {D g r c h : ℝ}

section
lemma plane_gram (u n w : Pt) :
    ‖u‖^2 * (inner ℝ n w)^2 + ‖w‖^2 * (inner ℝ u n)^2 + ‖n‖^2 * (inner ℝ u w)^2 =
      ‖u‖^2*‖n‖^2*‖w‖^2 + 2*inner ℝ u n*inner ℝ u w*inner ℝ n w := by
  simp only [← real_inner_self_eq_norm_sq,inner_pt]
  ring

lemma normal_half (hu : ‖u‖ = D) (hv : ‖v‖ = D) :
    2*inner ℝ u (u-v) = ‖u-v‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,hu,hv]
  ring

lemma normal_identity (hu : ‖u‖ = D) (hv : ‖v‖ = D) (hw : ‖w‖ = g)
    (he : 2*inner ℝ u w = r) :
    4*D^2*(inner ℝ (u-v) w)^2 = ‖u-v‖^2*((4*D^2 - ‖u-v‖^2)*g^2-r^2+
      2*r*inner ℝ (u-v) w) := by
  have hh := plane_gram u (u-v) w
  rw [hu,hw,show inner ℝ u (u-v) = ‖u-v‖^2/2 by linarith only [normal_half hu hv],
    show inner ℝ u w = r/2 by linarith only [he]] at hh
  linarith only [hh]

lemma normal_pos (hg : 0 < g) (he : 2*inner ℝ u w = g^2) (hh : inner ℝ v w ≤ 0) :
    0 < ‖u-v‖ := by
  apply norm_pos_iff.mpr
  intro h
  rw [sub_eq_zero.mp h] at he
  linarith only [he,hh,sq_pos_of_pos hg]

lemma normal_lower (hd : 0 < D) (hu : ‖u‖ = D) (hv : ‖v‖ = D) (hw : ‖w‖ = g)
    (he : 2*inner ℝ u w = g^2) (hh : inner ℝ v w ≤ 0)
    (hc : 4*c^2*D^2 + ‖u-v‖^2 ≤ 4*D^2) : c*‖u-v‖*g ≤ inner ℝ (u-v) w := by
  have hs : g^2 ≤ 2*inner ℝ (u-v) w := by rw [inner_sub_left];linarith only [he,hh]
  have ht : 0 ≤ inner ℝ (u-v) w := by linarith only [hs,sq_nonneg g]
  refine le_of_sq_le_sq ?_ ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  rw [mul_pow,mul_pow]
  have h₁ : 4*c^2*D^2*g^2 ≤ (4*D^2 - ‖u-v‖^2)*g^2-(g^2)^2+
      2*(g^2)*inner ℝ (u-v) w := by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg g),
      mul_le_mul_of_nonneg_left hs (sq_nonneg g)]
  linarith only [normal_identity hu hv hw he,mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖u-v‖)]
end

section
lemma normal_extend (hd : 0 < D) (hu : ‖u‖ = D) (hv : ‖v‖ = D) (hw : ‖w‖ = h)
    (he : 2*inner ℝ u w = -(h^2)) (hh : inner ℝ v w ≤ 0)
    (hp : 0 < h) (hf : h ≤ 0.36*D)
    (hl : h ≤ ‖u-v‖) (hr : ‖u-v‖ ≤ 1.5*D) : ‖u-v‖*h ≤ 2*inner ℝ (u-v) w := by
  have hh' : -(‖u-v‖*h) ≤ 2*inner ℝ (u-v) w := by
    rw [inner_sub_left]
    linarith only [he,hh,mul_le_mul_of_nonneg_right hl hp.le]
  by_contra! hb
  have hs : (2*inner ℝ (u-v) w)^2 ≤ (‖u-v‖*h)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_le.mpr ⟨hh',hb.le⟩)
  rw [mul_pow,mul_pow] at hs
  have hi : D^2 < 4*D^2-‖u-v‖^2-h^2-2*inner ℝ (u-v) w := by
    linarith only [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hr,
      (sq_le_sq₀ hp.le (by positivity)).mpr hf,hb,
      mul_le_mul hr hf hp.le (by positivity),sq_pos_of_pos hd]
  have ht := mul_lt_mul_of_pos_right hi (mul_pos (sq_pos_of_pos (hp.trans_le hl)) (sq_pos_of_pos hp))
  linarith only [ht,normal_identity hu hv hw he,mul_le_mul_of_nonneg_left hs (sq_nonneg D)]

lemma dot_step (n a b c : Pt) :
    inner ℝ n (b-a) + inner ℝ n (c-b) = inner ℝ n (c-a) := by
  rw [← inner_add_right,show b-a+(c-b) = c-a by abel]

lemma dot_reverse (n a b : Pt) : inner ℝ n (b-a) = -inner ℝ n (a-b) := by
  rw [← inner_neg_right,neg_sub]

lemma dot_bound (n a b : Pt) : inner ℝ n (b-a) ≤ ‖n‖*dist a b := by
  simpa [along] using along_upper (0:Pt) n (b-a)

lemma dot_difference (a b x y : Pt) :
    inner ℝ (b-a) (y-x) = along a b y - along a b x := by
  unfold along
  rw [← inner_sub_right, sub_sub_sub_cancel_right]

lemma spanned {a b c d p q : Pt} (h : 0 < ‖(b-a)-(d-c)‖)
    (he : dist p q ≤ D) (hx : dist a c ≤ r)
    (hh : ‖(b-a)-(d-c)‖*g ≤ inner ℝ ((b-a)-(d-c)) (p-b) + inner ℝ ((d-c)-(b-a)) (q-d)) :
    ‖(b-a)-(d-c)‖+g ≤ D+r := by
  let n := (b-a)-(d-c)
  have he' : n+(p-b)-(q-d) = (p-q)+(c-a) := by unfold n;abel
  rw [show d-c-(b-a) = -n by unfold n; abel,inner_neg_left] at hh
  change 0 < ‖n‖ at h
  apply le_of_mul_le_mul_left _ h
  change ‖n‖*g ≤ inner ℝ n (p-b) + -inner ℝ n (q-d) at hh
  change ‖n‖*(‖n‖+g) ≤ _
  have ht' : ‖n‖^2 + inner ℝ n (p-b) - inner ℝ n (q-d) =
      inner ℝ n (p-q) + inner ℝ n (c-a) := by
    rw [← real_inner_self_eq_norm_sq,← inner_add_right,← inner_sub_right,← inner_add_right,he']
  linarith only [ht',hh,(dot_bound n q p).trans (mul_le_mul_of_nonneg_left
    (show dist q p ≤ D by rwa [dist_comm]) h.le),
    (dot_bound n a c).trans (mul_le_mul_of_nonneg_left hx h.le)]
end
end

section
structure Span (D h g : ℝ) (a b c d p q x y : Pt) : Prop where
  hd : 0 < D
  hp : 0 < h
  hg : 0 < g
  ab : dist a b = D
  cd : dist c d = D
  ap : dist a p = D
  cq : dist c q = D
  bx : dist b x = D
  dy : dist d y = D
  bp : dist b p = h
  dq : dist d q = h
  ax : g ≤ dist a x
  cy : g ≤ dist c y
  bd : dist b d ≤ D
  pq : dist p q ≤ D
  front : inner ℝ (d-c) (x-a) ≤ 0
  back : inner ℝ (b-a) (y-c) ≤ 0
  before : inner ℝ (d-c) (p-b) ≤ 0
  after : inner ℝ (b-a) (q-d) ≤ 0
  mid : 0 ≤ inner ℝ ((b-a)-(d-c)) (y-x)
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {h g : ℝ}

namespace Span
variable (L : Span D h g a b c d p q x y)
include L

lemma rev : Span D h g c d a b q p y x := by
  refine ⟨L.hd,L.hp,L.hg,L.cd,L.ab,L.cq,L.ap,L.dy,L.bx,L.dq,L.bp,L.cy,L.ax,
    by rw [dist_comm];exact L.bd,by rw [dist_comm];exact L.pq,L.back,L.front,L.after,L.before,?_⟩
  rw [dot_reverse,show d-c-(b-a) = -(b-a-(d-c)) by abel,inner_neg_left,neg_neg]
  exact L.mid

lemma first : 2*inner ℝ (b-a) (x-a) = dist a x^2 := by
  have he := along_eq a b x
  rw [L.ab,L.bx] at he
  change 2*along a b x = _
  linarith only [he]

lemma second : 2*inner ℝ (b-a) (p-b) = -(h^2) := by
  have he := along_eq b a p
  rw [dist_comm b a,L.ab,L.ap,L.bp] at he
  unfold along at he
  rw [show b-a = -(a-b) by abel,inner_neg_left]
  linarith only [he]

lemma pos : 0 < ‖(b-a)-(d-c)‖ := normal_pos (L.hg.trans_le L.ax) L.first L.front

lemma upper (hr : dist a c ≤ r) : ‖(b-a)-(d-c)‖ ≤ D+r := by
  have hh := spanned (g:=0) L.pos L.bd hr (by simp)
  simpa using hh

lemma lower (hf : 0 < e) (he : 4*e^2*D^2+‖(b-a)-(d-c)‖^2 ≤ 4*D^2) :
    e*‖(b-a)-(d-c)‖*g ≤ inner ℝ ((b-a)-(d-c)) (x-a) := by
  apply (mul_le_mul_of_nonneg_left L.ax (mul_pos hf L.pos).le).trans
  exact normal_lower L.hd (by rw [← dist_eq_norm,dist_comm,L.ab])
    (by rw [← dist_eq_norm,dist_comm,L.cd]) (by rw [← dist_eq_norm,dist_comm])
    L.first L.front he

lemma apart (hf : 0 < e) (he : 4*e^2*D^2+‖(b-a)-(d-c)‖^2 ≤ 4*D^2) :
    2*e*g ≤ dist a c := by
  have h₀ := L.lower hf he
  have hn : ‖(d-c)-(b-a)‖ = ‖(b-a)-(d-c)‖ := norm_sub_rev _ _
  have h₁ := L.rev.lower hf (by rw [hn];exact he)
  rw [hn,show d-c-(b-a) = -(b-a-(d-c)) by abel,inner_neg_left,← dot_reverse] at h₁
  apply le_of_mul_le_mul_left _ L.pos
  linarith only [h₀,h₁,L.mid,dot_step ((b-a)-(d-c)) a x y,
    dot_step ((b-a)-(d-c)) a y c,dot_bound ((b-a)-(d-c)) a c]

lemma expand (hf : h ≤ 0.36*D) (hl : h ≤ ‖(b-a)-(d-c)‖) (hr : ‖(b-a)-(d-c)‖ ≤ 1.5*D) :
    ‖(b-a)-(d-c)‖*h ≤ 2*inner ℝ ((b-a)-(d-c)) (p-b) :=
  normal_extend L.hd (by rw [← dist_eq_norm,dist_comm,L.ab]) (by rw [← dist_eq_norm,dist_comm,L.cd])
    (by rw [← dist_eq_norm,dist_comm,L.bp]) L.second L.before L.hp hf hl hr

lemma sharp (hf : h ≤ 0.36*D) (hs : dist a c ≤ r) (hr : r ≤ 0.5*D) :
    ‖(b-a)-(d-c)‖+h ≤ D+r := by
  have hi : 0 ≤ r := dist_nonneg.trans hs
  by_cases hl : h ≤ ‖(b-a)-(d-c)‖
  · have ht : ‖(b-a)-(d-c)‖ ≤ 1.5*D := by linarith only [L.upper hs,hr]
    have hn : ‖(d-c)-(b-a)‖ = ‖(b-a)-(d-c)‖ := norm_sub_rev _ _
    have h₁ := L.rev.expand hf (by rw [hn];exact hl) (by rw [hn];exact ht)
    rw [hn] at h₁
    exact spanned L.pos L.pq hs (by linarith only [L.expand hf hl ht,h₁])
  linarith only [hl,hf,hi,L.hd]

end Span
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {h g : ℝ} {f : ℕ → Pt} {i j k m : ℕ}

section
lemma Spoke.chord_product (P : Spoke X C D s a b p) (Q : Spoke X C D s b a x) :
    D^2-s^2 ≤ 2*dist b p * dist a x := by
  have h : 2*inner ℝ (p-b) (x-a) =
      dist p a^2+dist b x^2-dist b a^2-dist p x^2 := by
    simp only [dist_sq_pt,inner_pt,PiLp.sub_apply]
    ring
  rw [dist_comm p a,dist_comm b a,P.ac,P.ab,Q.ac] at h
  have ht := dot_bound (p-b) a x
  rw [← dist_eq_norm,dist_comm p b] at ht
  linarith only [h,ht,sq_cap (P.diagonal Q)]

def ChordFloor (D s h g : ℝ) := 0 < h ∧ 0 < g ∧ 2*h*g ≤ D^2-s^2

lemma Spoke.floor (P : Spoke X C D s a b p) (hh : dist b p = h) (hk : ChordFloor D s h g)
    (hx : x ∈ C) (hn : a ≠ x) (he : dist b x = D) : g ≤ dist a x := by
  have hh' := P.chord_product ⟨P.toWheel,P.hb,P.ha,hx,hn,(dist_comm _ _).trans P.ab,he⟩
  rw [hh] at hh'
  exact le_of_mul_le_mul_left (hk.2.2.trans hh') (by have := hk.1;positivity)

namespace Wheel
variable (G : Wheel X C D s)
include G

lemma projection_mono (W : Walk C f) (hi : i < j) (hj : j ≤ k) (hk : k < m)
    (hm : m < i+C.card) (he : dist (f i) (f m) = D) :
    0 ≤ inner ℝ (f m-f i) (f k-f j) := by
  rw [dot_difference,sub_nonneg]
  rcases hj.eq_or_lt with rfl|hj
  · exact le_rfl
  have hb : Base C (f i) (f m) := ⟨G.held_core,W.mem _,W.mem _,ne_of_length he G.pos,
    fun _ h => (G.bound _ (G.sub (W.mem i)) _ (G.sub h)).trans_eq he.symm,
    fun _ h => (G.bound _ (G.sub (W.mem m)) _ (G.sub h)).trans_eq he.symm⟩
  exact hb.increasing (mem_arc.mpr ⟨W.mem _,W.order hi (by omega) hm⟩)
    (mem_arc.mpr ⟨W.mem _,W.order (by omega) hk hm⟩) (W.order hi hj (by omega))

lemma projection_rev (W : Walk C f) (hi : i < j) (hj : j ≤ k) (hk : k < m)
    (hm : m < i+C.card) (he : dist (f i) (f m) = D) :
    inner ℝ (f m-f i) (f j-f k) ≤ 0 ∧ inner ℝ (f i-f m) (f k-f j) ≤ 0 := by
  have hh := G.projection_mono W hi hj hk hm he
  constructor
  · rwa [dot_reverse,neg_nonpos]
  rw [show f i-f m = -(f m-f i) by abel,inner_neg_left,neg_nonpos]
  exact hh

lemma projection_wrap (W : Walk C f) (hi : i < j+C.card) (hj : j ≤ k) (hk : k < m)
    (hm : m < i) (he : dist (f i) (f m) = D) :
    inner ℝ (f i-f m) (f k-f j) ≤ 0 := by
  have h := (G.projection_rev W hi (Nat.add_le_add_right hj C.card)
    (Nat.add_lt_add_right hk C.card) (by omega) (by rw [W.period];exact he)).2
  rwa [W.period,W.period,W.period] at h

end Wheel
end

section
namespace Wheel
variable (G : Wheel X C D s)
include G

lemma adjacent_spoke (W : Walk C f) (i : ℕ) :
    Spoke X C D s (f (i+1+C.card/2)) (f i) (f (i+1)) :=
  ⟨G,W.mem _,W.mem _,W.mem _,(W.inc _).1,(dist_comm _ _).trans (G.forward_D W i),
    (dist_comm _ _).trans (G.step_D W (i+1))⟩

lemma make_span (W : Walk C f) (hk : k = C.card/2)
    (hj : 2 ≤ j) (hj' : j < k) (ht : ChordFloor D s h g)
    (h₁ : dist (f (k+1)) (f k) = h) (h₂ : dist (f (j+k)) (f (j+k+1)) = h) :
    Span D h g (f 0) (f (k+1)) (f j) (f (j+k)) (f k) (f (j+k+1)) (f 1) (f (j-1)) := by
  have hm := G.parity
  have ha : dist (f 0) (f (k+1)) = D := by
    have he := G.forward_D W 0
    rwa [show k+1=0+1+C.card/2 by omega]
  have hb : dist (f 0) (f k) = D := by
    have he := G.step_D W 0
    rwa [show k=0+C.card/2 by omega]
  have hc : dist (f j) (f (j+k)) = D := by rw [hk];exact G.step_D W j
  have hd : dist (f j) (f (j+k+1)) = D := by
    rw [show j+k+1=j+1+C.card/2 by omega];exact G.forward_D W j
  have hx : dist (f (k+1)) (f 1) = D := by
    rw [dist_comm,show k+1=1+C.card/2 by omega]
    exact G.step_D W 1
  have hy : dist (f (j+k)) (f (j-1)) = D := by
    rw [dist_comm,show j+k=j-1+1+C.card/2 by omega]
    exact G.forward_D W (j-1)
  have F : Spoke X C D s (f 0) (f (k+1)) (f k) := ⟨G,W.mem _,W.mem _,W.mem _,
    (W.inc _).1.symm,ha,hb⟩
  have J : Spoke X C D s (f j) (f (j+k)) (f (j+k+1)) := ⟨G,W.mem _,W.mem _,W.mem _,
    (W.inc _).1,hc,hd⟩
  have hf := F.floor h₁ ht (W.mem 1) (W.inc 0).1 hx
  have hg := J.floor h₂ ht (W.mem (j-1)) (W.step (show j-1<j by omega) (by omega)).1.symm hy
  have he := (dist_comm _ _).trans hc
  refine ⟨G.pos,ht.1,ht.2.1,ha,hc,hb,hd,hx,hy,h₁,h₂,hf,hg,
    G.bound _ F.xb _ J.xb,G.bound _ F.xc _ J.xc,?_,?_,?_,?_,?_⟩
  · exact G.projection_wrap W (by omega) (by omega) (by omega) (by omega) he
  · exact (G.projection_rev W (by omega) (by omega) (by omega) (by omega) ha).1
  · exact (G.projection_rev W (by omega) (by omega) (by omega) (by omega) hc).1
  · have hh := (G.projection_rev W (i:=k+1) (m:=0+C.card) (j:=j+k) (k:=j+k+1)
      (by omega) (by omega) (by omega) (by omega) (by rw [W.period,dist_comm,ha])).2
    rwa [W.period] at hh
  rw [inner_sub_left]
  exact sub_nonneg.mpr ((G.projection_wrap W (by omega) (by omega) (by omega) (by omega) he).trans
    (G.projection_mono W (by omega) (by omega) (by omega) (by omega) ha))

end Wheel
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {h g P Q : ℝ}

section
lemma parallel_bound (a c x u : Pt) :
    dist a c^2 ≤ along a c x + along c a u + dist a c*dist x u := by
  have he := dot_bound (c-a) x u
  rw [← dist_eq_norm,dist_comm c a,dot_difference] at he
  rw [along_rev a c u]
  linarith only [he]

lemma Inset.side_shift (F : Inset X C D s s a b p x)
    (H : Radial D s s h P Q) (hh : dist b p = h) (hc : dist c b = D) :
    2*P*along a c x ≤ (P-Q)*dist a c*(dist a c+h) := by
  rw [← hh] at H
  obtain ⟨k,hk,he⟩ := F.coefficient H (F.height H)
  have h₁ := along_eq a b c
  rw [F.ab,dist_comm b c,hc] at h₁
  have h₂ := Erdos132.First.dot_bound (c-a) b p
  rw [← dist_eq_norm,dist_comm c a,dot_difference,hh,along_commute a c p,along_commute a c b] at h₂
  have h₃ : along a b c+along a p c ≤ dist a c*(dist a c+h) := by linarith only [h₁,h₂]
  rw [along_commute]
  linarith only [mul_le_mul_of_nonneg_left h₃ H.diff.le,
    congrArg (fun r => P*r) (he c),congrArg (fun r => r*(along a b c+along a p c)) hk]

lemma common_shift (F : Inset X C D s s a b p x) (J : Inset X C D s s c b q u)
    (H : Radial D s s h P Q) (hh : dist b p = h) (hh' : dist b q = h) (hn : a ≠ c) :
    Q*dist a c - (P-Q)*h ≤ P*dist x u := by
  have h₀ := F.side_shift H hh J.ab
  have h₁ := J.side_shift H hh' F.ab
  rw [dist_comm c a] at h₁
  apply le_of_mul_le_mul_left _ (dist_pos.mpr hn)
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left (parallel_bound a c x u) H.hp]

namespace HighAngle
variable (K : HighAngle X C D s t l)
include K

lemma radial_shift (he : dist x y = l) (hb : dist x b = s) (hf : dist u b = s)
    (hh : dist y b ≤ t) :
    2*s*along x u y ≤ l*dist x u*(dist x u+s) := by
  have ht := (K.projection he hb hh).2
  rw [turn_swap,abs_neg] at ht
  have hh' := along_eq x b u
  rw [hb,dist_comm b u,hf] at hh'
  have hv := along_upper x b y
  rw [hb,he] at hv
  have h₁ : |turn x b u| ≤ s*dist x u := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg K.positive.le dist_nonneg)).mp
    have h := coords x b u
    rw [hb] at h
    rw [sq_abs,mul_pow]
    linarith only [h,sq_nonneg (along x b u)]
  have h₂ := coord_dot x b u y
  rw [hb] at h₂
  have h₃ := mul_le_mul h₁ ht.le (by positivity)
    (mul_nonneg K.positive.le (dist_nonneg (x:=x) (y:=u)))
  rw [mul_left_comm,← abs_mul] at h₃
  apply le_of_mul_le_mul_left _ K.positive
  linarith only [h₂,h₃,le_abs_self (turn x b u*turn x b y),
    mul_le_mul_of_nonneg_left hv (sq_nonneg (dist x u)),congrArg (fun w => w*along x b y) hh']

lemma common_bound (he : dist x y = l) (he' : dist u v = l) (hb : dist x b = s)
    (hf : dist u b = s) (hh : dist y b ≤ t) (hj : dist v b ≤ t) (hn : x ≠ u) :
    (s-l)*dist x u ≤ s*(dist y v+l) := by
  have h₁ := K.radial_shift he hb hf hh
  have h₂ := K.radial_shift he' hf hb hj
  rw [dist_comm u x] at h₂
  apply le_of_mul_le_mul_left _ (dist_pos.mpr hn)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (parallel_bound x u y v) K.positive.le]

end HighAngle
end
end

section
structure GapTest (D s h P Q k : ℝ) : Prop where
  H : Radial D s s h P Q
  nonneg : 0 ≤ k
  width : h ≤ 0.36*D
  bound : (4+k)*(P-Q) ≤ 0.5*D
  short : P-Q < s
  test : ∃ g e : ℝ, ChordFloor D s h g ∧ 0 < e ∧
    4*e^2*D^2 + (D+(4+k)*(P-Q)-h)^2 ≤ 4*D^2 ∧ (4+k)*(P-Q) < 2*e*g ∧
    P*s*((k+1)*(P-Q)) < (s-(P-Q))*(Q*g-(P-Q)*h)
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {h g P Q : ℝ}
variable {k : ℝ} {α β : ℝ}

namespace GapTest
variable (L : GapTest D s h P Q k)
include L

lemma separate (K : HighAngle X C D s t l) (hle : l ≤ P-Q)
    (F : Inward X C D s t l a x y) (J : Inward X C D s t l c u v)
    (A : Spoke X C D s a b p) (B : Spoke X C D s c b q)
    (hi : dist b p = h) (hj : dist b q = h) (hn : a ≠ c) :
    k*l < dist y v := by
  by_contra! he
  have F₁ := F.on_spoke A
  have J₁ := J.on_spoke B
  have hh : x ≠ u := by rintro rfl; exact hn (F₁.same_vertex J₁)
  have ht := K.common_bound F.xy J.xy F₁.zb J₁.zb (K.H.unused_le F.hy A.xb)
    (K.H.unused_le J.hy A.xb) hh
  have hu : (s-(P-Q))*dist x u ≤ s*((k+1)*(P-Q)) := by
    have hh' : dist y v+l ≤ (k+1)*(P-Q) := by
      linarith only [he,hle,mul_le_mul_of_nonneg_left hle L.nonneg]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hle s) dist_nonneg).trans
      (ht.trans (mul_le_mul_of_nonneg_left hh' K.positive.le))
  obtain ⟨g,_,hg,_,_,_,hw⟩ := L.test
  have hf := mul_le_mul_of_nonneg_left (A.floor hi hg B.ha hn ((dist_comm _ _).trans B.ab)) L.H.hq
  have he' : Q*g-(P-Q)*h ≤ P*dist x u := by
    linarith only [hf,common_shift F₁ J₁ L.H hi hj hn]
  linarith only [hw,mul_le_mul_of_nonneg_left hu L.H.hp,
    mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr L.short.le)]

lemma far (hle : l ≤ P-Q) (F : Inward X C D s t l a x y)
    (J : Inward X C D s t l c u v) (A : Spoke X C D s a b p) (B : Spoke X C D s c d q)
    (hi : dist b p = h) (hj : dist d q = h) (he : dist y v ≤ k*l) :
    dist a c ≤ (4+k)*(P-Q) := by
  have H := L.H
  have H' := L.H
  rw [← hi] at H
  rw [← hj] at H'
  linarith only [dist_triangle a x c,dist_triangle x y c,dist_triangle y v c,
    dist_triangle v u c,F.xy,J.xy,dist_comm v u,dist_comm u c,
    (F.on_spoke A).height H,(J.on_spoke B).height H',he,hle,mul_le_mul_of_nonneg_left hle L.nonneg]

lemma no_span {f : ℕ → Pt} {j : ℕ} (G : Wheel X C D s) (W : Walk C f)
    (hj : 2 ≤ j) (hj' : j < C.card/2) (he : dist (f 0) (f j) ≤ (4+k)*(P-Q))
    (h₁ : dist (f (C.card/2+1)) (f (C.card/2)) = h)
    (h₂ : dist (f (j+C.card/2)) (f (j+C.card/2+1)) = h) : False := by
  obtain ⟨g,e,hg,hp,ht,hh,_⟩ := L.test
  have V := G.make_span W rfl hj hj' hg h₁ h₂
  have hn := V.sharp L.width he L.bound
  set n := ‖(f (C.card/2+1)-f 0)-(f (j+C.card/2)-f j)‖
  have hd : n ≤ D+(4+k)*(P-Q)-h := by linarith only [hn]
  have h₃ : 4*e^2*D^2+n^2 ≤ 4*D^2 := by
    linarith only [ht,(sq_le_sq₀ V.pos.le (V.pos.le.trans hd)).mpr hd]
  exact hh.not_ge ((V.apart hp h₃).trans he)

end GapTest
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma ordered_gap {k p q : ℝ} (L : GapTest D s (fanChord D α) p q k)
    (h : ¬ LowAngle s t l)
    (F : Inward X C D s t l a x y) (J : Inward X C D s t l c u v)
    (hn : a ≠ c) (hs : steps C a c ≤ C.card/2) : k*l < dist y v := by
  have K : HighAngle X C D s t l := ⟨P.toWheel,P.H,P.M,h⟩
  have hl := (P.offset L.H).2
  obtain ⟨f,W,rfl⟩ := P.held_core.walk P.two_vertices (end_sub F.ha)
  obtain ⟨j,_,hj,rfl⟩ := W.onto 0 (end_sub J.ha)
  have hj₀ : 0 < j := by by_contra! hh;rw [show j=0 by omega] at hn;exact hn rfl
  rw [(W.step hj₀ hj).2,Nat.sub_zero] at hs
  have A := (P.spoke_at W 0).1.rev
  simp only [zero_add] at A
  have B := (P.spoke_at W j).1
  rw [← add_assoc] at B
  have hi := A.chord_eq.trans (congrArg (fanChord D) (P.endAngle _ F.ha))
  have hi' := B.chord_eq.trans (congrArg (fanChord D) (P.endAngle _ J.ha))
  by_cases hh : j = 1
  · subst j
    rw [add_comm 1 (C.card/2)] at B hi'
    exact L.separate K hl F J A B hi hi' hn
  by_contra! he
  have hu := L.far hl F J A B hi hi' he
  have hc : j < C.card/2 := by
    refine lt_of_le_of_ne hs (fun h' => ?_)
    have hd := P.step_D W 0
    rw [zero_add,← h'] at hd
    linarith only [hd,hu,L.bound,P.pos]
  exact L.no_span P.toWheel W (by omega) hc hu hi hi'

lemma gap_test {k p q : ℝ} (L : GapTest D s (fanChord D α) p q k)
    (h : ¬ LowAngle s t l) : SeparatedEnds X C D s t l (k*l) := by
  intro a x y c u v F J hn
  by_cases ha : steps C a c ≤ C.card/2
  · exact P.ordered_gap L h F J hn ha
  rw [dist_comm]
  have := P.held_core.complement (end_sub F.ha) (end_sub J.ha) hn
  exact P.ordered_gap L h J F hn.symm (by omega)

end Pattern
end
end

section
structure GapBand (k b i j p q f G c w : ℝ) : Prop where
  hk : 0 ≤ k
  hb : 0 < b
  hj : j ≤ 0.36
  hp : 0 < p
  hq : 0 < q
  hf : 0 < f
  hg : 0 < G
  hc : 0 < c
  hw : 0 < w
  hw' : w ≤ 1
  h₁ : p^2 + j^2/4 ≤ 1
  h₂ : q^2 + j^2/4 ≤ b^2
  h₃ : 1-b^2 ≤ f*(p+q)
  h₄ : (4+k)*f ≤ 0.5
  h₅ : 2*j*G ≤ p+q
  h₆ : 4*c^2 + (1+(4+k)*f-i)^2 ≤ 4
  h₇ : 4+k < 2*c*G
  h₈ : f ≤ (1-w)*b
  h₉ : 0 < q*G-j
  h₁₀ : k+1 < w*(q*G-j)
variable {D s h P Q k b i j p q f G c w : ℝ}

namespace GapBand
variable (B : GapBand k b i j p q f G c w)
include B

lemma heights (R : Radial D s s h P Q) (hs : b*D ≤ s) (hh : 0 < h) (hu : h ≤ j*D) :
    p*D ≤ P ∧ q*D ≤ Q ∧ P-Q ≤ f*D := by
  have hd := R.pos
  have hm := (sq_le_sq₀ hh.le (hh.le.trans hu)).mpr hu
  have hn := (sq_le_sq₀ (mul_pos B.hb hd).le R.mid.le).mpr hs
  have hp' : p*D ≤ P := by
    apply (sq_le_sq₀ (mul_pos B.hp hd).le R.hp).mp
    linarith only [R.outer,hm,mul_le_mul_of_nonneg_right B.h₁ (sq_nonneg D)]
  have hq' : q*D ≤ Q := by
    apply (sq_le_sq₀ (mul_pos B.hq hd).le R.hq).mp
    linarith only [R.inner,hm,hn,mul_le_mul_of_nonneg_right B.h₂ (sq_nonneg D)]
  refine ⟨hp',hq',?_⟩
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg R.positive R.hq)
  linarith only [R.outer,R.inner,hn,mul_le_mul_of_nonneg_right B.h₃ (sq_nonneg D),
    mul_le_mul_of_nonneg_left (add_le_add hp' hq') (mul_pos B.hf hd).le]

lemma shift (R : Radial D s s h P Q) (hs : b*D ≤ s) (hu : h ≤ j*D)
    (hq : q*D ≤ Q) (hf : P-Q ≤ f*D) :
    P-Q < s ∧ P*s*((k+1)*(P-Q)) < (s-(P-Q))*(Q*(G*(P-Q))-(P-Q)*h) := by
  have h₁ : w*s ≤ s-(P-Q) := by
    linarith only [hf,mul_le_mul_of_nonneg_right B.h₈ R.pos.le,
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr B.hw')]
  have h₂ : (q*G-j)*D ≤ Q*G-h := by
    linarith only [mul_le_mul_of_nonneg_right hq B.hg.le,hu]
  have ht := mul_le_mul h₁ h₂ (mul_pos B.h₉ R.pos).le ((mul_pos B.hw R.mid).le.trans h₁)
  have hp : P ≤ D := (sq_le_sq₀ R.hp R.pos.le).mp (by linarith only [R.outer,sq_nonneg h])
  have hh : P*s*(k+1) < (s-(P-Q))*(Q*G-h) := by
    have hg : 0 ≤ s*(k+1) := mul_nonneg R.mid.le (add_nonneg B.hk zero_le_one)
    linarith only [ht,mul_lt_mul_of_pos_left B.h₁₀ (mul_pos R.pos R.mid),mul_le_mul_of_nonneg_right hp hg]
  exact ⟨sub_pos.mp ((mul_pos B.hw R.mid).trans_le h₁),by
    linarith only [mul_lt_mul_of_pos_right hh R.diff]⟩

lemma apply (R : Radial D s s h P Q) (hs : b*D ≤ s) (hh : 0 < h) (hl : i*D ≤ h) (hu : h ≤ j*D) :
    GapTest D s h P Q k := by
  obtain ⟨hp,hq,hf⟩ := B.heights R hs hh hu
  have hk : 0 ≤ 4+k := add_nonneg (by norm_num) B.hk
  have hw := hu.trans (mul_le_mul_of_nonneg_right B.hj R.pos.le)
  have hi := mul_le_mul_of_nonneg_left hf hk
  have hb : (4+k)*(P-Q) ≤ 0.5*D := by
    linarith only [hi,mul_le_mul_of_nonneg_right B.h₄ R.pos.le]
  obtain ⟨ht,he⟩ := B.shift R hs hu hq hf
  refine ⟨R,B.hk,hw,hb,ht,G*(P-Q),c,⟨hh,mul_pos B.hg R.diff,?_⟩,B.hc,?_,?_,he⟩
  · have h₁ : 2*h*G ≤ P+Q := by
      linarith only [mul_le_mul_of_nonneg_right hu B.hg.le,hp,hq,
        mul_le_mul_of_nonneg_right B.h₅ R.pos.le]
    linarith only [R.outer,R.inner,mul_le_mul_of_nonneg_right h₁ R.diff.le]
  · have h₁ : 0 ≤ D+(4+k)*(P-Q)-h := by
      linarith only [R.pos,hw,mul_nonneg hk R.diff.le]
    have h₂ : D+(4+k)*(P-Q)-h ≤ (1+(4+k)*f-i)*D := by linarith only [hi,hl]
    linarith only [(sq_le_sq₀ h₁ (h₁.trans h₂)).mpr h₂,mul_le_mul_of_nonneg_right B.h₆ (sq_nonneg D)]
  linarith only [mul_lt_mul_of_pos_right B.h₇ R.diff]

end GapBand
end

section
lemma band_0 : GapBand 0 0.879 0 0.3 0.9886 0.8661 0.1226 3.0911 0.6668 0.8605 := by
  constructor <;> norm_num

lemma band_1 : GapBand 0 0.879 0.3 0.36 0.9836 0.8603 0.1234 2.5609 0.8023 0.8596 := by
  constructor <;> norm_num

lemma band_2 : GapBand 1 0.918 0 0.24 0.9927 0.9101 0.0827 3.9641 0.7074 0.9099 := by
  constructor <;> norm_num

lemma band_3 : GapBand 1 0.918 0.24 0.286 0.9897 0.9067 0.083 3.3153 0.8092 0.9095 := by
  constructor <;> norm_num

lemma band_4 : GapBand 1 0.96 0 0.26 0.9915 0.9511 0.0404 3.7357 0.7992 0.9579 := by
  constructor <;> norm_num

lemma band_5 : GapBand 1 0.96 0.26 0.315 0.9875 0.9469 0.0406 3.0704 0.8818 0.9577 := by
  constructor <;> norm_num

lemma band_6 : GapBand 2 0.96 0 0.225 0.9936 0.9533 0.0403 4.3264 0.7838 0.958 := by
  constructor <;> norm_num

variable {D s h p q : ℝ}
namespace Radial
variable (R : Radial D s s h p q)
include R

lemma gap_zero (hs : 0.879*D ≤ s) (hh : 0 < h) (hu : h ≤ 0.36*D) : GapTest D s h p q 0 := by
  rcases le_total h (0.3*D) with he|he
  · exact band_0.apply R hs hh (by simpa using hh.le) he
  exact band_1.apply R hs hh he hu

lemma gap_one (hs : 0.918*D ≤ s) (hh : 0 < h) (hu : h ≤ 0.286*D) : GapTest D s h p q 1 := by
  rcases le_total h (0.24*D) with he|he
  · exact band_2.apply R hs hh (by simpa using hh.le) he
  exact band_3.apply R hs hh he hu

lemma gap_one' (hs : 0.96*D ≤ s) (hh : 0 < h) (hu : h ≤ 0.315*D) : GapTest D s h p q 1 := by
  rcases le_total h (0.26*D) with he|he
  · exact band_4.apply R hs hh (by simpa using hh.le) he
  exact band_5.apply R hs hh he hu

lemma gap_two (hs : 0.96*D ≤ s) (hh : 0 < h) (hu : h ≤ 0.225*D) : GapTest D s h p q 2 :=
  band_6.apply R hs hh (by simpa using hh.le) hu

end Radial
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {α β γ : ℝ}
open Real

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma first_step (h : ¬ LowAngle s t l) :
    (arcEnds X C D s t).card+6 ≤ 2*(fullArcs X C D s t).card := by
  by_cases hn : Disjoint (arcEnds X C D s t) (tightMarks X C D l)
  · exact P.not_tight h hn
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  have he : 0.879*D ≤ s := by linarith only [P.nine_ratio (P.high_nine_or_more h)]
  have hs := P.gap_test (R.gap_zero he hf (P.first_width h hn)) h
  rw [zero_mul] at hs
  exact P.distinct_budget h hs

lemma sixteen_ratio (hm : 16 ≤ C.card) : 0.96*D ≤ s := by
  have ht := P.ratio_lower (r:=0.197) hm (by norm_num) (by norm_num) (by norm_num)
  linarith only [ht,P.pos]

lemma gap_middle (h : ¬ LowAngle s t l) : SeparatedEnds X C D s t l l := by
  have hh := P.first_step h
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  suffices ht : GapTest D s (fanChord D α) p q 1 from by
    have he := P.gap_test ht h
    rwa [one_mul] at he
  by_cases he : α = β
  · have hm : 11 ≤ C.card := by have := P.grows;have := P.last_two;have := P.parity;omega
    have hs : 0.918*D ≤ s := by
      have ht := P.ratio_lower (r:=0.286) hm (by norm_num) (by norm_num) (by norm_num)
      linarith only [ht,P.pos]
    have hn : 11 ≤ (C.card:ℝ) := by exact_mod_cast hm
    exact R.gap_one hs hf (P.simple_chord (by
      linarith only [P.equal_le he,mul_le_mul_of_nonneg_right hn P.left.1.le,pi_lt_d20]))
  have hp : 10 ≤ (arcEnds X C D s t).card := by have := P.more_ends h he;omega
  have hm : 16 ≤ C.card := by have := P.distinct_size he;omega
  have hn : 10 ≤ ((arcEnds X C D s t).card:ℝ) := by exact_mod_cast hp
  exact R.gap_one' (P.sixteen_ratio hm) hf (P.simple_chord (by
    linarith only [P.end_sum,mul_le_mul_of_nonneg_right hn P.left.1.le,pi_lt_d20]))

theorem low : LowAngle s t l := by
  by_contra hh
  have hp := P.no_near hh (P.gap_middle hh)
  have hm : 16 ≤ C.card := by have := P.last_two;omega
  have hn : 14 ≤ ((arcEnds X C D s t).card:ℝ) := by exact_mod_cast hp
  have ha : α ≤ 0.225 := by
    linarith only [P.end_sum,mul_le_mul_of_nonneg_right hn P.left.1.le,pi_lt_d20]
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  exact P.no_far hh (P.gap_test (R.gap_two (P.sixteen_ratio hm) hf (P.simple_chord ha)) hh)

theorem seven_eq : C.card = 7 := by
  have hm : ¬9 ≤ C.card := fun h => P.high_nine h P.low
  have := P.seven
  have := P.parity
  omega

end Pattern
end
end

section
structure Hepta (X C : Finset Pt) (D s : ℝ) (f : ℕ → Pt) : Prop extends Wheel X C D s where
  seven_eq : C.card = 7
  vertex : ∀ i, f i ∈ C
  edge : ∀ i, dist (f i) (f (i+1)) = D
  left : ∀ i, 0 < turn (f i) (f (i+1)) (f (i+2))
  period : ∀ i, f (i+7) = f i
  inj : ∀ i j, i < j → j < i+7 → f i ≠ f j

variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℕ → Pt} {α β γ η : ℝ} {i j k : ℕ}
open Real

lemma Wheel.hepta (G : Wheel X C D s) (hm : C.card = 7) (ha : a ∈ C) :
    ∃ f, Hepta X C D s f ∧ f 0 = a := by
  obtain ⟨p,W,hp⟩ := G.held_core.walk G.two_vertices ha
  have h (i) : p (i+7) = p i := by rw [← hm];exact W.period i
  refine ⟨fun i => p (i*3),⟨G,hm,fun _ => W.mem _,?_,?_,?_,?_⟩,hp⟩
  · intro i
    have ht := G.step_D W (i*3)
    rwa [show (i+1)*3=i*3+C.card/2 by omega]
  · intro i
    exact W.order (by omega) (by omega) (by omega)
  · intro i
    rw [show (i+7)*3=i*3+7+7+7 by omega,h,h,h]
  intro i j hij hj
  by_cases h₁ : j*3 < i*3+7
  · exact (W.step (by omega) (by omega)).1
  by_cases h₂ : j*3 < i*3+14
  · rw [← h (i*3)]
    exact (W.step (by omega) (by omega)).1
  rw [← h (i*3),← h (i*3+7)]
  exact (W.step (by omega) (by omega)).1

namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma shift (n : ℕ) : Hepta X C D s (fun i => f (n+i)) := by
  refine ⟨A.toWheel,A.seven_eq,fun _ => A.vertex _,?_,?_,?_,?_⟩
  · intro i;rw [← add_assoc];exact A.edge _
  · intro i;rw [← add_assoc,← add_assoc];exact A.left _
  · intro i;rw [← add_assoc];exact A.period _
  intro i j hi hj;exact A.inj _ _ (by omega) (by omega)

lemma spoke (i : ℕ) : Spoke X C D s (f (i+1)) (f (i+2)) (f i) :=
  ⟨A.toWheel,A.vertex _,A.vertex _,A.vertex _,(A.inj i (i+2) (by omega) (by omega)).symm,
    A.edge (i+1),(dist_comm _ _).trans (A.edge i)⟩

lemma injOn : Set.InjOn f ↑(range 7) := by
  intro i hi j hj h
  have := mem_range.mp hi
  have := mem_range.mp hj
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (A.inj _ _ h' (by omega) h).elim
  · exact h'
  exact (A.inj _ _ h' (by omega) h.symm).elim

lemma image : (range 7).image f = C := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    exact A.vertex _
  rw [card_image_of_injOn A.injOn,card_range,A.seven_eq]

lemma sum :
    opening C D (f 0)+opening C D (f 1)+opening C D (f 2)+opening C D (f 3)+
    opening C D (f 4)+opening C D (f 5)+opening C D (f 6) = π := by
  have hh := A.angle_sum
  have he := sum_image (f:=opening C D) A.injOn
  rw [A.image,hh] at he
  simpa [sum_range_succ] using he.symm

end Hepta
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℕ → Pt} {α β γ η : ℝ} {i j k : ℕ}
open Real

section
namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma couple {S : Finset Pt} (h : f 0 ∈ S) (hh : f j ∈ S) (hj : 1 ≤ j) (he : j ≤ 6) :
    ∃ g, Hepta X C D s g ∧ g 2 ∈ S ∧ (g 3 ∈ S ∨ g 4 ∈ S ∨ g 5 ∈ S) := by
  by_cases h' : j ≤ 3
  · refine ⟨_,A.shift 5,by change f (0+7) ∈ S; rwa [A.period],?_⟩
    change f (1+7) ∈ S ∨ f (2+7) ∈ S ∨ f (3+7) ∈ S
    rw [A.period,A.period,A.period]
    interval_cases j <;> tauto
  refine ⟨_,A.shift (j-2),?_,?_⟩
  · rwa [show j-2+2=j by omega]
  have hm : f (0+7) ∈ S := by rwa [A.period]
  change f (j-2+3) ∈ S ∨ f (j-2+4) ∈ S ∨ f (j-2+5) ∈ S
  rcases (show j-2+3=0+7 ∨ j-2+4=0+7 ∨ j-2+5=0+7 by omega) with e|e|e
  · exact Or.inl (e.symm ▸ hm)
  · exact Or.inr (Or.inl (e.symm ▸ hm))
  exact Or.inr (Or.inr (e.symm ▸ hm))

lemma consecutives (i : ℕ) :
    ∃ r, 0 ≤ r ∧ r ≤ s ∧
      D^2*deficit (opening C D (f (i+1))) (opening C D (f (i+2))) = D^2-r^2 ∧
      (∀ t, Third X D s t → r < s → r ≤ t) := by
  have F := A.spoke i
  have J := (A.spoke (i+1)).rev
  exact ⟨_,dist_nonneg,F.diagonal J,F.deficit_eq J,fun _ H => H.cap_t F.xc J.xc⟩

end Hepta
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℕ → Pt} {α β γ η : ℝ} {i j k : ℕ}
open Real

namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma couple : ∃ f, Hepta X C D s f ∧ f 2 ∈ fullArcs X C D s t ∧
    (f 3 ∈ fullArcs X C D s t ∨ f 4 ∈ fullArcs X C D s t ∨ f 5 ∈ fullArcs X C D s t) := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (P.full_two P.H)
  obtain ⟨f,A,rfl⟩ := P.hepta P.seven_eq (full_sub ha)
  have he : b ∈ (range 7).image f := by rw [A.image];exact full_sub hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  have hj' := mem_range.mp hj
  exact A.couple ha hb (by by_contra! hh;rw [show j=0 by omega] at hn;exact hn rfl) (by omega)

lemma at_full (A : Hepta X C D s f) (hh : f (i+1) ∈ fullArcs X C D s t) :
    opening C D (f i) = α ∧ opening C D (f (i+1)) = β ∧ opening C D (f (i+2)) = α :=
  ⟨P.endAngle _ ((A.spoke i).rev.end_mem hh),P.centerAngle _ hh,P.endAngle _ ((A.spoke i).end_mem hh)⟩

lemma no_six (A : Hepta X C D s f)
    (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α) (h₃ : opening C D (f 3) = α)
    (h₄ : opening C D (f 4) = α) (h₅ : opening C D (f 5) = α) (h₆ : opening C D (f 6) = α) :
    False := by
  have he (x) (hx : x ∈ C) (hn : x ≠ f 0) : opening C D x = α := by
    rw [← A.image] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    interval_cases i
    · exact (hn rfl).elim
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    exact h₆
  exact P.not_regular (fun x hx => by
    by_cases hn : x = f 0
    · subst x;exact P.last_angle (A.vertex _) P.left.1 P.left.2 he
    exact he x hx hn)

end Pattern
end

section
def edgeDot (f : ℕ → Pt) (p q : Pt) (i : ℕ) :=
  along p q (f (i+1)) - along p q (f i)

def edgeTurn (f : ℕ → Pt) (p q : Pt) (i : ℕ) :=
  turn p q (f (i+1)) - turn p q (f i)

lemma edgeDot_comm (f : ℕ → Pt) (i j : ℕ) :
    edgeDot f (f i) (f (i+1)) j = edgeDot f (f j) (f (j+1)) i := by
  rw [edgeDot,edgeDot,← dot_difference,← dot_difference,real_inner_comm]

lemma edgeDot_self (f : ℕ → Pt) (i : ℕ) :
    edgeDot f (f i) (f (i+1)) i = dist (f i) (f (i+1))^2 := by
  rw [edgeDot,← dot_difference,real_inner_self_eq_norm_sq,← dist_eq_norm,dist_comm]

lemma edgeTurn_self (f : ℕ → Pt) (i : ℕ) :
    edgeTurn f (f i) (f (i+1)) i = 0 := by
  simp only [edgeTurn,turn,det2,PiLp.sub_apply]
  ring

lemma Spoke.turn_error (F : Spoke X C D s a b c)
    (h : 0 < turn a b c) (ha : opening C D a = α) (p q : Pt) :
    turn p q c-turn p q a = cos α*(turn p q b-turn p q a)+sin α*(along p q b-along p q a) := by
  have h₁ := bend_cos a b c
  have h₂ := bend_sin h.le
  rw [← F.angle,ha,F.ab,F.ac,← pow_two] at h₁ h₂
  have he : dist a b^2*(turn p q c-turn p q a) =
      along a b c*(turn p q b-turn p q a)+turn a b c*(along p q b-along p q a) := by
    simp only [dist_sq_pt,along,inner_pt,turn,det2,PiLp.sub_apply]
    ring
  rw [F.ab,← h₁,← h₂] at he
  apply mul_left_cancel₀ (sq_pos_of_pos F.pos).ne'
  linarith only [he]

namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma rotate (i : ℕ) (h : opening C D (f (i+1)) = α) (p q : Pt) :
    edgeDot f p q i = -cos α*edgeDot f p q (i+1)+sin α*edgeTurn f p q (i+1) ∧
    edgeTurn f p q i = -sin α*edgeDot f p q (i+1)-cos α*edgeTurn f p q (i+1) := by
  have h₁ := (A.spoke i).angle_error (next_turn (A.left i)) h p q
  have h₂ := (A.spoke i).turn_error (next_turn (A.left i)) h p q
  unfold angleError at h₁
  unfold edgeDot edgeTurn
  constructor <;> linarith only [h₁,h₂]

lemma double_turn (i : ℕ) (h : opening C D (f (i+1)) = α)
    (hh : opening C D (f (i+2)) = β) (p q : Pt) :
    edgeDot f p q i = cos (α+β)*edgeDot f p q (i+2)-sin (α+β)*edgeTurn f p q (i+2) ∧
    edgeTurn f p q i = sin (α+β)*edgeDot f p q (i+2)+cos (α+β)*edgeTurn f p q (i+2) := by
  obtain ⟨h₁,h₂⟩ := A.rotate i h p q
  obtain ⟨h₃,h₄⟩ := A.rotate (i+1) hh p q
  rw [h₁,h₂,h₃,h₄,sin_add,cos_add]
  constructor <;> ring

lemma advance_two (i : ℕ) (h : opening C D (f (i+1)) = α)
    (hh : opening C D (f (i+2)) = β) (p q : Pt) :
    edgeDot f p q (i+2) = cos (α+β)*edgeDot f p q i+sin (α+β)*edgeTurn f p q i := by
  obtain ⟨h₁,h₂⟩ := A.double_turn i h hh p q
  rw [h₁,h₂]
  linarith only [congrArg (fun z => z*edgeDot f p q (i+2)) (sin_sq_add_cos_sq (α+β))]

end Hepta
end

section
lemma proportional_length (hg : 0 ≤ γ)
    (h : ∀ p q, along p q b-along p q a = γ*(along p q d-along p q c)) :
    dist a b = γ*dist c d := by
  have he := h a b
  have hf := h c d
  rw [← dot_difference,← dot_difference,real_inner_self_eq_norm_sq,
    ← dist_eq_norm,dist_comm b a] at he
  rw [← dot_difference,← dot_difference,real_inner_self_eq_norm_sq,
    ← dist_eq_norm,dist_comm d c,real_inner_comm] at hf
  rw [hf] at he
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hg dist_nonneg)).mp (by
    rw [mul_pow];linarith only [he])

namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma opposite_sum (i : ℕ) (p q : Pt) (h₁ : opening C D (f (i+1)) = α)
    (h₂ : opening C D (f (i+2)) = β) (h₃ : opening C D (f (i+3)) = α)
    (h₄ : opening C D (f (i+4)) = β) :
    edgeDot f p q i + edgeDot f p q (i+4) = 2*cos (α+β)*edgeDot f p q (i+2) := by
  have he := (A.double_turn i h₁ h₂ p q).1
  have hf := A.advance_two (i+2) h₃ h₄ p q
  linarith only [he,hf]

lemma alternating (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = β)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = β)
    (h₅ : opening C D (f 5) = α) (hs : α+β < π/2) :
    2*sin (α/2)*(1+2*cos (α+β)) = 1 := by
  have hx := (A.spoke 0).angle_pos
  have hy := (A.spoke 1).angle_pos
  have hp : 0 < cos (α+β) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [hx.trans_eq h₁,hy.trans_eq h₂,pi_pos],hs⟩
  have h : dist (f 0) (f 6) = (1+2*cos (α+β))*dist (f 2) (f 4) := by
    refine proportional_length (by positivity) fun p q => ?_
    have he := A.opposite_sum 0 p q h₁ h₂ h₃ h₄
    have hf := A.opposite_sum 1 p q h₂ h₃ h₄ h₅
    rw [add_comm β α] at hf
    unfold edgeDot at he hf
    linarith only [he,hf]
  have he := A.edge 6
  rw [dist_comm] at he
  change dist (f (0+7)) (f 6) = D at he
  rw [A.period] at he
  have hf := (A.spoke 2).chord_eq
  change dist (f 4) (f 2) = fanChord D (opening C D (f 3)) at hf
  rw [h₃,fanChord] at hf
  rw [he,dist_comm (f 2) (f 4),hf] at h
  apply mul_left_cancel₀ A.pos.ne'
  linarith only [h]

end Hepta
end

section
namespace Hepta
variable (A : Hepta X C D s f)
include A

lemma dot₁ (i : ℕ) (ha : opening C D (f (i+1)) = α) :
    edgeDot f (f (i+1)) (f (i+2)) i = -cos α*D^2 := by
  rw [(A.rotate i ha _ _).1,edgeDot_self,A.edge,edgeTurn_self,mul_zero,add_zero]

lemma dot₂ (i : ℕ) (ha : opening C D (f (i+1)) = α) (hb : opening C D (f (i+2)) = β) :
    edgeDot f (f (i+2)) (f (i+3)) i = cos (α+β)*D^2 := by
  rw [(A.double_turn i ha hb _ _).1,edgeDot_self,A.edge,edgeTurn_self,mul_zero,sub_zero]

lemma dot₃ (i : ℕ) (ha : opening C D (f (i+1)) = α) (hb : opening C D (f (i+2)) = β)
    (hc : opening C D (f (i+3)) = γ) :
    edgeDot f (f (i+3)) (f (i+4)) i = -cos (α+β+γ)*D^2 := by
  obtain ⟨h₁,h₂⟩ := A.rotate (i+2) hc (f (i+3)) (f (i+4))
  rw [(A.double_turn i ha hb _ _).1,h₁,h₂,edgeDot_self,A.edge,edgeTurn_self]
  rw [cos_add (α+β) γ]
  ring

lemma symmetric (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = β)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α)
    (h₅ : opening C D (f 5) = β) (h₆ : opening C D (f 6) = α) :
    2*cos (2*α+β)-2*cos (α+β)+2*cos α-1 = 0 := by
  have e₀ := A.dot₃ 0 h₁ h₂ h₃
  have e₁ := A.dot₂ 1 h₂ h₃
  have e₂ := A.dot₁ 2 h₃
  have e₃ := edgeDot_self f 3
  rw [A.edge] at e₃
  have e₄ := (edgeDot_comm f 3 4).trans (A.dot₁ 3 h₄)
  have e₅ := (edgeDot_comm f 3 5).trans (A.dot₂ 3 h₄ h₅)
  have e₆ := (edgeDot_comm f 3 6).trans (A.dot₃ 3 h₄ h₅ h₆)
  unfold edgeDot at e₀ e₁ e₂ e₃ e₄ e₅ e₆
  have hf : f 7 = f 0 := A.period 0
  rw [hf] at e₆
  rw [add_comm β α] at e₁
  rw [show 2*α+β=α+β+α by ring]
  apply mul_right_cancel₀ (sq_pos_of_pos A.pos).ne'
  linarith only [e₀,e₁,e₂,e₃,e₄,e₅,e₆]

lemma four_equal (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α) :
    1-2*cos α+2*cos (α+α) ≤ opening C D (f 6) := by
  have e₀ := A.dot₂ 0 h₁ h₂
  have e₁ := A.dot₁ 1 h₂
  have e₂ := edgeDot_self f 2
  rw [A.edge] at e₂
  have e₃ := (edgeDot_comm f 2 3).trans (A.dot₁ 2 h₃)
  have e₄ := (edgeDot_comm f 2 4).trans (A.dot₂ 2 h₃ h₄)
  unfold edgeDot at e₀ e₁ e₂ e₃ e₄
  have h := dot_bound (f 3-f 2) (f 0) (f 5)
  rw [dot_difference,← dist_eq_norm,dist_comm (f 3),A.edge] at h
  have hf := (A.spoke 5).chord_eq
  change dist (f 7) (f 5) = fanChord D (opening C D (f 6)) at hf
  rw [show f 7 = f 0 from A.period 0,fanChord] at hf
  rw [hf] at h
  have hl := sin_le (show 0 ≤ opening C D (f 6)/2 by linarith only [(A.angle_bound (A.vertex 6)).1])
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos A.pos)
  linarith only [e₀,e₁,e₂,e₃,e₄,h,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]

end Hepta
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma angle_test (ha : a ∈ C) (hb : b ∈ C) (hab : dist a b = D)
    (he : opening C D a = α) : β ≤ opening C D b ∧
      (opening C D b ≠ β → D^2-t^2 ≤ D^2*deficit α (opening C D b)) := by
  obtain ⟨_,F⟩ := P.other ha hb hab
  obtain ⟨_,J⟩ := F.advance
  have hh := F.deficit_eq J
  rw [he] at hh
  constructor
  · by_contra! hl
    have hm := deficit_strict P.left.1 P.left.2.le J.angle_pos.le P.right.2.le hl
    linarith only [hh,sq_cap (F.diagonal J),P.relation,mul_lt_mul_of_pos_left hm (sq_pos_of_pos P.pos)]
  intro h
  have hn : dist _ _ < s := lt_of_le_of_ne (F.diagonal J) (by
    intro h₁
    rw [h₁,← P.relation] at hh
    have hd := mul_left_cancel₀ (sq_pos_of_pos P.pos).ne' hh
    rcases lt_or_gt_of_ne h with hl|hl
    · exact (deficit_strict P.left.1 P.left.2.le J.angle_pos.le P.right.2.le hl).ne hd
    exact (deficit_strict P.left.1 P.left.2.le P.right.1.le J.narrow.le hl).ne hd.symm)
  rw [hh]
  exact sub_le_sub_left (sq_cap (P.H.cap_t F.xc J.xc hn)) _

lemma no_five (A : Hepta X C D s f) (he : α = β)
    (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α)
    (h₅ : opening C D (f 5) = α) : False := by
  have hs := P.acute
  rw [← he] at hs
  have hh := A.alternating h₁ h₂ h₃ h₄ h₅ hs
  have ht : sin (3*α) = cos (α/2) := by
    have h₁ := two_mul_sin_mul_cos α (α+α)
    rw [show α+(α+α)=3*α by ring,show α-(α+α)=-α by ring,sin_neg] at h₁
    have h₂ : sin α = 2*sin (α/2)*cos (α/2) := by rw [← sin_two_mul,show 2*(α/2)=α by ring]
    rw [h₂] at h₁
    linarith only [h₁,congrArg (fun a => a*cos (α/2)) hh]
  have hm := P.equal_le he
  rw [P.seven_eq] at hm
  push_cast at hm
  have hi : π/2-3*α=α/2 := by
    apply injOn_cos ⟨by linarith only [hm,pi_pos],by linarith only [P.left.1,pi_pos]⟩
      ⟨by linarith only [P.left.1],by linarith only [P.left.2,pi_pos]⟩
    rwa [cos_pi_div_two_sub]
  have hx : π ≤ C.card*α := by rw [P.seven_eq];push_cast;linarith only [hi]
  exact P.not_regular (P.at_equality he hx)

end Pattern
end

section
lemma deficit_concave (hl : 0 < α) (hu : α < π/3) (h : α ≤ γ) (hg : γ < π/3) :
    α*deficit α γ ≤ γ*deficit α α := by
  have hp := hl.trans_le h
  have ht := strictConcaveOn_sin_Icc.concaveOn.2
    (show α/2 ∈ Set.Icc (0:ℝ) π from
      ⟨by linarith only [hl],by linarith only [hu,pi_pos]⟩)
    (show α/2+γ ∈ Set.Icc (0:ℝ) π from
      ⟨by linarith only [hl,hp],by linarith only [hu,hg,pi_pos]⟩)
    (div_nonneg (sub_nonneg.mpr h) hp.le) (div_nonneg hl.le hp.le)
    (show (γ-α)/γ+α/γ=1 by rw [← add_div,sub_add_cancel,div_self hp.ne'])
  simp only [smul_eq_mul] at ht
  rw [show (γ-α)/γ*(α/2)+α/γ*(α/2+γ)=α/2+α by field_simp;ring] at ht
  have hh : (γ-α)*sin (α/2)+α*sin (α/2+γ) ≤ γ*sin (α/2+α) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div] at ht
    rw [mul_comm γ]
    exact (div_le_iff₀ hp).mp ht
  have h₁ := sin_pos_of_pos_of_lt_pi (show 0 < α/2 by linarith only [hl])
    (by linarith only [hu,pi_pos])
  have h₂ : cos α = 1-2*sin (α/2)^2 := by
    have hk := cos_two_mul' (α/2)
    rw [show 2*(α/2)=α by ring] at hk
    linarith only [hk,sin_sq_add_cos_sq (α/2)]
  rw [deficit_sin,deficit_sin,h₂]
  linarith only [mul_le_mul_of_nonneg_left hh h₁.le]

lemma Pattern.equal_pair {α β : ℝ} (P : Pattern X C D s t l α β) (he : α = β) :
    0.349 ≤ α ∧ α ≤ 0.449 := by
  have hh := P.equal_le he
  rw [P.seven_eq] at hh
  push_cast at hh
  constructor
  · linarith only [P.low_equal P.low he,pi_gt_d20]
  linarith only [hh,pi_lt_d20]

lemma Pattern.equal_gap {α β : ℝ} (P : Pattern X C D s t l α β) (he : α = β) :
    1.58*(D^2-s^2) < D^2-t^2 := by
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  have hu := (P.equal_pair he).2
  have hh := P.simple_chord hu
  have h₁ := (sq_le_sq₀ hf.le (hf.le.trans hh)).mpr hh
  have hx := P.pos
  have hp : 0.974*D ≤ p := by
    apply (sq_le_sq₀ (by positivity) R.hp).mp
    linarith only [R.outer,h₁,sq_nonneg D]
  have hq : 0.767*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [R.inner,h₁,sq_nonneg D,(sq_lt_sq₀ (by positivity) P.positive.le).mpr
      (show 0.8*D < s by linarith only [P.four_fifths])]
  have hs : sin (α+β) ≤ 0.80 := by
    have hc : 0.61 ≤ cos (α+β) := le_trans (by norm_num)
      (cos_lower (by linarith only [P.left.1,he]) (show α+β ≤ 0.898 by linarith only [he,hu])
        (by norm_num))
    nlinarith only [hc,sin_sq_add_cos_sq (α+β)]
  have ht : 2*fanChord D α*sin (α+β) < 0.42*(p+q) := by
    linarith only [mul_le_mul_of_nonneg_left hs hf.le,hp,hq,hh,hx]
  linarith only [P.formula R,mul_lt_mul_of_pos_left ht R.diff,R.outer,R.inner]
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma apart_equal (he : α = β) (ha : a ∈ C) (hb : b ∈ C) (hab : dist a b = D)
    (h : opening C D a = α) (hn : opening C D b ≠ α) : 1.58*α < opening C D b := by
  obtain ⟨hg,ht⟩ := P.angle_test ha hb hab h
  rw [← he] at hg ht
  have hm := deficit_concave P.left.1 P.left.2 hg (P.angle_bound hb).2
  have hu := P.relation
  rw [← he] at hu
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr ((sq_le_sq₀ P.positive.le P.pos.le).mpr P.gap.le))
  linarith only [mul_lt_mul_of_pos_left (P.equal_gap he) P.left.1,
    mul_le_mul_of_nonneg_left (ht hn) P.left.1.le,
    mul_le_mul_of_nonneg_left hm (sq_nonneg D),congrArg (fun w => opening C D b*w) hu]

lemma small_sum (he : α = β) : π < 7.16*α+(1-2*cos α+2*cos (α+α)) := by
  obtain ⟨hl,hu⟩ := P.equal_pair he
  have h₁ := (sq_le_sq₀ (show 0 ≤ 0.34*D by have := P.pos;positivity) P.profile.1.le).mpr
    (P.broad P.low).le
  have h₂ := (sq_le_sq₀ P.profile.1.le (mul_pos P.left.1 P.pos).le).mpr (P.simple_chord le_rfl)
  rw [fanChord_sq] at h₁ h₂
  have ha : 0.34^2 ≤ 2*(1-cos α) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [h₁]
  have hb : 2*(1-cos α) ≤ α^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.pos)
    linarith only [h₂]
  have hc := (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans ha)).mpr ha
  have ht : 0 ≤ (α-0.349)*(7.16-3*(α+0.349)) :=
    mul_nonneg (sub_nonneg.mpr hl) (by linarith only [hu])
  rw [← two_mul α,cos_two_mul]
  linarith only [pi_lt_d20,ht,hb,hc]

lemma no_run (A : Hepta X C D s f) (he : α = β)
    (h₁ : opening C D (f 1) = α) (h₂ : opening C D (f 2) = α)
    (h₃ : opening C D (f 3) = α) (h₄ : opening C D (f 4) = α) : False := by
  have hn : opening C D (f 0) ≠ α := by
    intro hh
    have h (i) : f (6+(i+1)) = f i := by rw [show 6+(i+1)=i+7 by omega,A.period]
    exact P.no_five (A.shift 6) he ((congrArg (opening C D) (h 0)).trans hh)
      ((congrArg (opening C D) (h 1)).trans h₁) ((congrArg (opening C D) (h 2)).trans h₂)
      ((congrArg (opening C D) (h 3)).trans h₃) ((congrArg (opening C D) (h 4)).trans h₄)
  have hx := P.apart_equal he (A.vertex 1) (A.vertex 0) ((dist_comm _ _).trans (A.edge 0)) h₁ hn
  have hy := P.apart_equal he (A.vertex 4) (A.vertex 5) (A.edge 4) h₄ (P.no_five A he h₁ h₂ h₃ h₄)
  linarith only [P.small_sum he,A.four_equal h₁ h₂ h₃ h₄,h₁,h₂,h₃,h₄,hx,hy,A.sum]

end Pattern
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma alternating_small (hk : 4*(α+β)-α ≤ π)
    (he : 2*sin (α/2)*(1+2*cos (α+β)) = 1) :
    5*α ≤ π ∧ 27*(D^2-s^2) < 50*(s^2-t^2) := by
  have hh : fanChord D α*(1+2*cos (α+β)) = D := by
    unfold fanChord
    linarith only [congrArg (fun u => D*u) he]
  have hs : 1/2 ≤ cos (α+β) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith only [P.left.1,P.right.1])
      (by linarith only [pi_pos]) (by linarith only [hk,P.left.2])
  have hD := P.pos
  have h₁ : fanChord D α ≤ D/2 := by
    linarith only [hh,mul_le_mul_of_nonneg_left hs P.profile.1.le]
  have h₂ : α ≤ π/6 := by
    by_contra! hn
    have ht := cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (show α ≤ π by linarith only [P.left.2,pi_pos]) hn
    rw [cos_pi_div_six] at ht
    have h' : cos α < 0.875 := by
      have hu : Real.sqrt 3 < 1.75 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      linarith only [hu,ht]
    have hx := (sq_le_sq₀ P.profile.1.le (by positivity)).mpr h₁
    rw [fanChord_sq] at hx
    linarith only [hx,mul_lt_mul_of_pos_left h' (sq_pos_of_pos P.pos)]
  have ha : 5*α ≤ π := by linarith only [h₂,pi_pos]
  have h₃ : 0.60 ≤ cos (α+β) := le_trans (by norm_num)
    (cos_lower (by linarith only [P.left.1,P.right.1])
      (show α+β ≤ 0.917 by linarith only [hk,h₂,pi_lt_d20]) (by norm_num))
  have ht : sin (α+β) ≤ 0.80 := by
    nlinarith only [h₃,sin_sq_add_cos_sq (α+β)]
  have hc : fanChord D α ≤ 0.46*D := by
    linarith only [hh,hD,mul_le_mul_of_nonneg_left h₃ P.profile.1.le]
  obtain ⟨hf,p,q,_,R,_⟩ := P.profile
  have hq : 0.76*D ≤ q := by
    apply (sq_le_sq₀ (by positivity) R.hq).mp
    linarith only [R.inner,(sq_le_sq₀ hf.le (by positivity)).mpr hc,
      (sq_lt_sq₀ (by positivity) P.positive.le).mpr (show 0.8*D < s by linarith only [P.four_fifths]),
      sq_nonneg D]
  have hu : 100*fanChord D α*sin (α+β) < 23*(p+q) := by
    linarith only [P.midpoint_radius R ha,hq,hD,hc,mul_le_mul_of_nonneg_left ht hf.le]
  exact ⟨ha,by linarith only [P.formula R,R.outer,R.inner,mul_lt_mul_of_pos_right hu R.diff]⟩

end Pattern
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma no_bisector (ha : 5*α ≤ π) (hh : 27*(D^2-s^2) < 50*(s^2-t^2))
    (Q : Spoke X C D s a b c) (F : Spoke X C D s b a d) (J : Spoke X C D s c a u)
    (he : opening C D a = α) (hcd : dist c d = s) (hbu : dist b u = s)
    (hu : dist a u = dist a d) (haz : dist a z = s) (hzd : dist z d = t) (hzu : dist z u = t) :
    False := by
  obtain ⟨_,p,q,_,R,_,_⟩ := P.profile
  have hn : d ≠ u := by rintro rfl;exact P.gap.ne (hcd.symm.trans J.ac)
  have hw : dist b c = fanChord D α := by rw [Q.chord_eq,he]
  have hf := Q.opposite F
  rw [hcd] at hf
  have hi := P.product hf
  rw [hw] at hi
  have ho := R.outer
  rw [← hw] at ho
  have ht := midpoint_equation P.positive P.H.tpos P.H.lt R.hp haz rfl hu hn hzd hzu Q.ab Q.ac
    Q.ne F.ac hbu hcd J.ac ho
  exact hh.not_ge (midpoint_upper P.pos P.positive P.gap
    (P.midpoint_radius R ha) R.outer hi dist_nonneg P.profile.1.le
    (ht.resolve_right ((sq_lt_sq₀ P.positive.le P.pos.le).mpr P.gap).not_ge))

lemma doubled_loss (hn : α ≠ β) (ha : 5*α ≤ π) (hh : 27*(D^2-s^2) < 50*(s^2-t^2))
    (Q : Spoke X C D s a b c) (hb : b ∈ fullArcs X C D s t) (hc : c ∈ fullArcs X C D s t) :
    a ∈ lostArcs X C D s t := by
  refine mem_filter.mpr ⟨Q.ha,?_⟩
  by_contra! h
  obtain ⟨w,hw⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  obtain ⟨hw,⟨v,y⟩,hv⟩ := mem_filter.mp hw
  have hp : 0 < (shell (solo X C D s) a s).card := by
    refine card_pos.mpr ⟨v,mem_shell.mpr ⟨?_,(mem_slot.mp hv).1.2⟩⟩
    rcases Q.cases (shell_sub hw) (mem_shell.mp hw).2 with rfl|rfl
    · obtain ⟨_,F⟩ := Q.advance
      exact (P.side_solo hn Q F hb hc hv).1
    obtain ⟨_,F⟩ := Q.rev.advance
    exact (P.side_solo hn Q.rev F hc hb hv).1
  have hl := P.filled_le Q.ha t
  have he : filled X C D s t a = shell C a D :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [Q.count Q.ha];omega)
  obtain ⟨d,F⟩ := Q.advance
  obtain ⟨u,J⟩ := Q.rev.advance
  obtain ⟨⟨z,k⟩,hz⟩ := (mem_filter.mp
    (show b ∈ filled X C D s t a by rw [he,Q.list];simp)).2
  obtain ⟨⟨x,j⟩,hx⟩ := (mem_filter.mp
    (show c ∈ filled X C D s t a by rw [he,Q.list];simp)).2
  obtain ⟨hs,rfl⟩ := P.side_solo hn Q F hb hc hz
  obtain ⟨ht,rfl⟩ := P.side_solo hn Q.rev J hc hb hx
  have hj : z = x := card_le_one.mp (show (shell (solo X C D s) a s).card ≤ 1 by omega)
    _ (mem_shell.mpr ⟨hs,(mem_slot.mp hz).1.2⟩) _ (mem_shell.mpr ⟨ht,(mem_slot.mp hx).1.2⟩)
  subst x
  exact P.no_bisector ha hh Q F J (P.endAngle a (F.end_mem hb))
    (P.side_s Q F hb) (P.side_s Q.rev J hc) (P.full_chord_eq F J hb hc).symm
    (mem_slot.mp hz).1.2 (mem_slot.mp hz).2.2 (mem_slot.mp hx).2.2

lemma different : α ≠ β := by
  intro he
  obtain ⟨f,A,h,h'⟩ := P.couple
  obtain ⟨h₁,h₂,h₃⟩ := P.at_full A (i:=1) h
  rw [← he] at h₂
  rcases h' with h'|h'|h'
  · obtain ⟨_,_,h₄⟩ := P.at_full A (i:=2) h'
    exact P.no_run A he h₁ h₂ h₃ h₄
  · obtain ⟨_,h₄,_⟩ := P.at_full A (i:=3) h'
    exact P.no_run A he h₁ h₂ h₃ (h₄.trans he.symm)
  obtain ⟨h₄,h₅,h₆⟩ := P.at_full A (i:=4) h'
  exact P.no_six A h₁ h₂ h₃ h₄ (h₅.trans he.symm) h₆

lemma no_alternating (A : Hepta X C D s f) (hx : f 2 ∈ fullArcs X C D s t)
    (hy : f 4 ∈ fullArcs X C D s t) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := P.at_full A (i:=1) hx
  obtain ⟨_,h₄,h₅⟩ := P.at_full A (i:=3) hy
  have he := A.alternating h₁ h₂ h₃ h₄ h₅ P.acute
  have h₀ := (P.angle_test (A.vertex 1) (A.vertex 0) ((dist_comm _ _).trans (A.edge 0)) h₁).1
  have h₆ := (P.angle_test (A.vertex 5) (A.vertex 6) (A.edge 5) h₅).1
  have hk : 4*(α+β)-α ≤ π := by linarith only [A.sum,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  obtain ⟨ha,hb⟩ := P.alternating_small hk he
  have hl : 0 < (lostArcs X C D s t).card := card_pos.mpr
    ⟨_,P.doubled_loss P.different ha hb (A.spoke 2) hy hx⟩
  have hg := P.crowded (full_sub (X:=X) (C:=C) (D:=D) (s:=s) (t:=t)) lost_sub
    (fun _ _ _ => P.doubled_loss P.different ha hb)
  have := P.joint_budget P.H P.M
  have := P.distinct_size P.different
  have := P.seven_eq
  unfold arcEnds at *
  omega

end Pattern
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma symmetric : 3*α/2+β < π/2 ∧
    2*cos (2*α+β)-2*cos (α+β)+2*cos α-1 = 0 ∧ D*(2*cos α-1) ≤ t := by
  obtain ⟨f,A,h,h'⟩ := P.couple
  obtain ⟨h₁,h₂,h₃⟩ := P.at_full A (i:=1) h
  rcases h' with h'|h'|h'
  · obtain ⟨_,hh,_⟩ := P.at_full A (i:=2) h'
    exact (P.different (h₃.symm.trans hh)).elim
  · exact (P.no_alternating A h h').elim
  obtain ⟨h₄,h₅,h₆⟩ := P.at_full A (i:=4) h'
  refine ⟨by linarith only [A.sum,h₁,h₂,h₃,h₄,h₅,h₆,P.left.1,(A.angle_bound (A.vertex 0)).1],
    A.symmetric h₁ h₂ h₃ h₄ h₅ h₆,?_⟩
  have ht := (P.angle_test (A.vertex 3) (A.vertex 4) (A.edge 3) h₃).2
    (fun e => P.different (h₄.symm.trans e))
  change opening C D (f 4) = α at h₄
  rw [h₄,deficit,← two_mul α,cos_two_mul] at ht
  apply le_of_sq_le_sq _ P.H.tpos.le
  linarith only [ht]

lemma symmetric_equation :
    1-(2*sin (α/2))^2 = 2*(2*sin (α/2))*sin (3*α/2+β) := by
  have he := two_mul_sin_mul_sin (α/2) (3*α/2+β)
  rw [show α/2-(3*α/2+β) = -(α+β) by ring,cos_neg,show α/2+(3*α/2+β)=2*α+β by ring] at he
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2) = α by ring] at hc
  linarith only [he,hc,P.symmetric.2.1,sin_sq_add_cos_sq (α/2)]

lemma radius_lb : D*(1-(2*sin (α/2))^2) ≤ t := by
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2) = α by ring] at hc
  rw [show 1-(2*sin (α/2))^2=2*cos α-1 by
    linarith only [hc,sin_sq_add_cos_sq (α/2)]]
  exact P.symmetric.2.2

lemma sym_deficit : deficit α β = (1-(2*sin (α/2))^2)*cos α -
    2*(2*sin (α/2))*cos (3*α/2+β)*sin α-(2*sin (α/2))^2 := by
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2) = α by ring] at hc
  rw [P.symmetric_equation,deficit_sin,show α/2+β=3*α/2+β-α by ring,sin_sub]
  linarith only [hc,sin_sq_add_cos_sq (α/2)]

end Pattern
end

section
namespace Pattern
variable (P : Pattern X C D s t l α β)
include P

lemma cos_shift (hk : 0.47 ≤ 2*sin (α/2)) : 0.558 ≤ cos (3*α/2+β) := by
  have h₁ : 0 < 3*α/2+β := by linarith only [P.left.1,P.right.1]
  have h₂ := cos_pos_of_mem_Ioo (show 3*α/2+β ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [h₁,pi_pos],P.symmetric.1⟩)
  have h₃ := sin_pos_of_pos_of_lt_pi h₁ (by linarith only [P.symmetric.1,pi_pos])
  have ht : sin (3*α/2+β) ≤ 0.829 := by
    linarith only [P.symmetric_equation,mul_le_mul_of_nonneg_right hk h₃.le,
      (sq_le_sq₀ (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.47).trans hk)).mpr hk]
  nlinarith only [h₂,h₃,ht,sin_sq_add_cos_sq (3*α/2+β)]

lemma second_lower {k : ℝ} (hk : 0.47 ≤ k) (hu : k ≤ 2*sin (α/2)) :
    deficit α β ≤ (1-k^2)*(1-k^2/2)-1.966*k^2 := by
  let w := 2*sin (α/2)
  have hp : 0 ≤ k := by linarith only [hk]
  have hw : 0 ≤ w := hp.trans hu
  have hc := cos_two_mul' (α/2)
  rw [show 2*(α/2)=α by ring] at hc
  have hf : cos α = 1-w^2/2 := by
    unfold w;linarith only [hc,sin_sq_add_cos_sq (α/2)]
  have h₁ : 0 ≤ 1-w^2 := by
    unfold w;rw [P.symmetric_equation]
    exact mul_nonneg (mul_nonneg (by norm_num) hw)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith only [P.left.1,P.right.1])
        (by linarith only [P.symmetric.1,pi_pos]))
  have h₂ := (sq_le_sq₀ hp hw).mpr hu
  have h₃ : (1-w^2)*cos α ≤ (1-k^2)*(1-k^2/2) := by
    rw [hf]
    exact mul_le_mul (by linarith only [h₂]) (by linarith only [h₂])
      (by linarith only [h₁]) (by linarith only [h₁,h₂])
  have h₄ : 0.866 ≤ cos (α/2) := by
    have hh := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ α/2 by linarith only [P.left.1])
      (show π/6 ≤ π by linarith only [pi_pos]) (by linarith only [P.left.2])
    rw [cos_pi_div_six] at hh
    have hs : 1.732 ≤ Real.sqrt 3 := by
      nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hh,hs]
  have h₅ := P.cos_shift (hk.trans hu)
  have h₆ := mul_le_mul h₄ h₅ (by norm_num) (by linarith only [h₄])
  have h₇ : sin α = w*cos (α/2) := by unfold w;rw [← sin_two_mul,show 2*(α/2)=α by ring]
  rw [P.sym_deficit,h₇]
  change (1-w^2)*cos α-2*w*_*(w*_)-w^2 ≤ _
  linarith only [h₃,mul_le_mul_of_nonneg_right h₆ (sq_nonneg w),h₂,sq_nonneg k]

theorem impossible : False := by
  apply P.low_unequal P.low P.different
  have hp : 0 < 2*sin (α/2) := by
    have := sin_pos_of_pos_of_lt_pi (show 0 < α/2 by linarith only [P.left.1])
      (by linarith only [P.left.2,pi_pos])
    positivity
  have hD := P.pos
  have ht {k : ℝ} (hh : 2*sin (α/2) ≤ k) : (1-k^2)*D ≤ t := by
    linarith only [P.radius_lb,mul_le_mul_of_nonneg_right ((sq_le_sq₀ hp.le (hp.le.trans hh)).mpr hh) hD.le]
  rcases le_total (2*sin (α/2)) 0.47 with h|h
  · have hh : 0.779*D ≤ t := by linarith only [ht h,hD]
    have hl : l ≤ 0.234*D := by linarith only [(P.thin P.M).fraction,P.four_fifths,hD]
    have hi : 1.32*D ≤ 2*t-l := by linarith only [hl,hh,hD]
    linarith only [mul_le_mul hh hi (by positivity) P.H.tpos.le,sq_pos_of_pos hD]
  have hs : 0.86*D ≤ s := by
    apply (sq_le_sq₀ (by positivity) P.positive.le).mp
    linarith only [mul_le_mul_of_nonneg_left (P.second_lower le_rfl h) (sq_nonneg D),
      P.relation,sq_nonneg D]
  apply P.good_scale P.H P.M (by linarith only [hs])
  rcases le_total (2*sin (α/2)) 0.5 with hh|hh
  · linarith only [ht hh]
  have hs' : 0.9*D ≤ s := by
    apply (sq_le_sq₀ (by positivity) P.positive.le).mp
    linarith only [mul_le_mul_of_nonneg_left (P.second_lower (by norm_num) hh) (sq_nonneg D),
      P.relation,sq_nonneg D]
  linarith only [P.third_lower P.H,hs',hD]

end Pattern
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}

section
theorem Wheel.impossible (G : Wheel X C D s) : False := by
  obtain ⟨t,H⟩ := G.third_top
  obtain ⟨l,M⟩ := G.minimal
  obtain ⟨_,_,P⟩ := G.pattern H M
  exact P.impossible

theorem Bad.bipartite (B : Bad X D) : ¬ Nonbip X D := by
  intro h
  obtain ⟨s,T⟩ := B.top
  obtain ⟨_,G⟩ := h.wheel T
  exact G.impossible

theorem Bad.coloring (B : Bad X D) :
    ∃ f : Pt → Bool, ∀ x ∈ X, ∀ y ∈ X, dist x y = D → f x ≠ f y := by
  have h := B.bipartite
  unfold Nonbip at h
  push Not at h
  exact h

theorem first_nonbipartite (hX : 5 ≤ X.card)
    (h : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) (hn : Nonbip X D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h'
  obtain ⟨E,B⟩ := bad_of_failure hX h'
  obtain ⟨p,hp,q,hq,_,hpq⟩ := (mem_distSet_iff _ _).mp B.mem
  obtain ⟨u,hu,v,hv,e,_⟩ := hn (fun _ => false)
  have heq : E = D := (hpq.symm.trans_le (h _ hp _ hq)).antisymm
    (e.symm.trans_le (B.bound _ hu _ hv))
  rw [heq] at B
  exact B.bipartite hn
end

section
def Forest (X : Finset Pt) (D : ℝ) : Prop :=
  ∀ C ⊆ X, C.Nonempty → ∃ x ∈ C, (shell C x D).card ≤ 1

lemma degree_lower {A : Finset Pt} (h : A ⊆ C) (hh : ∀ a ∈ C, 1 < (shell C a D).card) :
    2*A.card ≤ betweenCount A C D := by
  have he := sum_le_sum (s:=A) (fun _ hx => show 2 ≤ (shell C _ D).card from hh _ (h hx))
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact he

namespace Bad
variable (G : Bad X D)
include G

lemma sub_bound (hc : C ⊆ X) : distMult C D ≤ C.card :=
  (mult_bound G.pos (fun _ ha _ hb => G.bound _ (hc ha) _ (hc hb))).trans (card_le_card active_sub)

lemma card_half {C : Finset Pt} (hc : C ⊆ X)
    (hh : ∀ a ∈ C, 1 < (shell C a D).card) (ha : a ∈ C) (hb : b ∈ C) (h : dist a b = D) :
    2*steps C a b ≤ C.card+1 := by
  let A := arc C a b
  have he : distMult A D = 0 := by
    apply empty_mult G.pos
    intro x hx y hy hxy
    have h' := (G.lens (hc ha) (hc hb) h).cut_aux (by norm_num : (-1:ℝ)^2=1)
      (hc (arc_sub hx)) (hc (arc_sub hy)) (mem_arc_ne hx).1 (mem_arc_ne hx).2
      (mem_arc_ne hy).1 (mem_arc_ne hy).2 hxy.ge (mem_bank.mp hx).2.le
    exact h'.asymm (mem_bank.mp hy).2
  have hu : 0 < distMult (C \ A) D := by
    have ha' : a ∈ C \ A := mem_sdiff.mpr ⟨ha,fun h => (mem_arc_ne h).1 rfl⟩
    have hb' : b ∈ C \ A := mem_sdiff.mpr ⟨hb,fun h => (mem_arc_ne h).2 rfl⟩
    exact distMult_pos_of_mem_distSet (h ▸ realize ha' hb' (ne_of_length h G.pos))
  have sub : A ⊆ C := arc_sub
  have hm := degree_lower sub hh
  have := G.sub_bound hc
  have := split_mult sub G.pos
  rw [between_comm,between_sum _ _ _ _ sub,between_self _ G.pos,between_comm] at hm
  change 2*(A.card+1) ≤ C.card+1
  omega

lemma parity_coloring (hc : C ⊆ X) (hh : ∀ a ∈ C, 1 < (shell C a D).card) :
    C.card = 2*(C.card/2) := by
  obtain ⟨f,hf⟩ := G.coloring
  let A := C.filter (fun x => f x = true)
  have ha : A ⊆ C := filter_subset _ _
  have he : distMult A D = 0 := empty_mult G.pos (fun _ hx _ hy h =>
    hf _ (hc (ha hx)) _ (hc (ha hy)) h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have ht (x) (hx : x ∈ C \ A) : f x = false := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    cases h : f x
    · rfl
    exact (hn (mem_filter.mpr ⟨hx,h⟩)).elim
  have hb : C \ A ⊆ C := sdiff_subset
  have hu : distMult (C \ A) D = 0 := empty_mult G.pos (fun _ hx _ hy h =>
    hf _ (hc (hb hx)) _ (hc (hb hy)) h ((ht _ hx).trans (ht _ hy).symm))
  have h₁ := degree_lower ha hh
  rw [between_comm,between_sum _ _ _ _ ha,between_self _ G.pos,between_comm] at h₁
  have h₂ := degree_lower hb hh
  rw [between_comm,between_sum _ _ _ _ ha,between_self _ G.pos] at h₂
  have := split_mult ha G.pos
  have := G.sub_bound hc
  have := card_sdiff_add_card_eq_card ha
  omega

theorem forest : Forest X D := by
  intro C hc h
  by_contra! hh
  have hp : C ⊆ active X D := by
    intro x hx
    obtain ⟨y,hy,_⟩ := one_lt_card.mp (hh _ hx)
    exact mem_pin (hc hx) (hc (shell_sub hy)) (mem_shell.mp hy).2
  have H := G.held.subset hp
  obtain ⟨a,ha⟩ := h
  have he := G.parity_coloring hc hh
  have hi (b) (hb : b ∈ shell C a D) : steps C a b = C.card/2 := by
    obtain ⟨hb,e⟩ := mem_shell.mp hb
    have := G.card_half hc hh ha hb e
    have := G.card_half hc hh hb ha ((dist_comm _ _).trans e)
    have := H.complement ha hb (ne_of_length e G.pos)
    omega
  obtain ⟨b,hb,c,hc',hn⟩ := one_lt_card.mp (hh _ ha)
  exact hn (H.step_injective ha (shell_sub hb) (shell_sub hc')
    (ne_of_length (mem_shell.mp hb).2 G.pos) (ne_of_length (mem_shell.mp hc').2 G.pos)
    ((hi _ hb).trans (hi _ hc').symm))

end Bad
end

section
lemma Forest.subset (F : Forest X D) (hc : C ⊆ X) : Forest C D :=
  fun _ hs h => F _ (hs.trans hc) h

lemma Forest.strict (F : Forest X D) (hd : 0 < D) (hc : C ⊆ X) (hne : C.Nonempty) :
    distMult C D < C.card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨x,hx,hs⟩ := F _ hc hne
    rw [mult_add hx hd]
    have hsz := card_erase_add_one hx
    by_cases hn : (C.erase x).Nonempty
    · have he := ih _ (erase_ssubset hx) ((erase_subset _ _).trans hc) hn
      have hsub : shell (C.erase x) x D ⊆ shell C x D :=
        fun y hy => mem_shell.mpr ⟨(mem_erase.mp (shell_sub hy)).2,(mem_shell.mp hy).2⟩
      have := card_le_card hsub
      omega
    rw [not_nonempty_iff_eq_empty.mp hn] at hsz ⊢
    rw [empty_mult hd (by simp)]
    simp [shell] at hsz ⊢
    omega

theorem first_cycle (hX : 5 ≤ X.card)
    (h : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) (hn : ¬ Forest X D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h'
  obtain ⟨E,B⟩ := bad_of_failure hX h'
  obtain ⟨p,hp,q,hq,_,hpq⟩ := (mem_distSet_iff _ _).mp B.mem
  have hD : D ≤ E := by
    by_contra! hde
    apply hn
    intro C hc hh
    obtain ⟨a,ha⟩ := hh
    refine ⟨a,ha,?_⟩
    have he : shell C a D = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb =>
      (B.bound _ (hc ha) _ (hc (shell_sub hb))).not_gt (by rw [(mem_shell.mp hb).2];exact hde)
    simp [he]
  have heq := hD.antisymm (hpq.symm.trans_le (h _ hp _ hq))
  exact hn (heq.symm ▸ B.forest)
end

section
lemma Top.outer_mutual (T : Top X D s) : Mutual (outer X D s) := by
  intro x hx
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨a,ha,h⟩ := active_support hv
    exact ⟨a,pin_outer ha,ne_of_length h T.pos,
      fun _ hz => (T.bound _ (outer_X hz) _ (active_sub ha)).trans_eq h.symm⟩
  obtain ⟨a,ha,h⟩ := active_support hr
  exact ⟨a,inner_outer ha,ne_of_length h T.positive,
    fun _ hz => (dist_comm _ _).trans_le ((T.rest_limit (inner_rest ha) (outer_X hz)).trans_eq h.symm)⟩

namespace Mutual
variable (M : Mutual C)
include M

lemma held : Held C := by
  intro x hx
  obtain ⟨y,_,_,h⟩ := M x hx
  exact ⟨y,h⟩

lemma incline (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : 0 < turn x a b) (h' : 0 < turn x b c)
    (hn : ∃ y ∈ C, dist x b < dist x y) :
    dist x a < dist x b ∨ dist x c < dist x b := by
  obtain ⟨p,hp,hbp,hs⟩ := M b hb
  have hxp : x ≠ p := by
    rintro rfl
    obtain ⟨y,hy,hy'⟩ := hn
    exact hy'.not_ge (by rw [dist_comm,dist_comm x];exact hs y hy)
  rcases (M.held.general hx hb hp (positive_turn_ne h).2.1 hxp hbp).lt_or_gt with h₁|h₁
  · have h₂ := (M.held.monge hx hp hb hc (by rwa [turn_swap,neg_pos]) h').2
    rw [dist_comm c x,dist_comm p b,dist_comm p c] at h₂
    exact Or.inr (by linarith only [h₂,hs c hc])
  have h₂ := (M.held.monge hx ha hb hp h h₁).1
  exact Or.inl (by linarith only [h₂,hs a ha])

lemma incline_dir (hx : x ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : 0 < e*turn x a b) (h' : 0 < e*turn x b c)
    (hn : ∃ y ∈ C, dist x b < dist x y) :
    dist x a < dist x b ∨ dist x c < dist x b := by
  rcases mul_pos_iff.mp h with he|he
  · exact M.incline hx ha hb hc he.2 (pos_of_mul_pos_right h' he.1.le) hn
  apply Or.symm
  exact M.incline hx hc hb ha (by rw [turn_swap,neg_pos];exact neg_of_mul_pos_right h' he.1.le)
    (by rw [turn_swap,neg_pos];exact he.2) hn

lemma two (hx : x ∈ C) (hr : 0 < r) (hn : ∃ y ∈ C, r < dist x y) :
    (shell C x r).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three h
  have h₁ (p q : Pt) (hp : p ∈ shell C x r) (hq : q ∈ shell C x r) (hpq : p ≠ q) :
      0 < turn x p q ∨ 0 < turn x q p := by
    rw [turn_swap x q,neg_pos]
    exact (M.held.general hx (shell_sub hp) (shell_sub hq) (ne_of_length (mem_shell.mp hp).2 hr)
      (ne_of_length (mem_shell.mp hq).2 hr) hpq).lt_or_gt.symm
  have no (p q u : Pt) (hp : p ∈ shell C x r) (hq : q ∈ shell C x r) (hu : u ∈ shell C x r)
      (h : 0 < turn x p q) (h' : 0 < turn x q u) : False := by
    have hh := M.incline hx (shell_sub hp) (shell_sub hq) (shell_sub hu) h h'
      (by rw [(mem_shell.mp hq).2];exact hn)
    simp [(mem_shell.mp hp).2,(mem_shell.mp hq).2,(mem_shell.mp hu).2] at hh
  rcases h₁ _ _ ha hb hab with k|k
  · rcases h₁ _ _ hb hc hbc with l|l
    · exact no a b c ha hb hc k l
    rcases h₁ _ _ ha hc hac with f|f
    · exact no a c b ha hc hb f l
    exact no c a b hc ha hb f k
  rcases h₁ _ _ ha hc hac with l|l
  · exact no b a c hb ha hc k l
  rcases h₁ _ _ hb hc hbc with f|f
  · exact no b c a hb hc ha f l
  exact no c b a hc hb ha f k

end Mutual

lemma Top.outer_s (T : Top X D s) (ha : a ∈ active X D) :
    (shell (outer X D s) a s).card ≤ 2 := by
  obtain ⟨b,hb,h⟩ := active_support ha
  exact T.outer_mutual.two (pin_outer ha) T.positive ⟨b,pin_outer hb,h ▸ T.gap⟩

lemma Top.outer_two (T : Top X D s) (ha : a ∈ outer X D s) (hr : 0 < r) (h : r < s) :
    (shell (outer X D s) a r).card ≤ 2 := by
  apply T.outer_mutual.two ha hr
  rcases mem_union.mp ha with hv|hw
  · obtain ⟨b,hb,he⟩ := active_support hv
    exact ⟨b,pin_outer hb,by rw [he];exact h.trans T.gap⟩
  obtain ⟨b,hb,he⟩ := active_support hw
  exact ⟨b,inner_outer hb,by rwa [he]⟩

lemma Top.outer_limit (T : Top X D s) (hr : 0 < r) (h : r < s) :
    distMult (outer X D s) r ≤ (outer X D s).card := by
  have := cap_mult hr (fun _ ha => T.outer_two ha hr h)
  omega
end
end

end
end Erdos132.First
