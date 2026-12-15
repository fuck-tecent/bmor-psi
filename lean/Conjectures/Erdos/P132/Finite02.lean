import Mathlib
import Conjectures.Erdos.P132.Finite01
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X : Finset Pt} {D s r : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}

section
lemma summit_out {u v : ℝ}
    (hu : sqR u v + 2*|u| ≤ 1 ∨ sqR u v + 2*|u| = 3)
    (hv : sqR u v + 2*|v| ≤ 1 ∨ sqR u v + 2*|v| = 3)
    (hne : ¬InBox u v) :
    (|u| = 1 ∧ v = 0) ∨ (u = 0 ∧ |v| = 1) ∨ (|u| = apex ∧ |v| = apex) := by
  have aux (z w : ℝ) (h : sqR z w + 2*|z| = 3) (hl : sqR z w + 2*|w| ≤ 1) :
      |z| = 1 ∧ w = 0 := by
    have hz : 1 ≤ |z| := by linarith [abs_nonneg w]
    have hn : sqR z w ≤ 1 := by linarith [abs_nonneg w]
    unfold sqR at hn
    rw [← sq_abs z] at hn
    have hw : w = 0 := sq_eq_zero_iff.mp (by nlinarith only [hn,hz,sq_nonneg w])
    exact ⟨by nlinarith only [hn,hz,sq_nonneg w],hw⟩
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (hne ⟨hu,hv⟩).elim
  · rw [sqR_swap] at hu hv
    exact Or.inr (Or.inl (aux v u hv hu).symm)
  · exact Or.inl (aux _ _ hu hv)
  have he : |u| = |v| := by linarith only [hu,hv]
  have h₁ : 0 < |v|+apex+1 := by linarith only [apex_range.1,abs_nonneg v]
  unfold sqR at hu
  rw [← sq_abs u,← sq_abs v,he] at hu
  have hi : |v| = apex := by
    apply mul_right_cancel₀ h₁.ne'
    linarith only [hu,apex_prop]
  exact Or.inr (Or.inr ⟨he.trans hi,hi⟩)

namespace Square
variable (Q : Square X D s a b c p C)
include Q

lemma xy (hx : x ∈ X) : summits 3 (C.u x) (C.v x) := by
  have lim (z : Pt) (hz : z ∈ X) : scaled (D/2) (dist x z) ≤ 1+3 := by
    have hh := (scaled_le C.pos dist_nonneg Q.pos.le).mpr (Q.bound _ hx _ hz)
    rw [scaled_twice Q.pos] at hh
    linarith only [hh]
  apply summits_of_bounds
  · rw [← Q.left];exact lim a Q.ha
  · rw [← Q.right];exact lim b Q.hb
  · rw [← Q.bottom];exact lim c Q.hc
  rw [← Q.upper];exact lim p Q.hd

lemma inner (hx : x ∈ rest X D) : InBox (C.u x) (C.v x) := by
  have lim (z : Pt) (hz : z ∈ X) : scaled (D/2) (dist x z) ≤ 1+1 := by
    have hh := (scaled_le C.pos dist_nonneg Q.positive.le).mpr (Q.rest_limit hx hz)
    rw [Q.norm] at hh
    linarith only [hh]
  apply summits_of_bounds
  · rw [← Q.left];exact lim a Q.ha
  · rw [← Q.right];exact lim b Q.hb
  · rw [← Q.bottom];exact lim c Q.hc
  rw [← Q.upper];exact lim p Q.hd

lemma near (hx : x ∈ rest X D) (hy : y ∈ rest X D) : scaled (D/2) (dist x y) ≤ bottomSq := by
  rw [C.metric]
  exact (Q.inner hx).pair (Q.inner hy)

lemma no_inner (hx : x ∈ rest X D) (hy : y ∈ rest X D) : dist x y ≠ s := by
  intro h
  have hh := Q.near hx hy
  rw [h,Q.norm] at hh
  linarith only [hh,bottom_range.2]

lemma outside (hx : x ∈ active X D) (hn : x ∉ box a b c p) :
    |C.u x| = apex ∧ |C.v x| = apex := by
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  have lim (z : Pt) (hz : z ∈ X) :
      scaled (D/2) (dist x z) ≤ 2 ∨ scaled (D/2) (dist x z) = 4 := by
    by_cases h : dist x z = D
    · right;rw [h,scaled_twice Q.pos]
    left
    exact ((scaled_le C.pos dist_nonneg Q.positive.le).mpr (Q.cap _ hx _ hz h)).trans_eq Q.norm
  have u (k l : ℝ) (ha : arm k l ≤ 2 ∨ arm k l = 4) (hb : toe k l ≤ 2 ∨ toe k l = 4) :
      sqR k l + 2*|k| ≤ 1 ∨ sqR k l + 2*|k| = 3 := by
    unfold arm at ha
    unfold toe at hb
    rcases le_total 0 k with h|h
    · rw [abs_of_nonneg h]
      exact ha.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    rw [abs_of_nonpos h]
    exact hb.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h₁ := lim a Q.ha
  have h₂ := lim b Q.hb
  have h₃ := lim c Q.hc
  have h₄ := lim p Q.hd
  rw [Q.left] at h₁
  rw [Q.right] at h₂
  rw [Q.bottom] at h₃
  rw [Q.upper] at h₄
  have hv := u _ _ h₃ h₄
  rw [sqR_swap] at hv
  have h' : ¬InBox (C.u x) (C.v x) := by
    intro h
    have hi := h.dual (Q.xy hy)
    change (C.u x-C.u y)^2+(C.v x-C.v y)^2 < 4 at hi
    rw [← C.metric,hxy,scaled_twice Q.pos] at hi
    exact hi.false
  rcases summit_out (u _ _ h₁ h₂) hv h' with h|h|h
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.1 with h₀|h₀
    · exact (hn ((C.inj (h₀.trans Q.ub.symm) (h.2.trans Q.vb.symm)).symm ▸
        (show b ∈ box a b c p by simp [box]))).elim
    exact (hn ((C.inj (h₀.trans Q.ua.symm) (h.2.trans Q.va.symm)).symm ▸
        (show a ∈ box a b c p by simp [box]))).elim
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.2 with h₀|h₀
    · exact (hn ((C.inj (h.1.trans Q.up.symm) (h₀.trans Q.vp.symm)).symm ▸
        (show p ∈ box a b c p by simp [box]))).elim
    exact (hn ((C.inj (h.1.trans Q.uc.symm) (h₀.trans Q.vc.symm)).symm ▸
        (show c ∈ box a b c p by simp [box]))).elim
  exact h

end Square
end
end

section
structure Fifth (X : Finset Pt) (D s : ℝ) (a b c p z : Pt) (C : Chart (D/2)) : Prop
    extends Square X D s a b c p C where
  hz : z ∈ active X D
  extra : z ∉ box a b c p
  uz : C.u z = apex
  vz : C.v z = apex

def offset (u v : ℝ) := sqR (u - apex) (v - apex)

variable {X : Finset Pt} {D s r : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}

lemma Square.fifth (Q : Square X D s a b c p C) (hn : active X D ≠ box a b c p) :
    ∃ a b c p z C, Fifth X D s a b c p z C := by
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (fun h => hn (Subset.antisymm h Q.sub))
  have hm : z ∉ box b a c p := by simpa [box,or_comm,or_assoc,or_left_comm] using hz'
  have hf : z ∉ box a b p c := by simpa [box,or_comm,or_assoc,or_left_comm] using hz'
  have hb : z ∉ box b a p c := by simpa [box,or_comm,or_assoc,or_left_comm] using hz'
  obtain ⟨hu,hv⟩ := Q.outside hz hz'
  have h₀ : 0 ≤ apex := by linarith only [apex_range.1]
  rcases (abs_eq h₀).mp hu with h₁|h₁ <;> rcases (abs_eq h₀).mp hv with h₂|h₂
  · exact ⟨a,b,c,p,z,C,Q,hz,hz',h₁,h₂⟩
  · exact ⟨a,b,p,c,z,C.flip,Q.flip,hz,hf,h₁,by change -C.v z = apex;linarith only [h₂]⟩
  · exact ⟨b,a,c,p,z,C.mirror,Q.mirror,hz,hm,by change -C.u z = apex;linarith only [h₁],h₂⟩
  exact ⟨b,a,p,c,z,C.mirror.flip,Q.mirror.flip,hz,hb,by change -C.u z = apex;linarith only [h₁],
    by change -C.v z = apex;linarith only [h₂]⟩

lemma offset_eq (u v : ℝ) :
    offset u v = 3 - 2*apex + sqR u v - 2*apex*(u+v) := by
  unfold offset sqR
  linarith only [apex_prop]

namespace Fifth

variable (F : Fifth X D s a b c p z C)
include F

lemma eq_dist (x : Pt) : scaled (D/2) (dist x z) = offset (C.u x) (C.v x) := by
  rw [C.metric,F.uz,F.vz]
  rfl

lemma limit_offset (hx : x ∈ rest X D) : offset (C.u x) (C.v x) ≤ 2 := by
  rw [← F.eq_dist]
  exact ((scaled_le C.pos dist_nonneg F.positive.le).mpr
    (F.rest_limit hx (active_sub F.hz))).trans_eq F.norm

lemma same (hx : x ∈ active X D) (hn : x ∉ box a b c p) : x = z := by
  obtain ⟨hu,hv⟩ := F.outside hx hn
  have hi : offset (C.u x) (C.v x) ≤ 2 ∨ offset (C.u x) (C.v x) = 4 := by
    rw [← F.eq_dist]
    by_cases h : dist x z = D
    · right;rw [h,scaled_twice F.pos]
    exact Or.inl (((scaled_le C.pos dist_nonneg F.positive.le).mpr
      (F.cap _ (active_sub hx) _ (active_sub F.hz) h)).trans_eq F.norm)
  have h₀ : 0 ≤ apex := by linarith only [apex_range.1]
  have hr : 2 < 4*apex^2 ∧ 4*apex^2 < 4 := by
    constructor <;> linarith only [apex_prop,apex_range.1,apex_range.2]
  unfold offset sqR at hi
  rcases (abs_eq h₀).mp hu with h₁|h₁ <;> rcases (abs_eq h₀).mp hv with h₂|h₂
  · exact C.inj (h₁.trans F.uz.symm) (h₂.trans F.vz.symm)
  all_goals rw [h₁,h₂] at hi;rcases hi with h|h <;> linarith only [hr.1,hr.2,h]

lemma act : active X D = insert z (box a b c p) := by
  refine Subset.antisymm ?_ (insert_subset_iff.mpr ⟨F.hz,F.sub⟩)
  intro u hu
  by_cases h : u ∈ box a b c p
  · exact mem_insert_of_mem h
  exact mem_insert.mpr (Or.inl (F.same hu h))

lemma size_five : (active X D).card = 5 := by
  rw [F.act,card_insert_of_notMem F.extra,F.card]

lemma outside_range (hx : x ∈ box a b c p) :
    scaled (D/2) (dist z x) < 1 ∨ scaled (D/2) (dist z x) = 4 := by
  simp only [box,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · right
    rw [F.left,F.uz,F.vz]
    unfold arm sqR
    linarith only [apex_prop]
  · left
    rw [F.right,F.uz,F.vz]
    unfold toe sqR
    linarith only [apex_prop,apex_range.1]
  · right
    rw [F.bottom,F.uz,F.vz]
    unfold arm sqR
    linarith only [apex_prop]
  left
  rw [F.upper,F.uz,F.vz]
  unfold toe sqR
  linarith only [apex_prop,apex_range.1]

lemma mult_restrict (hp : 0 < r) (h : 1 ≤ scaled (D/2) r) (h' : scaled (D/2) r < 4) :
    distMult (active X D) r = distMult (box a b c p) r := by
  have he : shell (box a b c p) z r = ∅ := by
    ext x
    simp only [mem_shell,notMem_empty,iff_false]
    rintro ⟨hx,he⟩
    have ht := F.outside_range hx
    rw [he] at ht
    exact ht.elim h.not_gt h'.ne
  rw [mult_add F.hz hp,F.act,erase_insert F.extra,he,card_empty,add_zero]

end Fifth
end

section
def tick (p : Prop) : ℕ := if p then 1 else 0

def profile (r : ℝ) (P : ℝ → Prop) (V : Finset Pt) (x : Pt) : ℕ :=
  ∑ z ∈ V, tick (P (scaled r (dist x z)))

def pick2 (t y : ℝ) : Prop := y = 2 ∨ y = t

def vecHits (P : ℝ → Prop) (u v : ℝ) := tick (P (arm u v)) + tick (P (toe u v))

def peak (u v : ℝ) := 1 + sqR u v + 2*|u|

variable {X V W : Finset Pt} {D d s r t : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}
    {P : ℝ → Prop} {u v : ℝ}

@[simp] lemma tick_yes {P : Prop} (h : P) : tick P = 1 := if_pos h
@[simp] lemma tick_no {P : Prop} (h : ¬ P) : tick P = 0 := if_neg h
lemma tick_le (p : Prop) : tick p ≤ 1 := by unfold tick;split <;> omega

lemma excess {α : Type*} {S : Finset α} {f : α → ℕ} {k m : ℕ}
    (he : (S.filter (fun x => k < f x)).card ≤ m) (h : ∀ x ∈ S, f x ≤ k+1) :
    ∑ x ∈ S, f x ≤ S.card*k+m := by
  have hl : ∑ x ∈ S, f x ≤ ∑ x ∈ S, (k + if k < f x then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    have := h _ hx
    split <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at hl
  omega

lemma one_profile (hr : 0 < r) (hs : 0 < s) (he : scaled r s = 2) (V : Finset Pt) (x : Pt) :
    profile r (fun y => y = 2) V x = (shell V x s).card := by
  simp only [profile,tick,shell,card_filter]
  apply sum_congr rfl
  intro y _
  have hm : scaled r (dist x y) = 2 ↔ dist x y = s := by
    rw [← he,scaled_eq hr dist_nonneg hs.le]
  simp only [hm]

lemma two_profile (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (he : scaled r s = 2) (hne : d < s) (V : Finset Pt) (x : Pt) :
    profile r (pick2 (scaled r d)) V x = (shell V x s).card + (shell V x d).card := by
  simp only [profile,shell,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have hm : scaled r (dist x y) = 2 ↔ dist x y = s := by
    rw [← he,scaled_eq hr dist_nonneg hs.le]
  unfold tick pick2
  simp only [hm,scaled_eq hr dist_nonneg hd.le]
  split_ifs <;> first | omega | grind

lemma one_sum (hr : 0 < r) (hs : 0 < s) (he : scaled r s = 2) (W V : Finset Pt) :
    ∑ x ∈ W, profile r (fun y => y = 2) V x = betweenCount V W s := by
  rw [between_comm]
  exact sum_congr rfl fun x _ => one_profile hr hs he V x

lemma two_sum (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (he : scaled r s = 2) (hne : d < s) (W V : Finset Pt) :
    ∑ x ∈ W, profile r (pick2 (scaled r d)) V x = betweenCount V W s + betweenCount V W d := by
  rw [between_comm V W s,between_comm V W d]
  unfold betweenCount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => two_profile hr hs hd he hne V x

lemma Square.box_profile (Q : Square X D s a b c p C) (P : ℝ → Prop) (x : Pt) :
    profile (D/2) P (box a b c p) x =
      vecHits P (C.u x) (C.v x) + vecHits P (C.v x) (C.u x) := by
  simp [profile,box,vecHits,Q.left,Q.right,Q.bottom,Q.upper,
    Q.ab_ne,Q.ac,Q.ad,Q.bc,Q.bd,Q.cp_ne,add_assoc]

lemma Fifth.profiles (F : Fifth X D s a b c p z C) (P : ℝ → Prop) (x : Pt) :
    profile (D/2) P (active X D) x = tick (P (offset (C.u x) (C.v x))) +
      (vecHits P (C.u x) (C.v x) + vecHits P (C.v x) (C.u x)) := by
  rw [F.act,← F.box_profile]
  unfold profile
  rw [sum_insert F.extra,F.eq_dist]

lemma InBox.flip (H : InBox u v) : InBox v u := by
  unfold InBox summits
  rw [sqR_swap]
  exact ⟨H.2,H.1⟩

lemma InBox.peak_le (H : InBox u v) : peak u v ≤ 2 := by unfold peak;linarith only [H.1]

lemma vecHits_large (H : InBox u v) (h : ∀ a, P a → 1.4 < a) :
    vecHits P u v = tick (P (peak u v)) := by
  unfold vecHits peak
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu,tick_no (show ¬P (toe u v) from fun he =>
      (h _ he).not_ge (by unfold toe; linarith only [hu,H.small])),add_zero]
    rfl
  rw [abs_of_nonpos hu,tick_no (show ¬P (arm u v) from fun he =>
    (h _ he).not_ge (by unfold arm;linarith only [hu,H.small])),zero_add,mul_neg,← sub_eq_add_neg]
  rfl

lemma Fifth.high_counts (F : Fifth X D s a b c p z C) (h : ∀ a, P a → 1.4 < a)
    (hx : x ∈ rest X D) :
    profile (D/2) P (active X D) x =
      tick (P (offset (C.u x) (C.v x))) + (tick (P (peak (C.u x) (C.v x))) +
        tick (P (peak (C.v x) (C.u x)))) := by
  rw [F.profiles,vecHits_large (F.inner hx) h,vecHits_large (F.inner hx).flip h]

lemma tick_triple {a b c : Prop} (h : 2 < tick a + (tick b + tick c)) : a ∧ b ∧ c := by
  unfold tick at h
  split_ifs at h <;> first | omega | tauto

lemma tick_pair {a b c : Prop} (h : 1 < tick a + (tick b + tick c)) :
    (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c) := by
  unfold tick at h
  split_ifs at h <;> first | omega | tauto
end

section
variable {u v x y r : ℝ}

section
lemma peak_abs (u v : ℝ) : peak u v = 1 + |u|^2 + |v|^2 + 2*|u| := by
  unfold peak sqR
  rw [sq_abs,sq_abs]
  ring

lemma offset_swap (u v : ℝ) : offset u v = offset v u := sqR_swap _ _

lemma peaks_equal (h : peak u v = peak v u) : |u| = |v| := by
  rw [peak_abs,peak_abs v] at h
  linarith only [h]

lemma peaks_unique (h : peak u v = peak x y) (h' : peak v u = peak y x) :
    |u| = |x| ∧ |v| = |y| := by
  rw [peak_abs,peak_abs x] at h
  rw [peak_abs,peak_abs y] at h'
  have hv : |v| = |y| + (|u|-|x|) := by linarith only [h,h']
  have hp : 0 < |u|+|x|+|v|+|y|+2 := by linarith [abs_nonneg u,abs_nonneg v,abs_nonneg x,abs_nonneg y]
  have hu : |u| = |x| := by
    apply mul_right_cancel₀ hp.ne'
    rw [hv] at h ⊢
    linarith only [h]
  exact ⟨hu,by linarith only [hu,hv]⟩

lemma corner_peaks : peak corner corner = 2 := by
  unfold peak sqR
  rw [abs_of_pos (by linarith [corner_range.1] : 0 < corner)]
  linarith only [corner_prop]

lemma InBox.peak_range (H : InBox u v) (h : peak u v = 2) :
    0.366 < |u| ∧ |u| < 0.415 := by
  unfold peak at h
  have hh : |u|^2 ≤ sqR u v := by rw [sq_abs];exact le_add_of_nonneg_right (sq_nonneg v)
  constructor
  · linarith only [H.bound,corner_prop,corner_range.1,h]
  nlinarith only [hh,h]

lemma InBox.positive_small (H : InBox u v) (h : peak u v = 2) (hu : 0 ≤ u) :
    offset u v < peak v u := by
  have h₁ := (H.peak_range h).1
  rw [abs_of_nonneg hu] at h₁
  have hlo : 0 < apex := by linarith only [apex_range.1]
  have hhi : 0 < 1-apex := by linarith only [apex_range.2]
  rw [offset_eq,peak,sqR_swap v]
  nlinarith only [apex_range.1,h₁,mul_nonneg hlo.le (show 0 ≤ v+|v| by linarith [neg_le_abs v]),
    mul_nonneg hhi.le (abs_nonneg v)]

lemma InBox.mixed (H : InBox u v) (h : peak u v = 2) (ho : offset u v ≤ 2)
    (hm : peak v u ≤ offset u v) : u < 0 ∧ 0 < v := by
  have hu : u < 0 := lt_of_not_ge fun he => hm.not_gt (H.positive_small h he)
  refine ⟨hu,?_⟩
  by_contra! hv
  have ht := (H.peak_range h).2
  unfold peak at h
  rw [abs_of_neg hu] at h ht
  rw [offset_eq] at ho
  nlinarith only [ho,h,apex_range.1,apex_range.2,ht,hv]

lemma InBox.apex_corner (H : InBox u v) (h : peak u v = 2) (ho : offset u v = 2) :
    1.42 < peak v u ∧ peak v u < 2 := by
  obtain ⟨hu,hv⟩ := H.mixed h ho.le (H.flip.peak_le.trans_eq ho.symm)
  have ht := H.peak_range h
  unfold peak at h
  rw [abs_of_neg hu] at h ht
  rw [offset_eq] at ho
  have e : apex*v = (1-apex)*(1+u) := by linarith only [ho,h]
  have hl : 0.125 < v := by
    by_contra! hn
    nlinarith only [e,hn,ht.2,apex_range.1,apex_range.2]
  have hh : v < 0.3 := by
    by_contra! hn
    nlinarith only [e,hn,hu,apex_range.1,apex_range.2]
  unfold peak
  rw [abs_of_pos hv,sqR_swap v]
  constructor <;> linarith only [h,ht.1,ht.2,hl,hh]

lemma high_diagonal (h : peak u v = peak v u) (hr : 1.42 ≤ peak u v) (ho : offset u v ≤ 2) :
    offset u v < peak u v := by
  have he := peaks_equal h
  have hlo : 0.178 < |u| := by
    by_contra! hn
    rw [peak_abs,← he] at hr
    nlinarith only [hr,hn,abs_nonneg u]
  have hs : 0 ≤ u+v := by
    by_contra! hsum
    have hv : u = v := (abs_eq_abs.mp he).resolve_right (by intro hh;linarith only [hh,hsum])
    have h₁ : u = -|u| := by
      rw [abs_of_neg (show u < 0 by linarith only [hv,hsum])]
      ring
    have h₂ : v = -|u| := by
      rw [he,abs_of_neg (show v < 0 by linarith only [hv,hsum])]
      ring
    have h₃ : 1 < |u|+apex := by linarith only [hlo,apex_range.1]
    unfold offset sqR at ho
    nth_rw 1 [h₁] at ho
    rw [h₂] at ho
    nlinarith only [ho,h₃]
  rw [offset_eq,peak]
  nlinarith only [apex_range.1,hlo,hs]

lemma double_square (ha : peak u v = 2) (hb : peak v u = 2)
    (ho : offset u v ≤ 2) :
    |u| = corner ∧ |v| = corner ∧
      ((u = corner ∧ v = corner) ∨ (1.42 < offset u v ∧ offset u v < 2)) := by
  have hs := peaks_unique (ha.trans corner_peaks.symm) (hb.trans corner_peaks.symm)
  have hp : 0 < corner := by linarith only [corner_range.1]
  rw [abs_of_pos hp] at hs
  refine ⟨hs.1,hs.2,?_⟩
  rcases (abs_eq hp.le).mp hs.1 with h₁|h₁ <;> rcases (abs_eq hp.le).mp hs.2 with h₂|h₂
  · exact Or.inl ⟨h₁,h₂⟩
  all_goals
    right
    rw [h₁,h₂,offset_eq] at ho ⊢
    unfold sqR at ho ⊢
    constructor <;> nlinarith only [ho,apex_range.1,apex_range.2,corner_range.1,corner_range.2,
      corner_prop,apex_prop]
end
end

section
variable {X V : Finset Pt} {D d s r t : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}

section
lemma in_scaled_gap (H : Third X D s t) (hr : 0 < r)
    (hx : x ∈ X) (hy : y ∈ X) (h : scaled r t < scaled r (dist x y))
    (h' : scaled r (dist x y) < scaled r s) : False :=
  ((scaled_lt hr H.tpos.le dist_nonneg).mp h).not_ge
    (H.cap_t hx hy ((scaled_lt hr dist_nonneg H.positive.le).mp h'))

lemma one_double_lower (T : Top X D s) (hr : 0 < r) (he : scaled r s = 2)
    (hf : distMult (active X D) s ≤ 4) (hn : distMult (rest X D) s = 0) :
    X.card ≤ (∑ x ∈ rest X D, profile r (fun y => y = 2) (active X D) x) + 3 := by
  rw [one_sum hr T.positive he]
  have := T.decomposition
  have := T.many
  omega

lemma two_double_lower (H : Third X D s t) (hr : 0 < r) (he : scaled r s = 2)
    (hf : distMult (active X D) s ≤ 4) (hn : distMult (rest X D) s = 0)
    (hf' : distMult (active X D) t = 0) :
    2*X.card ≤ (∑ x ∈ rest X D, profile r (pick2 (scaled r t)) (active X D) x) +
      distMult (rest X D) t + 2 := by
  rw [two_sum hr H.positive H.tpos he H.lt]
  have hh : distMult X t = distMult (active X D) t + distMult (rest X D) t +
      betweenCount (active X D) (rest X D) t := split_mult active_sub H.tpos
  have := H.decomposition
  have := H.many
  have := H.many_t
  omega

namespace Square

variable (Q : Square X D s a b c p C)
include Q

lemma rest_zero : distMult (rest X D) s = 0 :=
  empty_mult Q.positive (fun _ hx _ hy => Q.no_inner hx hy)

lemma rest_third_zero (H : Third X D s t) (h : bottomSq < scaled (D/2) t) :
    distMult (rest X D) t = 0 := by
  apply empty_mult H.tpos
  intro x hx y hy he
  have hh := Q.near hx hy
  rw [he] at hh
  exact h.not_ge hh

lemma box_four : distMult (box a b c p) s ≤ 4 := by
  have hl (u : Pt) (hu : u ∈ box a b c p) : (shell (box a b c p) u s).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ Q.sub)).trans (Q.two Q.positive Q.gap (Q.sub hu))
  have := cap_mult Q.positive hl
  rw [Q.card] at this
  omega

lemma box_zero (H : Third X D s t) : distMult (box a b c p) t = 0 := by
  apply empty_mult H.tpos
  have hh (u v : Pt) (huv : dist u v = s) : dist u v ≠ t ∧ dist v u ≠ t :=
    ⟨fun h => H.lt.ne (h.symm.trans huv),fun h => H.lt.ne (h.symm.trans ((dist_comm _ _).trans huv))⟩
  have hd (u v : Pt) (huv : dist u v = D) : dist u v ≠ t ∧ dist v u ≠ t :=
    ⟨fun h => (H.lt.trans H.gap).ne (h.symm.trans huv),
      fun h => (H.lt.trans H.gap).ne (h.symm.trans ((dist_comm _ _).trans huv))⟩
  obtain ⟨hac,hap,hbc,hbp⟩ := Q.sides
  obtain ⟨h₁,h₂⟩ := hd a b Q.ab
  obtain ⟨h₃,h₄⟩ := hd c p Q.cd
  obtain ⟨h₅,h₆⟩ := hh a c hac
  obtain ⟨h₇,h₈⟩ := hh a p hap
  obtain ⟨h₉,h₁₀⟩ := hh b c hbc
  obtain ⟨h₁₁,h₁₂⟩ := hh b p hbp
  simp only [box,mem_insert,mem_singleton]
  rintro u (rfl|rfl|rfl|rfl) v (rfl|rfl|rfl|rfl) <;>
    first | assumption | rw [dist_self];exact H.tpos.ne

lemma horizontal (x : Pt) : ∃ z ∈ X, scaled (D/2) (dist x z) = peak (C.u x) (C.v x) := by
  rcases le_total 0 (C.u x) with h|h
  · exact ⟨a,Q.ha,by rw [Q.left,peak,abs_of_nonneg h];rfl⟩
  exact ⟨b,Q.hb,by rw [Q.right,peak,abs_of_nonpos h,mul_neg,← sub_eq_add_neg];rfl⟩

lemma vertical (x : Pt) : ∃ z ∈ X, scaled (D/2) (dist x z) = peak (C.v x) (C.u x) := by
  rcases le_total 0 (C.v x) with h|h
  · exact ⟨c,Q.hc,by rw [Q.bottom,peak,abs_of_nonneg h];rfl⟩
  exact ⟨p,Q.hd,by rw [Q.upper,peak,abs_of_nonpos h,mul_neg,← sub_eq_add_neg];rfl⟩

end Square

namespace Fifth

variable (F : Fifth X D s a b c p z C)
include F

lemma five_four : distMult (active X D) s ≤ 4 := by
  rw [F.mult_restrict F.positive (by rw [F.norm];norm_num) (by rw [F.norm];norm_num)]
  exact F.box_four

lemma five_zero (H : Third X D s t) (ht : 1.42 < scaled (D/2) t) :
    distMult (active X D) t = 0 := by
  have hh := (scaled_lt C.pos H.tpos.le F.positive.le).mpr H.lt
  rw [F.norm] at hh
  rw [F.mult_restrict H.tpos (by linarith only [ht]) (by linarith only [hh])]
  exact F.box_zero H

end Fifth
end
end

section
variable {W : Finset Pt} {u v x y r k l : ℝ} {C : Chart r}

section
lemma Chart.embed (C : Chart r) (A B : Finset ℝ)
    (h : ∀ x ∈ W, C.u x ∈ A ∧ C.v x ∈ B) : W.card ≤ A.card*B.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (C.u x,C.v x))
  · exact fun _ hx => mem_product.mpr (h _ hx)
  intro a _ b _ hh
  exact C.inj (congrArg Prod.fst hh) (congrArg Prod.snd hh)

lemma abspair (h : |u| = k) : u ∈ ({k,-k} : Finset ℝ) := by
  rw [mem_insert,mem_singleton]
  exact (abs_eq (by rw [← h];exact abs_nonneg _)).mp h

lemma pair_card (k : ℝ) : ({k,-k} : Finset ℝ).card ≤ 2 := by
  have := card_insert_le k ({-k} : Finset ℝ)
  simpa using this

lemma Chart.four (C : Chart r) (h : ∀ x ∈ W, |C.u x| = k ∧ |C.v x| = l) :
    W.card ≤ 4 := (C.embed {k,-k} {l,-l}
      (fun _ hx => ⟨abspair (h _ hx).1,abspair (h _ hx).2⟩)).trans
        (Nat.mul_le_mul (pair_card k) (pair_card l))

lemma Chart.two (C : Chart r) (h : ∀ x ∈ W, |C.u x| = k ∧ C.v x = 0) :
    W.card ≤ 2 := by
  have hi := (C.embed {k,-k} {0} (fun _ hx =>
    ⟨abspair (h _ hx).1,mem_singleton.mpr (h _ hx).2⟩))
  rw [card_singleton,mul_one] at hi
  exact hi.trans (pair_card k)

lemma Chart.three_classes (C : Chart r) (A B : ℝ → ℝ → Prop)
    (hA : ∀ u v x y, A u v → A x y → u=x ∧ v=y)
    (hB : ∀ u v x y, B u v → B x y → u=x ∧ v=y)
    (h : ∀ x ∈ W, (|C.u x| = corner ∧ |C.v x| = corner) ∨
      A (C.u x) (C.v x) ∨ B (C.u x) (C.v x)) : W.card ≤ 6 := by
  let K := W.filter fun x => |C.u x| = corner ∧ |C.v x| = corner
  let L := W.filter fun x => A (C.u x) (C.v x)
  let M := W.filter fun x => B (C.u x) (C.v x)
  have hK : K.card ≤ 4 := C.four (k := corner) (l := corner) (fun _ hx => (mem_filter.mp hx).2)
  have hL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hu,hv⟩ := hA _ _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact C.inj hu hv
  have hM : M.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hu,hv⟩ := hB _ _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact C.inj hu hv
  have hs : W ⊆ K ∪ (L ∪ M) := by
    intro x hx
    simp only [K,L,M,mem_union,mem_filter,hx,true_and]
    exact h _ hx
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le L M
  omega

def signedPeaks (k u v : ℝ) : Prop := u < 0 ∧ 0 < v ∧ peak u v = 2 ∧ peak v u = k

lemma signed_unique (h : signedPeaks k u v) (h' : signedPeaks k x y) : u=x ∧ v=y := by
  have hh := peaks_unique (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm)
  simpa [abs_of_neg h.1,abs_of_neg h'.1,abs_of_pos h.2.1,abs_of_pos h'.2.1] using hh

lemma InBox.all_three (H : InBox u v) (ho : offset u v ≤ 2) (hk : 1.42 < k)
    (h : pick2 k (offset u v)) (ha : pick2 k (peak u v)) (hb : pick2 k (peak v u)) :
    (|u| = corner ∧ |v| = corner) ∨ signedPeaks k u v ∨ signedPeaks k v u := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · obtain ⟨hu,hv,_⟩ := double_square ha hb ho
    exact Or.inl ⟨hu,hv⟩
  · have he : peak v u ≤ offset u v := by rcases h with h|h <;> linarith only [ho,h,hb,H.flip.peak_le]
    obtain ⟨hu,hv⟩ := H.mixed ha ho he
    exact Or.inr (Or.inl ⟨hu,hv,ha,hb⟩)
  · rw [offset_swap] at ho h
    have he : peak u v ≤ offset v u := by rcases h with h|h <;> linarith only [ho,h,ha,H.peak_le]
    obtain ⟨hv,hu⟩ := H.flip.mixed hb ho he
    exact Or.inr (Or.inr ⟨hv,hu,hb,ha⟩)
  have ht := high_diagonal (ha.trans hb.symm) (hk.le.trans_eq ha.symm) ho
  rcases h with h|h <;> linarith only [ht,h,ha,H.peak_le]
end
end

section
variable {X : Finset Pt} {D s t : ℝ} {a b c p x y z : Pt} {C : Chart (D/2)}

section
namespace Fifth
variable (F : Fifth X D s a b c p z C)
include F

lemma double (H : Third X D s t) (ht : scaled (D/2) t ≤ 1.42) (hx : x ∈ rest X D)
    (hh : 1 < profile (D/2) (fun i => i = 2) (active X D) x) :
    C.u x = corner ∧ C.v x = corner ∧
      profile (D/2) (fun i => i = 2) (active X D) x ≤ 2 := by
  have avoid (i : ℝ) (h : ∃ u ∈ X, scaled (D/2) (dist x u) = i)
      (hl : 1.42 < i) (hr : i < 2) : False := by
    obtain ⟨u,hu,he⟩ := h
    exact in_scaled_gap H C.pos (rest_sub hx) hu ((ht.trans_lt hl).trans_eq he.symm)
      (he.trans_lt (hr.trans_eq F.norm.symm))
  have hb := F.inner hx
  have eq := F.high_counts (P := fun i => i = 2) (by intro i hi;linarith) hx
  rw [eq] at hh ⊢
  have ht₁ (h : offset (C.u x) (C.v x) = 2) (hk : peak (C.u x) (C.v x) = 2) : False :=
    (hb.apex_corner hk h).elim (avoid _ (F.vertical x))
  have ht₂ (h : offset (C.u x) (C.v x) = 2) (hk : peak (C.v x) (C.u x) = 2) : False :=
    (hb.flip.apex_corner hk ((offset_swap _ _).trans h)).elim (avoid _ (F.horizontal x))
  rcases tick_pair hh with h|h|h
  · exact (ht₁ h.1 h.2).elim
  · exact (ht₂ h.1 h.2).elim
  obtain ⟨_,_,ht⟩ := double_square h.1 h.2 (F.limit_offset hx)
  have hm := ht.resolve_right (fun q =>
    avoid _ ⟨z,active_sub F.hz,F.eq_dist _⟩ q.1 q.2)
  refine ⟨hm.1,hm.2,?_⟩
  rw [tick_no (fun e => ht₁ e h.1),tick_yes h.1,tick_yes h.2]

lemma high (H : Third X D s t) : 1.42 < scaled (D/2) t := by
  by_contra! ht
  let f := profile (D/2) (fun i => i = 2) (active X D)
  have h : ((rest X D).filter (fun x => 1 < f x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have u := F.double H ht hx hx'
    have v := F.double H ht hy hy'
    exact C.inj (u.1.trans v.1.symm) (u.2.1.trans v.2.1.symm)
  have hh := excess h (by
    intro x hx
    by_cases h' : 1 < f x
    · exact (F.double H ht hx h').2.2
    omega)
  have hl := one_double_lower F.toTop C.pos F.norm F.five_four F.rest_zero
  change X.card ≤ (∑ x ∈ rest X D, f x) + 3 at hl
  have := F.size_five
  have := card_rest X D
  omega

theorem impossible : False := by
  obtain ⟨t,H⟩ := F.third_top
  let k := scaled (D/2) t
  let f := profile (D/2) (pick2 k) (active X D)
  have hk : 1.42 < k := F.high H
  have eq (x : Pt) (hx : x ∈ rest X D) := F.high_counts (P := pick2 k) (by
    intro i hi
    rcases hi with h|h <;> linarith only [h,hk]) hx
  have h : ((rest X D).filter (fun x => 2 < f x)).card ≤ 6 := by
    apply C.three_classes (signedPeaks k) (fun u v => signedPeaks k v u)
      (fun _ _ _ _ h h' => signed_unique h h') (fun _ _ _ _ h h' => (signed_unique h h').symm)
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hh := tick_triple (hx'.trans_eq (eq x hx))
    exact (F.inner hx).all_three (F.limit_offset hx) hk hh.1 hh.2.1 hh.2.2
  have hh := excess h (by
    intro x hx
    change profile _ _ _ _ ≤ _
    rw [eq x hx]
    unfold tick
    split_ifs <;> omega)
  have hl := two_double_lower H C.pos F.norm F.five_four F.rest_zero (F.five_zero H hk)
  rw [F.rest_third_zero H (bottom_range.2.trans (by linarith only [hk] : 1.1 < k))] at hl
  change 2*X.card ≤ (∑ x ∈ rest X D, f x) + 0 + 2 at hl
  have := F.size_five
  have := card_rest X D
  omega

end Fifth
end
end

section
variable {X V : Finset Pt} {D s r t u v : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}

section
lemma InBox.second_high (H : InBox u v) (h : peak u v = 2) : 1.1 < peak v u := by
  have he := (H.peak_range h).2
  unfold peak at h ⊢
  rw [sqR_swap v]
  linarith only [he,h,abs_nonneg v]

lemma corner_opposites {r : ℝ} (A : Chart r)
    (h : ∀ x ∈ V, |A.u x| = corner ∧ |A.v x| = corner)
    (hh : ∀ x ∈ V, ∀ y ∈ V, scaled r (dist x y) < bottomSq) : V.card ≤ 2 := by
  let f (x : Pt) : Bool := decide (A.u x = A.v x)
  have hi : Set.InjOn f (V : Set Pt) := by
    intro x hx y hy e
    obtain ⟨hx₀,hx₁⟩ := h _ hx
    obtain ⟨hy₀,hy₁⟩ := h _ hy
    have he : A.u x = A.v x ↔ A.u y = A.v y := by simpa [f] using e
    have hv := abs_eq_abs.mp (hx₀.trans hx₁.symm)
    have hw := abs_eq_abs.mp (hy₀.trans hy₁.symm)
    have hl := abs_eq_abs.mp (hx₀.trans hy₀.symm)
    by_cases h₀ : A.u x = A.u y
    · exact A.inj h₀ (by grind)
    have h₁ := hl.resolve_left h₀
    have h₂ : A.v x = -A.v y := by grind
    have hd := hh _ hx _ hy
    rw [A.metric,h₁,h₂] at hd
    unfold bottomSq at hd
    have h₃ : (A.u y)^2 = corner^2 := by rw [← sq_abs,hy₀]
    have h₄ : (A.v y)^2 = corner^2 := by rw [← sq_abs,hy₁]
    linarith only [hd,h₃,h₄]
  have hn := card_le_univ (V.image f)
  rw [card_image_of_injOn hi] at hn
  simpa using hn

namespace Square
variable (Q : Square X D s a b c p C)
include Q

lemma double_rim (H : Third X D s t) (he : active X D = box a b c p)
    (ht : scaled (D/2) t < bottomSq) (hx : x ∈ rim X D s) :
    |C.u x| = corner ∧ |C.v x| = corner := by
  have hi := Q.inner (rim_sub hx)
  have hq : peak (C.u x) (C.v x) = 2 ∨ peak (C.v x) (C.u x) = 2 := by
    obtain ⟨_,y,hy,hxy⟩ := mem_active.mp (mem_rim.mp hx).2
    have hV : y ∈ active X D := by
      by_contra hn
      exact Q.no_inner (rim_sub hx) (mem_rest.mpr ⟨hy,hn⟩) hxy
    have hp := card_pos.mpr (show (shell (box a b c p) x s).Nonempty from
      ⟨y,mem_shell.mpr ⟨he ▸ hV,hxy⟩⟩)
    have hl : ∀ i : ℝ, i=2 → 1.4 < i := by intro i h;linarith
    rw [← one_profile C.pos Q.positive Q.norm,Q.box_profile,vecHits_large hi hl,
      vecHits_large hi.flip hl] at hp
    by_contra! hn
    rw [tick_no hn.1,tick_no hn.2] at hp
    omega
  have h₂ (i : ℝ) (h : ∃ u ∈ X, scaled (D/2) (dist x u) = i)
      (hl : 1.1 < i) (hr : i ≤ 2) : i = 2 := by
    obtain ⟨u,hu,hu'⟩ := h
    apply hr.eq_or_lt.resolve_right
    intro hn
    exact in_scaled_gap H C.pos (rim_subset hx) hu
      (((ht.trans bottom_range.2).trans hl).trans_eq hu'.symm) (hu'.trans_lt (hn.trans_eq Q.norm.symm))
  have ht' : peak (C.u x) (C.v x) = 2 ∧ peak (C.v x) (C.u x) = 2 := by
    rcases hq with hq|hq
    · exact ⟨hq,h₂ _ (Q.vertical x) (hi.second_high hq) hi.flip.peak_le⟩
    exact ⟨h₂ _ (Q.horizontal x) (hi.flip.second_high hq) hi.peak_le,hq⟩
  have h := peaks_unique (ht'.1.trans corner_peaks.symm) (ht'.2.trans corner_peaks.symm)
  rwa [abs_of_pos (show 0 < corner by linarith [corner_range.1])] at h

lemma third_high (H : Third X D s t) (he : active X D = box a b c p) :
    bottomSq ≤ scaled (D/2) t := by
  by_contra! ht
  have h : (rim X D s).card ≤ 2 := by
    apply corner_opposites C (fun _ hx => Q.double_rim H he ht hx)
    intro x hx y hy
    have hl := lt_of_le_of_ne (Q.rest_limit (rim_sub hx) (rim_subset hy))
      (Q.no_inner (rim_sub hx) (rim_sub hy))
    exact ((scaled_le C.pos dist_nonneg H.tpos.le).mpr
      (H.cap_t (rim_subset hx) (rim_subset hy) hl)).trans_lt ht
  have hs (x : Pt) (hx : x ∈ rest X D) : (shell (box a b c p) x s).card ≤ 2 := by
    have hi := Q.inner hx
    have hl : ∀ i : ℝ, i=2 → 1.4 < i := by intro i h;linarith
    rw [← one_profile C.pos Q.positive Q.norm,Q.box_profile,vecHits_large hi hl,
      vecHits_large hi.flip hl]
    exact Nat.add_le_add (tick_le _) (tick_le _)
  have hb : betweenCount (centers X D s) (rim X D s) s ≤ (rim X D s).card*2 := by
    rw [between_comm]
    apply bound_between
    intro x hx
    have hh : centers X D s ⊆ box a b c p := he ▸ centers_sub
    exact (card_le_card (filter_subset_filter _ hh)).trans (hs x (rim_sub hx))
  have hh := Q.many
  rw [Q.split_s,Q.rest_zero,he] at hh
  have := Q.box_four
  have := Q.nine
  omega

end Square
end
end

section
variable {X : Finset Pt} {D s t k u v : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}

section
lemma hit_pair (h : 1 < vecHits (pick2 k) u v) : pick2 k (arm u v) ∧ pick2 k (toe u v) := by
  unfold vecHits tick at h
  split_ifs at h <;> first | omega | tauto

lemma hit_one (h : 0 < vecHits (pick2 k) u v) : pick2 k (arm u v) ∨ pick2 k (toe u v) := by
  unfold vecHits tick at h
  split_ifs at h <;> first | omega | tauto

lemma vec_two (k u v : ℝ) : vecHits (pick2 k) u v ≤ 2 :=
  Nat.add_le_add (tick_le _) (tick_le _)

lemma InBox.doubled (H : InBox u v) (hk : 1 < k) (h : 1 < vecHits (pick2 k) u v) :
    u = 0 ∧ 1+sqR u v = k := by
  obtain ⟨ha,hb⟩ := hit_pair h
  unfold pick2 arm at ha
  unfold pick2 toe at hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> constructor <;>
    linarith only [ha,hb,hk,H.small]

lemma InBox.axis (H : InBox u v) (hk : 1 < k)
    (ha : 1 < vecHits (pick2 k) u v) (hb : 0 < vecHits (pick2 k) v u) :
    u = 0 ∧ |v| = (2-k)/2 ∧ 1.1 < k := by
  obtain ⟨hu,he⟩ := H.doubled hk ha
  have hv : v ≠ 0 := by
    intro hv
    rw [hu,hv,sqR] at he
    linarith only [he,hk]
  have h₁ : peak v u = 2 := by
    have he' := hit_one hb
    unfold pick2 arm toe at he'
    rw [sqR_swap v] at he'
    unfold peak
    rw [sqR_swap v]
    rcases he' with (h|h)|(h|h)
    · rw [abs_of_nonneg (show 0 ≤ v by linarith only [he,h,H.small])]
      linarith only [h]
    · exact (hv (by linarith only [he,h])).elim
    · rw [abs_of_nonpos (show v ≤ 0 by linarith only [he,h,H.small])]
      linarith only [h]
    exact (hv (by linarith only [he,h])).elim
  have ht := H.flip.second_high h₁
  unfold peak at ht h₁
  rw [hu,abs_zero] at ht
  rw [hu] at he h₁
  rw [sqR_swap v] at h₁
  exact ⟨hu,by linarith only [h₁,he],by linarith only [he,ht]⟩

lemma InBox.axis_count (H : InBox u v) (hk : 1 < k) :
    vecHits (pick2 k) u v + vecHits (pick2 k) v u ≤ 3 := by
  by_contra! h
  have h₁ := vec_two k u v
  have h₂ := vec_two k v u
  obtain ⟨hu,he⟩ := H.doubled hk (by omega)
  have hv := (H.flip.doubled hk (by omega)).1
  rw [hu,hv,sqR] at he
  linarith only [he,hk]

lemma InBox.axis_class (H : InBox u v) (hk : 1 < k)
    (h : 2 < vecHits (pick2 k) u v + vecHits (pick2 k) v u) :
    (u=0 ∧ |v|=(2-k)/2 ∨ |u|=(2-k)/2 ∧ v=0) ∧ 1.1 < k := by
  have h₁ := vec_two k u v
  have h₂ := vec_two k v u
  by_cases hh : 1 < vecHits (pick2 k) u v
  · obtain ⟨hu,hv,ht⟩ := H.axis hk hh (by omega)
    exact ⟨Or.inl ⟨hu,hv⟩,ht⟩
  obtain ⟨hv,hu,ht⟩ := H.flip.axis hk (by omega) (by omega)
  exact ⟨Or.inr ⟨hu,hv⟩,ht⟩

lemma axes_card {W : Finset Pt} {r : ℝ} (A : Chart r)
    (h : ∀ x ∈ W, (A.u x = 0 ∧ |A.v x| = k) ∨ (|A.u x| = k ∧ A.v x = 0)) :
    W.card ≤ 4 := by
  let U := W.filter fun x => A.u x = 0 ∧ |A.v x| = k
  let V := W.filter fun x => |A.u x| = k ∧ A.v x = 0
  have hU : U.card ≤ 2 := A.swap.two (k := k) fun _ hx => (mem_filter.mp hx).2.symm
  have hV : V.card ≤ 2 := A.two (k := k) fun _ hx => (mem_filter.mp hx).2
  have hs : W ⊆ U ∪ V := by
    intro x hx
    simp only [U,V,mem_union,mem_filter,hx,true_and]
    exact h _ hx
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add hU hV)
end
end

section
variable {X : Finset Pt} {D s t k : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}

section
namespace Square
variable (Q : Square X D s a b c p C)
include Q

lemma rest_third_two (H : Third X D s t) (ht : bottomSq ≤ scaled (D/2) t) :
    distMult (rest X D) t ≤ 2 := by
  let A := active (rest X D) t
  have hh (x y : Pt) (hx : x ∈ rest X D) (hy : y ∈ rest X D) (he : dist x y = t) :
      |C.u x| = corner ∧ |C.v x| = corner ∧ C.u y = -C.u x ∧ C.v y = -C.v x := by
    apply (Q.inner hx).far (Q.inner hy)
    change bottomSq ≤ (C.u x-C.u y)^2 + (C.v x-C.v y)^2
    rw [← C.metric,he]
    exact ht
  have ha : A.card ≤ 4 := by
    apply C.four (k := corner) (l := corner)
    intro x hx
    obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
    have h := hh _ _ hx hy hxy
    exact ⟨h.1,h.2.1⟩
  have hd (x : Pt) (hx : x ∈ A) : (shell A x t).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    obtain ⟨hz,hxz⟩ := mem_shell.mp hz
    have h₁ := (hh _ _ (active_sub hx) (active_sub hy) hxy).2.2
    have h₂ := (hh _ _ (active_sub hx) (active_sub hz) hxz).2.2
    exact C.inj (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)
  have hl := cap_mult H.tpos hd
  rw [← active_eq]
  change distMult A t ≤ 2
  omega

lemma only_four (he : active X D = box a b c p) : False := by
  obtain ⟨t,H⟩ := Q.third_top
  let k := scaled (D/2) t
  let f := profile (D/2) (pick2 k) (box a b c p)
  have hk : bottomSq ≤ k := Q.third_high H he
  have hk' := bottom_range.1.trans_le hk
  let A := (rest X D).filter fun x => 2 < f x
  have cls (x : Pt) (hx : x ∈ A) :
      (C.u x = 0 ∧ |C.v x|=(2-k)/2 ∨ |C.u x|=(2-k)/2 ∧ C.v x=0) ∧ 1.1 < k := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    apply (Q.inner hx).axis_class hk'
    rwa [← Q.box_profile]
  have ha : A.card ≤ 4 := axes_card C (k := (2-k)/2) (fun _ hx => (cls _ hx).1)
  have hf (x : Pt) (hx : x ∈ rest X D) : f x ≤ 2+1 := by
    unfold f
    rw [Q.box_profile]
    exact (Q.inner hx).axis_count hk'
  have hl := two_double_lower H C.pos Q.norm (by rw [he]; exact Q.box_four)
    Q.rest_zero (by rw [he];exact Q.box_zero H)
  have hl' : 2*X.card ≤ (∑ x ∈ rest X D, f x) + distMult (rest X D) t + 2 := by
    rw [he] at hl
    exact hl
  have hs := card_rest X D
  rw [he,Q.card] at hs
  by_cases hn : A.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hi := Q.rest_third_zero H (bottom_range.2.trans (cls x hx).2)
    have hu := excess (f := f) (S := rest X D) (k := 2) ha hf
    omega
  have hi := Q.rest_third_two H hk
  have h₀ : A.card ≤ 0 := (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le
  have hu := excess (f := f) (S := rest X D) (k := 2) h₀ hf
  omega

theorem impossible : False := by
  by_cases he : active X D = box a b c p
  · exact Q.only_four he
  obtain ⟨_,_,_,_,_,_,F⟩ := Q.fifth he
  exact F.impossible

end Square

theorem Loose.ratio (L : Loose X D s a b c p) : D^2 < 2*s^2 := by
  by_contra! h
  obtain ⟨_,Q⟩ := L.frame h
  exact Q.impossible
end
end

section

structure Across (X : Finset Pt) (D s : ℝ) (a b : Pt) (C : Chart (D/2)) : Prop extends Top X D s where
  ha : a ∈ X
  hb : b ∈ X
  ab : dist a b = D
  ua : C.u a = -1
  va : C.v a = 0
  ub : C.u b = 1
  vb : C.v b = 0

variable {X : Finset Pt} {D s : ℝ} {a b x y z : Pt} {C : Chart (D/2)}

lemma Top.across (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (he : dist a b = D) :
    ∃ C : Chart (D/2), Across X D s a b C := by
  obtain ⟨C,u,v,w,k⟩ := Chart.axis (half_pos T.pos)
    (show dist a b = 2*(D/2) by linarith only [he])
  exact ⟨C,T,ha,hb,he,u,v,w,k⟩

namespace Across
variable (A : Across X D s a b C)
include A

lemma flip : Across X D s a b C.flip := ⟨A.toTop,A.ha,A.hb,A.ab,A.ua,
  by change -C.v a = 0;rw [A.va,neg_zero],A.ub,by change -C.v b = 0;rw [A.vb,neg_zero]⟩

lemma reverse : Across X D s b a C.mirror := ⟨A.toTop,A.hb,A.ha,(dist_comm _ _).trans A.ab,
  by change -C.u b = -1;rw [A.ub],A.vb,by change -C.u a = 1;rw [A.ua,neg_neg],A.va⟩

lemma left (x : Pt) : scaled (D/2) (dist a x) = (1+C.u x)^2 + (C.v x)^2 := by
  rw [C.metric,A.ua,A.va]
  ring

lemma right (x : Pt) : scaled (D/2) (dist b x) = (1-C.u x)^2 + (C.v x)^2 := by
  rw [C.metric,A.ub,A.vb]
  ring

lemma bound_sq (hx : x ∈ X) (hy : y ∈ X) : scaled (D/2) (dist x y) ≤ 4 := by
  rw [← scaled_twice A.pos]
  exact (scaled_le C.pos dist_nonneg A.pos.le).mpr (A.bound _ hx _ hy)

lemma edge (hx : x ∈ X) : (1+|C.u x|)^2 + (C.v x)^2 ≤ 4 := by
  rcases le_total 0 (C.u x) with h | h
  · rw [abs_of_nonneg h,← A.left]
    exact A.bound_sq A.ha hx
  rw [abs_of_nonpos h,← sub_eq_add_neg,← A.right]
  exact A.bound_sq A.hb hx

lemma strict (hx : x ∈ X) (ha : a ≠ x) (hb : b ≠ x) : |C.u x| < 1 := by
  have h := A.edge hx
  have h' := abs_nonneg (C.u x)
  by_contra! hge
  have hu : |C.u x| = 1 := by nlinarith only [h,hge,sq_nonneg (C.v x)]
  have hv : C.v x = 0 := by rw [hu] at h;nlinarith
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hu with k|k
  · exact hb (C.inj (A.ub.trans k.symm) (A.vb.trans hv.symm))
  exact ha (C.inj (A.ua.trans k.symm) (A.va.trans hv.symm))

lemma same (B : TwoBars X D a b x y) (hl : 0 ≤ C.v x) (hr : C.v x ≤ C.v y) : False := by
  have hx := A.strict B.hc B.ac B.bc
  have hy := A.edge B.hd
  have he := C.metric x y
  rw [B.cd,scaled_twice A.pos] at he
  have ha : |C.u x-C.u y| < 1+|C.u y| := (abs_sub _ _).trans_lt (by linarith)
  have hh := (sq_lt_sq₀ (abs_nonneg _) (by have := abs_nonneg (C.u y);linarith)).mpr ha
  rw [sq_abs] at hh
  nlinarith only [he,hh,hy,mul_nonneg hl (sub_nonneg.mpr hr),sq_nonneg (C.v x)]

lemma either (B : TwoBars X D a b x y) (hl : 0 ≤ C.v x) (hr : 0 ≤ C.v y) : False := by
  rcases le_total (C.v x) (C.v y) with h|h
  · exact A.same B hl h
  exact A.same (x := y) (y := x)
    ⟨B.ha,B.hb,B.hd,B.hc,B.ab,(dist_comm _ _).trans B.cd,B.ad,B.ac,B.bd,B.bc⟩ hr h

lemma signs (B : TwoBars X D a b x y) :
    0 < C.v x ∧ C.v y < 0 ∨ 0 < C.v y ∧ C.v x < 0 := by
  have h := A.either B
  have k : -C.v x ≥ 0 → -C.v y ≥ 0 → False := A.flip.either B
  rcases le_total 0 (C.v x) with hx|hx
  · have hy := lt_of_not_ge (h hx)
    exact Or.inl ⟨lt_of_not_ge (fun h' => k (by linarith) (by linarith)),hy⟩
  have hy : 0 < C.v y := lt_of_not_ge fun h' => k (by linarith) (by linarith)
  exact Or.inr ⟨hy,lt_of_not_ge (fun h' => h h' hy.le)⟩

lemma bisector (ha : dist a z = s) (hb : dist b z = s) :
    C.u z = 0 ∧ 1 + (C.v z)^2 = scaled (D/2) s := by
  have h := A.left z
  have k := A.right z
  rw [ha] at h
  rw [hb] at k
  have hu : C.u z = 0 := by linarith only [h,k]
  rw [hu] at h
  exact ⟨hu,by linarith only [h]⟩

lemma s_lt : scaled (D/2) s < 4 := by
  rw [← scaled_twice A.pos]
  exact (scaled_lt C.pos A.positive.le A.pos.le).mpr A.gap

lemma s_min (h : 2*D ≤ 3*s) : 16 ≤ 9 * scaled (D/2) s := by
  have h0 := A.pos
  unfold scaled
  field_simp
  nlinarith only [(sq_le_sq₀ (by positivity) (by have := A.positive; positivity)).mpr h]

end Across
end

section
lemma disk_slope {S h u v : ℝ} (hh : 0 ≤ h) (he : 1+h^2 = S)
    (hmin : 16 ≤ 9*S) (hmax : S < 4) (hu : 0 ≤ u)
    (hcap : (1+u)^2 + v^2 ≤ 4)
    (halt : (1+u)^2 + v^2 ≤ S ∨ ((1+u)^2 + v^2 = 4 ∧ (1-u)^2 + v^2 ≤ S)) :
    v ≤ (1+u)*h := by
  rcases halt with hl | ⟨ha,hb⟩
  · have hv : v ≤ h := by nlinarith only [hl,he,hu,hh,sq_nonneg u]
    nlinarith only [hv,mul_nonneg hu hh]
  have hk : 4-S ≤ 4*u := by linarith only [ha,hb]
  have hq : S^2-12*S+16 ≤ 0 := by
    nlinarith only [hmin,mul_nonneg (show 0 ≤ 9*S-16 by linarith) (sub_nonneg.mpr hmax.le)]
  have hw : 4 ≤ S*(2-S/4)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hmax.le) (neg_nonneg.mpr hq)]
  have hi : (2-S/4)^2 ≤ (1+u)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hsq : v^2 ≤ ((1+u)*h)^2 := by
    rw [mul_pow]
    nlinarith only [hcap,hw,mul_le_mul_of_nonneg_left hi (show 0 ≤ S by linarith),
      congrArg (fun r => (1+u)^2*r) he]
  exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by rw [sq_abs];exact hsq))

lemma tilted {u v e p h : ℝ} (hp : 0 < p) (hh : h^2 < 3) (hv : 0 < v)
    (hcap : (1+|u|)^2+v^2 ≤ 4) (hnear : e^2+(h+p)^2 ≤ 1+h^2)
    (hslope : v ≤ (1+|u|)*h) : (u-e)^2+(v+p)^2 < 4 := by
  have ht : e^2+2*h*p < 1 := by nlinarith only [hnear,sq_pos_of_pos hp]
  have he : |e|+h*p < 1 := by
    nlinarith only [ht,sq_abs e,sq_nonneg (|e|-1)]
  have huv : -(u*e) ≤ |u| * |e| := by rw [← abs_mul];exact neg_le_abs _
  have hx : |u| * |e|+v*p ≤ |u|+h*p := by
    nlinarith only [mul_le_mul_of_nonneg_left he.le (abs_nonneg u),mul_le_mul_of_nonneg_right hslope hp.le]
  have hc : (u-e)^2+(v+p)^2 ≤ 4 := by
    nlinarith only [hcap,hnear,sq_abs u,huv,hx]
  apply lt_of_le_of_ne hc
  intro heq
  by_cases hu : u = 0
  · rw [hu,abs_zero] at hslope
    rw [hu] at heq
    simp only [add_zero,one_mul] at hslope
    nlinarith only [heq,hnear,hh,(sq_le_sq₀ hv.le (hv.le.trans hslope)).mpr hslope,
      mul_le_mul_of_nonneg_right hslope hp.le]
  have hh' := mul_lt_mul_of_pos_left he (abs_pos.mpr hu)
  nlinarith only [hcap,hnear,sq_abs u,huv,hh',mul_le_mul_of_nonneg_right hslope hp.le,heq]

variable {X : Finset Pt} {D s : ℝ} {a b x y z : Pt} {C : Chart (D/2)}

namespace Across
variable (A : Across X D s a b C)
include A

lemma smaller_side (hx : x ∈ X) :
    (1+C.u x)^2+(C.v x)^2 ≤ scaled (D/2) s ∨
    ((1+C.u x)^2+(C.v x)^2 = 4 ∧ (1-C.u x)^2+(C.v x)^2 ≤ scaled (D/2) s) := by
  rw [← A.left,← A.right]
  by_cases h : dist a x = D
  · exact Or.inr ⟨by rw [h,scaled_twice A.pos], (scaled_le C.pos dist_nonneg A.positive.le).mpr
      (A.cap _ A.hb _ hx (A.no_triangle A.ha A.hb hx A.ab h))⟩
  exact Or.inl ((scaled_le C.pos dist_nonneg A.positive.le).mpr (A.cap _ A.ha _ hx h))

lemma slope (hx : x ∈ X) (h : 2*D ≤ 3*s) (hh : 0 ≤ C.v z)
    (he : 1+(C.v z)^2 = scaled (D/2) s) : C.v x ≤ (1+|C.u x|)*C.v z := by
  apply disk_slope hh he (A.s_min h) A.s_lt (abs_nonneg _) (A.edge hx)
  rcases le_total 0 (C.u x) with k|k
  · rw [abs_of_nonneg k]
    exact A.smaller_side hx
  rw [abs_of_nonpos k]
  exact A.reverse.smaller_side hx

lemma below_far (hx : x ∈ X) (hxy : dist x y = D) (h : 2*D ≤ 3*s) (hx' : 0 < C.v x) (hy : C.v y < 0)
    (hh : 0 ≤ C.v z) (hu : C.u z = 0) (he : 1+(C.v z)^2 = scaled (D/2) s)
    (hz : dist z y ≤ s) : False := by
  have ht := (scaled_le C.pos dist_nonneg A.positive.le).mpr hz
  rw [C.metric,hu,← he,zero_sub,neg_sq,sub_eq_add_neg] at ht
  have H := tilted (neg_pos.mpr hy) (show (C.v z)^2 < 3 by linarith only [he,A.s_lt]) hx' (A.edge hx) ht (A.slope hx h hh he)
  rw [← sub_eq_add_neg,← C.metric,hxy,scaled_twice A.pos] at H
  exact lt_irrefl _ H

lemma cannot_both (B : TwoBars X D a b x y) (h : 2*D ≤ 3*s) (hz : z ∈ rest X D)
    (ha : dist a z = s) (hb : dist b z = s) (hh : 0 ≤ C.v z) : False := by
  obtain ⟨hu,he⟩ := A.bisector ha hb
  rcases A.signs B with hs|hs
  · exact A.below_far B.hc B.cd h hs.1 hs.2 hh hu he (A.rest_limit hz B.hd)
  exact A.below_far B.hd ((dist_comm _ _).trans B.cd) h hs.1 hs.2 hh hu he (A.rest_limit hz B.hc)

end Across

theorem Top.not_both (T : Top X D s) (B : TwoBars X D a b x y) (h : 2*D ≤ 3*s) (hz : z ∈ rest X D)
    (ha : dist a z = s) (hb : dist b z = s) : False := by
  obtain ⟨C,A⟩ := T.across B.ha B.hb B.ab
  rcases le_total 0 (C.v z) with k|k
  · exact A.cannot_both B h hz ha hb k
  exact A.flip.cannot_both B h hz ha hb (neg_nonneg.mpr k)
end

section
lemma five_angle {h u v r : ℝ} (hmin : 2 ≤ 3*r) (hmax : r < 1)
    (hh : 1+h^2 = 4*r^2) (hu : 0 ≤ u) (hx : (1+u)^2+v^2 = 4)
    (hy : u^2+(h-v)^2 = 4) : r < u := by
  by_contra! hs
  have hr : 0 ≤ r := by linarith
  have hpos : 0 < r^2+r-1 := by nlinarith only [hmin,sq_nonneg (3*r-2)]
  have hk : (r+2*r^2)^2 < h^2*(4-r^2) := by
    rw [show h^2 = 4*r^2-1 by linarith]
    nlinarith only [mul_pos (mul_pos (sub_pos.mpr hmax) (show 0 < 2*r+1 by linarith)) hpos]
  have he : h*(h-v) = u+2*r^2 := by nlinarith only [hh,hx,hy]
  have ht : (h*(h-v))^2 ≤ (r+2*r^2)^2 := by
    rw [he]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
  have hl : 4-r^2 ≤ (h-v)^2 := by linarith only [hy,(sq_le_sq₀ hu hr).mpr hs]
  rw [mul_pow] at ht
  linarith only [ht,hk,mul_le_mul_of_nonneg_left hl (sq_nonneg h)]

variable {X : Finset Pt} {D s : ℝ} {a b x y z : Pt} {C : Chart (D/2)}

lemma scaled_ratio (h : 0 < D) (s : ℝ) : scaled (D/2) s = 4*(s/D)^2 := by
  unfold scaled
  field_simp
  <;> ring

lemma Across.outward (A : Across X D s a b C) (h : 2*D ≤ 3*s)
    (hx : x ∈ X) (hax : dist a x = D) (haz : dist a z = s)
    (hbz : dist b z = s) (hzx : dist z x = D) : s/D < C.u x := by
  have hh := A.left x
  rw [hax,scaled_twice A.pos] at hh
  have hk := A.bound_sq A.hb hx
  rw [A.right] at hk
  obtain ⟨hu,he⟩ := A.bisector haz hbz
  rw [scaled_ratio A.pos] at he
  have ht := C.metric z x
  rw [hzx,scaled_twice A.pos,hu,zero_sub,neg_sq] at ht
  have hD := A.pos
  apply five_angle _ ((div_lt_one hD).mpr A.gap) he _ hh.symm ht.symm
  · field_simp
    linarith only [h]
  · linarith only [hh,hk]

theorem Top.five_angle (T : Top X D s) (h : 2*D ≤ 3*s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hab : dist a b = D) (hax : dist a x = D) (hby : dist b y = D)
    (hzx : dist z x = D) (hzy : dist z y = D) (haz : dist a z = s)
    (hbz : dist b z = s) : False := by
  obtain ⟨C,A⟩ := T.across ha hb hab
  have h₁ := A.outward h hx hax haz hbz hzx
  have h₂ : s/D < -C.u y := A.reverse.outward h hy hby hbz haz hzy
  have h₃ := T.cap _ hx _ hy (T.no_triangle hz hx hy hzx hzy)
  have ht := (scaled_le C.pos dist_nonneg T.positive.le).mpr h₃
  rw [C.metric,scaled_ratio T.pos] at ht
  have hp : 0 < 2*(s/D) := mul_pos (by norm_num) (div_pos T.positive T.pos)
  have hl : 2*(s/D) < C.u x-C.u y := by linarith
  linarith only [ht,(sq_lt_sq₀ hp.le (hp.le.trans hl.le)).mpr hl,sq_nonneg (C.v x-C.v y)]
end

section
variable {a b c d x y : Pt} {D s : ℝ}

section

lemma rhombus (hab : a ≠ b) (hcd : c ≠ d)
    (hac : dist a c = D) (had : dist a d = D) (hbc : dist b c = D)
    (hbd : dist b d = D) : dist a b^2 + dist c d^2 = 4*D^2 := by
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

lemma coord_dot (a x b y : Pt) :
    along a x b * along a x y + turn a x b * turn a x y = dist a x ^ 2 * along a b y := by
  simp only [along,inner_pt,turn,det2,PiLp.sub_apply,dist_sq_pt]
  ring

lemma symmetric_chord (hbc : b ≠ c) (hax : a ≠ x)
    (hab : dist a b = D) (hac : dist a c = D) (hxb : dist x b = s)
    (hxc : dist x c = s) :
    4 * turn a x b ^ 2 = dist a x ^ 2 * dist b c ^ 2 := by
  have hh := along_eq a x b
  have hk := along_eq a x c
  rw [hab,hxb] at hh
  rw [hac,hxc] at hk
  have he : along a x b = along a x c := by linarith only [hh,hk]
  have t := coords a x b
  have u := coords a x c
  rw [hab,he] at t
  rw [hac] at u
  have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp
    (show turn a x b ^ 2 = turn a x c ^ 2 by linarith only [t,u])).resolve_left
    (fun h => hbc (coord_inj hax he h))
  have hd := coords_dist a x b c
  rw [he,← neg_eq_iff_eq_neg.mpr ht] at hd
  linarith only [hd]

lemma wedge {U K P L : ℝ} (hD : 0 < D) (hs : 0 < s) (hlt : s < D)
    (hu : 0 ≤ U) (he : U^2+K^2 = D^2) (hf : P^2+L^2 = s^2) (hg : 2*(U*P+K*L) = s^2)
    (hk : 4*K^2 ≤ D^2) : D*P < s*U := by
  by_contra! h
  have hsq := (sq_le_sq₀ (mul_nonneg hs.le hu) ((mul_nonneg hs.le hu).trans h)).mpr h
  have hk' : (D*L)^2 ≤ (s*K)^2 := by
    nlinarith only [hsq,congrArg (fun w => D^2*w) hf,congrArg (fun w => s^2*w) he]
  have hb : |D*L| ≤ s*|K| := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow s,sq_abs,← mul_pow]
    exact hk'
  have hlo : -(K*(D*L)) ≤ s*K^2 := by
    have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg K)
    rw [← abs_mul] at hh
    apply (neg_le_abs _).trans
    apply hh.trans
    rw [mul_left_comm,← sq,sq_abs]
  have hnot : s*D^2 ≤ D*s^2 := by
    nlinarith only [hlo,mul_le_mul_of_nonneg_left h hu, congrArg (fun w => D*w) hg,
      congrArg (fun w => s*w) he,mul_le_mul_of_nonneg_left hk hs.le]
  nlinarith only [hnot,mul_pos (mul_pos hs hD) (sub_pos.mpr hlt)]

lemma wedge_finish {l U P : ℝ} (hD : 0 < D) (hlt : s < D)
    (hl : D-s ≤ l) (he : 2*l*U = l^2+D^2-s^2) (hp : D*P < s*U) :
    (2*s-D)^2 < l^2+s^2-2*l*P := by
  have hl' : 0 < l := by linarith
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr hlt.le) hl'.le).mpr hl
  apply lt_of_mul_lt_mul_left _ hD.le
  nlinarith only [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hlt.le),
    mul_lt_mul_of_pos_left hp hl',congrArg (fun w => s*w) he]

lemma corner_width (hD : 0 < D) (hs : 0 < s) (hlt : s < D)
    (hbc : b ≠ c) (hbc' : dist b c ≤ D)
    (hab : dist a b = D) (hac : dist a c = D) (hxb : dist x b = s) (hxc : dist x c = s)
    (hay : dist a y = s) (hby : dist b y = D) :
    2*s-D < dist x y := by
  have hl : D-s ≤ dist a x := by linarith only [hab,hxb,dist_triangle a x b]
  have hp : 0 < dist a x := by linarith
  let l := dist a x
  let U := along a x b / l
  let K := turn a x b / l
  let P := along a x y / l
  let L := turn a x y / l
  have hn : 0 < l := hp
  have coord (z : Pt) : (along a x z / l)^2 + (turn a x z / l)^2 = dist a z ^ 2 := by
    rw [div_pow,div_pow,← add_div,coords]
    change l^2 * _ / l^2 = _
    field_simp
  have he : U^2+K^2 = D^2 := by unfold U K; rw [coord,hab]
  have hf : P^2+L^2 = s^2 := by unfold P L; rw [coord,hay]
  have hg : 2*(U*P+K*L) = s^2 := by
    have h := along_eq a b y
    rw [hab,hay,hby] at h
    simp only [U,P,K,L,div_mul_div_comm,← add_div,coord_dot]
    change 2*(l^2*along a b y / (l*l)) = _
    rw [← sq,mul_div_cancel_left₀ _ (pow_ne_zero _ hn.ne')]
    linarith only [h]
  have hk : 4*K^2 ≤ D^2 := by
    have he' := symmetric_chord hbc (dist_pos.mp hp) hab hac hxb hxc
    unfold K
    rw [div_pow,← mul_div_assoc,he']
    change l^2 * _ / l^2 ≤ _
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hn.ne')]
    exact sq_cap hbc'
  have hm : 2*l*U = l^2+D^2-s^2 := by
    have h := along_eq a x b
    rw [hab,hxb] at h
    unfold U
    rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
    exact h
  have hu : 0 ≤ U := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*l by positivity)
    nlinarith only [hm,sq_nonneg l,(sq_lt_sq₀ hs.le hD.le).mpr hlt]
  have hw := wedge_finish hD hlt hl hm (wedge hD hs hlt hu he hf hg hk)
  have hf' : 2*l*P = l^2+s^2-dist x y^2 := by
    unfold P
    rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
    simpa only [l,hay] using along_eq a x y
  exact lt_of_not_ge fun h => (sq_cap h).not_gt (by linarith only [hw,hf'])
end
end

section
structure Pentagon (X : Finset Pt) (D s : ℝ) (a b c d e : Pt) : Prop extends Top X D s where
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  hd : d ∈ X
  he : e ∈ X
  ab : dist a b = D
  bc : dist b c = D
  cd : dist c d = D
  de : dist d e = D
  ea : dist e a = D
  cover : ∀ x ∈ active X D, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e

variable {X : Finset Pt} {D s : ℝ} {a b c d e x y z : Pt}

namespace Pentagon
variable (P : Pentagon X D s a b c d e)
include P

lemma rot : Pentagon X D s b c d e a := by
  refine ⟨P.toTop,P.hb,P.hc,P.hd,P.he,P.ha,P.bc,P.cd,P.de,P.ea,P.ab,?_⟩
  intro x hx
  have := P.cover _ hx
  tauto

lemma rev : Pentagon X D s a e d c b := by
  refine ⟨P.toTop,P.ha,P.he,P.hd,P.hc,P.hb,(dist_comm _ _).trans P.ea,(dist_comm _ _).trans P.de,
    (dist_comm _ _).trans P.cd,(dist_comm _ _).trans P.bc,(dist_comm _ _).trans P.ab,?_⟩
  intro x hx
  have := P.cover _ hx
  tauto

lemma around (hx : x ∈ active X D) : ∃ p q u v, Pentagon X D s x p q u v := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,P⟩
  · exact ⟨_,_,_,_,P.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot⟩
  · exact ⟨_,_,_,_,P.rot.rot.rot.rot⟩

lemma ac : dist a c ≤ s :=
  P.cap _ P.ha _ P.hc (P.no_triangle P.hb P.ha P.hc ((dist_comm _ _).trans P.ab) P.bc)

lemma ac_ne : a ≠ c := by
  intro h
  have he : dist c e = D := (dist_comm _ _).trans (h ▸ P.ea)
  exact P.no_triangle P.hc P.hd P.he P.cd he P.de

lemma ab_ne : a ≠ b := ne_of_length P.ab P.pos

lemma count : (active X D).card = 5 := by
  have he : active X D = {a,b,c,d,e} := by
    apply Subset.antisymm
    · intro x hx
      simpa using P.cover _ hx
    exact insert_subset_iff.mpr ⟨mem_pin P.ha P.hb P.ab,insert_subset_iff.mpr
      ⟨mem_pin P.hb P.hc P.bc,insert_subset_iff.mpr ⟨mem_pin P.hc P.hd P.cd,
      insert_subset_iff.mpr ⟨mem_pin P.hd P.he P.de,singleton_subset_iff.mpr (mem_pin P.he P.ha P.ea)⟩⟩⟩⟩
  simp [he,P.ab_ne,P.ac_ne,P.rev.ac_ne,P.rev.ab_ne,P.rot.ab_ne,P.rot.ac_ne,
    P.rot.rev.ac_ne,P.rot.rot.ab_ne,P.rot.rot.ac_ne,P.rot.rot.rot.ab_ne]

lemma odd : Nonbip X D := by
  intro f
  by_contra! h
  have h₁ := h _ P.ha _ P.hb P.ab
  have h₂ := h _ P.hb _ P.hc P.bc
  have h₃ := h _ P.hc _ P.hd P.cd
  have h₄ := h _ P.hd _ P.he P.de
  have h₅ := h _ P.he _ P.ha P.ea
  have same {i j k : Bool} (hi : i ≠ j) (hj : j ≠ k) : i = k := by
    cases i <;> cases j <;> cases k <;> simp_all
  exact h₅ ((same h₃ h₄).symm.trans (same h₁ h₂).symm)

lemma min_ratio : 2*D ≤ 3*s := by
  apply P.odd.ratio P.toTop
  have := P.count
  have := P.nine
  have := card_rest X D
  omega

lemma diameter_pair (hx : x ∈ active X D) (hax : dist a x = D) : x = b ∨ x = e := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact (ne_of_length hax P.pos rfl).elim
  · exact Or.inl rfl
  · exact ((P.ac.trans_lt P.gap).ne hax).elim
  · exact ((P.rev.ac.trans_lt P.gap).ne hax).elim
  · exact Or.inr rfl

lemma short_pair (hx : x ∈ active X D) (hax : dist a x ≠ D) (hne : a ≠ x) : x = c ∨ x = d := by
  rcases P.cover _ hx with rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact (hax P.ab).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hax ((dist_comm _ _).trans P.ea)).elim

lemma no_turn (h : dist a c = s) (k : dist a d = s) : False :=
  P.five_angle P.min_ratio P.hc P.hd P.hb P.he P.ha P.cd ((dist_comm _ _).trans P.bc)
    P.de P.ab ((dist_comm _ _).trans P.ea) ((dist_comm _ _).trans h) ((dist_comm _ _).trans k)

lemma one (hx : x ∈ active X D) : (shell (active X D) x s).card ≤ 1 := by
  obtain ⟨p,q,u,v,Q⟩ := P.around hx
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  rcases Q.short_pair hy (hxy.trans_lt Q.gap).ne (ne_of_length hxy Q.positive) with rfl|rfl <;>
    rcases Q.short_pair hz (hxz.trans_lt Q.gap).ne (ne_of_length hxz Q.positive) with rfl|rfl
  · rfl
  · exact (Q.no_turn hxy hxz).elim
  · exact (Q.no_turn hxz hxy).elim
  · rfl

lemma no_double (hz : z ∈ rest X D) (haz : dist z a = s) (hbz : dist z b = s) : False := by
  have B : TwoBars X D a b c d := ⟨P.ha,P.hb,P.hc,P.hd,P.ab,P.cd,P.ac_ne,P.rev.ac_ne,
    P.rot.ab_ne,P.rot.ac_ne⟩
  exact P.not_both B P.min_ratio hz ((dist_comm _ _).trans haz) ((dist_comm _ _).trans hbz)

lemma contacts (hz : z ∈ rest X D) (hx : x ∈ shell (active X D) z s)
    (hy : y ∈ shell (active X D) z s) (hn : x ≠ y) : dist x y ≠ D := by
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  obtain ⟨p,q,u,v,Q⟩ := P.around hx
  intro h
  rcases Q.diameter_pair hy h with rfl|rfl
  · exact Q.no_double hz hzx hzy
  · exact Q.rev.no_double hz hzx hzy

end Pentagon
end

section
variable {X V W : Finset Pt} {D s t : ℝ} {a b c d e x y z u : Pt}

section
lemma two_between (h : ∀ z ∈ W, (shell V z s).card ≤ 2) :
    betweenCount W V s ≤ W.card + (heavy W V s).card := by
  have hh : (W.filter (fun z => 1 < (shell V z s).card)).card ≤ (heavy W V s).card := le_rfl
  simpa only [betweenCount,Nat.mul_one] using excess (f := fun z => (shell V z s).card) hh h

lemma active_matching (hp : 0 < s) (h : ∀ x ∈ V, (shell V x s).card ≤ 1) :
    2*distMult V s ≤ (active V s).card := by
  rw [← active_eq]
  have he (x) (hx : x ∈ active V s) : (shell (active V s) x s).card ≤ 1 := by
    apply le_trans _ (h _ (active_sub hx))
    exact card_le_card fun _ hu => mem_shell.mpr ⟨active_sub (shell_sub hu),(mem_shell.mp hu).2⟩
  simpa only [Nat.mul_one] using cap_mult hp he

def AtFan (X : Finset Pt) (D s : ℝ) (z a : Pt) : Prop :=
  ∀ b ∈ active X D, dist a b = D → dist z b = s

namespace Pentagon
variable (P : Pentagon X D s a b c d e)
include P

lemma two_centers (hz : z ∈ rest X D) : (shell (active X D) z s).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,u,hu,hxy,hxu,hyu⟩ := choose_three h
  obtain ⟨p,q,r,v,Q⟩ := P.around (shell_sub hx)
  have h₁ := Q.short_pair (shell_sub hy) (P.contacts hz hx hy hxy) hxy
  have h₂ := Q.short_pair (shell_sub hu) (P.contacts hz hx hu hxu) hxu
  have h₃ := P.contacts hz hy hu hyu
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · exact hyu rfl
  · exact h₃ Q.cd
  · exact h₃ ((dist_comm _ _).trans Q.cd)
  · exact hyu rfl

lemma at_fan (hzb : dist z b = s) (hze : dist z e = s) : AtFan X D s z a := by
  intro v hv he
  rcases P.diameter_pair hv he with rfl|rfl
  · exact hzb
  · exact hze

lemma point_fan (hz : z ∈ heavy (rest X D) (active X D) s) :
    ∃ w ∈ active X D, AtFan X D s z w := by
  obtain ⟨hz,hc⟩ := mem_heavy.mp hz
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  obtain ⟨p,q,r,v,Q⟩ := P.around (shell_sub hx)
  rcases Q.short_pair (shell_sub hy) (P.contacts hz hx hy hxy) hxy with rfl|rfl
  · exact ⟨p,mem_pin' Q.ha Q.hb Q.ab,Q.rot.at_fan (mem_shell.mp hy).2 (mem_shell.mp hx).2⟩
  · exact ⟨v,mem_pin Q.he Q.ha Q.ea,Q.rev.rot.at_fan (mem_shell.mp hy).2 (mem_shell.mp hx).2⟩

lemma fan_pair (h : AtFan X D s z a) : dist z b = s ∧ dist z e = s :=
  ⟨h _ (mem_pin' P.ha P.hb P.ab) P.ab,h _ (mem_pin P.he P.ha P.ea) ((dist_comm _ _).trans P.ea)⟩

lemma fan_unique (hx : x ∈ rest X D) (hy : y ∈ rest X D)
    (h : AtFan X D s x a) (k : AtFan X D s y a) : x = y := by
  by_contra hn
  have H := rhombus hn P.rot.rev.ac_ne (P.fan_pair h).1 (P.fan_pair h).2
    (P.fan_pair k).1 (P.fan_pair k).2
  linarith only [H,sq_cap (P.rest_limit hx (rest_sub hy)),sq_cap P.rot.rev.ac,sq_pos_of_pos P.positive]

lemma wide_third (H : Third X D s t) (hz : z ∈ rest X D)
    (h : AtFan X D s z a) (hc : dist a c = s) : 2*s-D < t := by
  obtain ⟨hzb,hze⟩ := P.fan_pair h
  have hh := corner_width P.pos P.positive P.gap P.rot.rev.ac_ne (P.bound _ P.hb _ P.he)
    P.ab ((dist_comm _ _).trans P.ea) hzb hze hc P.bc
  exact hh.trans_le (H.cap_t (rest_sub hz) P.hc
    (lt_of_le_of_ne (P.rest_limit hz P.hc) (P.rot.no_double hz hzb)))

lemma unavailable (H : Third X D s t) (ht : t ≤ 2*s-D) (hz : z ∈ rest X D)
    (h : AtFan X D s z a) : a ∉ active (active X D) s := by
  intro ha
  obtain ⟨_,x,hx,he⟩ := mem_active.mp ha
  rcases P.short_pair hx (he.trans_lt P.gap).ne (ne_of_length he P.positive) with rfl|rfl
  · exact ht.not_gt (P.wide_third H hz h he)
  · exact ht.not_gt (P.rev.wide_third H hz h he)

theorem third_lower (H : Third X D s t) : 2*s-D < t := by
  by_contra! ht
  let V := active X D
  let B := rest X D
  have h : (heavy B V s).card ≤ (V \ active V s).card := by
    apply relation_bound (AtFan X D s)
    · intro z hz
      obtain ⟨w,hw,h⟩ := P.point_fan hz
      obtain ⟨p,q,r,v,Q⟩ := P.around hw
      exact ⟨w,mem_sdiff.mpr ⟨hw,Q.unavailable H ht (heavy_sub hz) h⟩,h⟩
    intro x hx y hy w hw h k
    obtain ⟨p,q,r,v,Q⟩ := P.around (mem_sdiff.mp hw).1
    exact Q.fan_unique (heavy_sub hx) (heavy_sub hy) h k
  have hi := active_matching P.positive (fun _ hx => P.one hx)
  have hc := two_between (W := rest X D) (fun _ hz => P.two_centers hz)
  have he := P.many
  rw [P.decomposition,empty_mult P.positive (fun _ hx _ hy => (P.odd.inside P.toTop hx hy).ne),
    between_comm] at he
  rw [card_sdiff_of_subset active_sub] at h
  have := card_rest X D
  unfold B V at h
  have hk : (active (active X D) s).card ≤ (active X D).card := card_le_card active_sub
  omega

theorem impossible : False := by
  obtain ⟨t,H⟩ := P.third_top
  have ht := P.third_lower H
  have hw := H.extra_low P.count.le (fun _ hx _ hy => (P.odd.width P.toTop hx hy).trans_lt ht)
  have hV := P.count
  have hf := active_matching P.positive (fun _ hx => P.one hx)
  have hj : (centers X D s).card ≤ (active X D).card := card_le_card centers_sub
  have hk : (active (active X D) s).card ≤ (active X D).card := card_le_card active_sub
  have hb := P.no_inner_budget (fun _ hx _ hy => (P.odd.inside P.toTop hx hy).ne)
  omega

end Pentagon
end
end

section

structure Near (X : Finset Pt) (D s : ℝ) : Prop extends Top X D s where
  connect : ∀ a ∈ X, ∀ b ∈ X, ∀ x ∈ X, ∀ y ∈ X, dist a b = D → dist x y = D →
    dist a x = D ∨ dist a y = D ∨ dist b x = D ∨ dist b y = D

variable {X : Finset Pt} {D s : ℝ} {a b c d e x y z : Pt}

theorem Top.loose_or_near (T : Top X D s) : (∃ a b c d, Loose X D s a b c d) ∨ Near X D s := by
  by_cases hn : Near X D s
  · exact Or.inr hn
  left
  by_contra! h
  apply hn
  refine ⟨T,?_⟩
  intro a ha b hb c hc d hd hab hcd
  by_contra! ht
  obtain ⟨u,v,w,k⟩ := ht
  have ac : a ≠ c := fun e => v (e.symm ▸ hcd)
  have ad : a ≠ d := fun e => u ((dist_comm _ _).trans (e.symm ▸ hcd))
  have bc : b ≠ c := fun e => k (e.symm ▸ hcd)
  have bd : b ≠ d := fun e => w ((dist_comm _ _).trans (e.symm ▸ hcd))
  exact h a b c d ⟨T,⟨ha,hb,hc,hd,hab,hcd,ac,ad,bc,bd⟩,T.cap _ ha _ hc u,
    T.cap _ ha _ hd v,T.cap _ hb _ hc w,T.cap _ hb _ hd k⟩

lemma Bad.common (B : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hab : a ≠ b) (hax : dist a x = D) (hay : dist a y = D)
    (hbx : dist b x = D) (hby : dist b y = D) : x = y :=
  Classical.byContradiction fun hn => B.no_four ha hb hx hy hab hn hax hay hbx hby

namespace Near
variable (N : Near X D s)
include N

lemma five_neighbor (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hab : dist a b = D) (hbc : dist b c = D) (hcd : dist c d = D) (hde : dist d e = D)
    (hea : dist e a = D) (hx : x ∈ X) (hax : dist a x = D) : x = b ∨ x = e := by
  have ac : a ≠ c := by
    intro h
    exact N.no_triangle hc hd he hcd ((dist_comm _ _).trans (h ▸ hea)) hde
  have ad : a ≠ d := by
    intro h
    exact N.no_triangle hb hc hd hbc ((dist_comm _ _).trans (h ▸ hab)) hcd
  rcases N.connect _ ha _ hx _ hc _ hd hax hcd with h|h|h|h
  · exact (N.no_triangle hb ha hc ((dist_comm _ _).trans hab) hbc h).elim
  · exact (N.no_triangle he ha hd hea ((dist_comm _ _).trans hde) h).elim
  · exact Or.inl (N.common ha hc hx hb ac hax hab ((dist_comm _ _).trans h) ((dist_comm _ _).trans hbc))
  · exact Or.inr (N.common ha hd hx he ad hax ((dist_comm _ _).trans hea)
      ((dist_comm _ _).trans h) hde)

lemma no_five (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hab : dist a b = D) (hbc : dist b c = D) (hcd : dist c d = D) (hde : dist d e = D)
    (hea : dist e a = D) : False := by
  let C := ({a,b,c,d,e} : Finset Pt)
  have all (u) (hu : u ∈ C) (x) (hx : x ∈ X) (hux : dist u x = D) : x ∈ C := by
    simp only [C,mem_insert,mem_singleton] at hu ⊢
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · have := N.five_neighbor ha hb hc hd he hab hbc hcd hde hea hx hux
      tauto
    · have := N.five_neighbor hb hc hd he ha hbc hcd hde hea hab hx hux
      tauto
    · have := N.five_neighbor hc hd he ha hb hcd hde hea hab hbc hx hux
      tauto
    · have := N.five_neighbor hd he ha hb hc hde hea hab hbc hcd hx hux
      tauto
    · have := N.five_neighbor he ha hb hc hd hea hab hbc hcd hde hx hux
      tauto
  apply Pentagon.impossible (a := a) (b := b) (c := c) (d := d) (e := e)
    (X := X) (s := s) (D := D)
  refine ⟨N.toTop,ha,hb,hc,hd,he,hab,hbc,hcd,hde,hea,?_⟩
  intro x hx
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  have h : x ∈ C := by
    have k (h : y ∈ C) := all _ h _ hx ((dist_comm _ _).trans hxy)
    rcases N.connect _ ha _ hb _ hx _ hy hab hxy with h|h|h|h
    · exact all a (by simp [C]) _ hx h
    · exact k (all a (by simp [C]) _ hy h)
    · exact all b (by simp [C]) _ hx h
    · exact k (all b (by simp [C]) _ hy h)
  simpa [C] using h

lemma path (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hab : dist a b = D) (hbc : dist b c = D) (hcd : dist c d = D) (hde : dist d e = D)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) : False := by
  rcases N.connect _ ha _ hb _ hd _ he hab hde with h|h|h|h
  · exact hac (N.common hb hd ha hc hbd ((dist_comm _ _).trans hab) hbc
      ((dist_comm _ _).trans h) ((dist_comm _ _).trans hcd))
  · exact N.no_five ha hb hc hd he hab hbc hcd hde ((dist_comm _ _).trans h)
  · exact N.no_triangle hc hb hd ((dist_comm _ _).trans hbc) hcd h
  · exact hce (N.common hb hd hc he hbd hbc h ((dist_comm _ _).trans hcd) hde)

end Near
end

section

structure Bridge (X : Finset Pt) (D s : ℝ) (a b : Pt) : Prop extends Near X D s where
  ha : a ∈ X
  hb : b ∈ X
  ab : dist a b = D
  left : ∃ p ∈ X, dist a p = D ∧ b ≠ p
  right : ∃ q ∈ X, dist b q = D ∧ a ≠ q

variable {X : Finset Pt} {D s : ℝ} {a b c d e x y z : Pt}

lemma Near.bridge (N : Near X D s) : ∃ a b, Bridge X D s a b := by
  obtain ⟨a,b,c,d,B⟩ := N.disjoint
  rcases N.connect _ B.ha _ B.hb _ B.hc _ B.hd B.ab B.cd with h|h|h|h
  · exact ⟨a,c,N,B.ha,B.hc,h,⟨b,B.hb,B.ab,B.bc.symm⟩,d,B.hd,B.cd,B.ad⟩
  · exact ⟨a,d,N,B.ha,B.hd,h,⟨b,B.hb,B.ab,B.bd.symm⟩,c,B.hc,(dist_comm _ _).trans B.cd,B.ac⟩
  · exact ⟨b,c,N,B.hb,B.hc,h,⟨a,B.ha,(dist_comm _ _).trans B.ab,B.ac.symm⟩,d,B.hd,B.cd,B.bd⟩
  · exact ⟨b,d,N,B.hb,B.hd,h,⟨a,B.ha,(dist_comm _ _).trans B.ab,B.ad.symm⟩,
      c,B.hc,(dist_comm _ _).trans B.cd,B.bc⟩

namespace Bridge
variable (G : Bridge X D s a b)
include G

lemma swap : Bridge X D s b a :=
  ⟨G.toNear,G.hb,G.ha,(dist_comm _ _).trans G.ab,G.right,G.left⟩

lemma va : a ∈ active X D := mem_pin G.ha G.hb G.ab
lemma vb : b ∈ active X D := G.swap.va
lemma ne : a ≠ b := ne_of_length G.ab G.pos

lemma leaf (hx : x ∈ X) (hy : y ∈ X) (hax : dist a x = D) (hxy : dist x y = D)
    (hne : b ≠ x) : a = y := by
  by_contra hh
  obtain ⟨q,hq,hbq,haq⟩ := G.right
  exact G.path hq G.hb G.ha hx hy ((dist_comm _ _).trans hbq) G.swap.ab hax hxy haq.symm hne hh

lemma cover (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = D) : a = x ∨ a = y ∨ b = x ∨ b = y := by
  by_contra! h
  obtain ⟨ax,ay,bx',by'⟩ := h
  rcases G.connect _ G.ha _ G.hb _ hx _ hy G.ab hxy with h|h|h|h
  · exact ay (G.leaf hx hy h hxy bx')
  · exact ax (G.leaf hy hx h ((dist_comm _ _).trans hxy) by')
  · exact by' (G.swap.leaf hx hy h hxy ax)
  · exact bx' (G.swap.leaf hy hx h ((dist_comm _ _).trans hxy) ay)

lemma partner (hx : x ∈ active X D) : dist a x = D ∨ dist b x = D := by
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  rcases G.cover hx hy hxy with h|h|h|h
  · exact Or.inr (h ▸ G.swap.ab)
  · exact Or.inl (h.symm ▸ (dist_comm _ _).trans hxy)
  · exact Or.inl (h ▸ G.ab)
  · exact Or.inr (h.symm ▸ (dist_comm _ _).trans hxy)

lemma other (hx : x ∈ X) (hax : dist a x = D) : dist b x ≤ s :=
  G.cap _ G.hb _ hx (G.no_triangle G.ha G.hb hx G.ab hax)

lemma touching (hx : x ∈ X) (hy : y ∈ X) (hax : dist a x = D) (hby : dist b y = D)
    (hbx : b ≠ x) (hay : a ≠ y) : dist x y ≤ s :=
  G.cap _ hx _ hy (fun h => hay (G.leaf hx hy hax h hbx))

lemma centers_visible (hx : x ∈ centers X D s) (hax : dist a x = D) :
    x ∈ visible X a D := by
  obtain ⟨hv,z,hz,hxz⟩ := mem_linked.mp hx
  refine mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub hv,hax⟩,z,rim_subset hz,
    fun h => active_rim_out G.va (h ▸ hz),?_⟩
  intro y hy
  rw [dist_comm z x,hxz]
  exact G.rest_limit (rim_sub hz) (shell_sub hy)

lemma four_centers : (centers X D s).card ≤ 4 := by
  have hh : centers X D s ⊆ visible X a D ∪ visible X b D := by
    intro x hx
    rcases G.partner (centers_sub hx) with h|h
    · exact mem_union_left _ (G.centers_visible hx h)
    · exact mem_union_right _ (G.swap.centers_visible hx h)
  have h := (card_le_card hh).trans (card_union_le _ _)
  have := G.fan_limit a
  have := G.fan_limit b
  omega

end Bridge
end

section
lemma erase_shell_le {A B : Finset Pt} {d : ℝ} (h : A ⊆ B) (x : Pt) :
    (shell A x d).card ≤ (shell B x d).card := card_le_card (filter_subset_filter _ h)

variable {X : Finset Pt} {D s : ℝ} {a b c d e x y z : Pt}

lemma Top.same_visible (T : Top X D s) (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hax : dist a x = D) (hay : dist a y = D) (hxy : dist x y = s) : x ∈ visible X a D := by
  refine mem_visible.mpr ⟨mem_shell.mpr ⟨hx,hax⟩,y,hy,(ne_of_length hay T.pos).symm,?_⟩
  intro z hz
  obtain ⟨hz,haz⟩ := mem_shell.mp hz
  rw [dist_comm y x,hxy]
  exact T.cap _ hy _ hz (T.no_triangle ha hy hz hay haz)

lemma Top.similar (T : Top X D s) (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hax : dist a x = D) (hay : dist a y = D) (hxy : dist x y = s) :
    visible X a D = {x,y} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨T.same_visible ha hx hy hax hay hxy,
      singleton_subset_iff.mpr (T.same_visible ha hy hx hay hax ((dist_comm _ _).trans hxy))⟩
  rw [card_pair (ne_of_length hxy T.positive)]
  exact T.fan_limit _

namespace Bridge
variable (G : Bridge X D s a b)
include G

lemma visible_b : b ∈ visible X a D := by
  obtain ⟨q,hq,hbq,haq⟩ := G.right
  exact G.visible_other G.hb G.ab hq haq.symm hbq

lemma in_group (hx : x ∈ X) (hy : y ∈ X) (hax : dist a x = D) (hay : dist a y = D)
    (hxy : dist x y = s) : b = x ∨ b = y := by
  have hh := G.visible_b
  rwa [G.similar G.ha hx hy hax hay hxy,mem_insert,mem_singleton] at hh

lemma neighbor (hx : x ∈ shell (active X D) a s) : dist b x = D ∧ b ≠ x := by
  obtain ⟨hx,hax⟩ := mem_shell.mp hx
  have h := (G.partner hx).resolve_left (hax.trans_lt G.gap).ne
  exact ⟨h,ne_of_length h G.pos⟩

lemma one : (shell (active X D) a s).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have he := G.similar G.hb G.ha (active_sub (shell_sub hx)) G.swap.ab
    (G.neighbor hx).1 (mem_shell.mp hx).2
  have hk := G.same_visible G.hb (active_sub (shell_sub hy)) G.ha (G.neighbor hy).1
    G.swap.ab ((dist_comm _ _).trans (mem_shell.mp hy).2)
  rw [he,mem_insert,mem_singleton] at hk
  exact (hk.resolve_left (ne_of_length (mem_shell.mp hy).2 G.positive).symm).symm

lemma one_cross : distMult (((active X D).erase a).erase b) s ≤ 1 := by
  have hh : distMult (((active X D).erase a).erase b) s ≤ distMult {a,b} D := by
    apply G.fan_mult
    intro x hx y hy hxy
    obtain ⟨xb,hx⟩ := mem_erase.mp hx
    obtain ⟨xa,hx⟩ := mem_erase.mp hx
    obtain ⟨yb,hy⟩ := mem_erase.mp hy
    obtain ⟨ya,hy⟩ := mem_erase.mp hy
    have hx' := active_sub hx
    have hy' := active_sub hy
    rcases G.partner hx with h|h <;> rcases G.partner hy with k|k
    · exact ((G.in_group hx' hy' h k hxy).elim xb.symm yb.symm).elim
    · exact ⟨a,by simp,b,by simp,G.ha,G.hb,hx',hy',G.ab,h,k,hxy,xb,ya⟩
    · exact ⟨b,by simp,a,by simp,G.hb,G.ha,hx',hy',G.swap.ab,h,k,hxy,xa,yb⟩
    exact ((G.swap.in_group hx' hy' h k hxy).elim xa.symm ya.symm).elim
  refine hh.trans ?_
  have hi : distMult {a,b} D ≤ (({a,b} : Finset Pt).powersetCard 2).card :=
    card_le_card (filter_subset _ _)
  simpa [card_powersetCard,card_pair G.ne] using hi

lemma split_bound :
    distMult (active X D) s ≤ 1 + (shell (active X D) a s).card + (shell (active X D) b s).card := by
  have hb : b ∈ (active X D).erase a := mem_erase.mpr ⟨G.ne.symm,G.vb⟩
  rw [mult_add G.va G.positive,mult_add hb G.positive,shell_erase G.positive,shell_erase G.positive]
  have := G.one_cross
  have := erase_shell_le (d := s) (erase_subset a (active X D)) b
  omega

lemma three : distMult (active X D) s ≤ 3 := by
  have := G.split_bound
  have := G.one
  have := G.swap.one
  omega

lemma inner_zero (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hxy : dist x y = s) :
    (shell (active X D) a s).card = 0 := by
  apply card_eq_zero.mpr
  ext z
  simp only [notMem_empty,iff_false]
  intro hz
  have hz' := shell_sub hz
  have out (u) (hu : u ∈ rest X D) : u ∉ ({a,b,z} : Finset Pt) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact active_out G.va hu
    · exact active_out G.vb hu
    exact active_out hz' hu
  exact (G.rim_lens hx hy hxy).cuts_triangle G.ha G.hb (active_sub hz')
    (G.gap.le.trans_eq G.ab.symm) (mem_shell.mp hz).2.ge
    (G.gap.le.trans_eq (G.neighbor hz).1.symm) (out _ hx) (out _ hy)

lemma inner_bound (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hxy : dist x y = s) :
    distMult (active X D) s ≤ 1 := by
  simpa [G.inner_zero hx hy hxy,G.swap.inner_zero hx hy hxy] using G.split_bound

end Bridge
end

section
def Dry (X : Finset Pt) (D s : ℝ) : Prop := ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s

def corners (X : Finset Pt) (D s : ℝ) := heavy (rim X D s) (centers X D s) s

variable {X W V : Finset Pt} {D s r : ℝ} {a b x y z v : Pt}

lemma corner_sub : corners X D s ⊆ rim X D s := heavy_sub

lemma Held.restrict (H : Held W) (h : V ⊆ W) : Held V := by
  intro x hx
  obtain ⟨p,hp⟩ := H _ (h hx)
  exact ⟨p,fun _ hz => hp _ (h hz)⟩

lemma Dry.contact (h : Dry X D s) (hx : x ∈ rim X D s) :
    ∃ v ∈ centers X D s, dist v x = s := by
  obtain ⟨_,v,hv,hxv⟩ := mem_active.mp (mem_rim.mp hx).2
  have hv' : v ∈ active X D := by
    by_contra hn
    exact h _ (rim_sub hx) _ (mem_rest.mpr ⟨hv,hn⟩) hxv
  have he := (dist_comm _ _).trans hxv
  exact ⟨v,mem_linked.mpr ⟨hv',x,hx,he⟩,he⟩

namespace Top
variable (T : Top X D s)
include T

lemma rim_degree (h : Dry X D s) :
    X.card + 1 ≤ distMult (active X D) s + betweenCount (centers X D s) (rim X D s) s := by
  simpa only [T.split_s,empty_mult T.positive h,add_zero] using T.many

lemma corner_upper (hv : v ∈ centers X D s) :
    (shell (corners X D s) v s).card ≤ 2 :=
  heavy_cap T.positive (fun _ hu _ hw =>
    (dist_comm _ _).trans_le (T.rest_limit (rim_sub hw) (active_sub (centers_sub hu)))) hv

lemma corner_count : (corners X D s).card ≤ (centers X D s).card := by
  have hh : 2*(corners X D s).card ≤ betweenCount (corners X D s) (centers X D s) s := by
    have he := sum_le_sum (s := corners X D s) (f := fun _ => 2)
      (g := fun x => (shell (centers X D s) x s).card) (fun _ hx => (mem_heavy.mp hx).2)
    simpa only [sum_const,smul_eq_mul,Nat.mul_comm,betweenCount] using he
  rw [between_comm] at hh
  have := bound_between (fun _ hv => T.corner_upper hv)
  omega

lemma corner_full (h : (centers X D s).card ≤ (corners X D s).card) (hv : v ∈ centers X D s) :
    (shell (corners X D s) v s).card = 2 := by
  have hh : 2*(corners X D s).card ≤ betweenCount (corners X D s) (centers X D s) s := by
    have he := sum_le_sum (s := corners X D s) (f := fun _ => 2)
      (g := fun x => (shell (centers X D s) x s).card) (fun _ hx => (mem_heavy.mp hx).2)
    simpa only [sum_const,smul_eq_mul,Nat.mul_comm,betweenCount] using he
  rw [between_comm] at hh
  apply (sum_eq_sum_iff_of_le (s := centers X D s) (f := fun u => (shell (corners X D s) u s).card)
    (g := fun _ => 2) (fun _ hu => T.corner_upper hu)).mp _ v hv
  apply le_antisymm (sum_le_sum fun _ hu => T.corner_upper hu)
  rw [sum_const,smul_eq_mul]
  unfold betweenCount at hh
  omega

lemma at_corner (h : Dry X D s) (hc : (centers X D s).card ≤ (corners X D s).card)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s)
    (hm : ∀ u ∈ rim X D s, dist y u ≤ dist y x) : x ∈ corners X D s := by
  obtain ⟨v,hv,hvx⟩ := h.contact hx
  let S := shell (corners X D s) v s
  have sub : insert x S ⊆ rim X D s :=
    insert_subset_iff.mpr ⟨hx,shell_sub.trans corner_sub⟩
  have hb : (insert x S).card ≤ 2 := by
    apply arc_bound T.positive v
    · exact fun _ ha _ hb => T.rest_limit (rim_sub (sub ha)) (rim_subset (sub hb))
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hvx
      exact (mem_shell.mp ha).2
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨y,fun he => active_rim_out (centers_sub hv) (he ▸ hy),
        T.rest_limit (rim_sub hy) (rim_subset hx),fun _ hu => hm _ (sub hu)⟩
    have hz' := shell_sub hz
    have hl := (mem_heavy.mp hz').2
    have hn : 0 < ((shell (centers X D s) z s).erase v).card := by
      rw [card_erase_eq_ite];split <;> omega
    obtain ⟨u,hu⟩ := card_pos.mp hn
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    obtain ⟨hu,hzu⟩ := mem_shell.mp hu
    have huz := (dist_comm _ _).trans hzu
    exact ⟨u,hne,huz.le,fun _ hh => (dist_comm _ _).trans_le
      ((T.rest_limit (rim_sub (sub hh)) (active_sub (centers_sub hu))).trans_eq huz.symm)⟩
  by_contra hn
  rw [card_insert_of_notMem (show x ∉ S from fun hx => hn (shell_sub hx))] at hb
  have he : S.card = 2 := T.corner_full hc hv
  omega

end Top
end

section
variable {X W V : Finset Pt} {D s t : ℝ} {a b x y z : Pt}

section
lemma between_erase (A B : Finset Pt) (hx : x ∈ B) (s : ℝ) :
    betweenCount A B s = betweenCount A (B.erase x) s + (shell A x s).card := by
  rw [between_comm,between_comm _ (B.erase x)]
  unfold betweenCount
  exact (sum_erase_add _ _ hx).symm

namespace Third
variable (H : Third X D s t)
include H

lemma third_corner (h : Dry X D s) (hc : (centers X D s).card ≤ (corners X D s).card)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (he : dist x y = t) : x ∈ corners X D s := by
  apply H.at_corner h hc hx hy
  intro z hz
  rw [dist_comm y x,he]
  exact H.cap_t (rim_subset hy) (rim_subset hz)
    (lt_of_le_of_ne (H.rest_limit (rim_sub hy) (rim_subset hz)) (h _ (rim_sub hy) _ (rim_sub hz)))

theorem cut (h : Dry X D s) (hc : (centers X D s).card ≤ (corners X D s).card)
    (hn : (rim X D s).card + 6 ≥ X.card) (hx : x ∈ rim X D s)
    (hl : ∀ u ∈ (corners X D s).erase x, ∀ v ∈ (corners X D s).erase x, dist u v < t) :
    X.card + 1 ≤ distMult (active X D) s + (centers X D s).card * 2 +
      (shell (centers X D s) x s).card := by
  let W := (rim X D s).erase x
  have sub : W ⊆ rim X D s := erase_subset _ _
  have sp : Spread W (lower X D s t) := by
    have HS := H.inner_spread h
    refine ⟨fun _ hd => HS.positive _ (mem_erase.mp hd).2,?_⟩
    intro u hu v hv hne
    refine mem_erase.mpr ⟨?_,HS.cover _ (sub hu) _ (sub hv) hne⟩
    intro he
    have uc := H.third_corner h hc (sub hu) (sub hv) he
    have vc := H.third_corner h hc (sub hv) (sub hu) ((dist_comm _ _).trans he)
    exact (hl _ (mem_erase.mpr ⟨(mem_erase.mp hu).1,uc⟩) _
      (mem_erase.mpr ⟨(mem_erase.mp hv).1,vc⟩)).ne he
  have hcW : W.card + 1 = (rim X D s).card := card_erase_add_one hx
  have M : Mutual W := by
    have := H.palette
    have := H.low_card
    have := H.nine
    exact (H.rim_held.restrict sub).mutual (by omega) sp (by omega)
  have hh (u) (hu : u ∈ centers X D s) : (shell W u s).card ≤ 2 :=
    M.arc_limit H.positive (fun _ ha _ hb =>
      H.rest_limit (rim_sub (sub ha)) (rim_subset (sub hb)))
      (fun he => active_rim_out (centers_sub hu) (sub he))
  have hm := H.rim_degree h
  rw [between_erase _ _ hx] at hm
  have hb := bound_between hh
  unfold W at hb
  omega

end Third

lemma Top.four_short (T : Top X D s) (h : Dry X D s)
    {u v w z : ℝ} (hu : ∃ x ∈ rim X D s, ∃ y ∈ rim X D s, dist x y = u)
    (hv : ∃ x ∈ rim X D s, ∃ y ∈ rim X D s, dist x y = v)
    (hw : ∃ x ∈ rim X D s, ∃ y ∈ rim X D s, dist x y = w)
    (hz : ∃ x ∈ rim X D s, ∃ y ∈ rim X D s, dist x y = z)
    (hpos : 0 < u) (huv : u < v) (hvw : v < w) (hwz : w < z) : 13 ≤ X.card := by
  have mem (d : ℝ) (hd : 0 < d) (he : ∃ x ∈ rim X D s, ∃ y ∈ rim X D s, dist x y = d) :
      d ∈ smaller X D s := by
    obtain ⟨x,hx,y,hy,rfl⟩ := he
    exact (T.inner_spread h).cover _ hx _ hy (dist_pos.mp hd)
  have H : ({u,v,w,z} : Finset ℝ) ⊆ smaller X D s := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem u hpos hu,mem v (by linarith) hv,mem w (by linarith) hw,mem z (by linarith) hz⟩
  have hh := card_le_card H
  simp [huv.ne,hvw.ne,hwz.ne,(huv.trans hvw).ne,(hvw.trans hwz).ne,
    ((huv.trans hvw).trans hwz).ne] at hh
  have := T.smaller_card
  have := T.palette
  omega
end
end

section

structure Kite (m H : ℝ) : Prop where
  pos : 0 < m
  cap : m^2 ≤ 1-m
  height : 0 < H
  normal : H^2 = 3-2*m-m^2

def rt3 : ℝ := Real.sqrt 3
def kTop (m : ℝ) := Real.sqrt (3-4*m)
def kGap (m : ℝ) := Real.sqrt (4-4*m-m^2)
def kLow (m H : ℝ) := H-kGap m
def kSide (m H : ℝ) := (rt3*H - (1+m))/2
def kHigh (m H : ℝ) := (H - rt3*(1-m))/2

lemma rt3_sq : rt3^2 = 3 := Real.sq_sqrt (by norm_num)
lemma rt3_range : 5/3 < rt3 ∧ rt3 < 2 := by
  have hp : 0 ≤ rt3 := Real.sqrt_nonneg _
  constructor <;> nlinarith only [hp,rt3_sq]

namespace Kite
variable {m H : ℝ} (K : Kite m H)
include K

lemma small : m < 2/3 := by nlinarith only [K.cap,sq_nonneg (m-2/3)]
lemma tall : 1 < H := by nlinarith only [K.height,K.normal,K.cap,K.small]
lemma above : H < rt3 := by nlinarith only [rt3_range.1,rt3_sq,K.normal,K.pos,sq_nonneg m]
lemma top_sq : kTop m ^ 2 = 3-4*m := Real.sq_sqrt (by linarith only [K.small])
lemma gap_sq : kGap m ^ 2 = 4-4*m-m^2 := Real.sq_sqrt (by linarith only [K.cap,K.small])
lemma top : 1/2 < kTop m := by
  nlinarith only [K.top_sq,K.small,show 0 ≤ kTop m from Real.sqrt_nonneg _]
lemma gap : 1 < kGap m := by
  nlinarith only [K.gap_sq,K.cap,K.small,show 0 ≤ kGap m from Real.sqrt_nonneg _]
lemma gap_le : kGap m < 2 := by
  nlinarith only [K.gap_sq,K.pos,sq_nonneg m]
lemma low : -(1/2) < kLow m H ∧ kLow m H < 1/2 := by
  unfold kLow
  constructor
  · by_contra! h
    nlinarith only [K.normal,K.gap_sq,K.pos,
      mul_le_mul_of_nonneg_right h (show 0 ≤ H+kGap m by linarith [K.gap,K.tall]),K.tall,K.gap]
  · by_contra! h
    nlinarith only [K.normal,K.gap_sq,K.small,
      mul_le_mul_of_nonneg_right h (show 0 ≤ H+kGap m by linarith [K.gap,K.tall]),K.tall,K.gap]
lemma top_lt : kTop m < H := by
  have h : 0 < 2*m-m^2 := by nlinarith only [K.pos,mul_pos K.pos (sub_pos.mpr K.small)]
  nlinarith only [K.top_sq,K.normal,K.height,h]

lemma upper : rt3*H < 3-m := by
  have h : (rt3*H)^2 < (3-m)^2 := by
    rw [mul_pow,rt3_sq,K.normal]
    nlinarith only [sq_pos_of_pos K.pos]
  nlinarith only [h,K.small]

lemma lower : rt3*(1-m) < H := by
  have h : (rt3*(1-m))^2 < H^2 := by
    rw [mul_pow,rt3_sq,K.normal]
    nlinarith only [mul_pos K.pos (sub_pos.mpr K.small),K.pos]
  nlinarith only [h,K.height]

lemma side : 0 < kSide m H := by
  have h : (1+m)^2 < (rt3*H)^2 := by
    rw [mul_pow,rt3_sq,K.normal]
    nlinarith only [K.cap,K.small]
  have := mul_pos (show 0 < rt3 by linarith [rt3_range.1]) K.height
  unfold kSide
  nlinarith

lemma high : 0 < kHigh m H := by unfold kHigh;linarith only [K.lower]

lemma side_upper : kSide m H < 1-m := by unfold kSide;linarith only [K.upper]

lemma side_lower : 1 < kSide m H + 2*m := by
  have h := mul_lt_mul_of_pos_left K.lower (show 0 < rt3 by linarith [rt3_range.1])
  rw [← mul_assoc,← sq,rt3_sq] at h
  unfold kSide
  linarith only [h]

lemma circle : (1+kSide m H)^2 + kHigh m H^2 = 4*(1-m) ∧
    (m+kSide m H)^2 + (H-kHigh m H)^2 = 4*(1-m) := by
  unfold kSide kHigh
  constructor
  · linear_combination (H^2+(1-m)^2)/4 * rt3_sq + K.normal
  · linear_combination (H^2+(1-m)^2)/4 * rt3_sq + K.normal

end Kite
end

section

lemma kite_order_aux {x a b : ℝ} (hx : 0 < x)
    (ha : rt3*x < a) (hb : (2-rt3)*x < b) (hk : b < x) :
    0 < x^2+b^2 ∧ x^2+b^2 < (2*x)^2 ∧ (2*x)^2 < x^2+a^2 ∧ x^2+a^2 < (a+b)^2 := by
  have h3 : 0 < rt3 := by linarith [rt3_range.1]
  have h2 : 0 < 2-rt3 := by linarith [rt3_range.2]
  have hpos := (mul_pos h2 hx).trans hb
  have hs := (sq_lt_sq₀ (mul_pos h3 hx).le ((mul_pos h3 hx).trans ha).le).mpr ha
  rw [mul_pow,rt3_sq] at hs
  refine ⟨by positivity,?_,by linarith only [hs],?_⟩
  · nlinarith only [(sq_lt_sq₀ hpos.le hx.le).mpr hk,sq_pos_of_pos hx]
  have hm : (2+rt3)*x < 2*a+b := by linarith only [ha,hb]
  have he := mul_lt_mul_of_pos_left hm (mul_pos h2 hx)
  have hf := mul_lt_mul_of_pos_right hb (show 0 < 2*a+b by nlinarith only [ha,hpos,mul_pos h3 hx])
  have ht : (2-rt3)*x*((2+rt3)*x) = x^2 := by linear_combination -x^2 * rt3_sq
  nlinarith only [ht,he,hf]

namespace Kite
variable {m H : ℝ} (K : Kite m H)
include K

lemma steep : rt3 * kSide m H < kTop m - kHigh m H := by
  have he : kSide m H + rt3*kHigh m H < 1 := by
    unfold kSide kHigh
    nlinarith only [K.upper,congrArg (fun w => w*(1-m)) rt3_sq]
  have h : (kHigh m H + rt3*kSide m H)^2 < kTop m ^ 2 := by
    nlinarith only [K.circle.1,K.top_sq,mul_lt_mul_of_pos_right he K.side,
      congrArg (fun w => w*kSide m H^2) rt3_sq]
  nlinarith only [h,K.top]

lemma rise : (kHigh m H-kLow m H)*(kGap m+H-kHigh m H) =
    kSide m H * (kSide m H+2*m) := by
  unfold kLow
  linarith only [K.gap_sq,K.circle.2]

lemma shallow : (2-rt3)*kSide m H < kHigh m H - kLow m H := by
  have h : kGap m + H - kHigh m H < 2+rt3 := by linarith only [K.gap_le,K.above,K.high]
  have h' : (2-rt3)*(kGap m + H - kHigh m H) < 1 := by
    nlinarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr rt3_range.2),rt3_sq]
  have hs : 0 < kGap m + H - kHigh m H := by
    unfold kHigh
    nlinarith only [K.height,K.gap,mul_pos (show 0 < rt3 by linarith [rt3_range.1])
      (show 0 < 1-m by linarith [K.small])]
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [K.rise]
  nlinarith only [mul_lt_mul_of_pos_left (h'.trans K.side_lower) K.side]

lemma rise_lt : kHigh m H - kLow m H < kSide m H := by
  have hh : 2/3 < H-kHigh m H := by
    unfold kHigh
    nlinarith only [K.tall,mul_pos (sub_pos.mpr rt3_range.1) (sub_pos.mpr K.small),
      K.small,rt3_range.1]
  have he : kSide m H + 2*m < kGap m + H - kHigh m H := by
    linarith only [K.small,K.side_upper,hh,K.gap]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ kGap m + H - kHigh m H by linarith only [K.gap,hh])
  rw [K.rise]
  exact mul_lt_mul_of_pos_left he K.side

lemma ladder :
    0 < kSide m H^2 + (kHigh m H-kLow m H)^2 ∧
    kSide m H^2+(kHigh m H-kLow m H)^2 < (2*kSide m H)^2 ∧
    (2*kSide m H)^2 < kSide m H^2+(kTop m-kHigh m H)^2 ∧
    kSide m H^2+(kTop m-kHigh m H)^2 < (kTop m-kLow m H)^2 := by
  simpa only [sub_add_sub_cancel] using kite_order_aux K.side K.steep K.shallow K.rise_lt

end Kite
end

section
def axisL (m u v : ℝ) := (1+u)^2 + v^2 = 4*(1-m)
def axisU (m H u v : ℝ) := (m+u)^2 + (H-v)^2 = 4*(1-m)
def feasible (m H u v : ℝ) : Prop :=
  (1+|u|)^2 + v^2 ≤ 4*(1-m) ∧ (m+|u|)^2 + (H-v)^2 ≤ 4*(1-m)

namespace Kite
variable {m H u v : ℝ} (K : Kite m H)
include K

lemma at_zero (h : feasible m H 0 v) :
    (axisL m 0 v → v = kTop m) ∧ (axisU m H 0 v → v = kLow m H) := by
  unfold feasible at h
  rw [abs_zero] at h
  constructor
  · intro e
    unfold axisL at e
    have hv : v^2 = kTop m ^ 2 := by linarith only [e,K.top_sq]
    have hl : kLow m H ≤ v := by
      unfold kLow
      have he : (H-v)^2 ≤ kGap m ^ 2 := by linarith only [K.gap_sq,h.2]
      nlinarith only [he,K.gap]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hv).resolve_right (by linarith only [K.top,K.low.1,hl])
  intro e
  unfold axisU at e
  have hv : (H-v)^2 = kGap m ^ 2 := by linarith only [e,K.gap_sq]
  have hl : v ≤ kTop m := by nlinarith only [h.1,K.top_sq,K.top]
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp hv).resolve_right (by linarith only [K.top_lt,hl,K.gap])
  unfold kLow
  linarith only [he]

lemma at_zero_not (h : feasible m H 0 v) (l : axisL m 0 v) (r : axisU m H 0 v) : False :=
  (K.low.2.trans K.top).ne (((K.at_zero h).2 r).symm.trans ((K.at_zero h).1 l))

lemma mixed (hu : 0 ≤ u) (hl : axisL m u v) (hr : axisU m H u v) :
    u = kSide m H ∧ v = kHigh m H := by
  let x := kSide m H
  let y := kHigh m H
  have ha : (1+x)^2 + y^2 = 4*(1-m) := K.circle.1
  have hb : (m+x)^2 + (H-y)^2 = 4*(1-m) := K.circle.2
  have hx : 0 < x := K.side
  unfold axisL at hl
  unfold axisU at hr
  have h₀ : v < H := by
    have he : v^2 ≤ kTop m ^ 2 := by nlinarith only [K.top_sq,hl,hu,sq_nonneg u]
    nlinarith only [he,K.top_lt,K.top]
  have h₁ : y < H := by
    have he : y^2 ≤ kTop m ^ 2 := by nlinarith only [K.top_sq,ha,hx,sq_nonneg x]
    nlinarith only [he,K.top_lt,K.top]
  have hp : 0 < H*(2+u+x)-(1-m)*(v+y) := by
    nlinarith only [mul_pos K.height hx,mul_nonneg K.height.le hu,mul_pos K.height K.pos,
      mul_lt_mul_of_pos_left (add_lt_add h₀ h₁) (show 0 < 1-m by linarith [K.small])]
  have hj : (1-m)*(u-x) + H*(v-y) = 0 := by linarith only [hl,hr,ha,hb]
  have he : (u-x)*(H*(2+u+x)-(1-m)*(v+y)) = 0 := by
    linear_combination H*hl - H*ha - (v+y)*hj
  have hux := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')
  rw [hux,sub_self,mul_zero,zero_add] at hj
  exact ⟨hux,sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left K.height.ne')⟩

lemma excludes (hu : 0 < u) (h : feasible m H u v) :
    ¬axisL m (-u) v ∧ ¬axisU m H (-u) v := by
  unfold feasible at h
  rw [abs_of_pos hu] at h
  unfold axisL axisU
  constructor <;> intro he
  · linarith only [hu,h.1,he]
  nlinarith only [mul_pos K.pos hu,h.2,he]

end Kite
end

section
structure Trapeze (X : Finset Pt) (D s : ℝ) (a b p q : Pt) : Prop extends Bridge X D s a b where
  hp : p ∈ X
  hq : q ∈ X
  ap : dist a p = D
  bq : dist b q = D
  bp : dist b p = s
  aq : dist a q = s

structure QuadFrame (X : Finset Pt) (D s : ℝ) (a b p q : Pt) (C : Chart (D/2)) (m H : ℝ)
    : Prop extends Trapeze X D s a b p q where
  axis : Across X D s a b C
  kite : Kite m H
  scale : scaled (D/2) s = 4*(1-m)
  up : C.u p = m
  uq : C.u q = -m
  vp : C.v p = H
  vq : C.v q = H

variable {X : Finset Pt} {D s m H : ℝ} {a b p q x y : Pt} {C : Chart (D/2)}

lemma Bridge.trapeze (G : Bridge X D s a b) (h : 3 ≤ distMult (active X D) s) :
    ∃ p q, Trapeze X D s a b p q := by
  have := G.split_bound
  have := G.one
  have := G.swap.one
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (shell (active X D) b s).card by omega)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (shell (active X D) a s).card by omega)
  exact ⟨p,q,G,active_sub (shell_sub hp),active_sub (shell_sub hq),(G.swap.neighbor hp).1,
    (G.neighbor hq).1,(mem_shell.mp hp).2,(mem_shell.mp hq).2⟩

namespace Trapeze
variable (G : Trapeze X D s a b p q)
include G

lemma pq : dist p q ≤ s :=
  G.touching G.hp G.hq G.ap G.bq (ne_of_length G.bp G.positive) (ne_of_length G.aq G.positive)

lemma covered : centers X D s ⊆ box a b p q := by
  intro x hx
  simp only [box,mem_insert,mem_singleton]
  rcases G.partner (centers_sub hx) with h|h
  · have ht := G.centers_visible hx h
    rw [G.similar G.ha G.hb G.hp G.ab G.ap G.bp,mem_insert,mem_singleton] at ht
    tauto
  have ht := G.swap.centers_visible hx h
  rw [G.similar G.hb G.ha G.hq G.swap.ab G.bq G.aq,mem_insert,mem_singleton] at ht
  tauto

lemma frame : ∃ (C : Chart (D/2)) (m H : ℝ), QuadFrame X D s a b p q C m H := by
  obtain ⟨C,A⟩ := G.across G.ha G.hb G.ab
  let m := 1 - scaled (D/2) s / 4
  have hs : scaled (D/2) s = 4*(1-m) := by unfold m;ring
  have hm : 0 < m := by linarith only [hs,A.s_lt]
  have h₁ := A.left p
  have h₂ := A.right p
  have h₃ := A.left q
  have h₄ := A.right q
  rw [G.ap,scaled_twice G.pos] at h₁
  rw [G.bp,hs] at h₂
  rw [G.aq,hs] at h₃
  rw [G.bq,scaled_twice G.pos] at h₄
  have up : C.u p = m := by linarith only [h₁,h₂]
  have uq : C.u q = -m := by linarith only [h₃,h₄]
  rw [up] at h₁
  rw [uq] at h₄
  have he : (C.v p)^2 = 3-2*m-m^2 := by linarith only [h₁]
  have hf : (C.v p)^2 = (C.v q)^2 := by linarith only [h₁,h₄]
  have hh := (scaled_le C.pos dist_nonneg G.positive.le).mpr G.pq
  rw [C.metric,hs,up,uq] at hh
  have hk : m^2 ≤ 1-m := by linarith only [hh,sq_nonneg (C.v p-C.v q)]
  have hl : m < 2/3 := by nlinarith only [hk,sq_nonneg (m-2/3)]
  have ht : C.v p = C.v q := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp hf).resolve_right
    intro h
    rw [← neg_eq_iff_eq_neg.mpr h] at hh
    linarith only [hh,he,hl]
  have hn : 0 < (C.v p)^2 := by linarith only [he,hk,hl]
  rcases (sq_pos_iff.mp hn).lt_or_gt with h|h
  · refine ⟨C.flip,m,-C.v p,G,A.flip,⟨hm,hk,neg_pos.mpr h,by rwa [neg_sq]⟩,hs,up,uq,rfl,?_⟩
    change -C.v q = -C.v p
    rw [ht]
  exact ⟨C,m,C.v p,G,A,⟨hm,hk,h,he⟩,hs,up,uq,rfl,ht.symm⟩

end Trapeze
end

section
def tags (m H : ℝ) : Finset (ℝ × ℝ) :=
  {(0,kTop m),(0,kLow m H),(kSide m H,kHigh m H),(-kSide m H,kHigh m H)}

def Chart.tag {r : ℝ} (C : Chart r) (x : Pt) := (C.u x,C.v x)

lemma Chart.tag_inj {r : ℝ} (C : Chart r) : Function.Injective C.tag :=
  fun _ _ h => C.inj (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma tags_le (m H : ℝ) : (tags m H).card ≤ 4 := by
  unfold tags
  repeat' apply le_trans (card_insert_le _ _) (Nat.add_le_add_right _ _)
  simp

lemma pair_slots {r : ℝ} {A : Finset Pt} {B : Finset (ℝ × ℝ)} {C : Chart r} {x a b : Pt}
    (h : A ⊆ ({a,b} : Finset Pt)) (hc : 2 ≤ A.card)
    (hp : a ∈ A → b ∈ A → C.tag x ∈ B) : C.tag x ∈ B := by
  have hk : ({a,b} : Finset Pt).card ≤ 2 := by
    apply le_trans (card_insert_le _ _)
    simp
  have he := eq_of_subset_of_card_le h (hk.trans hc)
  exact hp (by rw [he];simp) (by rw [he];simp)

variable {X : Finset Pt} {D s m H : ℝ} {a b p q x y : Pt} {C : Chart (D/2)}

namespace QuadFrame
variable (F : QuadFrame X D s a b p q C m H)
include F

lemma feasible_pt (hx : x ∈ rest X D) : feasible m H (C.u x) (C.v x) := by
  have cap (u) (hu : u ∈ X) :
      (C.u u-C.u x)^2 + (C.v u-C.v x)^2 ≤ 4*(1-m) := by
    rw [← C.metric,← F.scale]
    exact (scaled_le C.pos dist_nonneg F.positive.le).mpr
      ((dist_comm _ _).trans_le (F.rest_limit hx hu))
  rcases le_total 0 (C.u x) with h|h
  · have l := cap _ F.ha
    have u := cap _ F.hq
    rw [F.axis.ua,F.axis.va] at l
    rw [F.uq,F.vq] at u
    unfold feasible
    rw [abs_of_nonneg h]
    constructor <;> linarith only [l,u]
  have l := cap _ F.hb
  have u := cap _ F.hp
  rw [F.axis.ub,F.axis.vb] at l
  rw [F.up,F.vp] at u
  unfold feasible
  rw [abs_of_nonpos h]
  constructor <;> linarith only [l,u]

lemma pin_cases (hy : y ∈ shell (centers X D s) x s) :
    (y = a ∧ axisL m (C.u x) (C.v x)) ∨ (y = b ∧ axisL m (-C.u x) (C.v x)) ∨
    (y = p ∧ axisU m H (-C.u x) (C.v x)) ∨ (y = q ∧ axisU m H (C.u x) (C.v x)) := by
  obtain ⟨hy,he⟩ := mem_shell.mp hy
  have hh := C.metric x y
  rw [he,F.scale] at hh
  have ht := F.covered hy
  simp only [box,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rw [F.axis.ua,F.axis.va] at hh
    exact Or.inl ⟨rfl,by unfold axisL; linarith only [hh]⟩
  · rw [F.axis.ub,F.axis.vb] at hh
    exact Or.inr (Or.inl ⟨rfl,by unfold axisL;linarith only [hh]⟩)
  · rw [F.up,F.vp] at hh
    exact Or.inr (Or.inr (Or.inl ⟨rfl,by unfold axisU;linarith only [hh]⟩))
  · rw [F.uq,F.vq] at hh
    exact Or.inr (Or.inr (Or.inr ⟨rfl,by unfold axisU;linarith only [hh]⟩))

lemma slots (hx : x ∈ rest X D) :
    (shell (centers X D s) x s).card ≤ 2 ∧
      (2 ≤ (shell (centers X D s) x s).card → C.tag x ∈ tags m H) := by
  let S := shell (centers X D s) x s
  have h := F.feasible_pt hx
  have pick (u v : Pt) (P Q : Prop) (ht : ∀ y ∈ S, (y = u ∧ P) ∨ (y = v ∧ Q))
      (f : P → Q → C.tag x ∈ tags m H) :
      S.card ≤ 2 ∧ (2 ≤ S.card → C.tag x ∈ tags m H) := by
    have he : S ⊆ {u,v} := by
      intro y hy
      simp only [mem_insert,mem_singleton]
      exact (ht y hy).imp And.left And.left
    have hle := (card_le_card he).trans (card_insert_le _ _)
    rw [card_singleton] at hle
    refine ⟨hle,fun hh => pair_slots he hh ?_⟩
    intro hu hv
    have hn : u ≠ v := by
      intro e
      have := card_le_card he
      rw [e] at this
      simp at this
      omega
    exact f ((ht u hu).resolve_right (fun h => hn h.1)).2
      ((ht v hv).resolve_left (fun h => hn.symm h.1)).2
  rcases lt_trichotomy (C.u x) 0 with hn|hn|hn
  · have hf : feasible m H (-C.u x) (C.v x) := by simpa [feasible] using h
    have hl := F.kite.excludes (neg_pos.mpr hn) hf
    rw [neg_neg] at hl
    apply pick b p (axisL m (-C.u x) (C.v x)) (axisU m H (-C.u x) (C.v x))
    · intro y hy
      rcases F.pin_cases hy with k|k|k|k
      · exact (hl.1 k.2).elim
      · exact Or.inl k
      · exact Or.inr k
      · exact (hl.2 k.2).elim
    intro l u
    obtain ⟨e,hv⟩ := F.kite.mixed (neg_pos.mpr hn).le l u
    simp [Chart.tag,tags,neg_eq_iff_eq_neg.mp e,hv]
  · rw [hn] at h
    by_cases hk : axisL m 0 (C.v x)
    · have hu := F.kite.at_zero_not h hk
      apply pick a b True True
      · intro y hy
        have ht := F.pin_cases hy
        rw [hn,neg_zero] at ht
        tauto
      exact fun _ _ => by simp [Chart.tag,tags,hn,(F.kite.at_zero h).1 hk]
    apply pick p q (axisU m H 0 (C.v x)) (axisU m H 0 (C.v x))
    · intro y hy
      have ht := F.pin_cases hy
      rw [hn,neg_zero] at ht
      tauto
    exact fun e _ => by simp [Chart.tag,tags,hn,(F.kite.at_zero h).2 e]
  · have hl := F.kite.excludes hn h
    apply pick a q (axisL m (C.u x) (C.v x)) (axisU m H (C.u x) (C.v x))
    · intro y hy
      rcases F.pin_cases hy with k|k|k|k
      · exact Or.inl k
      · exact (hl.1 k.2).elim
      · exact (hl.2 k.2).elim
      · exact Or.inr k
    intro l u
    obtain ⟨e,hv⟩ := F.kite.mixed hn.le l u
    simp [Chart.tag,tags,e,hv]

end QuadFrame
end

section
structure KitePoints (X : Finset Pt) (D s : ℝ) (T L Z U : Pt) : Prop where
  hT : T ∈ corners X D s
  hL : L ∈ corners X D s
  hZ : Z ∈ corners X D s
  hU : U ∈ corners X D s
  cover : ∀ x ∈ corners X D s, x = T ∨ x = L ∨ x = Z ∨ x = U
  order₀ : 0 < dist Z L
  order₁ : dist Z L < dist Z U
  order₂ : dist Z U < dist Z T
  order₃ : dist Z T < dist T L
  mirror : dist U L = dist Z L

variable {X : Finset Pt} {D s m H : ℝ} {a b p q x y T L Z U : Pt} {C : Chart (D/2)}

namespace QuadFrame
variable (F : QuadFrame X D s a b p q C m H)
include F

lemma corner_image (h : Dry X D s) (hw : (rim X D s).card + 6 ≤ X.card) :
    4 ≤ (corners X D s).card ∧ (corners X D s).image C.tag = tags m H := by
  have hh := F.rim_degree h
  rw [between_comm] at hh
  have he : betweenCount (rim X D s) (centers X D s) s ≤
      (rim X D s).card + (corners X D s).card :=
    two_between (fun _ hx => (F.slots (rim_sub hx)).1)
  have hn := F.three
  have hc : 4 ≤ (corners X D s).card := by omega
  refine ⟨hc,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (F.slots (rim_sub (corner_sub hv))).2 (mem_heavy.mp hv).2
  rw [card_image_of_injective _ C.tag_inj]
  exact (tags_le _ _).trans hc

lemma kite_points (h : Dry X D s) (hw : (rim X D s).card + 6 ≤ X.card) :
    ∃ T L Z U, KitePoints X D s T L Z U := by
  have he := (F.corner_image h hw).2
  have pick (z) (hz : z ∈ tags m H) := mem_image.mp (he.symm ▸ hz :
    z ∈ (corners X D s).image C.tag)
  obtain ⟨T,hT,hT'⟩ := pick (0,kTop m) (by simp [tags])
  obtain ⟨L,hL,hL'⟩ := pick (0,kLow m H) (by simp [tags])
  obtain ⟨Z,hZ,hZ'⟩ := pick (kSide m H,kHigh m H) (by simp [tags])
  obtain ⟨U,hU,hU'⟩ := pick (-kSide m H,kHigh m H) (by simp [tags])
  have cover (x) (hx : x ∈ corners X D s) : x = T ∨ x = L ∨ x = Z ∨ x = U := by
    have hx' := mem_image_of_mem C.tag hx
    rw [he] at hx'
    simp only [tags,mem_insert,mem_singleton,← hT',← hL',← hZ',← hU'] at hx'
    rcases hx' with k|k|k|k
    · exact Or.inl (C.tag_inj k)
    · exact Or.inr (Or.inl (C.tag_inj k))
    · exact Or.inr (Or.inr (Or.inl (C.tag_inj k)))
    · exact Or.inr (Or.inr (Or.inr (C.tag_inj k)))
  simp only [Chart.tag,Prod.mk.injEq] at hT' hL' hZ' hU'
  have hl : scaled (D/2) (dist Z L) = kSide m H^2 + (kHigh m H - kLow m H)^2 := by
    rw [C.metric,hZ'.1,hZ'.2,hL'.1,hL'.2,sub_zero]
  have hu : scaled (D/2) (dist Z U) = (2*kSide m H)^2 := by
    rw [C.metric,hZ'.1,hZ'.2,hU'.1,hU'.2]; ring
  have ht : scaled (D/2) (dist Z T) = kSide m H^2 + (kTop m - kHigh m H)^2 := by
    rw [C.metric,hZ'.1,hZ'.2,hT'.1,hT'.2];ring
  have hk : scaled (D/2) (dist T L) = (kTop m - kLow m H)^2 := by
    rw [C.metric,hT'.1,hT'.2,hL'.1,hL'.2];ring
  have hq := F.kite.ladder
  rw [← hl,← hu,← ht,← hk] at hq
  have hp : 0 < dist Z L := by
    apply (scaled_lt C.pos le_rfl dist_nonneg).mp
    simpa only [scaled,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div] using hq.1
  refine ⟨T,L,Z,U,hT,hL,hZ,hU,cover,hp,(scaled_lt C.pos dist_nonneg dist_nonneg).mp hq.2.1,
    (scaled_lt C.pos dist_nonneg dist_nonneg).mp hq.2.2.1,
    (scaled_lt C.pos dist_nonneg dist_nonneg).mp hq.2.2.2,?_⟩
  apply (scaled_eq C.pos dist_nonneg dist_nonneg).mp
  rw [hl,C.metric,hU'.1,hU'.2,hL'.1,hL'.2]
  ring

end QuadFrame

lemma KitePoints.lower (K : KitePoints X D s T L Z U) (A : Top X D s) (h : Dry X D s) :
    13 ≤ X.card := by
  have hT := corner_sub K.hT
  have hL := corner_sub K.hL
  have hZ := corner_sub K.hZ
  have hU := corner_sub K.hU
  exact A.four_short h ⟨Z,hZ,L,hL,rfl⟩ ⟨Z,hZ,U,hU,rfl⟩ ⟨Z,hZ,T,hT,rfl⟩ ⟨T,hT,L,hL,rfl⟩
    K.order₀ K.order₁ K.order₂ K.order₃

lemma KitePoints.cut {t : ℝ} (K : KitePoints X D s T L Z U) (A : Third X D s t)
    (h : Dry X D s) (hx : x ∈ (corners X D s).erase T) (hy : y ∈ (corners X D s).erase T) :
    dist x y < t := by
  have hT := corner_sub K.hT
  have hL := corner_sub K.hL
  have ht := A.cap_t (rim_subset hT) (rim_subset hL)
    (lt_of_le_of_ne (A.rest_limit (rim_sub hT) (rim_subset hL)) (h _ (rim_sub hT) _ (rim_sub hL)))
  have h₁ := (K.order₂.trans K.order₃).trans_le ht
  have h₂ := K.order₁.trans h₁
  have h₃ := K.mirror.trans_lt h₂
  have hp := A.tpos
  rcases (K.cover _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1 with h'|h'|h' <;>
    rcases (K.cover _ (mem_erase.mp hy).2).resolve_left (mem_erase.mp hy).1 with k|k|k <;>
    rw [h',k] <;> first | simpa only [dist_self] using hp | assumption | rw [dist_comm];assumption
end

section
variable {X : Finset Pt} {D s m H : ℝ} {a b p q x y : Pt} {C : Chart (D/2)}

section
theorem QuadFrame.no_six (F : QuadFrame X D s a b p q C m H)
    (h : Dry X D s) (hw : (rim X D s).card + 6 ≤ X.card) : False := by
  have hh := F.no_inner_budget h
  obtain ⟨T,L,Z,U,K⟩ := F.kite_points h hw
  obtain ⟨t,A⟩ := F.third_top
  have hn := K.lower F.toTop h
  have hT := corner_sub K.hT
  have hc := F.four_centers
  have hf := F.three
  have hi := (F.corner_image h hw).1
  have hak := (F.slots (rim_sub hT)).1
  have hx := A.cut h (by omega) (by omega) hT (fun _ hy _ hz => K.cut A h hy hz)
  omega

namespace Bridge
variable (G : Bridge X D s a b)
include G

theorem dry_near (h : Dry X D s) : (rim X D s).card + 5 ≥ X.card := by
  by_contra! hs
  have hh := G.no_inner_budget h
  have := G.four_centers
  obtain ⟨p,q,F⟩ := G.trapeze (by omega)
  obtain ⟨C,m,H,K⟩ := F.frame
  exact K.no_six h hs

theorem dry_small (h : Dry X D s) :
    X.card ≤ 10 ∧ (distSet X).card = 4 ∧
    4 ≤ (rim X D s).card ∧ (rim X D s).card ≤ 5 ∧
    2 ≤ distMult (active X D) s ∧ (centers X D s).card = 4 := by
  have hn : X.card < distMult (active X D) s + 2*(centers X D s).card := by
    by_contra! hh
    have := G.inner_six h hh
    have := G.dry_near h
    omega
  have := G.four_centers
  have := G.three
  have := G.nine
  have := G.four_colors
  have := G.palette
  have := G.dry_near h
  have := G.rim_altman h
  have := G.smaller_card
  omega

end Bridge
end
end

section
set_option maxHeartbeats 1600000 in

lemma two_distance_identity {U V B A C L E : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hb : B = U ∨ B = V) (ha : A = U ∨ A = V) (hc : C = U ∨ C = V)
    (hl : L = U ∨ L = V) (he : E = U ∨ E = V)
    (p : (4*B-A)*(L+C-E)^2 = L*(2*C+2*B-U-V)^2)
    (q : A*(4*L*C-(L+C-E)^2) = L*(V-U)^2) : False := by
  rcases hb with h|h <;> rcases ha with i|i <;> rcases hc with j|j <;>
    rcases hl with k|k <;> rcases he with l|l <;> simp only [h,i,j,k,l] at p q
  · have hn : 8*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (V)*p + (4*U - V)*q
  · have hn : 2*U^3 ≠ 0 := by positivity
    apply hn
    linear_combination (1)*p + (1)*q
  · have hn : 36*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (U + 2*V)*p + (15*U - 2*V)*q
  · have hn : 4*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (4*U^2 + 2*U*V - V^2)*p + (8*U^2 - 6*U*V + V^2)*q
  · have hn : 6*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (-5*U + 2*V)*p + (-U + 2*V)*q
  · have hn : 12*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (11*U - 2*V)*p + (5*U + 2*V)*q
  · have hn : 4*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (49*U^2 + 24*U*V - 14*V^2)*p + (143*U^2 - 136*U*V + 14*V^2)*q
  · have hn : 4*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (-5*U + V)*p + (U - V)*q
  · have hn : 4*U^3 ≠ 0 := by positivity
    apply hn
    linear_combination (-1)*p + (1)*q
  · have hn : 4*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (U + V)*p + (3*U - V)*q
  · have hn : 6*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (-U + V)*p + (3*U - V)*q
  · have hn : 12*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (3*U^2 + 22*U*V - 4*V^2)*p + (29*U^2 - 22*U*V + 4*V^2)*q
  · have hn : 4*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (-2*U^2 - 3*U*V + V^2)*p + (-2*U^2 + 3*U*V - V^2)*q
  · have hn : 8*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (4*U + 3*V)*p + (4*U + V)*q
  · have hn : 36*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (9*U^2 - 346*U*V + 61*V^2)*p + (-773*U^2 + 998*U*V - 305*V^2)*q
  · have hn : 2*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (-3*U - 2*V)*p + (U - 2*V)*q
  · have hn : 4*U^3 ≠ 0 := by positivity
    apply hn
    linear_combination (-1)*p + (1)*q
  · have hn : 9*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (-4*U^2 + U*V)*p + (11*U^2 - 11*U*V + 2*V^2)*q
  · have hn : 8*U^2*V ≠ 0 := by positivity
    apply hn
    linear_combination (1)*p + (3)*q
  · have hn : 4*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (-11*U^2 - 5*U*V + 3*V^2)*p + (7*U^2 - 7*U*V - 3*V^2)*q
  · have hn : 3*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (-14*U^2 + 5*U*V)*p + (11*U^2 - 23*U*V + 10*V^2)*q
  · have hn : 24*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (62*U - 11*V)*p + (-74*U + 99*V)*q
  · have hn : 4*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (171*U^2 + 84*U*V - 49*V^2)*p + (-175*U^2 + 588*U*V - 343*V^2)*q
  · have hn : 4*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (-24*U + 5*V)*p + (20*U - 25*V)*q
  · have hn : 4*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (-5*U + V)*p + (U - V)*q
  · have hn : 4*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (3*U^2 + 3*U*V - V^2)*p + (-7*U^2 + 13*U*V - 3*V^2)*q
  · have hn : 6*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (-5*U + 2*V)*p + (-U + 2*V)*q
  · have hn : 12*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (11*U - 2*V)*p + (5*U + 2*V)*q
  · have hn : 4*U^5 ≠ 0 := by positivity
    apply hn
    linear_combination (26*U^2 + 24*U*V - 9*V^2)*p + (-30*U^2 + 72*U*V - 27*V^2)*q
  · have hn : 4*U^4 ≠ 0 := by positivity
    apply hn
    linear_combination (2*U + 3*V)*p + (-6*U + 9*V)*q
  · have hn : 4*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (17*U - 3*V)*p + (15*U - 9*V)*q
  · have hn : 2*U^3*V ≠ 0 := by positivity
    apply hn
    linear_combination (4*U + 3*V)*p + (-6*U + 9*V)*q
end

section
variable {x y z w v : Pt} {R T K N B A C L E F G : ℝ}

section
lemma bisector_elim (hl : 0 < L)
    (hr : 4*T^2 = L*A) (hs : R^2+T^2 = L*B) (hk : K^2+N^2 = L*C) (he : 2*K = L+C-E)
    (h₁ : 2*(R*K+T*N) = L*(B+C-F)) (h₂ : 2*(R*K-T*N) = L*(B+C-G)) :
    (4*B-A)*(L+C-E)^2 = L*(2*C+2*B-F-G)^2 ∧
    A*(4*L*C-(L+C-E)^2) = L*(G-F)^2 := by
  have hm : 4*R*K = L*(2*C+2*B-F-G) := by linarith only [h₁,h₂]
  have hn : 4*T*N = L*(G-F) := by linarith only [h₁,h₂]
  rw [← he]
  constructor
  · apply mul_left_cancel₀ hl.ne'
    linear_combination (4*K^2)*(hr - 4*hs) + congrArg (fun w : ℝ => w^2) hm
  apply mul_left_cancel₀ hl.ne'
  linear_combination (-4*N^2)*hr - 4*L*A*hk + congrArg (fun w : ℝ => w^2) hn

lemma bisector_identity (hxy : x ≠ y) (hzv : z ≠ v)
    (hz : dist z x = dist z y) (hv : dist v x = dist v y) :
    (4*dist z x^2-dist x y^2)*(dist z v^2+dist z w^2-dist v w^2)^2 =
        dist z v^2*(2*dist z w^2+2*dist z x^2-dist x w^2-dist y w^2)^2 ∧
    dist x y^2*(4*dist z v^2*dist z w^2-(dist z v^2+dist z w^2-dist v w^2)^2) =
        dist z v^2*(dist y w^2-dist x w^2)^2 := by
  have he : along z v x = along z v y := by
    have hh := along_eq z v x
    rw [hz,hv] at hh
    linarith only [hh,along_eq z v y]
  have hf : turn z v x = -turn z v y := by
    have h := coords z v x
    rw [hz,he] at h
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show turn z v x^2 = turn z v y^2 by linarith only [h,coords z v y])).resolve_left
    exact fun h => hxy (coord_inj hzv he h)
  apply bisector_elim (sq_pos_of_pos (dist_pos.mpr hzv)) (symmetric_chord hxy hzv rfl hz.symm
    rfl hv.symm) (coords z v x) (coords z v w) (along_eq z v w)
  · rw [coord_dot,mul_left_comm,along_eq]
  rw [he,hf,neg_mul,sub_neg_eq_add,coord_dot,mul_left_comm,along_eq,hz]
end
end

section
structure Quartet (X : Finset Pt) (D s t δ : ℝ) : Prop extends Third X D s t where
  key : lower X D s t = {δ}

variable {X W : Finset Pt} {D s t δ a b c : ℝ} {x y z v w : Pt}

lemma Bad.quartet (B : Bad X D) (h : (distSet X).card = 4) :
    ∃ s t δ, Quartet X D s t δ := by
  obtain ⟨s,T⟩ := B.top
  obtain ⟨t,H⟩ := T.third_top
  have := H.low_card
  obtain ⟨δ,hδ⟩ := card_eq_one.mp (show (lower X D s t).card = 1 by omega)
  exact ⟨s,t,δ,H,hδ⟩

lemma Third.quartet (H : Third X D s t) (h : (distSet X).card = 4) :
    ∃ δ, Quartet X D s t δ := by
  have := H.low_card
  obtain ⟨δ,hδ⟩ := card_eq_one.mp (show (lower X D s t).card = 1 by omega)
  exact ⟨δ,H,hδ⟩

def low2 (δ t a : ℝ) := a = δ ∨ a = t

lemma low2.switch (ha : low2 δ t a) (hb : low2 δ t b) (hc : low2 δ t c)
    (hne : a ≠ b) (hne' : a ≠ c) : b = c := by
  unfold low2 at *
  grind

lemma low2.sq (h : low2 δ t a) : a^2 = δ^2 ∨ a^2 = t^2 :=
  h.imp (fun he => congrArg (· ^ (2:ℕ)) he) (fun he => congrArg (· ^ (2:ℕ)) he)

namespace Quartet
variable (Q : Quartet X D s t δ)
include Q

lemma smallest : δ ∈ smaller X D s := (mem_erase.mp
    (show δ ∈ lower X D s t by rw [Q.key];simp)).2

lemma positive' : 0 < δ := pos_of_mem_distSet (mem_smaller.mp Q.smallest).2.2
lemma gap' : δ < t := Q.low (by rw [Q.key];simp)

lemma short (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (h : dist x y < s) :
    low2 δ t (dist x y) := by
  by_cases he : dist x y = t
  · exact Or.inr he
  have hm : dist x y ∈ lower X D s t := mem_erase.mpr
    ⟨he,mem_smaller.mpr ⟨h.ne,(h.trans Q.gap).ne,realize hx hy hne⟩⟩
  rw [Q.key,mem_singleton] at hm
  exact Or.inl hm

lemma first : FirstGap X δ t := by
  obtain ⟨_,hd,h⟩ := mem_smaller.mp Q.smallest
  refine ⟨Q.positive',Q.gap',?_,Q.frequent _ h hd⟩
  intro u hu v hv hne
  by_cases he : dist u v < s
  · exact (Q.short hu hv hne he).imp_right (fun k => k.ge)
  exact Or.inr (Q.lt.le.trans (le_of_not_gt he))

lemma narrow : t < 2*δ := by
  by_contra! h
  have hh : 4*δ^2 ≤ t^2 := by
    have hp := Q.positive'
    nlinarith only [(sq_le_sq₀ (by positivity) Q.tpos.le).mpr h]
  have hp := sq_pos_of_pos Q.positive'
  have hk := Q.first.constraint (by linarith)
  linarith only [hk,sq_pos_of_pos hp,mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg t) (sub_nonpos.mpr hh)]

lemma height (ha : low2 δ t a) (hb : low2 δ t b) (hc : low2 δ t c) :
    0 < 4*a^2*b^2 - (a^2+b^2-c^2)^2 := by
  have ht := Q.gap'
  have hn := Q.narrow
  have ha' : δ ≤ a ∧ a ≤ t := by rcases ha with h|h <;> constructor <;> linarith
  have hb' : δ ≤ b ∧ b ≤ t := by rcases hb with h|h <;> constructor <;> linarith
  have hc' : δ ≤ c ∧ c ≤ t := by rcases hc with h|h <;> constructor <;> linarith
  have he : 0 < (a+b-c)*(a+b+c)*((a-b+c)*(b-a+c)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  linarith only [he]

lemma rim_short (h : Dry X D s) (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hn : x ≠ y) :
    low2 δ t (dist x y) :=
  Q.short (rim_subset hx) (rim_subset hy) hn
    (lt_of_le_of_ne (Q.rest_limit (rim_sub hx) (rim_subset hy)) (h _ (rim_sub hx) _ (rim_sub hy)))

end Quartet

lemma bisector_forbidden (Q : Quartet X D s t δ) (hxy : x ≠ y) (hzv : z ≠ v)
    (hz : dist z x = dist z y) (hv : dist v x = dist v y)
    (ha : low2 δ t (dist x y)) (hb : low2 δ t (dist z x))
    (hc : low2 δ t (dist z w)) (hl : low2 δ t (dist z v)) (he : low2 δ t (dist v w))
    (hf : low2 δ t (dist x w)) (hg : low2 δ t (dist y w)) : False := by
  obtain ⟨p,q⟩ := bisector_identity (w := w) hxy hzv hz hv
  have el := two_distance_identity (sq_pos_of_pos Q.positive') (sq_pos_of_pos Q.tpos) hb.sq ha.sq hc.sq hl.sq he.sq
  by_cases hh : dist x w = dist y w
  · rw [hh,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at q
    exact (mul_pos (sq_pos_of_pos (dist_pos.mpr hxy)) (Q.height hl hc he)).ne' q
  rcases hf with f|f <;> rcases hg with g|g
  · exact hh (f.trans g.symm)
  · rw [f,g] at p q
    exact el p q
  · rw [f,g] at p q
    apply el <;> linarith only [p,q]
  · exact hh (f.trans g.symm)
end

section
lemma turn_facing {a b x z : Pt} {s : ℝ}
    (hab : a ≠ b) (hax : dist a x = s) (hbx : dist b x = s)
    (hz : dist x z ≤ s) (h : dist a b^2 < dist a z^2 + dist b z^2) :
    0 < turn a b x * turn a b z := by
  have ha := along_eq a b x
  rw [hax,hbx] at ha
  have hc : along a b x = dist a b^2/2 := by linarith only [ha]
  have he := coords_dist a b x z
  have hf := coords a b x
  rw [hc] at he hf
  rw [hax] at hf
  have hh := mul_lt_mul_of_pos_left h (sq_pos_of_pos (dist_pos.mpr hab))
  have hm := mul_le_mul_of_nonneg_left (sq_cap hz) (sq_nonneg (dist a b))
  linarith only [he,hf,hh,hm,coords a b z,congrArg (fun t => dist a b^2*t) (along_eq a b z)]

structure Gate (X : Finset Pt) (D s t δ : ℝ) (v x y : Pt) : Prop extends Quartet X D s t δ where
  dry : Dry X D s
  hv : v ∈ centers X D s
  hx : x ∈ rim X D s
  hy : y ∈ rim X D s
  ne : x ≠ y
  vx : dist v x = s
  vy : dist v y = s
  two : (shell (rim X D s) v s).card ≤ 2

variable {X : Finset Pt} {D s t δ : ℝ} {x y z v u w : Pt}

namespace Gate
variable (G : Gate X D s t δ v x y)
include G

lemma exact_pair : shell (rim X D s) v s = {x,y} :=
  (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_shell.mpr ⟨G.hx,G.vx⟩,
    singleton_subset_iff.mpr (mem_shell.mpr ⟨G.hy,G.vy⟩)⟩)
      (by rw [card_pair G.ne];exact G.two)).symm

lemma other (hz : z ∈ rim X D s) (hx : x ≠ z) (hy : y ≠ z) :
    low2 δ t (dist v z) := by
  have hv := centers_sub G.hv
  apply G.short (active_sub hv) (rim_subset hz) (fun h => active_rim_out hv (h ▸ hz))
  apply lt_of_le_of_ne ((dist_comm _ _).trans_le (G.rest_limit (rim_sub hz) (active_sub hv)))
  intro he
  have h : z ∈ shell (rim X D s) v s := mem_shell.mpr ⟨hz,he⟩
  rw [G.exact_pair,mem_insert,mem_singleton] at h
  exact h.elim hx.symm hy.symm

lemma off_axis (hz : z ∈ rim X D s) (hw : w ∈ rim X D s)
    (hx : x ≠ z) (hy : y ≠ z) (hx' : x ≠ w) (hy' : y ≠ w) (hzw : z ≠ w) :
    dist x z ≠ dist y z := by
  intro he
  have hv : z ≠ v := fun e => active_rim_out (centers_sub G.hv) (e ▸ hz)
  have hl := G.other hz hx hy
  rw [dist_comm] at hl
  apply bisector_forbidden G.toQuartet G.ne hv _ (G.vx.trans G.vy.symm)
    (G.rim_short G.dry G.hx G.hy G.ne) (G.rim_short G.dry hz G.hx hx.symm)
    (G.rim_short G.dry hz hw hzw) hl (G.other hw hx' hy')
    (G.rim_short G.dry G.hx hw hx') (G.rim_short G.dry G.hy hw hy')
  rwa [dist_comm z,dist_comm z y]

lemma front (hz : z ∈ rim X D s) (hx : x ≠ z) (hy : y ≠ z)
    (h : dist x z ≠ dist y z) : 0 < turn x y v * turn x y z := by
  apply turn_facing G.ne ((dist_comm _ _).trans G.vx) ((dist_comm _ _).trans G.vy)
    ((dist_comm _ _).trans_le (G.rest_limit (rim_sub hz) (active_sub (centers_sub G.hv))))
  have ha := G.rim_short G.dry G.hx hz hx
  have hb := G.rim_short G.dry G.hy hz hy
  have hc := G.cap_t (rim_subset G.hx) (rim_subset G.hy)
    (lt_of_le_of_ne (G.rest_limit (rim_sub G.hx) (rim_subset G.hy))
      (G.dry _ (rim_sub G.hx) _ (rim_sub G.hy)))
  have he : dist x z = t ∨ dist y z = t := by unfold low2 at ha hb;grind
  rcases he with k|k
  · rw [k]; linarith only [sq_cap hc,sq_pos_of_pos (dist_pos.mpr hy)]
  · rw [k]; linarith only [sq_cap hc,sq_pos_of_pos (dist_pos.mpr hx)]

lemma mirror (hz : z ∈ rim X D s) (hw : w ∈ rim X D s)
    (hx : x ≠ z) (hy : y ≠ z) (hx' : x ≠ w) (hy' : y ≠ w) (hzw : z ≠ w) :
    dist x z = dist y w ∧ dist x w = dist y z ∧ dist x z ≠ dist x w := by
  have ha := G.rim_short G.dry G.hx hz hx
  have hb := G.rim_short G.dry G.hy hz hy
  have hc := G.rim_short G.dry G.hx hw hx'
  have hd := G.rim_short G.dry G.hy hw hy'
  have hn := G.off_axis hz hw hx hy hx' hy' hzw
  have hn' := G.off_axis hw hz hx' hy' hx hy hzw.symm
  have hne : dist x z ≠ dist x w := by
    intro he
    have hk : dist y z = dist y w := ha.switch hb hd hn (he ▸ hn')
    apply hzw
    apply eq_of_radii_on_side G.ne he hk
    have ht := mul_pos (G.front hz hx hy hn) (G.front hw hx' hy' hn')
    apply le_of_lt
    apply pos_of_mul_pos_right _ (sq_nonneg (turn x y v))
    linarith only [ht]
  exact ⟨hc.switch ha hd hne.symm hn',ha.switch hc hb hne hn,hne⟩

end Gate
end

end
end Erdos132.First
