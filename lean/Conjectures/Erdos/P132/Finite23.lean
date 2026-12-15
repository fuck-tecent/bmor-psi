import Mathlib
import Conjectures.Erdos.P132.Finite22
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
lemma no_wings_paid (J : Jump (outer X D s) e a p b q)
    (h : endCost X D s t a b + endCost X D s t p q = 0) :
    LocalPaid X D s t e a p b q := by
  have h₁ := localSlotCost_le (t:=t) J
  have h₂ := localSlotCost_le (t:=t) J.swap
  rw [dist_comm q a] at h₁
  rw [dist_comm p b] at h₂
  unfold LocalPaid;omega

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma small_wing (hj : 2 ≤ components X D) (hs : s ≤ 0.775*D)
    (J : Jump (outer X D s) e a p b q) (he : dist a q = s)
    (L : HasSlot X D s a p) (R : HasSlot X D s b q)
    (h : 0 < wayCost X D s t a b) : False := by
  obtain ⟨c,z,x,w,F,W,_⟩ := clash_witness (pos_way h)
  have h₁ := (F.local_center_length G W J he R).1
  have h₂ := F.ends.chord.trans_lt (G.little_star hj hs F.hub)
  rw [← h₁] at h₂
  obtain ⟨v,L⟩ := L
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have hl : dist a p ≤ s := G.cap _ ha _ hp fun h =>
    G.outer_paired.no_side J.edge (G.bar_base G.outer_held outer_X J.edge.left J.edge.right h)
  have hr := cross_product_lower rfl F.ab hpq he.le ((dist_comm _ _).trans_le (G.jump_cap J))
  have hd := G.pos
  linarith only [hr,mul_le_mul hl h₂.le dist_nonneg G.positive.le,
    mul_le_mul_of_nonneg_right hs hd.le,
    (sq_le_sq₀ G.positive.le (by positivity)).mpr hs,sq_pos_of_pos hd]

lemma small_wings (hj : 2 ≤ components X D) (hs : s ≤ 0.775*D)
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s)
    (L : HasSlot X D s a p) (R : HasSlot X D s b q) : endCost X D s t a b = 0 := by
  unfold endCost
  have := le_of_not_gt (G.small_wing hj hs J k L R)
  have := le_of_not_gt (G.small_wing hj hs J.swap h R L)
  omega

lemma small_paid (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s)
    (K : pairedSlots X D s t a p b q ∧ 12*(s^2-t^2) ≤ 7*(D^2-s^2))
    (H : CenterEnd X D s t u v) : LocalPaid X D s t e a p b q := by
  obtain ⟨S,hs,hm⟩ := H.small K.2
  obtain ⟨z,w,L,R,hzw⟩ := K.1
  have P := (L.local_joined G J).paired h ((dist_comm _ _).trans k)
  have he := P.balanced (by linarith only [(sq_lt_sq₀ G.positive.le
    (G.positive.le.trans hs.le)).mpr hs,sq_nonneg D]) L.2.1 L.2.2 R.2.1 R.2.2
  rw [hzw] at he
  have ht := lt_of_not_ge (fun h => (hm h).not_ge he)
  have S := S.resolve_right ht.not_ge
  exact no_wings_paid J (by rw [G.small_wings S.pair ht.le J h k ⟨z,L⟩ ⟨w,R⟩,
    G.small_wings S.pair ht.le J.rev ((dist_comm _ _).trans k) ((dist_comm _ _).trans h)
      (slot_flip.mp ⟨z,L⟩) (slot_flip.mp ⟨w,R⟩),add_zero])

end LocalRay
end

section
lemma center_end_cap (X : Finset Pt) (D s t : ℝ) (a b : Pt) :
    flagN (CenterEnd X D s t a b) + flagN (CenterEnd X D s t b a) + endCost X D s t a b ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) + fee X D s t a b := by
  have ha := flagN_le (CenterEnd X D s t a b)
  have hb := flagN_le (CenterEnd X D s t b a)
  by_cases k : 0 < endCost X D s t a b
  · rw [flagN_of (endCost_pins k).1,flagN_of (endCost_pins k).2]
    have h₀ := endCost_cap X D s t a b
    by_cases h : CenterEnd X D s t a b
    · have hn : ¬CenterEnd X D s t b a := by
        intro H
        rw [endCost,h.free,H.free] at k
        omega
      rw [debit_mark k (.inl h),flagN_off hn]
      omega
    rw [flagN_off h]
    by_cases hh : CenterEnd X D s t b a
    · rw [debit_mark k (.inr hh)]
      omega
    rw [flagN_off hh];omega
  have := flagN_mono (fun h : CenterEnd X D s t a b => h.pins.1)
  have := flagN_mono (fun h : CenterEnd X D s t b a => h.pins.1)
  omega

lemma LocalRay.double_paid (G : LocalRay X D s t)
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    LocalPaid X D s t e a p b q := by
  have h₁ := G.double_slot J h k
  have h₂ := G.double_slot J.swap k h
  have hr : pairedSlots X D s t b q a p ↔ pairedSlots X D s t a p b q :=
    ⟨pairedSlots.swap,pairedSlots.swap⟩
  rw [hr] at h₂
  unfold LocalPaid
  by_cases K : pairedSlots X D s t a p b q ∧ 12*(s^2-t^2) ≤ 7*(D^2-s^2)
  · by_cases hn : ∃ u v, CenterEnd X D s t u v
    · obtain ⟨u,v,H⟩ := hn
      exact G.small_paid J h k K H
    push Not at hn
    rw [flagN_of K,flagN_off (hn a b),flagN_off (hn p q)] at h₁
    rw [flagN_of K,flagN_off (hn b a),flagN_off (hn q p)] at h₂
    obtain ⟨z,w,L,R,_⟩ := K.1
    obtain ⟨ha,hp⟩ := L.pins (outer_X J.edge.left) (outer_X J.edge.right)
    obtain ⟨hb,hq⟩ := R.pins (outer_X J.other.left) (outer_X J.other.right)
    rw [flagN_of ha,flagN_of hp,flagN_of hb,flagN_of hq]
    have := endCost_cap X D s t a b
    have := endCost_cap X D s t p q
    by_cases hh : 0 < endCost X D s t a b ∧ 0 < endCost X D s t p q
    · have F : BothSlots X D s t a p b q :=
        ⟨⟨⟨z,L⟩,⟨w,R⟩⟩,.inr (.inr ⟨h,k,K⟩)⟩
      obtain ⟨r₁,r₂⟩ := debit_pair J hh.1 hh.2 F
      omega
    omega
  rw [flagN_off K] at h₁ h₂
  have := center_end_cap X D s t a b
  have := center_end_cap X D s t p q
  omega
end

section
lemma LocalRay.single_fee (G : LocalRay X D s t)
    (J : Jump (outer X D s) e a p b q) (k : dist a q ≠ s) :
    flagN (CenterEnd X D s t a b) + endCost X D s t a b ≤ 2 := by
  by_cases h : CenterEnd X D s t a b
  · rw [flagN_of h,endCost,h.free]
    by_contra! hn
    obtain ⟨_,_,_,_,F,W,hy⟩ := clash_witness (pos_way_full (show 2 ≤ wayCost X D s t a b by omega))
    exact k (F.local_out G W J hy).2.1
  rw [flagN_off h,zero_add]
  exact endCost_cap X D s t a b

lemma LocalRay.one_paid (G : LocalRay X D s t)
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s)
    (hc : 0 < endCost X D s t a b + endCost X D s t p q) :
    LocalPaid X D s t e a p b q := by
  obtain ⟨ha,hb,hp,hq⟩ := G.single_pins J k hc
  have h₁ := G.single_slot J h k
  have h₂ := G.single_slot J.rev.swap ((dist_comm _ _).trans h) (by rwa [dist_comm])
  rw [localSlotCost_rev,dist_comm q a,slot_flip] at h₂
  have h₃ := G.single_fee J k
  have h₄ := G.single_fee J.rev.swap (by rwa [dist_comm])
  rw [endCost_swap X D s t q p] at h₄
  unfold LocalPaid
  rw [flagN_of ha,flagN_of hb,flagN_of hp,flagN_of hq]
  have h₅ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s a p => h.1)
  have h₆ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s b q => h.1)
  have h₇ := flagN_le (CenterEnd X D s t a b)
  have h₈ := flagN_le (CenterEnd X D s t q p)
  by_cases H : 0 < endCost X D s t a b
  · by_cases K : 0 < endCost X D s t p q
    · have L := (G.one_side J k H).2
      have R := slot_flip.mp (G.one_side J.rev.swap (by rwa [dist_comm])
        (by rw [endCost_swap];exact K)).2
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s a p => u.2 L)] at h₁
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s b q => u.2 R)] at h₂
      rcases (G.cap_t (outer_X J.edge.left) (outer_X J.other.right)
        (lt_of_le_of_ne (G.jump_cap J.swap) k)).lt_or_eq with hs|hs
      · rw [flagN_of hs];omega
      obtain ⟨r₁,r₂⟩ := debit_pair J H K ⟨⟨L,R⟩,.inl ⟨h,hs⟩⟩
      omega
    by_cases m : CenterEnd X D s t q p
    · have := debit_other J H (.inr m)
      omega
    rw [flagN_off m] at h₂
    omega
  by_cases m : CenterEnd X D s t a b
  · have := debit_other J.rev (by omega : 0 < endCost X D s t p q) (.inl m)
    omega
  rw [flagN_off m] at h₁
  omega
end

section
lemma LocalRay.gap_paid (G : LocalRay X D s t)
    (J : Jump (outer X D s) e a p b q) : LocalPaid X D s t e a p b q := by
  rcases eq_or_ne (endCost X D s t a b + endCost X D s t p q) 0 with hh|hh
  · exact no_wings_paid J hh
  have hc := Nat.pos_of_ne_zero hh
  by_cases h : dist b p = s
  · by_cases k : dist a q = s
    · exact G.double_paid J h k
    exact G.one_paid J h k hc
  have k : dist a q = s := by
    rcases cost_split hc with L|L
    · rcases G.with_end J L with R|R|R
      · exact R.1
      · exact R.1
      exact (h R.1).elim
    have h' : dist p b ≠ s := by rwa [dist_comm]
    exact (dist_comm _ _).trans (G.one_side J.rev h' L).1
  rw [endCost_swap X D s t a b,endCost_swap X D s t p q] at hc
  exact (G.one_paid J.swap k h hc).swap

def billed (X : Finset Pt) (D s t : ℝ) :=
  (terminalDirs X D).filter fun m => Debit X D s t m.1 m.2

lemma billed_sub : billed X D s t ⊆ terminalDirs X D := filter_subset _ _

lemma billed_clash : billed X D s t ⊆ clashes X X D s t := by
  rintro ⟨a,b⟩ h
  have h₀ := (mem_filter.mp h).2.1
  have h₁ := (mem_fanDirs.mp (mem_terminalDirs.mp (billed_sub h)).1).1
  change 0 < endCost X D s t a b at h₀
  rw [endCost] at h₀
  rcases cost_split h₀ with k|k
  · exact pos_way k
  exact ((mem_sdiff.mp (mem_terminalDirs.mp (clashes_sub (pos_way k))).2).2 h₁).elim

lemma fee_eq (X : Finset Pt) (D s t : ℝ) (a b : Pt) :
    fee X D s t a b =
      flagN ((a,b) ∈ billed X D s t) + flagN ((b,a) ∈ billed X D s t) := by
  by_cases h : Debit X D s t a b
  · rw [h.one]
    have k := h.1
    rw [endCost] at k
    rcases cost_split k with H|H
    · have hv : (a,b) ∈ billed X D s t := mem_filter.mpr ⟨clashes_sub (pos_way H),h⟩
      have hn : (b,a) ∉ billed X D s t := fun hm =>
        (mem_sdiff.mp (mem_terminalDirs.mp (billed_sub hm)).2).2
          (mem_fanDirs.mp (mem_terminalDirs.mp (billed_sub hv)).1).1
      rw [flagN_of hv,flagN_off hn,add_zero]
    have hv : (b,a) ∈ billed X D s t := mem_filter.mpr ⟨clashes_sub (pos_way H),h.swap⟩
    have hn : (a,b) ∉ billed X D s t := fun hm =>
      (mem_sdiff.mp (mem_terminalDirs.mp (billed_sub hm)).2).2
        (mem_fanDirs.mp (mem_terminalDirs.mp (billed_sub hv)).1).1
    rw [flagN_of hv,flagN_off hn,zero_add]
  have hn : (a,b) ∉ billed X D s t := fun hm => h (mem_filter.mp hm).2
  have hn' : (b,a) ∉ billed X D s t := fun hm => h (Debit.swap (mem_filter.mp hm).2)
  rw [fee,flagN_off hn,flagN_off hn',flagN_off h,zero_add]

def payFee (X : Finset Pt) (D s t e : ℝ) (m : Pt × Pt) :=
  fee X D s t m.1 (facing (outer X D s) e m.1) +
  fee X D s t m.2 (facing (outer X D s) (-e) m.2)

lemma Top.payFee_total (T : Top X D s) (he : e^2=1) (t : ℝ) :
    (∑ m ∈ allJumps X D s e, payFee X D s t e m) = 2*(billed X D s t).card := by
  unfold payFee
  rw [T.both_sum e (fee X D s t)]
  simp only [fee_eq]
  rw [sum_add_distrib,sum_add_distrib (s:=seams _ (-e)),
    seam_flip_sum _ e (fun a b => flagN ((a,b) ∈ billed X D s t)),
    seam_flip_sum _ (-e) (fun a b => flagN ((a,b) ∈ billed X D s t))]
  simp only [Prod.mk.eta]
  have := T.seams_cover he (billed_sub (s:=s) (t:=t))
  omega
end

section
namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma total_gaps (he : e^2=1) :
    2*((∑ z ∈ lastLayer X D s, localCleanTotal X D s t e z) +
      ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*components X D+2*(shortJumps (outer X D s) e t).card) +
      2*(billed X D s t).card := by
  let f := fun m : Pt × Pt => localSlotCost X D s t e m.1 m.2
  let g := jumpBase X D s t e
  let m' := mates (outer X D s) e
  have h : ∀ m ∈ allJumps X D s e, f m + f (m' m) + payEnds X D s t e m ≤
      g m + g (m' m) + payFee X D s t e m := by
    rintro ⟨a,p⟩ hm
    obtain ⟨_,_,b,q,J⟩ := mem_jumps.mp hm
    have F : Jump (outer X D s) e a p b q := J
    have H := G.gap_paid F
    have h' := facing_eq F.end_right
    simp only [f,g,m',jumpBase,payEnds,payFee,mates_eq F,
      facing_eq F.start,facing_eq F.finish,h']
    unfold LocalPaid at H
    omega
  have hk := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,G.end_total he,G.payFee_total he] at hk
  unfold m' at hk
  rw [sum_mates _ _ _ _ f,sum_mates _ _ _ _ g] at hk
  change (∑ m ∈ allJumps X D s e, f m) + (∑ m ∈ allJumps X D s e, f m) + _ ≤
    (∑ m ∈ allJumps X D s e, g m) + (∑ m ∈ allJumps X D s e, g m) +
      2*(billed X D s t).card at hk
  have hf : (∑ m ∈ allJumps X D s e, f m) = ∑ z ∈ lastLayer X D s, localCleanTotal X D s t e z :=
    Top.localSum_slots _ _ _ _ _
  have hg : (∑ m ∈ allJumps X D s e, g m) ≤ 4*components X D+2*(shortJumps (outer X D s) e t).card :=
    G.jumpBase_sum he t
  omega

end LocalRay
end

section
namespace LocalRay

variable (G : LocalRay X D s t)
include G

set_option maxHeartbeats 600000 in
lemma raw_improved (he : e^2=1) :
    2*(2*(distMult X s + distMult X t) + 4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + localLayerRemainder X D s t e +
        ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
        2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) +
      2*(billed X D s t).card := by
  have k := sum_le_sum (fun _ hz => G.local_price he hz)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.total_gaps he
  have := G.price_total
  unfold localLayerRemainder
  omega

set_option maxHeartbeats 600000 in
lemma raw_weak (he : e^2=1) :
    2*(4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        localLayerRemainder X D s t e + hubRemainder X D s t) ≤
      4*(claims X D s t).card + 2*(billed X D s t).card := by
  have := G.raw_improved he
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

lemma improved (he : e^2=1) :
    4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        localLayerRemainder X D s t e + hubRemainder X D s t ≤
      2*(claims X D s t).card + (billed X D s t).card := by
  have := G.raw_weak he
  omega

lemma basic :
    2 + isolatedD X D + 2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t ≤
      (claims X D s t).card + components X D := by
  have := G.improved (by norm_num : (1:ℝ)^2=1)
  have := G.terminal_count
  have := card_le_card (billed_sub (X:=X) (D:=D) (s:=s) (t:=t))
  omega

end LocalRay
end

section
lemma Top.wet_jump (T : Top X D s) (hr : ¬Dry X D s) :
    ∃ a p b q, Jump (outer X D s) 1 a p b q ∧ a ∈ active X D ∧ p ∈ innerEnds X D s := by
  obtain ⟨x,hx,y,hy,k⟩ := T.has_inside hr
  have hn := card_pos.mpr (show (innerEnds X D s).Nonempty from ⟨x,mem_pin hx hy k⟩)
  have hp := T.endpoints
  have hl := T.outer_held.inside_strict (card_pos.mp (show 0 < (active X D).card by omega))
    (show active X D ⊆ outer X D s from pin_outer) (by rw [outer_card];omega)
  obtain ⟨a,ha,h⟩ := exists_mem_notMem_of_card_lt_card hl
  have L := T.outer_paired.step_around (by norm_num : (1:ℝ)^2=1) (pin_outer ha)
  have hk := (mem_union.mp L.right).resolve_left (fun hh => h (mem_filter.mpr ⟨ha,hh⟩))
  rcases T.outer_paired.shared L with ⟨b,A,P⟩|⟨b,q,J⟩
  · exact (active_ne_inner (T.pin_partner ha A.toBase) (T.inner_mate hk P.toBase).1 rfl).elim
  exact ⟨a,_,b,q,J,ha,hk⟩

lemma Top.on_seam (T : Top X D s) (S : Seam (outer X D s) e a b)
    (ha : a ∈ hubs X D) : (a,b) ∈ terminalDirs X D := by
  have H := (T.seam_outer (hubs_pin ha)).mp S
  obtain ⟨_,K⟩ := T.pins_paired.tip (sign_neg H.sign) H.left
  exact mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨ha,T.tip_visible H.toTip K⟩,T.seam_leaf H ha⟩

lemma Top.border_mark (T : Top X D s) (J : Jump (outer X D s) e a p b q)
    (hp : p ∈ innerEnds X D s) (ha : a ∈ hubs X D) (h : (a,b) ∈ billed X D s t) :
    CenterEnd X D s t a b := by
  have ht := T.on_seam J.seam ha
  have hd : Debit X D s t a b := (mem_filter.mp h).2
  rcases hd.2 with (k|k)|⟨f,u,v,K,hk⟩
  · exact k
  · exact ((mem_sdiff.mp k.pins.2).2 ha).elim
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.edge.sign.trans J.edge.sign.symm) with rfl|rfl
  · obtain rfl := K.edge.unique J.edge
    have hv := (T.inner_mate hp K.finish.toBase).1
    rcases hk with (k|k)|⟨_,H⟩
    · exact (active_ne_inner k.pins.1 hp rfl).elim
    · exact (active_ne_inner k.pins.1 hv rfl).elim
    obtain ⟨_,H⟩ := H.1.1
    exact (active_ne_inner (H.pins (outer_X K.edge.left) (outer_X K.edge.right)).2 hp rfl).elim
  exact (T.one_seam ht (mem_seams.mpr J.seam) (mem_seams.mpr K.seam)).elim

lemma Top.hub_or (T : Top X D s) (ha : a ∈ active X D) (B : Base (outer X D s) a b)
    (hi : isolatedD X D = 0) : a ∈ hubs X D ∨ b ∈ hubs X D := by
  by_contra! h
  have hk := mult_nonzero T.pos (show a ∈ tipsD X D from mem_sdiff.mpr ⟨ha,h.1⟩)
    (show b ∈ tipsD X D from mem_sdiff.mpr ⟨T.pin_partner ha B,h.2⟩) (T.outer_D ha B)
  exact (Nat.ne_of_gt hk) hi

lemma Top.border_hub (T : Top X D s) (J : Jump (outer X D s) e a p b q)
    (ha : a ∈ active X D) (hp : p ∈ innerEnds X D s) (hi : isolatedD X D = 0)
    (H : billed X D s t = terminalDirs X D) :
    (a ∈ active (hubs X D) D ∧ CenterEnd X D s t a b) ∨
      (b ∈ active (hubs X D) D ∧ CenterEnd X D s t b a) := by
  rcases T.hub_or ha J.start.toBase hi with h|h
  · have k := T.border_mark J hp h (H.symm ▸ T.on_seam J.seam h)
    exact .inl ⟨k.link h,k⟩
  have k := T.border_mark J.swap (T.inner_mate hp J.finish.toBase).1 h
    (H.symm ▸ T.on_seam J.swap.seam h)
  exact .inr ⟨k.link h,k⟩
end

section
lemma LocalRay.claim_clear (G : LocalRay X D s t) (ha : a ∈ claims X D s t) :
    middleD X D a = ∅ ∧ (shell (hubs X D) a D).card = 2 := by
  obtain ⟨u,v,L,_,h,hu,hv⟩ := G.claim_pair ha
  obtain ⟨b,z,F,K⟩ := L.local_forward G h
  obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
  have hn : x ≠ a := fun he => G.lt.ne (hzx.symm.trans (he ▸ F.zb))
  have H : FanEdge X D s a v u x :=
    ⟨L.xu,L.xc,L.xa,hx,L.uc,L.ua,hvx,F.local_forward G K L.ne hx hvx hzx,L.ne,hn⟩
  have hs : ({u,v} : Finset Pt) ⊆ shell (hubs X D) a D :=
    insert_subset (mem_shell.mpr ⟨hu,L.ua⟩) (singleton_subset_iff.mpr (mem_shell.mpr ⟨hv,L.uc⟩))
  refine ⟨L.clear H,le_antisymm (G.hubs_two a) ?_⟩
  simpa [L.ne] using card_le_card hs

lemma LocalRay.full_claim (G : LocalRay X D s t) (h : a ∈ claims X D s t) :
    ∃ u v b c z w, FullClaim X D s t a u v b c z w := by
  obtain ⟨u,v,A,h₁,h₂,_⟩ := G.claim_pair h
  obtain ⟨b,z,L,M⟩ := A.local_forward G h₂
  obtain ⟨c,w,R,N⟩ := A.rev.local_forward G h₁
  exact ⟨u,v,b,c,z,w,A,h,L,R,M,N⟩

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma claim_small (h : (claims X D s t).Nonempty) :
    (claims X D s t).card < distMult (hubs X D) D := by
  have ha := G.toBad.forest.strict G.pos (claims_sub.trans hubs_X) h
  have hh := between_double_le (claims_sub (X:=X) (D:=D) (s:=s) (t:=t)) G.pos
  have h' : betweenCount (claims X D s t) (hubs X D) D = 2*(claims X D s t).card := by
    rw [betweenCount,sum_congr rfl (fun _ ha => (G.claim_clear ha).2),sum_const,smul_eq_mul,mul_comm]
  rw [h'] at hh
  omega

lemma two_claim (hj : 2 ≤ components X D) : (claims X D s t).card ≤ 1 := by
  have := G.six_edges
  have := G.hub_edges
  have := G.isolated_lt G.has_hub
  have hp := G.few_components
  rcases (claims X D s t).eq_empty_or_nonempty with h|h
  · simp [h]
  have := G.claim_small h
  omega

lemma no_claim (hc : claims X D s t = ∅) :
    components X D = 2 ∧ isolatedD X D = 0 ∧ billed X D s t = terminalDirs X D ∧
      2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t +
        localLayerRemainder X D s t 1 + hubRemainder X D s t = 0 := by
  have h := G.improved (by norm_num : (1:ℝ)^2=1)
  rw [hc,card_empty] at h
  have := G.terminal_count
  have := G.few_components
  have := card_le_card (billed_sub (X:=X) (D:=D) (s:=s) (t:=t))
  exact ⟨by omega,by omega,eq_of_subset_of_card_le billed_sub (by omega),by omega⟩

lemma no_claim_wet (hc : claims X D s t = ∅) (hr : ¬ Dry X D s) :
    0 < distMult (hubs X D) D ∧ 7*(D^2-s^2) < 12*(s^2-t^2) := by
  obtain ⟨hj,hi,h,_⟩ := G.no_claim hc
  obtain ⟨a,p,b,q,J,ha,hp⟩ := G.wet_jump hr
  have aux {u} (hu : u ∈ active (hubs X D) D) : 0 < distMult (hubs X D) D := by
    obtain ⟨v,hv,k⟩ := active_support hu
    exact mult_nonzero G.pos (active_sub hu) (active_sub hv) k
  rcases G.border_hub J ha hp hi h with ⟨ha,k⟩|⟨hb,k⟩
  · exact ⟨aux ha,k.large (active_sub ha) hj.ge⟩
  exact ⟨aux hb,k.large (active_sub hb) hj.ge⟩

lemma wet_three (hr : ¬Dry X D s) : 3 ≤ (hubs X D).card := by
  have := G.hub_edges
  have := G.isolated_lt G.has_hub
  rcases (claims X D s t).eq_empty_or_nonempty with h|h
  · have := (G.no_claim h).1
    have := (G.no_claim h).2.1
    have := (G.no_claim_wet h hr).1
    omega
  have := G.claim_small h
  have := card_pos.mpr h
  omega

end LocalRay
end

section
lemma Top.extra_clear (T : Top X D s) (hj : 2 ≤ components X D) (he : e^2=1)
    (hx : x ∈ active X D) :
    ∃ u v, Seam (active X D) e u v ∧ ¬hit (active X D) x u v ∧ Spin e u x v := by
  have hk := T.pins_paired.touched_two he x
  obtain ⟨u,v,S,hn⟩ := T.extra_seam he
    (show (touched (active X D) e x).card < 2*components X D by omega)
  have h : ¬hit (active X D) x u v := fun h => hn (mem_touched S h)
  rcases T.held.spin_or he S.left hx S.right
    (fun k => h (.inl k.symm)) S.ne (fun k => h (.inr (.inl k))) with m|m
  · exact ⟨u,v,S,h,m⟩
  refine ⟨v,u,S.swap,?_,m.rot⟩
  unfold hit at *
  tauto

lemma Jump.not_cross_pair (J : Jump C e a p b q) (S : Seam C e u v)
    (ha : Spin e u v a) (hq : Spin e u v q) : False := by
  have hu : u ≠ b := by rintro rfl; exact ha.bc (S.unique J.seam.swap)
  have hv : v ≠ b := by rintro rfl; exact ha.ac (S.swap.unique J.seam.swap)
  have hb := S.swap.toBase.cross J.start.toBase J.edge.sign ha.rot hv hu
  exact (J.other.side S.right hv.symm hq.bc.symm).skew
    (J.frame.held.mid_spin S.left J.start.right S.right J.finish.right hb.rot hq)

lemma Top.jump_diagonal (T : Top X D s) (hj : 2 ≤ components X D)
    (J : Jump (active X D) e a p b q) (B : Base (active X D) x a) (K : Base (active X D) x q) :
    False := by
  obtain ⟨u,v,S,h,H⟩ := T.extra_clear hj J.edge.sign B.left
  have hb := B.no_hit S h
  have hk := K.no_hit S h
  exact J.not_cross_pair S (S.toBase.cross B J.edge.sign H hb.2.2.1.symm hb.2.2.2.symm)
    (S.toBase.cross K J.edge.sign H hk.2.2.1.symm hk.2.2.2.symm)

lemma Jump.not_adjacent_pair (J : Jump C e a p b q)
    (B : Base C x a) (K : Base C x p) : False := by
  obtain rfl := J.start.unique (Base.common_tip J.edge B.flip K.flip)
  exact J.not_bp K
end

section
lemma Top.missed_hubs (G : Top X D s) (ha : A ⊆ spine X D) (H : VertexCoverD (spine X D) D A) :
    (hubs X D \ A).card + distMult A D + components X D = A.card := by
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
  have ht : A ∩ tipsD X D = A \ hubs X D := by
    ext x
    simp only [mem_inter,tipsD,mem_sdiff]
    exact ⟨fun k => ⟨k.1,k.2.2⟩,fun k => ⟨k.1,spine_sub (ha k.1),k.2⟩⟩
  rw [ht] at h
  have h₁ := card_sdiff_add_card_inter A (hubs X D)
  have h₂ := card_sdiff_add_card_inter (hubs X D) A
  rw [inter_comm] at h₂
  omega

lemma HighThird.hub_center (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    ∃ x : Pt, ∀ ⦃u v⦄, u ∈ hubs X D → v ∈ hubs X D → dist u v = D → u = x ∨ v = x := by
  obtain ⟨A,ha,hc,H⟩ := G.three_cover
  have := G.missed_hubs ha H
  rcases (hubs X D \ A).eq_empty_or_nonempty with he|⟨x,hx⟩
  · have hs : hubs X D ⊆ A := sdiff_eq_empty_iff_subset.mp he
    have hh := split_mult hs G.pos
    have hn : distMult (hubs X D) D ≤ 1 := by omega
    rcases (active (hubs X D) D).eq_empty_or_nonempty with h|⟨x,hx⟩
    · refine ⟨0,fun u v hu hv huv => ?_⟩
      exact ((notMem_empty _) (h ▸ mem_pin hu hv huv)).elim
    refine ⟨x,fun u v hu hv huv => ?_⟩
    by_contra! h
    have k : ({u,v,x} : Finset Pt) ⊆ hubs X D :=
      insert_subset hu (insert_subset hv (singleton_subset_iff.mpr (active_sub hx)))
    obtain ⟨y,hy,hxy⟩ := active_support hx
    have h₁ := between_self (hubs X D) G.pos
    have h₂ : (shell (hubs X D) u D).card + (shell (hubs X D) v D).card +
        (shell (hubs X D) x D).card ≤ betweenCount (hubs X D) (hubs X D) D := by
      have h' := sum_le_sum_of_subset_of_nonneg (f:=fun a => (shell (hubs X D) a D).card)
        k (fun _ _ _ => Nat.zero_le _)
      simpa [ne_of_length huv G.pos,h.1,h.2,betweenCount,add_assoc] using h'
    have := card_pos.mpr (show (shell (hubs X D) u D).Nonempty from ⟨v,mem_shell.mpr ⟨hv,huv⟩⟩)
    have := card_pos.mpr (show (shell (hubs X D) v D).Nonempty from
      ⟨u,mem_shell.mpr ⟨hu,(dist_comm _ _).trans huv⟩⟩)
    have := card_pos.mpr (show (shell (hubs X D) x D).Nonempty from
      ⟨y,mem_shell.mpr ⟨active_sub hy,hxy⟩⟩)
    omega
  refine ⟨x,fun u v hu hv huv => ?_⟩
  have hs := card_pos.mpr (show (hubs X D \ A).Nonempty from ⟨x,hx⟩)
  have hm : (hubs X D \ A).card ≤ 1 := by omega
  by_cases h : u ∈ A
  · refine .inr (card_le_one.mp hm _ (mem_sdiff.mpr ⟨hv,?_⟩) _ hx)
    intro hv'
    have := mult_nonzero G.pos h hv' huv
    omega
  exact .inl (card_le_one.mp hm _ (mem_sdiff.mpr ⟨hu,h⟩) _ hx)
end

section
namespace HighThird
variable (G : HighThird X D s t) (hj : 2 ≤ components X D)
include G hj

lemma no_fork (ha : a ∈ active (hubs X D) D) (hb : b ∈ active (hubs X D) D)
    (hn : ¬Base (active X D) a b) (h : ¬SameFan X D a b) : False := by
  obtain ⟨x,H⟩ := G.hub_center hj
  obtain ⟨u,hu,hau⟩ := active_support ha
  obtain ⟨v,hv,hbv⟩ := active_support hb
  have H₁ := G.pin_base (hubs_X (active_sub ha)) (hubs_X (active_sub hu)) hau
  have H₂ := G.pin_base (hubs_X (active_sub hb)) (hubs_X (active_sub hv)) hbv
  rcases H (active_sub ha) (active_sub hu) hau with h₁|h₁ <;>
    rcases H (active_sub hb) (active_sub hv) hbv with h₂|h₂
  · exact h ⟨u,H₁.flip,(h₁.trans h₂.symm) ▸ H₁.flip⟩
  · exact hn ((h₂.trans h₁.symm) ▸ H₂.flip)
  · exact hn ((h₁.trans h₂.symm) ▸ H₁)
  exact h ⟨u,H₁.flip,(h₂.trans h₁.symm) ▸ H₂.flip⟩

lemma open_other (J : Jump (active X D) e a p b q)
    (ha : a ∈ active (hubs X D) D) :
    p ∉ active (hubs X D) D ∧ q ∉ active (hubs X D) D := by
  constructor
  · refine fun hp => G.no_fork hj ha hp (G.pins_paired.no_side J.edge) ?_
    rintro ⟨_,B,K⟩
    exact J.not_adjacent_pair B K
  refine fun hq => G.no_fork hj ha hq J.swap.not_bp ?_
  rintro ⟨_,B,K⟩
  exact G.jump_diagonal hj J B K

lemma open_exclusive (J : Jump (active X D) e a p b q)
    (ha : a ∈ active (hubs X D) D ∨ b ∈ active (hubs X D) D)
    (hb : p ∈ active (hubs X D) D ∨ q ∈ active (hubs X D) D) : False := by
  rcases ha with ha|ha
  · exact hb.elim (G.open_other hj J ha).1 (G.open_other hj J ha).2
  exact hb.elim (G.open_other hj J.swap ha).2 (G.open_other hj J.swap ha).1

end HighThird

lemma Top.other_border (T : Top X D s) (J : Jump (outer X D s) e a p b q)
    (ha : a ∈ active X D) (hp : p ∈ innerEnds X D s) :
    ∃ u v x y, Jump (active X D) e a u b v ∧ Jump (outer X D s) (-e) u x v y ∧
        x ∈ innerEnds X D s := by
  have S := (T.seam_outer ha).mp J.seam
  obtain ⟨u,L⟩ := T.pins_paired.advance S.sign ha
  obtain ⟨v,K⟩ := S.next_jump T.pins_paired L
  have R := (T.seam_outer L.right).mpr K.rev.seam
  obtain ⟨x,M⟩ := T.outer_paired.advance R.sign R.left
  obtain ⟨y,H⟩ := R.next_jump T.outer_paired M
  refine ⟨u,v,x,y,K,H,(mem_union.mp M.right).resolve_left (fun hx => ?_)⟩
  obtain rfl := L.rev.unique (M.restrict pin_outer T.held L.right hx)
  have hh : Step (outer X D s) e a u := by simpa using M.rev
  exact active_ne_inner L.right hp (hh.unique J.edge)
end

section
lemma LocalRay.wet_claim (G : LocalRay X D s t) (hj : 2 ≤ components X D) (hr : ¬Dry X D s) :
    (claims X D s t).Nonempty := by
  by_contra! h
  obtain ⟨_,hi,hb,_⟩ := G.no_claim h
  obtain ⟨a,p,b,q,J,ha,hp⟩ := G.wet_jump hr
  obtain ⟨u,v,x,y,K,L,hx⟩ := G.other_border J ha hp
  exact G.open_exclusive hj K ((G.border_hub J ha hp hi hb).imp And.left And.left)
    ((G.border_hub L K.edge.right hx hi hb).imp And.left And.left)

theorem HighThird.wet_single_claim (G : HighThird X D s t)
    (hr : ¬Dry X D s) (hj : 2 ≤ components X D) : (claims X D s t).card = 1 := by
  have L := G.wet_ray hr hj
  exact Nat.le_antisymm (L.two_claim hj) (card_pos.mpr (L.wet_claim hj hr))

theorem HighThird.wet_hub_count (G : HighThird X D s t)
    (hr : ¬Dry X D s) (hj : 2 ≤ components X D) :
    distMult (hubs X D) D = 2 ∧ (hubs X D).card + isolatedD X D = 4 := by
  have k := (G.wet_ray hr hj).claim_small ((G.wet_ray hr hj).wet_claim hj hr)
  have := G.wet_single_claim hr hj
  have := G.six_edges
  have := G.hub_edges
  omega
end

section
lemma Top.cover_price (G : Top X D s) (ha : A ⊆ spine X D) (H : VertexCoverD (spine X D) D A) :
    (hubs X D).card + components X D + isolatedD X D + distMult A D ≤ 2*A.card := by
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

lemma Top.max_cover (G : Top X D s) (hs : 6 ≤ (hubs X D).card + components X D + isolatedD X D)
    (hc : A.card ≤ 3) (H : VertexCoverD (spine X D) D A) : distMult A D = 0 := by
  have K : VertexCoverD (spine X D) D (A ∩ spine X D) := by
    intro x y hx hy h
    exact (H hx hy h).imp (fun h => mem_inter.mpr ⟨h,hx⟩) (fun h => mem_inter.mpr ⟨h,hy⟩)
  have hh := G.cover_price inter_subset_right K
  have he := eq_of_subset_of_card_le (show A ∩ spine X D ⊆ A from inter_subset_left) (by omega)
  rw [he] at hh
  omega

lemma Top.room_six (G : Top X D s) (hs : 6 ≤ (hubs X D).card + components X D + isolatedD X D)
    (B : Base (active X D) a b) (he : e^2=1) (y : Pt) :
    ∃ x ∈ active X D, Spin e a x b ∧ x ≠ y := by
  let A : Finset Pt := {a,b,y}
  have hab := G.base_pin B
  by_contra! h
  have H : VertexCoverD (spine X D) D A := by
    intro p q hp hq hpq
    by_contra! hn
    simp only [A,mem_insert,mem_singleton,not_or] at hn
    have L := (G.lens (active_sub B.left) (active_sub B.right) hab).cut he
      (spine_X hp) (spine_X hq) hn.1.1 hn.1.2.1 hn.2.1 hn.2.2.1 hpq.ge
    rcases L with k|k
    · exact hn.2.2.2 (h q (spine_sub hq) (by rw [Spin,turn_swap,mul_neg,neg_pos];exact k.2))
    exact hn.1.2.2 (h p (spine_sub hp) (by rw [Spin,turn_swap,mul_neg,neg_pos];exact k.1))
  exact (Nat.ne_of_gt (mult_nonzero G.pos (show a ∈ A by simp [A]) (show b ∈ A by simp [A]) hab))
    (G.max_cover hs card_le_three H)
end

section
lemma HighThird.center_two (G : HighThird X D s t) (hj : 2 ≤ components X D)
    (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ rest X D)
    (hza : dist z a = s) (hzb : dist z b = s) : dist a b < t := by
  by_contra! h
  have ht := G.pins_paired.touched_two (by norm_num : (1:ℝ)^2=1) a
  obtain ⟨p,q,S,hn⟩ := G.extra_seam (by norm_num : (1:ℝ)^2=1)
    (show (touched (active X D) 1 a).card < 2*components X D by omega)
  have hk := G.not_hit S ha (fun h => hn (mem_touched S h))
  have hp := active_sub S.left
  have hq := active_sub S.right
  rcases G.cover (rest_sub hz) ha (rest_sub hb) hza hzb h hp hq (G.base_pin S.toBase) with
    k|k|k|k|k|k <;> linarith only [k,G.rest_limit hz hp,G.rest_limit hz hq,G.rest_limit hb hp,
      G.rest_limit hb hq,hk.1,hk.2,G.gap]

namespace HighField
variable (G : HighField X D s t)
include G

lemma fan_two (hj : 2 ≤ components X D)
    (ht : 6 ≤ (hubs X D).card + components X D + isolatedD X D)
    (hz : z ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = s) (hzb : dist z b = s)
    (h : t ≤ dist a b) (P : Base (active X D) u a) (Q : Base (active X D) u b) : False := by
  let A := shell (spine X D) a D
  let B := shell (spine X D) b D
  have hn := dist_pos.mp (G.tpos.trans_le h)
  have hu := G.hubs_spine (hub_of (active_sub P.left) ha hb hn (G.base_pin P) (G.base_pin Q))
  have h₀ : 0 < (A ∩ B).card := card_pos.mpr ⟨u,mem_inter.mpr
    ⟨mem_shell.mpr ⟨hu,G.base_pin P.flip⟩,mem_shell.mpr ⟨hu,G.base_pin Q.flip⟩⟩⟩
  have hs : A ∪ B ⊆ spine X D := union_subset shell_sub shell_sub
  have H : VertexCoverD (spine X D) D (A ∪ B) := by
    intro x y hx hy hxy
    simp only [A,B,mem_union,mem_shell,hx,hy,true_and]
    have := G.two_centers_cover hz ha hb hza hzb h (spine_X hx) (spine_X hy) hxy
    tauto
  have h₁ : A.card = _ := G.spine_degree P.right
  have h₂ : B.card = _ := G.spine_degree Q.right
  have h₃ := card_union_add_card_inter A B
  have h₄ := G.cover_price hs H
  have h₅ := G.missed_hubs hs H
  have va : a ∈ hubs X D := by by_contra k;rw [if_neg k] at h₁;split at h₂ <;> omega
  have vb : b ∈ hubs X D := by by_contra k;rw [if_neg k] at h₂;split at h₁ <;> omega
  have hk := (G.shared ha hb (active_sub P.left) (G.base_pin P) (G.base_pin Q)).trans_lt
    (G.lt.trans G.gap)
  have hh : a ∉ A ∪ B ∧ b ∉ A ∪ B := by
    simp [A,B,mem_shell,dist_comm b a,G.pos.ne,hk.ne]
  have h₆ : 1 < (hubs X D \ (A ∪ B)).card :=
    one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨va,hh.1⟩,b,mem_sdiff.mpr ⟨vb,hh.2⟩,hn⟩
  rw [if_pos va] at h₁
  rw [if_pos vb] at h₂
  omega

lemma sparse_six (hj : 2 ≤ components X D) (ht : 6 ≤ (hubs X D).card + components X D + isolatedD X D) : SparseSupport X D s t := by
  intro z a b hz ha hb hza hzb
  by_contra! h
  have va : a ∈ active X D := Classical.byContradiction fun hn =>
    (G.center_two hj hz hb (mem_rest.mpr ⟨ha,hn⟩) hzb hza).not_ge (h.trans_eq (dist_comm _ _))
  have vb : b ∈ active X D := Classical.byContradiction fun hn =>
    (G.center_two hj hz ha (mem_rest.mpr ⟨hb,hn⟩) hza hzb).not_ge h
  obtain ⟨_,S⟩ := G.join_s hz va vb (dist_pos.mp (G.tpos.trans_le h)) hza hzb
  rcases S.fan_or_step with ⟨_,P,Q⟩|L
  · exact G.fan_two hj ht hz ha hb hza hzb h P Q
  rcases G.pins_paired.shared L with ⟨_,P,Q⟩|⟨u,v,J⟩
  · exact G.fan_two hj ht hz ha hb hza hzb h P.toBase.flip Q.toBase.flip
  let A := insert a (insert b (shell (spine X D) a D ∪ shell (spine X D) b D))
  have hs : A.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (G.spine_two ha) (G.spine_two hb))))))
  have h₁ : ¬ spine X D ⊆ A := fun k => by
    have := (card_le_card k).trans hs
    have := G.isolated_lt G.has_hub
    have := G.spine_size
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
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma local_zc : dist z c = t := by
  obtain ⟨x,hx,hvx,hzx⟩ := F.M.exists_t
  rcases G.no_extra F.R hx hvx with rfl|rfl
  · exact (G.lt.ne (hzx.symm.trans F.L.zb)).elim
  exact hzx

lemma local_uc : dist u c = s :=
  F.L.local_forward G F.M F.ne F.R.xc F.R.ac (F.local_zc G)

lemma local_edge : FanEdge X D s a u v b :=
  ⟨F.xu,F.xa,F.xc,F.L.xc,F.ua,F.uc,F.L.ac,F.swap.local_uc G,F.ne.symm,F.L.ne.symm⟩

lemma local_chords : dist a c = dist a b := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  have hn : b ≠ c := fun h => G.lt.ne ((F.local_zc G).symm.trans (h ▸ F.L.zc))
  have h := equal_cross_axis hbc (G.rest_limit F.L.hz F.R.xz)
    G.tpos G.lt hn ((dist_comm _ _).trans F.L.zc) ((dist_comm _ _).trans F.R.zc)
    ((dist_comm _ _).trans (F.swap.local_zc G)) ((dist_comm _ _).trans (F.local_zc G))
    (F.L.zb.trans F.R.zb.symm)
  rw [dist_comm a c,dist_comm a b,h]

lemma local_equation : D^2*deficit (fanAngle (active X D) a) (fanAngle (active X D) u) = D^2-s^2 := by
  have h := (F.local_edge G).length G.toTop
  rw [F.angle,F.L.ends.angle,deficit]
  linarith only [h]

lemma local_angles : fanAngle (active X D) u = fanAngle (active X D) v :=
  F.L.ends.angle_eq F.R.ends (F.local_chords G).symm

lemma local_span (hr : 0 ≤ r) (hr' : r ≤ π) (hh : s < D*cos r) :
    fanAngle (active X D) a + 2*fanAngle (active X D) u + 2*(components X D:ℝ)*r ≤ π := by
  have h₀ : ({a,u,v} : Finset Pt) ⊆ hubs X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.vu,F.L.hub,F.R.hub⟩
  have h := sum_le_sum_of_subset_of_nonneg h₀ (f:=widthD X D)
    (fun a _ _ => widthD_nonneg a G.pos)
  rw [sum_insert (by simp [F.U.ne,F.V.ne]),sum_insert (by simp [F.ne]),sum_singleton] at h
  have hk := h.trans (le_sub_iff_add_le.mpr (G.span_floor hr hr' hh))
  unfold widthD at hk
  rw [← F.local_angles G] at hk
  apply le_of_mul_le_mul_left _ G.pos
  linarith only [hk]

end FullClaim

lemma deficit_peak {α β : ℝ} : deficit β α ≤ sin (β/2+α)^2 := by
  have h := cos_two_mul' (β/2)
  rw [show 2*(β/2) = β by ring] at h
  rw [deficit_sin]
  linarith only [h,sin_sq_add_cos_sq (β/2),sq_nonneg (sin (β/2+α)-2*sin (β/2))]

lemma FullClaim.major (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
    (hj : 2 ≤ components X D) : 3*D^2 ≤ 4*s^2 := by
  by_contra! h
  have hd := G.pos
  have h₀ : s < D*cos (π/6) := by
    rw [cos_pi_div_six]
    apply (sq_lt_sq₀ G.positive.le (by positivity)).mp
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h]
  have hh := F.local_span G (by positivity) (by linarith only [pi_pos]) h₀
  have h₁ : fanAngle (active X D) a/2 + fanAngle (active X D) u ≤ π/6 := by
    have hj' : (2:ℝ) ≤ components X D := by exact_mod_cast hj
    linarith only [hh,mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have h₂ := sin_le_sin_of_le_of_le_pi_div_two (by
    linarith only [pi_pos,F.toFanEnds.angles.1,F.L.ends.angles.1]) (by linarith only [pi_pos]) h₁
  rw [sin_pi_div_six] at h₂
  have h₃ : 0 ≤ sin (fanAngle (active X D) a/2 + fanAngle (active X D) u) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith only [F.toFanEnds.angles.1,F.L.ends.angles.1])
      (by linarith only [h₁,pi_pos])
  have hk := deficit_peak.trans ((sq_le_sq₀ h₃ (by norm_num)).mpr h₂)
  linarith only [h,F.local_equation G,mul_le_mul_of_nonneg_left hk (sq_nonneg D)]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace Top
variable (T : Top X D s)
include T

lemma six_triangle (hj : components X D = 2) (hs : (hubs X D).card + isolatedD X D = 4) (hi : isolatedD X D ≤ 1) (ha : a ∈ active X D) (hb : b ∈ active X D) (hc : c ∈ active X D)
    (hab : dist a b = D) (hac : s ≤ dist a c) (hbc : s ≤ dist b c) :
    False := by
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
  have h₀ := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))))
  have h₁ := T.spine_size
  rw [T.spine_degree ha,T.spine_degree hb,T.spine_degree hc] at h₀
  have H : a ∈ hubs X D ∧ b ∈ hubs X D ∧ c ∈ hubs X D ∧ isolatedD X D = 1 := by
    split at h₀ <;> split at h₀ <;> split at h₀ <;> simp_all only [true_and] <;> omega
  have hh : isolatedD X D = 0 := by
    apply empty_mult T.pos
    intro u hu v hv huv
    have h : u ∈ spine X D := T.leaf_neighbor hv (active_sub (tipsD_sub hu)) ((dist_comm _ _).trans huv)
    have k {p : Pt} (hp : p ∈ hubs X D) (hpu : dist p u = D) : False :=
      (mem_sdiff.mp hv).2 ((tipsD_unique hu (hubs_X hp) (active_sub (tipsD_sub hv))
        ((dist_comm _ _).trans hpu) huv) ▸ hp)
    have h' := sub h
    simp only [S,mem_insert,mem_union,mem_shell,h,true_and] at h'
    rcases h' with rfl|(ha'|hb')|hc'
    · exact (mem_sdiff.mp hu).2 H.2.2.1
    · exact k H.1 ha'
    · exact k H.2.1 hb'
    exact k H.2.2.1 hc'
  omega

end Top

lemma Third.six_mixed (G : Third X D s t) (hj : components X D = 2)
    (hs : (hubs X D).card + isolatedD X D = 4) (hi : isolatedD X D ≤ 1)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = s) : dist b c ≤ t := by
  apply G.cap_t hb hc
  by_contra! hbc
  by_cases hv : c ∈ active X D
  · exact G.six_triangle hj hs hi (mem_pin ha hb hab) (mem_pin' ha hb hab) hv hab hac.ge hbc
  have h' := mem_rest.mpr ⟨hc,hv⟩
  exact G.no_both h' ha hb hab ((dist_comm _ _).trans hac)
    ((G.rest_limit h' hb).antisymm (hbc.trans_eq (dist_comm _ _)))
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real

section
lemma FanEnds.pair_deficit (F : FanEnds X D s a b c) (K : FanEnds X D s b a d) :
    D^2-s^2 ≤ D^2*deficit (fanAngle (active X D) a) (fanAngle (active X D) b) := by
  have L : FanEdge X D (dist c d) a b c d :=
    ⟨F.xu,F.xa,F.xc,K.xc,F.ua,F.uc,K.uc,rfl,F.ne.symm,K.ne.symm⟩
  have h : dist c d^2 = D^2*(3 - 2*cos (fanAngle (active X D) a) -
      2*cos (fanAngle (active X D) b) +
      2*cos (fanAngle (active X D) a+fanAngle (active X D) b)) := by
    rw [F.angle,K.angle]
    exact L.length F.toTop
  unfold deficit
  linarith only [h,sq_cap (F.diagonal K)]

lemma Top.three_span (G : Top X D s) (F : FanEnds X D s a u v)
    (hu : u ∈ hubs X D) (hv : v ∈ hubs X D) (hr : 0 ≤ r) (hr' : r ≤ π) (hh : s < D*cos r) :
    fanAngle (active X D) a + fanAngle (active X D) u + fanAngle (active X D) v +
      2*(components X D:ℝ)*r ≤ π := by
  have h₀ : ({a,u,v} : Finset Pt) ⊆ hubs X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨F.vu,hu,hv⟩
  have h := sum_le_sum_of_subset_of_nonneg h₀ (f:=widthD X D)
    (fun a _ _ => widthD_nonneg a G.pos)
  rw [sum_insert (by simp [F.U.ne,F.V.ne]),sum_insert (by simp [F.ne]),sum_singleton] at h
  have hk := h.trans (le_sub_iff_add_le.mpr (G.span_floor hr hr' hh))
  unfold widthD at hk
  apply le_of_mul_le_mul_left _ G.pos
  linarith only [hk]

lemma Top.major_of_three (G : Top X D s) (F : FanEnds X D s a u v)
    (hu : u ∈ hubs X D) (hv : v ∈ hubs X D) (hj : 2 ≤ components X D)
    (hα : fanAngle (active X D) u ≤ fanAngle (active X D) v) : 3*D^2 ≤ 4*s^2 := by
  obtain ⟨b,K⟩ := G.another_end hu (G.hub_visible F.vu ((dist_comm _ _).trans F.ua))
  by_contra! h
  have hd := G.pos
  have h₀ : s < D*cos (π/6) := by
    rw [cos_pi_div_six]
    apply (sq_lt_sq₀ G.positive.le (by positivity)).mp
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h]
  have hh := G.three_span F hu hv (by positivity) (by linarith only [pi_pos]) h₀
  have h₁ : fanAngle (active X D) a/2 + fanAngle (active X D) u ≤ π/6 := by
    have hj' : (2:ℝ) ≤ components X D := by exact_mod_cast hj
    linarith only [hh,hα,mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have h₂ := sin_le_sin_of_le_of_le_pi_div_two (by
    linarith only [pi_pos,F.angles.1,K.angles.1]) (by linarith only [pi_pos]) h₁
  rw [sin_pi_div_six] at h₂
  have h₃ : 0 ≤ sin (fanAngle (active X D) a/2 + fanAngle (active X D) u) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (by linarith only [h₁,pi_pos])
  have hk := deficit_peak.trans ((sq_le_sq₀ h₃ (by norm_num)).mpr h₂)
  linarith only [h,F.pair_deficit K,mul_le_mul_of_nonneg_left hk (sq_nonneg D)]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace HighThird
variable (G : HighThird X D s t) (hj : 2 ≤ components X D)
  (hs : 6 ≤ (hubs X D).card + components X D + isolatedD X D)
include G hj hs

lemma hub_total_two : distMult (hubs X D) D = 2 := by
  have := G.few_components
  have := G.hub_edges
  have := G.six_edges
  omega

lemma three_hubs : ∃ a u v, FanEnds X D s a u v ∧ u ∈ hubs X D ∧ v ∈ hubs X D := by
  obtain ⟨a,H⟩ := G.hub_center hj
  have k := G.hub_total_two hj hs
  have ha : a ∈ hubs X D := by
    by_contra hn
    have h₀ : distMult (hubs X D) D = 0 := by
      apply empty_mult G.pos
      intro u hu v hv huv
      exact (H hu hv huv).elim (fun h => hn (h ▸ hu)) (fun h => hn (h ▸ hv))
    omega
  have H' : VertexCoverD (hubs X D) D {a} := fun _ _ hu hv huv => by
    simp only [mem_singleton];exact H hu hv huv
  have h := H'.edge_count G.pos (singleton_subset_iff.mpr ha)
  rw [betweenCount,sum_singleton] at h
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < (shell (hubs X D) a D).card by omega)
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hv,hav⟩ := mem_shell.mp hv
  exact ⟨a,u,v,G.fan_hubs hu hv (hubs_X ha) hau hav hn,hu,hv⟩

lemma six_major : 3*D^2 ≤ 4*s^2 := by
  obtain ⟨a,u,v,F,hu,hv⟩ := G.three_hubs hj hs
  rcases le_total (fanAngle (active X D) u) (fanAngle (active X D) v) with h|h
  · exact G.major_of_three F hu hv hj h
  exact G.major_of_three F.rev hv hu hj h

lemma six_field : HighField X D s t := by
  have h := G.six_major hj hs
  have hj' := G.few_components
  have hk := G.six_edges
  have hi := G.isolated_lt G.has_hub
  have hd := G.pos
  have hh : 0.866*D ≤ s := (sq_le_sq₀ (by positivity) G.positive.le).mp
    (by linarith only [h,sq_nonneg D])
  have hw : D^2 ≤ 2*t^2 := by
    have h₁ : 0.732*D ≤ t := by linarith only [hh,G.height]
    linarith only [(sq_le_sq₀ (by positivity) G.tpos.le).mpr h₁,sq_nonneg D]
  exact ⟨⟨G,h,hw,fun _ _ _ => G.six_mixed (by omega) (by omega) (by omega)⟩,
    fun _ _ _ => G.room_six hs⟩

lemma six_weak (M : Minimal X l) : WeakField X D s t l :=
  ⟨⟨G.six_field hj hs,M⟩,G.weak_min M,(G.six_field hj hs).sparse_six hj hs⟩

end HighThird
end

section
structure WeakSharp (X : Finset Pt) (D s t l : ℝ) : Prop extends WeakField X D s t l where
  scale : D^2 < 2*t^2-t*l

namespace WeakSharp
variable (L : WeakSharp X D s t l)
include L

lemma scale_at {w : ℝ} (hr : t ≤ r) (hw : t ≤ w) : D^2 < r^2+w^2-r*l := by
  have h₁ := (sq_le_sq₀ L.tpos.le (L.tpos.le.trans hw)).mpr hw
  linarith only [L.scale,h₁,mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ r+t-l by linarith only [L.lengths,L.tpos,hr])]

lemma dot {w : ℝ} (hr : t ≤ r) (hw : t ≤ w)
    (hp : p ∈ X) (ha : a ∈ X) (hxy : dist x y = l) (hxp : dist x p = r)
    (hyp : dist y p ≤ r) (hxa : dist x a ≤ w) (hya : dist y a = w) :
    0 < turn x y p * turn x y a :=
  contact_dot L.M.pos (L.lengths.trans_le hr) (L.lengths.le.trans hw)
    (L.scale_at hr hw) (by linarith only [L.scale_at hw hr]) hxy hxp hyp hxa hya
    (L.bound _ hp _ ha)

lemma available (hx : x ∈ rest X D) (hy : y ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hn : a ≠ b) (hya : dist y a = t) (hyb : dist y b = t) :
    dist x a ≤ t ∨ dist x b ≤ t := by
  by_contra! hh
  exact L.no_shared hx hy ha hb hn hya hyb
    (L.next (rest_sub hx) ha (L.rest_limit hx ha) hh.1)
    (L.next (rest_sub hx) hb (L.rest_limit hx hb) hh.2)

lemma dot_both (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hp : p ∈ X)
    (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b)
    (hxp : t ≤ dist x p) (_hx' : InDisks X (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hya : dist y a = t) (hyb : dist y b = t)
    (hxy : dist x y = l) :
    0 < turn x y p * turn x y a := by
  by_cases h : dist x a ≤ t
  · exact L.dot hxp le_rfl hp ha hxy rfl hyp h hya
  have hxa := L.next (rest_sub hx) ha (L.rest_limit hx ha) (lt_of_not_ge h)
  have hxb := (L.available hx hy ha hb hn hya hyb).resolve_left h
  have hyx := (dist_comm _ _).trans hxy
  have h₁ := L.dot le_rfl hxp hb hp hyx hyb hxb hyp rfl
  have h₂ := L.dot le_rfl L.lt.le hb ha hyx hyb hxb (hya.trans_le L.lt.le) hxa
  rw [turn_rev y x b,turn_rev y x p,neg_mul_neg] at h₁
  rw [turn_rev y x b,turn_rev y x a,neg_mul_neg] at h₂
  obtain ⟨e,he,hb'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
  exact signed_product he (transfer_sign he hb' h₁) (transfer_sign he hb' h₂)

omit L in
lemma point_contact (hy : y ∈ boundaryPts X X D s t) :
    (∃ a ∈ X, dist y a = s) ∨
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ dist y a = t ∧ dist y b = t := by
  rcases mem_union.mp hy with h|h
  · exact Or.inl (mem_active.mp (mem_rim.mp h).2).2
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (mem_heavy.mp h).2
  exact Or.inr ⟨a,shell_sub ha,b,shell_sub hb,hne,(mem_shell.mp ha).2,(mem_shell.mp hb).2⟩

lemma support_side (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X X D s t) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hxy : dist x y = l) : turn x y p ≠ 0 := by
  rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact left_ne_zero_of_mul
      (L.dot hxp L.lt.le hp ha hxy rfl hyp (L.rest_limit hx ha) e).ne'
  exact left_ne_zero_of_mul
    (L.dot_both hx (boundary_sub hy) hp ha hb hn hxp hx' hyp hya hyb hxy).ne'

lemma far_contact {w : ℝ} (he : e^2 = 1) (hp : p ∈ X) (ha : a ∈ X)
    (hr : t ≤ dist x p) (hw : t ≤ w) (hya : dist y a = w)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < turn x y p*turn x y a) (h₁ : 0 < e*turn x y p)
    (h₂ : 0 < e*turn x z y) : w < dist z a := by
  have hh := ray_weight_pos L.M.pos (L.lengths.trans_le hw) rfl (L.bound _ hp _ ha)
    (show w-l ≤ dist x a by linarith only [hya,dist_triangle y x a,hxy,dist_comm y x])
    (by linarith only [L.scale_at hw hr])
  exact hya.symm.trans_lt (ray_farther L.M.pos he hxy hxz hyp hzp hh h₂ (transfer_sign he h₁ h))

lemma extreme (he : e^2 = 1) (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X X D s t)
    (hz : z ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h₁ : 0 < e*turn x y p) (h₂ : 0 < e*turn x z y) : False := by
  rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact (L.rest_limit hz ha).not_gt
      (L.far_contact he hp ha hxp L.lt.le e hxy hxz hyp hzp
        (L.dot hxp L.lt.le hp ha hxy rfl hyp (L.rest_limit hx ha) e) h₁ h₂)
  have hu := boundary_sub hy
  have h₃ := L.far_contact he hp ha hxp le_rfl hya hxy hxz hyp hzp
    (L.dot_both hx hu hp ha hb hn hxp hx' hyp hya hyb hxy) h₁ h₂
  have h₄ := L.far_contact he hp hb hxp le_rfl hyb hxy hxz hyp hzp
    (L.dot_both hx hu hp hb ha hn.symm hxp hx' hyp hyb hya hxy) h₁ h₂
  exact (L.available hz hu ha hb hn hya hyb).elim h₃.not_ge h₄.not_ge

lemma single_side (he : e^2 = 1) (hx : x ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hy : y ∈ shell (boundaryPts X X D s t) x l)
    (hz : z ∈ shell (boundaryPts X X D s t) x l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < e*turn x y p) (k : 0 < e*turn x z p) : y = z := by
  by_contra hn
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have hh := same_side_ne L.M.pos hxy hxz (signed_product he h k) hn
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hh).lt_or_gt with hu|hu
  · exact L.extreme he hx hy (boundary_sub hz) hp hxp hx' hxy hxz hyp hzp h
      (by rwa [turn_swap,mul_neg,neg_pos])
  exact L.extreme he hx hz (boundary_sub hy) hp hxp hx' hxz hxy hzp hyp k hu

lemma first_two {W : Finset Pt} (hx : x ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hs : W ⊆ shell (boundaryPts X X D s t) x l)
    (hd : ∀ y ∈ W, dist y p ≤ dist x p) : W.card ≤ 2 := by
  apply two_signed (fun y e => 0 < e*turn x y p)
  · intro y hy
    obtain ⟨hy',hxy⟩ := mem_shell.mp (hs hy)
    exact dir_of_ne (L.support_side hx hy' hp hxp hx' (hd _ hy) hxy)
  intro y hy z hz e he h k
  exact L.single_side he hx hp hxp hx' (hs hy) (hs hz) (hd _ hy) (hd _ hz) h k

lemma rim_two (hx : x ∈ rim X D s) :
    (shell (boundaryPts X X D s t) x l).card ≤ 2 := by
  obtain ⟨p,hp,hxp⟩ := (mem_active.mp (mem_rim.mp hx).2).2
  exact L.first_two (rim_sub hx) hp (L.lt.le.trans_eq hxp.symm)
    (by rw [hxp];exact fun _ ha => L.rest_limit (rim_sub hx) ha) (Subset.refl _)
    (fun _ hy => (L.rest_limit (boundary_sub (shell_sub hy))
      hp).trans_eq hxp.symm)

lemma side_contacts (hx : x ∈ unused X D s) (hy : y ∈ boundaryPts X X D s t)
    (hp : p ∈ X) (hq : q ∈ X) (hxp : dist x p = t) (hxq : dist x q = t)
    (hyp : dist y p ≤ t) (hxy : dist x y = l) : 0 < turn x y p * turn x y q := by
  have hq' := L.unused_le hx hq
  by_cases h : dist y q ≤ t
  · obtain ⟨a,ha,hya⟩ : ∃ a ∈ X, t ≤ dist y a := by
      rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,_,_,e,_⟩
      · exact ⟨a,ha,L.lt.le.trans_eq e.symm⟩
      exact ⟨a,ha,e.ge⟩
    have hh := (L.unused_le hx ha).trans hya
    have h₁ := L.dot le_rfl hya hp ha hxy hxp hyp hh rfl
    have h₂ := L.dot le_rfl hya hq ha hxy hxq h hh rfl
    obtain ⟨e,he,h'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
    exact signed_product he h' (transfer_sign he (transfer_sign he h' h₁) (by rw [mul_comm]; exact h₂))
  have he := L.next (rest_sub (boundary_sub hy)) hq
    (L.rest_limit (boundary_sub hy) hq) (lt_of_not_ge h)
  exact L.dot le_rfl L.lt.le hp hq hxy hxp hyp (hq'.trans L.lt.le) he

lemma nearest_one (hx : x ∈ unused X D s) (hp : p ∈ X) (hq : q ∈ X)
    (hn : p ≠ q) (hxp : dist x p = t) (hxq : dist x q = t) :
    ((shell (boundaryPts X X D s t) x l).filter (fun y => dist y p ≤ dist y q)).card ≤ 1 := by
  have ht : turn x p q ≠ 0 := by
    intro h
    have hh := coords x p q
    have he := along_eq x p q
    rw [hxp,hxq,h] at hh
    rw [hxp,hxq] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along x p q^2 = (t^2)^2 by
      linarith only [hh]) with h|h
    · linarith only [he,h,sq_pos_of_pos (dist_pos.mpr hn)]
    linarith only [he,h,L.scale,sq_cap (L.bound _ hp _ hq),
      mul_pos L.tpos L.M.pos,sq_nonneg t]
  obtain ⟨e,he,ht⟩ := dir_of_ne ht
  have get {y : Pt} (hy : y ∈ shell (boundaryPts X X D s t) x l) (h : dist y p ≤ dist y q) :
      dist y p ≤ dist x p ∧ 0 < e*turn x y p := by
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    have hh := L.available (boundary_sub hy) (unused_sub hx) hp hq hn hxp hxq
    have h' : dist y p ≤ t := hh.elim id (fun h' => h.trans h')
    exact ⟨h'.trans_eq hxp.symm,closer_signed L.tpos hxp hxq hn he ht
      (L.side_contacts hx hy hp hq hxp hxq h' hxy) h⟩
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact L.single_side he (unused_sub hx) hp hxp.ge (by rw [hxp];exact fun _ ha => L.unused_le hx ha)
    hy hz (get hy hy').1 (get hz hz').1 (get hy hy').2 (get hz hz').2

lemma boundary_two (hx : x ∈ boundaryPts X X D s t) :
    (shell (boundaryPts X X D s t) x l).card ≤ 2 := by
  rcases mem_union.mp hx with hx|hx
  · exact L.rim_two hx
  obtain ⟨hu,h⟩ := mem_heavy.mp hx
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp h
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hxq⟩ := mem_shell.mp hq
  let W := shell (boundaryPts X X D s t) x l
  have hh : W ⊆ (W.filter fun y => dist y p ≤ dist y q) ∪ (W.filter fun y => dist y q ≤ dist y p) :=
    fun y hy => mem_union.mpr ((le_total (dist y p) (dist y q)).imp
      (fun h => mem_filter.mpr ⟨hy,h⟩) (fun h => mem_filter.mpr ⟨hy,h⟩))
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    (L.nearest_one hu hp hq hn hxp hxq) (L.nearest_one hu hq hp hn.symm hxq hxp)))

lemma boundary_edges : distMult (boundaryPts X X D s t) l ≤ (boundaryPts X X D s t).card := by
  have := cap_mult L.M.pos (fun _ hx => L.boundary_two hx)
  omega

lemma single_four (hx : x ∈ oneT X X D s t) : (shell (boundaryPts X X D s t) x l).card ≤ 4 := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (shell X x t).card by omega)
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  let W := shell (boundaryPts X X D s t) x l
  have h₁ : (W.filter (fun y => dist y p ≤ t)).card ≤ 2 :=
    L.first_two (unused_sub hx) hp hxp.ge (by rw [hxp];exact fun _ ha => L.unused_le hx ha)
      (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2.trans_eq hxp.symm)
  have h₂ : (W.filter (fun y => ¬ dist y p ≤ t)).card ≤ 2 := by
    apply circles_bound (ne_of_length hxp L.tpos) (r:=l) (s:=s)
    · exact fun _ hy => (mem_shell.mp (mem_filter.mp hy).1).2
    intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    have hr := boundary_sub (shell_sub hy)
    exact (dist_comm _ _).trans (L.next (rest_sub hr) hp
      (L.rest_limit hr hp) (lt_of_not_ge hh))
  have := card_filter_add_card_filter_not (s:=W) (fun y => dist y p ≤ t)
  change W.card ≤ 4
  omega

lemma short_with_loss :
    distMult (rest X D) l + (boundaryPts X X D s t).card ≤ distMult (boundaryPts X X D s t) l +
      (rest X D).card + 3*(oneT X X D s t).card +
      (oneT X X D s t).card.choose 2 + 5*(zeroT X X D s t).card := by
  have h := erase_short L.M
    (zero_sub.trans unused_sub : zeroT X X D s t ⊆ rest X D) rest_sub
  have hh := split_mult (first_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)) L.M.pos
  rw [remainder_eq] at hh
  have := bound_between (fun _ hx => L.single_four hx)
  have := mult_all (W:=oneT X X D s t) l
  have := boundary_size (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)
  omega

lemma no_loss (hz : (zeroT X X D s t).card = 0) (ho : (oneT X X D s t).card = 0) :
    distMult (rest X D) l ≤ (rest X D).card := by
  have h := L.short_with_loss
  rw [hz,ho,show Nat.choose 0 2 = 0 by decide] at h
  have := L.boundary_edges
  omega

end WeakSharp
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : HighField X D s t)
  (hj : 2 ≤ components X D) (hs : s ≤ 0.875*D)
include F G hj hs

lemma angle_six : widthD X D u < 0.43*D := by
  have h₀ : (0.875:ℝ) < cos 0.505 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.505) (by norm_num)]
  have h := F.local_span G.local_ray (by norm_num : (0:ℝ) ≤ 0.505)
    (by linarith only [pi_gt_three]) (by linarith only [hs,mul_lt_mul_of_pos_left h₀ G.pos])
  have hj' : (2:ℝ) ≤ components X D := by exact_mod_cast hj
  have hua := F.L.ends.angles
  have hh : fanAngle (active X D) a + 2*fanAngle (active X D) u ≤ 1.122 := by
    linarith only [h,hj',pi_lt_d20]
  have hl : 0.234375 ≤ deficit (fanAngle (active X D) a) (fanAngle (active X D) u) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.pos)
    linarith only [F.local_equation G.local_ray,(sq_le_sq₀ G.positive.le
      (G.positive.le.trans hs)).mpr hs]
  have hk := hl.trans (deficit_upper F.toFanEnds.angles.1.le hua.1.le
    (by linarith only [hua.2,pi_pos]))
  have hu : fanAngle (active X D) u < 0.43 := by
    by_contra! hn
    linarith only [hk,mul_le_mul_of_nonneg_right hh hua.1.le,
      sq_nonneg (fanAngle (active X D) u-0.43),hn]
  unfold widthD
  linarith only [mul_lt_mul_of_pos_left hu G.pos]

lemma six_ratio : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  by_contra! h
  have hh := G.profile_width (F.left_profile G) h
  unfold broadWidth at hh
  linarith only [F.angle_six G hj hs,hh,G.slant,G.pos]

lemma small_length : dist u z < 0.138*D := by
  obtain ⟨p,hp,_,h₁,h₂,_⟩ := F.L.height_param
  have hd := G.pos
  have hd' := dist_nonneg (x:=u) (y:=z)
  have hc := (sq_lt_sq₀ dist_nonneg (show 0 ≤ 0.43*D by positivity)).mpr
    (F.L.ends.chord.trans_lt (F.angle_six G hj hs))
  have hp' : 1.953*D ≤ 2*p := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [h₁,hc,sq_nonneg D]
  have hu : dist u z < 0.157*D := by linarith only [F.L.thin.fraction,G.lower,G.pos]
  by_contra! hn
  linarith only [h₂,G.major,mul_le_mul_of_nonneg_right hp' hd',
    mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_right hn hd.le,sq_pos_of_pos hd]

end FullClaim

lemma WeakField.claim_scale (G : WeakField X D s t l) (hj : 2 ≤ components X D)
    (hc : (claims X D s t).Nonempty) : D^2 < 2*t^2-t*l := by
  by_cases hs : 0.875*D < s
  · exact G.scale_above (by linarith only [hs,G.height])
  obtain ⟨a,ha⟩ := hc
  obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
  have hl := (G.M.le F.L.xa F.L.xz F.L.az).trans_lt (F.small_length G.toHighField hj (le_of_not_gt hs))
  have hd := G.pos
  have ht : 0.7432*D < t := by
    have hr : √3 ≤ 1.733 := by
      nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
    by_contra! hn
    have h₁ := mul_le_mul (mul_le_mul hr hn G.tpos.le (by norm_num)) hl.le G.M.pos.le
      (by positivity)
    linarith only [h₁,G.major,G.weak,(sq_le_sq₀ G.tpos.le (by positivity)).mpr hn,
      (sq_le_sq₀ G.M.pos.le (by positivity)).mpr hl.le,sq_pos_of_pos hd]
  linarith only [mul_lt_mul_of_pos_left hl G.tpos,
    mul_pos (sub_pos.mpr ht) (show 0 < t+0.7432*D-0.069*D by linarith only [ht,hd]),sq_pos_of_pos hd]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def linkedEnds (X : Finset Pt) (D : ℝ) :=
  (terminalDirs X D).filter fun o => o.1 ∈ active (hubs X D) D

lemma linkedEnds_sub : linkedEnds X D ⊆ terminalDirs X D := filter_subset _ _

lemma Top.linked_count (T : Top X D s) :
    (linkedEnds X D).card + 2*distMult (hubs X D) D = 2*(active (hubs X D) D).card := by
  have h := sum_fanDirs X D (fun o => flagN (o.1 ∈ active (hubs X D) D))
  have h₁ : ((fanDirs X D).filter fun o => o.1 ∈ active (hubs X D) D) =
      linkedEnds X D ∪ links (hubs X D) (hubs X D) D := by
    rw [T.fanDirs_split,filter_union,linkedEnds]
    congr 1
    apply filter_eq_self.mpr
    intro o ho
    obtain ⟨ha,hb,hab⟩ := mem_links.mp ho
    exact mem_pin ha hb hab
  have h₂ : Disjoint (linkedEnds X D) (links (hubs X D) (hubs X D) D) :=
    (fanDirs_disjoint X D).mono_left linkedEnds_sub
  rw [flags_card,h₁,card_union_of_disjoint h₂,links_twice _ T.pos] at h
  simp only [sum_const,smul_eq_mul] at h
  rw [sum_congr rfl (fun u hu => congrArg (fun n => n * flagN (u ∈ active (hubs X D) D))
    (T.ends_card hu)),← mul_sum,flags_card,filter_mem_eq_inter,inter_eq_right.mpr active_sub] at h
  exact h

lemma HighThird.linked_two (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    (linkedEnds X D).card ≤ 2 := by
  obtain ⟨x,H⟩ := G.hub_center hj
  have h := G.linked_count
  by_cases hx : x ∈ hubs X D
  · have hc : active (hubs X D) D ⊆ insert x (shell (hubs X D) x D) := by
      intro a ha
      obtain ⟨b,hb,hab⟩ := active_support ha
      rcases H (active_sub ha) (active_sub hb) hab with rfl|rfl
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_shell.mpr ⟨active_sub ha,(dist_comm _ _).trans hab⟩)
    have hk := between_double_le (singleton_subset_iff.mpr hx) G.pos
    rw [betweenCount,sum_singleton] at hk
    have : distMult ({x} : Finset Pt) D = 0 := by
      apply empty_mult G.pos
      simp [G.pos.ne]
    have := (card_le_card hc).trans (card_insert_le _ _)
    omega
  have hc : active (hubs X D) D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨b,hb,hab⟩ := active_support ha
    exact (H (active_sub ha) (active_sub hb) hab).elim
      (fun k => hx (k ▸ active_sub ha)) (fun k => hx (k ▸ active_sub hb))
  rw [hc,card_empty] at h
  omega

lemma CenterEnd.linked (H : CenterEnd X D s t a b) (G : Top X D s)
    (hi : isolatedD X D = 0) (S : Seam (outer X D s) e a b) : (a,b) ∈ linkedEnds X D := by
  have K := (G.seam_outer H.pins.1).mp S
  have hh : a ∈ hubs X D := by
    by_contra hn
    have h := mult_nonzero G.pos (show a ∈ tipsD X D from mem_sdiff.mpr ⟨H.pins.1,hn⟩)
      H.pins.2 (G.base_pin K.toBase)
    unfold isolatedD at hi
    omega
  obtain ⟨c,L⟩ := G.pins_paired.tip (sign_neg S.sign) H.pins.1
  exact mem_filter.mpr ⟨mem_terminalDirs.mpr
    ⟨mem_fanDirs.mpr ⟨hh,G.tip_visible K.toTip L⟩,H.pins.2⟩,H.link hh⟩
end

section
def linkFee (X : Finset Pt) (D : ℝ) (a b : Pt) :=
  flagN ((a,b) ∈ linkedEnds X D) + flagN ((b,a) ∈ linkedEnds X D)

lemma linkFee_swap (X : Finset Pt) (D : ℝ) (a b : Pt) : linkFee X D a b = linkFee X D b a :=
  Nat.add_comm _ _

lemma CenterEnd.pays (H : CenterEnd X D s t a b) (G : Top X D s)
    (hi : isolatedD X D = 0) (S : Seam (outer X D s) e a b) : linkFee X D a b = 1 := by
  have h := H.linked G hi S
  have k : (b,a) ∉ linkedEnds X D := fun hb => (mem_sdiff.mp H.pins.2).2
    (mem_fanDirs.mp (mem_terminalDirs.mp (linkedEnds_sub hb)).1).1
  rw [linkFee,flagN_of h,flagN_off k,add_zero]

def LinkPaid (X : Finset Pt) (D s t e : ℝ) (a p b q : Pt) : Prop :=
  localSlotCost X D s t e a p + localSlotCost X D s t e b q +
    endCost X D s t a b + endCost X D s t p q ≤
  flagN (a ∈ active X D) + flagN (p ∈ active X D) + flagN (b ∈ active X D) + flagN (q ∈ active X D) +
    2*flagN (dist b p < t) + 2*flagN (dist a q < t) + linkFee X D a b + linkFee X D p q

lemma LinkPaid.swap (H : LinkPaid X D s t e a p b q) : LinkPaid X D s t e b q a p := by
  unfold LinkPaid at *
  rw [endCost_swap X D s t b,endCost_swap X D s t q,linkFee_swap X D b,linkFee_swap X D q]
  omega

lemma center_link_cap (G : Top X D s) (hi : isolatedD X D = 0) (S : Seam (outer X D s) e a b) (t : ℝ) :
    flagN (CenterEnd X D s t a b) + flagN (CenterEnd X D s t b a) + endCost X D s t a b ≤
      flagN (a ∈ active X D) + flagN (b ∈ active X D) + linkFee X D a b := by
  have ha := flagN_le (CenterEnd X D s t a b)
  have hb := flagN_le (CenterEnd X D s t b a)
  by_cases k : 0 < endCost X D s t a b
  · rw [flagN_of (endCost_pins k).1,flagN_of (endCost_pins k).2]
    have h₀ := endCost_cap X D s t a b
    by_cases h : CenterEnd X D s t a b
    · have hn : ¬CenterEnd X D s t b a := by
        intro H
        rw [endCost,h.free,H.free] at k
        omega
      rw [h.pays G hi S,flagN_off hn]
      omega
    rw [flagN_off h]
    by_cases hh : CenterEnd X D s t b a
    · rw [linkFee_swap,hh.pays G hi S.swap]
      omega
    rw [flagN_off hh];omega
  have := flagN_mono (fun h : CenterEnd X D s t a b => h.pins.1)
  have := flagN_mono (fun h : CenterEnd X D s t b a => h.pins.1)
  omega

structure ClearGaps (X : Finset Pt) (D s t : ℝ) : Prop extends LocalRay X D s t where
  no_shift : ∀ ⦃e a p b q⦄, Jump (outer X D s) e a p b q → dist b p = s → dist a q ≠ s →
    HasSlot X D s a p → HasSlot X D s b q → dist a q < t
  no_pair : ∀ ⦃e a p b q⦄, Jump (outer X D s) e a p b q → dist b p = s → dist a q = s →
    ¬(pairedSlots X D s t a p b q ∧ 12*(s^2-t^2) ≤ 7*(D^2-s^2))

lemma WeakField.clear_gaps (G : WeakField X D s t l) (hr : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    ClearGaps X D s t :=
  ⟨G.local_ray,fun _ _ _ _ _ => G.skew_short,fun _ _ _ _ _ _ _ _ h => hr.not_ge h.2⟩

namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

lemma link_double
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q = s) :
    LinkPaid X D s t e a p b q := by
  have h₁ := G.double_slot J h k
  have h₂ := G.double_slot J.swap k h
  rw [flagN_off (G.no_pair J h k)] at h₁
  rw [flagN_off (G.no_pair J.swap k h)] at h₂
  have := center_link_cap G.toTop hi J.seam t
  have := center_link_cap G.toTop hi J.rev.seam t
  unfold LinkPaid
  omega

lemma link_single
    (J : Jump (outer X D s) e a p b q) (h : dist b p = s) (k : dist a q ≠ s)
    (hc : 0 < endCost X D s t a b + endCost X D s t p q) :
    LinkPaid X D s t e a p b q := by
  obtain ⟨ha,hb,hp,hq⟩ := G.single_pins J k hc
  have h₁ := G.single_slot J h k
  have h₂ := G.single_slot J.rev.swap ((dist_comm _ _).trans h) (by rwa [dist_comm])
  rw [localSlotCost_rev,dist_comm q a,slot_flip] at h₂
  have h₃ := G.single_fee J k
  have h₄ := G.single_fee J.rev.swap (by rwa [dist_comm])
  rw [endCost_swap X D s t q p] at h₄
  unfold LinkPaid
  rw [flagN_of ha,flagN_of hb,flagN_of hp,flagN_of hq]
  have h₅ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s a p => h.1)
  have h₆ := flagN_mono (fun h : dist a q < t ∧ ¬HasSlot X D s b q => h.1)
  have h₇ := flagN_le (CenterEnd X D s t a b)
  have h₈ := flagN_le (CenterEnd X D s t q p)
  by_cases H : 0 < endCost X D s t a b
  · by_cases K : 0 < endCost X D s t p q
    · have L := (G.one_side J k H).2
      have R := slot_flip.mp (G.one_side J.rev.swap (by rwa [dist_comm])
        (by rw [endCost_swap];exact K)).2
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s a p => u.2 L)] at h₁
      rw [flagN_off (fun u : dist a q < t ∧ ¬HasSlot X D s b q => u.2 R)] at h₂
      rw [flagN_of (G.no_shift J h k L R)]
      omega
    by_cases m : CenterEnd X D s t q p
    · rw [linkFee_swap X D p,m.pays G.toTop hi J.rev.seam.swap]
      omega
    rw [flagN_off m] at h₂
    omega
  by_cases m : CenterEnd X D s t a b
  · rw [m.pays G.toTop hi J.seam]
    omega
  rw [flagN_off m] at h₁
  omega

end ClearGaps
end

section
lemma link_inactive (J : Jump (outer X D s) e a p b q)
    (h : endCost X D s t a b + endCost X D s t p q = 0) :
    LinkPaid X D s t e a p b q := by
  have h₁ := localSlotCost_le (t:=t) J
  have h₂ := localSlotCost_le (t:=t) J.swap
  rw [dist_comm q a] at h₁
  rw [dist_comm p b] at h₂
  unfold LinkPaid;omega

namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

lemma link_paid
    (J : Jump (outer X D s) e a p b q) : LinkPaid X D s t e a p b q := by
  rcases eq_or_ne (endCost X D s t a b + endCost X D s t p q) 0 with hh|hh
  · exact link_inactive J hh
  have hc := Nat.pos_of_ne_zero hh
  by_cases h : dist b p = s
  · by_cases k : dist a q = s
    · exact G.link_double hi J h k
    exact G.link_single hi J h k hc
  have k : dist a q = s := by
    rcases cost_split hc with L|L
    · rcases G.with_end J L with R|R|R
      · exact R.1
      · exact R.1
      exact (h R.1).elim
    have h' : dist p b ≠ s := by rwa [dist_comm]
    exact (dist_comm _ _).trans (G.one_side J.rev h' L).1
  rw [endCost_swap X D s t a b,endCost_swap X D s t p q] at hc
  exact (G.link_single hi J.swap k h hc).swap

end ClearGaps

def payLink (X : Finset Pt) (D s e : ℝ) (m : Pt × Pt) :=
  linkFee X D m.1 (facing (outer X D s) e m.1) +
  linkFee X D m.2 (facing (outer X D s) (-e) m.2)

lemma Top.payLink_total (T : Top X D s) (he : e^2=1) :
    (∑ m ∈ allJumps X D s e, payLink X D s e m) = 2*(linkedEnds X D).card := by
  unfold payLink
  rw [T.both_sum e (linkFee X D)]
  simp only [linkFee]
  rw [sum_add_distrib,sum_add_distrib (s:=seams _ (-e)),
    seam_flip_sum _ e (fun a b => flagN ((a,b) ∈ linkedEnds X D)),
    seam_flip_sum _ (-e) (fun a b => flagN ((a,b) ∈ linkedEnds X D))]
  simp only [Prod.mk.eta]
  have := T.seams_cover he (linkedEnds_sub (X:=X) (D:=D))
  omega

namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

lemma link_total_gaps (he : e^2=1) :
    2*((∑ z ∈ lastLayer X D s, localCleanTotal X D s t e z) +
      ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*components X D+2*(shortJumps (outer X D s) e t).card) +
      2*(linkedEnds X D).card := by
  let f := fun m : Pt × Pt => localSlotCost X D s t e m.1 m.2
  let g := jumpBase X D s t e
  let m' := mates (outer X D s) e
  have h : ∀ m ∈ allJumps X D s e, f m + f (m' m) + payEnds X D s t e m ≤
      g m + g (m' m) + payLink X D s e m := by
    rintro ⟨a,p⟩ hm
    obtain ⟨_,_,b,q,J⟩ := mem_jumps.mp hm
    have F : Jump (outer X D s) e a p b q := J
    have H := G.link_paid hi F
    have h' := facing_eq F.end_right
    simp only [f,g,m',jumpBase,payEnds,payLink,mates_eq F,
      facing_eq F.start,facing_eq F.finish,h']
    unfold LinkPaid at H
    omega
  have hk := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,G.end_total he,G.payLink_total he] at hk
  unfold m' at hk
  rw [sum_mates _ _ _ _ f,sum_mates _ _ _ _ g] at hk
  change (∑ m ∈ allJumps X D s e, f m) + (∑ m ∈ allJumps X D s e, f m) + _ ≤
    (∑ m ∈ allJumps X D s e, g m) + (∑ m ∈ allJumps X D s e, g m) +
      2*(linkedEnds X D).card at hk
  have hf : (∑ m ∈ allJumps X D s e, f m) = ∑ z ∈ lastLayer X D s, localCleanTotal X D s t e z :=
    Top.localSum_slots _ _ _ _ _
  have hg : (∑ m ∈ allJumps X D s e, g m) ≤ 4*components X D+2*(shortJumps (outer X D s) e t).card :=
    G.jumpBase_sum he t
  omega

end ClearGaps
end

section
namespace ClearGaps
variable (G : ClearGaps X D s t) (hi : isolatedD X D = 0)
include G hi

set_option maxHeartbeats 600000 in
lemma link_raw (he : e^2=1) :
    2*(2*(distMult X s + distMult X t) + 4*(zeroT X X D s t).card+2*(oneT X X D s t).card+
        (vacantFrames X D s t e).card + localLayerRemainder X D s t e +
        ((clashes X X D s t).card + (clashes X (outer X D s) D s t).card)) ≤
    2*(4*(lastLayer X D s).card + 8*components X D + 4*(innerEnds X D s).card +
        2*(pinFrames X D s t e).card + (∑ z ∈ singleEnd X D s, seatSum X D s t z) +
        2*middleTotal X D s t + (wayDirs X X D s t).card + (wayDirs X (outer X D s) D s t).card) +
      2*(linkedEnds X D).card := by
  have k := sum_le_sum (fun _ hz => G.local_price he hz)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_rebates] at k
  have hh := G.outer_budget he
  rw [G.no_double G.height,card_empty] at hh
  have := G.sum_demand
  have := G.link_total_gaps hi he
  have := G.price_total
  unfold localLayerRemainder
  omega

set_option maxHeartbeats 600000 in
lemma link_weak (he : e^2=1) :
    2*(4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        localLayerRemainder X D s t e + hubRemainder X D s t) ≤
      4*(claims X D s t).card + 2*(linkedEnds X D).card := by
  have := G.link_raw hi he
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

lemma link_improved (he : e^2=1) :
    4 + 4*(zeroT X X D s t).card + 2*(oneT X X D s t).card +
        (vacantFrames X D s t e).card + 2*lostMiddle X D s t +
        localLayerRemainder X D s t e + hubRemainder X D s t ≤
      2*(claims X D s t).card + (linkedEnds X D).card := by
  have := G.link_weak hi he
  omega

end ClearGaps
end

section
lemma local_bare_save (hw : w ∈ bareLayer X D s t) (e : ℝ) : 2 ≤ localLayerSlack X D s t e w := by
  obtain ⟨hz,hs,_⟩ := mem_filter.mp hw
  have hk := single_charge hz t
  rw [bare_no_t hw outer_X,card_empty,nodes,tDegree,bare_no_t hw last_X,card_empty] at hk
  have := (card_le_card (shell_mono (x:=w) (l:=s) (outer_X (X:=X) (D:=D) (s:=s)))).trans hs
  unfold localLayerSlack
  omega

lemma WeakField.local_star_save (G : WeakField X D s t l) (e : ℝ) : 2*(starExceptions X D s l).card ≤ localLayerRemainder X D s t e := by
  have he := sum_le_sum (fun w hw => local_bare_save (X:=X) (D:=D) (s:=s) (t:=t) (w:=w) hw e)
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact le_trans (Nat.mul_le_mul_left 2 G.star_bound) (he.trans (sum_le_sum_of_subset bare_sub))

namespace WeakField
variable (G : WeakField X D s t l) (hj : 2 ≤ components X D)
include G hj

lemma large_loss (hr : 7*(D^2-s^2) < 12*(s^2-t^2)) :
    4+2*(zeroT X X D s t).card + 2*(oneT X X D s t).card + 2*lostMiddle X D s t +
      2*(starExceptions X D s l).card ≤ 2*(claims X D s t).card + 2 := by
  have := G.local_star_save 1
  by_cases hi : isolatedD X D = 0
  · have := (G.clear_gaps hr).link_improved hi (by norm_num : (1:ℝ)^2=1)
    have := G.linked_two hj
    omega
  have := G.local_ray.improved (by norm_num : (1:ℝ)^2=1)
  have := G.few_components
  have := G.terminal_count
  have := card_le_card (billed_sub (X:=X) (D:=D) (s:=s) (t:=t))
  omega

lemma weak_two : False := by
  have h₁ := G.local_ray.two_claim hj
  have h₂ := G.star_need
  have hk : (claims X D s t).Nonempty := by
    by_contra k
    have k' := not_nonempty_iff_eq_empty.mp k
    have hv := G.local_ray.no_claim k'
    have := G.local_star_save 1
    by_cases hr : 7*(D^2-s^2) < 12*(s^2-t^2)
    · have := G.large_loss hj hr
      rw [k',card_empty] at h₁ this
      omega
    have hs : 0.75*D < t := by
      apply (sq_lt_sq₀ (show 0 ≤ 0.75*D from mul_nonneg (by norm_num) G.pos.le) G.tpos.le).mp
      linarith only [G.major,not_lt.mp hr,sq_pos_of_pos G.pos]
    have L : WeakSharp X D s t l := ⟨G,G.scale_above hs⟩
    have := L.no_loss (by omega) (by omega)
    omega
  have L : WeakSharp X D s t l := ⟨G,G.claim_scale hj hk⟩
  by_cases hr : 7*(D^2-s^2) < 12*(s^2-t^2)
  · have := G.large_loss hj hr
    have := L.no_loss (by omega) (by omega)
    omega
  have hm : NoMarker X D s t := fun _ _ _ _ _ _ F => (hr F.large).elim
  have hh := G.improved (.inr hm) (by norm_num : (1:ℝ)^2=1)
  have hd : (dualJumps X D s t 1).card < 4 := by
    rcases (dualJumps X D s t 1).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha⟩ := hk
    obtain ⟨u,v,b,c,z,w,F⟩ := G.full_claim ha
    exact G.no_sharp_four (lt_of_not_ge fun k => hr (F.six_ratio G.toHighField hj k)) h
  have := G.star_save 1
  have := L.no_loss (by omega) (by omega)
  omega

end WeakField

lemma HighThird.not_six (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    (hubs X D).card + components X D + isolatedD X D < 6 := by
  obtain ⟨l,M⟩ := G.minimal
  exact lt_of_not_ge fun hs => (G.six_weak hj hs M).weak_two hj

lemma HighThird.dry_two (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    Dry X D s := by
  by_contra h
  have := G.wet_hub_count h hj
  have := G.not_six hj
  omega

lemma HighThird.two_clear (G : HighThird X D s t) (hj : 2 ≤ components X D) :
    claims X D s t = ∅ := by
  by_contra! h
  have hh := card_pos.mpr h
  have hl : 2 ≤ distMult (hubs X D) D := by
    obtain ⟨a,ha⟩ := h
    obtain ⟨_,hk⟩ := mem_filter.mp ha
    obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hk
    obtain ⟨hu,ha'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have k := between_double_le (singleton_subset_iff.mpr (mem_filter.mp ha).1) G.pos
    rw [betweenCount,sum_singleton] at k
    have : distMult ({a} : Finset Pt) D = 0 := by
      apply empty_mult G.pos
      simp [G.pos.ne]
    have := one_lt_card.mpr ⟨u,hu,v,hv,hn⟩
    omega
  have := G.not_six hj
  have := G.hub_edges
  omega
end

section
lemma Way.strict_side (F : Way X D s t a b c z y) (G : HighThird X D s t) :
    dist b y < dist c y := by
  apply F.near.lt_of_ne
  intro hh
  have hb := along_eq a b y
  have hc := along_eq a c y
  rw [F.ab,hh] at hb
  rw [F.ac] at hc
  have he : along a b y = along a c y := by linarith only [hb,hc]
  have hd := coord_dot a z b y
  rw [along_commute a z b] at hd
  have hz := F.proj_both y
  rw [← he] at hz
  have h : turn a z y = 0 := (mul_eq_zero.mp (show turn a z b*turn a z y=0 by
    linarith only [hd,hz])).resolve_left F.off_axis
  have h₁ := coords a z y
  have h₂ := along_eq a z y
  rw [F.ay,h] at h₁
  rw [F.ay,F.zy] at h₂
  have k : along a z y = dist a z*s := (sq_eq_sq₀
    (show 0 ≤ along a z y by linarith only [h₂,sq_nonneg (dist a z),
      (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt])
    (mul_nonneg dist_nonneg G.positive.le)).mp (by linarith only [h₁])
  have hl : 0 ≤ s - dist a z :=
    sub_nonneg.mpr ((dist_comm _ _).trans_le (F.rest_limit F.hz F.xa))
  have ht : s - dist a z = t := (sq_eq_sq₀ hl G.tpos.le).mp (by linarith only [h₂,k])
  linarith only [F.radial,G.height,ht]

namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma all_clash : terminalDirs X D ⊆ clashes X X D s t :=
  (G.no_claim (G.two_clear hj)).2.2.1 ▸ (billed_clash (X:=X) (D:=D) (s:=s) (t:=t))

lemma has_star : ∃ a ∈ hubs X D, a ∉ active (hubs X D) D := by
  by_contra! h
  have hv := card_le_card (show hubs X D ⊆ active (hubs X D) D from fun a ha => h a ha)
  have ha : (active (hubs X D) D).card ≤ 2*distMult (hubs X D) D := by
    have hh := links_one (A:=active (hubs X D) D) (B:=hubs X D) (D:=D) (fun _ hx => by
      obtain ⟨b,hb,hab⟩ := active_support hx
      exact ⟨b,active_sub hb,hab⟩)
    exact hh.trans ((between_mono_left active_sub).trans_eq (between_self _ G.pos))
  have := G.not_six hj
  have := G.hub_edges
  have := (G.no_claim (G.two_clear hj)).2.1
  omega

lemma opposite_ways : ∃ a b c z x y, Way X D s t a b c z x ∧ Way X D s t a c b z y ∧ x ≠ y := by
  obtain ⟨a,ha,hn⟩ := G.has_star hj
  obtain ⟨b,c,_,_,H⟩ := G.fan_ends ha (by norm_num : (1:ℝ)^2=1)
  have h (b) (hb : b ∈ visible X a D) : (a,b) ∈ clashes X X D s t := by
    obtain ⟨hb',hab⟩ := mem_shell.mp (visible_sub hb)
    exact G.all_clash hj (mem_terminalDirs.mpr ⟨mem_fanDirs.mpr ⟨ha,hb⟩,
      mem_sdiff.mpr ⟨mem_pin' (hubs_X ha) hb' hab,fun k => hn (mem_pin ha k hab)⟩⟩)
  obtain ⟨u,z,x,_,F,_⟩ := clash_witness (h b H.ha)
  obtain ⟨v,w,y,_,K,_⟩ := clash_witness (h c H.hc)
  have hu := (H.cases F.swap.visible_b).resolve_left F.ne.symm
  have hv := (H.cases K.swap.visible_b).resolve_right K.ne.symm
  subst u v
  obtain rfl := F.unique K.swap
  exact ⟨a,b,c,z,x,y,F,K,fun e => (F.strict_side G.toHighThird).not_ge (e.symm ▸ K.near)⟩

end LocalRay
end

section
namespace Way
variable (F : Way X D s t a b c z x) (K : Way X D s t a c b z y) (h : x ≠ y)
include F K h

lemma double_radius (hr : 0 ≤ r) (hr' : r^2 ≤ 4*s^2-dist x y^2) :
    r*dist a z ≤ s^2-t^2+dist a z^2 := by
  have hz := dist_pos.mpr F.az
  have h₁ := corner_sq h F.az F.ay K.ay F.zy K.zy
  have hp : 0 ≤ t := F.zy ▸ dist_nonneg
  have ht : t ≤ s := F.zy.symm.trans_le (F.rest_limit F.hz F.hy)
  apply (sq_le_sq₀ (mul_nonneg hr hz.le)
    (by linarith only [(sq_le_sq₀ hp F.positive.le).mpr ht,sq_nonneg (dist a z)])).mp
  linarith only [h₁,mul_le_mul_of_nonneg_right hr' (sq_nonneg (dist a z))]

lemma wide_star (hs : 0.81*D ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hd := F.pos
  have hr := dist_pos.mpr F.az
  have hh := F.double_radius K h (show 0 ≤ 1.27*D by positivity) (by
    linarith only [(sq_le_sq₀ (by positivity) F.positive.le).mpr hs,
      sq_cap (F.bound _ F.hy _ K.hy),sq_nonneg D])
  obtain ⟨p,hp,_,he,hu,_⟩ := F.height_param
  have hp' : p ≤ D := (sq_le_sq₀ hp.le hd.le).mp (by linarith only [he,sq_nonneg (dist b c)])
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hp' hr.le,
    mul_lt_mul_of_pos_right (show dist a z < 0.23*D by
      linarith only [F.thin.fraction,hs,hd]) hr,mul_pos hd hr]

lemma half_star (hs : dist x y ≤ s) : D^2-s^2 < 2*(s^2-t^2) := by
  have hd := F.pos
  have hr := dist_pos.mpr F.az
  have hh := F.double_radius K h (show 0 ≤ 1.22*D by positivity) (by
    linarith only [F.strong_ratio,sq_cap hs,sq_nonneg D])
  obtain ⟨p,hp,_,he,hu,_⟩ := F.height_param
  have hp' : p ≤ D := (sq_le_sq₀ hp.le hd.le).mp (by linarith only [he,sq_nonneg (dist b c)])
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hp' hr.le,
    mul_lt_mul_of_pos_right (show dist a z < 0.4*D by
      linarith only [F.thin.fraction,F.high,hd]) hr,mul_pos hd hr]

end Way

lemma LocalRay.wide_star (G : LocalRay X D s t) (hj : 2 ≤ components X D)
    (hs : 0.81*D ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  obtain ⟨_,_,_,_,_,_,F,K,h⟩ := G.opposite_ways hj
  exact F.wide_star K h hs
end
end

section
variable {D s t P Q H k x y U V Z W : ℝ}

section

structure ShiftHeight (D s t P Q H k x y : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hg : s < D
  p : P = D^2-s^2
  q : Q = s^2-t^2
  half : D^2 ≤ 2*H^2
  smallQ : 3*Q ≤ D^2
  lo : P ≤ 2*Q
  hi : Q ≤ P
  pos : 0 < H
  left : 0 ≤ x
  right : 0 ≤ y
  side : 8*H*k = Q
  level : H^2+(x+y)^2 = D^2
  cross : 8*x*y = 2*P+Q+8*k^2
  small : 4*(x^2+k^2) ≤ s^2
  small' : 4*(y^2+k^2) ≤ s^2

namespace ShiftHeight
variable (F : ShiftHeight D s t P Q H k x y)
include F

lemma rev : ShiftHeight D s t P Q H k y x :=
  ⟨F.hs,F.ht,F.hg,F.p,F.q,F.half,F.smallQ,F.lo,F.hi,F.pos,F.right,F.left,F.side,
    by rw [add_comm y x];exact F.level,by linarith only [F.cross],F.small',F.small⟩

lemma pd : 0 < D := F.hs.trans F.hg

lemma pp : 0 < P := F.p.symm ▸ sub_pos.mpr ((sq_lt_sq₀ F.hs.le F.pd.le).mpr F.hg)

lemma qp : 0 < Q := by linarith only [F.pp,F.lo]

lemma kp : 0 < k := pos_of_mul_pos_right (F.side.symm ▸ F.qp) (by have := F.pos;positivity)

lemma xp : 0 < x := pos_of_mul_pos_left
  (show 0 < x*y by linarith only [F.cross,F.pp,F.qp,sq_nonneg k]) F.right

lemma xs : 2*x ≤ s := (sq_le_sq₀ (by have := F.left;positivity) F.hs.le).mp
  (by linarith only [F.small,sq_nonneg k])

lemma k_small : 96*k^2 ≤ P := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.pd)
  linarith only [mul_le_mul_of_nonneg_right F.half (sq_nonneg k),
    congrArg (fun m => m^2) F.side,mul_le_mul_of_nonneg_right F.smallQ F.qp.le,
    mul_le_mul_of_nonneg_left F.hi (sq_nonneg D)]

lemma span : 2*s*(x+y) ≤ D^2+0.55*P := by
  linarith only [F.cross,F.p,F.k_small,F.hi,F.pp,
    mul_nonneg (sub_nonneg.mpr F.xs) (sub_nonneg.mpr F.rev.xs)]

lemma height : 2*s^2 ≤ 3*H^2 := by
  by_cases h : D^2 ≤ 4*P
  · linarith only [F.p,F.half,h]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.hs)
  have h₁ := (sq_le_sq₀ (mul_nonneg (by have := F.hs;positivity) (add_nonneg F.left F.right))
    (show 0 ≤ D^2+0.55*P by have := F.pp; positivity)).mpr F.span
  have k := sub_nonneg.mpr (le_of_not_ge h)
  linarith only [h₁,congrArg (fun m => s^2*m) F.level,congrArg (fun m => s^2*m) F.p,
    congrArg (fun m => D^2*m) F.p,congrArg (fun m => P*m) F.p,
    mul_nonneg k F.pp.le,mul_nonneg k (sq_nonneg D),sq_nonneg P]

lemma tilt : 18*k^2 ≤ x^2 := by
  have h : 3*H*k ≤ x*y := by linarith only [F.side,F.cross,F.hi,sq_nonneg k]
  have k₁ := (sq_le_sq₀ (by have := F.pos;have := F.kp;positivity)
    (mul_nonneg F.left F.right)).mpr h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.pd)
  linarith only [k₁,mul_le_mul_of_nonneg_right F.half (sq_nonneg k),
    mul_le_mul_of_nonneg_left (show 4*y^2 ≤ D^2 by
      linarith only [F.small',F.p,F.q,F.pp,F.qp,sq_nonneg k]) (sq_nonneg x)]

end ShiftHeight
end

section
namespace ShiftHeight
variable (F : ShiftHeight D s t P Q H k x y)
    (A : SkewCap s H k x y U Z) (B : SkewCap s H k y x V W)
include F A

lemma vertical : 1.64*s ≤ U+H := by
  have h : 0 < H*U := by
    linarith only [F.height,A.radius,A.side,F.small,sq_nonneg y,sq_nonneg k,sq_pos_of_pos F.hs]
  have hu : 0 < U := pos_of_mul_pos_right h F.pos.le
  have h₁ : 18*Z^2 ≤ s^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.kp)
    linarith only [mul_le_mul_of_nonneg_right F.tilt (sq_nonneg Z),A.axis,
      mul_le_mul_of_nonneg_left (show U^2 ≤ s^2 by
        linarith only [A.radius,sq_nonneg x,sq_nonneg k,sq_nonneg Z]) (sq_nonneg k)]
  have h₂ : 0.83*s ≤ U := (sq_le_sq₀ (by have := F.hs;positivity) hu.le).mp (by
    linarith only [h₁,A.radius,F.small,sq_nonneg s])
  have h₃ : 0.81*s ≤ H := (sq_le_sq₀ (by have := F.hs;positivity) F.pos.le).mp (by
    linarith only [F.height,sq_nonneg s])
  linarith only [h₂,h₃]

include B

lemma cross_cap : -2*(Z*W) ≤ 0.375*(Q-0.4*P) := by
  have h₁ : U^2 ≤ s^2 := by linarith only [A.radius,sq_nonneg x,sq_nonneg k,sq_nonneg Z]
  have h₂ : V^2 ≤ s^2 := by linarith only [B.radius,sq_nonneg y,sq_nonneg k,sq_nonneg W]
  have h₃ : -(x*y)*(Z*W) ≤ k^2*s^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [congrArg (fun m => m*(y^2*W^2)) A.axis,
      congrArg (fun m => k^2*U^2*m) B.axis,
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (sq_nonneg V) (sq_nonneg s)) (sq_nonneg (k^2))]
  have h₄ : Q^2 ≤ (2*P+Q)*(Q-0.4*P) := by
    linarith only [mul_le_mul_of_nonneg_left F.lo F.pp.le]
  apply le_of_mul_le_mul_left _ (mul_pos F.xp F.rev.xp)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right F.height (sq_nonneg k),
    congrArg (fun m => m^2) F.side,congrArg (fun m => (Q-0.4*P)*m) F.cross,
    mul_nonneg (sq_nonneg k) (show 0 ≤ Q-0.4*P by linarith only [F.lo,F.pp])]

lemma cap_ordered (h : H ≤ U) (h' : V ≤ H) :
    2*(U-H)*(H-V) ≤ 0.08*P := by
  have h₁ : (U-H)*(1.64*s) ≤ y^2 := by
    linarith only [A.radius,F.level,F.p,F.cross,F.hi,F.k_small,F.pp,sq_nonneg Z,
      mul_le_mul_of_nonneg_left (F.vertical A) (sub_nonneg.mpr h)]
  have h₂ : (H-V)*(1.64*s) ≤ 0.375*P+W^2 := by
    linarith only [B.radius,F.level,F.p,F.cross,F.lo,sq_nonneg x,sq_nonneg k,
      mul_le_mul_of_nonneg_left (F.rev.vertical B) (sub_nonneg.mpr h')]
  have hk := mul_le_mul h₁ h₂ (mul_nonneg (sub_nonneg.mpr h')
    (by have := F.hs;positivity)) (sq_nonneg y)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 1.64*s by have := F.hs;positivity))
  linarith only [hk,B.axis,mul_le_mul_of_nonneg_left
      (show 4*y^2 ≤ s^2 by linarith only [F.small',sq_nonneg k]) F.pp.le,
    mul_le_mul_of_nonneg_left (show V^2 ≤ s^2 by
      linarith only [B.radius,sq_nonneg W,sq_nonneg y,sq_nonneg k]) (sq_nonneg k),
    mul_le_mul_of_nonneg_right F.k_small (sq_nonneg s),mul_nonneg F.pp.le (sq_nonneg s)]

lemma cap_prod : 2*(U-H)*(H-V) ≤ 0.08*P := by
  have h : 0 ≤ 0.08*P := by have := F.pp;positivity
  rcases le_total U H with hu|hu <;> rcases le_total V H with hv|hv
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hu] : 2*(U-H) ≤ 0) (sub_nonneg.mpr hv)) h
  · linarith only [F.rev.cap_ordered B A hv hu]
  · exact F.cap_ordered A B hu hv
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hu] : 0 ≤ 2*(U-H)) (sub_nonpos.mpr hv)) h

lemma separation : t^2 < (U+V-H)^2+(Z+W)^2 := by
  linarith only [A.radius,B.radius,F.p,F.q,F.level,F.cross,F.cap_prod A B,F.cross_cap A B,F.lo,F.pp]

end ShiftHeight
end
end

section
variable {D s t H k x y : ℝ}

section
lemma HighThird.shift_frame {X : Finset Pt} (G : HighThird X D s t)
    (hg : D^2-s^2 ≤ 2*(s^2-t^2))
    (h : 0 < H) (h₀ : 0 ≤ x) (h₁ : H^2+(x+y)^2 = D^2)
    (h₂ : (H+2*k)^2+(x-y)^2 = s^2) (h₃ : (H-2*k)^2+(x-y)^2 = t^2)
    (h₄ : 4*(x^2+k^2) ≤ s^2) (h₅ : 4*(y^2+k^2) ≤ s^2)
    (h₆ : 4*(x^2+y^2+2*k^2) ≤ s^2+t^2) :
    ShiftHeight D s t (D^2-s^2) (s^2-t^2) H k x y := by
  have hp := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
  have hq := (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt
  have hxy : 0 < x*y := by linarith only [h₁,h₂,h₃,hp,hq,sq_nonneg k]
  exact ⟨G.positive,G.tpos,G.gap,rfl,rfl,(by linarith only [h₁,h₂,h₃,h₆]),
    (by linarith only [sq_nonneg (3*s-2*D),(sq_le_sq₀
      (show 0 ≤ 2*s-D by linarith only [G.high,G.pos]) G.tpos.le).mpr G.height]),hg,G.q_limit.le,h,h₀,
    (pos_of_mul_pos_right hxy h₀).le,by linarith only [h₂,h₃],h₁,
    by linarith only [h₁,h₂,h₃],h₄,h₅⟩

variable {X C : Finset Pt} {l r e : ℝ} {a b c d p q z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

set_option maxHeartbeats 600000 in
lemma HighThird.shift_avoid (G : HighThird X D s t)
    (hg : D^2-s^2 ≤ 2*(s^2-t^2))
    (ha : a ∈ X) (hp : p ∈ X) (hb : b ∈ X) (hq : q ∈ X)
    (hab : dist a b = D) (hpq : dist p q = D)
    (haq : dist a q = s) (hbp : dist b p = t)
    (hap : dist a p ≤ s) (hbq : dist b q ≤ s)
    (hs : dist a p ≤ t ∨ dist b q ≤ t)
    (L : inSlot X D s z a p) (R : inSlot X D s w b q) : False := by
  have hn := mids_apart G.gap hap hbq hab
  obtain ⟨F,hx⟩ := positive_axis hn p
  let H := dist (blend a p (1/2)) (blend b q (1/2))
  let k := F.u p + H/2
  let r := F.u b - H/2
  let x := F.v p
  let y := F.v b
  have hH : 0 < H := dist_pos.mpr hn
  obtain ⟨hu,hv⟩ := F.middle_pair a p
  obtain ⟨hu',hv'⟩ := F.middle_pair b q
  rw [F.left] at hu
  rw [F.right] at hu'
  rw [F.start] at hv
  rw [F.finish] at hv'
  have ua : F.u a = -H/2-k := by unfold k H;linarith only [hu]
  have up : F.u p = -H/2+k := by unfold k;ring
  have ub : F.u b = H/2+r := by unfold r;ring
  have uq : F.u q = H/2-r := by unfold r H;linarith only [hu']
  have va : F.v a = -x := by unfold x;linarith only [hv]
  have vq : F.v q = -y := by unfold y;linarith only [hv']
  have vb : F.v b = y := rfl
  have vp : F.v p = x := rfl
  have h₁ := F.metric a b
  have h₂ := F.metric p q
  rw [hab,ua,ub,va,vb] at h₁
  rw [hpq,up,uq,vp,vq] at h₂
  have hr : r = -k := skew_bars (x:=x) (y:=y) (D:=D) hH
    (by linarith only [h₁]) (by linarith only [h₂])
  rw [hr] at h₁ ub uq
  have h₃ := F.metric a q
  have h₄ := F.metric b p
  have h₅ := F.metric a p
  have h₆ := F.metric b q
  rw [haq,ua,uq,va,vq] at h₃
  rw [hbp,ub,up,vb,vp] at h₄
  rw [ua,up,va,vp] at h₅
  rw [ub,uq,vb,vq] at h₆
  have S := G.shift_frame hg (k:=k) (x:=x) (y:=y) hH hx (by linarith only [h₁])
    (by linarith only [h₃]) (by linarith only [h₄]) (by linarith only [h₅,sq_cap hap])
    (by linarith only [h₆,sq_cap hbq]) (by
      rcases hs with k|k <;> linarith only [h₅,h₆,sq_cap k,sq_cap hap,sq_cap hbq])
  let U := F.u z + H/2
  let V := H/2 - F.u w
  have A : SkewCap s H k x y U (F.v z) := by
    have h₁ := F.metric z a
    have h₂ := F.metric z p
    have h₃ := F.metric z b
    have h₄ := F.metric z q
    rw [L.2.1,ua,va] at h₁
    rw [L.2.2,up,vp] at h₂
    rw [ub,vb] at h₃
    rw [uq,vq] at h₄
    apply skew_wing <;> unfold U
    · linarith only [h₁]
    · linarith only [h₂]
    · linarith only [h₃,sq_cap (G.rest_limit (last_rest L.1) hb)]
    linarith only [h₄,sq_cap (G.rest_limit (last_rest L.1) hq)]
  have B : SkewCap s H k y x V (F.v w) := by
    have h₁ := F.metric w q
    have h₂ := F.metric w b
    have h₃ := F.metric w p
    have h₄ := F.metric w a
    rw [R.2.2,uq,vq] at h₁
    rw [R.2.1,ub,vb] at h₂
    rw [up,vp] at h₃
    rw [ua,va] at h₄
    apply skew_wing <;> unfold V
    · linarith only [h₁]
    · linarith only [h₂]
    · linarith only [h₃,sq_cap (G.rest_limit (last_rest R.1) hp)]
    linarith only [h₄,sq_cap (G.rest_limit (last_rest R.1) ha)]
  have B' : SkewCap s H k y x V (-F.v w) :=
    ⟨by rw [neg_sq];exact B.axis,by rw [neg_sq];exact B.radius,by rw [neg_sq];exact B.side⟩
  have hsep := S.separation A B'
  unfold U V at hsep
  linarith only [hsep,F.metric z w,sq_cap (G.last_diam L.1 R.1)]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma ClearGaps.not_two (G : ClearGaps X D s t) (hj : 2 ≤ components X D) : False := by
  have hc := G.two_clear hj
  have hi := (G.no_claim hc).2.1
  have hh := G.link_improved hi (by norm_num : (1:ℝ)^2=1)
  have := G.linked_two hj
  rw [hc,card_empty] at hh
  omega

lemma LocalRay.no_balanced (G : LocalRay X D s t) (hj : 2 ≤ components X D)
    (hr : D^2-s^2 < 2*(s^2-t^2)) (J : Jump (outer X D s) e a p b q)
    (h : dist b p = s) (k : dist a q = s) :
    ¬(pairedSlots X D s t a p b q ∧ 12*(s^2-t^2) ≤ 7*(D^2-s^2)) := by
  rintro ⟨⟨z,w,L,R,H⟩,hu⟩
  have hs : s < 0.81*D := lt_of_not_ge fun h => (G.wide_star hj h).not_ge hu
  have K := (L.local_joined G J).paired h ((dist_comm _ _).trans k)
  have he := K.balanced (by linarith only [(sq_lt_sq₀ G.positive.le
    (G.positive.le.trans hs.le)).mpr hs,sq_nonneg D]) L.2.1 L.2.2 R.2.1 R.2.2
  rw [H] at he
  exact hr.not_ge he
end

section
def MixedBound (X : Finset Pt) (D s t : ℝ) : Prop :=
  ∀ ⦃a b z : Pt⦄, a ∈ X → b ∈ X → z ∈ X → dist a b = D → dist a z = s → dist b z ≤ t

lemma HighThird.three_short (G : HighThird X D s t) (hs : 0.775*D ≤ s)
    (hab : dist a b = D) (hpq : dist p q = D) (hap : dist a p = s)
    (hbq : dist b q = s) (hbp : dist b p = s) (haq : dist a q = t) : False := by
  have J : PairedGap D s a q b p :=
    ⟨G.positive,G.gap,ne_of_length haq G.tpos,hab,(dist_comm _ _).trans hpq,hap,
      (dist_comm _ _).trans hbq,haq.le.trans G.lt.le,hbp.le⟩
  have he := J.product
  rw [hbp,haq] at he
  linarith only [he,mul_le_mul_of_nonneg_right G.height G.positive.le,
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 3*s+1.325*D by linarith only [G.positive,G.pos]),
    sq_pos_of_pos G.pos]

namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma shift_gap (hs : 0.775*D ≤ s ∨ MixedBound X D s t)
    (hr : D^2-s^2 < 2*(s^2-t^2)) : False := by
  apply ClearGaps.not_two _ hj (X:=X) (D:=D) (s:=s) (t:=t)
  refine ⟨G,?_,fun _ _ _ _ _ => G.no_balanced hj hr⟩
  intro e a p b q J h k H K
  obtain ⟨z,L⟩ := H
  obtain ⟨w,R⟩ := K
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hb := outer_X J.other.left
  have hq := outer_X J.other.right
  have hab := G.outer_D (L.pins ha hp).1 J.start.toBase
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have hl : dist a p ≤ s := G.cap _ ha _ hp fun h =>
    G.outer_paired.no_side J.edge (G.bar_base G.outer_held outer_X J.edge.left J.edge.right h)
  have hm : dist b q ≤ s := G.cap _ hb _ hq fun h =>
    G.outer_paired.no_side J.other (G.bar_base G.outer_held outer_X J.other.left J.other.right h)
  have ht := G.cap_t ha hq (lt_of_le_of_ne (G.jump_cap J.swap) k)
  refine ht.lt_of_ne fun he => G.shift_avoid hr.le hb hq ha hp
    ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hpq) h he hm hl ?_ R L
  rcases hs with hs|hs
  · by_contra! h'
    exact G.three_short hs hab hpq (G.next ha hp hl h'.2) (G.next hb hq hm h'.1) h he
  exact .inr (hs hb ha hp ((dist_comm _ _).trans hab) h)

lemma strong_scale : s < 0.81*D := by
  by_contra! hs
  exact G.shift_gap hj (.inl (by linarith only [G.pos,hs])) (by linarith only [G.wide_star hj hs,(sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap])

lemma triangle_needed : ¬MixedBound X D s t := by
  intro h
  obtain ⟨a,b,c,z,x,y,F,K,hn⟩ := G.opposite_ways hj
  have hs : dist x y ≤ s := G.cap _ F.hy _ K.hy fun k => G.lt.not_ge
    (K.ay.symm.trans_le ((dist_comm _ _).trans_le (h F.hy K.hy F.xa k ((dist_comm _ _).trans F.ay))))
  exact G.shift_gap hj (.inr h) (F.half_star K hn hs)

end LocalRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real

section
namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma no_inner_hub (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) : False := by
  have hs := G.strong_scale hj
  have hc : 0.81 < cos 0.615 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.615) (by norm_num)]
  have h₁ := G.pair_floor (by linarith only [hs,G.pos]) ha hb hab
  have h₂ := G.stars_span hj (by norm_num : (0:ℝ) ≤ 0.615)
    (by linarith only [pi_gt_three]) (hs.trans (by linarith only [mul_lt_mul_of_pos_left hc G.pos]))
  have h₃ := sum_le_sum_of_subset_of_nonneg (show ({a,b} : Finset Pt) ⊆ hubs X D from
    insert_subset ha (singleton_subset_iff.mpr hb)) (f:=widthD X D)
    (fun u _ _ => widthD_nonneg _ G.pos)
  rw [sum_pair (ne_of_length hab G.pos)] at h₃
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_right pi_lt_d20 G.pos,G.pos]

lemma no_mark_end (S : Seam (outer X D s) e a b) : ¬ MarkEnd X D s t a b := by
  have hi := (G.no_claim (G.two_clear hj)).2.1
  have hn {u v} (K : Seam (outer X D s) e u v) (h : CenterEnd X D s t u v) : False := by
    have h' := (mem_filter.mp (h.linked G.toTop hi K)).2
    obtain ⟨x,hx,H⟩ := active_support h'
    exact G.no_inner_hub hj (active_sub h') (active_sub hx) H
  exact fun h => h.elim (hn S) (hn S.swap)

lemma paired_bills (ha : a ∈ hubs X D) (J : Jump (outer X D s) e a p b q) :
    BothSlots X D s t a p b q := by
  have ht := G.on_seam J.seam ha
  have hb := (G.no_claim (G.two_clear hj)).2.2.1
  have hd := (mem_filter.mp (show (a,b) ∈ billed X D s t from hb.symm ▸ ht)).2
  obtain ⟨f,u,v,K,hk⟩ := hd.2.resolve_left (G.no_mark_end hj J.seam)
  have H := (hk.resolve_left (G.no_mark_end hj K.rev.seam)).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.edge.sign.trans J.edge.sign.symm) with rfl|rfl
  · obtain rfl := K.edge.unique J.edge
    obtain rfl := K.other.unique J.other
    exact H
  exact (G.one_seam ht (mem_seams.mpr J.seam) (mem_seams.mpr K.seam)).elim

end LocalRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace LocalRay
variable (G : LocalRay X D s t) (hj : 2 ≤ components X D)
include G hj

lemma star_low : s < 0.775*D := by
  by_contra! hs
  apply G.shift_gap hj (.inl hs)
  obtain ⟨a,b,c,z,x,y,F,K,h⟩ := G.opposite_ways hj
  have hd := G.pos
  have hr := dist_pos.mpr F.az
  have hh := F.double_radius K h (show 0 ≤ 1.18*D by positivity) (by
    linarith only [(sq_le_sq₀ (by positivity) G.positive.le).mpr hs,
      sq_cap (G.bound _ F.hy _ K.hy),sq_nonneg D])
  obtain ⟨p,hp,_,he,hu,_⟩ := F.height_param
  have hp' : p ≤ D := (sq_le_sq₀ hp.le hd.le).mp (by linarith only [he,sq_nonneg (dist b c)])
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hp' hr.le,
    mul_lt_mul_of_pos_right (show dist a z < 0.27*D by
      linarith only [F.thin.fraction,hs,hd]) hr,mul_pos hd hr]

lemma other_pin (F : Way X D s t a b c z x) (K : Way X D s t a c b z y) (hne : x ≠ y)
    (W : FanSeat X D s t a b w) (J : Jump (outer X D s) e a p b q) : dist a q = s := by
  by_contra hn
  have hu : dist x y ≤ s := G.cap _ F.hy _ K.hy fun hk =>
    hn (F.local_out G W J (pin_outer (mem_pin F.hy K.hy hk))).2.1
  have hr := F.half_star K hne hu
  have B := G.paired_bills hj F.hub J
  have h₁ : dist b p = s ∧ dist a q = t :=
    B.2.resolve_right (fun h => hn (h.elim And.right (fun k => k.2.1)))
  obtain ⟨H,K'⟩ := B.1
  obtain ⟨v,L⟩ := H
  obtain ⟨u,R⟩ := K'
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hb := outer_X J.other.left
  have hq := outer_X J.other.right
  have hab := G.outer_D (L.pins ha hp).1 J.start.toBase
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have hl : dist a p ≤ s := G.cap _ ha _ hp fun h =>
    G.outer_paired.no_side J.edge (G.bar_base G.outer_held outer_X J.edge.left J.edge.right h)
  have hm : dist b q ≤ s := G.cap _ hb _ hq fun h =>
    G.outer_paired.no_side J.other (G.bar_base G.outer_held outer_X J.other.left J.other.right h)
  have h₂ : dist b q = s := by
    apply G.next hb hq hm
    exact lt_of_not_ge fun h => G.shift_avoid hr.le hb hq ha hp
      ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hpq) h₁.1 h₁.2 hm hl (.inl h) R L
  have hh := G.triangle_cover (L.pins ha hp).2 (R.pins hb hq).2 F.vb hpq
    (h₁.1.ge.trans_eq (dist_comm _ _)) (h₂.ge.trans_eq (dist_comm _ _)) F.vc F.ne.symm
  rcases hh with k|k|k
  · exact J.edge.ne (tipsD_unique K.leaf ha hp ((dist_comm _ _).trans F.ac) ((dist_comm _ _).trans k))
  · exact J.across.ac (tipsD_unique K.leaf ha hq ((dist_comm _ _).trans F.ac) ((dist_comm _ _).trans k))
  exact G.no_triangle F.xa F.xb F.xc F.ab F.ac k

end LocalRay
end

section
lemma LocalRay.star_fail (G : LocalRay X D s t) (hj : 2 ≤ components X D)
    (F : Way X D s t a b c z x) (K : Way X D s t a c b z y) (hn : x ≠ y)
    (S : Seam (outer X D s) e a b) : False := by
  obtain ⟨p,H⟩ := G.outer_paired.advance S.sign S.left
  obtain ⟨q,J⟩ := S.next_jump G.outer_paired H
  obtain ⟨_,_,_,w,F',W,_⟩ := clash_witness (G.all_clash hj F.dir)
  have he := G.other_pin hj F K hn W J
  have B := G.paired_bills hj F.hub J
  have h₁ := (F.local_center_length G W J he B.1.2).1
  have h₂ := F.ends.chord.trans_lt (G.little_star hj (G.star_low hj).le F.hub)
  rw [← h₁] at h₂
  obtain ⟨v,L⟩ := B.1.1
  have ha := outer_X J.edge.left
  have hp := outer_X J.edge.right
  have hpq := G.outer_D (L.pins ha hp).2 J.finish.toBase
  have hl : dist a p ≤ s := G.cap _ ha _ hp fun h =>
    G.outer_paired.no_side J.edge (G.bar_base G.outer_held outer_X J.edge.left J.edge.right h)
  have hr := cross_product_lower rfl F.ab hpq he.le ((dist_comm _ _).trans_le (G.jump_cap J))
  have hd := G.pos
  linarith only [hr,mul_le_mul hl h₂.le dist_nonneg G.positive.le,
    mul_le_mul_of_nonneg_right (G.star_low hj).le hd.le,
    (sq_le_sq₀ G.positive.le (by positivity)).mpr (G.star_low hj).le,sq_pos_of_pos hd]

theorem LocalRay.one_component (G : LocalRay X D s t) : components X D = 1 := by
  have := G.positive_components
  by_contra h
  have hj : 2 ≤ components X D := by omega
  obtain ⟨_,_,_,_,_,_,F,K,h⟩ := G.opposite_ways hj
  rcases G.to_seam (by norm_num : (1:ℝ)^2=1) F.dir with H|H <;>
    exact G.star_fail hj F K h (mem_seams.mp H)
end

section

theorem HighThird.connected (G : HighThird X D s t) : components X D = 1 := by
  have := G.positive_components
  by_contra hn
  have hj : 2 ≤ components X D := by omega
  have := G.few_components
  have := G.isolated_lt G.has_hub
  have := G.not_six hj
  have := G.hub_edges
  exact hn (G.ray_of_two ⟨hj,by omega,by omega⟩).one_component
end

section
lemma Top.cover_free (G : Top X D s) (hh : 4 ≤ (hubs X D).card)
    (B : Base (active X D) a b) (h : Spin e a x b)
    (H : VertexCoverD (spine X D) D {x,a,b}) :
    ∃ u ∈ tipsD X D, dist u x = D ∧ dist u a ≤ s ∧ dist u b ≤ s ∧ dist a x ≤ s := by
  let A : Finset Pt := {x,a,b}
  have hc : A.card = 3 := by simp [A,h.ab.symm,h.bc,h.ac]
  have hj := G.positive_components
  have sub : A ⊆ spine X D := by
    have h₁ : VertexCoverD (spine X D) D (A ∩ spine X D) := by
      intro u v hu hv huv
      exact (H hu hv huv).imp (fun k => mem_inter.mpr ⟨k,hu⟩) (fun k => mem_inter.mpr ⟨k,hv⟩)
    have := G.spine_cover inter_subset_right h₁
    have he := eq_of_subset_of_card_le (inter_subset_left (s₁:=A) (s₂:=spine X D)) (by omega)
    exact inter_eq_left.mp he
  have h₀ := G.missed_hubs sub H
  have h₁ := G.spine_cover sub H
  have hm := mult_nonzero G.pos (show a ∈ ({a,b} : Finset Pt) by simp)
    (show b ∈ ({a,b} : Finset Pt) by simp) (G.base_pin B)
  have hn : distMult A D = distMult {a,b} D +
      ((if dist x a = D then 1 else 0) + if dist x b = D then 1 else 0) := by
    unfold A
    rw [mult_insert_sum (by simp [h.ab.symm,h.bc]) G.pos]
    rw [sum_insert (by simp [h.ac]),sum_singleton]
  have h₂ := card_sdiff_add_card_inter (hubs X D) A
  have h₃ : hubs X D ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hx : x ∈ hubs X D :=
    (mem_inter.mp (h₃.symm ▸ (show x ∈ A by simp [A]) : x ∈ hubs X D ∩ A)).1
  have hxa : dist x a ≠ D := by intro k;rw [if_pos k] at hn;omega
  have hxb : dist x b ≠ D := by intro k;rw [if_pos k] at hn;omega
  have hsub : ¬ shell X x D ⊆ hubs X D \ A := fun k => by
    have := card_le_card k
    have := (mem_heavy.mp hx).2
    omega
  obtain ⟨u,hu,hnu⟩ := not_subset.mp hsub
  obtain ⟨hu,hxu⟩ := mem_shell.mp hu
  have xf := active_sub (hubs_pin hx)
  have hux := (dist_comm _ _).trans hxu
  have ht : u ∈ tipsD X D := by
    refine mem_sdiff.mpr ⟨mem_pin hu xf hux,fun k => hnu (mem_sdiff.mpr ⟨k,?_⟩)⟩
    simp only [A,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact (ne_of_length hxu G.pos) rfl
    · exact hxa hxu
    exact hxb hxu
  exact ⟨u,ht,hux,G.cap _ hu _ (active_sub B.left) fun k =>
    h.ab.symm (tipsD_unique ht xf (active_sub B.left) hux k),
    G.cap _ hu _ (active_sub B.right) fun k =>
      h.bc (tipsD_unique ht xf (active_sub B.right) hux k),
    G.cap _ (active_sub B.left) _ xf fun k => hxa ((dist_comm _ _).trans k)⟩
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma obstacle_cover (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (hza : dist z a = s) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) (hx : x ∈ active X D) (h : Spin e a x b)
    (hzx : dist z x = s) :
    VertexCoverD (spine X D) D {x,a,b} := by
  have aux {u : Pt} (hu : u ∈ spine X D) (hk : Spin e a u b) : u = x := by
    by_contra hn
    have hzu := G.obstacle_pin S hz B (G.lt.le.trans_eq hza.symm) hb he hs (spine_sub hu) hk
    have hh : ({a,u,x} : Finset Pt) ⊆ shell (active X D) z s := by
      rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_shell.mpr ⟨B.left,hza⟩,mem_shell.mpr ⟨spine_sub hu,hzu⟩,mem_shell.mpr ⟨hx,hzx⟩⟩
    have hi := (card_le_card hh).trans (G.rest_two (last_rest hz))
    simp [hn,h.ab,hk.ab] at hi
  intro u v hu hv huv
  by_contra! hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  rcases G.held.spin_or he B.left B.right (spine_sub hu) B.ne (Ne.symm hn.1.2.1) (Ne.symm hn.1.2.2) with k|k
  · exact hn.2.1 (aux hv (spin_neg.mp (B.cross (G.pin_base (spine_X hu) (spine_X hv) huv)
      (by simpa using he : (-e)^2=1) k.rev (Ne.symm hn.2.2.1) (Ne.symm hn.2.2.2))))
  exact hn.1.1 (aux hu k)

lemma path_opposite (S : ShortFan X D t) (hh : 4 ≤ (hubs X D).card) :
    OppositeShort X D s t := by
  intro z a b hz B hza
  by_contra! hb
  have hzb := (G.cap_t (last_X hz) (active_sub B.right)
    ((G.rest_limit (last_rest hz) (active_sub B.right)).lt_of_ne
      (G.no_both (last_rest hz) (active_sub B.left) (active_sub B.right) (G.base_pin B) hza))).antisymm hb
  obtain ⟨e,he,hs⟩ := dir_of_ne (G.not_turned hz (active_sub B.left) (active_sub B.right)
    (G.base_pin B) hza hzb)
  have ha := G.lt.le.trans_eq hza.symm
  obtain ⟨x,hx,h,hzx⟩ := G.has_obstacle S hz B ha hb he hs
  obtain ⟨u,hu,hux,hua,hub,hax⟩ := G.cover_free hh B h (G.obstacle_cover S hz B hza hb he hs hx h hzx)
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) (active_sub hx) hs h
  have H := G.wide G.wide_t_sq (active_sub B.left) (active_sub B.right) ha hb he h₁ h₂ hs
  have h₀ := active_sub (sdiff_subset hu)
  exact G.small_center H (active_sub B.left) h₀ hza hzx hb hax
    (G.rest_limit (last_rest hz) h₀) hux hua hub

end HighThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma Top.path_pair (T : Top X D s) (hs : s ≤ 0.793*D)
    (ha : a ∈ hubs X D) (hb : b ∈ hubs X D) (hab : dist a b = D) :
    0.917*D ≤ widthD X D a + widthD X D b := by
  obtain ⟨c,F⟩ := T.another_end ha (T.hub_visible hb hab)
  obtain ⟨d,K⟩ := T.another_end hb (T.hub_visible ha ((dist_comm _ _).trans hab))
  have h : 0.8965 < cos 0.4585 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.4585) (by norm_num)]
  have hh : 0.4585 ≤ (fanAngle (active X D) a+fanAngle (active X D) b)/2 := by
    by_contra! k
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith only [F.angles.1,K.angles.1])
      (by linarith only [pi_gt_three]) k.le
    linarith only [F.pair_ratio K,mul_lt_mul_of_pos_left (h.trans_le hc) T.pos,hs]
  unfold widthD
  linarith only [mul_le_mul_of_nonneg_left hh T.pos.le]

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma hub_leaf (hh : 4 ≤ (hubs X D).card) (ha : a ∈ hubs X D) : (shell (hubs X D) a D).Nonempty := by
  have hj := G.connected
  have he := mult_add ha G.pos
  rw [shell_erase G.pos] at he
  have hi := G.hub_edges
  by_cases h : ((hubs X D).erase a).Nonempty
  · have := G.toBad.forest.strict G.pos ((erase_subset _ _).trans hubs_X) h
    have := card_erase_add_one ha
    exact card_pos.mp (by omega)
  have hs := card_erase_add_one ha
  rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hs
  omega

lemma path_ends (hh : 4 ≤ (hubs X D).card) :
    ∃ a ∈ hubs X D, ∃ b ∈ (hubs X D).erase a, dist a b = D ∧
      0 < distMult (((hubs X D).erase a).erase b) D := by
  obtain ⟨a,ha,hs⟩ := G.toBad.forest _ hubs_X G.has_hub
  obtain ⟨b,hb⟩ := G.hub_leaf hh ha
  obtain ⟨hb,hab⟩ := mem_shell.mp hb
  have h₀ := ne_of_length hab G.pos
  have h₁ := mem_erase.mpr ⟨h₀.symm,hb⟩
  refine ⟨a,ha,b,h₁,hab,?_⟩
  have e := mult_add ha G.pos
  have e' := mult_add h₁ G.pos
  rw [shell_erase G.pos] at e e'
  have k : shell ((hubs X D).erase a) b D ⊆ (shell (hubs X D) b D).erase a := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp (shell_sub hx)).1,shell_mono (erase_subset _ _) hx⟩
  have := card_le_card k
  have := card_erase_add_one (show a ∈ shell (hubs X D) b D from
    mem_shell.mpr ⟨ha,(dist_comm _ _).trans hab⟩)
  have := G.hubs_two b
  have := G.connected
  have := G.hub_edges
  omega

lemma path_floor (hh : 4 ≤ (hubs X D).card) : 0.793*D < s := by
  by_contra! hs
  obtain ⟨a,ha,b,hb,hab,k⟩ := G.path_ends hh
  have h₁ := G.path_pair hs ha (mem_erase.mp hb).2 hab
  have h₂ : 0.917*D ≤ ∑ x ∈ ((hubs X D).erase a).erase b, widthD X D x := by
    by_contra! hn
    apply k.ne'
    apply empty_mult G.pos
    intro u hu v hv huv
    have he := G.path_pair hs (mem_erase.mp (mem_erase.mp hu).2).2
      (mem_erase.mp (mem_erase.mp hv).2).2 huv
    have hk := single_le_sum (f:=widthD X D) (fun x _ => widthD_nonneg x G.pos)
      (mem_erase.mpr ⟨(ne_of_length huv G.pos).symm,hv⟩)
    rw [← sum_erase_add _ _ hu] at hn
    linarith only [he,hk,hn]
  have hc : 0.793 < cos 0.654 := by
    linarith only [cos_quarter_est (by norm_num : (0:ℝ) ≤ 0.654) (by norm_num)]
  have h := G.span_floor (by norm_num : (0:ℝ) ≤ 0.654) (by linarith only [pi_gt_three])
    (by linarith only [hs,mul_lt_mul_of_pos_left hc G.pos])
  rw [G.connected,Nat.cast_one,← sum_erase_add _ _ ha,← sum_erase_add _ _ hb] at h
  linarith only [h,h₁,h₂,mul_lt_mul_of_pos_right pi_lt_d20 G.pos,G.pos]

end HighThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma HighThird.path_ray (G : HighThird X D s t) (hh : 4 ≤ (hubs X D).card) :
    LocalRay X D s t := by
  have S := G.short_fans (by rw [G.spine_size,G.connected];omega)
  have R := G.path_opposite S hh
  exact ⟨G,fun _ _ _ _ _ _ _ _ => ⟨S,fun _ => .inr ⟨G.connected,by
    linarith only [G.path_floor hh,G.pos]⟩⟩,R,fun _ _ _ _ _ _ hz hx => G.two_partner S R hz hx⟩

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma needs_claim : (claims X D s t).Nonempty := by
  have := G.basic
  have := G.connected
  exact card_pos.mp (by omega)

lemma path_count :
    1 + 2*(zeroT X X D s t).card + (oneT X X D s t).card + lostMiddle X D s t ≤
        (claims X D s t).card ∧
    (claims X D s t).card + 2 ≤ (hubs X D).card ∧ (hubs X D).card ≤ 5 := by
  have := G.connected
  have := G.basic
  have := G.claim_small G.needs_claim
  have := G.hub_edges
  have := G.isolated_lt G.has_hub
  obtain ⟨A,ha,hc,H⟩ := G.three_cover
  have := G.spine_cover ha H
  omega

end LocalRay
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma PairedGap.apex (J : PairedGap D s b c u v) (h : dist a b = dist a c)
    (ha : dist a b ≤ s) (hu : dist a u = D)
    (hs : 0.793*D ≤ s) (ht : 0.58*D ≤ t) (hk : 5*s < 7*t) :
    dist a b < t := by
  obtain ⟨F,hp⟩ := positive_axis J.ne u
  obtain ⟨k,_,_,_,h₀,h₁,h₂⟩ := J.coordinates F
  have h₃ := F.metric a b
  have h₄ := F.metric a u
  rw [F.midpoint J.ne h,F.left,F.start] at h₃
  rw [hu,F.midpoint J.ne h] at h₄
  have hd := J.pos.trans J.gap
  have hy : 0.68*D ≤ F.v u := le_of_sq_le_sq (by
    linarith only [h₂,(sq_le_sq₀ (by positivity) J.pos.le).mpr hs,sq_nonneg D]) hp
  have hz : F.v a ≤ D := le_of_sq_le_sq (by
    linarith only [h₃,sq_cap (ha.trans J.gap.le),sq_nonneg (dist b c)]) hd.le
  have hv : -0.32*D ≤ F.v a := by
    have h' : F.v u - F.v a ≤ D := le_of_sq_le_sq
      (by linarith only [h₄,sq_nonneg (F.u u)]) hd.le
    linarith only [h',hy]
  have hw : F.v a ≤ 0.32*D := by
    by_contra! hm
    have hv' : 0.75*D^2 ≤ (F.v u - F.v a)^2 := by
      linarith only [h₄,sq_cap (J.pq.trans J.gap.le),congrArg (fun w : ℝ => w^2) h₀]
    have hu' : F.v u ≤ D := le_of_sq_le_sq (by
      linarith only [h₁,(sq_lt_sq₀ J.pos.le hd.le).mpr J.gap,sq_nonneg (dist b c/2-F.u u)]) hd.le
    by_cases hh : F.v u ≤ F.v a
    · linarith only [hv',mul_nonneg (sub_nonneg.mpr hh)
        (show 0 ≤ 0.32*D-(F.v a-F.v u) by linarith only [hy,hz]),
        mul_le_mul_of_nonneg_right (show F.v a - F.v u ≤ 0.32*D by linarith only [hy,hz]) hd.le,
        sq_pos_of_pos hd]
    have hh' : 0.86*D ≤ F.v u-F.v a := le_of_sq_le_sq
      (by linarith only [hv',sq_nonneg D]) (sub_nonneg.mpr (le_of_not_ge hh))
    linarith only [hh',hu',hm,hd]
  have he : 0 < t := by linarith only [ht,hd]
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  linarith only [h₃,sq_cap J.ab,(sq_lt_sq₀ (by have := J.pos;positivity) (by positivity)).mpr hk,
    mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 0.32*D+F.v a by linarith only [hv]),
    (sq_le_sq₀ (by positivity) he.le).mpr ht,sq_pos_of_pos hd]

namespace FullClaim
variable (F : FullClaim X D s t a u v b c z w) (G : LocalRay X D s t)
include F G

lemma trapezoid_path : PairedGap D s b c u v := by
  have hbc : dist b c ≤ s := F.cap _ F.L.xc _ F.R.xc
    (G.no_pentagon F.L.xc F.R.xc F.xc F.xu F.xa ·
      ((dist_comm _ _).trans F.R.ac) F.R.ab F.ua F.L.ac)
  exact ⟨G.positive,G.gap,fun h => G.lt.ne ((F.local_zc G).symm.trans (h ▸ F.L.zc)),
    (dist_comm _ _).trans F.L.ac,(dist_comm _ _).trans F.R.ac,
    (dist_comm _ _).trans (F.swap.local_uc G),(dist_comm _ _).trans (F.local_uc G),hbc,F.ac⟩

lemma small_apex (hh : 4 ≤ (hubs X D).card) : dist a b < t :=
  (F.trapezoid_path G).apex (F.local_chords G).symm F.L.cap_bc F.ua
    (G.path_floor hh).le G.t_floor.le G.tight_t

end FullClaim
end
end

end
end Erdos132.First
