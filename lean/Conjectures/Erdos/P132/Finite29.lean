import Mathlib
import Conjectures.Erdos.P132.Finite28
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
lemma lowCost_le (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCost X D s t e a u ≤ 4 := by
  have eq := lowCost_eq X D s t e a u
  by_cases h : lowChange X D s t e a u
  case neg => have le := lowSide_small h;omega
  by_cases k : lowChange X D s t (-e) u a
  case neg => have le := lowSide_small k;rw [lowSide_rev] at le;omega
  have H := h.gift k
  have K := k.gift (by simpa using h)
  simp [flagN,H,K] at eq
  have g := lowSide_three X D s t e a u
  omega

lemma lowCost_single (h : 0 < (lowSide X D s t e u a).card) :
    lowCost X D s t e a u ≤ 2 := by
  have h₁ : ¬lowChange X D s t e a u := fun k => h.ne' k.absent
  have h₂ : ¬lowChange X D s t (-e) u a := by
    intro k
    have hh := k.absent
    rw [lowSide_rev] at hh
    exact h.ne' hh
  have le := lowSide_single h₁ h₂
  have eq := lowCost_eq X D s t e a u
  omega

def lowReserve (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  4 - lowCost X D s t e a u - lowCost X D s t e u a

lemma lowReserve_rev (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowReserve X D s t e u a = lowReserve X D s t e a u := by
  unfold lowReserve
  omega

lemma lowReserve_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowReserve X D s t (-e) a u = lowReserve X D s t e a u := by
  rw [lowReserve,lowCost_rev,lowCost_rev,← lowReserve_rev X D s t e,lowReserve]

lemma lowReserve_eq (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCost X D s t e a u + lowCost X D s t e u a + lowReserve X D s t e a u = 4 := by
  have hl := lowCost_le X D s t e a u
  have hr := lowCost_le X D s t e u a
  have cl := lowCost_eq X D s t e a u
  have cr := lowCost_eq X D s t e u a
  unfold lowReserve
  by_cases l : 0 < (lowSide X D s t e a u).card
  · by_cases r : 0 < (lowSide X D s t e u a).card
    · have L := lowCost_single l
      have R := lowCost_single r
      omega
    omega
  omega
end

section
lemma bases_swap (C : Finset Pt) (g : Pt × Pt → ℕ) :
    (∑ o ∈ bases C, g o.swap) = ∑ o ∈ bases C, g o := by
  have eq : (bases C).image Prod.swap = bases C := by
    ext m
    simp only [mem_swap_image,mem_bases]
    exact ⟨fun h => h.flip,fun h => h.flip⟩
  calc
    _ = ∑ o ∈ (bases C).image Prod.swap, g o := (sum_image Prod.swap_injective.injOn).symm
    _ = _ := by rw [eq]

def lowBurn (X : Finset Pt) (D s t : ℝ) := (solos X D s).filter (lowSpent X D s t)
def lowKeep (X : Finset Pt) (D s t : ℝ) :=
  (solos X D s).filter fun z => (∃ a, LowSeat X D s t a z) ∧ ¬lowSpent X D s t z

def lowCoins (X : Finset Pt) (D s t : ℝ) := lowBurn X D s t ∪ lowKeep X D s t
def lowIdle (X : Finset Pt) (D s t : ℝ) := solos X D s \ lowCoins X D s t

@[simp] lemma mem_lowBurn : z ∈ lowBurn X D s t ↔ lowSpent X D s t z := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨e,a,u,w,P⟩ := h
  exact P.solo

@[simp] lemma mem_lowCoins : z ∈ lowCoins X D s t ↔ lowSpent X D s t z ∨
    ∃ a, LowSeat X D s t a z := by
  rw [lowCoins,mem_union,mem_lowBurn,lowKeep,mem_filter]
  by_cases h : lowSpent X D s t z
  · simp [h]
  simp only [h,false_or,not_false_eq_true,and_true]
  exact ⟨And.right,fun k => ⟨by obtain ⟨a,Z⟩ := k;exact Z.solo,k⟩⟩

lemma coins_sub : lowCoins X D s t ⊆ solos X D s :=
  union_subset (filter_subset ..) (filter_subset ..)

lemma coins_card (X : Finset Pt) (D s t : ℝ) :
    (lowCoins X D s t).card = (lowBurn X D s t).card + (lowKeep X D s t).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.2 (mem_lowBurn.mp h)

lemma idle_card (X : Finset Pt) (D s t : ℝ) :
    (lowIdle X D s t).card + (lowCoins X D s t).card = (solos X D s).card :=
  card_sdiff_add_card_eq_card coins_sub

lemma gift_count (X : Finset Pt) (D s t e : ℝ) :
    (∑ m ∈ bases (active X D), flagN (lowGift X D s t e m.1 m.2)) ≤
      (lowKeep X D s t).card := by
  rw [flags_card _ (fun m : Pt × Pt => lowGift X D s t e m.1 m.2)]
  apply relation_bound (fun m z => LowSeat X D s t m.1 z ∧
    Tip (active X D) e m.1 m.2)
  · intro m hm
    obtain ⟨z,w,K,Z,h⟩ := (mem_filter.mp hm).2
    exact ⟨z,mem_filter.mpr ⟨Z.solo,⟨_,Z⟩,h⟩,Z,K.seat_last Z⟩
  rintro ⟨a,u⟩ _ ⟨b,v⟩ _ z _ ⟨Z,U⟩ ⟨W,V⟩
  have h : a = b := Z.only W.xa W.za
  subst b
  exact Prod.ext rfl (U.unique V)

lemma gift_pair (X : Finset Pt) (D s t e : ℝ) :
    2 * (∑ m ∈ bases (active X D), (lowSide X D s t e m.1 m.2).card) ≤
      (∑ m ∈ bases (active X D), lowCost X D s t e m.1 m.2) +
      2 * (lowKeep X D s t).card := by
  have h := gift_count X D s t e
  have k := gift_count X D s t (-e)
  rw [← bases_swap _ (fun m => flagN (lowGift X D s t (-e) m.1 m.2))] at k
  simp only [mul_sum,lowCost_eq,sum_add_distrib]
  change (∑ m ∈ bases (active X D), flagN (lowGift X D s t (-e) m.2 m.1)) ≤ _ at k
  omega
end

section
def lowRemain (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ bases (active X D), lowReserve X D s t e m.1 m.2

lemma LowThird.reserve_sum (G : LowThird X D s t) (e : ℝ) :
    2 * (∑ m ∈ bases (active X D), lowCost X D s t e m.1 m.2) +
      lowRemain X D s t e = 8 * distMult X D := by
  have h := sum_congr (rfl : bases (active X D) = bases (active X D))
    (fun m _ => lowReserve_eq X D s t e m.1 m.2)
  have k := bases_swap (active X D) (fun m => lowCost X D s t e m.1 m.2)
  change (∑ m ∈ bases (active X D), lowCost X D s t e m.2 m.1) = _ at k
  simp only [sum_add_distrib,k,sum_const,smul_eq_mul] at h
  have heq : (bases (active X D)).card = 2*distMult X D := by
    rw [G.pin_edges,links_twice _ G.pos,active_eq]
  unfold lowRemain
  omega

def lowInside (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  (lowSide X D s t e a u).filter fun m => m.1 ∈ lastLayer X D s ∨ m.2 ∈ lastLayer X D s

lemma LowThird.frame_side (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    (lowInside X D s t e a u).card + flagN ((u,a) ∈ pinFrames X D s t e) ≤
      (lowSide X D s t e a u).card := by
  have sub : lowInside X D s t e a u ⊆ lowSide X D s t e a u := filter_subset ..
  by_cases h : (u,a) ∈ pinFrames X D s t e
  · rw [flagN_of h]
    apply Nat.succ_le_of_lt
    apply card_lt_card
    refine ⟨sub,fun k => ?_⟩
    obtain ⟨hb,hf⟩ := mem_inter.mp h
    obtain ⟨z,w,F⟩ := mem_frameBases.mp hf
    have he := (F.low_row G (mem_bases.mp hb).flip).entry F.first.left F.last.right
    have hm : (z,w) ∈ lowSide X D s t e a u := mem_lowSide.mpr he
    exact (mem_filter.mp (k hm)).2.elim (outer_disjoint_last F.first.left)
      (outer_disjoint_last F.last.right)
  rw [flagN_off h,add_zero]
  exact card_le_card sub

lemma LowThird.frame_side_sum (G : LowThird X D s t) (e : ℝ) :
    (∑ m ∈ bases (active X D), (lowInside X D s t e m.1 m.2).card) +
      (pinFrames X D s t e).card ≤
      ∑ m ∈ bases (active X D), (lowSide X D s t e m.1 m.2).card := by
  have k := bases_swap (active X D) (fun m => flagN (m ∈ pinFrames X D s t e))
  rw [flags_card _ (fun m => m ∈ pinFrames X D s t e),flag_filter (show pinFrames X D s t e ⊆ bases (active X D) from
    inter_subset_left)] at k
  rw [← k,← sum_add_distrib]
  exact sum_le_sum fun m _ => G.frame_side e m.1 m.2

lemma LowThird.frame_reserve (G : LowThird X D s t) (e : ℝ) :
    4 * ((∑ m ∈ bases (active X D), (lowInside X D s t e m.1 m.2).card) +
      (pinFrames X D s t e).card) + lowRemain X D s t e ≤
        8 * distMult X D + 4 * (lowKeep X D s t).card := by
  have := G.frame_side_sum e
  have := gift_pair X D s t e
  have := G.reserve_sum e
  omega
end

section
def lowMet (X : Finset Pt) (D s t : ℝ) (z w : Pt) := ∃ e a u, LowRow X D s t e a u z w

lemma lowMet.rev (h : lowMet X D s t z w) : lowMet X D s t w z := by
  obtain ⟨e,a,u,K⟩ := h
  exact ⟨-e,u,a,K.rev⟩

lemma LowRow.met (K : LowRow X D s t e a u z w) : lowMet X D s t z w := ⟨e,a,u,K⟩

def lowPay (X : Finset Pt) (D s t : ℝ) :=
  (X ×ˢ X).filter fun m => lowMet X D s t m.1 m.2 ∧
    (m.1 ∈ lastLayer X D s ∨ m.2 ∈ lastLayer X D s)

lemma mem_lowPay : o ∈ lowPay X D s t ↔ lowMet X D s t o.1 o.2 ∧
    (o.1 ∈ lastLayer X D s ∨ o.2 ∈ lastLayer X D s) := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨⟨e,a,u,K⟩,_⟩ := h
  exact mem_product.mpr ⟨K.xz,K.xw⟩

def lowOver (X : Finset Pt) (D s t : ℝ) :=
  (X ×ˢ X).filter fun m => ∃ e a u, LowExtra X D s t e a u m.1 m.2

lemma LowExtra.over (P : LowExtra X D s t e a u z w) : (z,w) ∈ lowOver X D s t :=
  mem_filter.mpr ⟨mem_product.mpr ⟨P.xz,P.xw⟩,e,a,u,P⟩

lemma lowOver_size (X : Finset Pt) (D s t : ℝ) :
    (lowOver X D s t).card ≤ (lowBurn X D s t).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro m hm
    obtain ⟨e,a,u,P⟩ := (mem_filter.mp hm).2
    exact mem_lowBurn.mpr P.paid
  rintro ⟨z,w⟩ hm ⟨x,y⟩ hn h
  change z = x at h
  subst x
  obtain ⟨e,a,u,P⟩ := (mem_filter.mp hm).2
  obtain ⟨f,b,v,Q⟩ := (mem_filter.mp hn).2
  exact Prod.ext rfl (P.unique Q).2.2.2

lemma LowRow.parts (K : LowRow X D s t e a u z w) :
    LowEntry X D s t e a u z w ∨ (z,w) ∈ lowOver X D s t ∨ (w,z) ∈ lowOver X D s t := by
  by_cases h : dist z a = s → LowFirst X D s t e a u z
  · by_cases k : dist w u = s → LowFirst X D s t (-e) u a w
    · exact .inl ⟨K,h,k⟩
    push Not at k
    exact .inr (.inl (LowExtra.over ⟨K,k.1,k.2⟩))
  push Not at h
  exact .inr (.inr (LowExtra.over ⟨K.rev,h.1,by rw [neg_neg];exact h.2⟩))

def lowMain (X : Finset Pt) (D s t e : ℝ) :=
  (bases (active X D)).biUnion fun m => lowInside X D s t e m.1 m.2

lemma LowEntry.main (K : LowEntry X D s t e a u z w)
    (hz : z ∈ lastLayer X D s ∨ w ∈ lastLayer X D s) : (z,w) ∈ lowMain X D s t e :=
  mem_biUnion.mpr ⟨(a,u),mem_bases.mpr K.edge,mem_filter.mpr ⟨mem_lowSide.mpr K,hz⟩⟩

lemma lowPay_size (X : Finset Pt) (D s t : ℝ) (he : e^2 = 1) :
    (lowPay X D s t).card ≤ 2 * ((∑ m ∈ bases (active X D),
      (lowInside X D s t e m.1 m.2).card) + (lowBurn X D s t).card) := by
  let S := lowMain X D s t e ∪ lowOver X D s t
  have h : lowPay X D s t ⊆ S ∪ S.image Prod.swap := by
    rintro ⟨z,w⟩ hm
    obtain ⟨⟨f,a,u,K⟩,hz⟩ := mem_lowPay.mp hm
    rw [mem_union,mem_swap_image]
    rcases K.parts with F|P|Q
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans he.symm) with rfl|hf
      · exact .inl (mem_union_left _ (F.main hz))
      have G : LowEntry X D s t e u a w z := by simpa [hf] using F.flip
      exact .inr (mem_union_left _ (G.main hz.symm))
    · exact .inl (mem_union_right _ P)
    exact .inr (mem_union_right _ Q)
  have k := (card_le_card h).trans (card_union_le ..)
  rw [card_image_of_injective _ Prod.swap_injective] at k
  have b : S.card ≤ (∑ m ∈ bases (active X D),
      (lowInside X D s t e m.1 m.2).card) + (lowBurn X D s t).card :=
    (card_union_le ..).trans (Nat.add_le_add card_biUnion_le (lowOver_size X D s t))
  omega

lemma LowThird.pay_sum (G : LowThird X D s t) (he : e^2 = 1) :
    2 * (lowPay X D s t).card + 4 * (pinFrames X D s t e).card + lowRemain X D s t e ≤
      8 * distMult X D + 4 * (lowCoins X D s t).card := by
  have := G.frame_reserve e
  have := lowPay_size X D s t he
  rw [coins_card]
  omega
end

section
def lowOut (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (shell (outer X D s) z t).filter fun b => ¬lowMet X D s t z b

def lowRest (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  (shell (lastLayer X D s) z t).filter fun w => ¬lowMet X D s t z w

lemma mem_lowRest : w ∈ lowRest X D s t z ↔
    w ∈ lastLayer X D s ∧ dist z w = t ∧ ¬lowMet X D s t z w := by
  rw [lowRest,mem_filter,mem_shell,and_assoc]

lemma mem_lowOut : b ∈ lowOut X D s t z ↔
    b ∈ outer X D s ∧ dist z b = t ∧ ¬lowMet X D s t z b := by
  rw [lowOut,mem_filter,mem_shell,and_assoc]

lemma lowRest_sub : lowRest X D s t z ⊆ lastLayer X D s := (filter_subset ..).trans shell_sub
lemma lowOut_sub : lowOut X D s t z ⊆ outer X D s := (filter_subset ..).trans shell_sub

lemma lowRest_rev (hz : z ∈ lastLayer X D s) (h : w ∈ lowRest X D s t z) :
    z ∈ lowRest X D s t w :=
  mem_lowRest.mpr ⟨hz,(dist_comm ..).trans (mem_lowRest.mp h).2.1,
    fun k => (mem_lowRest.mp h).2.2 k.rev⟩

lemma LowThird.nonlink (G : LowThird X D s t) (hz : z ∈ lastLayer X D s)
    (h : w ∈ lowRest X D s t z) (B : Base (active X D) a u) (hza : dist z a = s) :
    dist w u ≤ t := by
  obtain ⟨hw,hzw,hh⟩ := mem_lowRest.mp h
  apply G.cap_t (last_X hw) (active_sub B.right)
  apply (G.rest_limit (last_rest hw) (active_sub B.right)).lt_of_ne
  intro hi
  obtain ⟨e,K⟩ := G.link_sign B hz hw hza hi hzw
  exact hh K.row.met

lemma LowThird.local_of (G : LowThird X D s t) (hz : z ∈ singleEnd X D s)
    (h : b ∈ lowOut X D s t z) : ∃ e a, LowLocal X D s t e a b z := by
  obtain ⟨hb,k,hn⟩ := mem_lowOut.mp h
  obtain ⟨e,a,F⟩ := G.tap hz hb k
  rcases F.select with H|⟨u,K⟩
  · exact ⟨e,a,H⟩
  exact (hn K.row.met).elim

lemma LowLocal.idle (F : LowLocal X D s t e a b z) : z ∈ lowIdle X D s t := by
  refine mem_sdiff.mpr ⟨F.solo,fun h => ?_⟩
  rcases mem_lowCoins.mp h with ⟨f,c,u,w,P⟩|⟨c,Z⟩
  · obtain rfl := F.only P.xa P.za
    exact F.lt.not_ge ((P.free.2 F.xb F.zb).symm.trans_le
      ((dist_comm ..).le.trans (F.short P.edge)))
  obtain rfl := F.only Z.xa Z.za
  obtain ⟨u,U,H⟩ := Z.both F.sign
  exact H.skew (F.near_all U)

lemma LowThird.coins_out (G : LowThird X D s t) (hz : z ∈ lowCoins X D s t) :
    lowOut X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b h
  obtain ⟨e,a,F⟩ := G.local_of (mem_sdiff.mp (coins_sub hz)).1 h
  exact (mem_sdiff.mp F.idle).2 hz

lemma LowThird.coins_rest (G : LowThird X D s t) (hz : z ∈ lowCoins X D s t) :
    lowRest X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w h
  obtain ⟨hw,k,_⟩ := mem_lowRest.mp h
  rcases mem_lowCoins.mp hz with ⟨e,a,u,x,P⟩|⟨a,Z⟩
  · exact G.lt.not_ge ((P.free.2 (last_X hw) k).symm.trans_le (G.nonlink P.hz h P.edge P.za))
  obtain ⟨u,B,l⟩ := Z.touch hw k
  exact G.lt.not_ge (l.symm.trans_le (G.nonlink Z.hz h B Z.za))
end

section

def lowExtreme (X : Finset Pt) (D s t : ℝ) (x : Pt) : Prop :=
  ∀ ⦃z⦄, z ∈ lastLayer X D s → x ∈ lowRest X D s t z →
    ∀ ⦃a⦄, a ∈ lowRest X D s t z → ∀ ⦃b⦄, b ∈ lowRest X D s t z →
    ∀ ⦃e⦄, MidRay e z a x b → False

def lowShare (X : Finset Pt) (D s t : ℝ) (x : Pt) :=
  if lowExtreme X D s t x then min 2 (lowRest X D s t x).card
    else 2 * flagN (0 < (lowRest X D s t x).card)

lemma lowShare_le (X : Finset Pt) (D s t : ℝ) (x : Pt) : lowShare X D s t x ≤ 2 := by
  unfold lowShare flagN
  split_ifs <;> omega

lemma lowShare_empty (h : lowRest X D s t x = ∅) : lowShare X D s t x = 0 := by
  simp [lowShare,h,flagN]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma single_extreme (hy : x ∈ singleEnd X D s) : lowExtreme X D s t x := by
  intro z hz hx a ha b hb e H
  have hza := (mem_lowRest.mp ha).2.1
  have hzx := (mem_lowRest.mp hx).2.1
  have hzb := (mem_lowRest.mp hb).2.1
  obtain ⟨u,hu,hxu⟩ := G.single_contact hy
  have hv := linked_sub hu
  have h₁ := G.rest_limit (last_rest (lowRest_sub ha)) (active_sub hv)
  have h₂ := G.rest_limit (last_rest (lowRest_sub hb)) (active_sub hv)
  rw [dist_comm] at h₁ h₂ hxu
  have hn := (active_ne_rest hv (last_rest hz)).symm
  have hl := G.rest_limit (last_rest hz) (active_sub hv)
  have h := H.support G.tpos hza.ge hzb.ge hzx.le hn hl hxu.ge h₁ h₂
  exact H.circle G.tpos hza hzb hzx hn hl hxu
    (G.next (active_sub hv) (last_X (lowRest_sub ha)) h₁ h.1)
    (G.next (active_sub hv) (last_X (lowRest_sub hb)) h₂ h.2)

lemma residual_extreme (h : 1 < (lowRest X D s t x).card) : lowExtreme X D s t x := by
  intro z hz hx a ha b hb e H
  obtain ⟨u,hu,hn⟩ := exists_mem_ne h z
  have ht := (dist_comm ..).trans (mem_lowRest.mp hu).2.1
  have k := H.support G.tpos (mem_lowRest.mp ha).2.1.ge (mem_lowRest.mp hb).2.1.ge
    (mem_lowRest.mp hx).2.1.le hn.symm (G.last_diam hz (lowRest_sub hu)) ht.ge
    (G.last_diam (lowRest_sub hu) (lowRest_sub ha)) (G.last_diam (lowRest_sub hu) (lowRest_sub hb))
  exact k.1.not_ge (G.last_diam (lowRest_sub hu) (lowRest_sub ha))

lemma residual_two (hz : z ∈ lastLayer X D s) :
    ((lowRest X D s t z).filter (lowExtreme X D s t)).card ≤ 2 := by
  apply rays_two G.tpos (fun _ h => (mem_lowRest.mp (mem_filter.mp h).1).2.1)
    (fun _ h _ k => by linarith only [sq_cap (G.last_diam (lowRest_sub (mem_filter.mp h).1)
      (lowRest_sub (mem_filter.mp k).1)),sq_nonneg t])
  intro a ha x hx b hb e H
  exact (mem_filter.mp hx).2 hz (mem_filter.mp hx).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 H

lemma residual_point (hz : z ∈ lastLayer X D s) :
    ((lowRest X D s t z).filter (lowExtreme X D s t)).card +
      (if lowExtreme X D s t z then 0 else (lowRest X D s t z).card) ≤ lowShare X D s t z := by
  have l := G.residual_two hz
  have k := card_le_card (filter_subset (lowExtreme X D s t) (lowRest X D s t z))
  unfold lowShare flagN
  by_cases h : lowExtreme X D s t z
  · rw [if_pos h,if_pos h]
    omega
  have hx := mt G.residual_extreme h
  rw [if_neg h,if_neg h]
  split <;> omega

end LowThird
end

section
lemma lowRest_sums (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, ((lowRest X D s t z).filter (lowExtreme X D s t)).card) =
      ∑ z ∈ lastLayer X D s, if lowExtreme X D s t z then (lowRest X D s t z).card else 0 := by
  let T := lastLayer X D s
  let P := lowExtreme X D s t
  have row (z : Pt) : ((lowRest X D s t z).filter P).card =
      ∑ w ∈ T, if P w then flagN (w ∈ lowRest X D s t z) else 0 := by
    rw [← sum_filter,flags_card,filter_mem_eq_inter]
    congr 1
    ext w
    simp only [mem_inter,mem_filter]
    constructor
    · exact fun h => ⟨⟨lowRest_sub h.1,h.2⟩,h.1⟩
    exact fun h => ⟨h.2,h.1.2⟩
  change (∑ z ∈ T, ((lowRest X D s t z).filter P).card) =
    ∑ z ∈ T, if P z then (lowRest X D s t z).card else 0
  simp only [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  by_cases h : P w
  · simp only [if_pos h]
    rw [← flag_filter (show lowRest X D s t w ⊆ T from lowRest_sub),← flags_card]
    apply sum_congr rfl
    intro z hz
    exact congrArg flagN (propext ⟨lowRest_rev hz,lowRest_rev hw⟩)
  simp [h]

lemma LowThird.residual_sum (G : LowThird X D s t) :
    (∑ z ∈ lastLayer X D s, (lowRest X D s t z).card) ≤
      ∑ z ∈ lastLayer X D s, lowShare X D s t z := by
  have h := sum_le_sum (s:=lastLayer X D s) fun _ hz => G.residual_point hz
  rw [sum_add_distrib,lowRest_sums,← sum_add_distrib] at h
  apply le_trans _ h
  apply sum_le_sum
  intro z hz
  by_cases hx : lowExtreme X D s t z <;> simp [hx]

def lowSheet (X : Finset Pt) (D s t : ℝ) (C : Finset Pt) :=
  (links (lastLayer X D s) C t).filter fun m => lowMet X D s t m.1 m.2

lemma mem_lowSheet : o ∈ lowSheet X D s t C ↔
    (o.1 ∈ lastLayer X D s ∧ o.2 ∈ C ∧ dist o.1 o.2 = t) ∧ lowMet X D s t o.1 o.2 := by
  rw [lowSheet,mem_filter,mem_links]

lemma sheet_sub : lowSheet X D s t C ⊆ lowPay X D s t :=
  fun _ h => mem_lowPay.mpr ⟨(mem_lowSheet.mp h).2,.inl (mem_lowSheet.mp h).1.1⟩

lemma sheet_card (X C : Finset Pt) (D s t : ℝ) :
    betweenCount (lastLayer X D s) C t = (lowSheet X D s t C).card +
      ∑ z ∈ lastLayer X D s, ((shell C z t).filter (fun w => ¬lowMet X D s t z w)).card := by
  have h : (lowSheet X D s t C).card = ∑ z ∈ lastLayer X D s,
      ((shell C z t).filter (lowMet X D s t z)).card := by
    simp only [lowSheet,links,shell,filter_filter,card_filter,sum_product]
  rw [h,← sum_add_distrib,betweenCount]
  apply sum_congr rfl
  intro z hz
  exact (card_filter_add_card_filter_not ..).symm

lemma sheet_sum (X : Finset Pt) (D s t : ℝ) :
    (lowSheet X D s t (lastLayer X D s)).card +
      2 * (lowSheet X D s t (outer X D s)).card ≤ (lowPay X D s t).card := by
  let A := lowSheet X D s t (lastLayer X D s)
  let B := lowSheet X D s t (outer X D s)
  let E := B.image Prod.swap
  have h : A ∪ (B ∪ E) ⊆ lowPay X D s t := by
    refine union_subset sheet_sub (union_subset sheet_sub ?_)
    intro o ho
    obtain ⟨h,k⟩ := mem_lowSheet.mp (mem_swap_image.mp ho)
    exact mem_lowPay.mpr ⟨k.rev,.inr h.1⟩
  have d : Disjoint B E := disjoint_left.mpr fun _ b c =>
    outer_disjoint_last (mem_lowSheet.mp b).1.2.1 (mem_lowSheet.mp (mem_swap_image.mp c)).1.1
  have g : Disjoint A (B ∪ E) := by
    apply disjoint_left.mpr
    intro m a h
    rcases mem_union.mp h with b|c
    · exact outer_disjoint_last (mem_lowSheet.mp b).1.2.1 (mem_lowSheet.mp a).1.2.1
    exact outer_disjoint_last (mem_lowSheet.mp (mem_swap_image.mp c)).1.2.1 (mem_lowSheet.mp a).1.1
  have eq : E.card = B.card := card_image_of_injective _ Prod.swap_injective
  have hh := card_le_card h
  rw [card_union_of_disjoint g,card_union_of_disjoint d,eq,← two_mul] at hh
  exact hh

lemma LowThird.unpaid (G : LowThird X D s t) :
    2*(distMult (lastLayer X D s) t + betweenCount (lastLayer X D s) (outer X D s) t) ≤
      (lowPay X D s t).card + (∑ z ∈ lastLayer X D s, lowShare X D s t z) +
        2*(∑ z ∈ lastLayer X D s, (lowOut X D s t z).card) := by
  have h := sheet_card X (lastLayer X D s) D s t
  rw [between_self _ G.tpos] at h
  have k := sheet_card X (outer X D s) D s t
  have r := G.residual_sum
  have i := sheet_sum X D s t
  unfold lowRest at r
  unfold lowOut
  omega
end

section
def lowNeed (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  lowShare X D s t z + 2 * (lowOut X D s t z).card - 2 * flagN (z ∈ lowIdle X D s t)
    - 4 * flagN (z ∈ unused X D s)

def lowTotal (X : Finset Pt) (D s t : ℝ) :=
  ∑ z ∈ lastLayer X D s, lowNeed X D s t z

lemma lowNeed_sum (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, lowShare X D s t z) +
    2 * (∑ z ∈ lastLayer X D s, (lowOut X D s t z).card) ≤
      lowTotal X D s t + 2 * (lowIdle X D s t).card + 4 * (unused X D s).card := by
  have h : lowIdle X D s t ⊆ lastLayer X D s := sdiff_subset.trans solo_last
  unfold lowTotal
  rw [← flag_filter h,← flag_filter (unused_last (X:=X) (D:=D) (s:=s))]
  rw [← flags_card,← flags_card,mul_sum,mul_sum,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  unfold lowNeed
  omega

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma single_bound (hz : z ∈ lastLayer X D s) :
    (shell (outer X D s) z s).card + flagN (z ∈ solos X D s) ≤
      2 * flagN (z ∈ singleEnd X D s) := by
  rcases last_cases hz with h|h
  · rw [flagN_of h]
    by_cases k : z ∈ solos X D s
    · rw [flagN_of k]
      have hi : ¬1 < (shell (outer X D s) z s).card :=
        fun t => (mem_sdiff.mp k).2 (G.heavy_last h t)
      omega
    rw [flagN_off k,add_zero]
    exact (card_le_card fun _ hx => mem_shell.mpr ⟨last_pin hz (outer_X (shell_sub hx))
      (mem_shell.mp hx).2,(mem_shell.mp hx).2⟩).trans (G.rest_two (last_rest hz))
  have he : shell (outer X D s) z s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact G.lt.not_ge ((mem_shell.mp hb).2.symm.trans_le (G.unused_le h (outer_X (shell_sub hb))))
  have hh : z ∉ solos X D s := fun k => single_not_unused (mem_sdiff.mp k).1 h
  rw [he,card_empty,flagN_off hh]
  exact Nat.zero_le _

lemma single_sum : distMult X s + (solos X D s).card ≤
    distMult (outer X D s) s + 2 * (singleEnd X D s).card := by
  have h := sum_le_sum (s:=lastLayer X D s) fun _ hz => G.single_bound hz
  rw [sum_add_distrib,← mul_sum,flags_card,flags_card,flag_filter solo_last,flag_filter single_last] at h
  rw [Third.last_split (D:=D) (s:=s) G.positive,G.last_zero,add_zero,add_assoc]
  exact Nat.add_le_add_left h _

lemma accounting (he : e^2 = 1) :
    8 + lowRemain X D s t e + 4*(shortJumps (outer X D s) e t).card +
      2*(vacantFrames X D s t e).card ≤
    2*(doubleFrames X D s t e).card + 2*lowTotal X D s t := by
  have a := G.single_sum
  have b := G.unpaid
  have c := G.pay_sum he
  have d := G.outer_budget he
  have i := lowNeed_sum X D s t
  have g := idle_card X D s t
  have h := last_card X D s
  rw [outer_card,last_parts] at h
  have j : components X D + distMult X D = (active X D).card :=
    Nat.sub_add_cancel (mult_bound G.pos G.bound)
  have k := G.many
  have l := G.many_t
  rw [Third.last_split (D:=D) (s:=s) G.tpos] at l
  omega

lemma coins_zero (hz : z ∈ lowCoins X D s t) : lowNeed X D s t z = 0 := by
  rw [lowNeed,G.coins_out hz,lowShare_empty (G.coins_rest hz),card_empty]
  omega

end LowThird
end

section
structure LowSlot (X : Finset Pt) (D s t e : ℝ) (a b u v z : Pt) : Prop
    extends LowThird X D s t where
  jump : Jump (outer X D s) e a b u v
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  za : dist z a = s
  side : Spin e a u z

lemma LowLocal.slot (F : LowLocal X D s t e a b z) :
    ∃ u v, LowSlot X D s t e a b u v z := by
  obtain ⟨u,v,J,_⟩ := F.near
  exact ⟨u,v,F.toLowThird,J,F.hz,F.va,F.za,F.near_all ((F.base_outer F.va).mp J.start.toBase)⟩

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma sign : e^2=1 := F.jump.edge.sign
lemma ha : a ∈ outer X D s := F.jump.edge.left
lemma hb : b ∈ outer X D s := F.jump.edge.right
lemma hu : u ∈ outer X D s := F.jump.other.left
lemma hv : v ∈ outer X D s := F.jump.other.right
lemma xa : a ∈ X := outer_X F.ha
lemma xb : b ∈ X := outer_X F.hb
lemma xu : u ∈ X := outer_X F.hu
lemma xv : v ∈ X := outer_X F.hv
lemma xz : z ∈ X := last_X F.hz
lemma rz : z ∈ rest X D := last_rest F.hz
lemma yz : z ∈ singleEnd X D s := F.hit_single F.hz F.xa F.za
lemma az : dist a z = s := (dist_comm ..).trans F.za
lemma base : Base (active X D) a u := (F.base_outer F.va).mp F.jump.start.toBase
lemma au : dist a u = D := F.base_pin F.base
lemma face : Spin e a b z := F.outer_trans F.ha F.xb F.xu F.xz F.jump.front F.side
lemma zu : dist z u < t := F.opposite F.hz F.base F.za
lemma all (B : Base (active X D) a p) : Spin e a p z :=
  F.before_tip ((F.tip_outer F.va).mp F.jump.start) F.xz F.side B

lemma no_seat (Z : LowSeat X D s t a z) : False := by
  obtain ⟨p,B,H⟩ := Z.both F.sign
  exact H.skew (F.all B)

lemma owned (hx : x ∈ X) (hzx : dist z x = s) (hn : a ≠ x) : b = x := by
  obtain ⟨f,H⟩ := F.join_s F.rz F.va (last_pin F.hz hx hzx) hn F.za hzx
  obtain ⟨p,q,J⟩ := F.join_jump H F.hz
  have k := F.all ((F.base_outer F.va).mp J.start.toBase)
  obtain rfl := k.sign_eq (H.side J) F.sign J.edge.sign
  exact F.jump.edge.unique J.edge

lemma solo (hn : dist z b ≠ s) : z ∈ solos X D s := by
  refine mem_sdiff.mpr ⟨F.yz,fun hh => ?_⟩
  have one (x : Pt) (hx : x ∈ X) (hxz : dist z x = s) : a = x := by
    by_contra k
    exact hn (by rwa [F.owned hx hxz k])
  obtain ⟨p,q,H⟩ := F.choose_join hh F.sign
  exact H.ne ((one _ H.ha H.za).symm.trans (one _ H.hb H.zb))

lemma out_eq (h : x ∈ lowOut X D s t z) : b = x := by
  obtain ⟨f,p,H⟩ := F.local_of F.yz h
  obtain rfl := H.only F.xa F.za
  obtain rfl := F.side.sign_eq (H.near_all F.base) F.sign H.sign
  exact F.jump.edge.unique H.edge

lemma out_le : (lowOut X D s t z).card ≤ 1 :=
  card_le_one.mpr fun _ h _ k => (F.out_eq h).symm.trans (F.out_eq k)

lemma out_zero (hn : dist z b ≠ t) : lowOut X D s t z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  exact hn (by rw [F.out_eq h];exact (mem_lowOut.mp h).2.1)

lemma hub_out (h : w ∈ lowRest X D s t z) : dist w u ≤ t :=
  F.nonlink F.hz h F.base F.za

lemma residual_dir (h : w ∈ lowRest X D s t z) : Spin e a w z := by
  obtain ⟨hw,hzw,_⟩ := mem_lowRest.mp h
  exact spin_neg.mp (F.side.rev.transport (sign_neg F.sign)
    (scale_reach F.pos F.positive F.gap F.tpos F.au F.az
      ((dist_comm ..).trans_le (F.rest_limit (last_rest hw) F.xa))
      ((dist_comm ..).trans_le (F.hub_out h)) hzw.ge (hzw.le.trans F.lt.le)))

lemma blocked (H : LowSlot X D s t e u v a b w) : False :=
  F.low.not_ge ((toward_lower F.pos F.positive F.gap F.au F.az H.az
    (by rw [show turn a u w = -turn u a w from turn_rev ..,mul_neg,neg_nonpos]
        have h := mul_pos F.side H.side
        rw [mul_mul_mul_comm,← sq,F.sign,one_mul] at h
        exact h.le)).trans (F.last_diam F.hz H.hz))

end LowSlot
end

section
lemma lens_held (hav : dist a v = s) (haz : dist a z = s) (hvw : dist v w = s)
    (haw : dist a w ≤ s) (hvz : dist v z ≤ s) : Held ({a,v,w,z} : Finset Pt) := by
  have A : ∀ p ∈ ({a,v,w,z} : Finset Pt), dist p a ≤ s := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · rw [dist_self];exact dist_nonneg.trans_eq haz
    · exact (dist_comm ..).trans hav |>.le
    · exact (dist_comm ..).trans_le haw
    exact ((dist_comm ..).trans haz).le
  have V : ∀ p ∈ ({a,v,w,z} : Finset Pt), dist p v ≤ s := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact hav.le
    · rw [dist_self];exact dist_nonneg.trans_eq haz
    · exact ((dist_comm ..).trans hvw).le
    exact (dist_comm ..).trans_le hvz
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨v,by rw [hav];exact V⟩
  · exact ⟨a,by rw [dist_comm p a,hav];exact A⟩
  · exact ⟨v,by rw [dist_comm p v,hvw];exact V⟩
  exact ⟨a,by rw [dist_comm p a,haz];exact A⟩

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma marked_dir (h : dist a v = s) : Spin e a z v := by
  apply spin_radius F.face F.jump.back F.sign (F.az.trans h.symm)
  rw [dist_comm b z]
  rcases mem_union.mp F.hb with hv|hr
  · rw [F.outer_D hv F.jump.finish.toBase]
    exact (F.rest_limit F.rz F.xb).trans_lt F.gap
  rw [(F.inner_mate hr F.jump.finish.toBase).2]
  exact (F.last_limit F.hz (inner_rest hr)).trans_lt F.lt

lemma marked_hit (h : dist a v = s) (hw : w ∈ lowRest X D s t z) : dist w v = s := by
  have k := F.marked_dir h
  have r := F.residual_dir hw
  have hw' := lowRest_sub hw
  have l := F.outer_trans F.ha (last_X hw') F.xz F.xv r k
  have hh := ray_order (sign_neg F.sign) k.rev r.rev l.rev (F.az.trans h.symm)
  rw [(mem_lowRest.mp hw).2.1,dist_comm v w] at hh
  exact F.next (last_X hw') F.xv (F.rest_limit (last_rest hw') F.xv) hh

lemma marked_cross (h : dist a v = s) (hw : w ∈ lowRest X D s t z) :
    Spin e v w z := by
  have H := lens_held h F.az ((dist_comm ..).trans (F.marked_hit h hw))
    ((dist_comm ..).trans_le (F.rest_limit (last_rest (lowRest_sub hw)) F.xa))
    ((dist_comm ..).trans_le (F.rest_limit F.rz F.xv))
  exact (H.mid_spin (by simp) (by simp) (by simp) (by simp)
    (F.residual_dir hw) (F.marked_dir h)).rot.rot

lemma marked_one (h : dist a v = s) : (lowRest X D s t z).card ≤ 1 := by
  apply card_le_one.mpr
  intro w hw x hx
  have r := F.marked_cross h hw
  have k := F.marked_cross h hx
  apply eq_of_radii_on_side r.ac
  · rw [dist_comm v w,dist_comm v x,F.marked_hit h hw,F.marked_hit h hx]
  · exact (mem_lowRest.mp hw).2.1.trans (mem_lowRest.mp hx).2.1.symm
  have hp := mul_pos r.rev k.rev
  rw [mul_mul_mul_comm,← sq,sign_neg F.sign,one_mul] at hp
  exact hp.le

lemma marked_short (h : dist a v = s) (hw : w ∈ lowRest X D s t z) : dist z b ≤ t := by
  have H := lowRest_sub hw
  have hv := last_pin H F.xv (F.marked_hit h hw)
  have B := (F.base_outer hv).mp F.jump.end_right.toBase
  exact F.nonlink H (lowRest_rev F.hz hw) B (F.marked_hit h hw)

lemma marked_mate (h : dist a v = s) (hw : w ∈ lowRest X D s t z) :
    LowSlot X D s t (-e) v u b a w := by
  have H := lowRest_sub hw
  have hv := last_pin H F.xv (F.marked_hit h hw)
  have hvb := F.outer_D hv F.jump.end_right.toBase
  refine ⟨F.toLowThird,F.jump.rev.swap,H,hv,F.marked_hit h hw,?_⟩
  apply spin_neg.mpr
  have r := F.marked_cross h hw
  have k := (mem_lowRest.mp hw).2.1
  have hp := scale_reach F.pos F.positive F.gap F.tpos hvb
    ((dist_comm ..).trans (F.marked_hit h hw))
    ((dist_comm ..).trans_le (F.rest_limit F.rz F.xv))
    ((dist_comm ..).trans_le (F.marked_short h hw))
    ((dist_comm ..).trans k).ge (((dist_comm ..).trans k).le.trans F.lt.le)
  exact r.transport F.sign (by rwa [mul_comm])

end LowSlot
end

section
lemma ray_shrink (ht : 0 < t) (hl : t ≤ s) (ha : dist z a = s)
    (hu : dist z u ≤ t) (hua : s ≤ dist u a) :
    2*t*rayProj z u a ≤ dist z u^2 + t^2 - t^2 := by
  have h₁ := ray_below (ht.trans_le hl) (ne_of_length ha (ht.trans_le hl)) ha.le (hu.trans hl) hua
  by_cases h : rayProj z u a ≤ 0
  · linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le h,sq_nonneg (dist z u)]
  linarith only [h₁,mul_le_mul_of_nonneg_right hl (le_of_not_ge h)]

lemma distinct_order (h : Spin e z a b) (k : Spin e z a w) (he : e^2=1)
    (ht : dist z b = dist z w) (hn : b ≠ w) : Spin e z b w ∨ Spin e z w b := by
  rcases lt_trichotomy (dist a b) (dist a w) with l|l|l
  · exact .inl (spin_radius h k he ht l)
  · apply False.elim
    apply hn
    apply eq_of_radii_on_side h.ab ht l
    have hp := mul_pos h k
    rw [mul_mul_mul_comm,← sq,he,one_mul] at hp
    exact hp.le
  exact .inr (spin_radius k h he ht.symm l)

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma join (h : dist z b = s) : JoinS X D s e z a b :=
  ⟨F.toTop,F.rz,F.va,last_pin F.hz F.xb h,F.za,h,F.sign,F.face.rot.rot⟩

lemma diag : dist a v ≤ s :=
  F.cap _ F.xa _ F.xv fun h => F.jump.swap.not_bp
    ((F.base_outer F.va).mpr (F.pin_base F.xa F.xv h))

lemma below (h : dist z b ≠ s) : dist u b ≤ t := by
  have hn : dist u b ≠ D := fun k => F.jump.not_bp
    ((F.base_outer F.base.right).mpr (F.pin_base F.xu F.xb k))
  apply F.cap_t F.xu F.xb
  exact (F.cap _ F.xu _ F.xb hn).lt_of_ne fun k => h (F.jump_hit F.jump F.va F.rz F.az F.side k)

lemma span (hb : dist z b = t) : 0 ≤ along z a b := by
  have h := along_eq z a b
  rw [F.za,hb] at h
  have h₁ : dist a b ≤ s := F.cap _ F.xa _ F.xb fun k =>
    (F.opposite F.hz (F.pin_base F.xa F.xb k) F.za).ne hb
  linarith only [h,sq_cap h₁,sq_nonneg t]

lemma middle (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z) :
    MidRay e z a w b := by
  have hh := lowRest_sub hw
  have hk := (F.residual_dir hw).rot.rot
  have hr := (mem_lowRest.mp hw).2.1
  have hs := F.face.rot.rot
  refine ⟨F.sign,hk,?_,hs,F.span hb⟩
  refine (distinct_order hs hk F.sign (hb.trans hr.symm) (outer_ne_last F.hb hh)).resolve_left ?_
  intro k
  have ha := F.rest_limit (last_rest hh) F.xa
  have H : MidRay e z a b w := ⟨F.sign,hs,k,hk,inside_along
    ((dist_comm ..).trans_le (ha.trans_eq F.za.symm))⟩
  have hp := F.jump.finish.toBase
  have hv : s ≤ dist v b := by
    rw [dist_comm]
    rcases mem_union.mp F.hb with l|l
    · rw [F.outer_D l hp];exact F.gap.le
    exact (F.inner_mate l hp).2.ge
  have hx : dist v w ≤ dist v b :=
    ((dist_comm ..).trans_le (F.rest_limit (last_rest hh) F.xv)).trans hv
  have hy : dist z v ≤ dist v b := (F.rest_limit F.rz F.xv).trans hv
  exact (H.support F.tpos (F.lt.le.trans_eq F.za.symm) hr.ge hb.le
    (outer_ne_last F.hv F.hz).symm hy le_rfl
    ((dist_comm ..).trans_le (h.trans (F.lt.le.trans hv))) hx).1.not_ge ((dist_comm ..).trans_le h)

lemma barrier (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z)
    (hn : z ≠ x) (hd : dist z x ≤ t) (ha : s ≤ dist x a) (hl : t ≤ dist x b) : t < dist x w :=
  (F.middle hb h hw).tight_force F.tpos (by linarith only [hd,F.tpos])
    (ray_shrink F.tpos F.lt.le F.za hd ha) (ray_below F.tpos F.face.bc.symm hb.le hd hl)
    (mem_lowRest.mp hw).2.1.ge hn hd le_rfl

lemma plain_short (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z) :
    dist u b < t := by
  by_contra! hu
  have he := F.barrier hb h hw (outer_ne_last F.hu F.hz).symm F.zu.le
    (F.gap.le.trans_eq (F.base_pin F.base.flip).symm) hu
  exact he.not_ge ((dist_comm ..).trans_le (F.hub_out hw))

lemma plain_only (hb : dist z b = t) (h : dist a v ≤ t) (hw : w ∈ lowRest X D s t z)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : t ≤ dist y b) : z = y := by
  by_contra hn
  exact (F.barrier hb h hw hn (F.last_diam F.hz hy) hya.ge hyb).not_ge
    (F.last_diam hy (lowRest_sub hw))

end LowSlot
end

section
def lowDonor (X : Finset Pt) (D s t : ℝ) (w : Pt) :=
  w ∈ lowIdle X D s t ∧ lowOut X D s t w = ∅ ∧ (lowRest X D s t w).card = 1

def lowSpare (X : Finset Pt) (D s t : ℝ) :=
  (lowIdle X D s t).filter fun z => lowOut X D s t z = ∅ ∧ lowRest X D s t z = ∅

lemma lowSpare_sub : lowSpare X D s t ⊆ solos X D s :=
  (filter_subset ..).trans sdiff_subset

def lowTaker (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  0 < lowNeed X D s t z ∧ ∃ w ∈ lowRest X D s t z, lowDonor X D s t w

def lowDue (X : Finset Pt) (D s t : ℝ) (z : Pt) :=
  lowNeed X D s t z - flagN (lowTaker X D s t z)

def lowBill (X : Finset Pt) (D s t : ℝ) :=
  ∑ z ∈ lastLayer X D s, lowDue X D s t z

lemma idle_solo : lowIdle X D s t ⊆ solos X D s := sdiff_subset

lemma lowTransfer (X : Finset Pt) (D s t : ℝ) :
    (∑ z ∈ lastLayer X D s, flagN (lowTaker X D s t z)) ≤
    ∑ z ∈ lastLayer X D s, flagN (lowDonor X D s t z) := by
  rw [flags_card,flags_card]
  apply relation_bound (fun z w => z ∈ lowRest X D s t w)
  · intro z hz
    obtain ⟨hz,_,w,hw,k⟩ := mem_filter.mp hz
    exact ⟨w,mem_filter.mpr ⟨lowRest_sub hw,k⟩,lowRest_rev hz hw⟩
  intro z _ x _ w hw hz hx
  exact card_le_one.mp (mem_filter.mp hw).2.2.2.le _ hz _ hx

lemma lowDue_le (X : Finset Pt) (D s t : ℝ) (z : Pt) :
    lowDue X D s t z ≤ lowNeed X D s t z := Nat.sub_le ..

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma balance_point (z : Pt) :
    lowShare X D s t z + 2 * (lowOut X D s t z).card + flagN (lowDonor X D s t z) +
        2 * flagN (z ∈ lowSpare X D s t) ≤
    lowDue X D s t z + 2 * flagN (z ∈ lowIdle X D s t) + 4 * flagN (z ∈ unused X D s) +
      flagN (lowTaker X D s t z) := by
  by_cases k : z ∈ lowSpare X D s t
  · obtain ⟨hi,ho,hr⟩ := mem_filter.mp k
    have hy := (mem_sdiff.mp (idle_solo hi)).1
    have hd : ¬lowDonor X D s t z := by
      intro h
      have := h.2.2
      rw [hr,card_empty] at this
      omega
    rw [flagN_off hd,ho,card_empty,flagN_of hi,flagN_of k,lowShare,if_pos (G.single_extreme hy),
      hr,card_empty]
    omega
  rw [flagN_off k]
  by_cases h : lowDonor X D s t z
  · have hy := (mem_sdiff.mp (idle_solo h.1)).1
    rw [flagN_of h,h.2.1,card_empty,flagN_of h.1,lowShare,if_pos (G.single_extreme hy),h.2.2]
    omega
  rw [flagN_off h]
  unfold lowDue lowNeed
  omega

lemma balance_sum :
    (∑ z ∈ lastLayer X D s, lowShare X D s t z) +
    2 * (∑ z ∈ lastLayer X D s, (lowOut X D s t z).card) + 2*(lowSpare X D s t).card ≤
      lowBill X D s t + 2 * (lowIdle X D s t).card + 4 * (unused X D s).card := by
  have h := sum_le_sum (s:=lastLayer X D s) fun z _ => G.balance_point z
  simp only [sum_add_distrib,← mul_sum] at h
  have h₁ := lowTransfer X D s t
  rw [flags_card _ (fun z => z ∈ lowIdle X D s t),flags_card _ (fun z => z ∈ unused X D s),
    flag_filter (idle_solo.trans solo_last),flag_filter unused_last,
    flags_card _ (fun z => z ∈ lowSpare X D s t),flag_filter (lowSpare_sub.trans solo_last)] at h
  unfold lowBill
  omega

lemma invoice (he : e^2 = 1) :
    8 + 4*(lowSpare X D s t).card + lowRemain X D s t e + 4*(shortJumps (outer X D s) e t).card +
      2*(vacantFrames X D s t e).card ≤
    2*(doubleFrames X D s t e).card + 2*lowBill X D s t := by
  have a := G.single_sum
  have b := G.unpaid
  have c := G.pay_sum he
  have d := G.outer_budget he
  have i := G.balance_sum
  have g := idle_card X D s t
  have h := last_card X D s
  rw [outer_card,last_parts] at h
  have j : components X D + distMult X D = (active X D).card :=
    Nat.sub_add_cancel (mult_bound G.pos G.bound)
  have k := G.many
  have l := G.many_t
  rw [Third.last_split (D:=D) (s:=s) G.tpos] at l
  omega
end LowThird
end

section
lemma LowThird.residual_idle (G : LowThird X D s t)
    (hz : z ∈ solos X D s) (hw : w ∈ lowRest X D s t z) : z ∈ lowIdle X D s t := by
  refine mem_sdiff.mpr ⟨hz,fun k => ?_⟩
  rw [G.coins_rest k] at hw
  exact notMem_empty _ hw

lemma LowThird.solo_out (G : LowThird X D s t) (hz : z ∈ singleEnd X D s) :
    (lowOut X D s t z).card ≤ 1 := by
  by_cases h : (lowOut X D s t z).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨e,a,F⟩ := G.local_of hz hx
    obtain ⟨u,v,K⟩ := F.slot
    exact K.out_le
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  decide

lemma LowThird.hit_due (G : LowThird X D s t) (hz : z ∈ singleEnd X D s) :
    lowNeed X D s t z ≤ lowShare X D s t z := by
  unfold lowNeed
  by_cases h : (lowOut X D s t z).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨e,a,F⟩ := G.local_of hz hx
    rw [flagN_of F.idle]
    have := G.solo_out hz
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

lemma LowThird.hit_positive (G : LowThird X D s t) (hz : z ∈ singleEnd X D s)
    (hd : 0 < lowDue X D s t z) : (lowRest X D s t z).Nonempty := by
  by_contra hn
  have h := hd.trans_le ((lowDue_le ..).trans (G.hit_due hz))
  rw [lowShare_empty (not_nonempty_iff_eq_empty.mp hn)] at h
  exact h.false

lemma LowThird.idle_positive (G : LowThird X D s t) (hz : z ∈ solos X D s)
    (hd : 0 < lowDue X D s t z) : (lowOut X D s t z).Nonempty := by
  by_contra hn
  obtain ⟨w,hw⟩ := G.hit_positive (mem_sdiff.mp hz).1 hd
  have h := hd.trans_le (lowDue_le ..)
  rw [lowNeed,not_nonempty_iff_eq_empty.mp hn,card_empty,flagN_of (G.residual_idle hz hw)] at h
  have := lowShare_le X D s t z
  omega

namespace LowSlot
variable (F : LowSlot X D s t e a b u v z)
include F

lemma share_one (h : dist a v = s) : lowShare X D s t z ≤ 1 := by
  rw [lowShare,if_pos (F.single_extreme F.yz)]
  exact (min_le_right ..).trans (F.marked_one h)

lemma mate_free (h : dist a v = s) (hb : dist z b = t) (hu : dist u b = t)
    (hw : w ∈ lowRest X D s t z) : dist w u ≠ t := by
  intro hh
  have W := F.marked_mate h hw
  have he := twin_radius (outer_ne_last F.hu F.hz).symm (outer_ne_last F.hb W.hz).symm
    (mem_lowRest.mp hw).2.1 hb ((dist_comm ..).trans hh) hu
  linarith only [he,sq_cap W.zu.le,sq_cap F.zu.le,sq_pos_of_pos F.tpos]

lemma mate_donor (h : dist a v = s) (hb : dist z b = t) (hu : dist u b = t)
    (hw : w ∈ lowRest X D s t z) : lowDonor X D s t w := by
  have W := F.marked_mate h hw
  have k := lowRest_rev F.hz hw
  have ht := F.hub_out hw
  refine ⟨F.residual_idle (W.solo (ht.trans_lt F.lt).ne) k,W.out_zero (F.mate_free h hb hu hw),
    (W.marked_one ((dist_comm ..).trans h)).antisymm ?_⟩
  exact card_pos.mpr ⟨z,k⟩

lemma positive_short (hb : dist z b = t) (hd : 0 < lowDue X D s t z) : dist u b < t := by
  obtain ⟨w,hw⟩ := F.hit_positive F.yz hd
  by_cases h : dist a v = s
  · apply (F.below (hb.trans_ne F.lt.ne)).lt_of_ne
    intro hu
    have hk : lowTaker X D s t z :=
      ⟨hd.trans_le (lowDue_le ..),w,hw,F.mate_donor h hb hu hw⟩
    rw [lowDue,flagN_of hk] at hd
    have := (F.hit_due F.yz).trans (F.share_one h)
    omega
  exact F.plain_short hb (F.cap_t F.xa F.xv (F.diag.lt_of_ne h)) hw

lemma opposite_slot (hb : dist z b = s) : LowSlot X D s t (-e) b a v u z :=
  ⟨F.toLowThird,F.jump.rev,F.hz,(F.join hb).vb,hb,(F.join hb).rev.side F.jump.rev⟩

lemma corner_bound (hb : dist z b = s) (hw : w ∈ lowRest X D s t z) : dist a v ≤ t := by
  apply F.cap_t F.xa F.xv
  exact F.diag.lt_of_ne fun h => F.lt.not_ge (hb.symm.trans_le (F.marked_short h hw))

end LowSlot
end

section
structure LowPool (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop
    extends LowThird X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  extra : (lowRest X D s t z).Nonempty
  middle : ∀ ⦃w⦄, w ∈ lowRest X D s t z → MidRay e z a w b

lemma LowThird.unmet (G : LowThird X D s t) (hz : z ∈ unused X D s) (w : Pt) :
    ¬lowMet X D s t z w := by
  rintro ⟨e,a,u,K⟩
  exact G.lt.not_ge ((K.wing (unused_last hz)).za.symm.trans_le (G.unused_le hz K.xa))

namespace LowPool
variable (H : LowPool X D s t e a b z)
include H

lemma rev : LowPool X D s t (-e) b a z :=
  ⟨H.toLowThird,H.hz,H.hb,H.ha,H.zb,H.za,H.extra,fun _ h => (H.middle h).rev⟩

lemma mid : ∃ w, MidRay e z a w b := by
  obtain ⟨w,hw⟩ := H.extra
  exact ⟨w,H.middle hw⟩

lemma face : Spin e z a b := by obtain ⟨_,K⟩ := H.mid;exact K.span
lemma sign : e^2=1 := by obtain ⟨_,K⟩ := H.mid;exact K.sign
lemma acute : 0 ≤ along z a b := by obtain ⟨_,K⟩ := H.mid;exact K.acute
lemma xa : a ∈ X := outer_X H.ha
lemma xb : b ∈ X := outer_X H.hb
lemma tz : z ∈ lastLayer X D s := unused_last H.hz
lemma xz : z ∈ X := last_X H.tz
lemma rz : z ∈ rest X D := last_rest H.tz

lemma force (hw : w ∈ lowRest X D s t z) (hu : u ∈ X) (hn : z ≠ u)
    (hr : t ≤ r) (hua : r ≤ dist u a) (hub : r ≤ dist u b) : r < dist u w := by
  have h := H.unused_le H.hz hu
  exact (H.middle hw).barrier H.tpos H.za.le H.zb.le (mem_lowRest.mp hw).2.1.ge
    hn (h.trans hr) (by linarith only [h,H.tpos]) hr hua hub

lemma clean (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨w,hw⟩ := H.extra
  exact (H.force hw (outer_X hu) (outer_ne_last hu H.tz).symm H.lt.le hua hub).not_ge
    ((dist_comm ..).trans_le (H.rest_limit (last_rest (lowRest_sub hw)) (outer_X hu)))

lemma step : Step (outer X D s) e a b := by
  refine ⟨H.outer_held,H.sign,H.ha,H.hb,H.face.bc,?_⟩
  intro x hx hax hbx
  apply (H.outer_held.spin_or H.sign H.ha H.hb hx H.face.bc hax hbx).resolve_right
  intro h
  have hl := H.unused_le H.hz (outer_X hx)
  have F : DiskCap z t e a b x := ⟨H.tpos,H.za,H.zb,hl,H.face,h⟩
  have G : MidRay e z a x b := ⟨H.sign,F.left,F.right,H.face,H.acute⟩
  obtain ⟨u,hu,hua,hub⟩ := H.support_long G H.tz H.xa H.xb hx H.za.ge H.zb.ge hl
  rw [dist_comm a u] at hua
  rw [dist_comm b u] at hub
  exact H.clean hu (le_of_not_gt fun h => hua.not_ge (H.cap_t (outer_X hu) H.xa h))
    (le_of_not_gt fun h => hub.not_ge (H.cap_t (outer_X hu) H.xb h))

lemma jump : ∃ p q, Jump (outer X D s) e a b p q := by
  rcases H.outer_paired.shared H.step with ⟨p,A,B⟩|h
  · exact (H.clean A.right (H.base_s A.toBase.flip) (H.base_s B.toBase.flip)).elim
  exact h

lemma unique (hy : y ∈ lastLayer X D s) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    z = y := by
  obtain ⟨w,hw⟩ := H.extra
  by_contra hn
  exact (H.force hw (last_X hy) hn le_rfl hya hyb).not_ge (H.last_diam hy (lowRest_sub hw))

lemma below (B : Base (outer X D s) a u) : dist u b ≤ t :=
  H.cap_t (outer_X B.right) H.xb (lt_of_not_ge (H.clean B.right (H.base_s B.flip)))

lemma above (B : Base (outer X D s) a u) (h : t ≤ dist u b)
    (hw : w ∈ lowRest X D s t z) : dist w u = s := by
  have hx := last_X (lowRest_sub hw)
  have hu := outer_X B.right
  apply H.next hx hu (H.rest_limit (last_rest (lowRest_sub hw)) hu)
  exact (H.force hw hu (outer_ne_last B.right H.tz).symm le_rfl
    (H.lt.le.trans (H.base_s B.flip)) h).trans_eq (dist_comm ..)

lemma pinned (B : Base (outer X D s) a u) (h : t ≤ dist u b) : u ∈ active X D := by
  obtain ⟨w,hw⟩ := H.extra
  exact last_pin (lowRest_sub hw) (outer_X B.right) (H.above B h hw)

lemma short (B : Base (outer X D s) a u) (ha : a ∈ innerEnds X D s) : dist u b < t := by
  by_contra! h
  exact active_out (H.pinned B h) (inner_rest (H.inner_mate ha B).1)

end LowPool
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowPool
variable (H : LowPool X D s t e a b z)
include H

lemma pinBase (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    Base (active X D) u a := (H.base_outer (H.pinned B h)).mp B.flip

lemma free_cap (B : Base (outer X D s) a u) (h : t ≤ dist u b)
    (hw : w ∈ lowRest X D s t z) (hx : x ∈ lowRest X D s t w) : dist x a ≤ t :=
  H.nonlink (lowRest_sub hw) hx (H.pinBase B h) (H.above B h hw)

lemma leaf_dir (B : Base (outer X D s) a u) (h : t ≤ dist u b)
    (hw : w ∈ lowRest X D s t z) : Spin e z w u := by
  have H₁ := ray_pos (outer_ne_last B.right H.tz).symm ((H.below B).trans_eq H.zb.symm)
  have R := H.middle hw
  apply spin_positive H.sign R.right (by rw [along_commute];exact R.rev.small_angle.le) H₁
  have hw' := (mem_lowRest.mp hw).2.1
  have hh := (H.above B h hw)
  have hb := (H.below B).antisymm h
  have hl := along_eq z u w
  have hr := along_eq z u b
  rw [dist_comm u w,hh,hw'] at hl
  rw [hb,H.zb] at hr
  rw [rayProj,rayProj,hw',H.zb]
  apply div_le_div_of_nonneg_right _ H.tpos.le
  linarith only [hl,hr,(sq_le_sq₀ H.tpos.le H.positive.le).mpr H.lt.le]

lemma leaf (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    (lowRest X D s t z).card ≤ 1 := by
  apply card_le_one.mpr
  intro w hw x hx
  have h₁ := H.leaf_dir B h hw
  have h₂ := H.leaf_dir B h hx
  apply eq_of_radii_on_side h₁.ac
  · exact (mem_lowRest.mp hw).2.1.trans (mem_lowRest.mp hx).2.1.symm
  · rw [dist_comm u w,dist_comm u x,H.above B h hw,H.above B h hx]
  have hr := mul_pos h₁.rev h₂.rev
  rw [mul_mul_mul_comm,← sq,sign_neg H.sign,one_mul] at hr
  exact hr.le

lemma extreme (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    lowExtreme X D s t z := by
  intro w hw hzw x hx y hy f R
  have kw := lowRest_rev hw hzw
  have hwa' := H.opposite hw (H.pinBase B h) (H.above B h kw)
  have ha := H.free_cap B h kw hx
  exact (R.support H.tpos (mem_lowRest.mp hx).2.1.ge (mem_lowRest.mp hy).2.1.ge
    (mem_lowRest.mp hzw).2.1.le (outer_ne_last H.ha hw).symm hwa'.le
    ((dist_comm ..).trans H.za).ge ((dist_comm ..).trans_le ha)
    ((dist_comm ..).trans_le (H.free_cap B h kw hy))).1.not_ge ((dist_comm ..).trans_le ha)

lemma share_one (B : Base (outer X D s) a u) (h : t ≤ dist u b) :
    lowShare X D s t z ≤ 1 := by
  rw [lowShare,if_pos (H.extreme B h)]
  exact (min_le_right ..).trans (H.leaf B h)

lemma isolated (A : Base (outer X D s) a u) (B : Base (outer X D s) b v)
    (h : t ≤ dist u b) (k : t ≤ dist v a) (hw : w ∈ lowRest X D s t z)
    (hx : x ∈ lowRest X D s t w) : z = x := by
  by_contra hn
  have ha := H.free_cap A h hw hx
  have hb := H.rev.free_cap B k hw hx
  have h₁ := H.last_diam H.tz (lowRest_sub hx)
  have h₂ := (mem_lowRest.mp hw).2.1
  have h₃ := (mem_lowRest.mp hx).2.1
  exact ((H.middle hw).support H.tpos H.za.ge H.zb.ge h₂.le hn h₁
    ((dist_comm ..).trans h₃).ge ha hb).1.not_ge ha

lemma reverse_one (A : Base (outer X D s) a u) (B : Base (outer X D s) b v)
    (h : t ≤ dist u b) (k : t ≤ dist v a) (hw : w ∈ lowRest X D s t z) :
    lowShare X D s t w ≤ 1 := by
  have hy := H.hit_single (lowRest_sub hw) (outer_X A.right) (H.above A h hw)
  rw [lowShare,if_pos (H.single_extreme hy)]
  exact (min_le_right ..).trans (card_le_one.mpr fun _ hx _ hy =>
    (H.isolated A B h k hw hx).symm.trans (H.isolated A B h k hw hy))

end LowPool
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
structure LowMark (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop
    extends LowLocal X D s t e a b z where
  posDue : 0 < lowDue X D s t z

structure LowJoint (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) : Prop
    extends LowThird X D s t where
  joined : JoinS X D s e z a b
  hz : z ∈ lastLayer X D s
  posDue : 0 < lowDue X D s t z

lemma LowMark.with_jump (F : LowMark X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : LowSlot X D s t e a b u v z :=
  ⟨F.toLowThird,J,F.hz,F.va,F.za,F.near_all ((F.base_outer F.va).mp J.start.toBase)⟩

lemma LowJoint.rev (F : LowJoint X D s t e a b z) : LowJoint X D s t (-e) b a z :=
  ⟨F.toLowThird,F.joined.rev,F.hz,F.posDue⟩

lemma LowJoint.with_jump (F : LowJoint X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : LowSlot X D s t e a b u v z :=
  ⟨F.toLowThird,J,F.hz,F.joined.va,F.joined.za,F.joined.side J⟩

def lowPart (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if LowMark X D s t e a b z then lowDue X D s t z else 0

def lowJointPart (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if LowJoint X D s t e a b z then lowDue X D s t z else 0

def lowPoolPart (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  if LowPool X D s t e a b z then lowShare X D s t z else 0

def lowWeight (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :=
  lowPart X D s t e a b z + lowPart X D s t (-e) b a z + lowJointPart X D s t e a b z +
    lowPoolPart X D s t e a b z

def lowL (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, lowPart X D s t e a b z

def lowE (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, lowJointPart X D s t e a b z

def lowP (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  ∑ z ∈ lastLayer X D s, lowPoolPart X D s t e a b z

def lowCostJump (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :=
  lowL X D s t e a b + lowL X D s t (-e) b a + lowE X D s t e a b + lowP X D s t e a b

lemma lowL_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowL X D s t e a b = 0 ∨
    ∃ z, LowMark X D s t e a b z ∧ lowL X D s t e a b = lowDue X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.toLowTap

lemma lowE_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowE X D s t e a b = 0 ∨
    ∃ z, LowJoint X D s t e a b z ∧ lowE X D s t e a b = lowDue X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.joined.uniq K.joined

lemma lowP_cases (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowP X D s t e a b = 0 ∨
    ∃ z, LowPool X D s t e a b z ∧ lowP X D s t e a b = lowShare X D s t z :=
  marked_sum _ _ _ fun _ _ F K => F.unique K.tz K.za.ge K.zb.ge

lemma lowE_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowE X D s t (-e) b a = lowE X D s t e a b := by
  have h (z : Pt) : LowJoint X D s t (-e) b a z ↔ LowJoint X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  simp only [lowE,lowJointPart,h]

lemma lowP_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowP X D s t (-e) b a = lowP X D s t e a b := by
  have h (z : Pt) : LowPool X D s t (-e) b a z ↔ LowPool X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  simp only [lowP,lowPoolPart,h]

lemma lowCostJump_rev (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowCostJump X D s t (-e) b a = lowCostJump X D s t e a b := by
  simp only [lowCostJump,neg_neg,lowE_rev,lowP_rev]
  omega
end

section
lemma lowWeight_rev (X : Finset Pt) (D s t e : ℝ) (a b z : Pt) :
    lowWeight X D s t (-e) b a z = lowWeight X D s t e a b z := by
  have h₁ : LowPool X D s t (-e) b a z ↔ LowPool X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  have h₂ : LowJoint X D s t (-e) b a z ↔ LowJoint X D s t e a b z :=
    ⟨fun H => by simpa using H.rev,fun H => H.rev⟩
  simp only [lowWeight,lowPoolPart,lowJointPart,h₁,h₂,neg_neg]
  omega

def lowBandTotal (X : Finset Pt) (D s t e : ℝ) (z : Pt) :=
  ∑ m ∈ allJumps X D s e, lowWeight X D s t e m.1 m.2 z

lemma lowBandTotal_rev (X : Finset Pt) (D s t e : ℝ) (z : Pt) :
    lowBandTotal X D s t (-e) z = lowBandTotal X D s t e z := by
  have h : allJumps X D s (-e) = (allJumps X D s e).image Prod.swap := by
    ext ⟨a,b⟩
    rw [mem_swap_image]
    exact ⟨fun h => by
      obtain ⟨ha,hb,p,q,J⟩ := mem_jumps.mp h
      exact mem_jumps.mpr ⟨hb,ha,q,p,by simpa using J.rev⟩,
      fun h => by
        obtain ⟨hb,ha,q,p,J⟩ := mem_jumps.mp h
        exact mem_jumps.mpr ⟨ha,hb,p,q,J.rev⟩⟩
  rw [lowBandTotal,h,sum_image (Prod.swap_injective.injOn)]
  exact sum_congr rfl fun _ _ => lowWeight_rev _ _ _ _ _ _ _ _

lemma Jump.low_weight (J : Jump (outer X D s) e a b u v) (t : ℝ) (z : Pt)
    (hf : f^2=1) : lowWeight X D s t e a b z ≤ lowBandTotal X D s t f z := by
  have h : lowWeight X D s t e a b z ≤ lowBandTotal X D s t e z :=
    single_le_sum (f:=fun m : Pt × Pt => lowWeight X D s t e m.1 m.2 z) (fun _ _ => Nat.zero_le _)
      (J.mem J.edge.left J.edge.right)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans J.edge.sign.symm) with rfl|rfl
  · exact h
  rw [lowBandTotal_rev];exact h

lemma LowThird.single_cover (G : LowThird X D s t) (he : e^2=1) (hz : z ∈ singleEnd X D s) :
    lowDue X D s t z ≤ lowBandTotal X D s t e z := by
  by_cases h : 0 < lowDue X D s t z
  case neg => omega
  by_cases k : z ∈ cornersY X D s
  · obtain ⟨a,b,H⟩ := G.choose_join k he
    obtain ⟨u,v,J⟩ := G.join_jump H (single_last hz)
    have P : LowJoint X D s t e a b z := ⟨G,H,single_last hz,h⟩
    apply le_trans _ (J.low_weight t z he)
    rw [lowWeight,lowJointPart,if_pos P]
    omega
  obtain ⟨b,hb⟩ := G.idle_positive (mem_sdiff.mpr ⟨hz,k⟩) h
  obtain ⟨f,a,F⟩ := G.local_of hz hb
  obtain ⟨u,v,J,_⟩ := F.near
  have P : LowMark X D s t f a b z := ⟨F,h⟩
  apply le_trans _ (J.low_weight t z he)
  rw [lowWeight,lowPart,if_pos P]
  omega

def lowOdd (X : Finset Pt) (D s t : ℝ) :=
  (unused X D s).filter fun z => 0 < lowDue X D s t z ∧
    ¬ ((lowOut X D s t z).card ≤ 2 ∧ ∃ f a b, LowPool X D s t f a b z)

def lowOddBill (X : Finset Pt) (D s t : ℝ) :=
  ∑ z ∈ lowOdd X D s t, lowDue X D s t z

lemma odd_unused : lowOdd X D s t ⊆ unused X D s := filter_subset ..

lemma LowThird.point_cover (G : LowThird X D s t) (he : e^2=1) (hz : z ∈ lastLayer X D s)
    (hn : z ∉ lowOdd X D s t) : lowDue X D s t z ≤ lowBandTotal X D s t e z := by
  rcases last_cases hz with h|h
  · exact G.single_cover he h
  by_cases k : 0 < lowDue X D s t z
  case neg => omega
  obtain ⟨l,f,a,b,F⟩ := of_not_not (fun g => hn (mem_filter.mpr ⟨h,k,g⟩))
  obtain ⟨u,v,J⟩ := F.jump
  apply le_trans _ (J.low_weight t z he)
  rw [lowWeight,lowPoolPart,if_pos F,lowDue,lowNeed,flagN_of h]
  omega

def lowJumpBill (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ allJumps X D s e, lowCostJump X D s t e m.1 m.2

lemma LowThird.total_cover (G : LowThird X D s t) (he : e^2=1) :
    lowBill X D s t ≤ lowJumpBill X D s t e + lowOddBill X D s t := by
  have eq : lowJumpBill X D s t e = ∑ z ∈ lastLayer X D s, lowBandTotal X D s t e z := by
    unfold lowBandTotal
    rw [sum_comm]
    simp only [lowJumpBill,lowCostJump,lowWeight,lowP,lowL,lowE,sum_add_distrib]
  rw [eq,lowBill,← sum_sdiff (odd_unused.trans unused_last)]
  apply Nat.add_le_add_right
  exact (sum_le_sum fun _ h => G.point_cover he (mem_sdiff.mp h).1 (mem_sdiff.mp h).2).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
end

section
def lowCorner (X : Finset Pt) (D s e : ℝ) (a b : Pt) :=
  ∃ z ∈ lastLayer X D s, JoinS X D s e z a b

lemma lowCorner.rev (h : lowCorner X D s e a b) : lowCorner X D s (-e) b a := by
  obtain ⟨z,hz,H⟩ := h
  exact ⟨z,hz,H.rev⟩

lemma lowCorner.pins (h : lowCorner X D s e a b) : a ∈ active X D ∧ b ∈ active X D := by
  obtain ⟨z,hz,H⟩ := h
  exact ⟨H.va,H.vb⟩

lemma lowCorner.slot (h : lowCorner X D s e a b) (G : LowThird X D s t)
    (J : Jump (outer X D s) e a b u v) : ∃ z, LowSlot X D s t e a b u v z ∧ dist z b = s := by
  obtain ⟨z,hz,H⟩ := h
  exact ⟨z,⟨G,J,hz,H.va,H.za,H.side J⟩,H.zb⟩

lemma lowCorner.not_opposite (h : lowCorner X D s e a b) (G : LowThird X D s t)
    (J : Jump (outer X D s) e a b u v) : ¬lowCorner X D s e u v := by
  intro k
  obtain ⟨_,F,_⟩ := h.slot G J
  obtain ⟨_,H,_⟩ := k.slot G J.swap
  exact F.blocked H

def lowClaim (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  ∃ b v, Jump (outer X D s) e a b u v ∧ b ∈ active X D ∧ dist a v ≤ t ∧ dist u b ≤ t ∧
    (lowCorner X D s e a b → t ≤ dist u b) ∧ (lowCorner X D s e u v → t ≤ dist a v)

lemma lowClaim.seam (h : lowClaim X D s t e a u) : Seam (outer X D s) e a u := by
  obtain ⟨_,_,J,_⟩ := h
  exact J.seam

lemma lowClaim.swap (h : lowClaim X D s t e a u) (G : LowThird X D s t) :
    lowClaim X D s t e u a := by
  obtain ⟨b,v,J,hb,hav,hub,h₁,h₂⟩ := h
  exact ⟨v,b,J.swap,G.pin_partner hb J.finish.toBase,hub,hav,h₂,h₁⟩

lemma Jump.claim_both (J : Jump (outer X D s) e a b u v) (ha : a ∈ active X D)
    (hav : dist a v ≤ t) (hub : dist u b ≤ t)
    (h : lowCorner X D s e a b → t ≤ dist a v) (k : lowCorner X D s e u v → t ≤ dist u b) :
    lowClaim X D s t (-e) b v :=
  ⟨a,u,J.rev,ha,(dist_comm ..).trans_le hub,(dist_comm ..).trans_le hav,
    fun t => (h (by simpa using t.rev)).trans_eq (dist_comm ..),
    fun t => (k (by simpa using t.rev)).trans_eq (dist_comm ..)⟩

lemma LowMark.plain (F : LowMark X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : dist u b < t :=
  (F.with_jump J).positive_short F.zb F.posDue

lemma LowMark.no_corner (F : LowMark X D s t e a b z)
    (J : Jump (outer X D s) e a b u v) : ¬lowCorner X D s e a b := by
  intro k
  obtain ⟨w,hw⟩ := F.hit_positive F.yz F.posDue
  have S := F.with_jump J
  by_cases h : dist a v = s
  · have W := S.marked_mate h hw
    obtain ⟨y,Y,_⟩ := k.rev.slot F.toLowThird J.rev
    exact W.blocked Y
  obtain ⟨y,Y,k⟩ := k.slot F.toLowThird J
  obtain rfl := S.plain_only F.zb (F.cap_t F.xa S.xv (S.diag.lt_of_ne h)) hw
    Y.hz Y.za (F.lt.le.trans_eq k.symm)
  exact F.lt.ne (F.zb.symm.trans k)

lemma LowPool.no_corner (H : LowPool X D s t e a b z) : ¬lowCorner X D s e a b := by
  rintro ⟨w,hw,W⟩
  obtain rfl := H.unique hw (H.lt.le.trans_eq W.za.symm) (H.lt.le.trans_eq W.zb.symm)
  exact H.lt.ne (H.za.symm.trans W.za)

lemma LowPool.no_mark (H : LowPool X D s t e a b z) (F : LowMark X D s t e a b w) : False := by
  obtain rfl := H.unique F.hz (H.lt.le.trans_eq F.za.symm) F.zb.ge
  exact H.lt.ne (H.za.symm.trans F.za)
end

section
lemma lowL_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) : lowL X D s t e a b ≤ 2 := by
  rcases lowL_cases X D s t e a b with h|⟨z,F,h⟩
  · simp [h]
  rw [h]
  exact (lowDue_le ..).trans ((F.hit_due F.yz).trans (lowShare_le ..))

lemma lowP_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) : lowP X D s t e a b ≤ 2 := by
  rcases lowP_cases X D s t e a b with h|⟨z,H,h⟩
  · simp [h]
  rw [h];exact lowShare_le ..

lemma lowE_le (X : Finset Pt) (D s t e : ℝ) (a b : Pt) : lowE X D s t e a b ≤ 2 := by
  rcases lowE_cases X D s t e a b with h|⟨z,F,h⟩
  · simp [h]
  rw [h]
  exact (lowDue_le ..).trans ((F.hit_due (F.hit_single F.hz F.joined.ha F.joined.za)).trans
    (lowShare_le ..))

lemma lowL_of_pos (h : 0 < lowL X D s t e a b) : ∃ z, LowMark X D s t e a b z := by
  obtain ⟨z,F,_⟩ := (lowL_cases X D s t e a b).resolve_left h.ne'
  exact ⟨z,F⟩

lemma lowP_of_pos (h : 0 < lowP X D s t e a b) : ∃ z, LowPool X D s t e a b z := by
  obtain ⟨z,F,_⟩ := (lowP_cases X D s t e a b).resolve_left h.ne'
  exact ⟨z,F⟩

lemma lowE_corner (h : 0 < lowE X D s t e a b) : lowCorner X D s e a b := by
  obtain ⟨z,F,_⟩ := (lowE_cases X D s t e a b).resolve_left h.ne'
  exact ⟨z,F.hz,F.joined⟩

lemma lowE_zero (h : ¬lowCorner X D s e a b) : lowE X D s t e a b = 0 :=
  Nat.eq_zero_of_not_pos (fun k => h (lowE_corner k))

lemma lowPL (X : Finset Pt) (D s t e : ℝ) (a b : Pt) :
    lowP X D s t e a b = 0 ∨ lowL X D s t e a b = 0 := by
  by_cases h : lowP X D s t e a b = 0
  · exact .inl h
  obtain ⟨z,H⟩ := lowP_of_pos (Nat.pos_of_ne_zero h)
  refine .inr (Nat.eq_zero_of_not_pos fun k => ?_)
  obtain ⟨w,F⟩ := lowL_of_pos k
  exact H.no_mark F

namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma lowL_zero (h : t ≤ dist u b) : lowL X D s t e a b = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  obtain ⟨z,F⟩ := lowL_of_pos k
  exact h.not_gt (F.plain J)

lemma lowL_marked (h : dist a v = s) : lowL X D s t e a b ≤ 1 := by
  rcases lowL_cases X D s t e a b with k|⟨z,F,k⟩
  · simp [k]
  rw [k]
  exact (lowDue_le ..).trans ((F.hit_due F.yz).trans ((F.with_jump J).share_one h))

lemma lowL_both (t : ℝ) : lowL X D s t e a b = 0 ∨ lowL X D s t e u v = 0 := by
  by_cases h : lowL X D s t e a b = 0
  · exact .inl h
  obtain ⟨z,F⟩ := lowL_of_pos (Nat.pos_of_ne_zero h)
  refine .inr (Nat.eq_zero_of_not_pos fun k => ?_)
  obtain ⟨w,K⟩ := lowL_of_pos k
  exact (F.with_jump J).blocked (K.with_jump J.swap)

lemma lowP_force (h : 0 < lowP X D s t e a b) : dist a v ≤ t ∧ dist u b ≤ t := by
  obtain ⟨z,H⟩ := lowP_of_pos h
  exact ⟨(dist_comm ..).trans_le (H.rev.below J.finish.toBase),H.below J.start.toBase⟩

lemma lowP_single (h : t ≤ dist u b) : lowP X D s t e a b ≤ 1 := by
  rcases lowP_cases X D s t e a b with k|⟨z,H,k⟩
  · simp [k]
  rw [k]
  exact H.share_one J.start.toBase h

lemma lowE_force (h : 0 < lowE X D s t e a b) : dist a v ≤ t ∧ dist u b ≤ t := by
  obtain ⟨z,F,_⟩ := (lowE_cases X D s t e a b).resolve_left h.ne'
  have S := F.with_jump J
  obtain ⟨w,hw⟩ := F.hit_positive S.yz F.posDue
  exact ⟨S.corner_bound F.joined.zb hw,(dist_comm ..).trans_le
    ((S.opposite_slot F.joined.zb).corner_bound S.za hw)⟩

end Jump
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma lowE_one (h : t ≤ dist a v) (k : t ≤ dist u b) (hp : 0 < lowP X D s t e u v) :
    lowE X D s t e a b ≤ 1 := by
  rcases lowE_cases X D s t e a b with l|⟨y,F,l⟩
  · simp [l]
  rw [l]
  obtain ⟨z,H⟩ := lowP_of_pos hp
  obtain ⟨w,hw⟩ := H.extra
  have hw' := lowRest_sub hw
  have g := k.trans_eq (dist_comm u b)
  have hwa := H.above J.swap.start.toBase h hw
  have hwb := H.rev.above J.swap.finish.toBase g hw
  obtain ⟨f,K⟩ := H.join_s (last_rest hw') F.joined.va F.joined.vb F.joined.ne hwa hwb
  obtain rfl := F.joined.uniq K
  exact (lowDue_le ..).trans ((F.hit_due (F.hit_single F.hz F.joined.ha F.joined.za)).trans
    (H.reverse_one J.swap.start.toBase J.swap.finish.toBase h g hw))

lemma lowL_corner (t : ℝ) (h : lowCorner X D s e a b) : lowL X D s t e a b = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  obtain ⟨z,F⟩ := lowL_of_pos k
  exact F.no_corner J h

lemma lowL_across (G : LowThird X D s t) (h : lowCorner X D s e a b) :
    lowL X D s t e u v = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro k
  obtain ⟨z,F⟩ := lowL_of_pos k
  obtain ⟨w,W,_⟩ := h.slot G J
  exact W.blocked (F.with_jump J.swap)

lemma low_corner_pair (G : LowThird X D s t) (h : lowCorner X D s e a b)
    (hl : dist a v ≤ t) (hr : dist u b ≤ t) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * (flagN (dist a v < t) + flagN (dist u b < t)) +
        flagN (lowClaim X D s t e a u) + flagN (lowClaim X D s t (-e) b v) := by
  have hn := h.not_opposite G J
  have hp : lowP X D s t e a b = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro k
    obtain ⟨z,F⟩ := lowP_of_pos k
    exact F.no_corner h
  rw [lowCostJump,lowCostJump,J.lowL_corner t h,J.rev.lowL_corner t h.rev,
    J.lowL_across G h,J.rev.lowL_across G h.rev,hp,lowE_zero hn]
  have h₁ := lowE_le X D s t e a b
  have h₂ := lowP_le X D s t e u v
  have left (k : t ≤ dist u b) : lowClaim X D s t e a u :=
    ⟨b,v,J,h.pins.2,hl,hr,fun _ => k,fun h => (hn h).elim⟩
  have right (k : t ≤ dist a v) : lowClaim X D s t (-e) b v :=
    J.claim_both h.pins.1 hl hr (fun _ => k) (fun h => (hn h).elim)
  rcases hl.lt_or_eq with l|l <;> rcases hr.lt_or_eq with r|r
  · rw [flagN_of l,flagN_of r];omega
  · have k := J.swap.rev.lowP_single (r.ge.trans_eq (dist_comm ..))
    rw [lowP_rev] at k
    rw [flagN_of l,flagN_of (left r.ge)];omega
  · have k := J.swap.lowP_single l.ge
    rw [flagN_of r,flagN_of (right l.ge)];omega
  have k := J.swap.lowP_single l.ge
  rw [flagN_of (left r.ge),flagN_of (right l.ge)]
  by_cases g : 0 < lowP X D s t e u v
  · have := J.lowE_one l.ge r.ge g
    omega
  omega

end Jump
end

section
namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma low_no_end (G : LowThird X D s t) (ha : a ∉ active X D) :
    lowL X D s t e a b = 0 ∧ lowL X D s t e u v = 0 := by
  constructor
  · apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨z,F⟩ := lowL_of_pos h
    exact ha F.va
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨z,F⟩ := lowL_of_pos h
  exact ha (G.pin_partner F.va J.end_left.toBase)

lemma lowP_flat (G : LowThird X D s t) (h : dist a v = t)
    (hn : ¬lowCorner X D s e a b) :
    lowCostJump X D s t e a b ≤ flagN (dist u b < t) + flagN (a ∈ active X D) := by
  have k := h.ge.trans_eq (dist_comm ..)
  rw [lowCostJump,J.rev.lowL_zero k,lowE_zero hn]
  have lp := J.rev.lowP_single k
  rw [lowP_rev] at lp
  by_cases l : 0 < lowL X D s t e a b
  · obtain ⟨z,F⟩ := lowL_of_pos l
    have := (lowPL X D s t e a b).resolve_right l.ne'
    rw [flagN_of (F.plain J),flagN_of F.va]
    have := lowL_le X D s t e a b
    omega
  by_cases ha : a ∈ active X D
  · rw [flagN_of ha];omega
  by_cases r : dist u b < t
  · rw [flagN_of r];omega
  by_cases p : 0 < lowP X D s t e a b
  · obtain ⟨z,H⟩ := lowP_of_pos p
    exact (ha (G.pin_partner (H.pinned J.start.toBase (not_lt.mp r)) J.end_left.toBase)).elim
  omega

lemma low_pair_flat (G : LowThird X D s t) (h : dist a v = t)
    (hn : ¬lowCorner X D s e a b) (hk : ¬lowCorner X D s e u v) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * flagN (dist u b < t) + flagN (a ∈ active X D) + flagN (b ∈ active X D) := by
  have l := J.lowP_flat G h hn
  have r := J.swap.rev.lowP_flat G ((dist_comm ..).trans h) fun k => hk (by simpa using k.rev)
  have hv : v ∈ active X D ↔ b ∈ active X D :=
    ⟨fun k => G.pin_partner k J.end_right.toBase,fun k => G.pin_partner k J.finish.toBase⟩
  rw [lowCostJump_rev,dist_comm b u,hv] at r
  omega

lemma low_no_corner (G : LowThird X D s t)
    (hn : ¬lowCorner X D s e a b) (hk : ¬lowCorner X D s e u v) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      4 + flagN (a ∈ active X D) + flagN (b ∈ active X D) := by
  rw [lowCostJump,lowCostJump,lowE_zero hn,lowE_zero hk]
  have a₁ := lowL_le X D s t e a b
  have a₂ := lowL_le X D s t (-e) b a
  have b₁ := lowL_le X D s t e u v
  have b₂ := lowL_le X D s t (-e) v u
  have c₁ := lowP_le X D s t e a b
  have c₂ := lowP_le X D s t e u v
  have p₁ := lowPL X D s t e a b
  have p₂ := lowPL X D s t (-e) b a
  have p₃ := lowPL X D s t e u v
  have p₄ := lowPL X D s t (-e) v u
  rw [lowP_rev] at p₂ p₄
  by_cases h : a ∈ active X D
  case neg => obtain ⟨_,_⟩ := J.low_no_end G h;omega
  by_cases k : b ∈ active X D
  case neg => obtain ⟨_,_⟩ := J.rev.low_no_end G k;omega
  rw [flagN_of h,flagN_of k]
  have r := J.lowL_both t
  have s := J.rev.lowL_both t
  omega

lemma low_plain (G : LowThird X D s t) (hl : dist a v ≤ t) (hr : dist u b ≤ t)
    (hn : ¬lowCorner X D s e a b) (hk : ¬lowCorner X D s e u v) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * (flagN (dist a v < t) + flagN (dist u b < t)) +
        flagN (lowClaim X D s t e a u) + flagN (lowClaim X D s t (-e) b v) := by
  have h₁ : flagN (b ∈ active X D) ≤ flagN (lowClaim X D s t e a u) :=
    flagN_mono fun hb => ⟨b,v,J,hb,hl,hr,fun k => (hn k).elim,fun k => (hk k).elim⟩
  have h₂ : flagN (a ∈ active X D) ≤ flagN (lowClaim X D s t (-e) b v) :=
    flagN_mono fun ha => J.claim_both ha hl hr (fun k => (hn k).elim) (fun k => (hk k).elim)
  rcases hl.lt_or_eq with l|l
  · rcases hr.lt_or_eq with r|r
    · have := J.low_no_corner G hn hk
      rw [flagN_of l,flagN_of r]
      omega
    have := J.rev.low_pair_flat G ((dist_comm ..).trans r)
      (fun k => hn (by simpa using k.rev)) (fun k => hk (by simpa using k.rev))
    rw [lowCostJump_rev,lowCostJump_rev,dist_comm v a] at this
    omega
  have := J.low_pair_flat G l hn hk
  omega

end Jump
end

section
namespace Jump
variable (J : Jump (outer X D s) e a b u v)
include J

lemma low_flagged (G : LowThird X D s t) (h : dist a v = s) :
    lowCostJump X D s t e a b ≤ flagN (dist u b < t) := by
  have ht := G.lt.trans_eq h.symm
  have hp : lowP X D s t e a b = 0 :=
    Nat.eq_zero_of_not_pos fun k => ht.not_ge (J.lowP_force k).1
  have he : lowE X D s t e a b = 0 :=
    Nat.eq_zero_of_not_pos fun k => ht.not_ge (J.lowE_force k).1
  rw [lowCostJump,J.rev.lowL_zero (ht.le.trans_eq (dist_comm ..)),hp,he]
  rcases lt_or_ge (dist u b) t with k|k
  · rw [flagN_of k]
    simpa using J.lowL_marked h
  rw [J.lowL_zero k];simp

lemma low_marker (G : LowThird X D s t) (h : dist a v = s) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤ 2*flagN (dist u b < t) := by
  have h₁ := J.low_flagged G h
  have h₂ := J.swap.rev.low_flagged G ((dist_comm ..).trans h)
  rw [lowCostJump_rev,dist_comm b u] at h₂
  omega

lemma low_class (G : LowThird X D s t) : dist u b = s ∨ dist u b ≤ t := by
  apply or_iff_not_imp_left.mpr
  intro hn
  apply G.cap_t (outer_X J.other.left) (outer_X J.edge.right)
  apply LE.le.lt_of_ne _ hn
  apply G.cap _ (outer_X J.other.left) _ (outer_X J.edge.right)
  intro h
  have B := G.pin_base (outer_X J.other.left) (outer_X J.edge.right) h
  exact J.not_bp ((G.base_outer B.left).mpr B)

lemma low_pair (G : LowThird X D s t) :
    lowCostJump X D s t e a b + lowCostJump X D s t e u v ≤
      2 * (flagN (dist a v < t) + flagN (dist u b < t)) +
        flagN (lowClaim X D s t e a u) + flagN (lowClaim X D s t (-e) b v) := by
  rcases J.swap.low_class G with m|hl
  · have := J.low_marker G m
    omega
  rcases J.low_class G with m|hr
  · have := J.swap.low_marker G m
    omega
  by_cases h : lowCorner X D s e a b
  · exact J.low_corner_pair G h hl hr
  by_cases k : lowCorner X D s e u v
  · have r := J.swap.low_corner_pair G k hr hl
    have eq₁ : lowClaim X D s t e u a ↔ lowClaim X D s t e a u :=
      ⟨fun h => h.swap G,fun h => h.swap G⟩
    have eq₂ : lowClaim X D s t (-e) v b ↔ lowClaim X D s t (-e) b v :=
      ⟨fun h => h.swap G,fun h => h.swap G⟩
    rw [eq₁,eq₂] at r
    omega
  exact J.low_plain G hl hr h k

end Jump
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma lowClaim.no_frame (h : lowClaim X D s t e a u) (G : LowThird X D s t)
    (H : Frame (outer X D s) e s t a u z w) : False := by
  obtain ⟨b,v,J,_,k,_⟩ := h
  obtain rfl := J.other.unique H.last
  apply G.lt.not_ge
  rw [dist_comm] at k
  exact H.right.elim (fun B => (G.base_s B).trans k) fun h => h.2.ge.trans k

lemma lowClaim.no_frames (h : lowClaim X D s t e a u) (G : LowThird X D s t) (hf : f^2=1) :
    (a,u) ∉ innerFrames X D s t f := by
  intro k
  obtain ⟨z,w,H⟩ := mem_frameBases.mp (mem_inter.mp k).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans h.seam.sign.symm) with rfl|rfl
  · exact h.no_frame G H
  exact (h.swap G).no_frame G (by simpa using H.rev)

lemma lowClaim.vacant (h : lowClaim X D s t e a u) (G : LowThird X D s t) (hf : f^2=1)
    (ha : a ∈ innerEnds X D s) : (a,u) ∈ vacantFrames X D s t f := by
  obtain ⟨hu,hs⟩ := G.inner_mate ha h.seam.toBase
  refine mem_sdiff.mpr ⟨mem_links.mpr ⟨ha,hu,hs⟩,fun k => ?_⟩
  exact (mem_union.mp k).elim (h.no_frames G hf)
    (fun l => (h.swap G).no_frames G hf (mem_swap_image.mp l))

def lowClaims (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ bases (active X D), flagN (lowClaim X D s t e m.1 m.2)

def lowCollected (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ seams (outer X D s) e, flagN (lowClaim X D s t e m.1 m.2)

lemma LowThird.vacancy (G : LowThird X D s t) (e : ℝ) (hf : f^2=1) :
    lowCollected X D s t e ≤ lowClaims X D s t e + (vacantFrames X D s t f).card := by
  let P := fun m : Pt × Pt => lowClaim X D s t e m.1 m.2
  have h : (seams (outer X D s) e).filter P ⊆
      (bases (active X D)).filter P ∪ vacantFrames X D s t f := by
    rintro ⟨a,u⟩ hm
    have k : lowClaim X D s t e a u := (mem_filter.mp hm).2
    rcases mem_union.mp k.seam.left with ha|ha
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_bases.mpr
        ((G.base_outer ha).mp k.seam.toBase),k⟩)
    exact mem_union_right _ (k.vacant G hf ha)
  rw [lowCollected,lowClaims,flags_card _ P,flags_card _ P]
  exact (card_le_card h).trans (card_union_le ..)

lemma LowThird.claims_sum (G : LowThird X D s t) (e : ℝ) :
    (∑ m ∈ allJumps X D s e, flagN (lowClaim X D s t e m.1 (mates (outer X D s) e m).1)) +
    (∑ m ∈ allJumps X D s e, flagN (lowClaim X D s t (-e) m.2 (mates (outer X D s) e m).2)) =
    lowCollected X D s t e + lowCollected X D s t (-e) := by
  have h := G.edge_sum e (fun a u => flagN (lowClaim X D s t e a u))
  have k := G.edge_sum (-e) (fun b v => flagN (lowClaim X D s t (-e) b v))
  have r := rev_jump_sum X D s e (fun m => flagN (lowClaim X D s t (-e) m.1
    (facing (outer X D s) (-e) m.1)))
  exact congrArg₂ Nat.add h (r.trans k)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma jump_total (e : ℝ) :
    2*lowJumpBill X D s t e ≤ 4*(shortJumps (outer X D s) e t).card +
      lowCollected X D s t e + lowCollected X D s t (-e) := by
  let C := outer X D s
  let F := fun m : Pt × Pt => lowCostJump X D s t e m.1 m.2
  have h : ∀ m ∈ allJumps X D s e, F m + F (mates C e m) ≤
      2 * (flagN (∃ u v, Jump C e m.1 m.2 u v ∧ dist m.1 v < t) +
        flagN (∃ u v, Jump C e m.1 m.2 u v ∧ dist u m.2 < t)) +
      flagN (lowClaim X D s t e m.1 (mates C e m).1) +
      flagN (lowClaim X D s t (-e) m.2 (mates C e m).2) := by
    intro m hm
    have J := mate_jump hm
    apply (J.low_pair G).trans
    apply Nat.add_le_add _ le_rfl
    apply Nat.add_le_add _ le_rfl
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (flagN_mono fun h => ⟨_,_,J,h⟩)
      (flagN_mono fun h => ⟨_,_,J,h⟩))
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_mates,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_add_distrib,flags_card,flags_card,add_assoc] at k
  rw [G.claims_sum] at k
  change lowJumpBill X D s t e + lowJumpBill X D s t e ≤
    2*((shortJumps C e t).card + (backJumps C e t).card) +
      (lowCollected X D s t e + lowCollected X D s t (-e)) at k
  have := back_le C e t
  change _ ≤ 4*(shortJumps C e t).card + _ + _
  omega

lemma after_jumps (he : e^2=1) :
    8 + 4*(lowSpare X D s t).card + lowRemain X D s t e ≤
      lowClaims X D s t e + lowClaims X D s t (-e) +
      2*(doubleFrames X D s t e).card + 2*lowOddBill X D s t := by
  have := G.invoice he
  have := G.total_cover he
  have := G.jump_total e
  have := G.vacancy e he
  have := G.vacancy (-e) he
  omega

end LowThird
end

section
lemma double_axis_value {W U V P Z M N : ℝ}
    (hw : 0 < W) (_hu : 0 ≤ U) (hu' : U ≤ W) (hv : 0 ≤ V) (hv' : V ≤ W)
    (h₁ : W*Z = U*V) (h₂ : P^2 = Z*(4*W-U-V+P))
    (hm : 4*M^2 = 4*V*(W+P)-(V+P)^2)
    (hn : 4*N^2 = 4*V*W-(V+P-Z)^2) (hp : 0 ≤ M*N) :
    4*M*N = 2*V*(W+P+W-Z)-(V+P)*(V+P-Z) := by
  let Q := 2*V*(W+P+W-Z)-(V+P)*(V+P-Z)
  have pos : 0 ≤ Q := by
    apply nonneg_of_mul_nonneg_right _ hw
    have h₃ : 0 ≤ (4*W-V)*W-U*(4*W-U) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 3*W-U by linarith only [hw,hu']),
        mul_nonneg (sub_nonneg.mpr hv') hw.le]
    unfold Q
    linarith only [congrArg (fun u => W*u) h₂,
      congrArg (fun u => u*(4*W-U)) h₁,mul_nonneg hv h₃]
  apply (sq_eq_sq₀ (by linarith only [hp]) pos).mp
  calc
    (4*M*N)^2 = 4*M^2*(4*N^2) := by ring
    _ = _ := by
      rw [hm,hn]
      unfold Q
      linarith only [congrArg (fun v => 4*V^2*v) h₂,congrArg (fun v => 4*V*Z*v) h₁]

lemma mirror_products {a y b w : Pt}
    (hay : dist a y = D) (hab : dist a b = s)
    (hyw : dist y w = s) (hbw : dist b w = t)
    (h₂ : (D^2-s^2)^2 = (D^2+t^2-2*s^2)*(4*s^2-l-dist y b^2+(D^2-s^2)))
    (h₁ : s^2*(D^2+t^2-2*s^2) = l*dist y b^2)
    (hl : 0 ≤ l) (hl' : l ≤ s^2) (hyb : dist y b ≤ s)
    (hs : 0 < s) (hn : y ≠ b) (h : 0 ≤ turn y b a*turn y b w) :
    dist a w^2 = D^2+t^2-2*s^2 := by
  have ha : 2*along y b a = dist y b^2+(D^2-s^2) := by
    have hh := along_eq y b a
    rw [dist_comm y a,hay,dist_comm b a,hab] at hh
    linarith only [hh]
  have hw : 2*along y b w = dist y b^2+(D^2-s^2)-(D^2+t^2-2*s^2) := by
    have hh := along_eq y b w
    rw [hyw,hbw] at hh
    linarith only [hh]
  have hh := double_axis_value (M:=turn y b a) (N:=turn y b w)
    (sq_pos_of_pos hs) hl hl' (sq_nonneg _) (sq_cap hyb) h₁ h₂
  have ca := coords y b a
  have cw := coords y b w
  rw [dist_comm y a,hay] at ca
  rw [hyw] at cw
  have h₃ := hh (by linarith only [ca,congrArg (fun v : ℝ => v^2) ha])
    (by linarith only [cw,congrArg (fun v : ℝ => v^2) hw]) h
  apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hn)).ne'
  linarith only [coords_dist y b a w,ca,cw,h₃,congrArg₂ (· * ·) ha hw]
end

section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

lemma ap_le : dist a p ≤ s :=
  (dist_comm ..).trans_le (G.rest_limit (inner_rest H.hp) (active_sub H.ha))

lemma yb_le : dist y b ≤ s := (H.swap G.toTop).ap_le G

lemma mirror_side (hw : w ∈ X) (hyw : dist y w = s) (hbw : dist b w = t) :
    Spin e y b w := by
  have hp := G.rest_limit (inner_rest H.hp) hw
  have ha := along_eq y b p
  rw [H.yp,dist_comm b p,H.pb G.toTop] at ha
  have hb := along_eq y b w
  rw [hyw,hbw] at hb
  have hc := along_eq y p w
  rw [H.yp,hyw] at hc
  have hd := coord_dot y b w p
  rw [along_commute y w p] at hd
  have hv := H.J.other.ne
  apply H.J.swap.back.transport H.J.edge.sign
  have hu : 0 < dist y b^2 * (s^2+t^2-dist y b^2) :=
    mul_pos (sq_pos_of_pos (dist_pos.mpr hv))
      (by linarith only [sq_cap (H.yb_le G),sq_pos_of_pos G.tpos])
  linarith only [hd,hu,congrArg₂ (· * ·) hb ha,
    congrArg (fun z => dist y b^2*z) hc,
    mul_le_mul_of_nonneg_left (sq_cap hp) (sq_nonneg (dist y b))]

lemma mirror_dist (hw : w ∈ X) (hyw : dist y w = s) (hbw : dist b w = t) :
    dist a w^2 = D^2+t^2-2*s^2 := by
  have hh := mul_pos H.J.swap.front (H.mirror_side G hw hyw hbw)
  rw [mul_mul_mul_comm,← sq,H.J.edge.sign,one_mul] at hh
  have hm := H.metric G.toThird
  exact mirror_products (H.ay G.toTop) H.ab hyw hbw hm.2 hm.1 (sq_nonneg _)
    (sq_cap (H.ap_le G)) (H.yb_le G) G.positive H.J.other.ne hh.le

lemma whole_side : s^2*dist a z^2 = dist a p^2*(4*s^2-dist a p^2) := by
  have hu := H.reflect G.toThird
  have h₁ := along_eq p b a
  have h₂ := along_eq p b z
  rw [H.pb G.toTop,dist_comm p a,dist_comm b a,H.ab] at h₁
  rw [H.pb G.toTop,dist_comm p z,← hu,dist_comm b z,H.zb] at h₂
  have h₃ := coords_dist p b a z
  have h₄ := coords p b a
  have ht : turn p b a = -turn p b z := by
    rw [turn_rev p b a,turn_rev p b z,(H.swap G.toTop).turn_eq G.toThird]
  have he : along p b z = along p b a := by linarith only [h₁,h₂]
  rw [H.pb G.toTop,he,show turn p b z = -turn p b a by rw [ht,neg_neg]] at h₃
  rw [H.pb G.toTop,dist_comm p a] at h₄
  linarith only [h₃,h₄,congrArg (fun v : ℝ => v^2) h₁]

end DoubleGap
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma mirror_half {S U V A B T L : ℝ} (hS : 0 < S) (hU : U ≤ S) (hV : V ≤ S)
    (h₁ : S*A = U*(4*S-U)) (h₂ : S*B = V*(4*S-V))
    (h₃ : 2*L ≤ A+B+2*T) (ha : A ≤ T) (hb : B ≤ T) : U-V ≤ 2*T-L := by
  by_cases h : U ≤ V
  · linarith only [h,h₃,ha,hb]
  apply le_of_mul_le_mul_left _ hS
  have h₄ : A-B ≤ 2*(2*T-L) := by linarith only [ha,h₃]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ hS.le,
    mul_nonneg (sub_nonneg.mpr (not_le.mp h).le)
      (show 0 ≤ 2*S-U-V by linarith only [hU,hV])]

lemma mirror_length {S U V P Z A B T L : ℝ} (hS : 0 < S) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hU : U ≤ S) (hV : V ≤ S) (hl : T < S) (hp : P = L-S) (hz : Z=L+T-2*S)
    (h₀ : S*Z = U*V) (h : P^2=Z*(4*S-U-V+P))
    (h₁ : S*A = U*(4*S-U)) (h₂ : S*B = V*(4*S-V))
    (h₃ : 2*L ≤ A+B+2*T) (ha : A ≤ T) (hb : B ≤ T) :
    U+V+S ≤ 2*T := by
  have h₄ := mirror_half hS hU hV h₁ h₂ h₃ ha hb
  have h₅ := mirror_half hS hV hU h₂ h₁ (by rwa [add_comm B A] : 2*L ≤ B+A+2*T) hb ha
  have hk : (U+V-P)*(U+V+P-Z)=(U-V)^2 := by linarith only [h,h₀]
  have hg : 0 < U+V+P-Z := by linarith only [hu,hv,hp,hz,hl]
  have hm : (U-V)^2 ≤ (2*T-L)*(U+V+P-Z) := by
    rcases le_total V U with k|k
    · rw [sq]
      exact mul_le_mul h₄ (by linarith only [hv,hp,hz,hl]) (sub_nonneg.mpr k)
        ((sub_nonneg.mpr k).trans h₄)
    rw [show (U-V)^2=(V-U)*(V-U) by ring]
    exact mul_le_mul h₅ (by linarith only [hu,hp,hz,hl]) (sub_nonneg.mpr k)
      ((sub_nonneg.mpr k).trans h₅)
  linarith only [le_of_mul_le_mul_right (hk.le.trans hm) hg,hp]

lemma LowThird.mirror_conflict (G : LowThird X D s t) (ha : a ∈ X) (hw : w ∈ X)
    (hn : a ≠ w) (hd : dist a w^2=D^2+t^2-2*s^2)
    (hm : (D^2-s^2)^2 = (D^2+t^2-2*s^2)*(4*s^2-l-r+(D^2-s^2)))
    (h : l+r+s^2 ≤ 2*t^2) : False := by
  obtain ⟨d,M⟩ := G.minimal
  have hl := M.le ha hw hn
  have ht := (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt
  have he := Real.sq_sqrt (show 0 ≤ 4*s^2-t^2 by linarith only [ht,sq_nonneg s])
  let R := Real.sqrt (4*s^2-t^2)
  have hu : D^2-s^2-dist a w^2 < R*dist a w := by
    unfold R
    linarith only [G.separation M,(sq_le_sq₀ M.pos.le dist_nonneg).mpr hl,mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (4*s^2-t^2))]
  have hv := (sq_lt_sq₀ (by linarith only [ht,hd] : 0 ≤ D^2-s^2-dist a w^2)
    (show 0 ≤ R*dist a w from mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mpr hu
  rw [mul_pow,show R^2=4*s^2-t^2 from he] at hv
  rw [← hd] at hm
  linarith only [hv,hm,mul_le_mul_of_nonneg_left h (sq_nonneg (dist a w)),
    congrArg (fun x => dist a w^2*x) hd]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
def LowRoom (X : Finset Pt) (D s : ℝ) : Prop :=
  3 ≤ components X D ∨ 3 ≤ (innerEnds X D s).card

lemma Step.over (L : Step C e a p) (K : Step C e p z)
    (hx : x ∈ C) (hax : a ≠ x) (hzx : z ≠ x) (hpx : p ≠ x) :
    Spin e a z x :=
  (L.held.mid_spin L.right K.right hx L.left (K.side hx hpx hzx) (L.side hx hax hpx).rot).rot.rot

namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

lemma pins_side : Step (active X D) e a z := by
  refine ⟨G.held,H.J.edge.sign,H.ha,H.hz,H.az,?_⟩
  intro w hw haw hzw
  exact H.J.edge.over H.K.edge (pin_outer hw) haw hzw (active_ne_inner hw H.hp).symm

lemma other_inner (h : 3 ≤ (innerEnds X D s).card) :
    ∃ w ∈ innerEnds X D s, p ≠ w ∧ Spin e a w y := by
  have h₀ : ¬innerEnds X D s ⊆ ({p,b} : Finset Pt) := by
    intro k
    have hl := (card_le_card k).trans (card_insert_le ..)
    rw [card_singleton] at hl
    omega
  obtain ⟨w,hw,hn⟩ := not_subset.mp h₀
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨d,F⟩ := G.outer_paired.pair (inner_outer hw)
  have hd := (G.inner_mate hw F).1
  have hpd : p ≠ d := by
    intro he
    subst d
    exact (H.K.start.last F.flip hn.2).skew (spin_neg.mp (H.J.finish.last F.flip hn.2))
  have hy := (H.swap G.toTop).ha
  rcases G.outer_held.spin_or H.J.edge.sign H.J.edge.left F.left H.J.other.left
    (active_ne_inner H.ha hw) H.J.start.ne (active_ne_inner hy hw).symm with k|k
  · exact ⟨w,hw,Ne.symm hn.1,k⟩
  exact ⟨d,hd,hpd,spin_neg.mp (H.J.start.toBase.cross F (sign_neg H.J.edge.sign) k.rev
    (active_ne_inner H.ha hd) (active_ne_inner hy hd))⟩

lemma outer_short (h : LowRoom X D s) : dist a z ≤ t := by
  rcases h with h|h
  · exact Broad.side ⟨G.toThird,h⟩ (H.pins_side G)
  obtain ⟨w,hw,hn,k⟩ := H.other_inner G h
  have hh := (dist_comm ..).trans_le (G.rest_limit (inner_rest hw) (active_sub H.ha))
  have ha : dist a w < dist a y := hh.trans_lt (G.gap.trans_eq (H.ay G.toTop).symm)
  have r := H.J.edge.over H.K.edge (inner_outer hw) (active_ne_inner H.ha hw)
    (active_ne_inner H.hz hw) hn
  have hx := G.outer_paired.toMutual.incline_dir H.J.edge.left H.K.edge.right
    (inner_outer hw) H.J.other.left r k ⟨y,H.J.other.left,ha⟩
  exact G.cap_t (active_sub H.ha) (active_sub H.hz) ((hx.resolve_right ha.asymm).trans_le hh)

end DoubleGap
end

section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

lemma mirror_sum (h : LowRoom X D s) :
    dist a p^2 + dist y b^2 + s^2 ≤ 2*t^2 := by
  have h₁ : 2*D^2 ≤ dist a z^2+dist y x^2+2*t^2 := by
    have hh := four_le a y z x
    rw [H.ay G.toTop,H.zx G.toTop,H.ax,H.yz] at hh
    linarith only [hh]
  have hm := H.metric G.toThird
  exact mirror_length (sq_pos_of_pos G.positive) (sq_nonneg _) (sq_nonneg _)
    (sq_cap (H.ap_le G)) (sq_cap (H.yb_le G))
    ((sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt) rfl rfl hm.1 hm.2
    (H.whole_side G) ((H.swap G.toTop).whole_side G) h₁ (sq_cap (H.outer_short G h))
      (sq_cap ((H.swap G.toTop).outer_short G h))

lemma no_mirror (h : LowRoom X D s) (hw : w ∈ X) (hyw : dist y w = s) (hbw : dist b w = t) :
    False := by
  have hn : a ≠ w := by
    intro he
    subst w
    exact G.gap.ne (hyw.symm.trans ((dist_comm ..).trans (H.ay G.toTop)))
  exact G.mirror_conflict (active_sub H.ha) hw hn (H.mirror_dist G hw hyw hbw)
    (H.metric G.toThird).2 (H.mirror_sum G h)

end DoubleGap
end

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma inner_border (hr : ¬Dry X D s) (hs : (innerEnds X D s).card ≤ 2)
    (he : e^2=1) : (borderSteps X D s e).Nonempty := by
  obtain ⟨p,hp,q,hq,h⟩ := G.has_inside hr
  have hi : p ∈ innerEnds X D s := mem_pin hp hq h
  obtain ⟨b,B⟩ := G.outer_paired.pair (inner_outer hi)
  obtain ⟨hb,_⟩ := G.inner_mate hi B
  obtain ⟨a,L⟩ := G.outer_paired.retreat he (inner_outer hi)
  have ha : a ∈ active X D := by
    rcases mem_union.mp L.left with k|k
    · exact k
    have hu := card_erase_add_one hi
    have hl : ((innerEnds X D s).erase p).card ≤ 1 := by omega
    obtain rfl : a = b := card_le_one.mp hl _ (mem_erase.mpr ⟨L.ne,k⟩)
      _ (mem_erase.mpr ⟨B.ne.symm,hb⟩)
    exact (G.outer_paired.no_side L B.flip).elim
  rcases G.outer_paired.shared L with ⟨c,U,V⟩|⟨u,v,J⟩
  · exact (active_inner_out (G.pin_partner ha U.toBase) (G.inner_mate hi V.toBase).1).elim
  exact ⟨(a,p),J.mem ha hi⟩

lemma room_of_unused (hx : (unused X D s).Nonempty) : LowRoom X D s := by
  by_contra hh
  have h₁ : ¬3 ≤ components X D := fun h => hh (.inl h)
  have h₂ : ¬3 ≤ (innerEnds X D s).card := fun h => hh (.inr h)
  have := G.two_components
  have hu := card_pos.mpr hx
  have := G.unused_lt
  have := G.isolated_bound
  have F : TightLow X D s t := ⟨G,by omega⟩
  have hn : hubs X D = ∅ := by
    by_contra! k
    have := (G.two_isolate (by omega) k).2.1
    omega
  have h₃ : solos X D s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨a,ha,haz⟩ := solo_owner hz
    have k := F.solo_hub ha hz haz
    rw [hn] at k
    exact notMem_empty _ k
  have hv := G.bare_size hn
  have he : (1:ℝ)^2 = 1 := by norm_num
  have hp := card_pos.mpr (G.inner_border (G.four_wet (by omega)) (by omega) he)
  have := G.open_count he
  have := G.corner_limit 1
  have h := G.cornersY_count he
  rw [G.no_fixed,card_empty] at h
  have hs : (solos X D s).card + (cornersY X D s).card = (singleEnd X D s).card :=
    card_sdiff_add_card_eq_card (show cornersY X D s ⊆ singleEnd X D s from heavy_sub)
  rw [h₃,card_empty] at hs
  have := point_sum X D s
  have := G.toBad.nine
  omega

end LowThird
end

section
namespace DoubleGap
variable (H : DoubleGap X D s t e p b a y z x) (G : LowThird X D s t)
include H G

omit G in
lemma no_claim (h : lowClaim X D s t e a y) : False := by
  obtain ⟨q,v,J,hq,_⟩ := h
  obtain rfl := H.J.edge.unique J.edge
  exact active_inner_out hq H.hp

lemma fixed (F : LowLeg X D s t (-e) y a w) : p = w := by
  rcases F.kind with ⟨L,_⟩|⟨W,_⟩
  · exact H.J.edge.unique (by simpa using L.rev)
  have hw := G.jump_hit H.J.swap W.edge.left W.rz W.az (spin_neg.mp W.dir) H.ab
  exact (active_inner_out (last_pin W.hz (inner_X H.hb) hw) H.hb).elim

lemma large_leg (hr : LowRoom X D s) (F : LowRow X D s t e a y i j) :
    dist i a = D := by
  apply F.cases.resolve_right
  intro hi
  obtain rfl := H.fixed G F.other
  exact (H.swap G.toTop).no_mirror G hr F.xz ((dist_comm ..).trans hi)
    ((dist_comm ..).trans (F.small_value hi))

lemma price (hr : LowRoom X D s) :
    (lowSide X D s t e a y).card ≤ flagN (a ∈ hubs X D) := by
  have hs : (lowSide X D s t e a y).card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm n hn
    have F := mem_lowSide.mp hm
    have K := mem_lowSide.mp hn
    exact Prod.ext (F.unique_left K ((H.large_leg G hr F.toLowRow).trans
      (H.large_leg G hr K.toLowRow).symm)) ((H.fixed G F.other).symm.trans (H.fixed G K.other))
  by_cases k : (lowSide X D s t e a y).Nonempty
  · obtain ⟨m,hm⟩ := k
    have F := mem_lowSide.mp hm
    have h := hub_of F.xa F.xz F.xu F.dir.bc
      ((dist_comm ..).trans (H.large_leg G hr F.toLowRow)) F.au
    rwa [flagN_of h]
  rw [not_nonempty_iff_eq_empty.mp k,card_empty]
  exact Nat.zero_le _

lemma reserve (hr : LowRoom X D s) : 2 ≤ lowReserve X D s t e a y := by
  have hl := H.price G hr
  have hu := (H.swap G.toTop).price G hr
  have k : flagN (a ∈ hubs X D) + flagN (y ∈ hubs X D) ≤ 1 := by
    by_cases ha : a ∈ hubs X D
    · have hy := (mem_sdiff.mp (G.seam_leaf ((G.seam_outer H.ha).mp H.J.seam) ha)).2
      rw [flagN_off hy,flagN_of ha]
    rw [flagN_off ha,zero_add]
    exact flagN_le _
  have := lowReserve_eq X D s t e a y
  have := lowCost_eq X D s t e a y
  have := lowCost_eq X D s t e y a
  omega

end DoubleGap
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def lowDouble (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  LowRoom X D s ∧ ∃ p b z x, DoubleGap X D s t e p b a u z x

def lowTicket (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  flagN (lowClaim X D s t e a u) + flagN (lowDouble X D s t e a u)

def lowTickets (X : Finset Pt) (D s t e : ℝ) :=
  ∑ m ∈ bases (active X D), lowTicket X D s t e m.1 m.2

lemma lowTicket_le (X : Finset Pt) (D s t e : ℝ) (a u : Pt) : lowTicket X D s t e a u ≤ 1 := by
  unfold lowTicket
  by_cases h : lowDouble X D s t e a u
  · obtain ⟨_,p,b,z,x,H⟩ := h
    rw [flagN_off H.no_claim,zero_add]
    exact flagN_le _
  rw [flagN_off h,add_zero]
  exact flagN_le _

lemma lowTicket_small (h : ¬LowRoom X D s) (e : ℝ) (t : ℝ) :
    lowTickets X D s t e = lowClaims X D s t e := by
  simp [lowTickets,lowClaims,lowTicket,lowDouble,h,flagN]

lemma lowDouble.reserve (h : lowDouble X D s t e a u) (G : LowThird X D s t) :
    2 ≤ lowReserve X D s t e a u := by
  obtain ⟨hr,p,b,z,x,H⟩ := h
  exact H.reserve G hr

lemma lowTicket.swap (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    lowTicket X D s t e u a = lowTicket X D s t e a u := by
  have h : lowClaim X D s t e u a ↔ lowClaim X D s t e a u :=
    ⟨fun H => H.swap G,fun H => H.swap G⟩
  have k : lowDouble X D s t e u a ↔ lowDouble X D s t e a u := by
    constructor <;> rintro ⟨hr,p,b,z,x,H⟩ <;> exact ⟨hr,b,p,x,z,H.swap G.toTop⟩
  rw [lowTicket,lowTicket,h,k]

lemma LowThird.double_small (G : LowThird X D s t) (e : ℝ) (h : ¬LowRoom X D s) :
    (doubleFrames X D s t e).card ≤ 2 := by
  have hl : (innerEnds X D s).card ≤ 2 := by
    by_contra! k
    exact h (.inr k)
  apply le_trans _ hl
  apply card_le_card_of_injOn Prod.fst
  · intro m hm
    obtain ⟨_,_,_,_,H⟩ := G.double_of_mem hm
    exact H.hp
  intro m hm n hn hmn
  obtain ⟨_,_,_,_,H⟩ := G.double_of_mem hm
  obtain ⟨_,_,_,_,K⟩ := G.double_of_mem hn
  exact Prod.ext hmn (H.K.start.unique (hmn.symm ▸ K.K.start))

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma ticket_cost (hr : LowRoom X D s) (e : ℝ) :
    lowClaims X D s t e + (doubleFrames X D s t e).card ≤ lowTickets X D s t e ∧
    lowClaims X D s t (-e) + (doubleFrames X D s t e).card ≤ lowTickets X D s t (-e) := by
  simp only [lowTickets,lowTicket,sum_add_distrib,lowClaims]
  constructor
  · apply Nat.add_le_add_left
    rw [flags_card]
    apply relation_bound (fun m n => ∃ z x, DoubleGap X D s t e m.1 m.2 n.1 n.2 z x)
    · intro m hm
      obtain ⟨a,y,z,x,H⟩ := G.double_of_mem hm
      exact ⟨(a,y),mem_filter.mpr ⟨mem_bases.mpr ((G.base_outer H.ha).mp H.J.start.toBase),
        hr,m.1,m.2,z,x,H⟩,z,x,H⟩
    rintro m _ n _ o _ ⟨_,_,H⟩ ⟨_,_,K⟩
    exact Prod.ext (H.J.edge.unique K.J.edge) (H.J.other.unique K.J.other)
  apply Nat.add_le_add_left
  rw [flags_card]
  apply relation_bound (fun m n => ∃ z x, DoubleGap X D s t (-e) m.1 m.2 n.1 n.2 z x)
  · intro m hm
    obtain ⟨a,y,z,x,H⟩ := G.double_of_mem hm
    exact ⟨(z,x),mem_filter.mpr ⟨mem_bases.mpr ((G.base_outer H.hz).mp H.K.finish.toBase),
      hr,m.1,m.2,a,y,H.rev⟩,a,y,H.rev⟩
  rintro m _ n _ o _ ⟨_,_,H⟩ ⟨_,_,K⟩
  exact Prod.ext (H.J.edge.unique K.J.edge) (H.J.other.unique K.J.other)

lemma after_mirrors (he : e^2=1) (hr : LowRoom X D s) :
    8 + 4*(lowSpare X D s t).card + lowRemain X D s t e ≤ lowTickets X D s t e + lowTickets X D s t (-e) +
      2*lowOddBill X D s t := by
  have := G.after_jumps he
  obtain ⟨_,_⟩ := G.ticket_cost hr e
  omega

end LowThird
end

section
lemma Jump.last_slot (J : Jump (outer X D s) e a b u v)
    (h : dist u b ≤ t) (F : LowLeg X D s t (-e) u a w) :
    LowSlot X D s t e u v a b w := by
  rcases F.kind with ⟨L,k⟩|⟨W,_⟩
  · obtain rfl := J.edge.unique (by simpa using L.rev)
    exact (F.lt.not_ge (k.trans ((dist_comm ..).trans_le h))).elim
  exact ⟨F.toLowThird,J.swap,W.hz,F.edge.left,W.za,spin_neg.mp W.dir⟩

namespace lowClaim
variable (H : lowClaim X D s t e a u)
include H

lemma last (F : LowLeg X D s t (-e) u a w) : dist w u = s := by
  obtain ⟨_,_,J,_,_,h,_⟩ := H
  exact (J.last_slot h F).za

lemma fixed : ¬lowChange X D s t (-e) u a := by
  rintro ⟨z,w,p,q,K,F,_,h⟩
  exact K.gap.ne ((H.last F.toLowLeg).symm.trans h)

lemma zero : (lowSide X D s t e a u).card = 0 ∨ (lowSide X D s t e u a).card = 0 := by
  by_contra! hn
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero hn.1)
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.pos_of_ne_zero hn.2)
  obtain ⟨_,_,J,_,k,h,_⟩ := H
  exact (J.last_slot h (mem_lowSide.mp hm).other).blocked
    (J.swap.last_slot k (mem_lowSide.mp hn).other)

lemma enough (h : ¬lowChange X D s t e a u) (k : ¬lowChange X D s t e u a)
    (G : LowThird X D s t) : 2 ≤ lowReserve X D s t e a u := by
  have := lowReserve_eq X D s t e a u
  have := lowCost_eq X D s t e a u
  have := lowCost_eq X D s t e u a
  have := lowSide_single h H.fixed
  have := lowSide_single k (H.swap G).fixed
  rcases H.zero with l|l <;> omega

lemma no_tight (G : TightLow X D s t) (ha : a ∈ active X D) : False := by
  obtain ⟨_,_,J,_,_,k,_⟩ := H
  exact G.lt.not_ge ((G.marked J ha).symm.trans_le k)

end lowClaim

lemma lowChange.hub (H : lowChange X D s t e a u) : a ∈ hubs X D := by
  obtain ⟨_,_,_,Z⟩ := H.seat
  exact Z.hub

lemma LowThird.claim_three (G : LowThird X D s t) (ha : a ∈ active X D)
    (H : lowClaim X D s t e a u) (h : a ∈ hubs X D) : 3 ≤ components X D := by
  by_contra! hn
  have := G.two_components
  exact H.no_tight (G.two_isolate (by omega) ⟨_,h⟩).2.2 ha
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma tiny_claim (hj : components X D ≤ 2) (ha : a ∈ active X D)
    (H : lowClaim X D s t e a u) : ¬lowChange X D s t e a u :=
  fun k => (G.claim_three ha H k.hub).not_gt (by omega)

lemma tiny_reserve (hj : components X D ≤ 2) (B : Base (active X D) a u)
    (H : lowClaim X D s t e a u) : 2 ≤ lowReserve X D s t e a u :=
  H.enough (G.tiny_claim hj B.left H) (G.tiny_claim hj B.right (H.swap G)) G

lemma tiny_limit (hj : components X D ≤ 2) (e : ℝ) :
    lowClaims X D s t e + lowClaims X D s t (-e) ≤ lowRemain X D s t e := by
  unfold lowClaims lowRemain
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have B := mem_bases.mp hm
  have : flagN (lowClaim X D s t e m.1 m.2) ≤ 1 := flagN_le _
  have : flagN (lowClaim X D s t (-e) m.1 m.2) ≤ 1 := flagN_le _
  by_cases h : lowClaim X D s t e m.1 m.2
  · have := G.tiny_reserve hj B h
    omega
  by_cases k : lowClaim X D s t (-e) m.1 m.2
  · have l := G.tiny_reserve hj B k
    rw [lowReserve_flip] at l
    omega
  rw [flagN_off h,flagN_off k,zero_add]
  exact Nat.zero_le _

lemma room : LowRoom X D s := by
  by_contra hn
  have hj : components X D ≤ 2 := by
    by_contra! h
    exact hn (.inl h)
  have h : lowOddBill X D s t = 0 := by
    have k : unused X D s = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hh => hn (G.room_of_unused hh)
    simp [lowOddBill,lowOdd,k]
  have := G.after_jumps (e:=1) (by norm_num)
  have := G.tiny_limit hj 1
  have := G.double_small 1 hn
  omega

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def lowCredit (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  a ∈ tipsD X D ∧ ∃ z ∈ lowSpare X D s t, dist z a = s

def lowCash (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  lowReserve X D s t e a u + 2*flagN (lowCredit X D s t a) + 2*flagN (lowCredit X D s t u)

def lowCharge (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  lowTicket X D s t e a u + lowTicket X D s t (-e) a u

def lowMargin (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :=
  lowCash X D s t e a u - lowCharge X D s t e a u

lemma lowCash_swap (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCash X D s t e u a = lowCash X D s t e a u := by
  unfold lowCash
  rw [lowReserve_rev]
  omega

lemma lowCash_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCash X D s t (-e) a u = lowCash X D s t e a u := by
  rw [lowCash,lowReserve_flip,lowCash]

lemma lowCharge_swap (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    lowCharge X D s t e u a = lowCharge X D s t e a u := by
  rw [lowCharge,lowTicket.swap G,lowTicket.swap G (-e),lowCharge]

lemma lowCharge_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCharge X D s t (-e) a u = lowCharge X D s t e a u := by
  rw [lowCharge,neg_neg,add_comm,lowCharge]

lemma lowCharge_le (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowCharge X D s t e a u ≤ 2 :=
  Nat.add_le_add (lowTicket_le ..) (lowTicket_le ..)

lemma lowCharge_cases (h : 0 < lowCharge X D s t e a u) :
    lowClaim X D s t e a u ∨ lowClaim X D s t (-e) a u ∨
    lowDouble X D s t e a u ∨ lowDouble X D s t (-e) a u := by
  by_contra! k
  simp [lowCharge,lowTicket,flagN,k.1,k.2.1,k.2.2.1,k.2.2.2] at h

lemma lowMargin_swap (G : LowThird X D s t) (e : ℝ) (a u : Pt) :
    lowMargin X D s t e u a = lowMargin X D s t e a u := by
  rw [lowMargin,lowCash_swap,lowCharge_swap G,lowMargin]

lemma lowMargin_flip (X : Finset Pt) (D s t e : ℝ) (a u : Pt) :
    lowMargin X D s t (-e) a u = lowMargin X D s t e a u := by
  rw [lowMargin,lowCash_flip,lowCharge_flip,lowMargin]

namespace LowThird
variable (G : LowThird X D s t)
include G

lemma credit_sum : (∑ m ∈ bases (active X D), flagN (lowCredit X D s t m.1)) ≤
    (lowSpare X D s t).card := by
  rw [flags_card]
  apply relation_bound (fun m z => dist z m.1 = s)
  · intro m hm
    exact (mem_filter.mp hm).2.2
  rintro ⟨a,u⟩ hm ⟨b,v⟩ hn z hz h k
  have B : Base (active X D) a u := mem_bases.mp (mem_filter.mp hm).1
  have F : Base (active X D) b v := mem_bases.mp (mem_filter.mp hn).1
  have hab : a = b := simple_unique (solo_simple (lowSpare_sub hz)) (active_sub B.left)
    (active_sub F.left) h k
  subst b
  exact Prod.ext rfl (tipsD_unique (mem_filter.mp hm).2.1
    (active_sub B.right) (active_sub F.right) (G.base_pin B) (G.base_pin F))

lemma cash_sum (e : ℝ) :
    (∑ m ∈ bases (active X D), lowCash X D s t e m.1 m.2) ≤
    4*(lowSpare X D s t).card + lowRemain X D s t e := by
  have h := G.credit_sum
  have k := bases_swap (active X D) (fun m => flagN (lowCredit X D s t m.1))
  change (∑ m ∈ bases (active X D), flagN (lowCredit X D s t m.2)) = _ at k
  simp only [lowCash,sum_add_distrib,← mul_sum,lowRemain]
  omega

end LowThird
end

section
lemma lowTicket.seam (h : 0 < lowTicket X D s t e a u) :
    Seam (outer X D s) e a u := by
  by_cases k : lowClaim X D s t e a u
  · exact k.seam
  by_cases j : lowDouble X D s t e a u
  · obtain ⟨_,_,_,_,_,F⟩ := j
    exact F.J.seam
  simp [lowTicket,flagN,k,j] at h

lemma lowChange.one (h : lowChange X D s t e a u) :
    lowCharge X D s t e a u ≤ 1 := by
  obtain ⟨_,_,_,_,_,K,_,k⟩ := h
  have l : lowTicket X D s t (-e) a u = 0 :=
    Nat.eq_zero_of_not_pos fun n =>
      (K.large k).1 ((K.tip_outer K.edge.left).mp (lowTicket.seam n).toTip)
  rw [lowCharge,l,add_zero]
  exact lowTicket_le ..

lemma LowRow.extra (K : LowRow X D s t e a u z w) (Z : LowSeat X D s t a z)
    (h : lowSpent X D s t z) : ∃ x, LowExtra X D s t e a u z x := by
  obtain ⟨f,b,v,x,P⟩ := h
  obtain rfl := Z.only P.xa P.za
  obtain rfl := K.free_end Z.hz P.toLowLeg P.free
  obtain rfl := K.dir.sign_eq P.dir K.sign P.sign
  exact ⟨_,P⟩

structure LowEnd (X : Finset Pt) (D s t e : ℝ) (a b u v z w p x : Pt) : Prop
    extends LowEntry X D s t e a u z w where
  jump : Jump (outer X D s) e a b u v
  vb : b ∈ active X D
  av : dist a v ≤ t
  ub : dist u b ≤ t
  cond : lowCorner X D s e u v → t ≤ dist a v
  seat : LowSeat X D s t a z
  far : LowEntry X D s t e a u p w
  pa : dist p a = D
  more : LowExtra X D s t e a u z x

lemma lowClaim.loss (H : lowClaim X D s t e a u) (h : lowChange X D s t e a u)
    (k : lowCash X D s t e a u < 1) :
    ∃ b v z w p x, LowEnd X D s t e a b u v z w p x := by
  have hzero := h.absent
  have he : lowCost X D s t e a u = 4 := by
    have := lowReserve_eq X D s t e a u
    have := lowCost_eq X D s t e u a
    unfold lowCash at k
    omega
  have hn : ¬lowGift X D s t e a u := by
    intro hh
    have hl := lowSide_small H.fixed
    rw [lowSide_rev] at hl
    have hi := lowCost_eq X D s t e a u
    rw [flagN_of hh] at hi
    omega
  obtain ⟨z,w,p,q,K,F,hz,hp⟩ := h
  obtain rfl := K.flip.same F.flip H.fixed
  have Z := (K.by_seat hz (F.large hp).1).2
  have hs : lowSpent X D s t z := by
    by_contra hm
    exact hn ⟨z,w,K,Z,hm⟩
  obtain ⟨x,P⟩ := K.extra Z hs
  obtain ⟨b,v,J,hb,i,j,_,l⟩ := H
  exact ⟨b,v,z,w,p,x,K,J,hb,i,j,l,Z,F,hp,P⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowEnd
variable (K : LowEnd X D s t e a b u v z w p x)
include K

lemma W : LowSlot X D s t e u v a b w := K.jump.last_slot K.ub K.other
lemma E : LowSlot X D s t e u v a b x := K.jump.last_slot K.ub K.more.other
lemma claim : lowClaim X D s t e a u :=
  ⟨b,v,K.jump,K.vb,K.av,K.ub,fun h => by
    obtain ⟨y,F,_⟩ := h.slot K.toLowThird K.jump
    exact (F.blocked K.W).elim,K.cond⟩

lemma broad : Broad X D s t := ⟨K.toThird,K.claim_three K.edge.left K.claim K.seat.hub⟩
lemma hv : v ∈ active X D := K.pin_partner K.vb K.jump.finish.toBase
lemma bv : dist b v = D := K.outer_D K.vb K.jump.finish.toBase
lemma ab : dist a b ≤ t :=
  K.broad.side (K.jump.edge.restrict pin_outer K.edge.held K.edge.left K.vb)
lemma uv : dist u v ≤ t :=
  K.broad.side (K.jump.other.restrict pin_outer K.edge.held K.edge.right K.hv)

lemma wx : dist a w < dist a x := by
  have h := K.last K.W.za
  have F := K.other.small K.W.za
  have H := K.more.other.small K.E.za
  exact (h H).lt_of_ne fun hi => K.more.later (F.dist_diff H hi ▸ h)

lemma order : Spin e u w x :=
  spin_neg.mp ((K.more.other.small K.E.za).closer (K.other.small K.W.za) K.wx)

lemma closer_v : dist w v < dist x v :=
  ray_order (sign_neg K.sign) K.order.rev K.W.face.rev K.E.face.rev
    (K.W.az.trans K.E.az.symm)

lemma solo : w ∈ solos X D s :=
  K.W.solo (K.closer_v.trans_le (K.rest_limit K.E.rz K.E.xb)).ne

lemma clear : lowRest X D s t w = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h := K.W.residual_dir hy
  have l := K.outer_trans K.W.ha (last_X (lowRest_sub hy)) K.W.xz K.E.xz h K.order
  have k := ray_order (sign_neg K.sign) K.order.rev h.rev l.rev (K.W.az.trans K.E.az.symm)
  exact k.not_ge ((K.last_diam K.E.hz (lowRest_sub hy)).trans_eq (mem_lowRest.mp hy).2.1.symm)

lemma idle : w ∈ lowIdle X D s t := by
  refine mem_sdiff.mpr ⟨K.solo,fun h => ?_⟩
  rcases mem_lowCoins.mp h with ⟨f,c,d,y,L⟩|⟨c,Z⟩
  · obtain rfl := simple_unique (solo_simple K.solo) K.xu L.xa K.W.za L.za
    obtain rfl := tipsD_unique K.more.tip_end K.xa L.xu K.ua L.au
    exact K.gap.ne ((L.free.2 K.far.xz (K.far.rev.small_value K.W.za)).symm.trans K.pa)
  obtain rfl := simple_unique (solo_simple K.solo) K.xu Z.xa K.W.za Z.za
  exact K.W.no_seat Z

lemma forced (h : ¬lowCredit X D s t u) : dist w v = t := by
  by_contra hn
  exact h ⟨K.more.tip_end,w,mem_filter.mpr ⟨K.idle,K.W.out_zero hn,K.clear⟩,K.W.za⟩

lemma last_hit (h : ¬lowCredit X D s t u) : dist x v = s :=
  K.next K.E.xz K.E.xb (K.rest_limit K.E.rz K.E.xb) ((K.forced h).symm.trans_lt K.closer_v)

lemma diagonal (h : ¬lowCredit X D s t u) : dist a v = t :=
  K.av.antisymm (K.cond ⟨x,K.E.hz,K.toTop,K.E.rz,K.edge.right,K.hv,K.E.za,K.last_hit h,
    K.sign,K.E.face.rot.rot⟩)

end LowEnd
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowThird
variable (G : LowThird X D s t)
include G

lemma separation_at (ha : a ∈ X) (hz : z ∈ X) (hn : a ≠ z) (k : dist a z ≤ t) :
    (D^2-s^2+dist a z^2)^2 < (4*D^2-t^2)*dist a z^2 := by
  obtain ⟨d,M⟩ := G.minimal
  have hl := M.le ha hz hn
  have ht := (sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt
  have hd := (sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap
  have he := Real.sq_sqrt (show 0 ≤ 4*s^2-t^2 by linarith only [ht,sq_nonneg s])
  let R := Real.sqrt (4*s^2-t^2)
  have h₁ : 0 < R*dist a z-(D^2-s^2-dist a z^2) := by
    unfold R
    linarith only [G.separation M,(sq_le_sq₀ M.pos.le dist_nonneg).mpr hl,
      mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (4*s^2-t^2))]
  have hr : dist a z ≤ R := by
    apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [show R^2=4*s^2-t^2 from he]
    linarith only [sq_cap k,ht,sq_nonneg s]
  have h₂ : 0 < R*dist a z+(D^2-s^2-dist a z^2) := by
    linarith only [hd,mul_le_mul_of_nonneg_right hr (dist_nonneg (x:=a) (y:=z))]
  have h₃ : (R*dist a z)^2 = (4*s^2-t^2)*dist a z^2 := by
    rw [mul_pow,show R^2=4*s^2-t^2 from he]
  linarith only [h₃,mul_pos h₁ h₂]

lemma end_sine (hu : u ∈ X) (hz : z ∈ X) (he : e^2=1) (h : Spin e u a z)
    (hua : dist u a = D) (haz : dist a z = s) (k : dist u z ≤ t) :
    t*dist u z/2 < e*turn u a z := by
  have hd := along_eq u a z
  rw [hua,haz] at hd
  have hc := coords u a z
  rw [hua] at hc
  apply (sq_lt_sq₀ (div_nonneg (mul_nonneg G.tpos.le dist_nonneg) (by norm_num))
    (le_of_lt h)).mp
  rw [mul_pow e,he,one_mul]
  linarith only [hc,congrArg (fun v : ℝ => v^2) hd,G.separation_at hu hz h.ac k]

lemma low_fraction : s*(D^2-t^2) ≤ 2*D*(s^2-t^2) := by
  have h : 0 < 2*s-D-t := by linarith only [G.low]
  have l : 0 < 2*D*s+D*t+t^2 := by
    have := G.pos
    have := G.positive
    have := G.tpos
    positivity
  linarith only [mul_pos h l,mul_nonneg (sq_nonneg (D-t)) G.tpos.le]

end LowThird
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma low_end_span {c A : ℝ} (hd : 0 < D) (hc : 0 < c) (ht : 0 < t)
    (hg : t < D) (h : c ≤ t) (k : D^2-t^2 ≤ c*t) (ha : 2*A=D^2-t^2+c^2) :
    D^2 ≤ 2*t^2 ∧ 2*A^2 ≤ D^2*c^2 := by
  have hl : D^2 ≤ 2*t^2 := by linarith only [k,mul_le_mul_of_nonneg_right h ht.le]
  have hu : 2*t*A ≤ c*D^2 := by
    linarith only [congrArg (fun x => t*x) ha,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  have hpos : 0 ≤ A := by
    linarith only [ha,(sq_lt_sq₀ ht.le hd.le).mpr hg,sq_nonneg c]
  refine ⟨hl,le_of_mul_le_mul_left ?_ (sq_pos_of_pos hd)⟩
  have hn := (sq_le_sq₀ (mul_nonneg (by positivity) hpos) (by positivity)).mpr hu
  linarith only [hn,mul_le_mul_of_nonneg_right hl (sq_nonneg A)]

lemma low_end_mid {c r V : ℝ} (ht : t < s) (hg : s < D) (htp : 0 < t) (hr : 0 < r)
    (hm : (s^2-t^2+r^2)*V = r^2*(c^2+(s^2-t^2)/2))
    (hk : s*(D^2-t^2) ≤ 2*D*(s^2-t^2))
    (h : s^2-t^2+r^2 ≤ 2*r*s) :
    r*(c^2/2+(D^2-t^2)/8) ≤ D*V := by
  have hs := htp.trans ht
  have hd := hs.trans hg
  have hu := (sq_lt_sq₀ htp.le hs.le).mpr ht
  have hv : 0 < V := pos_of_mul_pos_right
    (hm.symm ▸ (show 0 < r^2*(c^2+(s^2-t^2)/2) from
      mul_pos (sq_pos_of_pos hr) (by linarith only [hu,sq_nonneg c])))
    (by linarith only [hu,sq_nonneg r] : 0 ≤ s^2-t^2+r^2)
  have hw : r*(c^2+(s^2-t^2)/2) ≤ 2*s*V := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hm,mul_le_mul_of_nonneg_right h hv.le]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left hw hd.le,mul_le_mul_of_nonneg_left hk hr.le,
    mul_nonneg (sub_nonneg.mpr hg.le) (mul_nonneg hr.le (sq_nonneg c))]

lemma low_end_clash {c r A Y F S V : ℝ} (hd : 0 < D) (ht : 0 < t) (hg : t < D)
    (hc : 0 < c) (hr : 0 < r) (hY : 0 < Y) (hS : t*r/2 < S)
    (hk : D^2-t^2 ≤ c*t) (h : c ≤ t) (ha : 2*A=D^2-t^2+c^2)
    (hy : A^2+Y^2=c^2*D^2) (hs : F^2+S^2=D^2*r^2)
    (hv : A*F-Y*S=D^2*V) (hm : r*(c^2/2+(D^2-t^2)/8) ≤ D*V) : False := by
  have hp := (sq_lt_sq₀ ht.le hd.le).mpr hg
  have hA : 0 < A := by linarith only [ha,hp,sq_nonneg c]
  obtain ⟨hl,hw⟩ := low_end_span hd hc ht hg h hk ha
  have h₁ : 0.7*D*c ≤ Y := by
    apply (sq_le_sq₀ (by positivity) hY.le).mp
    linarith only [hw,hy,sq_nonneg (D*c)]
  have h₂ : F ≤ 0.94*D*r := by
    by_contra! j
    have h₃ := (sq_lt_sq₀ (by positivity : 0 ≤ t*r/2) (le_trans (by positivity) hS.le)).mpr hS
    have h₄ := (sq_lt_sq₀ (by positivity : 0 ≤ 0.94*D*r) (le_trans (by positivity) j.le)).mpr j
    linarith only [h₃,h₄,hs,mul_le_mul_of_nonneg_right hl (sq_nonneg r),sq_nonneg (D*r)]
  have h₅ : 0.94*A-0.35*c*t ≤ c^2/2+(D^2-t^2)/8 := by
    linarith only [ha,hp,hk,sq_nonneg c]
  linarith only [hv,mul_le_mul_of_nonneg_left h₂ hA.le,
    mul_lt_mul_of_pos_left hS hY,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ t*r/2 by positivity),
    mul_le_mul_of_nonneg_left h₅ (mul_pos hd hr).le,mul_le_mul_of_nonneg_left hm hd.le]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace LowEnd
variable (K : LowEnd X D s t e a b u v z w p x)
include K

lemma lower (h : ¬lowCredit X D s t u) :
    dist u z*(dist u v^2/2+(D^2-t^2)/8) ≤ D*along u v z := by
  have hz := K.dir.rot.rot.ac
  have h₁ := equal_projection K.order.bc hz K.W.az K.E.az (K.small_value K.seat.za)
    K.more.zw v
  have h₂ := along_eq u w v
  have h₃ := along_eq u x v
  rw [K.W.az,K.forced h] at h₂
  rw [K.E.az,K.last_hit h] at h₃
  rw [along_commute u z v,show along u w v + along u x v =
    dist u v^2+(s^2-t^2)/2 by linarith only [h₂,h₃]] at h₁
  apply low_end_mid K.lt K.gap K.tpos (dist_pos.mpr hz) h₁ K.low_fraction
  have hu := K.W.az
  have h₄ := dist_triangle u z w
  rw [hu,K.small_value K.seat.za] at h₄
  have h₅ := dist_triangle u w z
  rw [hu,dist_comm w z,K.small_value K.seat.za] at h₅
  linarith only [mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₅)]

lemma axis (h : ¬lowCredit X D s t u) :
    2*along u v a = D^2-t^2+dist u v^2 := by
  have := along_eq u v a
  rw [K.ua,dist_comm v a,K.diagonal h] at this
  linarith only [this]

lemma span (h : ¬lowCredit X D s t u) : D^2-t^2 ≤ dist u v*t := by
  have hb := along_eq u v b
  rw [dist_comm v b,K.bv] at hb
  have hd := coords_dist u v a b
  have hu : (along u v a-along u v b)^2 ≤ (dist u v*t)^2 := by
    linarith only [hd,sq_nonneg (turn u v a-turn u v b),
      mul_le_mul_of_nonneg_left (sq_cap K.ab) (sq_nonneg (dist u v))]
  have hn : along u v a-along u v b ≤ dist u v*t := by
    by_contra! k
    have hk := mul_nonneg (dist_nonneg (x:=u) (y:=v)) K.tpos.le
    exact hu.not_gt ((sq_lt_sq₀ hk (hk.trans k.le)).mpr k)
  linarith only [hn,K.axis h,hb,sq_cap K.ub]

lemma premium : lowCredit X D s t u := by
  by_contra h
  have hy := K.jump.other.side (pin_outer K.edge.left) K.edge.ne.symm
    (ne_of_length ((dist_comm ..).trans (K.diagonal h)) K.tpos)
  have hk : dist u z ≤ t := (dist_comm ..).trans_le (K.opposite K.seat.hz K.edge K.seat.za).le
  have hs := K.end_sine K.xu K.xz K.sign K.dir.rot.rot K.ua K.seat.az hk
  apply low_end_clash (F:=along u a z) K.pos K.tpos (K.lt.trans K.gap)
    (dist_pos.mpr K.jump.other.ne) (dist_pos.mpr K.dir.rot.rot.ac)
    hy hs (K.span h) K.uv (K.axis h) _ _ _ (K.lower h)
  · rw [mul_pow e,K.sign,one_mul,coords,K.ua]
  · rw [mul_pow e,K.sign,one_mul,coords,K.ua]
  have he := coord_dot u a v z
  rw [along_commute u a v,turn_swap u a v,K.ua] at he
  rw [mul_mul_mul_comm e _ e,← sq,K.sign,one_mul]
  linarith only [he]

end LowEnd
end
end

end
end Erdos132.First
