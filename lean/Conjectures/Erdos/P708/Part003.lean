import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- ChargeCaps.lean
section
namespace Erdos708.ChargeCaps
def capSum (t : Nat) (xs : List Nat) : Nat := (xs.map (fun e => min e t)).sum
theorem capSplit (a b t : Nat) : min (a + b) t ≤ min a t + min b t := by
  by_cases ha : a ≤ t
  · simp only [Nat.min_eq_left ha]
    by_cases hb : b ≤ t
    · simp only [Nat.min_eq_left hb]
      exact Nat.min_le_left _ _
    · have hbt : t ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hb)
      simp only [Nat.min_eq_right hbt]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_left _ _)
  · have hat : t ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge ha)
    simp only [Nat.min_eq_right hat]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_right _ _)
theorem capSum_dom_sum (t : Nat) (pieces : List Nat) :
    min pieces.sum t ≤ capSum t pieces := by
  induction pieces with
  | nil => simp [capSum]
  | cons a rest ih =>
      simp only [List.sum_cons, capSum, List.map_cons] at *
      exact Nat.le_trans (capSplit a rest.sum t) (Nat.add_le_add_left ih _)
theorem pendingCap (t : Nat) (pending : List Nat) :
    capSum t pending ≤ pending.length * t := by
  induction pending with
  | nil => simp [capSum]
  | cons a rest ih =>
      simp only [capSum, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
      exact Nat.le_trans (Nat.add_le_add (Nat.min_le_right a t) ih)
        (Nat.le_of_eq (Nat.add_comm t (rest.length * t)))
theorem paidCap (t : Nat) (paid : List (List Nat)) :
    capSum t (paid.map List.sum) ≤ capSum t paid.flatten := by
  induction paid with
  | nil => simp [capSum]
  | cons a rest ih =>
      simp only [capSum, List.map_cons, List.sum_cons, List.flatten_cons,
        List.map_append, List.sum_append] at *
      exact Nat.add_le_add (capSum_dom_sum t a) ih
theorem capTransfer (t : Nat) (paid : List (List Nat)) (pending occupied : List Nat)
    (h : capSum t paid.flatten ≤ capSum t occupied) :
    capSum t (paid.map List.sum ++ pending) ≤ capSum t occupied + pending.length * t := by
  have h' := Nat.add_le_add (Nat.le_trans (paidCap t paid) h) (pendingCap t pending)
  simpa only [capSum, List.map_append, List.sum_append] using h'
end Erdos708.ChargeCaps
end

-- OccupiedSeedCapRepair.lean
section
namespace Erdos708.OccupiedSeedCapRepair
open Finset
variable {α : Type*} [DecidableEq α]
def cap (w : α → ℕ) (I : Finset α) (t : ℕ) : ℕ :=
  ∑ x ∈ I, min (w x) t
omit [DecidableEq α] in
private theorem cap_zero (w : α → ℕ) (I : Finset α) : cap w I 0 = 0 := by
  simp [cap]
private theorem cap_union (w : α → ℕ) (S T : Finset α) (t : ℕ)
    (h : Disjoint S T) :
    cap w (S ∪ T) t = cap w S t + cap w T t := by
  exact Finset.sum_union h
omit [DecidableEq α] in
private theorem cap_card (w : α → ℕ) (T : Finset α) (t : ℕ) :
    cap w T t ≤ T.card * t := by
  calc
    cap w T t ≤ ∑ _x ∈ T, t := Finset.sum_le_sum (fun _ _ ↦ min_le_right _ _)
    _ = _ := by simp
private theorem exists_top (w : α → ℕ) (F : Finset α) (k : ℕ)
    (hk : k ≤ F.card) :
    ∃ T ⊆ F, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ F \ T, w y ≤ w x := by
  obtain ⟨U, hUF, hUk⟩ := Finset.exists_subset_card_eq hk
  have hnon : (F.powersetCard k).Nonempty :=
    ⟨U, Finset.mem_powersetCard.mpr ⟨hUF, hUk⟩⟩
  obtain ⟨T, hTF, hmax⟩ :=
    Finset.exists_max_image (F.powersetCard k) (fun V ↦ ∑ x ∈ V, w x) hnon
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hTF
  refine ⟨T, hsub, hcard, ?_⟩
  intro x hx y hy
  obtain ⟨hyF, hyT⟩ := Finset.mem_sdiff.mp hy
  have hyE : y ∉ T.erase x := fun hh ↦ hyT (Finset.mem_of_mem_erase hh)
  have hins : insert y (T.erase x) ∈ F.powersetCard k := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hyF ?_, ?_⟩
    · exact (Finset.erase_subset _ _).trans hsub
    · rw [Finset.card_insert_of_notMem hyE, Finset.card_erase_of_mem hx, hcard]
      have hh := Finset.card_pos.mpr ⟨x, hx⟩
      omega
  have hcomp := hmax _ hins
  rw [Finset.sum_insert hyE] at hcomp
  have hxsum := Finset.sum_erase_add T w hx
  omega
theorem exists_repair_iff (w : α → ℕ) (I S : Finset α) (D : ℕ → ℕ) (d k : ℕ)
    (hSI : S ⊆ I) (hzero : D 0 = 0)
    (htail : ∀ z t : ℕ, z ≤ t → t ≤ d →
      cap w I z + D t ≤ cap w I t + D z) :
    (∃ T ⊆ I \ S, T.card ≤ k ∧ ∀ t ≤ d, D t ≤ cap w (S ∪ T) t) ↔
    (∀ t ≤ d, D t ≤ cap w S t + k * t) := by
  constructor
  · rintro ⟨T, hT, hcard, hpay⟩ t ht
    have hdis : Disjoint S T :=
      Finset.disjoint_left.mpr (fun _ hx hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hx)
    have hp := hpay t ht
    rw [cap_union _ _ _ _ hdis] at hp
    exact hp.trans <|
      Nat.add_le_add_left ((cap_card w T t).trans (Nat.mul_le_mul_right t hcard)) _
  · intro hbudget
    by_cases hk : k ≤ (I \ S).card
    · obtain ⟨T, hT, hcard, htop⟩ := exists_top w (I \ S) k hk
      refine ⟨T, hT, hcard.le, ?_⟩
      intro t ht
      let E := (I \ S) \ T
      let z := min t (E.sup w)
      have hzt : z ≤ t := min_le_left _ _
      have hzT : ∀ x ∈ T, z ≤ w x := by
        intro x hx
        exact (min_le_right _ _).trans (Finset.sup_le (htop x hx))
      have hE : cap w E z = cap w E t := by
        unfold cap
        refine Finset.sum_congr rfl ?_
        intro y hy
        have hyw : w y ≤ E.sup w := Finset.le_sup (f := w) hy
        change min (w y) (min t (E.sup w)) = min (w y) t
        omega
      have hSz : Disjoint S T :=
        Finset.disjoint_left.mpr (fun _ hx hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hx)
      have hsplit : (S ∪ T) ∪ E = I := by
        ext x
        simp only [Finset.mem_union, E, Finset.mem_sdiff]
        have hs : x ∈ S → x ∈ I := fun h ↦ hSI h
        have ht' : x ∈ T → x ∈ I ∧ x ∉ S := fun h ↦ Finset.mem_sdiff.mp (hT h)
        tauto
      have hdis : Disjoint (S ∪ T) E := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hy
        rcases Finset.mem_union.mp hx with hs | ht'
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 hs
        · exact (Finset.mem_sdiff.mp hy).2 ht'
      have hcapI (v : ℕ) : cap w I v = cap w (S ∪ T) v + cap w E v := by
        rw [← hsplit, cap_union _ _ _ _ hdis]
      have hcapT : cap w T z = k * z := by
        unfold cap
        calc
          (∑ x ∈ T, min (w x) z) = ∑ _x ∈ T, z :=
            Finset.sum_congr rfl fun x hx ↦ min_eq_right (hzT x hx)
          _ = _ := by simp [hcard]
      have hcapS : D z ≤ cap w (S ∪ T) z := by
        rw [cap_union _ _ _ _ hSz, hcapT]
        exact hbudget z (hzt.trans ht)
      have htail' := htail z t hzt ht
      rw [hcapI z, hcapI t, hE] at htail'
      omega
    · refine ⟨I \ S, Subset.rfl, Nat.le_of_lt (Nat.lt_of_not_ge hk), ?_⟩
      intro t ht
      have hsplit : S ∪ (I \ S) = I := Finset.union_sdiff_of_subset hSI
      rw [hsplit]
      have htail' := htail 0 t (Nat.zero_le t) ht
      simpa [hzero, cap_zero] using htail'
def minimumBudget (w : α → ℕ) (S : Finset α) (D : ℕ → ℕ) (d : ℕ) : ℕ :=
  (Finset.range (d + 1)).sup fun t ↦ (D t - cap w S t + (t - 1)) / t
omit [DecidableEq α] in
private theorem minimumBudget_le_iff (w : α → ℕ) (S : Finset α) (D : ℕ → ℕ)
    (d k : ℕ) (hzero : D 0 = 0) :
    minimumBudget w S D d ≤ k ↔ ∀ t ≤ d, D t ≤ cap w S t + k * t := by
  rw [minimumBudget, Finset.sup_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  by_cases ht : t = 0
  · simp [ht, hzero]
  · rw [Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero ht), Nat.mul_comm t k]
    omega
theorem exists_repair_iff_minimumBudget (w : α → ℕ) (I S : Finset α)
    (D : ℕ → ℕ) (d k : ℕ) (hSI : S ⊆ I) (hzero : D 0 = 0)
    (htail : ∀ z t : ℕ, z ≤ t → t ≤ d →
      cap w I z + D t ≤ cap w I t + D z) :
    (∃ T ⊆ I \ S, T.card ≤ k ∧ ∀ t ≤ d, D t ≤ cap w (S ∪ T) t) ↔
    minimumBudget w S D d ≤ k :=
  (exists_repair_iff w I S D d k hSI hzero htail).trans
    (minimumBudget_le_iff w S D d k hzero).symm
omit [DecidableEq α] in
theorem cap_succ (w : α → ℕ) (I : Finset α) (t : ℕ) :
    cap w I (t + 1) = cap w I t + (I.filter (fun x ↦ t + 1 ≤ w x)).card := by
  unfold cap
  calc
    (∑ x ∈ I, min (w x) (t + 1)) =
        ∑ x ∈ I, (min (w x) t + if t + 1 ≤ w x then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : t + 1 ≤ w x
      · simp [h, min_eq_right (by omega : t ≤ w x)]
      · simp [h, min_eq_left (by omega : w x ≤ t), min_eq_left (by omega : w x ≤ t + 1)]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
variable {β : Type*}
omit [DecidableEq α] in
theorem cap_tail_of_layer_counts (w : α → ℕ) (I : Finset α) (v : β → ℕ) (A : Finset β)
    (d : ℕ) (hlayers : ∀ j : ℕ, 0 < j → j ≤ d →
      (A.filter (fun x ↦ j ≤ v x)).card ≤ (I.filter (fun x ↦ j ≤ w x)).card)
    (z t : ℕ) (hzt : z ≤ t) (htd : t ≤ d) :
    cap w I z + cap v A t ≤ cap w I t + cap v A z := by
  induction t, hzt using Nat.le_induction with
  | base => rfl
  | succ t hzt ih =>
      have hp := ih (Nat.le_of_succ_le htd)
      have hl := hlayers (t + 1) (Nat.succ_pos t) htd
      rw [cap_succ v A t, cap_succ w I t]
      omega
theorem exists_repair_source_iff_minimumBudget (w : α → ℕ) (I S : Finset α)
    (v : β → ℕ) (A : Finset β) (d k : ℕ) (hSI : S ⊆ I)
    (hlayers : ∀ j : ℕ, 0 < j → j ≤ d →
      (A.filter (fun x ↦ j ≤ v x)).card ≤ (I.filter (fun x ↦ j ≤ w x)).card) :
    (∃ T ⊆ I \ S, T.card ≤ k ∧ ∀ t ≤ d, cap v A t ≤ cap w (S ∪ T) t) ↔
    minimumBudget w S (cap v A) d ≤ k :=
  exists_repair_iff_minimumBudget w I S (cap v A) d k hSI (cap_zero v A)
    (cap_tail_of_layer_counts w I v A d hlayers)
def signedSites (L : ℤ) (W : ℕ) : Finset ℤ :=
  Finset.Ico L (L + (W : ℤ))
theorem signed_multiples_dominate (A : Finset ℕ) (M W r : ℕ) (L : ℤ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hW : M ≤ W) (hr : 0 < r) :
    (A.filter (fun x ↦ r ∣ x)).card ≤
      ((signedSites L W).filter (fun y ↦ (r : ℤ) ∣ y)).card := by
  let δ : ℤ := (-L) % (r : ℤ)
  have hr' : (0 : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr hr
  have hδ₀ : 0 ≤ δ := Int.emod_nonneg _ (ne_of_gt hr')
  have hδr : δ < (r : ℤ) := Int.emod_lt_of_pos _ hr'
  have hlower : (r : ℤ) ∣ L + δ := by
    have h := Int.dvd_sub_self_of_emod_eq (a := -L) (b := (r : ℤ)) (c := δ) rfl
    simpa [sub_neg_eq_add, Int.add_comm] using h
  refine Finset.card_le_card_of_injOn (fun x : ℕ ↦ L + δ + (x : ℤ) - (r : ℤ)) ?_ ?_
  · intro x hx
    obtain ⟨hxA, hxDiv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨hxpos, hxM⟩ := hA x hxA
    have hxlo : r ≤ x := Nat.le_of_dvd hxpos hxDiv
    apply Finset.mem_coe.mpr
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · change L + δ + (x : ℤ) - (r : ℤ) ∈ Finset.Ico L (L + (W : ℤ))
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · exact Int.dvd_sub (Int.dvd_add hlower (Int.natCast_dvd_natCast.mpr hxDiv)) (dvd_refl _)
  · intro x _ y _ he
    change L + δ + (x : ℤ) - (r : ℤ) = L + δ + (y : ℤ) - (r : ℤ) at he
    omega
def signedHeight (p d : ℕ) (x : ℤ) : ℕ :=
  if x = 0 then d else x.natAbs.factorization p
theorem signedHeight_layer_iff (p d j : ℕ) (x : ℤ) (hp : p.Prime) (hj : j ≤ d) :
    j ≤ signedHeight p d x ↔ ((p ^ j : ℕ) : ℤ) ∣ x := by
  by_cases hx : x = 0
  · simp [signedHeight, hx, hj]
  · rw [signedHeight, ite_eq_right hx, ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]
    exact Int.natCast_dvd.symm
theorem exists_signed_repair_iff_minimumBudget (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W p d k : ℕ) (hp : p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W) :
    (∃ T ⊆ signedSites L W \ S, T.card ≤ k ∧ ∀ t ≤ d,
      cap (fun x ↦ x.factorization p) A t ≤ cap (signedHeight p d) (S ∪ T) t) ↔
    minimumBudget (signedHeight p d) S (cap (fun x ↦ x.factorization p) A) d ≤ k := by
  refine exists_repair_source_iff_minimumBudget _ _ _ _ _ _ _ hS ?_
  intro j _ hj
  have hsrc : (A.filter fun x ↦ j ≤ x.factorization p) = (A.filter fun x ↦ p ^ j ∣ x) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun hx ↦ (hp.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
  have htar : ((signedSites L W).filter fun x ↦ j ≤ signedHeight p d x) =
      ((signedSites L W).filter fun x ↦ ((p ^ j : ℕ) : ℤ) ∣ x) := by
    ext x
    simp only [Finset.mem_filter, signedHeight_layer_iff p d j x hp hj]
  rw [hsrc, htar]
  exact signed_multiples_dominate A M W (p ^ j) L hA hW (pow_pos hp.pos _)
def sourceDepth (A : Finset ℕ) (p : ℕ) : ℕ :=
  A.sup fun x ↦ x.factorization p
def signedPrimeBudget (A : Finset ℕ) (S : Finset ℤ) (p : ℕ) : ℕ :=
  minimumBudget (signedHeight p (sourceDepth A p)) S
    (cap (fun x ↦ x.factorization p) A) (sourceDepth A p)
theorem exists_signed_repair_minimum (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W p : ℕ) (hp : p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W) :
    ∃ T ⊆ signedSites L W \ S, T.card = signedPrimeBudget A S p ∧
      ∀ t ≤ sourceDepth A p,
        cap (fun x ↦ x.factorization p) A t ≤
          cap (signedHeight p (sourceDepth A p)) (S ∪ T) t := by
  let d := sourceDepth A p
  let k := signedPrimeBudget A S p
  obtain ⟨T, hT, hk, hpay⟩ :=
    (exists_signed_repair_iff_minimumBudget A S L M W p d k hp hW hA hS).mpr le_rfl
  refine ⟨T, hT, hk.antisymm ?_, hpay⟩
  exact (exists_signed_repair_iff_minimumBudget A S L M W p d T.card hp hW hA hS).mp
    ⟨T, hT, le_rfl, hpay⟩
omit [DecidableEq α] in
private theorem cap_mono_sites (w : α → ℕ) {S T : Finset α} (hST : S ⊆ T) (t : ℕ) :
    cap w S t ≤ cap w T t :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ ↦ Nat.zero_le _)
theorem exists_signed_joint_repair (A P : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W : ℕ) (hP : ∀ p ∈ P, p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W) :
    ∃ T ⊆ signedSites L W \ S, T.card ≤ ∑ p ∈ P, signedPrimeBudget A S p ∧
      ∀ p ∈ P, ∀ t ≤ sourceDepth A p,
        cap (fun x ↦ x.factorization p) A t ≤
          cap (signedHeight p (sourceDepth A p)) (S ∪ T) t := by
  classical
  let F (p : ℕ) : Finset ℤ := if hp : p.Prime then
    (exists_signed_repair_minimum A S L M W p hp hW hA hS).choose else ∅
  have hF (p : ℕ) (hmem : p ∈ P) : F p ⊆ signedSites L W \ S ∧
      (F p).card = signedPrimeBudget A S p ∧ ∀ t ≤ sourceDepth A p,
        cap (fun x ↦ x.factorization p) A t ≤
          cap (signedHeight p (sourceDepth A p)) (S ∪ F p) t := by
    simp only [F, dite_eq_left (hP p hmem)]
    exact (exists_signed_repair_minimum A S L M W p (hP p hmem) hW hA hS).choose_spec
  refine ⟨P.biUnion F, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp hx
    exact (hF p hp).1 hx'
  · exact Finset.card_biUnion_le.trans <| Finset.sum_le_sum (fun p hp ↦ (hF p hp).2.1.le)
  · intro p hp t ht
    have hsub : S ∪ F p ⊆ S ∪ P.biUnion F :=
      Finset.union_subset_union Subset.rfl (Finset.subset_biUnion_of_mem F hp)
    exact ((hF p hp).2.2 t ht).trans (cap_mono_sites _ hsub _)
theorem exists_signed_product_repair (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W : ℕ) (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hS : S ⊆ signedSites L W) :
    ∃ T ⊆ signedSites L W \ S,
      T.card ≤ ∑ p ∈ (∏ x ∈ A, x).primeFactors, signedPrimeBudget A S p ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ S ∪ T, y := by
  let a := ∏ x ∈ A, x
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x hx ↦ (hA x hx).1.ne')
  obtain ⟨T, hT, hcard, hpay⟩ :=
    exists_signed_joint_repair A a.primeFactors S L M W (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
      hW hA hS
  refine ⟨T, hT, hcard, ?_⟩
  by_cases hz : (0 : ℤ) ∈ S ∪ T
  · rw [Finset.prod_eq_zero hz rfl]
    exact dvd_zero _
  have hz' : ∀ x ∈ S ∪ T, x.natAbs ≠ 0 := fun x hx ↦
    Int.natAbs_ne_zero.mpr (fun he ↦ hz (he ▸ hx))
  rw [Int.natCast_dvd]
  change a ∣ (∏ y ∈ S ∪ T, y).natAbs
  have habs (B : Finset ℤ) : (∏ y ∈ B, y).natAbs = ∏ y ∈ B, y.natAbs := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert x B hx ih => simp [Finset.prod_insert hx, Int.natAbs_mul, ih]
  rw [habs]
  apply (Nat.factorization_prime_le_iff_dvd ha (Finset.prod_ne_zero_iff.mpr hz')).mp
  intro p hp
  by_cases hpm : p ∈ a.primeFactors
  · rw [Nat.factorization_prod_apply (S := S ∪ T) hz']
    have hd : ∀ x ∈ A, x.factorization p ≤ sourceDepth A p := fun x hx ↦
      Finset.le_sup (f := fun x : ℕ ↦ x.factorization p) hx
    have hpay' := hpay p hpm (sourceDepth A p) le_rfl
    rw [Nat.factorization_prod_apply (S := A) (fun x hx ↦ (hA x hx).1.ne')]
    have hcapped : cap (fun x ↦ x.factorization p) A (sourceDepth A p) =
        ∑ x ∈ A, x.factorization p := by
      exact Finset.sum_congr rfl (fun x hx ↦ min_eq_left (hd x hx))
    rw [hcapped] at hpay'
    exact hpay'.trans (Finset.sum_le_sum (fun y hy ↦ by
      rw [signedHeight, ite_eq_right (Int.natAbs_ne_zero.mp (hz' y hy))]
      exact min_le_left _ _))
  · have hnp : ¬ p ∣ a := fun h ↦ hpm (Nat.mem_primeFactors.mpr ⟨hp, h, ha⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnp]
end Erdos708.OccupiedSeedCapRepair
end

-- LiteralChargeCaps.lean
section
namespace Erdos708.LiteralChargeCaps
open Finset Erdos708.OccupiedSeedCapRepair
private theorem min_sum_le_sum_min {F : Type*} (s : Finset F) (e : F → ℕ) (t : ℕ) :
    min (∑ f ∈ s, e f) t ≤ ∑ f ∈ s, min (e f) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (Erdos708.ChargeCaps.capSplit (e a) (∑ f ∈ s, e f) t).trans
      (Nat.add_le_add_left ih _)
theorem chargeCap {A F X : Type*} [DecidableEq A] [DecidableEq X]
    (sources pending : Finset A) (fragments : Finset F) (occupied : Finset X)
    (v : A → ℕ) (e : F → ℕ) (w : X → ℕ) (owner : F → A) (dst : F → X)
    (hsource : ∀ f ∈ fragments, owner f ∈ sources \ pending)
    (hwhole : ∀ a ∈ sources \ pending,
      v a ≤ ∑ f ∈ fragments with owner f = a, e f)
    (hdst : ∀ f ∈ fragments, dst f ∈ occupied)
    (hinj : Set.InjOn dst fragments)
    (hval : ∀ f ∈ fragments, e f ≤ w (dst f))
    (t : ℕ) :
    cap v sources t ≤ cap w occupied t + pending.card * t := by
  classical
  have hmain : cap v (sources \ pending) t ≤ ∑ f ∈ fragments, min (e f) t := calc
    cap v (sources \ pending) t ≤ ∑ a ∈ sources \ pending,
        ∑ f ∈ fragments with owner f = a, min (e f) t := by
      unfold cap
      refine Finset.sum_le_sum ?_
      intro a ha
      exact (min_le_min_right _ (hwhole a ha)).trans
        (min_sum_le_sum_min _ e t)
    _ = ∑ f ∈ fragments, min (e f) t := Finset.sum_fiberwise_of_maps_to hsource _
  have hpending : cap v (sources ∩ pending) t ≤ pending.card * t := calc
    cap v (sources ∩ pending) t ≤ ∑ _ ∈ sources ∩ pending, t :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = (sources ∩ pending).card * t := by simp
    _ ≤ pending.card * t :=
      Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have hocc : (∑ f ∈ fragments, min (e f) t) ≤ cap w occupied t := calc
    (∑ f ∈ fragments, min (e f) t) ≤ ∑ f ∈ fragments, min (w (dst f)) t :=
      Finset.sum_le_sum (fun f hf => min_le_min_right _ (hval f hf))
    _ = ∑ x ∈ fragments.image dst, min (w x) t :=
      (Finset.sum_image (f := fun x => min (w x) t) hinj).symm
    _ ≤ cap w occupied t := by
      unfold cap
      exact Finset.sum_le_sum_of_subset (fun x hx => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
        exact hdst f hf)
  have hdis : Disjoint (sources \ pending) (sources ∩ pending) := by
    rw [Finset.disjoint_left]
    intro a hda hia
    exact (Finset.mem_sdiff.mp hda).2 (Finset.mem_inter.mp hia).2
  have hunion : (sources \ pending) ∪ (sources ∩ pending) = sources := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsum : cap v sources t =
      cap v (sources \ pending) t + cap v (sources ∩ pending) t := by
    conv_lhs => rw [← hunion]
    unfold cap
    exact Finset.sum_union hdis
  rw [hsum]
  exact Nat.add_le_add (hmain.trans hocc) hpending
theorem exhaustedAnchor (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W p d t : ℕ) (hp : p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hgrid : ∀ y ∈ signedSites L W, (p : ℤ) ∣ y → y ∈ S) (ht : t ≤ d) :
    cap (fun x ↦ x.factorization p) A t ≤ cap (signedHeight p d) S t := by
  have layers (j : ℕ) (hjp : 0 < j) (hjd : j ≤ d) :
      (A.filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (S.filter (fun y ↦ j ≤ signedHeight p d y)).card := by
    have hs : (A.filter fun x ↦ j ≤ x.factorization p) =
        (A.filter fun x ↦ p ^ j ∣ x) := by
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right fun hx ↦ (hp.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
    rw [hs]
    refine (signed_multiples_dominate A M W (p ^ j) L hA hW (pow_pos hp.pos _)).trans ?_
    refine Finset.card_le_card ?_
    intro y hy
    obtain ⟨hyI, hpow⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hgrid y hyI ?_, (signedHeight_layer_iff p d j y hp hjd).mpr hpow⟩
    have hdvd : (p : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      exact dvd_pow_self (p : ℤ) (Nat.ne_of_gt hjp)
    exact hdvd.trans hpow
  have hcap := cap_tail_of_layer_counts (signedHeight p d) S
    (fun x ↦ x.factorization p) A d layers 0 t (Nat.zero_le _) ht
  simpa [cap] using hcap
structure SignedChargeCertificate (A : Finset ℕ) (S : Finset ℤ) (p : ℕ) where
  pending : Finset ℕ
  fragments : Finset ℕ
  owner : ℕ → ℕ
  destination : ℕ → ℤ
  exponent : ℕ → ℕ
  source : ∀ f ∈ fragments, owner f ∈ A \ pending
  whole : ∀ a ∈ A \ pending,
    a.factorization p ≤ ∑ f ∈ fragments with owner f = a, exponent f
  selected : ∀ f ∈ fragments, destination f ∈ S
  distinct : Set.InjOn destination fragments
  bounded : ∀ f ∈ fragments, exponent f ≤ sourceDepth A p
  divisible : ∀ f ∈ fragments, ((p ^ exponent f : ℕ) : ℤ) ∣ destination f
theorem signedChargeCap (A : Finset ℕ) (S : Finset ℤ) (p b t : ℕ)
    (hp : p.Prime) (C : SignedChargeCertificate A S p) (hb : C.pending.card ≤ b) :
    cap (fun x ↦ x.factorization p) A t ≤
      cap (signedHeight p (sourceDepth A p)) S t + b * t := by
  have h := chargeCap A C.pending C.fragments S (fun x ↦ x.factorization p)
    C.exponent (signedHeight p (sourceDepth A p)) C.owner C.destination C.source C.whole
    C.selected C.distinct (fun f hf ↦
      (signedHeight_layer_iff p (sourceDepth A p) (C.exponent f)
        (C.destination f) hp (C.bounded f hf)).mpr (C.divisible f hf)) t
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t hb) _)
end Erdos708.LiteralChargeCaps
end

-- PendingProduct.lean
section
namespace Erdos708.PendingProduct
open Finset Erdos708.OccupiedSeedCapRepair
theorem signedPrimeBudget_le_of_caps (A : Finset ℕ) (S : Finset ℤ)
    (p b : ℕ)
    (h : ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) S t + b * t) :
    signedPrimeBudget A S p ≤ b := by
  rw [signedPrimeBudget, minimumBudget, Finset.sup_le_iff]
  intro t ht
  have hcap := h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  by_cases hz : t = 0
  · simp [hz]
  · rw [Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero hz), Nat.mul_comm t b]
    omega
theorem exists_signed_product_of_pending (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W : ℕ) (pending : ℕ → ℕ) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W)
    (h : ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) S t + pending p * t) :
    ∃ T ⊆ signedSites L W \ S,
      T.card ≤ ∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ S ∪ T, y := by
  obtain ⟨T, hT, hcard, hdiv⟩ := exists_signed_product_repair A S L M W hW hA hS
  exact ⟨T, hT, hcard.trans (Finset.sum_le_sum
    (fun p hp ↦ signedPrimeBudget_le_of_caps A S p (pending p) (h p hp))), hdiv⟩
end Erdos708.PendingProduct
end

-- CappedHallSeed.lean
section
namespace Erdos708.CappedHallSeed
open Finset
theorem matching {Q D X : Type} [Fintype Q] [DecidableEq D] [DecidableEq X]
    (typeOf : Q → D) (bank : D → Finset X) (mult : D → ℕ)
    (R : Finset X) (cap : ℕ)
    (hq : Fintype.card Q ≤ cap) (hR : R.card = 2)
    (hcnt : ∀ d, ((Finset.univ : Finset Q).filter (fun q ↦ typeOf q = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min cap (∑ d ∈ S, mult d) ≤ (S.biUnion bank).card) :
    ∃ f : Q → X, Function.Injective f ∧ ∀ q, f q ∈ bank (typeOf q) \ R := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun q : Q ↦ bank (typeOf q) \ R)).mp
  intro U
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  let S := U.image typeOf
  have hS : S.Nonempty := hU.image _
  have hUc : U.card ≤ cap :=
    (Finset.card_le_univ U).trans hq
  have hUm : U.card ≤ ∑ d ∈ S, mult d := by
    rw [Finset.card_eq_sum_card_image typeOf U]
    apply Finset.sum_le_sum
    intro d hd
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans (hcnt d)
  have hineq := hHall S hS
  have hdiff := Finset.le_card_sdiff R (S.biUnion bank)
  have hsub : (S.biUnion bank) \ R ⊆ U.biUnion (fun q ↦ bank (typeOf q) \ R) := by
    intro x hx
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_biUnion.mpr ⟨q, hq', Finset.mem_sdiff.mpr ⟨hxd, hn⟩⟩
  have hc := Finset.card_le_card hsub
  have hmin := le_min hUc hUm
  omega
end Erdos708.CappedHallSeed
end

-- FiniteHallGreedy.lean
section
namespace Erdos708.FiniteHallGreedy
open Finset Erdos708.OccupiedSeedCapRepair
inductive Allocation {ι : Type} [DecidableEq ι] :
    Finset ι → List (Finset ι) → Finset ι → Prop
  | nil (S) : Allocation S [] S
  | cons {S menu menus T} (x : ι) (hx : x ∈ menu) (hf : x ∉ S)
      (tail : Allocation (insert x S) menus T) : Allocation S (menu :: menus) T
theorem allocation_facts {ι : Type} [DecidableEq ι]
    {S T U : Finset ι} {menus : List (Finset ι)}
    (h : Allocation S menus T) (hS : S ⊆ U)
    (hmenus : ∀ B ∈ menus, B ⊆ U) :
    S ⊆ T ∧ T ⊆ U ∧ T.card = S.card + menus.length := by
  induction h with
  | nil S => simp [hS]
  | @cons S B bs T x hx hf tail ih =>
    have hnew : insert x S ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨hmenus B (by simp) hx, hS⟩
    obtain ⟨hi, hT, he⟩ := ih hnew (fun C hC ↦ hmenus C (by simp [hC]))
    refine ⟨(Finset.subset_insert x S).trans hi, hT, ?_⟩
    rw [Finset.card_insert_of_notMem hf] at he
    simp only [List.length_cons]
    omega
theorem greedy {ι : Type} [DecidableEq ι] (S : Finset ι)
    (menus : List (Finset ι))
    (h : ∀ B ∈ menus, S.card + menus.length ≤ B.card) :
    ∃ T, Allocation S menus T := by
  induction menus generalizing S with
  | nil => exact ⟨S, Allocation.nil S⟩
  | cons B bs ih =>
    have hBig := h B (by simp)
    have hnot : ¬ B ⊆ S := by
      intro hsub
      have hk := Finset.card_le_card hsub
      simp only [List.length_cons] at hBig
      omega
    change ¬ (∀ x ∈ B, x ∈ S) at hnot
    push Not at hnot
    obtain ⟨x, hx, hxf⟩ := hnot
    have htail : ∀ C ∈ bs, (insert x S).card + bs.length ≤ C.card := by
      intro C hc
      have hC := h C (by simp [hc])
      rw [Finset.card_insert_of_notMem hxf]
      simp only [List.length_cons] at hC
      omega
    obtain ⟨T, hT⟩ := ih (insert x S) htail
    exact ⟨T, Allocation.cons x hx hxf hT⟩
theorem allocate_after_hall {ι : Type} [DecidableEq ι]
    (R H U : Finset ι) (first second : List (Finset ι)) (K : ℕ)
    (hK : 2 ≤ K) (hR : R.card = 2) (hRH : Disjoint R H)
    (h0 : R ∪ H ⊆ U)
    (hcount : H.card + first.length ≤ K - 2)
    (hparts : second.length ≤ first.length)
    (hF : ∀ B ∈ first, B ⊆ U ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ U ∧ 2*K-2 ≤ B.card) :
    ∃ T V, Allocation (R ∪ H) first T ∧ Allocation T second V ∧
      R ∪ H ⊆ V ∧ V ⊆ U ∧
      V.card = 2 + H.card + first.length + second.length := by
  have hcard : (R ∪ H).card = 2 + H.card := by
    rw [Finset.card_union_of_disjoint hRH, hR]
  obtain ⟨T, ht⟩ := greedy (R ∪ H) first (fun B hB ↦ by
    have h := (hF B hB).2
    omega)
  obtain ⟨h0T, hTU, hTc⟩ := allocation_facts ht h0 (fun B hB ↦ (hF B hB).1)
  obtain ⟨V, hv⟩ := greedy T second (fun B hB ↦ by
    have h := (hS B hB).2
    omega)
  obtain ⟨hTV, hVU, hVc⟩ := allocation_facts hv hTU (fun B hB ↦ (hS B hB).1)
  exact ⟨T, V, ht, hv, h0T.trans hTV, hVU, by omega⟩
theorem budget_of_rows (n hard onlyFirst dual low0 low1 low2 pend : ℕ)
    (hrows : n = 2 + hard + onlyFirst + dual + low0 + low1 + low2)
    (hpend : pend ≤ hard + onlyFirst + low1 + 2*low2) :
    2 + hard + (onlyFirst+dual) + dual + pend ≤ 2*n-2 := by
  omega
theorem cover (A : Finset ℕ) (L : ℤ) (M W K : ℕ)
    (R H : Finset ℤ) (first second : List (Finset ℤ))
    (hK : 2 ≤ K) (hR : R.card = 2) (hRH : Disjoint R H)
    (h0 : R ∪ H ⊆ signedSites L W)
    (hcount : H.card + first.length ≤ K - 2)
    (hparts : second.length ≤ first.length)
    (hF : ∀ B ∈ first, B ⊆ signedSites L W ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card)
    (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (pending : ℕ → ℕ)
    (hbudget : 2 + H.card + first.length + second.length +
        (∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p) ≤ 2*A.card-2)
    (hcap : ∀ T V, Allocation (R ∪ H) first T → Allocation T second V →
      ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + pending p*t) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨T, V, ht, hv, _, hvU, hvC⟩ :=
    allocate_after_hall R H (signedSites L W) first second K hK hR hRH
      h0 hcount hparts hF hS
  obtain ⟨B, hbU, hbC, hbDv⟩ := Erdos708.PendingProduct.exists_signed_product_of_pending
    A V L M W pending hW hA hvU (hcap T V ht hv)
  refine ⟨V ∪ B, Finset.union_subset hvU (hbU.trans Finset.sdiff_subset), ?_, hbDv⟩
  have hu := Finset.card_union_le V B
  omega
end Erdos708.FiniteHallGreedy
end

-- TwoReservedRows.lean
section
namespace Erdos708.TwoReservedRows
open Finset Erdos708.OccupiedSeedCapRepair
def menu (L : ℤ) (W d : ℕ) : Finset ℤ :=
  (signedSites L W).filter (fun x ↦ (d : ℤ) ∣ x)
theorem menu_card_ge_of_mul_le (L : ℤ) (W d n : ℕ) (hd : 0 < d)
    (h : d*n ≤ W) : n ≤ (menu L W d).card := by
  let f : ℕ → ℕ := fun i ↦ d * (i+1)
  have hinj : Function.Injective f := fun _ _ he ↦
    Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd he)
  let A := (Finset.range n).image f
  have hA : ∀ x ∈ A, 0 < x ∧ x ≤ W := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : i+1 ≤ n := by simpa only [Nat.succ_le_iff] using Finset.mem_range.mp hi
    exact ⟨Nat.mul_pos hd (by omega), (Nat.mul_le_mul_left d hi').trans h⟩
  have hfilter : A.filter (fun x ↦ d ∣ x) = A := by
    refine Finset.filter_true_of_mem ?_
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i+1, rfl⟩
  have hm := signed_multiples_dominate A W W d L hA (le_refl _) hd
  rw [hfilter, Finset.card_image_of_injective _ hinj, Finset.card_range] at hm
  exact hm
private theorem double_of_lt_of_dvd {a b g : ℕ}
    (ha : 0 < a) (hab : a < b) (hga : g ∣ a) (hgb : g ∣ b) :
    2*g ≤ b := by
  obtain ⟨v, hv⟩ := hgb
  have hga' := Nat.le_of_dvd ha hga
  have hv' : 2 ≤ v := by
    by_contra! hsmall
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with he | he <;> simp [he] at hv <;> omega
  simpa only [Nat.mul_comm 2 g] using Nat.le_trans (Nat.mul_le_mul_left g hv') (le_of_eq hv.symm)
theorem reserve (L : ℤ) (W a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (haW : a ≤ W) (hbW : b ≤ W) (hne : a ≠ b) :
    ∃ x ∈ signedSites L W, ∃ y ∈ signedSites L W, x ≠ y ∧
      (((a : ℤ) ∣ x ∧ (b : ℤ) ∣ y) ∨
        (((a.lcm b : ℕ) : ℤ) ∣ x ∧ ((a.gcd b : ℕ) : ℤ) ∣ y)) := by
  have hma : 1 ≤ (menu L W a).card :=
    menu_card_ge_of_mul_le L W a 1 ha (by simpa using haW)
  have hmb : 1 ≤ (menu L W b).card :=
    menu_card_ge_of_mul_le L W b 1 hb (by simpa using hbW)
  obtain ⟨x, hx⟩ := Finset.one_le_card.mp hma
  obtain ⟨y, hy⟩ := Finset.one_le_card.mp hmb
  obtain ⟨hxs, hxd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hys, hyd⟩ := Finset.mem_filter.mp hy
  by_cases hxy : x = y
  · subst y
    have hga := Nat.gcd_dvd_left a b
    have hgb := Nat.gcd_dvd_right a b
    have h2 : (a.gcd b)*2 ≤ W := by
      have h2' : 2*(a.gcd b) ≤ W := by
        by_cases hlt : a < b
        · exact (double_of_lt_of_dvd ha hlt hga hgb).trans hbW
        · exact (double_of_lt_of_dvd hb (by omega) hgb hga).trans haW
      simpa only [Nat.mul_comm] using h2'
    have hm := menu_card_ge_of_mul_le L W (a.gcd b) 2 (Nat.gcd_pos_of_pos_left b ha) h2
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by omega : 1 < (menu L W (a.gcd b)).card)
    have hl : ((a.lcm b : ℕ) : ℤ) ∣ x :=
      Int.natCast_dvd.mpr (Nat.lcm_dvd_iff.mpr ⟨Int.natCast_dvd.mp hxd, Int.natCast_dvd.mp hyd⟩)
    by_cases hxs' : x = s
    · obtain ⟨hts, htd⟩ := Finset.mem_filter.mp ht
      exact ⟨x, hxs, t, hts, by simpa [hxs'] using hst, Or.inr ⟨hl, htd⟩⟩
    · obtain ⟨hss, hsd⟩ := Finset.mem_filter.mp hs
      exact ⟨x, hxs, s, hss, hxs', Or.inr ⟨hl, hsd⟩⟩
  · exact ⟨x, hxs, y, hys, hxy, Or.inl ⟨hxd, hyd⟩⟩
theorem reserve_product (L : ℤ) (W a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (haW : a ≤ W) (hbW : b ≤ W) (hne : a ≠ b) :
    ∃ x ∈ signedSites L W, ∃ y ∈ signedSites L W, x ≠ y ∧
      ((a*b : ℕ) : ℤ) ∣ x*y := by
  obtain ⟨x, hx, y, hy, hxy, h⟩ := reserve L W a b ha hb haW hbW hne
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa using mul_dvd_mul h1 h2
  · exact (by exact_mod_cast Nat.lcm_mul_gcd a b : (↑(a.lcm b) : ℤ) * ↑(a.gcd b) = (↑(a*b) : ℤ)) ▸ mul_dvd_mul h1 h2
theorem reserve_layers (L : ℤ) (W a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (haW : a ≤ W) (hbW : b ≤ W) (hne : a ≠ b) :
    ∃ R ⊆ signedSites L W, R.card = 2 ∧
      ∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
        (R.filter (fun y ↦ (d : ℤ) ∣ y)).card := by
  obtain ⟨x, hx, y, hy, hxy, h⟩ := reserve L W a b ha hb haW hbW hne
  refine ⟨{x,y}, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  · simp [hxy]
  · intro d
    by_cases hda : d ∣ a <;> by_cases hdb : d ∣ b
    · have hboth : (d : ℤ) ∣ x ∧ (d : ℤ) ∣ y := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(Int.natCast_dvd_natCast.mpr hda).trans h1,
            (Int.natCast_dvd_natCast.mpr hdb).trans h2⟩
        · exact ⟨(Int.natCast_dvd_natCast.mpr (hda.trans (Nat.dvd_lcm_left a b))).trans h1,
            (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hda hdb)).trans h2⟩
      simp [Finset.filter_insert, Finset.filter_singleton, hda, hdb, hboth.1, hboth.2, hxy, hne]
    · have hdX : (d : ℤ) ∣ x := by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Int.natCast_dvd_natCast.mpr hda).trans h1
        · exact (Int.natCast_dvd_natCast.mpr (hda.trans (Nat.dvd_lcm_left a b))).trans h1
      have hpos : 1 ≤ (({x,y} : Finset ℤ).filter (fun z ↦ (d : ℤ) ∣ z)).card :=
        Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨by simp, hdX⟩⟩
      simpa [Finset.filter_insert, Finset.filter_singleton, hda, hdb] using hpos
    · have hpos : 1 ≤ (({x,y} : Finset ℤ).filter (fun z ↦ (d : ℤ) ∣ z)).card := by
        apply Finset.one_le_card.mpr
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨y, Finset.mem_filter.mpr ⟨by simp, (Int.natCast_dvd_natCast.mpr hdb).trans h2⟩⟩
        · exact ⟨x, Finset.mem_filter.mpr ⟨by simp,
            (Int.natCast_dvd_natCast.mpr (hdb.trans (Nat.dvd_lcm_right a b))).trans h1⟩⟩
      simpa [Finset.filter_insert, Finset.filter_singleton, hda, hdb] using hpos
    · simp [Finset.filter_insert, Finset.filter_singleton, hda, hdb]
end Erdos708.TwoReservedRows
end

-- FiniteHallTerminal.lean
section
namespace Erdos708.FiniteHallTerminal
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.FiniteHallGreedy
theorem cover_of_capped_hall {Q D : Type} [Fintype Q] [DecidableEq D]
    (A : Finset ℕ) (L : ℤ) (M W K a b : ℕ)
    (typeOf : Q → D) (bank : D → Finset ℤ) (mult : D → ℕ)
    (first second : List (Finset ℤ)) (pending : ℕ → ℕ)
    (hK : 2 ≤ K) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hcount : Fintype.card Q + first.length ≤ K-2)
    (hparts : second.length ≤ first.length)
    (hbank : ∀ d, bank d ⊆ signedSites L W)
    (hcnt : ∀ d, ((Finset.univ : Finset Q).filter (fun q ↦ typeOf q = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ d ∈ S, mult d) ≤ (S.biUnion bank).card)
    (hF : ∀ B ∈ first, B ⊆ signedSites L W ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card)
    (hbudget : 2 + Fintype.card Q + first.length + second.length +
      (∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p) ≤ 2*A.card-2)
    (hcap : ∀ (R : Finset ℤ) (f : Q → ℤ) (T V : Finset ℤ),
      R ⊆ signedSites L W → R.card = 2 →
      (∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
        (R.filter (fun y ↦ (d : ℤ) ∣ y)).card) →
      Function.Injective f → (∀ q, f q ∈ bank (typeOf q) \ R) →
      Allocation (R ∪ Finset.univ.image f) first T → Allocation T second V →
      ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + pending p*t) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨R, hRU, hRc, hRl⟩ := Erdos708.TwoReservedRows.reserve_layers L W a b
    (hA a ha).1 (hA b hb).1 ((hA a ha).2.trans hW) ((hA b hb).2.trans hW) hab
  obtain ⟨f, hf, hfe⟩ := Erdos708.CappedHallSeed.matching typeOf bank mult R (K-2)
    (by omega) hRc hcnt hHall
  let H := Finset.univ.image f
  have hHc : H.card = Fintype.card Q := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hRH : Disjoint R H := by
    refine Finset.disjoint_left.mpr ?_
    intro x hr hh
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hh
    exact (Finset.mem_sdiff.mp (hfe q)).2 hr
  have hHU : H ⊆ signedSites L W := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbank _ (Finset.mem_sdiff.mp (hfe q)).1
  exact Erdos708.FiniteHallGreedy.cover A L M W K R H first second hK hRc hRH
    (Finset.union_subset hRU hHU) (by simpa only [hHc] using hcount)
    hparts hF hS hW hA pending (by simpa only [hHc] using hbudget)
    (fun T V ht hv ↦ hcap R f T V hRU hRc hRl hf hfe ht hv)
end Erdos708.FiniteHallTerminal
end

-- FiniteRowCharge.lean
section
namespace Erdos708.FiniteRowCharge
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.FiniteHallGreedy
theorem reserve_minmax_cap (x y t : ℕ) :
    min (max x y) t + min (min x y) t = min x t + min y t := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, min_eq_left h, Nat.add_comm]
  · rw [max_eq_left (by omega : y ≤ x), min_eq_right (by omega : y ≤ x)]
structure TwoLegLedger (A : Finset ℕ) (reserve : Finset ℕ)
    (R V : Finset ℤ) (p : ℕ) where
  pending : Finset ℕ
  exponent : ℕ × Bool → ℕ
  destination : ℕ × Bool → ℤ
  whole : ∀ a ∈ (A \ reserve) \ pending,
    exponent (a, false) + exponent (a, true) = a.factorization p
  selected : ∀ f : ℕ × Bool, f.1 ∈ (A \ reserve) \ pending →
    0 < exponent f → destination f ∈ V \ R
  distinct : ∀ f g : ℕ × Bool, f.1 ∈ (A \ reserve) \ pending →
    g.1 ∈ (A \ reserve) \ pending → 0 < exponent f → 0 < exponent g →
    destination f = destination g → f = g
  divisible : ∀ f : ℕ × Bool, f.1 ∈ (A \ reserve) \ pending →
    0 < exponent f → ((p ^ exponent f : ℕ) : ℤ) ∣ destination f
private theorem rowDepth_of_mem (A : Finset ℕ) (p a : ℕ) (ha : a ∈ A) :
    a.factorization p ≤ sourceDepth A p :=
  Finset.le_sup (f := fun x : ℕ ↦ x.factorization p) ha
theorem nonreserve_cap (A C : Finset ℕ) (R V : Finset ℤ) (p b t : ℕ)
    (hp : p.Prime) (row : TwoLegLedger A C R V p) (htickets : row.pending.card ≤ b) :
    cap (fun x ↦ x.factorization p) (A \ C) t ≤
      cap (signedHeight p (sourceDepth A p)) (V \ R) t + b*t := by
  classical
  let F := (((A \ C) \ row.pending).product (Finset.univ : Finset Bool)).filter
    (fun f ↦ 0 < row.exponent f)
  have memF (f : ℕ × Bool) : f ∈ F ↔ f.1 ∈ (A \ C) \ row.pending ∧ 0 < row.exponent f := by
    simp [F]
  have hwhole : ∀ a ∈ (A \ C) \ row.pending,
      a.factorization p ≤ ∑ f ∈ F with f.1 = a, row.exponent f := by
    intro a ha
    have hset : F.filter (fun f ↦ f.1 = a) =
        ({(a,false), (a,true)} : Finset (ℕ × Bool)).filter (fun f ↦ 0 < row.exponent f) := by
      ext ⟨z,j⟩
      cases j <;> simp_all [Finset.mem_filter, and_comm]
    rw [hset, Finset.sum_filter]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [← row.whole a ha]
    split <;> split <;> omega
  have hcap := Erdos708.LiteralChargeCaps.chargeCap (A \ C) row.pending F (V \ R)
    (fun x ↦ x.factorization p) row.exponent (signedHeight p (sourceDepth A p))
    Prod.fst row.destination (fun f hf ↦ ((memF f).mp hf).1) hwhole
    (fun f hf ↦ row.selected f ((memF f).mp hf).1 ((memF f).mp hf).2)
    (fun f hf g hg he ↦ row.distinct f g ((memF f).mp hf).1 ((memF g).mp hg).1
      ((memF f).mp hf).2 ((memF g).mp hg).2 he)
    (fun f hf ↦ by
      obtain ⟨hfrow, hfpos⟩ := (memF f).mp hf
      have hsrc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hfrow).1).1
      have hw := row.whole f.1 hfrow
      have hd := rowDepth_of_mem A p f.1 hsrc
      have hbound : row.exponent f ≤ sourceDepth A p := by
        obtain ⟨a,j⟩ := f
        change row.exponent (a,false) + row.exponent (a,true) = a.factorization p at hw
        change a.factorization p ≤ sourceDepth A p at hd
        cases j <;> omega
      exact (signedHeight_layer_iff p (sourceDepth A p) (row.exponent f)
        (row.destination f) hp hbound).mpr (row.divisible f hfrow hfpos)) t
  exact hcap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t htickets) _)
theorem reserve_cap (A : Finset ℕ) (R : Finset ℤ) (a b p t : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hA : ∀ x ∈ A, 0 < x)
    (hp : p.Prime) (ht : t ≤ sourceDepth A p)
    (hlayers : ∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
      (R.filter (fun y ↦ (d : ℤ) ∣ y)).card) :
    cap (fun x ↦ x.factorization p) {a,b} t ≤
      cap (signedHeight p (sourceDepth A p)) R t := by
  have h : ∀ j : ℕ, 0 < j → j ≤ sourceDepth A p →
      (({a,b} : Finset ℕ).filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (R.filter (fun y ↦ j ≤ signedHeight p (sourceDepth A p) y)).card := by
    intro j _ hj
    have hsrc : (({a,b} : Finset ℕ).filter (fun x ↦ j ≤ x.factorization p)) =
        ({a,b} : Finset ℕ).filter (fun x ↦ p^j ∣ x) := by
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx ↦ (hp.pow_dvd_iff_le_factorization ?_).symm
      apply ne_of_gt
      apply hA x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    rw [hsrc]
    exact (hlayers (p^j)).trans (Finset.card_le_card (fun x hx ↦ by
      obtain ⟨hr, hx'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr, (signedHeight_layer_iff p (sourceDepth A p) j x hp hj).mpr hx'⟩))
  have hc := cap_tail_of_layer_counts (signedHeight p (sourceDepth A p)) R
    (fun x ↦ x.factorization p) {a,b} (sourceDepth A p) h 0 t (Nat.zero_le _) ht
  simpa [cap] using hc
theorem assembled_cap (A : Finset ℕ) (R V : Finset ℤ) (a b p B t : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hA : ∀ x ∈ A, 0 < x)
    (hp : p.Prime) (ht : t ≤ sourceDepth A p) (hRV : R ⊆ V)
    (hlayers : ∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
      (R.filter (fun y ↦ (d : ℤ) ∣ y)).card)
    (row : TwoLegLedger A {a,b} R V p) (htickets : row.pending.card ≤ B) :
    cap (fun x ↦ x.factorization p) A t ≤
      cap (signedHeight p (sourceDepth A p)) V t + B*t := by
  have hrows : ({a,b} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hres := reserve_cap A R a b p t ha hb hA hp ht hlayers
  have hnr := nonreserve_cap A {a,b} R V p B t hp row htickets
  have hs := Finset.sum_sdiff (f := fun x : ℕ ↦ min (x.factorization p) t) hrows
  have hv := Finset.sum_sdiff (f := fun y : ℤ ↦ min (signedHeight p (sourceDepth A p) y) t) hRV
  simp only [cap] at hres hnr ⊢
  rw [← hs, ← hv]
  omega
structure FactorPlacement (A C : Finset ℕ) (R V : Finset ℤ) where
  factor : ℕ × Bool → ℕ
  rest : ℕ → ℕ
  site : ℕ × Bool → ℤ
  factor_nonzero : ∀ f : ℕ × Bool, f.1 ∈ A \ C → factor f ≠ 0
  rest_nonzero : ∀ a ∈ A \ C, rest a ≠ 0
  product : ∀ a ∈ A \ C, factor (a,false)*factor (a,true)*rest a = a
  selected : ∀ f : ℕ × Bool, f.1 ∈ A \ C → factor f ≠ 1 → site f ∈ V \ R
  divisible : ∀ f : ℕ × Bool, f.1 ∈ A \ C → factor f ≠ 1 → (factor f : ℤ) ∣ site f
  distinct : ∀ f g : ℕ × Bool, f.1 ∈ A \ C → g.1 ∈ A \ C →
    factor f ≠ 1 → factor g ≠ 1 → site f = site g → f = g
def deferredRows {A C : Finset ℕ} {R V : Finset ℤ}
    (F : FactorPlacement A C R V) (p : ℕ) : Finset ℕ :=
  (A \ C).filter (fun a ↦ p ∣ F.rest a)
theorem ticket_count {A C : Finset ℕ} {R V : Finset ℤ}
    (F : FactorPlacement A C R V) (P : Finset ℕ) :
    (∑ p ∈ P, (deferredRows F p).card) =
      ∑ a ∈ A \ C, (P.filter (fun p ↦ p ∣ F.rest a)).card := by
  simp_rw [deferredRows, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm
theorem reserve_cap_identity (a b p t : ℕ) (hab : a ≠ b) :
    min (max (a.factorization p) (b.factorization p)) t +
      min (min (a.factorization p) (b.factorization p)) t =
      cap (fun x ↦ x.factorization p) {a,b} t := by
  rw [reserve_minmax_cap, cap, Finset.sum_insert (by simpa using hab), Finset.sum_singleton]
def ledgerOfFactors {A C : Finset ℕ} {R V : Finset ℤ}
    (F : FactorPlacement A C R V) (p : ℕ) (hp : p.Prime) :
    TwoLegLedger A C R V p where
  pending := deferredRows F p
  exponent f := (F.factor f).factorization p
  destination := F.site
  whole a ha := by
    obtain ⟨hac, hnot⟩ := Finset.mem_sdiff.mp ha
    have hd : ¬ p ∣ F.rest a := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hac,h⟩)
    have hf := F.product a hac
    calc
      (F.factor (a,false)).factorization p + (F.factor (a,true)).factorization p =
          (F.factor (a,false)*F.factor (a,true)*F.rest a).factorization p := by
        rw [Nat.factorization_mul
          (mul_ne_zero (F.factor_nonzero (a,false) hac) (F.factor_nonzero (a,true) hac))
          (F.rest_nonzero a hac), Nat.factorization_mul
          (F.factor_nonzero (a,false) hac) (F.factor_nonzero (a,true) hac)]
        simp [Nat.factorization_eq_zero_of_not_dvd hd]
      _ = a.factorization p := congrArg (fun z : ℕ ↦ z.factorization p) hf
  selected f hf hpos := by
    refine F.selected f (Finset.mem_sdiff.mp hf).1 ?_
    intro he
    simp [he] at hpos
  distinct f g hf hg hfp hgp he := by
    refine F.distinct f g (Finset.mem_sdiff.mp hf).1 (Finset.mem_sdiff.mp hg).1 ?_ ?_ he
    · intro h
      simp [h] at hfp
    · intro h
      simp [h] at hgp
  divisible f hf hpos := by
    have h1 : F.factor f ≠ 1 := by
      intro h
      simp [h] at hpos
    have hd := hp.pow_dvd_iff_le_factorization (k := (F.factor f).factorization p) (F.factor_nonzero f (Finset.mem_sdiff.mp hf).1)
    exact (Int.natCast_dvd_natCast.mpr (hd.mpr le_rfl)).trans
      (F.divisible f (Finset.mem_sdiff.mp hf).1 h1)
theorem cover_of_factor_placements {Q D : Type} [Fintype Q] [DecidableEq D]
    (A : Finset ℕ) (L : ℤ) (M W K a b : ℕ)
    (typeOf : Q → D) (bank : D → Finset ℤ) (mult : D → ℕ)
    (first second : List (Finset ℤ)) (pending : ℕ → ℕ)
    (hK : 2 ≤ K) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hcount : Fintype.card Q + first.length ≤ K-2)
    (hparts : second.length ≤ first.length)
    (hbank : ∀ d, bank d ⊆ signedSites L W)
    (hcnt : ∀ d, ((Finset.univ : Finset Q).filter (fun q ↦ typeOf q = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ d ∈ S, mult d) ≤ (S.biUnion bank).card)
    (hF : ∀ B ∈ first, B ⊆ signedSites L W ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card)
    (hbudget : 2 + Fintype.card Q + first.length + second.length +
      (∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p) ≤ 2*A.card-2)
    (hplaced : ∀ (R : Finset ℤ) (f : Q → ℤ) (T V : Finset ℤ),
      R ⊆ signedSites L W → R.card = 2 →
      (∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
        (R.filter (fun y ↦ (d : ℤ) ∣ y)).card) →
      Function.Injective f → (∀ q, f q ∈ bank (typeOf q) \ R) →
      Allocation (R ∪ Finset.univ.image f) first T → Allocation T second V →
      ∃ F : FactorPlacement A {a,b} R V,
        ∀ p ∈ (∏ x ∈ A, x).primeFactors, (deferredRows F p).card ≤ pending p) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  apply Erdos708.FiniteHallTerminal.cover_of_capped_hall A L M W K a b typeOf bank mult
    first second pending hK ha hb hab hW hA hcount hparts hbank hcnt hHall hF hS hbudget
  intro R f T V hRU hRc hRl hf hfe ht hv p hpMem t htt
  obtain ⟨F, hpend⟩ := hplaced R f T V hRU hRc hRl hf hfe ht hv
  have hHU : Finset.univ.image f ⊆ signedSites L W := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbank _ (Finset.mem_sdiff.mp (hfe q)).1
  obtain ⟨hrht, htu, _⟩ := allocation_facts ht (Finset.union_subset hRU hHU)
    (fun B hB ↦ (hF B hB).1)
  obtain ⟨htv, _, _⟩ := allocation_facts hv htu (fun B hB ↦ (hS B hB).1)
  have hRV : R ⊆ V := Finset.subset_union_left.trans (hrht.trans htv)
  have hp := Nat.prime_of_mem_primeFactors hpMem
  exact assembled_cap A R V a b p (pending p) t ha hb (fun x hx ↦ (hA x hx).1)
    hp htt hRV hRl (ledgerOfFactors F p hp) (hpend p hpMem)
end Erdos708.FiniteRowCharge
end

-- PhysicalRowPlan.lean
section
namespace Erdos708.PhysicalSlots
open Finset Erdos708.FiniteHallGreedy Erdos708.FiniteRowCharge
open Erdos708.OccupiedSeedCapRepair
theorem indexed {S T : Finset ℤ} {menus : List (Finset ℤ)} (h : Allocation S menus T) :
    S ⊆ T ∧ ∃ f : Fin menus.length → ℤ, Function.Injective f ∧
      ∀ i, f i ∈ menus.get i ∧ f i ∈ T ∧ f i ∉ S := by
  induction h with
  | nil S => exact ⟨Subset.rfl, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | @cons S B bs T x hx hf tail ih =>
    obtain ⟨ht, g, hg, hmem⟩ := ih
    refine ⟨(Finset.subset_insert x S).trans ht, Fin.cases x g, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
      · exact fun _ ↦ rfl
      · intro he
        change x = g l at he
        exact False.elim ((hmem l).2.2 (by simp [he]))
      · intro he
        change g k = x at he
        exact False.elim ((hmem k).2.2 (by simp [he]))
      · exact fun he ↦ congrArg Fin.succ (hg (show g k = g l from he))
    · intro i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · exact ⟨hx, ht (by simp), hf⟩
      · exact ⟨(hmem k).1, (hmem k).2.1, fun h ↦ (hmem k).2.2 (mem_insert_of_mem h)⟩
theorem append {X Y : Type} {S T V : Finset ℤ} {f : X → ℤ} {g : Y → ℤ}
    {m : X → Finset ℤ} {n : Y → Finset ℤ}
    (hst : S ⊆ T) (htv : T ⊆ V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hm : ∀ i, f i ∈ m i ∧ f i ∈ T ∧ f i ∉ S)
    (hn : ∀ j, g j ∈ n j ∧ g j ∈ V ∧ g j ∉ T) :
    Function.Injective (Sum.elim f g) ∧
    ∀ i, Sum.elim f g i ∈ Sum.elim m n i ∧ Sum.elim f g i ∈ V ∧ Sum.elim f g i ∉ S := by
  constructor
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hf he)
    · exact False.elim ((hn j).2.2 ((show f i = g j from he) ▸ (hm i).2.1))
    · exact False.elim ((hn i).2.2 ((show g i = f j from he).symm ▸ (hm j).2.1))
    · exact congrArg Sum.inr (hg he)
  · rintro (i|j)
    · exact ⟨(hm i).1, htv (hm i).2.1, (hm i).2.2⟩
    · exact ⟨(hn j).1, (hn j).2.1, fun h ↦ (hn j).2.2 (hst h)⟩
end Erdos708.PhysicalSlots
namespace Erdos708.RowPlan
open Finset Erdos708.FiniteHallGreedy Erdos708.FiniteRowCharge
open Erdos708.OccupiedSeedCapRepair
def active (rows : Finset ℕ) (factor : ℕ × Bool → ℕ) : Finset (ℕ × Bool) :=
  (rows ×ˢ (univ : Finset Bool)).filter (fun f ↦ factor f ≠ 1)
theorem mem_active {rows : Finset ℕ} {factor : ℕ × Bool → ℕ} {f : ℕ × Bool} :
    f ∈ active rows factor ↔ f.1 ∈ rows ∧ factor f ≠ 1 := by simp [active]
structure Plan (rows : Finset ℕ) {X : Type} (menu : X → Finset ℤ) where
  factor : ℕ × Bool → ℕ
  rest : ℕ → ℕ
  product : ∀ a ∈ rows, factor (a,false) * factor (a,true) * rest a = a
  order : ↥(active rows factor) ≃ X
  pays : ∀ f : ↥(active rows factor), ∀ y ∈ menu (order f), (factor f : ℤ) ∣ y
  cost : ∀ a ∈ rows, ((univ : Finset Bool).filter (fun i ↦ factor (a,i) ≠ 1)).card +
    (rest a).primeFactors.card ≤ 2
def tickets {rows : Finset ℕ} {X : Type} {menu : X → Finset ℤ}
    (plan : Plan rows menu) (p : ℕ) : ℕ := (rows.filter (fun a ↦ p ∣ plan.rest a)).card
theorem budget {rows : Finset ℕ} {X : Type} [Fintype X] {menu : X → Finset ℤ}
    (plan : Plan rows menu) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ a ∈ rows, plan.rest a ≠ 0) :
    Fintype.card X + ∑ p ∈ P, tickets plan p ≤ 2 * rows.card := by
  have horder : Fintype.card X = ∑ a ∈ rows,
      ((univ : Finset Bool).filter (fun i ↦ plan.factor (a,i) ≠ 1)).card := by
    rw [← Fintype.card_congr plan.order, Fintype.card_coe]
    simp only [active, card_eq_sum_ones, sum_filter, sum_product]
  have hsum : (∑ p ∈ P, tickets plan p) =
      ∑ a ∈ rows, (P.filter (fun p ↦ p ∣ plan.rest a)).card := by
    simp_rw [tickets, card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [horder, hsum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _a ∈ rows, 2 := by
      apply sum_le_sum
      intro a ha
      have hsub : P.filter (fun p ↦ p ∣ plan.rest a) ⊆ (plan.rest a).primeFactors := by
        intro p hp
        obtain ⟨hpP,hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hP p hpP,hd,hr a ha⟩
      exact (Nat.add_le_add_left (card_le_card hsub) _).trans (plan.cost a ha)
    _ = _ := by simp [Nat.mul_comm]
def realize {A C : Finset ℕ} {R V : Finset ℤ} {X : Type} {menu : X → Finset ℤ}
    (plan : Plan (A \ C) menu) (hA : ∀ a ∈ A, 0 < a)
    (f : X → ℤ) (hf : Function.Injective f)
    (hm : ∀ i, f i ∈ menu i ∧ f i ∈ V ∧ f i ∉ R) : FactorPlacement A C R V where
  factor := plan.factor
  rest := plan.rest
  site u := if h : u ∈ active (A \ C) plan.factor then f (plan.order ⟨u,h⟩) else 0
  factor_nonzero := by
    rintro ⟨a,i⟩ ha hz
    have he := plan.product a ha
    have hn := hA a (mem_sdiff.mp ha).1
    cases i <;> simp only [hz, zero_mul, mul_zero] at he <;> omega
  rest_nonzero a ha hz := by
    have he := plan.product a ha
    have hn := hA a (mem_sdiff.mp ha).1
    rw [hz, mul_zero] at he
    omega
  product := plan.product
  selected u hu hn := by
    have ha := mem_active.mpr ⟨hu,hn⟩
    rw [dite_eq_left ha]
    exact mem_sdiff.mpr (hm _).2
  divisible u hu hn := by
    have ha := mem_active.mpr ⟨hu,hn⟩
    rw [dite_eq_left ha]
    exact plan.pays ⟨u,ha⟩ _ (hm _).1
  distinct u v hu hv hnu hnv he := by
    have hau := mem_active.mpr ⟨hu,hnu⟩
    have hav := mem_active.mpr ⟨hv,hnv⟩
    rw [dite_eq_left hau, dite_eq_left hav] at he
    exact congrArg Subtype.val (plan.order.injective (hf he))
end Erdos708.RowPlan
namespace Erdos708.RowPlan
open Finset Erdos708.FiniteHallGreedy Erdos708.FiniteRowCharge
open Erdos708.OccupiedSeedCapRepair
local instance sumFintype (X Y : Type) [Fintype X] [Fintype Y] : Fintype (X ⊕ Y) where
  elems := univ.disjSum univ
  complete := by rintro (_ | _) <;> simp
private theorem card_sum (X Y : Type) [Fintype X] [Fintype Y] :
    Fintype.card (X ⊕ Y) = Fintype.card X + Fintype.card Y :=
  Finset.card_disjSum _ _
def menus {Q D : Type} (typeOf : Q → D) (bank : D → Finset ℤ)
    (first second : List (Finset ℤ)) :
    Q ⊕ (Fin first.length ⊕ Fin second.length) → Finset ℤ :=
  Sum.elim (fun q ↦ bank (typeOf q)) (Sum.elim first.get second.get)
theorem cover {Q D : Type} [Fintype Q] [DecidableEq D]
    (A : Finset ℕ) (L : ℤ) (M W K a b : ℕ)
    (typeOf : Q → D) (bank : D → Finset ℤ) (mult : D → ℕ)
    (first second : List (Finset ℤ))
    (hK : 2 ≤ K) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hcount : Fintype.card Q + first.length ≤ K-2)
    (hparts : second.length ≤ first.length)
    (hbank : ∀ d, bank d ⊆ signedSites L W)
    (hcnt : ∀ d, ((Finset.univ : Finset Q).filter (fun q ↦ typeOf q = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ d ∈ S, mult d) ≤ (S.biUnion bank).card)
    (hF : ∀ B ∈ first, B ⊆ signedSites L W ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card)
    (plan : Plan (A \ {a,b}) (menus typeOf bank first second)) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  apply cover_of_factor_placements A L M W K a b typeOf bank mult first second
    (tickets plan) hK ha hb hab hW hA hcount hparts hbank hcnt hHall hF hS
  · have hr : ∀ x ∈ A \ ({a,b} : Finset ℕ), plan.rest x ≠ 0 := by
      intro x hx hz
      have hp := (hA x (mem_sdiff.mp hx).1).1
      have he := plan.product x hx
      rw [hz, mul_zero] at he
      omega
    have hbudget := budget plan (∏ x ∈ A, x).primeFactors
      (fun _ h ↦ Nat.prime_of_mem_primeFactors h) hr
    have hsub : ({a,b} : Finset ℕ) ⊆ A := by exact insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
    rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simpa using hab),
      card_singleton] at hbudget
    simp only [card_sum, Fintype.card_fin] at hbudget
    have hsize := card_le_card hsub
    rw [card_insert_of_notMem (by simpa using hab), card_singleton] at hsize
    omega
  · intro R f T V _ _ _ hf hfe ht hv
    obtain ⟨hst,g,hg,hgm⟩ := PhysicalSlots.indexed ht
    obtain ⟨htv,k,hk,hkm⟩ := PhysicalSlots.indexed hv
    obtain ⟨hjoin,hmem⟩ := PhysicalSlots.append hst htv hg hk hgm hkm
    have hhard : ∀ i, f i ∈ bank (typeOf i) ∧
        f i ∈ R ∪ Finset.univ.image f ∧ f i ∉ R := by
      intro i
      exact ⟨(mem_sdiff.mp (hfe i)).1, mem_union_right _ (mem_image_of_mem f (mem_univ i)),
        (mem_sdiff.mp (hfe i)).2⟩
    obtain ⟨hj,hm⟩ := PhysicalSlots.append Finset.subset_union_left (hst.trans htv)
      hf hjoin hhard hmem
    exact ⟨realize plan (fun x hx ↦ (hA x hx).1) _ hj hm, fun _ _ ↦ le_rfl⟩
end Erdos708.RowPlan
end
