import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWSieveBridge
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Bjs.Sieve.RosserIwaniecComb.PointwiseAndTermination
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispSmoothPeriodic
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTSieveBoxes
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishShape

section PsLibTSieveCostShapeScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveCostShape
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartSieveTrim

open Finset BuchstabSwitching

namespace TwinSwitch.Sieve

noncomputable section

/-- The upper support stopped at triples whose third member reaches the cutoff. -/
def trimmedSupport (D cut : ℝ) (S : Finset ℕ) : Prop :=
  DPlus D S ∧ ((descPrimes S).getD 2 0 : ℝ) < cut

instance (D cut : ℝ) : DecidablePred (trimmedSupport D cut) :=
  Classical.decPred _

def trimmedWPlus (g : ℕ → ℝ) (D cut : ℝ) (P : Finset ℕ) : ℝ :=
  ∑ S ∈ P.powerset.filter (trimmedSupport D cut), (-1 : ℝ)^S.card * ∏ p ∈ S, g p

private theorem mem_lt_filter {P : Finset ℕ} {p q : ℕ}
    (h : q ∈ P.filter (· < p)) : q ∈ P ∧ q < p :=
  Finset.mem_filter.mp h

private theorem filter_lt_lt (P : Finset ℕ) {p q : ℕ} (h : q < p) :
    (P.filter (· < p)).filter (· < q) = P.filter (· < q) := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩, fun hx => ⟨⟨hx.1,hx.2.trans h⟩,hx.2⟩⟩

private theorem sum_by_max (P : Finset ℕ) (w : Finset ℕ → ℝ) (h0 : w ∅ = 0) :
    (∑ S ∈ P.powerset, w S) =
      ∑ p ∈ P, ∑ S ∈ (P.filter (· < p)).powerset, w (insert p S) := by
  have hempty : (∅ : Finset ℕ) ∈ P.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hempty, h0, add_zero, Finset.sum_sigma' P
    (fun p => (P.filter (· < p)).powerset) (fun p S => w (insert p S))]
  symm
  apply Finset.sum_bij (fun x _ => insert x.1 x.2)
  · rintro ⟨p, S⟩ hx
    obtain ⟨hp, hS⟩ := Finset.mem_sigma.mp hx
    exact Finset.mem_erase.mpr
      ⟨Finset.insert_nonempty p S |>.ne_empty, Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hp, (Finset.mem_powerset.mp hS).trans (Finset.filter_subset _ _)⟩)⟩
  · rintro ⟨p, S⟩ hx ⟨q, T⟩ hy heq
    have hS := Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).2
    have hT := Finset.mem_powerset.mp (Finset.mem_sigma.mp hy).2
    have hpq : p ≤ q := by
      have h : p ∈ insert q T := heq ▸ Finset.mem_insert_self p S
      rcases Finset.mem_insert.mp h with h | h
      · exact h.le
      · exact (mem_lt_filter (hT h)).2.le
    have hqp : q ≤ p := by
      have h : q ∈ insert p S := heq.symm ▸ Finset.mem_insert_self q T
      rcases Finset.mem_insert.mp h with h | h
      · exact h.le
      · exact (mem_lt_filter (hS h)).2.le
    have hpq' := le_antisymm hpq hqp
    subst q
    have hnp : p ∉ S := fun h => Nat.lt_irrefl p (mem_lt_filter (hS h)).2
    have hnq : p ∉ T := fun h => Nat.lt_irrefl p (mem_lt_filter (hT h)).2
    have he := congrArg (fun U : Finset ℕ => U.erase p) heq
    rw [Finset.erase_insert hnp, Finset.erase_insert hnq] at he
    subst T
    rfl
  · intro T hT
    obtain ⟨hne, hTsub⟩ := Finset.mem_erase.mp hT
    have hTne := Finset.nonempty_iff_ne_empty.mpr hne
    let p := T.max' hTne
    have hpT : p ∈ T := Finset.max'_mem T hTne
    have hTP := Finset.mem_powerset.mp hTsub
    refine ⟨⟨p,T.erase p⟩, Finset.mem_sigma.mpr ⟨hTP hpT, Finset.mem_powerset.mpr ?_⟩,
      Finset.insert_erase hpT⟩
    intro q hq
    obtain ⟨hne', hqT⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_filter.mpr ⟨hTP hqT, lt_of_le_of_ne (Finset.le_max' T q hqT) hne'⟩
  · intros
    rfl

private def deleted (g : ℕ → ℝ) (D cut : ℝ) (S : Finset ℕ) : ℝ :=
  if DPlus D S ∧ cut ≤ ((descPrimes S).getD 2 0 : ℝ) then
    -((-1 : ℝ)^S.card * ∏ p ∈ S, g p)
  else 0

private theorem sub_eq_sum_deleted (g : ℕ → ℝ) (D cut : ℝ) (P : Finset ℕ) :
    trimmedWPlus g D cut P - WPlus g D P = ∑ S ∈ P.powerset, deleted g D cut S := by
  rw [trimmedWPlus, WPlus, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  unfold deleted
  by_cases h : DPlus D S
  · by_cases hc : ((descPrimes S).getD 2 0 : ℝ) < cut
    · have ht : trimmedSupport D cut S := ⟨h,hc⟩
      have hd : ¬ (DPlus D S ∧ cut ≤ ((descPrimes S).getD 2 0 : ℝ)) :=
        fun hh => (not_le.mpr hc) hh.2
      rw [ite_eq_left ht, ite_eq_left h, ite_eq_right hd, sub_self]
    · have ht : ¬ trimmedSupport D cut S := fun hh => hc hh.2
      have hd : DPlus D S ∧ cut ≤ ((descPrimes S).getD 2 0 : ℝ) :=
        ⟨h, not_lt.mp hc⟩
      rw [ite_eq_right ht, ite_eq_left h, ite_eq_left hd, zero_sub]
  · have ht : ¬ trimmedSupport D cut S := fun hh => h hh.1
    have hd : ¬ (DPlus D S ∧ cut ≤ ((descPrimes S).getD 2 0 : ℝ)) := fun hh => h hh.1
    rw [ite_eq_right ht, ite_eq_right h, ite_eq_right hd, sub_self]

private theorem desc_two {p q : ℕ} (h : q < p) :
    descPrimes ({p, q} : Finset ℕ) = [p,q] := by
  rw [descPrimes_insert, descPrimes_singleton]
  simpa

private theorem desc_three {p q r : ℕ} {S : Finset ℕ}
    (hpq : q < p) (hqr : r < q) (hr : ∀ x ∈ S, x < r) :
    descPrimes (insert p (insert q (insert r S))) = p :: q :: r :: descPrimes S := by
  have hq (x : ℕ) (hx : x ∈ insert r S) : x < q := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ hqr
    · exact (hr x h).trans hqr
  have hp (x : ℕ) (hx : x ∈ insert q (insert r S)) : x < p := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ hpq
    · exact (hq x h).trans hpq
  rw [descPrimes_insert hp, descPrimes_insert hq, descPrimes_insert hr]

private theorem support_three {D : ℝ} {p q r : ℕ} {S : Finset ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : q < p) (hqr : r < q) (hS : ∀ x ∈ S, x < r) :
    DPlus D (insert p (insert q (insert r S))) ↔
      DPlus D ({p,q,r} : Finset ℕ) ∧ DMinus (D / ((p : ℝ) * q * r)) S := by
  have hq' (x : ℕ) (hx : x ∈ insert r S) : x < q := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ hqr
    · exact (hS x h).trans hqr
  have hp' (x : ℕ) (hx : x ∈ insert q (insert r S)) : x < p := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ hpq
    · exact (hq' x h).trans hpq
  have hq₀ (x : ℕ) (hx : x ∈ ({r} : Finset ℕ)) : x < q := by
    simpa [Finset.mem_singleton.mp hx] using hqr
  have hp₀ (x : ℕ) (hx : x ∈ ({q,r} : Finset ℕ)) : x < p :=
    hp' x (by
      rcases Finset.mem_insert.mp hx with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))))
  have hr₀ (x : ℕ) (hx : x ∈ (∅ : Finset ℕ)) : x < r :=
    (Finset.notMem_empty x hx).elim
  rw [DPlus_insert hp hp', DMinus_insert hq hq', DPlus_insert hr hS,
    DPlus_insert hp hp₀, DMinus_insert hq hq₀]
  change _ ↔ (_ ∧ DPlus (D / (p : ℝ) / (q : ℝ)) (insert r ∅)) ∧ _
  rw [DPlus_insert hr hr₀]
  simp only [DMinus_empty, and_true, div_div, and_assoc]

private theorem deleted_branch (g : ℕ → ℝ) (D cut : ℝ) (P : Finset ℕ)
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpq : q < p) (hqr : r < q) :
    (∑ S ∈ (P.filter (· < r)).powerset, deleted g D cut (insert p (insert q (insert r S)))) =
      if cut ≤ (r : ℝ) ∧ DPlus D ({p,q,r} : Finset ℕ) then
        g p * g q * g r * WMinus g (D / ((p : ℝ) * q * r)) (P.filter (· < r))
      else 0 := by
  rw [WMinus, Finset.mul_sum, Finset.sum_filter]
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro S hSm
    have hS : ∀ x ∈ S, x < r :=
      fun x hx => (mem_lt_filter (Finset.mem_powerset.mp hSm hx)).2
    have hrn : r ∉ S := fun hrS => Nat.lt_irrefl r (hS r hrS)
    have hqn : q ∉ insert r S := by
      intro hqS
      rcases Finset.mem_insert.mp hqS with he | hm
      · omega
      · exact (not_lt_of_ge hqr.le) (hS q hm)
    have hpn : p ∉ insert q (insert r S) := by
      intro hpS
      rcases Finset.mem_insert.mp hpS with he | hm
      · omega
      · rcases Finset.mem_insert.mp hm with he | hm
        · omega
        · exact (not_lt_of_ge (hqr.trans hpq).le) (hS p hm)
    have hget : (p :: q :: r :: descPrimes S).getD 2 0 = r := rfl
    simp only [deleted, desc_three hpq hqr hS, hget, support_three hp hq hr hpq hqr hS,
      h.1, h.2, true_and, and_true]
    split_ifs
    · rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem hqn,
        Finset.card_insert_of_notMem hrn, Finset.prod_insert hpn, Finset.prod_insert hqn,
        Finset.prod_insert hrn, pow_succ, pow_succ, pow_succ]
      ring
    · simp
  · apply Finset.sum_eq_zero
    intro S hSm
    have hS : ∀ x ∈ S, x < r :=
      fun x hx => (mem_lt_filter (Finset.mem_powerset.mp hSm hx)).2
    unfold deleted
    rw [desc_three hpq hqr hS]
    have hget : (p :: q :: r :: descPrimes S).getD 2 0 = r := rfl
    rw [hget, ite_eq_right (fun hh => h ⟨hh.2, ((support_three hp hq hr hpq hqr hS).mp hh.1).1⟩)]

theorem trimmedWPlus_sub_WPlus (g : ℕ → ℝ) (D cut : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p) (hcut : 0 < cut) :
    trimmedWPlus g D cut P - WPlus g D P =
      ∑ p ∈ P, ∑ q ∈ P.filter (· < p), ∑ r ∈ P.filter (· < q),
        if cut ≤ (r : ℝ) ∧ DPlus D ({p,q,r} : Finset ℕ) then
          g p * g q * g r * WMinus g (D / ((p : ℝ) * q * r)) (P.filter (· < r))
        else 0 := by
  rw [sub_eq_sum_deleted, sum_by_max P (deleted g D cut)]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [sum_by_max (P.filter (· < p)) (fun S => deleted g D cut (insert p S))]
    · apply Finset.sum_congr rfl
      intro q hq
      have hq' := mem_lt_filter hq
      rw [filter_lt_lt P hq'.2,
        sum_by_max (P.filter (· < q)) (fun S => deleted g D cut (insert p (insert q S)))]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr' := mem_lt_filter hr
        rw [filter_lt_lt P hr'.2]
        exact deleted_branch g D cut P (hP p hp) (hP q hq'.1) (hP r hr'.1) hq'.2 hr'.2
      · change deleted g D cut ({p,q} : Finset ℕ) = 0
        simp [deleted, desc_two hq'.2, not_le.mpr hcut]
    · simp [deleted, descPrimes_singleton, not_le.mpr hcut]
  · simp [deleted, descPrimes_empty, not_le.mpr hcut]

private theorem desc_insert_min {p : ℕ} {S : Finset ℕ} (hp : ∀ q ∈ S, p < q) :
    descPrimes (insert p S) = descPrimes S ++ [p] := by
  let L := descPrimes S
  have hl (q : ℕ) (hq : q ∈ L) : p < q := hp q ((Finset.mem_sort (· ≥ ·)).mp hq)
  have hnd : (L ++ [p]).Nodup := List.nodup_append.mpr
    ⟨S.sort_nodup (· ≥ ·), by simp, fun q hq r hr => by
      have he := List.mem_singleton.mp hr
      subst r
      exact (hl q hq).ne'⟩
  have hsort : (L ++ [p]).Pairwise (· ≥ ·) := List.pairwise_append.mpr
    ⟨S.pairwise_sort (· ≥ ·), by simp, fun q hq r hr => by
      have he := List.mem_singleton.mp hr
      subst r
      exact (hl q hq).le⟩
  have ht : (L ++ [p]).toFinset = insert p S := by
    ext q
    simp [L, descPrimes]
  have hs := (List.toFinset_sort (· ≥ ·) hnd).mpr hsort
  rw [ht] at hs
  exact hs

private theorem riCond_of_append_singleton (L : List ℕ) (p : ℕ) (b : Bool) (D a : ℝ)
    (h : riCond b D a (L ++ [p])) : riCond b D a L := by
  induction L generalizing b a with
  | nil => exact trivial
  | cons q L ih =>
    cases b
    · exact ih true (a * (q : ℝ)) h
    · exact ⟨h.1, ih false (a * (q : ℝ)) h.2⟩

private theorem riCond_append_skip (L : List ℕ) (p : ℕ) (b : Bool) (D a : ℝ)
    (hpar : L.length % 2 = if b then 1 else 0) :
    riCond b D a L → riCond b D a (L ++ [p]) := by
  induction L generalizing b a with
  | nil =>
    cases b
    · intro _
      exact trivial
    · simp at hpar
  | cons q L ih =>
    have hp : L.length % 2 = if !b then 1 else 0 := by
      cases b
      · change (L.length + 1) % 2 = 0 at hpar
        change L.length % 2 = 1
        omega
      · change (L.length + 1) % 2 = 1 at hpar
        change L.length % 2 = 0
        omega
    cases b
    · exact ih true (a * (q : ℝ)) hp
    · intro h
      exact ⟨h.1, ih false (a * (q : ℝ)) hp h.2⟩

private theorem getD_append_singleton (L : List ℕ) (p : ℕ) :
    (L ++ [p]).getD 2 0 = if L.length = 2 then p else L.getD 2 0 := by
  rcases L with _ | ⟨a,L⟩
  · rfl
  rcases L with _ | ⟨b,L⟩
  · rfl
  rcases L with _ | ⟨c,L⟩
  · rfl
  simp

private theorem trimmed_of_insert_min {D cut : ℝ} {p : ℕ} {S : Finset ℕ}
    (hcut : 0 < cut) (hp : ∀ q ∈ S, p < q) (h : trimmedSupport D cut (insert p S)) :
    trimmedSupport D cut S := by
  have hd := desc_insert_min hp
  refine ⟨?_, ?_⟩
  · have h₁ := h.1
    rw [DPlus, hd] at h₁
    exact riCond_of_append_singleton (descPrimes S) p true D 1 h₁
  · by_cases he : (descPrimes S).length = 2
    · have hget : (descPrimes S).getD 2 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_eq he)]
        rfl
      simpa only [hget, Nat.cast_zero] using hcut
    · have h₂ := h.2
      rwa [hd, getD_append_singleton, ite_eq_right he] at h₂

private theorem trimmed_insert_min_of_odd {D cut : ℝ} {p : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, p < q) (hodd : Odd S.card) (h : trimmedSupport D cut S) :
    trimmedSupport D cut (insert p S) := by
  have hlen : (descPrimes S).length = S.card := Finset.length_sort (s := S) (· ≥ ·)
  obtain ⟨m, hm⟩ := hodd
  have hpar : (descPrimes S).length % 2 = 1 := by omega
  have hne : (descPrimes S).length ≠ 2 := by omega
  refine ⟨?_, ?_⟩
  · rw [DPlus, desc_insert_min hp]
    exact riCond_append_skip (descPrimes S) p true D 1 hpar h.1
  · rw [desc_insert_min hp, getD_append_singleton, ite_eq_right hne]
    exact h.2

private theorem sum_powerset_insert {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (f : Finset ℕ → ℝ) :
    (∑ S ∈ (insert p P).powerset, f S) =
      ∑ S ∈ P.powerset, (f S + f (insert p S)) := by
  have hdisj : Disjoint P.powerset (P.powerset.image (insert p)) := by
    apply Finset.disjoint_left.mpr
    intro S hS him
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp him
    exact (Finset.notMem_of_mem_powerset_of_notMem hS hp) (Finset.mem_insert_self _ _)
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_add_distrib]
  intro S hS T hT he
  have hSn := Finset.notMem_of_mem_powerset_of_notMem hS hp
  have hTn := Finset.notMem_of_mem_powerset_of_notMem hT hp
  have he' := congrArg (fun V : Finset ℕ => V.erase p) he
  simpa only [Finset.erase_insert hSn, Finset.erase_insert hTn] using he'

/-- The stopped support gives an upper-bound sieve on every set of divisors. -/
theorem trimmedWPlus_pointwise_upper (D cut : ℝ) (P : Finset ℕ) (hcut : 0 < cut) :
    (if P = ∅ then (1 : ℝ) else 0) ≤ trimmedWPlus (fun _ => 1) D cut P := by
  by_cases hp0 : P = ∅
  · subst P
    have h0 : trimmedSupport D cut ∅ := by
      refine ⟨DPlus_empty D, ?_⟩
      simpa [descPrimes_empty] using hcut
    rw [trimmedWPlus, Finset.sum_filter]
    simp [h0]
  · have hP := Finset.nonempty_iff_ne_empty.mpr hp0
    let p := P.min' hP
    have hp : p ∈ P := Finset.min'_mem P hP
    have herase : p ∉ P.erase p := Finset.notMem_erase _ _
    rw [ite_eq_right hp0, trimmedWPlus, Finset.sum_filter]
    simp only [Finset.prod_const_one, mul_one]
    conv_rhs =>
      rw [← Finset.insert_erase hp, sum_powerset_insert herase]
    apply Finset.sum_nonneg
    intro S hS
    have hSn : p ∉ S := Finset.notMem_of_mem_powerset_of_notMem hS herase
    have hmin (q : ℕ) (hq : q ∈ S) : p < q := by
      obtain ⟨hne,hqP⟩ := Finset.mem_erase.mp (Finset.mem_powerset.mp hS hq)
      exact lt_of_le_of_ne (Finset.min'_le P q hqP) hne.symm
    rw [Finset.card_insert_of_notMem hSn, pow_succ]
    by_cases ha : trimmedSupport D cut S
    · by_cases hb : trimmedSupport D cut (insert p S)
      · rw [ite_eq_left ha, ite_eq_left hb]
        ring_nf
        exact le_rfl
      · have hEven : Even S.card := by
          by_contra hn
          exact hb (trimmed_insert_min_of_odd hmin (Nat.not_even_iff_odd.mp hn) ha)
        rw [ite_eq_left ha, ite_eq_right hb, add_zero, hEven.neg_one_pow]
        exact zero_le_one
    · have hb : ¬ trimmedSupport D cut (insert p S) :=
        fun h => ha (trimmed_of_insert_min hcut hmin h)
      rw [ite_eq_right ha, ite_eq_right hb, add_zero]

end

end TwinSwitch.Sieve

end PartSieveTrim

section PartSieveCostShape

open Real Filter ChenCore BuchstabSwitching

namespace TwinSwitch.Sieve

noncomputable section

def largePrimes (X : ℕ) (u z : ℝ) :=
  (siftPrimes 2 1 z).filter (fun p : ℕ => (X : ℝ)^u ≤ (p : ℝ))

def sieveLarge (i : Fin 160) (X : ℕ) (u : ℝ) :=
  largePrimes X u ((X : ℝ)^(theta i/2))

def sieveLevel (i : Fin 160) (X : ℕ) : ℕ := ⌊(X : ℝ)^(theta i)⌋₊

def mainWeight (i : Fin 160) (D cut : ℝ) (P : Finset ℕ) :=
  if i.val < 80 then trimmedWPlus chenG D cut P else WPlus chenG D P

def ResidualUpper : Prop :=
  ∀ η : ℝ, 0 < η → ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0 : ℝ) u₀,
    ∀ᶠ X : ℕ in atTop, ∀ (D z : ℝ), 0 < D → 1 < z → (X : ℝ)^(1/20 : ℝ) ≤ z →
      z ≤ X → 2 ≤ log D / log z → log D / log z ≤ 4 →
      WMinus chenG D (largePrimes X u z) ≤
        (cBuchstab * log (log D / log z - 1) / (log D / log z) + η) *
          sieveV chenG (largePrimes X u z)

def MainCost : Prop :=
  ∀ i : Fin 160, ∀ η : ℝ, 0 < η → ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0 : ℝ) u₀,
    ∀ᶠ X : ℕ in atTop,
      mainWeight i (sieveLevel i X) ((X : ℝ)^(stop i)) (sieveLarge i X u) ≤
      (buchstabF cBuchstab 2 * (1+charge i) + η) * sieveV chenG (sieveLarge i X u)

end
end TwinSwitch.Sieve

end PartSieveCostShape

end PsLibTSieveCostShapeScope

section PsLibTSieveRemainderScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveRemainder
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartSieveWeights

open Finset Dyadic2k.RI BuchstabSwitching
open scoped BigOperators

namespace TwinSwitch.Sieve
noncomputable section

/- The coefficient mass conversion is adapted from the public WeakChen sieve bridge. -/
private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((S.prod id).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (s.prod id) :=
      Nat.Coprime.prod_right fun q hq =>
        (hp.coprime_iff_not_dvd.mpr fun hdiv =>
          hps (((hs q hq).dvd_iff_eq hp.ne_one).mp hdiv ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, id_eq,
      Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, ih hs]
    congr 1
    exact Nat.cast_sub hp.one_le

theorem oddTotientMass_pruned_eq (P : Finset ℕ) (D : ℕ) (cut : ℝ) (hD : 2 ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Dyadic2k.RI.oddTotientMass D (prunedArithmetic P D cut) =
      trimmedWPlus ChenCore.chenG (D : ℝ) cut P := by
  classical
  unfold Dyadic2k.RI.oddTotientMass Dyadic2k.RI.oddModuli trimmedWPlus
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hP_odd : ∀ p ∈ P, p.Prime ∧ Odd p := fun p hp =>
    ⟨(hP p hp).1, (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega)⟩
  let domL := ((Finset.Icc 1 D).filter Odd).filter
    (fun d => Dyadic2k.RI.rosserPermitted P D true d ∧
      ((BuchstabSwitching.descPrimes d.primeFactors).getD 2 0 : ℝ) < cut)
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 D).filter Odd,
        prunedArithmetic P D cut n / (n.totient : ℝ)) =
      ∑ n ∈ domL, (-1 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) := by
    dsimp only [domL]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (if ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut then
      Dyadic2k.RI.mainRosser P D true n else 0) / (n.totient : ℝ) = _
    rw [Dyadic2k.RI.rosser_signed_indicator]
    by_cases hc : ((descPrimes n.primeFactors).getD 2 0 : ℝ) < cut <;>
      by_cases hp : rosserPermitted P D true n <;>
      simp only [hc, hp, zero_div, ite_true, ite_false, and_self, and_false, false_and]
  rw [hlhs_eq]
  refine Finset.sum_bij (fun n _ => n.primeFactors) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    obtain ⟨⟨hdiv, hlt, hadm⟩, hcut⟩ := hperm
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hdvd := Nat.mem_divisors.mp hdiv
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hsq : Squarefree n := by
      have hsqP : Squarefree (∏ p ∈ P, p) := by
        have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
        rwa [hpf_P] at h
      exact hsqP.squarefree_of_dvd hdvd.1
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    exact ⟨(WeakChen17693.DPlus_iff_upperRosser D hD n.primeFactors).mpr ⟨hprod_eq.symm ▸ hlt, hadm⟩, hcut⟩
  · intro a ha b hb hab
    obtain ⟨_, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hpb⟩ := Finset.mem_filter.mp hb
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hsqa : Squarefree a := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpa.1.1).1
    have hsqb : Squarefree b := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpb.1.1).1
    calc a = a.primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree hsqa).symm
      _ = b.primeFactors.prod id := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree hsqb
  · intro S hS
    obtain ⟨hsub, hDP, hcut⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hsub
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hpf_S : (S.prod id).primeFactors = S := by
      simpa only [id_eq] using Nat.primeFactors_prod hS_pr
    obtain ⟨hlt, hadm⟩ := (WeakChen17693.DPlus_iff_upperRosser D hD S).mp hDP
    have hpos : 1 ≤ S.prod id := Finset.prod_pos fun p hp => (hS_pr p hp).pos
    have hodd : Odd (S.prod id) := by
      have hS_odd : ∀ p ∈ S, Odd p := fun p hp => (hP_odd p (hsub hp)).2
      clear * - hS_odd
      induction S using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        rw [Finset.prod_insert hps]
        exact (hS_odd p (Finset.mem_insert_self p s)).mul
          (ih fun q hq => hS_odd q (Finset.mem_insert_of_mem hq))
    have hdiv : S.prod id ∈ (∏ p ∈ P, p).divisors := by
      rw [Nat.mem_divisors]
      refine ⟨?_, (Finset.prod_pos fun p hp => (hP_pr p hp).pos).ne'⟩
      simpa only [id_eq] using Finset.prod_dvd_prod_of_subset S P id hsub
    refine ⟨S.prod id, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩, hodd⟩, ⟨⟨hdiv, hlt, ?_⟩, ?_⟩⟩, hpf_S⟩
    · simpa only [hpf_S, ↓reduceIte] using hadm
    · simpa only [hpf_S] using hcut
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hdvd := Nat.mem_divisors.mp hperm.1.1
    have hsq : Squarefree n := hsqP.squarefree_of_dvd hdvd.1
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hS_pr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    have htot := totient_prod_primes hS_pr
    rw [hprod_eq] at htot
    rw [htot, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (hP p (hsub hp)).2
    simp [ChenCore.chenG, hp2, one_div]

private theorem divisors_to_subsets {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ S ∈ n.primeFactors.powerset, f (S.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

theorem pruned_support {P : Finset ℕ} {D : ℕ} {cut : ℝ} {n : ℕ}
    (h : prunedArithmetic P D cut n ≠ 0) : rosserPermitted P D true n := by
  classical
  change (if ((descPrimes n.primeFactors).getD 2 0 : ℝ) < cut then mainRosser P D true n else 0) ≠ 0 at h
  rw [rosser_signed_indicator] at h
  by_contra hn
  simp only [hn, ite_false, ite_self, ne_eq, not_true_eq_false] at h

theorem pruned_pointwise {P : Finset ℕ} {D : ℕ} {cut : ℝ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hD : 2 ≤ D) (hcut : 0 < cut) (hm : 0 < m) :
    sieveSetIndicator P m ≤ divisorSum (prunedArithmetic P D cut) m := by
  classical
  let W := P.prod id
  let n := m.gcd W
  have hW : 0 < W := Finset.prod_pos fun p hp => (hP p hp).pos
  have hWpf : W.primeFactors = P := by simpa only [W, id_eq] using Nat.primeFactors_prod hP
  have hWsq : Squarefree W := by have h := Nat.squarefree_prod_primeFactors W; rwa [hWpf] at h
  have hnW : n ∣ W := Nat.gcd_dvd_right m W
  have hnm : n ∣ m := Nat.gcd_dvd_left m W
  have hnsq := hWsq.squarefree_of_dvd hnW
  have hsub : n.primeFactors ⊆ P := hWpf ▸ Nat.primeFactors_mono hnW hW.ne'
  have hsubm : n.divisors ⊆ m.divisors := fun _ h => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors h).trans hnm, hm.ne'⟩
  have hreduce : divisorSum (prunedArithmetic P D cut) m = divisorSum (prunedArithmetic P D cut) n := by
    unfold divisorSum
    symm
    apply Finset.sum_subset hsubm
    intro d hd hnd
    by_contra! h
    have hdW : d ∣ W := (Nat.dvd_of_mem_divisors (pruned_support h).1)
    exact hnd (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hdW, hnsq.ne_zero⟩)
  have hfilter : sieveSetIndicator P m = if n.primeFactors = ∅ then 1 else 0 := by
    unfold sieveSetIndicator
    congr 1
    apply propext
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact h p (hsub hp) ((Nat.dvd_of_mem_primeFactors hp).trans hnm)
    · intro h p hp hpm
      have hpW : p ∣ W := dvd_prod_of_mem _ hp
      have hpN : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hP p hp, Nat.dvd_gcd hpm hpW, hnsq.ne_zero⟩
      rw [h] at hpN
      exact Finset.notMem_empty _ hpN
  rw [hfilter, hreduce]
  apply (trimmedWPlus_pointwise_upper (D : ℝ) cut n.primeFactors hcut).trans_eq
  unfold divisorSum trimmedWPlus
  rw [divisors_to_subsets hnsq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  have hSP := (Finset.mem_powerset.mp hS).trans hsub
  have hSpr : ∀ p ∈ S, p.Prime := fun p hp => hP p (hSP hp)
  have hpf : (S.prod id).primeFactors = S := by simpa only [id_eq] using Nat.primeFactors_prod hSpr
  have hdv : S.prod id ∈ W.divisors := Nat.mem_divisors.mpr
    ⟨Finset.prod_dvd_prod_of_subset S P id hSP, hW.ne'⟩
  have heq : rosserPermitted P D true (S.prod id) ↔ DPlus (D : ℝ) S := by
    rw [rosserPermitted, WeakChen17693.DPlus_iff_upperRosser D hD, hpf]
    change S.prod id ∈ (∏ p ∈ P, p).divisors at hdv
    simp only [hdv, true_and, ite_true]
  change (if trimmedSupport (D : ℝ) cut S then (-1 : ℝ)^S.card * ∏ p ∈ S, (1 : ℝ) else 0) =
    (if ((descPrimes (S.prod id).primeFactors).getD 2 0 : ℝ) < cut then
      mainRosser P D true (S.prod id) else 0)
  rw [rosser_signed_indicator, heq, hpf]
  by_cases hc : ((descPrimes S).getD 2 0 : ℝ) < cut <;> by_cases hd : DPlus (D : ℝ) S <;>
    simp only [trimmedSupport, hc, hd, Finset.prod_const_one, mul_one, and_self, and_false, false_and,
      ite_true, ite_false]


theorem pruned_hasPrimeSupport (P : Finset ℕ) (D : ℕ) (cut : ℝ) (hP : ∀ p ∈ P, p.Prime) :
    HasPrimeSupport P (prunedArithmetic P D cut) := by
  intro n hn p hp
  have hd := Nat.mem_divisors.mp (pruned_support hn).1
  have hs := Nat.primeFactors_mono hd.1 hd.2 hp
  rwa [Nat.primeFactors_prod hP] at hs

theorem pruned_range (P : Finset ℕ) (D : ℕ) (cut : ℝ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∀ n, ¬ (Odd n ∧ n ≤ D) → prunedArithmetic P D cut n = 0 := by
  intro n h
  by_contra hn
  have hpodd (p : ℕ) (hp : p ∈ P) : Odd p := by
    obtain ⟨hprime, hgt⟩ := hP p hp
    exact hprime.odd_of_ne_two (by omega)
  have hw : Odd (∏ p ∈ P, p) := by
    clear * - hpodd
    induction P using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
        rw [Finset.prod_insert hp]
        exact (hpodd p (mem_insert_self _ _)).mul (ih (fun q hq => hpodd q (mem_insert_of_mem hq)))
  have hD := pruned_support hn
  obtain ⟨a, ha⟩ := Nat.dvd_of_mem_divisors hD.1
  rw [ha, Nat.odd_mul] at hw
  exact h ⟨hw.1, hD.2.1.le⟩

private theorem indicator_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ sieveSetIndicator P n := by
  unfold sieveSetIndicator
  split <;> norm_num

/-- The small-prime upper weight and the pruned large-prime weight multiply. -/
theorem complete_pointwise {P Q : Finset ℕ} {D : ℕ} {cut : ℝ}
    {seed : ArithmeticFunction ℝ} (hP : ∀ p ∈ P, p.Prime)
    (hPQ : Disjoint Q P) (hD : 2 ≤ D) (hcut : 0 < cut)
    (hseed : HasPrimeSupport Q seed) (hbound : ∀ m, m ≠ 0 → sieveSetIndicator Q m ≤ divisorSum seed m)
    {m : ℕ} (hm : 0 < m) :
    sieveSetIndicator (Q ∪ P) m ≤ divisorSum (↑(seed * prunedArithmetic P D cut) : ℕ → ℝ) m := by
  classical
  rw [divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hseed (pruned_hasPrimeSupport P D cut hP)) hm.ne']
  have h : sieveSetIndicator (Q ∪ P) m = sieveSetIndicator Q m * sieveSetIndicator P m := by
    unfold sieveSetIndicator
    simp only [Finset.mem_union, or_imp, forall_and]
    split_ifs <;> simp_all
  rw [h]
  exact vector_sieve_upper (indicator_nonneg _ _) (indicator_nonneg _ _)
    (hbound m hm.ne') (pruned_pointwise hP hD hcut hm)

theorem complete_mass {P Q : Finset ℕ} {D U : ℕ} {cut : ℝ}
    {seed : ArithmeticFunction ℝ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hPQ : Disjoint Q P) (hD : 2 ≤ D)
    (hseed : HasPrimeSupport Q seed) (hrange : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) :
    oddTotientMass (U * D) (seed * prunedArithmetic P D cut) =
      oddTotientMass U seed * trimmedWPlus ChenCore.chenG (D : ℝ) cut P := by
  rw [oddTotientMass_convolution le_rfl hrange (pruned_range P D cut hP)
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hseed
      (pruned_hasPrimeSupport P D cut (fun p hp => (hP p hp).1))),
    oddTotientMass_pruned_eq P D cut hD hP]


end
end TwinSwitch.Sieve

end PartSieveWeights

section PartSieveCount

open Finset Dyadic2k.RI Filter
open scoped BigOperators

namespace TwinSwitch.Sieve

/-- Primes of the sifted form contribute to the divisor-sum upper weight. -/
theorem count_from_weight {I J P : Finset ℕ} {D : ℕ} {w : ArithmeticFunction ℝ}
    (hp : ∀ p ∈ P, p.Prime)
    (hdom : ∀ r ∈ I, ∀ q ∈ J, 2 < r*q ∧
      (∀ p ∈ P, p < r*q - 2) ∧ ∀ d ∈ oddModuli D, w d ≠ 0 → Nat.Coprime (r*q) d)
    (hsupp : ∀ d, d ∉ oddModuli D → w d = 0)
    (hw : ∀ m, 0 < m → sieveSetIndicator P m ≤ divisorSum w m) :
    ((selected I J).card : ℝ) ≤ ((I ×ˢ J).card : ℝ) * oddTotientMass D w +
      ∑ d ∈ oddModuli D, w d * TwinSwitch.Disp.discPrimeRect I J d := by
  classical
  have hdivSum (m : ℕ) (hm : 0 < m) : divisorSum w m =
      ∑ d ∈ oddModuli D, if d ∣ m then w d else 0 := by
    unfold divisorSum
    rw [← Finset.sum_filter]
    have he : (oddModuli D).filter (fun d => d ∣ m) = (m.divisors).filter (fun d => d ∈ oddModuli D) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2, hm.ne'⟩,h.1⟩, fun h => ⟨h.2,h.1.1⟩⟩
    rw [he]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnd
    exact hsupp d (fun hh => hnd (Finset.mem_filter.mpr ⟨hd, hh⟩))
  have hpoint (r q : ℕ) (hr : r ∈ I) (hq : q ∈ J) :
      (if (r*q-2).Prime then (1 : ℝ) else 0) ≤
        ∑ d ∈ oddModuli D, if r*q % d = 2 % d then w d else 0 := by
    obtain ⟨hm, hlt, _⟩ := hdom r hr q hq
    have hm' : 0 < r*q-2 := by omega
    have hd (d : ℕ) : d ∣ r*q - 2 ↔ r*q % d = 2 % d := by
      rw [← Nat.modEq_iff_dvd' (show 2 ≤ r*q by omega)]
      exact eq_comm
    simp_rw [← hd]
    rw [← hdivSum _ hm']
    apply le_trans _ (hw _ hm')
    unfold sieveSetIndicator
    by_cases hpr : Nat.Prime (r*q-2)
    · rw [ite_eq_left hpr, ite_eq_left]
      intro p hp' hpd
      exact (ne_of_lt (hlt p hp')) ((hpr.dvd_iff_eq (hp p hp').ne_one).mp hpd).symm
    · simp only [hpr, ite_false]
      split <;> norm_num
  have hc : ((selected I J).card : ℝ) = ∑ x ∈ I ×ˢ J, if (x.1*x.2-2).Prime then 1 else 0 := by
    unfold selected
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hc]
  calc
    _ ≤ ∑ x ∈ I ×ˢ J, ∑ d ∈ oddModuli D, if x.1*x.2 % d = 2 % d then w d else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      exact hpoint x.1 x.2 (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2
    _ = _ := by
      rw [Finset.sum_comm]
      unfold oddTotientMass
      rw [mul_sum, ← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hw0 : w d = 0
      · simp [hw0]
      have hcop : (I ×ˢ J).filter (fun x => Nat.Coprime (x.1*x.2) d) = I ×ˢ J := by
        apply Finset.filter_eq_self.mpr
        intro x hx
        obtain ⟨hr,hq⟩ := Finset.mem_product.mp hx
        exact (hdom _ hr _ hq).2.2 d hd hw0
      unfold TwinSwitch.Disp.discPrimeRect
      rw [hcop, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

end TwinSwitch.Sieve

end PartSieveCount

section PartSieveRemainder

open Finset Dyadic2k.RI Filter
open scoped BigOperators

namespace TwinSwitch.Sieve

/-- The distribution input, with constants uniform in the allowed exponent columns. -/
def RectangleDistribution : Prop :=
  ∀ u₀ : ℝ, 0 < u₀ → ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ),
      9/20 ≤ t → t ≤ 49/100 → AnalyticShape (binSlack/2) t q r s →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
      (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^B) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u₀ ≤ (p : ℝ)) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^B) →
        |∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^r⌋₊,
          ∑ w ∈ oddModuli ⌊(X:ℝ)^s⌋₊,
            α u * β v w * TwinSwitch.Disp.discPrimeRect I (ordinary U V) (u*v*w)| ≤
          C * X / (Real.log X)^A

private theorem convolution_sum_bounded (A B D : ℕ) (f g : ArithmeticFunction ℂ) (E : ℕ → ℂ)
    (hf : ∀ n, n ∉ oddModuli A → f n = 0) (hg : ∀ n, n ∉ oddModuli B → g n = 0)
    (hD : A*B ≤ D) :
    (∑ d ∈ oddModuli D, (f*g) d * E d) =
      ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B, f a * g b * E (a*b) := by
  classical
  unfold oddModuli at *
  let S := (Icc 1 A).filter Odd
  let T := (Icc 1 B).filter Odd
  let R := (Icc 1 D).filter Odd
  change (∑ d ∈ R, (f*g) d * E d) = ∑ a ∈ S, ∑ b ∈ T, f a*g b*E (a*b)
  have hmaps (ab : ℕ × ℕ) (hab : ab ∈ S ×ˢ T) : ab.1 * ab.2 ∈ R := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha, haodd⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbodd⟩ := Finset.mem_filter.mp hb
    have ham := Finset.mem_Icc.mp ha
    have hbm := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ham.1 hbm.1,
      (Nat.mul_le_mul ham.2 hbm.2).trans hD⟩, haodd.mul hbodd⟩
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  symm
  calc
    _ = ∑ ab ∈ (S ×ˢ T).filter (fun ab => ab.1*ab.2 = d), f ab.1*g ab.2*E d := by
      apply Finset.sum_congr rfl
      intro ab hab
      rw [(Finset.mem_filter.mp hab).2]
    _ = _ := ?_
  apply Finset.sum_subset
  · intro ab hab
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hab).2, hd0⟩
  · intro ab hab hab'
    have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
    by_cases h1 : ab.1 ∈ S
    · have h2 : ab.2 ∉ T := fun h2 => hab' (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1,h2⟩, he⟩)
      rw [hg _ h2, mul_zero, zero_mul]
    · rw [hf _ h1, zero_mul, zero_mul]

private theorem convolution_odd {A B : ℕ} {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, n ∉ oddModuli A → f n = 0) (hg : ∀ n, n ∉ oddModuli B → g n = 0) :
    ∀ n, n ∉ oddModuli (A*B) → (f*g) n = 0 := by
  classical
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : ab.1 ∈ oddModuli A
  · have hb : ab.2 ∉ oddModuli B := by
      intro hb
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
      obtain ⟨ha₀, ha₁⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb₀, hb₁⟩ := Finset.mem_Icc.mp hb
      apply hn
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha₀ hb₀,
        Nat.mul_le_mul ha₁ hb₁⟩, ha'.mul hb'⟩
    rw [hg _ hb, mul_zero]
  · rw [hf _ ha, zero_mul]

private theorem sum_odd_extend {A D : ℕ} (f : ArithmeticFunction ℂ) (E : ℕ → ℂ)
    (hA : A ≤ D) (hf : ∀ n, n ∉ oddModuli A → f n = 0) :
    (∑ d ∈ oddModuli D, f d * E d) = ∑ d ∈ oddModuli A, f d * E d := by
  symm
  apply Finset.sum_subset
  · exact Finset.filter_subset_filter Odd (Finset.Icc_subset_Icc_right hA)
  · intro d _ hd
    rw [hf d hd, zero_mul]

section
variable {ι : Type*} [Fintype ι]

/-- Group a threefold product into its three independent finite columns. -/
theorem convolution_sum_three (A B C D : ℕ) (f g h : ArithmeticFunction ℂ) (E : ℕ → ℂ)
    (hf : ∀ n, n ∉ oddModuli A → f n = 0) (hg : ∀ n, n ∉ oddModuli B → g n = 0)
    (hh : ∀ n, n ∉ oddModuli C → h n = 0)
    (hD : A*B*C ≤ D) :
    (∑ d ∈ oddModuli D, (f*g*h) d * E d) =
      ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B, ∑ c ∈ oddModuli C,
        (f a * (g b*h c)) * E (a*b*c) := by
  rw [convolution_sum_bounded _ _ _ _ _ _ (convolution_odd hf hg) hh hD]
  calc
    _ = ∑ c ∈ oddModuli C, ∑ d ∈ oddModuli (A*B), (f*g) d * (h c * E (d*c)) := by
      simp only [mul_assoc]
      exact Finset.sum_comm
    _ = ∑ c ∈ oddModuli C, ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B,
        f a * g b * (h c * E (a*b*c)) := by
      apply Finset.sum_congr rfl
      intro c _
      exact convolution_sum_bounded A B (A*B) f g (fun d => h c * E (d*c)) hf hg le_rfl
    _ = _ := by
      simp only [mul_assoc]
      rw [Finset.sum_comm (s := oddModuli C) (t := oddModuli A)]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

end

noncomputable def asComplex (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩

@[simp] theorem asComplex_apply (f : ArithmeticFunction ℝ) (n : ℕ) : asComplex f n = (f n : ℂ) := rfl

noncomputable def oddPart (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if Odd n then f n else 0, by simp⟩

private theorem oddPart_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    oddPart f n = if Odd n then f n else 0 := rfl

private theorem oddPart_norm (f : ArithmeticFunction ℂ) (n : ℕ) : ‖oddPart f n‖ ≤ ‖f n‖ := by
  rw [oddPart_apply]
  split <;> simp

private theorem oddPart_support {f : ArithmeticFunction ℂ} {D : ℕ}
    (hf : ∀ n, D < n → f n = 0) (n : ℕ) (hn : n ∉ oddModuli D) : oddPart f n = 0 := by
  by_cases h : Odd n
  · have hn₀ : 1 ≤ n := by by_contra! hh; interval_cases n; exact (by decide : ¬Odd (0 : ℕ)) h
    have hnD : D < n := lt_of_not_ge fun hd => hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₀,hd⟩,h⟩)
    rw [oddPart_apply, ite_eq_left h, hf n hnD]
  · rw [oddPart_apply, ite_eq_right h]

private theorem odd_dvd {n a : ℕ} (hn : Odd n) (ha : a ∣ n) : Odd a := by
  obtain ⟨b, hb⟩ := ha
  exact (Nat.odd_mul.mp (hb ▸ hn)).1

private theorem oddPart_mul (f g : ArithmeticFunction ℂ) {n : ℕ} (hn : Odd n) :
    (oddPart f * oddPart g) n = (f*g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  have hh := Nat.mem_divisorsAntidiagonal.mp hab
  have hs : Odd ab.1 ∧ Odd ab.2 := Nat.odd_mul.mp (hh.1 ▸ hn)
  rw [oddPart_apply, oddPart_apply, ite_eq_left hs.1, ite_eq_left hs.2]

private theorem oddPart_three (f g h : ArithmeticFunction ℂ) {n : ℕ} (hn : Odd n) :
    (oddPart f * oddPart g * oddPart h) n = (f*g*h) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  have hs : Odd ab.1 ∧ Odd ab.2 := Nat.odd_mul.mp ((Nat.mem_divisorsAntidiagonal.mp hab).1 ▸ hn)
  rw [oddPart_mul f g hs.1, oddPart_apply, ite_eq_left hs.2]

/-- A bound for one independent box after the odd restriction and real part. -/
theorem bound_box {ι : Type*} [Fintype ι]
    (W : ι → ℂ) (f g h : ι → ArithmeticFunction ℂ) (E : ℕ → ℝ)
    {A B C D J : ℕ} {cost err : ℝ}
    (hf : ∀ a n, A < n → f a n = 0) (hg : ∀ a n, B < n → g a n = 0)
    (hh : ∀ a n, C < n → h a n = 0)
    (hb : ∀ a n, ‖f a n‖ ≤ (n.divisors.card : ℝ)^J ∧
      ‖g a n‖ ≤ (n.divisors.card : ℝ)^J ∧ ‖h a n‖ ≤ (n.divisors.card : ℝ)^J)
    {Rough : ℕ → Prop} (hrough : ∀ a n p, p.Prime → p ∣ n → (g a n ≠ 0 ∨ h a n ≠ 0) → Rough p)
    (hw : (∑ a, ‖W a‖) ≤ cost) (herr : 0 ≤ err)
    (hzero : ∀ n, D < n → (∑ a, W a*(f a*g a*h a) n) = 0)
    (hdist : ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
      (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(J+J)) →
      (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → Rough p) →
      (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(J+J)) →
      |∑ u ∈ oddModuli A, ∑ v ∈ oddModuli B, ∑ w ∈ oddModuli C, α u*β v w*E (u*v*w)| ≤ err) :
    |∑ d ∈ oddModuli D, (∑ a, W a*(f a*g a*h a) d).re * E d| ≤ 4 * cost * err := by
  classical
  let M := A*B*C
  let L := max D M
  have hDL : D ≤ L := le_max_left _ _
  have hML : M ≤ L := le_max_right _ _
  have hsum (a : ι) :
      (∑ d ∈ oddModuli L, (f a*g a*h a) d * (E d : ℂ)) =
        ∑ u ∈ oddModuli A, ∑ v ∈ oddModuli B, ∑ w ∈ oddModuli C,
          f a u * (g a v * h a w) * (E (u*v*w) : ℂ) := by
    have hh' := convolution_sum_three A B C L (oddPart (f a)) (oddPart (g a)) (oddPart (h a))
      (fun n => (E n : ℂ)) (oddPart_support (hf a)) (oddPart_support (hg a))
      (oddPart_support (hh a)) hML
    convert hh' using 1
    · apply Finset.sum_congr rfl
      intro n hn
      rw [oddPart_three _ _ _ (Finset.mem_filter.mp hn).2]
    · apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w hw'
      simp only [oddPart_apply, ite_eq_left (Finset.mem_filter.mp hu).2,
        ite_eq_left (Finset.mem_filter.mp hv).2, ite_eq_left (Finset.mem_filter.mp hw').2]
  have hex : (∑ d ∈ oddModuli D, (∑ a, W a*(f a*g a*h a) d).re * E d) =
       ∑ d ∈ oddModuli L, (∑ a, W a*(f a*g a*h a) d).re * E d := by
    apply Finset.sum_subset (Finset.filter_subset_filter Odd (Finset.Icc_subset_Icc_right hDL))
    intro n hn hnot
    have hlt : D < n := by
      obtain ⟨hn₀, hn₁⟩ := Finset.mem_filter.mp hn
      exact lt_of_not_ge fun hh' => hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn₀).1, hh'⟩, hn₁⟩)
    rw [hzero n hlt, Complex.zero_re, zero_mul]
  have hrew : (∑ d ∈ oddModuli D, (∑ a, W a*(f a*g a*h a) d).re * E d) =
      ∑ u ∈ oddModuli A, ∑ v ∈ oddModuli B, ∑ w ∈ oddModuli C,
        (∑ a, W a*(f a u * (g a v * h a w))).re * E (u*v*w) := by
    rw [hex]
    simp only [Complex.re_sum, Finset.sum_mul]
    have H (u v : ℂ) (z : ℝ) : (u * v).re * z = (u * (v * (z : ℂ))).re := by
      rw [← mul_assoc, Complex.mul_re]; simp
    simp_rw [H]
    rw [tensor_sum_swap _ _ _ (fun a u v w => (W a * ((f a u * (g a v * h a w)) *
      (E (u*v*w) : ℂ))).re), Finset.sum_comm (s := oddModuli L) (t := univ)]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Complex.re_sum, ← Finset.mul_sum, hsum a]
    simp only [Finset.mul_sum,Complex.re_sum]
  rw [hrew]
  apply real_tensor_error W (fun a n => f a n) (fun a v w => g a v * h a w) E _ _ _ cost err herr hw
  intro a b c
  apply hdist
  · intro n
    have hn : (n.divisors.card : ℝ) ^ J ≤ (n.divisors.card : ℝ) ^ (J+J) := by
      by_cases hz : n = 0
      · subst n; simp; by_cases he : J = 0 <;> simp [he]
      · apply pow_le_pow_right₀ _ (by omega)
        exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hz]⟩)
    exact (coord_bound b _).trans ((hb a n).1.trans hn)
  · intro v w hn p hp hpd
    have hneq : g a v ≠ 0 ∧ h a w ≠ 0 := by
      by_contra! hb'
      by_cases h0 : g a v = 0
      · exact hn (by simp [h0, coord])
      · have h1 := hb' h0
        exact hn (by simp [h1, coord])
    rcases hp.dvd_mul.mp hpd with hv | hw'
    · exact hrough a v p hp hv (Or.inl hneq.1)
    · exact hrough a w p hp hw' (Or.inr hneq.2)
  · intro v w
    by_cases hv : v = 0
    · subst v; simp [coord]
    by_cases hw' : w = 0
    · subst w; simp [coord]
    have hd := mul_ne_zero hv hw'
    have hV : v.divisors ⊆ (v*w).divisors := fun d hd' =>
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd').trans (dvd_mul_right _ _), hd⟩
    have hW : w.divisors ⊆ (v*w).divisors := fun d hd' =>
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd').trans (dvd_mul_left _ _), hd⟩
    rw [pow_add]
    exact (coord_bound c _).trans ((norm_mul _ _).le.trans (mul_le_mul
      ((hb a v).2.1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hV) _))
      ((hb a w).2.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hW) _))
      (norm_nonneg _) (by positivity)))


theorem abs_sum_pruned_box {r X D U J : ℕ} {P : Finset ℕ}
    (j : Fin r → ℕ) (t cut : ℝ) (i : Fin 160) (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hDa : (D : ℝ) ≤ (X : ℝ)^theta i) (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) (hcut : i.val < 80 → cut ≤ (X:ℝ)^stop i)
    (hU : ((U * 2^r : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100)) (hUp : 1 ≤ U)
    (hj : j ∈ cutBoxProfiles P X r D cut) (seed : ArithmeticFunction ℂ)
    (hs : ∀ n, U < n → seed n = 0) (hB : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ)^J)
    (E : ℕ → ℝ) (err : ℝ) (he : 0 ≤ err)
    {Rough : ℕ → Prop} (hrough : ∀ p ∈ P, Rough p)
    (hdist : ∀ (q a b : ℝ), AnalyticShape (binSlack/2) t q a b →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(2*(J+r+1))) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → Rough p) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(2*(J+r+1))) →
        |∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^a⌋₊,
          ∑ w ∈ oddModuli ⌊(X:ℝ)^b⌋₊, α u*β v w*E (u*v*w)| ≤ err) :
    |∑ n ∈ oddModuli (U*D), (∑ d ∈ n.divisors, seed d * prunedBoxCount P j D cut (n/d)).re * E n| ≤
      4 * (3 + 2 * Real.log (rosserGridModulus X r)) ^ Fintype.card (RosserRow r) * err := by
  classical
  have hj' : ∃ x ∈ Fintype.piFinset (cutPrimeBox P j cut), tupleRosserCut D true x :=
    (Finset.mem_filter.mp hj).2
  obtain ⟨q,a,b,W,α,β,γ,hshape,hcost,hbound,hsupp,hprime,hrep⟩ :=
    pruned_box_complex j hX hD hDX hDa ht₁ ht₂ hP hcut hU hUp hj' seed hs hB
  simp_rw [hrep]
  apply bound_box W α β γ E (fun k n => (hsupp k n).1)
    (fun k n => (hsupp k n).2.1) (fun k n => (hsupp k n).2.2) hbound
    (fun k n p hp hpd hn => hrough p (hprime k n p hp hpd hn)) hcost he
  · intro n hmod
    rw [← hrep]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases h : U < d
    · rw [hs _ h, zero_mul]
    · have hdn : D ≤ n/d := by
        by_contra! hlt
        have hle := Nat.mul_le_mul (le_of_not_gt h) hlt.le
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at hle
        exact hmod.not_ge hle
      rw [prunedBox_eq_zero hdn, mul_zero]
  · intro A B hA hB' hB₀
    apply hdist q a b hshape A B ?_ hB' ?_
    · simpa only [two_mul] using hA
    · simpa only [two_mul] using hB₀


/-- Cumulative cost of the pruned weights after applying Type II to the boxes. -/
theorem bound_pruned_remainder {X D U R J : ℕ} {P : Finset ℕ} {t cut u : ℝ} {i : Fin 160}
    (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X) (hu : 0 < u) (hR : ⌈1/u⌉₊ ≤ R)
    (hDa : (D : ℝ) ≤ (X:ℝ)^theta i) (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ (p:ℝ))
    (hcut : 0 < cut) (hcut' : i.val < 80 → cut ≤ (X:ℝ)^stop i)
    (hU : ((U*2^R : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100)) (hUp : 1 ≤ U)
    (seed : ArithmeticFunction ℝ) (hs : ∀ n, U < n → seed n = 0)
    (hB : ∀ n, |seed n| ≤ (n.divisors.card : ℝ)^J) (E : ℕ → ℝ) (err : ℝ) (he : 0 ≤ err)
    (hdist : ∀ (q a b : ℝ), AnalyticShape (binSlack/2) t q a b →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(2*(J+R+1))) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X:ℝ)^u ≤ (p:ℝ)) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(2*(J+R+1))) →
        |∑ a₁ ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ a₂ ∈ oddModuli ⌊(X:ℝ)^a⌋₊,
          ∑ a₃ ∈ oddModuli ⌊(X:ℝ)^b⌋₊, α a₁*β a₂ a₃*E (a₁*a₂*a₃)| ≤ err) :
    |∑ n ∈ oddModuli (U*D), (seed * prunedArithmetic P D cut) n * E n| ≤
      (∑ r : Fin (R+1), rosserExpansionCost X r.val) * err := by
  classical
  let F (r : Fin (R+1)) := cutBoxProfiles P X r.val D cut
  let K (r : Fin (R+1)) := 4 * (3 + 2 * Real.log (rosserGridModulus X r.val)) ^ Fintype.card (RosserRow r.val)
  let T (r : Fin (R+1)) (j : Fin r.val → ℕ) (n : ℕ) :=
    (∑ d ∈ n.divisors, asComplex seed d * prunedBoxCount P j D cut (n/d)).re
  have hcoe (n : ℕ) : (seed * prunedArithmetic P D cut) n =
      ∑ r : Fin (R+1), (-1 : ℝ)^r.val * ∑ j ∈ F r, T r j n := by
    rw [convolution_apply]
    simp_rw [pruned_rank_sum hu hX hDX hR P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩) cut hcut,
      pruned_group_by_boxes P X _ D _ cut (fun p hp => (hP p hp).2.1), Complex.re_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := n.divisors) (t := univ)]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm (s := n.divisors) (t := F r)]
    simp only [T, Complex.re_sum, asComplex_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hrew : (∑ n ∈ oddModuli (U*D), (seed * prunedArithmetic P D cut) n * E n) =
      ∑ r : Fin (R+1), ∑ j ∈ F r, (-1 : ℝ)^r.val * (∑ n ∈ oddModuli (U*D), T r j n * E n) := by
    simp only [hcoe, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := oddModuli (U*D)) (t := univ)]
    apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_comm
  have hb (r : Fin (R+1)) (j : Fin r.val → ℕ) (hj : j ∈ F r) :
      |∑ n ∈ oddModuli (U*D), T r j n * E n| ≤ K r * err := by
    have hUr : ((U * 2^r.val : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100) := by
      have hp : 2^r.val ≤ (2:ℕ)^R := Nat.pow_le_pow_right (by norm_num) (by have := r.isLt; omega)
      apply le_trans _ hU
      exact_mod_cast Nat.mul_le_mul_left U hp
    apply abs_sum_pruned_box j t cut i hX hD hDX hDa ht₁ ht₂
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hcut' hUr hUp hj (asComplex seed)
      (fun n hn => by simp [hs n hn]) (fun n => by simpa [Complex.norm_real, Real.norm_eq_abs] using hB n)
      E err he (fun p hp => (hP p hp).2.2)
    · intro q a b hshape α β hα hβ hβ'
      refine hdist q a b hshape α β ?_ hβ ?_
      · intro n
        by_cases hn : n = 0
        · subst n
          have hz := hα 0
          simpa [Nat.divisors_zero, show 2*(J+r.val+1) ≠ 0 by omega,
            show 2*(J+R+1) ≠ 0 by omega] using hz
        · have hn₁ : (1:ℝ) ≤ n.divisors.card := by
            exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
          have hpow : 2*(J+r.val+1) ≤ 2*(J+R+1) := by have := r.isLt; omega
          exact (hα n).trans (pow_le_pow_right₀ hn₁ hpow)
      · intro v w
        by_cases hn : v*w = 0
        · have hz := hβ' v w
          simpa [hn, Nat.divisors_zero, show 2*(J+r.val+1) ≠ 0 by omega,
            show 2*(J+R+1) ≠ 0 by omega] using hz
        · have hn₁ : (1:ℝ) ≤ (v*w).divisors.card := by
            exact_mod_cast (show 1 ≤ (v*w).divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
          have hpow : 2*(J+r.val+1) ≤ 2*(J+R+1) := by have := r.isLt; omega
          exact (hβ' v w).trans (pow_le_pow_right₀ hn₁ hpow)
  rw [hrew, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  calc
    _ ≤ ∑ j ∈ F r, |(-1:ℝ)^r.val * ∑ n ∈ oddModuli (U*D), T r j n * E n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ F r, K r * err := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hb r j hj
    _ ≤ rosserExpansionCost X r.val * err := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      unfold rosserExpansionCost
      rw [mul_assoc]
      have hcard : ((F r).card : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ)^r.val := by
        exact_mod_cast cutBox_card P X r.val D cut
      have hK : 0 ≤ K r := by
        unfold K
        have h := Real.log_natCast_nonneg (rosserGridModulus X r.val)
        positivity
      simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_right hcard (mul_nonneg hK he)


end TwinSwitch.Sieve

end PartSieveRemainder

end PsLibTSieveRemainderScope
