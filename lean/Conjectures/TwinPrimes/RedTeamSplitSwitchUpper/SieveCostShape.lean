import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Bjs.Sieve.RosserIwaniecComb.PointwiseAndTermination
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.SieveBridge
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers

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
