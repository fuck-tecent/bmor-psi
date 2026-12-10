import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace R32JT

/-!
Elementary Brun geometric-block combinatorial sieve on finite sets.
All proofs are pure finite combinatorics on `Finset.powerset`.
-/

/-- Alternating truncated binomial sum identity:
`∑ j ∈ range (M + 1), (-1)^j * k.choose j = (-1)^M * (k - 1).choose M` for `1 ≤ k`. -/
lemma alt_sum_choose (k M : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ range (M + 1), (-1 : ℤ) ^ j * (k.choose j : ℤ)) =
      (-1 : ℤ) ^ M * ((k - 1).choose M : ℤ) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hpas : (k' + 1).choose (M + 1) = k'.choose M + k'.choose (M + 1) :=
      Nat.choose_succ_succ k' M
    push_cast [hpas]
    ring

/-- Sum of `(-1)^D.card` over subsets of `A` of cardinality at most `M`. -/
lemma sum_powerset_le_card_neg_one (A : Finset ℕ) (M : ℕ) (hA : A.Nonempty) :
    (∑ D ∈ A.powerset.filter (fun D => D.card ≤ M), (-1 : ℤ) ^ D.card) =
      (-1 : ℤ) ^ M * ((A.card - 1).choose M : ℤ) := by
  have hpart : A.powerset.filter (fun D => D.card ≤ M) =
      (range (M + 1)).biUnion (fun j => A.powersetCard j) := by
    ext D
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hDA, hcard⟩
      exact ⟨D.card, by omega, hDA, rfl⟩
    · rintro ⟨j, hj, hDA, hcard⟩
      exact ⟨hDA, by omega⟩
  rw [hpart, sum_biUnion]
  · calc
      ∑ j ∈ range (M + 1), ∑ D ∈ A.powersetCard j, (-1 : ℤ) ^ D.card
          = ∑ j ∈ range (M + 1), ∑ _D ∈ A.powersetCard j, (-1 : ℤ) ^ j := by
            refine sum_congr rfl fun j _ => sum_congr rfl fun D hD => ?_
            rw [(mem_powersetCard.mp hD).2]
      _ = ∑ j ∈ range (M + 1), (-1 : ℤ) ^ j * (A.card.choose j : ℤ) := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
      _ = (-1 : ℤ) ^ M * ((A.card - 1).choose M : ℤ) :=
            alt_sum_choose A.card M (Finset.card_pos.mpr hA)
  · intro i _ j _ hij
    change Disjoint (A.powersetCard i) (A.powersetCard j)
    rw [Finset.disjoint_left]
    intro D hDi hDj
    exact hij ((mem_powersetCard.mp hDi).2.symm.trans (mem_powersetCard.mp hDj).2)

/-- Prefix union of blocks `0, 1, ..., r`. -/
def prefixSet (I : ℕ → Finset ℕ) (r : ℕ) : Finset ℕ :=
  (range (r + 1)).biUnion I

/-- Prefix union of the first `R` blocks `0, ..., R - 1`. -/
def totalSet (I : ℕ → Finset ℕ) (R : ℕ) : Finset ℕ :=
  (range R).biUnion I

lemma totalSet_succ (I : ℕ → Finset ℕ) (R : ℕ) :
    totalSet I (R + 1) = totalSet I R ∪ I R := by
  simp [totalSet, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

lemma prefixSet_eq_totalSet_succ (I : ℕ → Finset ℕ) (r : ℕ) :
    prefixSet I r = totalSet I (r + 1) := rfl

lemma subset_prefixSet_of_lt {I : ℕ → Finset ℕ} {r R : ℕ} (hr : r < R) :
    prefixSet I r ⊆ totalSet I R := by
  intro x hx
  simp only [prefixSet, totalSet, mem_biUnion, mem_range] at hx ⊢
  rcases hx with ⟨j, hj, hxj⟩
  exact ⟨j, by omega, hxj⟩

/-- Brun validity predicate on subsets `D`: for every block index `r < R`,
the number of elements of `D` in the first `r + 1` blocks is at most `m r`. -/
def brunValid (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ) (D : Finset ℕ) : Prop :=
  ∀ r < R, (D ∩ prefixSet I r).card ≤ m r

instance (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ) : DecidablePred (brunValid I m R) := by
  intro D
  unfold brunValid
  infer_instance

/-- The Brun alternating sum over valid subsets of `N`. -/
def brunSum (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ) (N : Finset ℕ) : ℤ :=
  ∑ D ∈ N.powerset.filter (brunValid I m R), (-1 : ℤ) ^ D.card

lemma brunSum_empty (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ) :
    brunSum I m R ∅ = 1 := by
  unfold brunSum
  have hfilt : (∅ : Finset ℕ).powerset.filter (brunValid I m R) = {∅} := by
    ext D
    simp only [mem_filter, mem_powerset, subset_empty, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, fun r _ => ?_⟩
      simp
  rw [hfilt, sum_singleton]
  simp

lemma brunSum_zero (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (N : Finset ℕ) (hN : N ⊆ totalSet I 0) :
    brunSum I m 0 N = 1 := by
  have hNe : N = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have := hN hx
    simp [totalSet] at this
  subst hNe
  exact brunSum_empty I m 0

/-- Key inductive step for `brunSum` when the last block `I R` intersects `N`. -/
lemma brunSum_succ_split (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hmono : ∀ i j, i ≤ j → m i ≤ m j)
    (N : Finset ℕ) (hN : N ⊆ totalSet I (R + 1)) :
    let N1 := N ∩ totalSet I R
    let N2 := N ∩ I R
    (N2 = ∅ → brunSum I m (R + 1) N = brunSum I m R N1) ∧
    (N2.Nonempty →
      brunSum I m (R + 1) N =
        (-1 : ℤ) ^ (m R) *
          ∑ D1 ∈ N1.powerset.filter (brunValid I m R),
            ((N2.card - 1).choose (m R - D1.card) : ℤ)) := by
  intro N1 N2
  have hdisj12 : Disjoint (totalSet I R) (I R) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [totalSet, mem_biUnion, mem_range] at hx1
    rcases hx1 with ⟨i, hi, hxi⟩
    exact Finset.disjoint_left.mp (hdisj i R (by omega)) hxi hx2
  have hNdisj : Disjoint N1 N2 := hdisj12.mono inter_subset_right inter_subset_right
  have hNunion : N = N1 ∪ N2 := by
    ext x
    simp only [N1, N2, mem_union, mem_inter]
    constructor
    · intro hx
      have htot := hN hx
      rw [totalSet_succ, mem_union] at htot
      rcases htot with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hD1_le_mR : ∀ D1 ∈ N1.powerset.filter (brunValid I m R), D1.card ≤ m R := by
    intro D1 hD1
    have hD1sub : D1 ⊆ N1 := mem_powerset.mp (mem_filter.mp hD1).1
    have hD1val : brunValid I m R D1 := (mem_filter.mp hD1).2
    cases R with
    | zero =>
      have h1 : N1 = ∅ := by
        ext x; simp [N1, totalSet]
      rw [h1] at hD1sub
      rw [subset_empty.mp hD1sub]
      simp
    | succ R' =>
      have hsubtot : D1 ⊆ prefixSet I R' := hD1sub.trans inter_subset_right
      have hcap : D1 ∩ prefixSet I R' = D1 := inter_eq_left.mpr hsubtot
      have hle1 : D1.card ≤ m R' := by
        simpa [hcap] using hD1val R' (Nat.lt_succ_self R')
      exact hle1.trans (hmono R' (R' + 1) (Nat.le_succ R'))
  -- Bijection between valid subsets `D ⊆ N` and pairs `(D1, D2)` with `D1 ⊆ N1` valid and `D2 ⊆ N2`, `D2.card ≤ m R - D1.card`
  let S1 := N1.powerset.filter (brunValid I m R)
  let S2 (D1 : Finset ℕ) := N2.powerset.filter (fun D2 => D2.card ≤ m R - D1.card)
  have hsum_eq : brunSum I m (R + 1) N =
      ∑ D1 ∈ S1, ∑ D2 ∈ S2 D1, (-1 : ℤ) ^ (D1.card + D2.card) := by
    unfold brunSum
    rw [Finset.sum_sigma' S1 S2 (fun D1 D2 => (-1 : ℤ) ^ (D1.card + D2.card))]
    refine Finset.sum_bij (fun D _ => ⟨D ∩ totalSet I R, D ∩ I R⟩) ?_ ?_ ?_ ?_
    · intro D hD
      obtain ⟨hDN, hDval⟩ := mem_filter.mp hD
      have hDN' : D ⊆ N := mem_powerset.mp hDN
      have hD1sub : D ∩ totalSet I R ⊆ N1 := inter_subset_inter_right hDN'
      have hD2sub : D ∩ I R ⊆ N2 := inter_subset_inter_right hDN'
      have hD1val : brunValid I m R (D ∩ totalSet I R) := by
        intro r hr
        have hrsub : prefixSet I r ⊆ totalSet I R := subset_prefixSet_of_lt hr
        have hcap : (D ∩ totalSet I R) ∩ prefixSet I r = D ∩ prefixSet I r := by
          ext x
          simp only [mem_inter]
          exact ⟨fun ⟨⟨hxD, _⟩, hxr⟩ => ⟨hxD, hxr⟩, fun ⟨hxD, hxr⟩ => ⟨⟨hxD, hrsub hxr⟩, hxr⟩⟩
        rw [hcap]
        exact hDval r (Nat.lt_succ_of_lt hr)
      have hDunion : D = (D ∩ totalSet I R) ∪ (D ∩ I R) := by
        ext x
        simp only [mem_union, mem_inter]
        constructor
        · intro hx
          have htot := hN (hDN' hx)
          rw [totalSet_succ, mem_union] at htot
          exact htot.elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h2 => Or.inr ⟨hx, h2⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hDcard : D.card = (D ∩ totalSet I R).card + (D ∩ I R).card := by
        conv_lhs => rw [hDunion]
        exact Finset.card_union_of_disjoint (hdisj12.mono inter_subset_right inter_subset_right)
      have hDle : D.card ≤ m R := by
        have hcap : D ∩ prefixSet I R = D := inter_eq_left.mpr (hDN'.trans hN)
        simpa [hcap] using hDval R (Nat.lt_succ_self R)
      rw [Finset.mem_sigma]
      dsimp only
      exact ⟨mem_filter.mpr ⟨mem_powerset.mpr hD1sub, hD1val⟩,
             mem_filter.mpr ⟨mem_powerset.mpr hD2sub, by omega⟩⟩
    · intro D1 hD1 D2 hD2 heq
      have h1 : D1 ∩ totalSet I R = D2 ∩ totalSet I R := congrArg Sigma.fst heq
      have h2 : D1 ∩ I R = D2 ∩ I R := by simpa using congrArg Sigma.snd heq
      have hDN1 : D1 ⊆ totalSet I (R + 1) := (mem_powerset.mp (mem_filter.mp hD1).1).trans hN
      have hDN2 : D2 ⊆ totalSet I (R + 1) := (mem_powerset.mp (mem_filter.mp hD2).1).trans hN
      ext x
      constructor
      · intro hx
        have htot := hDN1 hx
        rw [totalSet_succ, mem_union] at htot
        rcases htot with ht1 | ht2
        · have : x ∈ D1 ∩ totalSet I R := mem_inter.mpr ⟨hx, ht1⟩
          rw [h1] at this; exact (mem_inter.mp this).1
        · have : x ∈ D1 ∩ I R := mem_inter.mpr ⟨hx, ht2⟩
          rw [h2] at this; exact (mem_inter.mp this).1
      · intro hx
        have htot := hDN2 hx
        rw [totalSet_succ, mem_union] at htot
        rcases htot with ht1 | ht2
        · have : x ∈ D2 ∩ totalSet I R := mem_inter.mpr ⟨hx, ht1⟩
          rw [← h1] at this; exact (mem_inter.mp this).1
        · have : x ∈ D2 ∩ I R := mem_inter.mpr ⟨hx, ht2⟩
          rw [← h2] at this; exact (mem_inter.mp this).1
    · rintro ⟨D1, D2⟩ hmem
      rw [Finset.mem_sigma] at hmem
      obtain ⟨hD1m, hD2m⟩ := hmem
      have hD1sub : D1 ⊆ N1 := mem_powerset.mp (mem_filter.mp hD1m).1
      have hD1val : brunValid I m R D1 := (mem_filter.mp hD1m).2
      have hD2sub : D2 ⊆ N2 := mem_powerset.mp (mem_filter.mp hD2m).1
      have hD2card : D2.card ≤ m R - D1.card := (mem_filter.mp hD2m).2
      have hD1le : D1.card ≤ m R := hD1_le_mR D1 hD1m
      have hD12disj : Disjoint D1 D2 := hNdisj.mono hD1sub hD2sub
      refine ⟨D1 ∪ D2, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
        · rw [hNunion]; exact union_subset_union hD1sub hD2sub
        · intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrlt | rfl
          · have hD2disj : Disjoint D2 (prefixSet I r) :=
              (hdisj12.symm.mono (hD2sub.trans inter_subset_right) (subset_prefixSet_of_lt hrlt))
            have hcap : (D1 ∪ D2) ∩ prefixSet I r = D1 ∩ prefixSet I r := by
              ext x
              simp only [mem_inter, mem_union]
              constructor
              · rintro ⟨hx1 | hx2, hxr⟩
                · exact ⟨hx1, hxr⟩
                · exact absurd hxr (Finset.disjoint_left.mp hD2disj hx2)
              · rintro ⟨hx1, hxr⟩
                exact ⟨Or.inl hx1, hxr⟩
            rw [hcap]
            exact hD1val r hrlt
          · have hcap : (D1 ∪ D2) ∩ prefixSet I r = D1 ∪ D2 := by
              refine inter_eq_left.mpr ?_
              have : D1 ∪ D2 ⊆ N1 ∪ N2 := union_subset_union hD1sub hD2sub
              rw [← hNunion] at this
              exact this.trans hN
            rw [hcap, card_union_of_disjoint hD12disj]
            omega
      · have hfst : (D1 ∪ D2) ∩ totalSet I R = D1 := by
          ext x
          simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxt⟩
            · exact hx1
            · exact absurd (hD2sub hx2 |> mem_inter.mp |>.2) (Finset.disjoint_left.mp hdisj12 hxt)
          · intro hx1
            exact ⟨Or.inl hx1, (mem_inter.mp (hD1sub hx1)).2⟩
        have hsnd : (D1 ∪ D2) ∩ I R = D2 := by
          ext x
          simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxt⟩
            · exact absurd hxt (Finset.disjoint_left.mp hdisj12 (mem_inter.mp (hD1sub hx1)).2)
            · exact hx2
          · intro hx2
            exact ⟨Or.inr hx2, (mem_inter.mp (hD2sub hx2)).2⟩
        exact Sigma.ext hfst (heq_of_eq hsnd)
    · intro D hD
      have hDN' : D ⊆ N := mem_powerset.mp (mem_filter.mp hD).1
      have hDunion : D = (D ∩ totalSet I R) ∪ (D ∩ I R) := by
        ext x
        simp only [mem_union, mem_inter]
        constructor
        · intro hx
          have htot := hN (hDN' hx)
          rw [totalSet_succ, mem_union] at htot
          exact htot.elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h2 => Or.inr ⟨hx, h2⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hcard : D.card = (D ∩ totalSet I R).card + (D ∩ I R).card := by
        conv_lhs => rw [hDunion]
        exact card_union_of_disjoint (hdisj12.mono inter_subset_right inter_subset_right)
      rw [hcard]
  constructor
  · intro hN2empty
    rw [hsum_eq]
    unfold brunSum
    refine sum_congr rfl fun D1 hD1 => ?_
    have hS2 : S2 D1 = {∅} := by
      ext D2
      simp only [S2, hN2empty, mem_filter, mem_powerset, subset_empty, mem_singleton]
      exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, Nat.zero_le _⟩⟩
    rw [hS2, sum_singleton]
    simp
  · intro hN2ne
    rw [hsum_eq, Finset.mul_sum]
    refine sum_congr rfl fun D1 hD1 => ?_
    have hD1le : D1.card ≤ m R := hD1_le_mR D1 hD1
    have hpow : ∀ D2 : Finset ℕ, (-1 : ℤ) ^ (D1.card + D2.card) =
        (-1 : ℤ) ^ D1.card * (-1 : ℤ) ^ D2.card := fun D2 => pow_add (-1 : ℤ) _ _
    simp_rw [hpow]
    rw [← Finset.mul_sum, sum_powerset_le_card_neg_one N2 (m R - D1.card) hN2ne]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hD1le]

/-- Sign property of `brunSum` for even bounds (upper sieve) and odd bounds (lower sieve). -/
lemma brunSum_sign (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hmono : ∀ i j, i ≤ j → m i ≤ m j)
    (N : Finset ℕ) (hN : N ⊆ totalSet I R) :
    ((∀ r < R, Even (m r)) → (if N = ∅ then (1 : ℤ) else 0) ≤ brunSum I m R N) ∧
    ((∀ r < R, Odd (m r)) → brunSum I m R N ≤ (if N = ∅ then (1 : ℤ) else 0)) := by
  induction R generalizing N with
  | zero =>
    have hNe : N = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx; have := hN hx; simp [totalSet] at this
    subst hNe
    simp [brunSum_empty]
  | succ R ih =>
    by_cases hNe : N = ∅
    · subst hNe
      simp [brunSum_empty]
    · simp only [hNe, ↓reduceIte]
      have hsp := brunSum_succ_split I m R hdisj hmono N hN
      dsimp only at hsp
      by_cases hN2 : (N ∩ I R) = ∅
      · rw [hsp.1 hN2]
        have hN1eq : N ∩ totalSet I R = N := by
          ext x
          simp only [mem_inter]
          constructor
          · exact fun h => h.1
          · intro hx
            have htot := hN hx
            rw [totalSet_succ, mem_union] at htot
            rcases htot with h1 | h2
            · exact ⟨hx, h1⟩
            · exfalso
              have : x ∈ N ∩ I R := mem_inter.mpr ⟨hx, h2⟩
              rw [hN2] at this
              exact notMem_empty x this
        have hih := ih (N ∩ totalSet I R) inter_subset_right
        rw [hN1eq] at hih ⊢
        simp only [hNe, ↓reduceIte] at hih
        exact ⟨fun he => hih.1 (fun r hr => he r (Nat.lt_succ_of_lt hr)),
               fun ho => hih.2 (fun r hr => ho r (Nat.lt_succ_of_lt hr))⟩
      · have hN2ne : (N ∩ I R).Nonempty := Finset.nonempty_iff_ne_empty.mpr hN2
        rw [hsp.2 hN2ne]
        have hsum_nn : 0 ≤ ∑ D1 ∈ (N ∩ totalSet I R).powerset.filter (brunValid I m R),
            (((N ∩ I R).card - 1).choose (m R - D1.card) : ℤ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        constructor
        · intro he
          have hpow : (-1 : ℤ) ^ m R = 1 := Even.neg_one_pow (he R (Nat.lt_succ_self R))
          rw [hpow, one_mul]
          exact hsum_nn
        · intro ho
          have hpow : (-1 : ℤ) ^ m R = -1 := Odd.neg_one_pow (ho R (Nat.lt_succ_self R))
          rw [hpow, neg_one_mul]
          linarith

/-- Magnitude bound for `brunSum` when the last block `I R` intersects `N`. -/
lemma abs_brunSum_le_choose (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hmono : ∀ i j, i ≤ j → m i ≤ m j)
    (N : Finset ℕ) (hN : N ⊆ totalSet I (R + 1)) (hN2ne : (N ∩ I R).Nonempty) :
    |brunSum I m (R + 1) N| ≤ (N.card.choose (m R + 1) : ℤ) := by
  have hsp := (brunSum_succ_split I m R hdisj hmono N hN).2 hN2ne
  rw [hsp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set N1 := N ∩ totalSet I R
  set N2 := N ∩ I R
  have hdisj12 : Disjoint (totalSet I R) (I R) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [totalSet, mem_biUnion, mem_range] at hx1
    rcases hx1 with ⟨i, hi, hxi⟩
    exact Finset.disjoint_left.mp (hdisj i R (by omega)) hxi hx2
  have hNdisj : Disjoint N1 N2 := hdisj12.mono inter_subset_right inter_subset_right
  have hNunion : N = N1 ∪ N2 := by
    ext x
    simp only [N1, N2, mem_union, mem_inter]
    constructor
    · intro hx
      have htot := hN hx
      rw [totalSet_succ, mem_union] at htot
      exact htot.elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h2 => Or.inr ⟨hx, h2⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hD1_le_mR : ∀ D1 ∈ N1.powerset.filter (brunValid I m R), D1.card ≤ m R := by
    intro D1 hD1
    have hD1sub : D1 ⊆ N1 := mem_powerset.mp (mem_filter.mp hD1).1
    have hD1val : brunValid I m R D1 := (mem_filter.mp hD1).2
    cases R with
    | zero =>
      have h1 : N1 = ∅ := by ext x; simp [N1, totalSet]
      rw [h1] at hD1sub
      rw [subset_empty.mp hD1sub]
      simp
    | succ R' =>
      have hcap : D1 ∩ prefixSet I R' = D1 := inter_eq_left.mpr (hD1sub.trans inter_subset_right)
      have hle1 : D1.card ≤ m R' := by simpa [hcap] using hD1val R' (Nat.lt_succ_self R')
      exact hle1.trans (hmono R' (R' + 1) (Nat.le_succ R'))
  have hsum_nn : 0 ≤ ∑ D1 ∈ N1.powerset.filter (brunValid I m R),
      ((N2.card - 1).choose (m R - D1.card) : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [abs_of_nonneg hsum_nn]
  -- Cast back to ℕ to use Finset card injection into N.powersetCard (m R + 1)
  norm_cast
  have hstep1 : ∑ D1 ∈ N1.powerset.filter (brunValid I m R), (N2.card - 1).choose (m R - D1.card) ≤
      ∑ D1 ∈ N1.powerset.filter (fun D1 => D1.card ≤ m R), N2.card.choose (m R + 1 - D1.card) := by
    have hsub : N1.powerset.filter (brunValid I m R) ⊆ N1.powerset.filter (fun D1 => D1.card ≤ m R) :=
      fun D1 hD1 => mem_filter.mpr ⟨(mem_filter.mp hD1).1, hD1_le_mR D1 hD1⟩
    calc
      ∑ D1 ∈ N1.powerset.filter (brunValid I m R), (N2.card - 1).choose (m R - D1.card)
          ≤ ∑ D1 ∈ N1.powerset.filter (fun D1 => D1.card ≤ m R), (N2.card - 1).choose (m R - D1.card) :=
            Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ D1 ∈ N1.powerset.filter (fun D1 => D1.card ≤ m R), N2.card.choose (m R + 1 - D1.card) := by
            refine Finset.sum_le_sum fun D1 hD1 => ?_
            have hle : D1.card ≤ m R := (mem_filter.mp hD1).2
            obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hN2ne).ne'
            rw [hk', Nat.succ_eq_add_one, Nat.add_sub_cancel, show m R + 1 - D1.card = (m R - D1.card) + 1 by omega]
            rw [Nat.choose_succ_succ]
            exact Nat.le_add_right _ _
  refine hstep1.trans ?_
  -- Interpret RHS as card of sigma finset injecting into N.powersetCard (m R + 1)
  have hrhs_eq : ∑ D1 ∈ N1.powerset.filter (fun D1 => D1.card ≤ m R), N2.card.choose (m R + 1 - D1.card) =
      ((N1.powerset.filter (fun D1 => D1.card ≤ m R)).sigma
        (fun D1 => N2.powersetCard (m R + 1 - D1.card))).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun D1 _ => (Finset.card_powersetCard _ _).symm
  rw [hrhs_eq, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun p => p.1 ∪ p.2) ?_ ?_
  · rintro ⟨D1, D2⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, mem_filter, mem_powerset, mem_powersetCard] at hp ⊢
    obtain ⟨⟨hD1, hD1le⟩, ⟨hD2, hD2card⟩⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hNunion]; exact union_subset_union hD1 hD2
    · rw [card_union_of_disjoint (hNdisj.mono hD1 hD2)]
      omega
  · rintro ⟨D1, D2⟩ hp ⟨E1, E2⟩ hq heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_sigma, mem_filter, mem_powerset, mem_powersetCard] at hp hq
    have hD1 : D1 ⊆ N1 := hp.1.1
    have hD2 : D2 ⊆ N2 := hp.2.1
    have hE1 : E1 ⊆ N1 := hq.1.1
    have hE2 : E2 ⊆ N2 := hq.2.1
    have h1 : D1 = E1 := by
      ext x
      constructor
      · intro hx
        have : x ∈ E1 ∪ E2 := heq ▸ mem_union_left D2 hx
        rcases mem_union.mp this with h | h
        · exact h
        · exact absurd (hE2 h) (Finset.disjoint_left.mp hNdisj (hD1 hx))
      · intro hx
        have : x ∈ D1 ∪ D2 := heq.symm ▸ mem_union_left E2 hx
        rcases mem_union.mp this with h | h
        · exact h
        · exact absurd (hD2 h) (Finset.disjoint_left.mp hNdisj (hE1 hx))
    have h2 : D2 = E2 := by
      ext x
      constructor
      · intro hx
        have : x ∈ E1 ∪ E2 := heq ▸ mem_union_right D1 hx
        rcases mem_union.mp this with h | h
        · exact absurd (hD2 hx) (Finset.disjoint_left.mp hNdisj (hE1 h))
        · exact h
      · intro hx
        have : x ∈ D1 ∪ D2 := heq.symm ▸ mem_union_right E1 hx
        rcases mem_union.mp this with h | h
        · exact absurd (hE2 hx) (Finset.disjoint_left.mp hNdisj (hD1 h))
        · exact h
    subst h1; subst h2; rfl

/-! ### Finite product probability distribution on `P.powerset` -/

/-- Independent Bernoulli product weight on subsets `N ⊆ P`. -/
def bernProb (P : Finset ℕ) (g : ℕ → ℝ) (N : Finset ℕ) : ℝ :=
  (∏ p ∈ N, g p) * (∏ p ∈ P \ N, (1 - g p))

lemma bernProb_nonneg {P : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    {N : Finset ℕ} (hN : N ⊆ P) :
    0 ≤ bernProb P g N := by
  unfold bernProb
  refine mul_nonneg (Finset.prod_nonneg fun p hp => (hg p (hN hp)).1)
    (Finset.prod_nonneg fun p hp => ?_)
  linarith [(hg p (Finset.sdiff_subset hp)).2]

lemma sum_bernProb (P : Finset ℕ) (g : ℕ → ℝ) :
    ∑ N ∈ P.powerset, bernProb P g N = 1 := by
  unfold bernProb
  have h := Finset.prod_add (fun p => g p) (fun p => 1 - g p) P
  have h1 : ∏ p ∈ P, (g p + (1 - g p)) = 1 := by
    refine Finset.prod_eq_one fun p _ => by ring
  rw [h1] at h
  exact h.symm

lemma sum_bernProb_supset {P D : Finset ℕ} (hDP : D ⊆ P) (g : ℕ → ℝ) :
    ∑ N ∈ P.powerset.filter (fun N => D ⊆ N), bernProb P g N = ∏ p ∈ D, g p := by
  have hbij : ∑ N ∈ P.powerset.filter (fun N => D ⊆ N), bernProb P g N =
      ∑ M ∈ (P \ D).powerset, (∏ p ∈ D, g p) * bernProb (P \ D) g M := by
    refine Finset.sum_bij (fun N _ => N \ D) ?_ ?_ ?_ ?_
    · intro N hN
      rw [mem_powerset]
      exact Finset.sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hN).1) subset_rfl
    · intro N1 hN1 N2 hN2 heq
      have h1 : D ⊆ N1 := (mem_filter.mp hN1).2
      have h2 : D ⊆ N2 := (mem_filter.mp hN2).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro M hM
      have hMsub : M ⊆ P \ D := mem_powerset.mp hM
      refine ⟨D ∪ M, mem_filter.mpr ⟨mem_powerset.mpr (union_subset hDP (hMsub.trans sdiff_subset)),
        subset_union_left⟩, ?_⟩
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxD | hxM, hnxD⟩
        · exact absurd hxD hnxD
        · exact hxM
      · intro hxM
        exact ⟨Or.inr hxM, (mem_sdiff.mp (hMsub hxM)).2⟩
    · intro N hN
      have hNP : N ⊆ P := mem_powerset.mp (mem_filter.mp hN).1
      have hDN : D ⊆ N := (mem_filter.mp hN).2
      unfold bernProb
      have hprod1 : ∏ p ∈ N, g p = (∏ p ∈ D, g p) * ∏ p ∈ N \ D, g p := by
        rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hDN]
      have hsdiff : (P \ D) \ (N \ D) = P \ N := by
        ext x
        simp only [mem_sdiff]
        tauto
      rw [hprod1, hsdiff]
      ring
  rw [hbij, ← Finset.mul_sum, sum_bernProb, mul_one]

/-- Exact probabilistic representation of the Brun main-term sum. -/
lemma brun_main_term_eq_expectation (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ) (g : ℕ → ℝ) :
    ∑ D ∈ (totalSet I R).powerset.filter (brunValid I m R), (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p) =
      ∑ N ∈ (totalSet I R).powerset, bernProb (totalSet I R) g N * (brunSum I m R N : ℝ) := by
  set P := totalSet I R
  have h1 : ∀ D ∈ P.powerset.filter (brunValid I m R),
      (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p) =
        ∑ N ∈ P.powerset, if D ⊆ N then bernProb P g N * (-1 : ℝ) ^ D.card else 0 := by
    intro D hD
    have hDP : D ⊆ P := mem_powerset.mp (mem_filter.mp hD).1
    rw [← Finset.sum_filter, ← Finset.sum_mul, sum_bernProb_supset hDP g, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun N _ => ?_
  have hfilt : ∑ D ∈ P.powerset.filter (brunValid I m R),
      (if D ⊆ N then bernProb P g N * (-1 : ℝ) ^ D.card else 0) =
      bernProb P g N * ∑ D ∈ N.powerset.filter (brunValid I m R), (-1 : ℝ) ^ D.card := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext D
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨_, hval⟩, hDN⟩; exact ⟨hDN, hval⟩
    · rintro ⟨hDN, hval⟩
      exact ⟨⟨hDN.trans (mem_powerset.mp ‹N ∈ P.powerset›), hval⟩, hDN⟩
  rw [hfilt]
  unfold brunSum
  push_cast
  rfl

/-- Elementary symmetric polynomial upper bound:
`∑ D ∈ S.powersetCard t, ∏ p ∈ D, g p ≤ (∑ p ∈ S, g p)^t / t!`. -/
lemma sum_powersetCard_prod_le (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p) (t : ℕ) :
    (∑ D ∈ S.powersetCard t, ∏ p ∈ D, g p) ≤ (∑ p ∈ S, g p) ^ t / (t.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hfac_pos]
  clear hfac_pos
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hmul : (t + 1 : ℝ) * (∑ D ∈ S.powersetCard (t + 1), ∏ p ∈ D, g p) ≤
        (∑ p ∈ S, g p) * (∑ E ∈ S.powersetCard t, ∏ p ∈ E, g p) := by
      have hcount : ∀ D ∈ S.powersetCard (t + 1),
          ((t + 1 : ℕ) : ℝ) * (∏ p ∈ D, g p) =
            ∑ p ∈ D, g p * ∏ q ∈ D.erase p, g q := by
        intro D hD
        have hDcard : D.card = t + 1 := (mem_powersetCard.mp hD).2
        calc
          ((t + 1 : ℕ) : ℝ) * (∏ p ∈ D, g p)
              = (D.card : ℝ) * (∏ p ∈ D, g p) := by rw [hDcard]
          _ = ∑ _p ∈ D, (∏ q ∈ D, g q) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ p ∈ D, g p * ∏ q ∈ D.erase p, g q := by
                refine Finset.sum_congr rfl fun p hp => (Finset.mul_prod_erase D g hp).symm
      calc
        (t + 1 : ℝ) * (∑ D ∈ S.powersetCard (t + 1), ∏ p ∈ D, g p)
            = ∑ D ∈ S.powersetCard (t + 1), ((t + 1 : ℕ) : ℝ) * (∏ p ∈ D, g p) := by
              rw [Finset.mul_sum]; push_cast; rfl
        _ = ∑ D ∈ S.powersetCard (t + 1), ∑ p ∈ D, g p * ∏ q ∈ D.erase p, g q :=
              Finset.sum_congr rfl hcount
        _ = ∑ p ∈ S, ∑ E ∈ (S.erase p).powersetCard t, g p * ∏ q ∈ E, g q := by
              rw [Finset.sum_sigma' (S.powersetCard (t + 1)) (fun D => D) (fun D p => g p * ∏ q ∈ D.erase p, g q)]
              rw [Finset.sum_sigma' S (fun p => (S.erase p).powersetCard t) (fun p E => g p * ∏ q ∈ E, g q)]
              refine Finset.sum_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
              · rintro ⟨D, p⟩ hx
                simp only [Finset.mem_sigma, mem_powersetCard] at hx ⊢
                refine ⟨hx.1.1 hx.2, ?_, ?_⟩
                · exact Finset.erase_subset_erase p hx.1.1
                · rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega
              · rintro ⟨D1, p1⟩ h1 ⟨D2, p2⟩ h2 heq
                simp only [Finset.mem_sigma] at h1 h2
                have hp : p1 = p2 := congrArg Sigma.fst heq
                subst hp
                have hE : D1.erase p1 = D2.erase p1 := by simpa using congrArg Sigma.snd heq
                have hD : D1 = D2 := by
                  rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hE]
                subst hD; rfl
              · rintro ⟨p, E⟩ hx
                simp only [Finset.mem_sigma, mem_powersetCard] at hx
                have hpE : p ∉ E := fun h => (Finset.mem_erase.mp (hx.2.1 h)).1 rfl
                refine ⟨⟨insert p E, p⟩, ?_, ?_⟩
                · simp only [Finset.mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
                  exact ⟨Finset.insert_subset_iff.mpr ⟨hx.1, hx.2.1.trans (Finset.erase_subset _ _)⟩,
                         by rw [Finset.card_insert_of_notMem hpE, hx.2.2]⟩
                · simp [Finset.erase_insert hpE]
              · intro _ _; rfl
        _ ≤ ∑ p ∈ S, ∑ E ∈ S.powersetCard t, g p * ∏ q ∈ E, g q := by
              refine Finset.sum_le_sum fun p hp => ?_
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.powersetCard_mono (Finset.erase_subset p S)) fun E hE _ => ?_
              exact mul_nonneg (hg p hp) (Finset.prod_nonneg fun q hq =>
                hg q ((mem_powersetCard.mp hE).1 hq))
        _ = (∑ p ∈ S, g p) * (∑ E ∈ S.powersetCard t, ∏ q ∈ E, g q) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
    have hS_nn : 0 ≤ ∑ p ∈ S, g p := Finset.sum_nonneg hg
    have hfac : ((t + 1).factorial : ℝ) = ((t + 1 : ℝ)) * (t.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ']
    calc
      (∑ D ∈ S.powersetCard (t + 1), ∏ p ∈ D, g p) * ((t + 1 : ℝ) * (t.factorial : ℝ))
          = ((t + 1 : ℝ) * ∑ D ∈ S.powersetCard (t + 1), ∏ p ∈ D, g p) * (t.factorial : ℝ) := by ring
      _ ≤ ((∑ p ∈ S, g p) * ∑ E ∈ S.powersetCard t, ∏ q ∈ E, g q) * (t.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (∑ p ∈ S, g p) * ((∑ E ∈ S.powersetCard t, ∏ q ∈ E, g q) * (t.factorial : ℝ)) := by ring
      _ ≤ (∑ p ∈ S, g p) * (∑ p ∈ S, g p) ^ t := mul_le_mul_of_nonneg_left ih hS_nn

/-- Fundamental error bound for Brun's geometric-block main term. -/
theorem brun_main_term_error (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ) (g : ℕ → ℝ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hmono : ∀ i j, i ≤ j → m i ≤ m j)
    (hg : ∀ p ∈ totalSet I R, 0 ≤ g p ∧ g p < 1) :
    let P := totalSet I R
    let V := ∏ p ∈ P, (1 - g p)
    |(∑ D ∈ P.powerset.filter (brunValid I m R), (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p)) - V| ≤
      V * ∑ r ∈ range R,
        ((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
          (∏ p ∈ prefixSet I r, (1 - g p)⁻¹) := by
  intro P V
  rw [brun_main_term_eq_expectation]
  have hV_eq : bernProb P g ∅ * (brunSum I m R ∅ : ℝ) = V := by
    rw [brunSum_empty]
    simp [bernProb, V]
  have hsplit : (∑ N ∈ P.powerset, bernProb P g N * (brunSum I m R N : ℝ)) - V =
      ∑ N ∈ P.powerset.erase ∅, bernProb P g N * (brunSum I m R N : ℝ) := by
    have hmem : ∅ ∈ P.powerset := mem_powerset.mpr (empty_subset P)
    rw [← Finset.add_sum_erase _ _ hmem, hV_eq]
    ring
  rw [hsplit]
  -- Bound absolute value by summing over the largest block r < R that meets N
  have hhg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => ⟨(hg p hp).1, (hg p hp).2.le⟩
  have htri : |∑ N ∈ P.powerset.erase ∅, bernProb P g N * (brunSum I m R N : ℝ)| ≤
      ∑ N ∈ P.powerset.erase ∅, bernProb P g N * |(brunSum I m R N : ℝ)| := by
    calc
      |∑ N ∈ P.powerset.erase ∅, bernProb P g N * (brunSum I m R N : ℝ)|
          ≤ ∑ N ∈ P.powerset.erase ∅, |bernProb P g N * (brunSum I m R N : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ N ∈ P.powerset.erase ∅, bernProb P g N * |(brunSum I m R N : ℝ)| := by
            refine Finset.sum_congr rfl fun N hN => ?_
            rw [abs_mul, abs_of_nonneg (bernProb_nonneg hhg (mem_powerset.mp (mem_of_mem_erase hN)))]
  -- Partition nonempty N ⊆ P by max block index r < R where (N ∩ I r).Nonempty
  let layer (r : ℕ) : Finset (Finset ℕ) :=
    (P.powerset.erase ∅).filter (fun N => N ⊆ prefixSet I r ∧ (N ∩ I r).Nonempty)
  have hcover : P.powerset.erase ∅ ⊆ (range R).biUnion layer := by
    intro N hN
    have hNne : N.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hN).1
    have hNP : N ⊆ P := mem_powerset.mp (mem_of_mem_erase hN)
    let idxs := (range R).filter (fun r => (N ∩ I r).Nonempty)
    have hidxne : idxs.Nonempty := by
      obtain ⟨x, hxN⟩ := hNne
      have hxP := hNP hxN
      simp only [P, totalSet, mem_biUnion, mem_range] at hxP
      rcases hxP with ⟨r, hr, hxr⟩
      exact ⟨r, mem_filter.mpr ⟨mem_range.mpr hr, ⟨x, mem_inter.mpr ⟨hxN, hxr⟩⟩⟩⟩
    let rmax := idxs.max' hidxne
    have hrmax_mem : rmax ∈ idxs := Finset.max'_mem idxs hidxne
    have hrmax_lt : rmax < R := mem_range.mp (mem_filter.mp hrmax_mem).1
    have hrmax_ne : (N ∩ I rmax).Nonempty := (mem_filter.mp hrmax_mem).2
    refine mem_biUnion.mpr ⟨rmax, mem_range.mpr hrmax_lt, mem_filter.mpr ⟨hN, ?_, hrmax_ne⟩⟩
    intro x hxN
    have hxP := hNP hxN
    simp only [P, totalSet, mem_biUnion, mem_range] at hxP
    rcases hxP with ⟨j, hj, hxj⟩
    have hj_mem : j ∈ idxs := mem_filter.mpr ⟨mem_range.mpr hj, ⟨x, mem_inter.mpr ⟨hxN, hxj⟩⟩⟩
    have hj_le : j ≤ rmax := Finset.le_max' idxs j hj_mem
    simp only [prefixSet, mem_biUnion, mem_range]
    exact ⟨j, by omega, hxj⟩
  have hlayer_bound : ∀ r ∈ range R,
      ∑ N ∈ layer r, bernProb P g N * |(brunSum I m R N : ℝ)| ≤
        V * (((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
          (∏ p ∈ prefixSet I r, (1 - g p)⁻¹)) := by
    intro r hr
    have hrlt : r < R := mem_range.mp hr
    have hPr_sub : prefixSet I r ⊆ P := subset_prefixSet_of_lt hrlt
    have hV_split : ∏ p ∈ P \ prefixSet I r, (1 - g p) =
        V * ∏ p ∈ prefixSet I r, (1 - g p)⁻¹ := by
      have hne : ∏ p ∈ prefixSet I r, (1 - g p) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        linarith [(hg p (hPr_sub hp)).2]
      have hVprod : V = (∏ p ∈ prefixSet I r, (1 - g p)) * (∏ p ∈ P \ prefixSet I r, (1 - g p)) := by
        dsimp only [V]
        rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hPr_sub]
      rw [Finset.prod_inv_distrib, hVprod]
      field_simp [hne]
    -- On N ∈ layer r, brunSum I m R N = brunSum I m (r + 1) N
    have hbrun_eq : ∀ N ∈ layer r, brunSum I m R N = brunSum I m (r + 1) N := by
      intro N hN
      have hNsub : N ⊆ prefixSet I r := (mem_filter.mp hN).2.1
      unfold brunSum
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext D
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hDN, hval⟩
        exact ⟨hDN, fun i hi => hval i (by omega)⟩
      · rintro ⟨hDN, hval⟩
        refine ⟨hDN, fun i hi => ?_⟩
        by_cases hir : i < r + 1
        · exact hval i hir
        · have hDsub : D ⊆ prefixSet I r := hDN.trans hNsub
          have hsub_i : prefixSet I r ⊆ prefixSet I i := by
            intro x hx
            simp only [prefixSet, mem_biUnion, mem_range] at hx ⊢
            rcases hx with ⟨j, hj, hxj⟩
            exact ⟨j, by omega, hxj⟩
          have hcap1 : D ∩ prefixSet I i = D := inter_eq_left.mpr (hDsub.trans hsub_i)
          have hcap2 : D ∩ prefixSet I r = D := inter_eq_left.mpr hDsub
          rw [hcap1]
          have hle : D.card ≤ m r := by simpa [hcap2] using hval r (Nat.lt_succ_self r)
          exact hle.trans (hmono r i (by omega))
    -- Factor bernProb P g N for N ⊆ prefixSet I r
    have hprob_factor : ∀ N ⊆ prefixSet I r,
        bernProb P g N = bernProb (prefixSet I r) g N * ∏ p ∈ P \ prefixSet I r, (1 - g p) := by
      intro N hN
      unfold bernProb
      have hsdiff : P \ N = (prefixSet I r \ N) ∪ (P \ prefixSet I r) := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxP, hnxN⟩
          by_cases hxr : x ∈ prefixSet I r
          · exact Or.inl ⟨hxr, hnxN⟩
          · exact Or.inr ⟨hxP, hxr⟩
        · rintro (⟨hxr, hnxN⟩ | ⟨hxP, hnxr⟩)
          · exact ⟨hPr_sub hxr, hnxN⟩
          · exact ⟨hxP, fun hxN => hnxr (hN hxN)⟩
      have hdj : Disjoint (prefixSet I r \ N) (P \ prefixSet I r) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
      rw [hsdiff, Finset.prod_union hdj]
      ring
    -- Expected value of N.card.choose (m r + 1) under bernProb (prefixSet I r) g
    have hexp_choose :
        ∑ N ∈ (prefixSet I r).powerset,
          bernProb (prefixSet I r) g N * (N.card.choose (m r + 1) : ℝ) =
        ∑ D ∈ (prefixSet I r).powersetCard (m r + 1), ∏ p ∈ D, g p := by
      have hterm : ∀ N ∈ (prefixSet I r).powerset,
          bernProb (prefixSet I r) g N * (N.card.choose (m r + 1) : ℝ) =
            ∑ D ∈ (prefixSet I r).powersetCard (m r + 1),
              if D ⊆ N then bernProb (prefixSet I r) g N else 0 := by
        intro N hN
        have hNP : N ⊆ prefixSet I r := mem_powerset.mp hN
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have hfeq : ((prefixSet I r).powersetCard (m r + 1)).filter (fun D => D ⊆ N) =
            N.powersetCard (m r + 1) := by
          ext D
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun ⟨⟨_, hcard⟩, hDN⟩ => ⟨hDN, hcard⟩, fun ⟨hDN, hcard⟩ => ⟨⟨hDN.trans hNP, hcard⟩, hDN⟩⟩
        rw [hfeq, Finset.card_powersetCard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [← Finset.sum_filter]
      exact sum_bernProb_supset (mem_powersetCard.mp hD).1 g
    have hVtail_nn : 0 ≤ ∏ p ∈ P \ prefixSet I r, (1 - g p) :=
      Finset.prod_nonneg fun p hp => by linarith [(hg p (sdiff_subset hp)).2]
    have hlayer_sub : layer r ⊆ (prefixSet I r).powerset := fun N hN =>
      mem_powerset.mpr (mem_filter.mp hN).2.1
    calc
      ∑ N ∈ layer r, bernProb P g N * |(brunSum I m R N : ℝ)|
          ≤ ∑ N ∈ layer r, bernProb P g N * (N.card.choose (m r + 1) : ℝ) := by
            refine Finset.sum_le_sum fun N hN => ?_
            have hNsub : N ⊆ prefixSet I r := (mem_filter.mp hN).2.1
            have hNne : (N ∩ I r).Nonempty := (mem_filter.mp hN).2.2
            have habsZ := abs_brunSum_le_choose I m r hdisj hmono N hNsub hNne
            have habsR : |(brunSum I m (r + 1) N : ℝ)| ≤ (N.card.choose (m r + 1) : ℝ) := by
              exact_mod_cast habsZ
            rw [hbrun_eq N hN]
            exact mul_le_mul_of_nonneg_left habsR
              (bernProb_nonneg hhg (hNsub.trans hPr_sub))
      _ ≤ ∑ N ∈ (prefixSet I r).powerset, bernProb P g N * (N.card.choose (m r + 1) : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hlayer_sub fun N hN _ => ?_
            exact mul_nonneg (bernProb_nonneg hhg ((mem_powerset.mp hN).trans hPr_sub))
              (Nat.cast_nonneg _)
      _ = (∑ N ∈ (prefixSet I r).powerset,
            bernProb (prefixSet I r) g N * (N.card.choose (m r + 1) : ℝ)) *
            (∏ p ∈ P \ prefixSet I r, (1 - g p)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun N hN => ?_
            rw [hprob_factor N (mem_powerset.mp hN)]; ring
      _ = (∑ D ∈ (prefixSet I r).powersetCard (m r + 1), ∏ p ∈ D, g p) *
            (∏ p ∈ P \ prefixSet I r, (1 - g p)) := by rw [hexp_choose]
      _ ≤ ((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
            (∏ p ∈ P \ prefixSet I r, (1 - g p)) := by
            refine mul_le_mul_of_nonneg_right ?_ hVtail_nn
            exact sum_powersetCard_prod_le (prefixSet I r) g (fun p hp => (hg p (hPr_sub hp)).1) _
      _ = V * (((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
            (∏ p ∈ prefixSet I r, (1 - g p)⁻¹)) := by
            rw [hV_split]; ring
  have hlayer_disj : Set.PairwiseDisjoint (↑(range R) : Set ℕ) layer := by
    intro r1 _ r2 _ hne
    change Disjoint (layer r1) (layer r2)
    rw [Finset.disjoint_left]
    intro N hN1 hN2
    have h1 := (mem_filter.mp hN1).2
    have h2 := (mem_filter.mp hN2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨x, hx⟩ := h2.2
      have hx1 : x ∈ prefixSet I r1 := h1.1 (mem_inter.mp hx).1
      simp only [prefixSet, mem_biUnion, mem_range] at hx1
      rcases hx1 with ⟨j, hj, hxj⟩
      exact Finset.disjoint_left.mp (hdisj j r2 (by omega)) hxj (mem_inter.mp hx).2
    · obtain ⟨x, hx⟩ := h1.2
      have hx2 : x ∈ prefixSet I r2 := h2.1 (mem_inter.mp hx).1
      simp only [prefixSet, mem_biUnion, mem_range] at hx2
      rcases hx2 with ⟨j, hj, hxj⟩
      exact Finset.disjoint_left.mp (hdisj j r1 (by omega)) hxj (mem_inter.mp hx).2
  calc
    |∑ N ∈ P.powerset.erase ∅, bernProb P g N * (brunSum I m R N : ℝ)|
        ≤ ∑ N ∈ P.powerset.erase ∅, bernProb P g N * |(brunSum I m R N : ℝ)| := htri
    _ ≤ ∑ N ∈ (range R).biUnion layer, bernProb P g N * |(brunSum I m R N : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun N hN _ => by
            have hNP : N ⊆ P := by
              rcases mem_biUnion.mp hN with ⟨r, hr, hNr⟩
              exact (mem_filter.mp hNr).2.1.trans (subset_prefixSet_of_lt (mem_range.mp hr))
            exact mul_nonneg (bernProb_nonneg hhg hNP) (abs_nonneg _)
    _ = ∑ r ∈ range R, ∑ N ∈ layer r, bernProb P g N * |(brunSum I m R N : ℝ)| :=
          Finset.sum_biUnion hlayer_disj
    _ ≤ ∑ r ∈ range R, V * (((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
          (∏ p ∈ prefixSet I r, (1 - g p)⁻¹)) := Finset.sum_le_sum hlayer_bound
    _ = V * ∑ r ∈ range R,
          ((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
            (∏ p ∈ prefixSet I r, (1 - g p)⁻¹) := (Finset.mul_sum ..).symm

/-! ### Numerical ratio-test bounds for Brun error series -/

/-- Helper product inequality for nonneg reals avoiding API version drift. -/
lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (mem_insert_self a t))
      (ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi))
      ((h0 a (mem_insert_self a t)).trans (h1 a (mem_insert_self a t)))

/-- For `0 ≤ x ≤ 1/2000`, `(1 - x)⁻¹ ≤ exp (x * (1001/1000))`. -/
lemma inv_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2000) :
    (1 - x)⁻¹ ≤ Real.exp (x * (1001 / 1000)) := by
  have h1mx : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀ h1mx]
  have hlin : 1 + x * (1001 / 1000) ≤ Real.exp (x * (1001 / 1000)) := by
    linarith [Real.add_one_le_exp (x * (1001 / 1000))]
  have hprod : 1 ≤ (1 + x * (1001 / 1000)) * (1 - x) := by nlinarith
  exact hprod.trans (mul_le_mul_of_nonneg_right hlin h1mx.le)

/-- Product bound `∏_{p ∈ S} (1 - g p)⁻¹ ≤ exp ((1001/1000) * ∑_{p ∈ S} g p)` when `0 ≤ g p ≤ 1/2000`. -/
lemma prod_inv_one_sub_le_exp (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1 / 2000) :
    (∏ p ∈ S, (1 - g p)⁻¹) ≤ Real.exp ((∑ p ∈ S, g p) * (1001 / 1000)) := by
  rw [Finset.sum_mul, Real.exp_sum]
  exact prod_le_prod_of_nonneg S _ _
    (fun p hp => inv_nonneg.mpr (by linarith [(hg p hp).2]))
    (fun p hp => inv_one_sub_le_exp (hg p hp).1 (hg p hp).2)

/-- Term of the Brun error series for `m_r = m1 + 2 * r` (0-indexed `r`, so `r + 1` blocks). -/
noncomputable def brunTerm (m1 : ℕ) (H : ℝ) (r : ℕ) : ℝ :=
  (((r + 1 : ℕ) : ℝ) * H) ^ (m1 + 1 + 2 * r) / ((m1 + 1 + 2 * r).factorial : ℝ) *
    Real.exp (((r + 1 : ℕ) : ℝ) * H * (1001 / 1000))

lemma brunTerm_nonneg (m1 : ℕ) {H : ℝ} (hH : 0 ≤ H) (r : ℕ) :
    0 ≤ brunTerm m1 H r := by
  unfold brunTerm
  positivity

/-- Ratio test for `brunTerm`: for `r ≥ 4` (i.e. `r + 1 ≥ 5`) and `m1 ∈ {2, 3}`,
`brunTerm m1 H (r + 1) ≤ q * brunTerm m1 H r`. -/
lemma brunTerm_ratio_le {m1 r : ℕ} {H q : ℝ} (hm1 : 2 ≤ m1) (hr : 4 ≤ r) (hH : 0 < H)
    (hq : (1 / 4 : ℝ) * Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5 + H * (1001 / 1000)) * H ^ 2 ≤ q) :
    brunTerm m1 H (r + 1) ≤ q * brunTerm m1 H r := by
  unfold brunTerm
  set n : ℕ := r + 1
  set M : ℕ := m1 + 1 + 2 * r
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hM_eq : m1 + 1 + 2 * (r + 1) = M + 2 := by omega
  have hn1_eq : ((r + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast [n]; ring
  rw [hM_eq]
  have hfac : ((M + 2).factorial : ℝ) = ((M + 2 : ℝ) * (M + 1 : ℝ)) * (M.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hexp_step : Real.exp (((r + 1 + 1 : ℕ) : ℝ) * H * (1001 / 1000)) =
      Real.exp (H * (1001 / 1000)) * Real.exp ((n : ℝ) * H * (1001 / 1000)) := by
    rw [hn1_eq, ← Real.exp_add]; congr 1; ring
  have hpow_step : (((r + 1 + 1 : ℕ) : ℝ) * H) ^ (M + 2) =
      (((n : ℝ) + 1) / (n : ℝ)) ^ M * ((n : ℝ) + 1) ^ 2 * H ^ 2 * ((n : ℝ) * H) ^ M := by
    rw [hn1_eq, mul_pow, pow_add, pow_add, mul_pow, div_pow]
    field_simp [hn_pos.ne']
    ring
  -- Bound `((n + 1) / n)^M ≤ exp (M / n) ≤ exp (2 + (m1 - 1) / 5)`
  have hratio_pow : (((n : ℝ) + 1) / (n : ℝ)) ^ M ≤
      Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5) := by
    have h1 : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    have h2 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    have h3 : (((n : ℝ) + 1) / (n : ℝ)) ^ M ≤ Real.exp ((M : ℝ) / (n : ℝ)) := by
      calc
        (((n : ℝ) + 1) / (n : ℝ)) ^ M = (1 + 1 / (n : ℝ)) ^ M := by rw [h1]
        _ ≤ (Real.exp (1 / (n : ℝ))) ^ M := pow_le_pow_left₀ (by positivity) h2 M
        _ = Real.exp ((M : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ M).symm
        _ = Real.exp ((M : ℝ) / (n : ℝ)) := by ring_nf
    refine h3.trans (Real.exp_le_exp.mpr ?_)
    have hMcast : (M : ℝ) = 2 * (n : ℝ) + ((m1 - 1 : ℕ) : ℝ) := by
      have : M = 2 * n + (m1 - 1) := by omega
      rw [this]; push_cast; ring
    rw [hMcast, add_div, mul_div_cancel_right₀ _ hn_pos.ne']
    have hdiv : ((m1 - 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((m1 - 1 : ℕ) : ℝ) / 5 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hn5
    linarith
  -- Bound `((n + 1)^2) / ((M + 2) * (M + 1)) ≤ 1/4`
  have hquad : ((n : ℝ) + 1) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1)) ≤ 1 / 4 := by
    have hM1 : 2 * (n : ℝ) + 2 ≤ (M : ℝ) + 1 := by
      have : 2 * n + 2 ≤ M + 1 := by omega
      exact_mod_cast this
    have hM2 : 2 * (n : ℝ) + 2 ≤ (M : ℝ) + 2 := by linarith
    have hden_pos : 0 < ((M : ℝ) + 2) * ((M : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    nlinarith
  -- Combine all factors
  have hbase_nn : 0 ≤ ((n : ℝ) * H) ^ M / (M.factorial : ℝ) * Real.exp ((n : ℝ) * H * (1001 / 1000)) := by
    positivity
  have hcombine :
      (((n : ℝ) + 1) / (n : ℝ)) ^ M * (((n : ℝ) + 1) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1))) *
        H ^ 2 * Real.exp (H * (1001 / 1000)) ≤ q := by
    have h1 : (((n : ℝ) + 1) / (n : ℝ)) ^ M *
        (((n : ℝ) + 1) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1))) ≤
        Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5) * (1 / 4) :=
      mul_le_mul hratio_pow hquad (by positivity) (Real.exp_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg H) (Real.exp_nonneg (H * (1001 / 1000))))
    have h3 : Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5) * (1 / 4) * (H ^ 2 * Real.exp (H * (1001 / 1000))) =
        (1 / 4 : ℝ) * Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5 + H * (1001 / 1000)) * H ^ 2 := by
      rw [Real.exp_add (2 + ((m1 - 1 : ℕ) : ℝ) / 5) (H * (1001 / 1000))]; ring
    calc
      (((n : ℝ) + 1) / (n : ℝ)) ^ M * (((n : ℝ) + 1) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1))) *
          H ^ 2 * Real.exp (H * (1001 / 1000))
          = (((n : ℝ) + 1) / (n : ℝ)) ^ M *
              (((n : ℝ) + 1) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1))) *
              (H ^ 2 * Real.exp (H * (1001 / 1000))) := by ring
      _ ≤ Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5) * (1 / 4) * (H ^ 2 * Real.exp (H * (1001 / 1000))) := h2
      _ = (1 / 4 : ℝ) * Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5 + H * (1001 / 1000)) * H ^ 2 := h3
      _ ≤ q := hq
  calc
    (((r + 1 + 1 : ℕ) : ℝ) * H) ^ (M + 2) / ((M + 2).factorial : ℝ) *
        Real.exp (((r + 1 + 1 : ℕ) : ℝ) * H * (1001 / 1000))
        = ((((n : ℝ) + 1) / (n : ℝ)) ^ M * (((n : ℝ) + 1) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1))) *
            H ^ 2 * Real.exp (H * (1001 / 1000))) *
          (((n : ℝ) * H) ^ M / (M.factorial : ℝ) * Real.exp ((n : ℝ) * H * (1001 / 1000))) := by
          rw [hpow_step, hfac, hexp_step]
          have hfne : (M.factorial : ℝ) ≠ 0 := by positivity
          have hm1ne : ((M : ℝ) + 1) ≠ 0 := by positivity
          have hm2ne : ((M : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hfne, hm1ne, hm2ne]
    _ ≤ q * (((n : ℝ) * H) ^ M / (M.factorial : ℝ) * Real.exp ((n : ℝ) * H * (1001 / 1000))) :=
          mul_le_mul_of_nonneg_right hcombine hbase_nn

/-- Finite sum bound from `r = 0` to `R - 1` using exact first 4 terms + geometric tail from `r = 4`. -/
lemma sum_brunTerm_le {m1 R : ℕ} {H q : ℝ} (hm1 : 2 ≤ m1) (hH : 0 < H)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq : (1 / 4 : ℝ) * Real.exp (2 + ((m1 - 1 : ℕ) : ℝ) / 5 + H * (1001 / 1000)) * H ^ 2 ≤ q) :
    (∑ r ∈ range R, brunTerm m1 H r) ≤
      brunTerm m1 H 0 + brunTerm m1 H 1 + brunTerm m1 H 2 + brunTerm m1 H 3 +
        brunTerm m1 H 4 / (1 - q) := by
  have hstep : ∀ k : ℕ, brunTerm m1 H (4 + k) ≤ q ^ k * brunTerm m1 H 4 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 4 + (k + 1) = (4 + k) + 1 by omega]
      calc
        brunTerm m1 H ((4 + k) + 1) ≤ q * brunTerm m1 H (4 + k) :=
          brunTerm_ratio_le hm1 (by omega) hH hq
        _ ≤ q * (q ^ k * brunTerm m1 H 4) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * brunTerm m1 H 4 := by rw [pow_succ']; ring
  have hgeom : ∀ K : ℕ, (∑ k ∈ range K, q ^ k) ≤ 1 / (1 - q) := by
    intro K
    have h1mq : 0 < 1 - q := by linarith
    rw [le_div_iff₀ h1mq]
    have hid : (∑ k ∈ range K, q ^ k) * (1 - q) = 1 - q ^ K := by
      have h := geom_sum_mul q K
      linarith
    rw [hid]
    linarith [pow_nonneg hq0 K]
  have hterm_nn : ∀ r, 0 ≤ brunTerm m1 H r := fun r => brunTerm_nonneg m1 hH.le r
  by_cases hR : R ≤ 4
  · have hsub : range R ⊆ range 4 := Finset.range_mono hR
    have h1 : (∑ r ∈ range R, brunTerm m1 H r) ≤ ∑ r ∈ range 4, brunTerm m1 H r :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hterm_nn r
    have h4 : ∑ r ∈ range 4, brunTerm m1 H r =
        brunTerm m1 H 0 + brunTerm m1 H 1 + brunTerm m1 H 2 + brunTerm m1 H 3 := by
      simp [Finset.sum_range_succ]
    have htail_nn : 0 ≤ brunTerm m1 H 4 / (1 - q) :=
      div_nonneg (hterm_nn 4) (by linarith)
    linarith
  · push Not at hR
    have hsplit : ∑ r ∈ range R, brunTerm m1 H r =
        (∑ r ∈ range 4, brunTerm m1 H r) + ∑ k ∈ range (R - 4), brunTerm m1 H (4 + k) := by
      conv_lhs => rw [show R = 4 + (R - 4) by omega]
      exact Finset.sum_range_add (fun r => brunTerm m1 H r) 4 (R - 4)
    have h4 : ∑ r ∈ range 4, brunTerm m1 H r =
        brunTerm m1 H 0 + brunTerm m1 H 1 + brunTerm m1 H 2 + brunTerm m1 H 3 := by
      simp [Finset.sum_range_succ]
    have htail : ∑ k ∈ range (R - 4), brunTerm m1 H (4 + k) ≤ brunTerm m1 H 4 / (1 - q) := by
      calc
        ∑ k ∈ range (R - 4), brunTerm m1 H (4 + k)
            ≤ ∑ k ∈ range (R - 4), q ^ k * brunTerm m1 H 4 :=
              Finset.sum_le_sum fun k _ => hstep k
        _ = (∑ k ∈ range (R - 4), q ^ k) * brunTerm m1 H 4 := (Finset.sum_mul ..).symm
        _ ≤ (1 / (1 - q)) * brunTerm m1 H 4 :=
              mul_le_mul_of_nonneg_right (hgeom (R - 4)) (hterm_nn 4)
        _ = brunTerm m1 H 4 / (1 - q) := by ring
    linarith

/-- Elementary upper bound `Real.exp x ≤ (1 - x / 64)⁻¹ ^ 64` for `0 ≤ x < 64`. -/
lemma exp_le_inv_pow64 {x : ℝ} (hx : x < 64) :
    Real.exp x ≤ ((1 - x / 64)⁻¹) ^ (64 : ℕ) := by
  have h1 : 0 < 1 - x / 64 := by linarith
  have h2 : 1 - x / 64 ≤ Real.exp (-(x / 64)) := by
    linarith [Real.add_one_le_exp (-(x / 64))]
  have hstep : Real.exp (x / 64) ≤ (1 - x / 64)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1]
    calc
      Real.exp (x / 64) * (1 - x / 64) ≤ Real.exp (x / 64) * Real.exp (-(x / 64)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow := pow_le_pow_left₀ (Real.exp_pos (x / 64)).le hstep 64
  rw [← Real.exp_nat_mul] at hpow
  rwa [show ((64 : ℕ) : ℝ) * (x / 64) = x by push_cast; ring] at hpow

/-- Lower-sieve numerical error bound: for `m1 = 3` and `H = 42/100`, the error sum is `≤ 5/1000`. -/
lemma sum_brunTerm_lower_le (R : ℕ) :
    (∑ r ∈ range R, brunTerm 3 (42 / 100) r) ≤ 5 / 1000 := by
  have hexp1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : Real.exp 2 ≤ (27183 / 10000 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 2
  have hq : (1 / 4 : ℝ) * Real.exp (2 + ((3 - 1 : ℕ) : ℝ) / 5 + (42 / 100) * (1001 / 1000)) *
      (42 / 100) ^ 2 ≤ 3 / 4 := by
    have hsplit : (2 : ℝ) + ((3 - 1 : ℕ) : ℝ) / 5 + (42 / 100) * (1001 / 1000) =
        2 + 82042 / 100000 := by norm_num
    rw [hsplit, Real.exp_add]
    have hfrac : Real.exp (82042 / 100000 : ℝ) ≤ ((1 - (82042 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) :=
      exp_le_inv_pow64 (by norm_num)
    have hfrac_num : ((1 - (82042 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 23 / 10 := by norm_num
    have hmul := mul_le_mul hexp2 (hfrac.trans hfrac_num) (Real.exp_nonneg _) (by positivity)
    nlinarith
  have hmain := sum_brunTerm_le (m1 := 3) (R := R) (H := 42 / 100) (q := 3 / 4)
    (by omega) (by norm_num) (by norm_num) (by norm_num) hq
  have ht0 : brunTerm 3 (42 / 100) 0 ≤ 21 / 10000 := by
    unfold brunTerm
    have he : Real.exp ((0 + 1 : ℕ) * (42 / 100 : ℝ) * (1001 / 1000)) ≤
        ((1 - (42042 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((0 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000) = 42042 / 100000 := by norm_num
      rw [harg]; exact exp_le_inv_pow64 (by norm_num)
    have hnum : ((1 - (42042 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 154 / 100 := by norm_num
    have hbd := he.trans hnum
    have hfac : ((3 + 1 + 2 * 0).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((0 + 1 : ℕ) : ℝ) * (42 / 100)) ^ (3 + 1 + 2 * 0) / 24 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht1 : brunTerm 3 (42 / 100) 1 ≤ 12 / 10000 := by
    unfold brunTerm
    have he : Real.exp (((1 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000)) ≤
        ((1 - (84084 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((1 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000) = 84084 / 100000 := by norm_num
      rw [harg]; exact exp_le_inv_pow64 (by norm_num)
    have hnum : ((1 - (84084 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 235 / 100 := by norm_num
    have hbd := he.trans hnum
    have hfac : ((3 + 1 + 2 * 1).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((1 + 1 : ℕ) : ℝ) * (42 / 100)) ^ (3 + 1 + 2 * 1) / 720 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht2 : brunTerm 3 (42 / 100) 2 ≤ 6 / 10000 := by
    unfold brunTerm
    have he : Real.exp (((2 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000)) ≤
        (27183 / 10000 : ℝ) * ((1 - (26126 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((2 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000) = 1 + 26126 / 100000 := by norm_num
      rw [harg, Real.exp_add]
      exact mul_le_mul hexp1 (exp_le_inv_pow64 (by norm_num)) (Real.exp_nonneg _) (by positivity)
    have hnum : (27183 / 10000 : ℝ) * ((1 - (26126 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 36 / 10 := by
      norm_num
    have hbd := he.trans hnum
    have hfac : ((3 + 1 + 2 * 2).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((2 + 1 : ℕ) : ℝ) * (42 / 100)) ^ (3 + 1 + 2 * 2) / 40320 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht3 : brunTerm 3 (42 / 100) 3 ≤ 3 / 10000 := by
    unfold brunTerm
    have he : Real.exp (((3 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000)) ≤
        (27183 / 10000 : ℝ) * ((1 - (68168 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((3 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000) = 1 + 68168 / 100000 := by norm_num
      rw [harg, Real.exp_add]
      exact mul_le_mul hexp1 (exp_le_inv_pow64 (by norm_num)) (Real.exp_nonneg _) (by positivity)
    have hnum : (27183 / 10000 : ℝ) * ((1 - (68168 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 55 / 10 := by
      norm_num
    have hbd := he.trans hnum
    have hfac : ((3 + 1 + 2 * 3).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((3 + 1 : ℕ) : ℝ) * (42 / 100)) ^ (3 + 1 + 2 * 3) / 3628800 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht4 : brunTerm 3 (42 / 100) 4 ≤ 15 / 100000 := by
    unfold brunTerm
    have he : Real.exp (((4 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000)) ≤
        (27183 / 10000 : ℝ) ^ 2 * ((1 - (10210 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((4 + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000) = 2 + 10210 / 100000 := by norm_num
      rw [harg, Real.exp_add]
      exact mul_le_mul hexp2 (exp_le_inv_pow64 (by norm_num)) (Real.exp_nonneg _) (by positivity)
    have hnum : (27183 / 10000 : ℝ) ^ 2 * ((1 - (10210 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 83 / 10 := by
      norm_num
    have hbd := he.trans hnum
    have hfac : ((3 + 1 + 2 * 4).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((4 + 1 : ℕ) : ℝ) * (42 / 100)) ^ (3 + 1 + 2 * 4) / 479001600 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht4' : brunTerm 3 (42 / 100) 4 / (1 - 3 / 4) ≤ 6 / 10000 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

/-- Upper-sieve numerical error bound: for `m1 = 2` and `H = 45/100`, the error sum is `≤ 53/1000`. -/
lemma sum_brunTerm_upper_le (R : ℕ) :
    (∑ r ∈ range R, brunTerm 2 (45 / 100) r) ≤ 53 / 1000 := by
  have hexp1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : Real.exp 2 ≤ (27183 / 10000 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 2
  have hq : (1 / 4 : ℝ) * Real.exp (2 + ((2 - 1 : ℕ) : ℝ) / 5 + (45 / 100) * (1001 / 1000)) *
      (45 / 100) ^ 2 ≤ 73 / 100 := by
    have hsplit : (2 : ℝ) + ((2 - 1 : ℕ) : ℝ) / 5 + (45 / 100) * (1001 / 1000) =
        2 + 65045 / 100000 := by norm_num
    rw [hsplit, Real.exp_add]
    have hfrac : Real.exp (65045 / 100000 : ℝ) ≤ ((1 - (65045 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) :=
      exp_le_inv_pow64 (by norm_num)
    have hfrac_num : ((1 - (65045 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 194 / 100 := by norm_num
    have hmul := mul_le_mul hexp2 (hfrac.trans hfrac_num) (Real.exp_nonneg _) (by positivity)
    nlinarith
  have hmain := sum_brunTerm_le (m1 := 2) (R := R) (H := 45 / 100) (q := 73 / 100)
    (by omega) (by norm_num) (by norm_num) (by norm_num) hq
  have ht0 : brunTerm 2 (45 / 100) 0 ≤ 24 / 1000 := by
    unfold brunTerm
    have he : Real.exp (((0 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000)) ≤
        ((1 - (45045 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((0 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000) = 45045 / 100000 := by norm_num
      rw [harg]; exact exp_le_inv_pow64 (by norm_num)
    have hnum : ((1 - (45045 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 158 / 100 := by norm_num
    have hbd := he.trans hnum
    have hfac : ((2 + 1 + 2 * 0).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((0 + 1 : ℕ) : ℝ) * (45 / 100)) ^ (2 + 1 + 2 * 0) / 6 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht1 : brunTerm 2 (45 / 100) 1 ≤ 123 / 10000 := by
    unfold brunTerm
    have he : Real.exp (((1 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000)) ≤
        ((1 - (90090 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((1 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000) = 90090 / 100000 := by norm_num
      rw [harg]; exact exp_le_inv_pow64 (by norm_num)
    have hnum : ((1 - (90090 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 250 / 100 := by norm_num
    have hbd := he.trans hnum
    have hfac : ((2 + 1 + 2 * 1).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((1 + 1 : ℕ) : ℝ) * (45 / 100)) ^ (2 + 1 + 2 * 1) / 120 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht2 : brunTerm 2 (45 / 100) 2 ≤ 64 / 10000 := by
    unfold brunTerm
    have he : Real.exp (((2 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000)) ≤
        (27183 / 10000 : ℝ) * ((1 - (35135 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((2 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000) = 1 + 35135 / 100000 := by norm_num
      rw [harg, Real.exp_add]
      exact mul_le_mul hexp1 (exp_le_inv_pow64 (by norm_num)) (Real.exp_nonneg _) (by positivity)
    have hnum : (27183 / 10000 : ℝ) * ((1 - (35135 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 39 / 10 := by
      norm_num
    have hbd := he.trans hnum
    have hfac : ((2 + 1 + 2 * 2).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((2 + 1 : ℕ) : ℝ) * (45 / 100)) ^ (2 + 1 + 2 * 2) / 5040 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht3 : brunTerm 2 (45 / 100) 3 ≤ 34 / 10000 := by
    unfold brunTerm
    have he : Real.exp (((3 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000)) ≤
        (27183 / 10000 : ℝ) * ((1 - (80180 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((3 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000) = 1 + 80180 / 100000 := by norm_num
      rw [harg, Real.exp_add]
      exact mul_le_mul hexp1 (exp_le_inv_pow64 (by norm_num)) (Real.exp_nonneg _) (by positivity)
    have hnum : (27183 / 10000 : ℝ) * ((1 - (80180 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 62 / 10 := by
      norm_num
    have hbd := he.trans hnum
    have hfac : ((2 + 1 + 2 * 3).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((3 + 1 : ℕ) : ℝ) * (45 / 100)) ^ (2 + 1 + 2 * 3) / 362880 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht4 : brunTerm 2 (45 / 100) 4 ≤ 18 / 10000 := by
    unfold brunTerm
    have he : Real.exp (((4 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000)) ≤
        (27183 / 10000 : ℝ) ^ 2 * ((1 - (25225 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) := by
      have harg : ((4 + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000) = 2 + 25225 / 100000 := by norm_num
      rw [harg, Real.exp_add]
      exact mul_le_mul hexp2 (exp_le_inv_pow64 (by norm_num)) (Real.exp_nonneg _) (by positivity)
    have hnum : (27183 / 10000 : ℝ) ^ 2 * ((1 - (25225 / 100000 : ℝ) / 64)⁻¹) ^ (64 : ℕ) ≤ 96 / 10 := by
      norm_num
    have hbd := he.trans hnum
    have hfac : ((2 + 1 + 2 * 4).factorial : ℝ) = 39916800 := by norm_num [Nat.factorial]
    rw [hfac]
    have hpre : (0 : ℝ) ≤ (((4 + 1 : ℕ) : ℝ) * (45 / 100)) ^ (2 + 1 + 2 * 4) / 39916800 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbd hpre
    norm_num at hmul ⊢
    linarith
  have ht4' : brunTerm 2 (45 / 100) 4 / (1 - 73 / 100) ≤ 68 / 10000 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

/-! ### Geometric-block maximum divisor size bound via summation by parts -/

/-- Summation by parts bound for valid subsets `D`: if every element in block `I r` is
at most `z ^ (γ ^ r)` and `(D ∩ prefixSet I r).card ≤ m1 + 2 * r`, then
`∏ p ∈ D, (p : ℝ) ≤ z ^ (m1 + 2 * γ / (1 - γ))`. -/
lemma prod_valid_le_rpow {I : ℕ → Finset ℕ} {m1 R : ℕ} {z γ : ℝ}
    (hz : 1 ≤ z) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hblock_le : ∀ r < R, ∀ p ∈ I r, (1 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ z ^ (γ ^ r))
    {D : Finset ℕ} (hDsub : D ⊆ totalSet I R)
    (hDval : brunValid I (fun r => m1 + 2 * r) R D) :
    (∏ p ∈ D, (p : ℝ)) ≤ z ^ ((m1 : ℝ) + 2 * γ / (1 - γ)) := by
  have hz_pos : 0 < z := by linarith
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  -- Express log (∏ p ∈ D, p) ≤ ∑ r < R, (D ∩ I r).card * γ^r * log z
  have hD_pos : ∀ p ∈ D, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    have htot := hDsub hp
    simp only [totalSet, mem_biUnion, mem_range] at htot
    rcases htot with ⟨r, hr, hpr⟩
    linarith [(hblock_le r hr p hpr).1]
  have hD_part : D = (range R).biUnion (fun r => D ∩ I r) := by
    ext p
    simp only [mem_biUnion, mem_range, mem_inter]
    constructor
    · intro hp
      have htot := hDsub hp
      simp only [totalSet, mem_biUnion, mem_range] at htot
      rcases htot with ⟨r, hr, hpr⟩
      exact ⟨r, hr, hp, hpr⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hD_disj : Set.PairwiseDisjoint (↑(range R) : Set ℕ) (fun r => D ∩ I r) := by
    intro i _ j _ hij
    exact (hdisj i j hij).mono inter_subset_right inter_subset_right
  have hprod_le : (∏ p ∈ D, (p : ℝ)) ≤ z ^ (∑ r ∈ range R, ((D ∩ I r).card : ℝ) * γ ^ r) := by
    have h1 : ∏ p ∈ D, (p : ℝ) = ∏ r ∈ range R, ∏ p ∈ D ∩ I r, (p : ℝ) := by
      conv_lhs => rw [hD_part]
      exact Finset.prod_biUnion hD_disj
    rw [h1, Real.rpow_sum_of_pos hz_pos]
    refine prod_le_prod_of_nonneg (range R) _ _
      (fun r _ => Finset.prod_nonneg fun p hp => (hD_pos p (mem_inter.mp hp).1).le) ?_
    intro r hr
    have hrlt : r < R := mem_range.mp hr
    calc
      ∏ p ∈ D ∩ I r, (p : ℝ) ≤ ∏ _p ∈ D ∩ I r, z ^ (γ ^ r) :=
        prod_le_prod_of_nonneg (D ∩ I r) _ _ (fun p hp => (hD_pos p (mem_inter.mp hp).1).le)
          (fun p hp => (hblock_le r hrlt p (mem_inter.mp hp).2).2)
      _ = (z ^ (γ ^ r)) ^ (D ∩ I r).card := Finset.prod_const _
      _ = z ^ (((D ∩ I r).card : ℝ) * γ ^ r) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le, mul_comm]
  refine hprod_le.trans (Real.rpow_le_rpow_of_exponent_le hz ?_)
  -- Summation by parts on `∑ r < R, c r * γ^r` where `c r = (D ∩ I r).card`
  let c (r : ℕ) : ℝ := ((D ∩ I r).card : ℝ)
  let S (r : ℕ) : ℝ := ∑ j ∈ range (r + 1), c j
  have hS_eq : ∀ r < R, S r = ((D ∩ prefixSet I r).card : ℝ) := by
    intro r _
    have hcap : D ∩ prefixSet I r = (range (r + 1)).biUnion (fun j => D ∩ I j) := by
      ext p
      simp only [prefixSet, mem_inter, mem_biUnion, mem_range]
      tauto
    have hdj : Set.PairwiseDisjoint (↑(range (r + 1)) : Set ℕ) (fun j => D ∩ I j) := by
      intro i _ j _ hij
      exact (hdisj i j hij).mono inter_subset_right inter_subset_right
    rw [hcap, Finset.card_biUnion hdj, Nat.cast_sum]
  have hS_le : ∀ r < R, S r ≤ (m1 : ℝ) + 2 * (r : ℝ) := by
    intro r hr
    rw [hS_eq r hr]
    have hle := hDval r hr
    exact_mod_cast hle
  -- Exact summation by parts identity for `∑ r < n + 1, c r * γ^r`
  have hsbp : ∀ n : ℕ, ∑ r ∈ range (n + 1), c r * γ ^ r =
      S n * γ ^ n + ∑ r ∈ range n, S r * (γ ^ r - γ ^ (r + 1)) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n' ih =>
      have hSstep : S (n' + 1) = S n' + c (n' + 1) := by
        dsimp only [S]; rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ (fun r => c r * γ ^ r) (n' + 1), ih,
          Finset.sum_range_succ (fun r => S r * (γ ^ r - γ ^ (r + 1))) n', hSstep]
      ring
  -- Exact telescoping identity for `((m1 + 2 K) γ^K) + ∑_{r < K} (m1 + 2 r) (γ^r - γ^{r+1})`
  have htele_all : ∀ K : ℕ, ((m1 : ℝ) + 2 * (K : ℝ)) * γ ^ K +
      ∑ r ∈ range K, ((m1 : ℝ) + 2 * (r : ℝ)) * (γ ^ r - γ ^ (r + 1)) =
      (m1 : ℝ) + 2 * ∑ r ∈ range K, γ ^ (r + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (fun r => ((m1 : ℝ) + 2 * (r : ℝ)) * (γ ^ r - γ ^ (r + 1))) k,
          Finset.sum_range_succ (fun r => γ ^ (r + 1)) k]
      push_cast
      linarith
  cases R with
  | zero =>
    simp only [range_zero, sum_empty]
    have : 0 ≤ 2 * γ / (1 - γ) := by
      have h1mγ : 0 < 1 - γ := by linarith
      positivity
    linarith [Nat.cast_nonneg (α := ℝ) m1]
  | succ R' =>
    have hb := hsbp R'
    have hdiff_nn : ∀ r : ℕ, 0 ≤ γ ^ r - γ ^ (r + 1) := fun r => by
      rw [pow_succ]; nlinarith [pow_nonneg hγ0.le r]
    have hlin : S R' * γ ^ R' + ∑ r ∈ range R', S r * (γ ^ r - γ ^ (r + 1)) ≤
        ((m1 : ℝ) + 2 * (R' : ℝ)) * γ ^ R' +
          ∑ r ∈ range R', ((m1 : ℝ) + 2 * (r : ℝ)) * (γ ^ r - γ ^ (r + 1)) := by
      refine add_le_add ?_ (Finset.sum_le_sum fun r hr => ?_)
      · exact mul_le_mul_of_nonneg_right (hS_le R' (Nat.lt_succ_self R')) (pow_nonneg hγ0.le R')
      · exact mul_le_mul_of_nonneg_right (hS_le r (Nat.lt_succ_of_lt (mem_range.mp hr))) (hdiff_nn r)
    have htele := htele_all R'
    have hgeom : ∑ r ∈ range R', γ ^ (r + 1) ≤ γ / (1 - γ) := by
      have hpull : ∑ r ∈ range R', γ ^ (r + 1) = γ * ∑ r ∈ range R', γ ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']
      rw [hpull]
      have h1mγ : 0 < 1 - γ := by linarith
      have hgs : ∑ r ∈ range R', γ ^ r ≤ 1 / (1 - γ) := by
        rw [le_div_iff₀ h1mγ]
        have hid : (∑ r ∈ range R', γ ^ r) * (1 - γ) = 1 - γ ^ R' := by
          have := geom_sum_mul γ R'; linarith
        rw [hid]; linarith [pow_nonneg hγ0.le R']
      calc
        γ * ∑ r ∈ range R', γ ^ r ≤ γ * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hgs hγ0.le
        _ = γ / (1 - γ) := by ring
    calc
      ∑ r ∈ range (R' + 1), c r * γ ^ r
          = S R' * γ ^ R' + ∑ r ∈ range R', S r * (γ ^ r - γ ^ (r + 1)) := hb
      _ ≤ ((m1 : ℝ) + 2 * (R' : ℝ)) * γ ^ R' +
            ∑ r ∈ range R', ((m1 : ℝ) + 2 * (r : ℝ)) * (γ ^ r - γ ^ (r + 1)) := hlin
      _ = (m1 : ℝ) + 2 * ∑ r ∈ range R', γ ^ (r + 1) := htele
      _ ≤ (m1 : ℝ) + 2 * (γ / (1 - γ)) := by linarith
      _ = (m1 : ℝ) + 2 * γ / (1 - γ) := by ring

/-! ### Abstract weighted Brun sieve inequalities -/

/-- Abstract Brun sieve upper and lower bounds for a weighted finite set `𝒜` with
residue-divisibility predicate `divP p j` (`p` divides the target associated to `j`). -/
theorem brun_sieve_bounds {ι : Type*} (𝒜 : Finset ι) (w : ι → ℝ) (divP : ℕ → ι → Prop)
    [∀ p, DecidablePred (divP p)]
    (hw : ∀ j ∈ 𝒜, 0 ≤ w j)
    (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hmono : ∀ i j, i ≤ j → m i ≤ m j)
    (Y : ℝ) (_hY : 0 ≤ Y) (g : ℕ → ℝ) (err : Finset ℕ → ℝ)
    (happrox : ∀ D ∈ (totalSet I R).powerset.filter (brunValid I m R),
      |(∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ D, divP p j), w j) - Y * (∏ p ∈ D, g p)| ≤ err D) :
    let P := totalSet I R
    let S := ∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ P, ¬ divP p j), w j
    let M := ∑ D ∈ P.powerset.filter (brunValid I m R), (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p)
    let E := ∑ D ∈ P.powerset.filter (brunValid I m R), err D
    ((∀ r < R, Even (m r)) → S ≤ Y * M + E) ∧
    ((∀ r < R, Odd (m r)) → Y * M - E ≤ S) := by
  intro P S M E
  -- Express ∑_{D valid} (-1)^|D| A(D) as ∑_{j ∈ 𝒜} w j * brunSum(N(j))
  let Nof (j : ι) : Finset ℕ := P.filter (fun p => divP p j)
  have hswap : ∑ D ∈ P.powerset.filter (brunValid I m R),
      (-1 : ℝ) ^ D.card * (∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ D, divP p j), w j) =
      ∑ j ∈ 𝒜, w j * (brunSum I m R (Nof j) : ℝ) := by
    have h1 : ∀ D ∈ P.powerset.filter (brunValid I m R),
        (-1 : ℝ) ^ D.card * (∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ D, divP p j), w j) =
          ∑ j ∈ 𝒜, if D ⊆ Nof j then (-1 : ℝ) ^ D.card * w j else 0 := by
      intro D hD
      have hDP : D ⊆ P := mem_powerset.mp (mem_filter.mp hD).1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [mem_filter, Nof]
      constructor
      · rintro ⟨hj, hdiv⟩
        exact ⟨hj, fun p hp => mem_filter.mpr ⟨hDP hp, hdiv p hp⟩⟩
      · rintro ⟨hj, hsub⟩
        exact ⟨hj, fun p hp => (mem_filter.mp (hsub hp)).2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∑ D ∈ P.powerset.filter (brunValid I m R),
        (if D ⊆ Nof j then (-1 : ℝ) ^ D.card * w j else 0) =
        w j * ∑ D ∈ (Nof j).powerset.filter (brunValid I m R), (-1 : ℝ) ^ D.card := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun D _ => mul_comm _ _
      ext D
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨_, hval⟩, hDN⟩; exact ⟨hDN, hval⟩
      · rintro ⟨hDN, hval⟩
        exact ⟨⟨hDN.trans (Finset.filter_subset _ _), hval⟩, hDN⟩
    rw [h2]
    unfold brunSum
    push_cast
    rfl
  have hS_eq : S = ∑ j ∈ 𝒜, w j * (if Nof j = ∅ then (1 : ℝ) else 0) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (∀ p ∈ P, ¬ divP p j) ↔ Nof j = ∅ := by
      simp only [Nof, Finset.eq_empty_iff_forall_notMem, mem_filter, not_and]
    by_cases h : Nof j = ∅
    · have h1 : (if ∀ p ∈ P, ¬ divP p j then w j else 0) = w j := by
        split_ifs with hp
        · rfl
        · exact absurd (hiff.mpr h) hp
      have h2 : (if Nof j = ∅ then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
      rw [h1, h2, mul_one]
    · have h1 : (if ∀ p ∈ P, ¬ divP p j then w j else 0) = 0 := by
        split_ifs with hp
        · exact absurd (hiff.mp hp) h
        · rfl
      have h2 : (if Nof j = ∅ then (1 : ℝ) else 0) = 0 := by split_ifs; rfl
      rw [h1, h2, mul_zero]
  have herr_diff : |(∑ j ∈ 𝒜, w j * (brunSum I m R (Nof j) : ℝ)) - Y * M| ≤ E := by
    rw [← hswap]
    have hYM : Y * M = ∑ D ∈ P.powerset.filter (brunValid I m R),
        (-1 : ℝ) ^ D.card * (Y * (∏ p ∈ D, g p)) := by
      dsimp only [M]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hYM, ← Finset.sum_sub_distrib]
    calc
      |∑ D ∈ P.powerset.filter (brunValid I m R),
          ((-1 : ℝ) ^ D.card * (∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ D, divP p j), w j) -
            (-1 : ℝ) ^ D.card * (Y * ∏ p ∈ D, g p))|
          ≤ ∑ D ∈ P.powerset.filter (brunValid I m R),
              |(-1 : ℝ) ^ D.card * (∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ D, divP p j), w j) -
                (-1 : ℝ) ^ D.card * (Y * ∏ p ∈ D, g p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ D ∈ P.powerset.filter (brunValid I m R), err D := by
            refine Finset.sum_le_sum fun D hD => ?_
            rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact happrox D hD
  constructor
  · intro heven
    have hle : S ≤ ∑ j ∈ 𝒜, w j * (brunSum I m R (Nof j) : ℝ) := by
      rw [hS_eq]
      refine Finset.sum_le_sum fun j hj => ?_
      have hsignZ := (brunSum_sign I m R hdisj hmono (Nof j) (Finset.filter_subset _ _)).1 heven
      have hsignR : (if Nof j = ∅ then (1 : ℝ) else 0) ≤ (brunSum I m R (Nof j) : ℝ) := by
        split_ifs at hsignZ ⊢ <;> exact_mod_cast hsignZ
      exact mul_le_mul_of_nonneg_left hsignR (hw j hj)
    linarith [(abs_le.mp herr_diff).2]
  · intro hodd
    have hge : ∑ j ∈ 𝒜, w j * (brunSum I m R (Nof j) : ℝ) ≤ S := by
      rw [hS_eq]
      refine Finset.sum_le_sum fun j hj => ?_
      have hsignZ := (brunSum_sign I m R hdisj hmono (Nof j) (Finset.filter_subset _ _)).2 hodd
      have hsignR : (brunSum I m R (Nof j) : ℝ) ≤ (if Nof j = ∅ then (1 : ℝ) else 0) := by
        split_ifs at hsignZ ⊢ <;> exact_mod_cast hsignZ
      exact mul_le_mul_of_nonneg_left hsignR (hw j hj)
    linarith [(abs_le.mp herr_diff).1]

end R32JT

