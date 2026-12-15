import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryArith.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertArith

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching, release v3.0 at 9cd39507d69a9b9029674950f834f6fdfc7be926.
The canonical bin enumeration and the ordinary-sieve volume comparison.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

/-! ## Section 1: Canonical Bin-Ordered Prime List `allPrimesOfBins` -/

/-- All odd primes in bin `j` (`exp((j-1)/stepInv) < p ≤ exp(j/stepInv)`), each tagged with cost `j`. -/
noncomputable def binPrimeList (stepInv j : ℕ) : List (ℕ × ℕ) :=
  ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j)).sort (· ≥ ·)).map (fun p => (p, j))

/-- Canonical cost-nonincreasing list of all odd primes in bins `1 .. zBin`. -/
noncomputable def allPrimesOfBins (stepInv : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => binPrimeList stepInv (j + 1) ++ allPrimesOfBins stepInv j

theorem mem_binPrimeList_iff {stepInv j : ℕ} {q : ℕ × ℕ} :
    q ∈ binPrimeList stepInv j ↔
      q.1 ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) ∧ q.2 = j := by
  unfold binPrimeList
  simp only [List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨hp, rfl⟩
  · rintro ⟨hp, hq2⟩; exact ⟨q.1, hp, Prod.ext rfl hq2.symm⟩

theorem binPrimeList_nodup_fst (stepInv j : ℕ) :
    ((binPrimeList stepInv j).map Prod.fst).Nodup := by
  unfold binPrimeList
  rw [List.map_map]
  have hfun : (Prod.fst ∘ fun p : ℕ => (p, j)) = id := rfl
  rw [hfun, List.map_id]
  exact Finset.sort_nodup _ _

theorem mem_allPrimesOfBins_iff {stepInv zBin : ℕ} {q : ℕ × ℕ} :
    q ∈ allPrimesOfBins stepInv zBin ↔
      1 ≤ q.2 ∧ q.2 ≤ zBin ∧ q.1 ∈ oddPrimesInBin (binLo stepInv q.2) (binHi stepInv q.2) := by
  induction zBin with
  | zero =>
    simp only [allPrimesOfBins, List.not_mem_nil, false_iff, not_and]
    intro h1 h0; lia
  | succ k ih =>
    simp only [allPrimesOfBins, List.mem_append, mem_binPrimeList_iff, ih]
    constructor
    · rintro (⟨hp, hq2⟩ | ⟨h1, h2, hp⟩)
      · exact ⟨by lia, by lia, hq2.symm ▸ hp⟩
      · exact ⟨h1, Nat.le_succ_of_le h2, hp⟩
    · rintro ⟨h1, h2, hp⟩
      rcases eq_or_lt_of_le h2 with hEq | hlt
      · left; exact ⟨hEq ▸ hp, hEq⟩
      · right; exact ⟨h1, by lia, hp⟩

theorem sortedCosts_append_of_ge {l₁ l₂ : List (ℕ × ℕ)} {k : ℕ}
    (h1 : ∀ q ∈ l₁, q.2 = k) (h2 : ∀ q ∈ l₂, q.2 ≤ k) (hs2 : SortedCosts l₂) :
    SortedCosts (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using hs2
  | cons a rest ih =>
    simp only [List.cons_append]
    have hak : a.2 = k := h1 a List.mem_cons_self
    refine SortedCosts.cons ?_ (ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq)))
    intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · rw [hak, h1 q (List.mem_cons_of_mem _ hq1)]
    · rw [hak]; exact h2 q hq2

theorem allPrimesOfBins_sorted (stepInv zBin : ℕ) :
    SortedCosts (allPrimesOfBins stepInv zBin) := by
  induction zBin with
  | zero => exact SortedCosts.nil
  | succ k ih =>
    unfold allPrimesOfBins
    exact sortedCosts_append_of_ge (k := k + 1)
      (fun q hq => (mem_binPrimeList_iff.mp hq).2)
      (fun q hq => Nat.le_succ_of_le (mem_allPrimesOfBins_iff.mp hq).2.1)
      ih

theorem allPrimesOfBins_primes3 {stepInv zBin : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ allPrimesOfBins stepInv zBin) : q.1.Prime ∧ 3 ≤ q.1 := by
  obtain ⟨_, _, hbin⟩ := mem_allPrimesOfBins_iff.mp hq
  have hmem := mem_oddPrimesInBin_iff.mp hbin
  exact ⟨hmem.2.2.1, by lia⟩

theorem allPrimesOfBins_cost_le {stepInv zBin : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ allPrimesOfBins stepInv zBin) :
    (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (stepInv : ℝ)) := by
  obtain ⟨_, _, hbin⟩ := mem_allPrimesOfBins_iff.mp hq
  exact (mem_oddPrimesInBin_iff.mp hbin).2.1

theorem allPrimesOfBins_le_exp {stepInv zBin : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ allPrimesOfBins stepInv zBin) :
    (q.1 : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ)) := by
  obtain ⟨_, hq2, _⟩ := mem_allPrimesOfBins_iff.mp hq
  refine (allPrimesOfBins_cost_le hq).trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq2) (Nat.cast_nonneg _)

theorem allPrimesOfBins_nodup (stepInv zBin : ℕ) :
    ((allPrimesOfBins stepInv zBin).map Prod.fst).Nodup := by
  induction zBin with
  | zero => simp [allPrimesOfBins]
  | succ k ih =>
    unfold allPrimesOfBins
    rw [List.map_append, List.nodup_append]
    refine ⟨binPrimeList_nodup_fst stepInv (k + 1), ih, ?_⟩
    intro p hp1 p2 hp2 heq
    subst heq
    rcases List.mem_map.mp hp1 with ⟨q1, hq1, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨q2, hq2, hqeq⟩
    have h1 := mem_oddPrimesInBin_iff.mp (mem_binPrimeList_iff.mp hq1).1
    have h2m := mem_allPrimesOfBins_iff.mp hq2
    have h2 := mem_oddPrimesInBin_iff.mp h2m.2.2
    rw [hqeq] at h2
    have hhi_le_lo : binHi stepInv q2.2 ≤ binLo stepInv (k + 1) := by
      unfold binHi binLo
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2m.2.1) (Nat.cast_nonneg _)
    have hexp_le : Real.exp (binHi stepInv q2.2) ≤ Real.exp (binLo stepInv (k + 1)) :=
      Real.exp_le_exp.mpr hhi_le_lo
    linarith [h1.1, h2.2.1]

theorem allPrimesOfBins_maxCost (stepInv zBin : ℕ) :
    maxPrimeCost (allPrimesOfBins stepInv zBin) ≤ zBin := by
  cases h : allPrimesOfBins stepInv zBin with
  | nil => simp [maxPrimeCost]
  | cons a rest =>
    simp only [maxPrimeCost]
    exact (mem_allPrimesOfBins_iff.mp (h ▸ List.mem_cons_self)).2.1

theorem mem_allPrimesOfBins_map_fst_iff {stepInv zBin r : ℕ} (hsi : 0 < stepInv) :
    r ∈ (allPrimesOfBins stepInv zBin).map Prod.fst ↔
      r.Prime ∧ Odd r ∧ (r : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ)) := by
  constructor
  · intro hr
    rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
    obtain ⟨_, _, hbin⟩ := mem_allPrimesOfBins_iff.mp hq
    have hm := mem_oddPrimesInBin_iff.mp hbin
    exact ⟨hm.2.2.1, hm.2.2.1.odd_of_ne_two (by lia), allPrimesOfBins_le_exp hq⟩
  · rintro ⟨hrP, hrOdd, hrLe⟩
    have hr3 : 3 ≤ r := by
      have h2 := hrP.two_le
      have hne2 : r ≠ 2 := fun h => by subst h; rcases hrOdd with ⟨t, ht⟩; lia
      lia
    have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
    have hrR_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by lia)
    have hlog_pos : 0 < Real.log (r : ℝ) := Real.log_pos hrR_gt1
    have hlog_le : Real.log (r : ℝ) ≤ (zBin : ℝ) / (stepInv : ℝ) :=
      (Real.log_le_iff_le_exp (by linarith)).mpr hrLe
    set x : ℝ := Real.log (r : ℝ) * (stepInv : ℝ)
    have hx_pos : 0 < x := mul_pos hlog_pos hsiR
    have hx_le : x ≤ (zBin : ℝ) := (le_div_iff₀ hsiR).mp hlog_le
    set j : ℕ := Nat.ceil x
    have hj_ge1 : 1 ≤ j := by
      have : 0 < j := Nat.ceil_pos.mpr hx_pos
      lia
    have hj_le : j ≤ zBin := Nat.ceil_le.mpr hx_le
    have hlo_lt : binLo stepInv j < Real.log (r : ℝ) := by
      unfold binLo
      rw [div_lt_iff₀ hsiR]
      have hlt : ((j - 1 : ℕ) : ℝ) < x := by
        have h1 : j - 1 < j := by lia
        by_contra hge; push Not at hge
        have hcle := Nat.ceil_le.mpr hge
        lia
      exact hlt
    have hle_hi : Real.log (r : ℝ) ≤ binHi stepInv j := by
      unfold binHi
      rw [le_div_iff₀ hsiR]
      exact Nat.le_ceil x
    have hbin : r ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) := by
      rw [mem_oddPrimesInBin_iff]
      refine ⟨?_, ?_, hrP, by lia⟩
      · exact (Real.lt_log_iff_exp_lt (by linarith)).mp hlo_lt
      · exact (Real.log_le_iff_le_exp (by linarith)).mp hle_hi
    exact List.mem_map.mpr ⟨(r, j), mem_allPrimesOfBins_iff.mpr ⟨hj_ge1, hj_le, hbin⟩, rfl⟩

theorem allPrimesOfBins_cover {stepInv zBin N : ℕ} (hsi : 0 < stepInv) (heven : Even N) :
    ∀ r : ℕ, r.Prime → ¬ r ∣ N →
      ((r : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ)) ↔
        r ∈ (allPrimesOfBins stepInv zBin).map Prod.fst) := by
  intro r hrP hrnd
  have hrOdd : Odd r := by
    have hne2 : r ≠ 2 := fun h2 => hrnd (h2 ▸ even_iff_two_dvd.mp heven)
    exact hrP.odd_of_ne_two hne2
  rw [mem_allPrimesOfBins_map_fst_iff hsi]
  exact ⟨fun h => ⟨hrP, hrOdd, h⟩, fun h => h.2.2⟩

/-- **Exact Pigeonhole Equivalence with `oddPrimes52` (`allPrimesOfBins_eq_oddPrimes52`)**:
    whenever `m := (allPrimesOfBins stepInv zBin).length ≤ 52`, the first `m` primes of `oddPrimes52`
    enumerate the EXACT set of all odd primes `≤ exp(zBin / stepInv)`! -/
theorem allPrimesOfBins_eq_oddPrimes52 {stepInv zBin : ℕ} (hsi : 0 < stepInv)
    (hm : (allPrimesOfBins stepInv zBin).length ≤ 52) :
    let m := (allPrimesOfBins stepInv zBin).length
    let Z := Real.exp ((zBin : ℝ) / (stepInv : ℝ))
    (∀ i < m, (oddPrimes52.getD i 3 : ℝ) ≤ Z) ∧
    (∀ r : ℕ, r.Prime → Odd r → ((r : ℝ) ≤ Z ↔ ∃ i < m, oddPrimes52.getD i 3 = r)) := by
  intro m Z
  set S : Finset ℕ := ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset
  have hS_card : S.card = m := by
    rw [List.toFinset_card_of_nodup (allPrimesOfBins_nodup stepInv zBin), List.length_map]
  have hS_mem : ∀ r : ℕ, r ∈ S ↔ r.Prime ∧ Odd r ∧ (r : ℝ) ≤ Z := fun r => by
    simp only [S, Z, List.mem_toFinset, mem_allPrimesOfBins_map_fst_iff hsi]
  -- Every prime in `oddPrimes52.take m` is `≤ Z`!
  have htake_le : ∀ i < m, (oddPrimes52.getD i 3 : ℝ) ≤ Z := by
    intro i hi
    by_contra hgt; push Not at hgt
    -- Then EVERY `r ∈ S` satisfies `r < oddPrimes52.getD i 3 ≤ 241`, so `S ⊆ {p_0, ..., p_{i-1}}`!
    have hi52 : i < 52 := lt_of_lt_of_le hi hm
    have hpi_le241 : oddPrimes52.getD i 3 ≤ 241 := by
      have hchk : oddPrimes52.all (fun p => Nat.ble p 241) = true := by decide +kernel
      have hltL : i < oddPrimes52.length := by rw [oddPrimes52_length]; exact hi52
      have hmem : oddPrimes52.getD i 3 ∈ oddPrimes52 := by
        rw [List.getD_eq_getElem _ _ hltL]; exact List.getElem_mem hltL
      exact Nat.ble_eq.mp (List.all_eq_true.mp hchk _ hmem)
    have hsub : S ⊆ (Finset.range i).image (fun k => oddPrimes52.getD k 3) := by
      intro r hr
      obtain ⟨hrP, hrOdd, hrZ⟩ := (hS_mem r).mp hr
      have hr_lt : r < oddPrimes52.getD i 3 := by exact_mod_cast lt_of_le_of_lt hrZ hgt
      have hr3 : 3 ≤ r := by
        have hne2 : r ≠ 2 := fun h => by subst h; rcases hrOdd with ⟨t, ht⟩; lia
        have := hrP.two_le; lia
      have hr_in : r ∈ oddPrimes52 := oddPrimes52_complete_le_241 r (by lia) hrP hr3
      rcases List.mem_iff_getElem.mp hr_in with ⟨k, hkL, hrk⟩
      have hk52 : k < 52 := by rw [oddPrimes52_length] at hkL; exact hkL
      have hget : oddPrimes52.getD k 3 = r := by rw [List.getD_eq_getElem _ _ hkL]; exact hrk
      have hki : k < i := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · lia
        · have := oddPrimes52_getD_strictMono hlt hk52; lia
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hki, hget⟩
    have hcard_le : S.card ≤ i :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    lia
  refine ⟨htake_le, fun r hrP hrOdd => ?_⟩
  constructor
  · intro hrZ
    -- Show `S = (Finset.range m).image (oddPrimes52.getD · 3)` by subset + equal cardinality!
    set T : Finset ℕ := (Finset.range m).image (fun k => oddPrimes52.getD k 3)
    have hT_sub : T ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      have hk52 : k < 52 := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
      obtain ⟨hpP, hp3⟩ := oddPrimes52_getD_prime_ge3 hk52
      exact (hS_mem _).mpr ⟨hpP, hpP.odd_of_ne_two (by lia), htake_le k (Finset.mem_range.mp hk)⟩
    have hT_card : T.card = m := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb heq
        by_contra hne
        exact oddPrimes52_getD_inj (lt_of_lt_of_le (Finset.mem_range.mp ha) hm)
          (lt_of_lt_of_le (Finset.mem_range.mp hb) hm) hne heq
    have hTS : T = S := Finset.eq_of_subset_of_card_le hT_sub (by lia)
    have hrT : r ∈ T := hTS ▸ (hS_mem r).mpr ⟨hrP, hrOdd, hrZ⟩
    rcases Finset.mem_image.mp hrT with ⟨k, hk, hkr⟩
    exact ⟨k, Finset.mem_range.mp hk, hkr⟩
  · rintro ⟨i, hi, rfl⟩
    exact htake_le i hi

/-! ## Section 2: `PrimeBin18Valid`, `computeVolLo18`, `binElemCoeffs18`, -/

/-- Exact validity specification of a high-precision (`10^28` gap/survival, `10^18` count)
    prime-bin enclosure `PrimeBin18`. -/
structure PrimeBin18Valid (stepInv j : ℕ) (b : PrimeBin18) : Prop where
  hSmallNodup : b.smallPrimes.Nodup
  hSmallSub   : ∀ p ∈ b.smallPrimes, p ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j)
  hRestCount  : SciHi18.MemUpper
    ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset).card : ℝ)
    b.restCountHi
  hRestMass   :
    (∑ p ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset,
      (1 : ℝ) / ((p : ℝ) - 1)) ≤ (b.restMassHi : ℝ) / (S28 : ℝ)
  hRestMassNN : 0 ≤ b.restMassHi
  hSurvPos    : 0 < b.survLo18
  hSurvLe     : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)

/-- Exact product lower bound:
    `computeVolLo18 bins18 zBin / 10^18 ≤ ∏_{j=1}^{zBin} oddPrimeBinSurvival j`.
    Survival-only form: only positivity of `survLo18` and its lower bound against
    `oddPrimeBinSurvival` are assumed. -/
theorem computeVolLo18_le_prod_survival_of_surv {stepInv zBin : ℕ} {bins18 : ℕ → PrimeBin18}
    (hb : ∀ j, 1 ≤ j → j ≤ zBin →
      0 < (bins18 j).survLo18 ∧
      ((bins18 j).survLo18 : ℝ) / (S28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) :
    (computeVolLo18 bins18 zBin : ℝ) / (OrdS18 : ℝ) ≤
      ∏ j ∈ Finset.Ico 1 (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
  have hgo : ∀ (rem start : ℕ) (acc : ℤ),
      1 ≤ start → start + rem = zBin + 1 → 0 ≤ acc →
      ((computeVolLo18.go bins18 rem start acc : ℝ) / (OrdS18 : ℝ)) ≤
        ((acc : ℝ) / (S28 : ℝ)) *
          ∏ j ∈ Finset.Ico start (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc _ hst _
      have hIco : Finset.Ico start (zBin + 1) = ∅ := Finset.Ico_eq_empty (by lia)
      simp only [computeVolLo18.go, hIco, Finset.prod_empty, mul_one]
      have hed : ((acc / SCALE : ℤ) : ℝ) * (SCALE : ℝ) ≤ (acc : ℝ) := by
        exact_mod_cast ediv_mul_le_self acc SCALE_pos
      have hmul : (S28 : ℝ) = (SCALE : ℝ) * (OrdS18 : ℝ) := by exact_mod_cast S28_eq_SCALE_mul_S18
      rw [hmul, div_le_div_iff₀ S18_real_pos (mul_pos SCALE_real_pos S18_real_pos)]
      have hstep := mul_le_mul_of_nonneg_right hed S18_real_pos.le
      linarith
    | succ r ih =>
      intro start acc hst1 hst hacc0
      unfold computeVolLo18.go
      have hst_le : start ≤ zBin := by lia
      have hv := hb start hst1 hst_le
      have hnext0 : 0 ≤ (acc * (bins18 start).survLo18) / S28 :=
        Int.ediv_nonneg (mul_nonneg hacc0 hv.1.le) S28_pos.le
      have hrec := ih (start + 1) ((acc * (bins18 start).survLo18) / S28) (by lia) (by lia) hnext0
      have hIco : Finset.Ico start (zBin + 1) = insert start (Finset.Ico (start + 1) (zBin + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
      rw [hIco, Finset.prod_insert (by simp)]
      have hstep : (((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) / (S28 : ℝ) ≤
          ((acc : ℝ) / (S28 : ℝ)) * oddPrimeBinSurvival (binLo stepInv start) (binHi stepInv start) := by
        have hed : (((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) * (S28 : ℝ) ≤
            (acc : ℝ) * ((bins18 start).survLo18 : ℝ) := by
          exact_mod_cast ediv_mul_le_self (acc * (bins18 start).survLo18) S28_pos
        have h1 : (((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) / (S28 : ℝ) ≤
            ((acc : ℝ) / (S28 : ℝ)) * (((bins18 start).survLo18 : ℝ) / (S28 : ℝ)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ S28_real_pos (mul_pos S28_real_pos S28_real_pos)]
          have hm := mul_le_mul_of_nonneg_right hed S28_real_pos.le
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hv.2
          (div_nonneg (by exact_mod_cast hacc0) S28_real_pos.le))
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (start + 1) (zBin + 1),
          oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) :=
        Finset.prod_nonneg fun j hj => by
          have hvj := hb j (by have := (Finset.mem_Ico.mp hj).1; lia) (by have := (Finset.mem_Ico.mp hj).2; lia)
          exact le_trans (div_nonneg (by exact_mod_cast hvj.1.le) S28_real_pos.le) hvj.2
      calc ((computeVolLo18.go bins18 r (start + 1) ((acc * (bins18 start).survLo18) / S28) : ℝ) / (OrdS18 : ℝ))
          ≤ ((((acc * (bins18 start).survLo18) / S28 : ℤ) : ℝ) / (S28 : ℝ)) *
              ∏ j ∈ Finset.Ico (start + 1) (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := hrec
        _ ≤ (((acc : ℝ) / (S28 : ℝ)) * oddPrimeBinSurvival (binLo stepInv start) (binHi stepInv start)) *
              ∏ j ∈ Finset.Ico (start + 1) (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) :=
            mul_le_mul_of_nonneg_right hstep hprod_nn
        _ = ((acc : ℝ) / (S28 : ℝ)) * (oddPrimeBinSurvival (binLo stepInv start) (binHi stepInv start) *
              ∏ j ∈ Finset.Ico (start + 1) (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) := by ring
  have h1 := hgo zBin 1 S28 le_rfl (by lia) S28_pos.le
  rw [div_self S28_real_pos.ne', one_mul] at h1
  exact h1

/-- Exact product lower bound:
    `computeVolLo18 bins18 zBin / 10^18 ≤ ∏_{j=1}^{zBin} oddPrimeBinSurvival j`. -/
theorem computeVolLo18_le_prod_survival {stepInv zBin : ℕ} {bins18 : ℕ → PrimeBin18}
    (hb : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) :
    (computeVolLo18 bins18 zBin : ℝ) / (OrdS18 : ℝ) ≤
      ∏ j ∈ Finset.Ico 1 (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) :=
  computeVolLo18_le_prod_survival_of_surv fun j h1 h2 => ⟨(hb j h1 h2).hSurvPos, (hb j h1 h2).hSurvLe⟩

/-- Exact product lower bound: `computeVolLo18 bins18 zBin / 10^18 ≤ ∏_{j=1}^{zBin} survival(j) ≤ V_N(Z)`!
    Survival-only form: only positivity of `survLo18` and its lower bound against
    `oddPrimeBinSurvival` are assumed. -/
theorem computeVolLo18_le_sieveVolume_of_surv {stepInv zBin N : ℕ} {bins18 : ℕ → PrimeBin18}
    (hsi : 0 < stepInv) (heven : Even N)
    (hb : ∀ j, 1 ≤ j → j ≤ zBin →
      0 < (bins18 j).survLo18 ∧
      ((bins18 j).survLo18 : ℝ) / (S28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) :
    (computeVolLo18 bins18 zBin : ℝ) / (OrdS18 : ℝ) ≤
      sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) := by
  refine le_trans (computeVolLo18_le_prod_survival_of_surv hb) ?_
  have hprod_all :
      (∏ j ∈ Finset.Ico 1 (zBin + 1), oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) =
      ∏ p ∈ ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 (zBin + 1)) : Set ℕ)
        (fun j => oddPrimesInBin (binLo stepInv j) (binHi stepInv j)) := by
      intro j1 hj1 j2 hj2 hne
      show Disjoint (oddPrimesInBin (binLo stepInv j1) (binHi stepInv j1))
        (oddPrimesInBin (binLo stepInv j2) (binHi stepInv j2))
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := mem_oddPrimesInBin_iff.mp hp1
      have h2 := mem_oddPrimesInBin_iff.mp hp2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : binHi stepInv j1 ≤ binLo stepInv j2 := by
          unfold binHi binLo; exact div_le_div_of_nonneg_right (by exact_mod_cast (show j1 ≤ j2 - 1 by lia)) (Nat.cast_nonneg _)
        linarith [Real.exp_le_exp.mpr hle, h1.2.1, h2.1]
      · have hle : binHi stepInv j2 ≤ binLo stepInv j1 := by
          unfold binHi binLo; exact div_le_div_of_nonneg_right (by exact_mod_cast (show j2 ≤ j1 - 1 by lia)) (Nat.cast_nonneg _)
        linarith [Real.exp_le_exp.mpr hle, h2.2.1, h1.1]
    have hbiU : (Finset.Ico 1 (zBin + 1)).biUnion (fun j => oddPrimesInBin (binLo stepInv j) (binHi stepInv j)) =
        ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Ico, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, hp⟩
        exact ⟨(p, j), mem_allPrimesOfBins_iff.mpr ⟨hj1, by lia, hp⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨h1, h2, hp⟩ := mem_allPrimesOfBins_iff.mp hq
        exact ⟨q.2, ⟨h1, by lia⟩, hp⟩
    rw [← hbiU, Finset.prod_biUnion hdisj]
    rfl
  rw [hprod_all]
  -- `sieveVolume N Z` is the product over the subset `p ∤ N`, and every factor is in `(0, 1]`!
  unfold sieveVolume
  set Z := Real.exp ((zBin : ℝ) / (stepInv : ℝ))
  set S_all := ((allPrimesOfBins stepInv zBin).map Prod.fst).toFinset
  set S_N := (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  have hsub : S_N ⊆ S_all := by
    intro p hp
    simp only [S_N, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp
    have hZ_nn : 0 ≤ Z := (Real.exp_pos _).le
    have hpZ : (p : ℝ) ≤ Z := (Nat.le_floor_iff hZ_nn).mp hp.1
    exact List.mem_toFinset.mpr ((allPrimesOfBins_cover hsi heven p hp.2.1 hp.2.2).mp hpZ)
  have hsplit : (∏ p ∈ S_all \ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) =
      ∏ p ∈ S_all, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_sdiff hsub
  have hsdiff_le1 : (∏ p ∈ S_all \ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤ 1 := by
    have hprod_le : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ 1) → ∏ p ∈ s, f p ≤ 1 := by
      intro s f; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro h0 h1; rw [Finset.prod_insert ha]
        have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
        calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul (h1 a (Finset.mem_insert_self a s)) hs1 hs0 zero_le_one
          _ = 1 := one_mul 1
    refine hprod_le _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp_mem := (mem_allPrimesOfBins_map_fst_iff hsi).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hne2 : p ≠ 2 := fun h => by subst h; rcases hp_mem.2.1 with ⟨t, ht⟩; lia
        exact_mod_cast (show 3 ≤ p by have := hp_mem.1.two_le; lia)
      have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · have hp_mem := (mem_allPrimesOfBins_map_fst_iff hsi).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hne2 : p ≠ 2 := fun h => by subst h; rcases hp_mem.2.1 with ⟨t, ht⟩; lia
        exact_mod_cast (show 3 ≤ p by have := hp_mem.1.two_le; lia)
      have hinv : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
  have hSN_nn : 0 ≤ ∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
    (sieveVolume_pos_of_even heven Z).le
  rw [← hsplit]
  calc (∏ p ∈ S_all \ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1)))
      ≤ 1 * (∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_right hsdiff_le1 hSN_nn
    _ = ∏ p ∈ S_N, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := one_mul _

/-- Exact product lower bound: `computeVolLo18 bins18 zBin / 10^18 ≤ ∏_{j=1}^{zBin} survival(j) ≤ V_N(Z)`! -/
theorem computeVolLo18_le_sieveVolume {stepInv zBin N : ℕ} {bins18 : ℕ → PrimeBin18}
    (hsi : 0 < stepInv) (heven : Even N)
    (hb : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) :
    (computeVolLo18 bins18 zBin : ℝ) / (OrdS18 : ℝ) ≤
      sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) :=
  computeVolLo18_le_sieveVolume_of_surv hsi heven fun j h1 h2 =>
    ⟨(hb j h1 h2).hSurvPos, (hb j h1 h2).hSurvLe⟩

end BuchstabSwitchingK2.FiniteSlabs
