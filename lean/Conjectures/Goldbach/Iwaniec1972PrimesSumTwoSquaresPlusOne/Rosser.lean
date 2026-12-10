import Mathlib

/- Adapted from the Rosser weights in CombinatorialSieve by lixiang90,
   AnalyticNumberTheory formalization, Apache-2.0. -/
noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius Classical
namespace IwaniecShift.Rosser

/-- Global upper sieve weights: `∑_{d ∣ n} λ⁺_d ≥ 1_{n = 1}` for all `n : ℕ`. -/
def UpperSieveWeights (lam : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, lam d

/-- Global lower sieve weights: `∑_{d ∣ n} λ⁻_d ≤ 1_{n = 1}` for all `n : ℕ`. -/
def LowerSieveWeights (lam : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, lam d ≤ (if n = 1 then (1 : ℝ) else 0)

/-- Descending list of prime factors of `d : ℕ`: `[p_1, p_2, ..., p_r]` with `p_1 > ... > p_r`. -/
def descPrimeList (d : ℕ) : List ℕ :=
  (d.primeFactors.sort (· ≤ ·)).reverse

/-- `descPrimeList 1 = []`. -/
@[simp]
theorem descPrimeList_one : descPrimeList 1 = [] := by
  simp [descPrimeList]

/-- Membership in `descPrimeList d` coincides with membership in `d.primeFactors`. -/
theorem mem_descPrimeList_iff {d p : ℕ} : p ∈ descPrimeList d ↔ p ∈ d.primeFactors := by
  simp [descPrimeList, List.mem_reverse, Finset.mem_sort]

/-- Every element of `descPrimeList d` is prime. -/
theorem prime_of_mem_descPrimeList {d p : ℕ} (hp : p ∈ descPrimeList d) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_descPrimeList_iff.mp hp)

/-- `descPrimeList d` has no duplicates. -/
theorem descPrimeList_nodup (d : ℕ) : (descPrimeList d).Nodup := by
  unfold descPrimeList
  exact List.nodup_reverse.mpr (Finset.sort_nodup _ _)

/-- `descPrimeList d` is strictly decreasing (`Pairwise (· > ·)`). -/
theorem descPrimeList_pairwise_gt (d : ℕ) : (descPrimeList d).Pairwise (· > ·) := by
  have hsorted : (d.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnodup : (d.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hlt : (d.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    intro i j hi hj hij
    have hle := hsorted i j hi hj hij
    have hne : (d.primeFactors.sort (· ≤ ·))[i] ≠ (d.primeFactors.sort (· ≤ ·))[j] :=
      hnodup.getElem_inj_iff.ne.mpr (Nat.ne_of_lt hij)
    exact lt_of_le_of_ne hle hne
  simpa [descPrimeList] using List.pairwise_reverse.mpr hlt

/-- For squarefree `d`, `(descPrimeList d).prod = d`. -/
theorem prod_descPrimeList_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (descPrimeList d).prod = d := by
  unfold descPrimeList
  rw [List.prod_reverse, ← Multiset.prod_coe, Finset.sort_eq]
  simpa using Nat.prod_primeFactors_of_squarefree hd

/-- Prepending a prime strictly larger than all elements of `e.primeFactors` gives
`descPrimeList (p * e) = p :: descPrimeList e`. -/
theorem descPrimeList_mul_of_gt {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hlt : ∀ q ∈ e.primeFactors, q < p) :
    descPrimeList (p * e) = p :: descPrimeList e := by
  have hcop : p.Coprime e := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hpe
    have hmem : p ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpe, he⟩
    exact (hlt p hmem).false
  have hpf : (p * e).primeFactors = insert p e.primeFactors := by
    rw [Nat.Coprime.primeFactors_mul hcop, Nat.Prime.primeFactors hp]
    ext q
    simp [Finset.mem_insert]
  have hp_not_mem : p ∉ e.primeFactors := fun h => (hlt p h).false
  have hperm : (descPrimeList (p * e)).Perm (p :: descPrimeList e) := by
    rw [List.perm_iff_count]
    intro q
    have hn1 := descPrimeList_nodup (p * e)
    have hn2 : (p :: descPrimeList e).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hp_not_mem (mem_descPrimeList_iff.mp h), descPrimeList_nodup e⟩
    rw [hn1.count, hn2.count]
    by_cases hq : q ∈ descPrimeList (p * e)
    · have hq2 : q ∈ p :: descPrimeList e := by
        rw [mem_descPrimeList_iff, hpf, Finset.mem_insert] at hq
        rw [List.mem_cons, mem_descPrimeList_iff]
        exact hq
      simp [hq, hq2]
    · have hq2 : q ∉ p :: descPrimeList e := by
        rw [mem_descPrimeList_iff, hpf, Finset.mem_insert] at hq
        rw [List.mem_cons, mem_descPrimeList_iff]
        exact hq
      simp [hq, hq2]
  have hp_gt : (p :: descPrimeList e).Pairwise (· > ·) := by
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, descPrimeList_pairwise_gt e⟩
    exact hlt q (mem_descPrimeList_iff.mp hq)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (lt_asymm h2))
    (descPrimeList_pairwise_gt (p * e)) hp_gt

mutual
/-- Mutual recursive upper-sieve truncation condition on a descending prime list `L`:
`rosserCondPlus C [p_1, p_2, ...]` checks `C [p_1]`, `C [p_1, p_2, p_3]`, etc. -/
def rosserCondPlus (C : List ℕ → Prop) : List ℕ → Prop
  | [] => True
  | p :: t => C [p] ∧ rosserCondMinus (fun u => C (p :: u)) t
termination_by L => L.length

/-- Mutual recursive lower-sieve truncation condition on a descending prime list `L`:
`rosserCondMinus C [p_1, p_2, ...]` checks `C [p_1, p_2]`, `C [p_1, p_2, p_3, p_4]`, etc. -/
def rosserCondMinus (C : List ℕ → Prop) : List ℕ → Prop
  | [] => True
  | p :: t => rosserCondPlus (fun u => C (p :: u)) t
termination_by L => L.length
end

/-- Equivalence between `rosserCondPlus C L` and checking `C (L.take j)` at all odd `j ≤ L.length`,
and simultaneously for `rosserCondMinus C L` at all even `2 ≤ j ≤ L.length`. -/
theorem rosserCond_iff_prefixes :
    ∀ (L : List ℕ) (C : List ℕ → Prop),
      (rosserCondPlus C L ↔ ∀ j : ℕ, Odd j → j ≤ L.length → C (L.take j)) ∧
      (rosserCondMinus C L ↔ ∀ j : ℕ, Even j → 2 ≤ j → j ≤ L.length → C (L.take j))
  | [], C => by
      constructor
      · simp only [rosserCondPlus, List.length_nil, true_iff]
        intro j hj hlen
        have hj0 : j = 0 := Nat.le_zero.mp hlen
        subst hj0
        exact absurd hj (by decide)
      · simp only [rosserCondMinus, List.length_nil]
        constructor
        · intro _ j _ h2 hlen
          omega
        · intro _
          trivial
  | p :: t, C => by
      have ih := rosserCond_iff_prefixes t (fun u => C (p :: u))
      refine ⟨?_, ?_⟩
      · simp only [rosserCondPlus, List.length_cons, ih.2]
        constructor
        · rintro ⟨hp, ht⟩ j hj hlen
          rcases j with _ | j
          · exact absurd hj (by decide)
          · rcases j with _ | k
            · simpa using hp
            · have heven : Even (k + 1) := by
                rw [Nat.odd_iff] at hj
                rw [Nat.even_iff]
                omega
              rcases heven with ⟨m, hm⟩
              have hk2 : 2 ≤ k + 1 := by omega
              have hkt : k + 1 ≤ t.length := by omega
              exact ht (k + 1) ⟨m, hm⟩ hk2 hkt
        · intro hall
          refine ⟨by simpa using hall 1 (by decide) (by omega), fun j hev hj2 hjt => ?_⟩
          have hodd : Odd (j + 1) := hev.add_one
          simpa [List.take_succ_cons] using hall (j + 1) hodd (by omega)
      · simp only [rosserCondMinus, List.length_cons, ih.1]
        constructor
        · intro ht j hev hj2 hlen
          rcases j with _ | k
          · omega
          · have hodd : Odd k := by
              rw [Nat.even_iff] at hev
              rw [Nat.odd_iff]
              omega
            simpa [List.take_succ_cons] using ht k hodd (by omega)
        · intro hall j hj hjt
          have hev : Even (j + 1) := hj.add_one
          rcases hj with ⟨m, hm⟩
          have hj2 : 2 ≤ j + 1 := by omega
          simpa [List.take_succ_cons] using hall (j + 1) hev hj2 (by omega)

private lemma sum_map_sublists_cons_aux (p : ℕ) (f : List ℕ → ℝ) :
    ∀ (l : List (List ℕ)),
      ((l.flatMap (fun x => [x, p :: x])).map f).sum =
        (l.map f).sum + (l.map (fun d => f (p :: d))).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.sum_cons, sum_map_sublists_cons_aux p f xs]
      ring

/-- Split the sum over sublists according to whether the first entry is selected. -/
theorem sum_sublists_cons (p : ℕ) (L : List ℕ) (f : List ℕ → ℝ) :
    ((p::L).sublists.map f).sum=(L.sublists.map f).sum+(L.sublists.map (fun d => f (p::d))).sum := by
  rw [List.sublists_cons]
  exact sum_map_sublists_cons_aux p f L.sublists

private lemma sum_sublists_rosserCond :
    ∀ (L : List ℕ) (C : List ℕ → Prop), L ≠ [] →
      (0 : ℝ) ≤ (L.sublists.map (fun d =>
          (-1 : ℝ) ^ d.length * (if rosserCondPlus C d then (1 : ℝ) else 0))).sum ∧
      (L.sublists.map (fun d =>
          (-1 : ℝ) ^ d.length * (if rosserCondMinus C d then (1 : ℝ) else 0))).sum ≤ (0 : ℝ)
  | [], _, hne => absurd rfl hne
  | [p], C, _ => by
      have hsub : ([p] : List ℕ).sublists = [[], [p]] := by
        rw [List.sublists_cons, List.sublists_nil]
        rfl
      rw [hsub]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_nil, List.length_cons, pow_zero, one_mul,
        rosserCondPlus, rosserCondMinus, and_true, ↓reduceIte, add_zero]
      refine ⟨?_, by norm_num⟩
      split_ifs <;> norm_num
  | p :: q :: t, C, _ => by
      have htne : q :: t ≠ [] := List.cons_ne_nil _ _
      have ih_self := sum_sublists_rosserCond (q :: t) C htne
      have ih_shift := sum_sublists_rosserCond (q :: t) (fun u => C (p :: u)) htne
      have hsplit : ∀ (f : List ℕ → ℝ),
          ((p :: q :: t).sublists.map f).sum =
            ((q :: t).sublists.map f).sum + ((q :: t).sublists.map (fun d => f (p :: d))).sum := by
        intro f
        rw [List.sublists_cons]
        exact sum_map_sublists_cons_aux p f (q :: t).sublists
      refine ⟨?_, ?_⟩
      · rw [hsplit]
        have h2 : ((q :: t).sublists.map (fun d =>
            (-1 : ℝ) ^ (p :: d).length *
              (if rosserCondPlus C (p :: d) then (1 : ℝ) else 0))).sum =
            -(if C [p] then ((q :: t).sublists.map (fun d =>
              (-1 : ℝ) ^ d.length *
                (if rosserCondMinus (fun u => C (p :: u)) d then (1 : ℝ) else 0))).sum else 0) := by
          by_cases hCp : C [p]
          · simp only [hCp, ↓reduceIte, rosserCondPlus, true_and, List.length_cons, pow_succ]
            clear ih_self ih_shift hsplit
            induction (q :: t).sublists with
            | nil => simp
            | cons d ds ih =>
                simp only [List.map_cons, List.sum_cons] at ih ⊢
                rw [ih]
                ring
          · simp only [hCp, ↓reduceIte, rosserCondPlus, false_and]
            clear ih_self ih_shift hsplit
            induction (q :: t).sublists with
            | nil => simp
            | cons d ds ih =>
                simp only [List.map_cons, List.sum_cons, mul_zero, zero_add] at ih ⊢
                exact ih
        rw [h2]
        by_cases hCp : C [p]
        · simp only [hCp, ↓reduceIte]
          linarith [ih_self.1, ih_shift.2]
        · simp only [hCp, ↓reduceIte, neg_zero, add_zero]
          exact ih_self.1
      · rw [hsplit]
        have h2 : ((q :: t).sublists.map (fun d =>
            (-1 : ℝ) ^ (p :: d).length *
              (if rosserCondMinus C (p :: d) then (1 : ℝ) else 0))).sum =
            -((q :: t).sublists.map (fun d =>
              (-1 : ℝ) ^ d.length *
                (if rosserCondPlus (fun u => C (p :: u)) d then (1 : ℝ) else 0))).sum := by
          simp only [rosserCondMinus, List.length_cons, pow_succ]
          clear ih_self ih_shift hsplit
          induction (q :: t).sublists with
          | nil => simp
          | cons d ds ih =>
              simp only [List.map_cons, List.sum_cons] at ih ⊢
              rw [ih]
              ring
        rw [h2]
        linarith [ih_self.2, ih_shift.1]

/-- Rosser–Iwaniec upper sieve weights associated with a predicate on initial segments `C : List ℕ → Prop`
applied to the descending prime factorization `descPrimeList d`. -/
def rosserWeightsPlus (C : List ℕ → Prop) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d ≠ 0 ∧ rosserCondPlus C (descPrimeList d) then (μ d : ℝ) else 0

/-- Rosser–Iwaniec lower sieve weights associated with a predicate on initial segments `C : List ℕ → Prop`
applied to the descending prime factorization `descPrimeList d`. -/
def rosserWeightsMinus (C : List ℕ → Prop) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d ≠ 0 ∧ rosserCondMinus C (descPrimeList d) then (μ d : ℝ) else 0

/-- At `d = 1`, `rosserWeightsPlus C 1 = 1`. -/
@[simp]
theorem rosserWeightsPlus_one (C : List ℕ → Prop) : rosserWeightsPlus C 1 = 1 := by
  simp [rosserWeightsPlus, rosserCondPlus]

/-- At `d = 1`, `rosserWeightsMinus C 1 = 1`. -/
@[simp]
theorem rosserWeightsMinus_one (C : List ℕ → Prop) : rosserWeightsMinus C 1 = 1 := by
  simp [rosserWeightsMinus, rosserCondMinus]

/-- `|rosserWeightsPlus C d| ≤ 1` for all `d : ℕ`. -/
theorem abs_rosserWeightsPlus_le_one (C : List ℕ → Prop) (d : ℕ) :
    |rosserWeightsPlus C d| ≤ 1 := by
  unfold rosserWeightsPlus
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · norm_num

/-- `|rosserWeightsMinus C d| ≤ 1` for all `d : ℕ`. -/
theorem abs_rosserWeightsMinus_le_one (C : List ℕ → Prop) (d : ℕ) :
    |rosserWeightsMinus C d| ≤ 1 := by
  unfold rosserWeightsMinus
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · norm_num

private lemma primeFactors_list_prod :
    ∀ {s : List ℕ}, s.Nodup → (∀ p ∈ s, p.Prime) → s.prod.primeFactors = s.toFinset
  | [], _, _ => by simp
  | a :: t, hnd, hp => by
      have ha_prime : a.Prime := hp a (by simp)
      have ha_not : a ∉ t := (List.nodup_cons.mp hnd).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
      have ht_p : ∀ q ∈ t, q.Prime := fun q hq => hp q (by simp [hq])
      have ih := primeFactors_list_prod ht_nd ht_p
      have ht_nz : t.prod ≠ 0 := List.prod_ne_zero fun h0 => (ht_p 0 h0).ne_zero rfl
      have hcop : a.Coprime t.prod := by
        rw [Nat.Prime.coprime_iff_not_dvd ha_prime]
        intro hdvd
        have ha_mem : a ∈ t.prod.primeFactors := Nat.mem_primeFactors.mpr ⟨ha_prime, hdvd, ht_nz⟩
        rw [ih, List.mem_toFinset] at ha_mem
        exact ha_not ha_mem
      rw [List.prod_cons, Nat.Coprime.primeFactors_mul hcop, Nat.Prime.primeFactors ha_prime, ih]
      ext q
      simp [List.mem_toFinset]

/-- Sum over divisors of a squarefree integer by selecting ordered sublists of its prime factors. -/
theorem sum_divisors_eq_sum_sublists_of_squarefree {n : ℕ} (hn : Squarefree n)
    (f : List ℕ → ℝ) (g : ℕ → ℝ) (hfg : ∀ d : ℕ, d ∣ n → g d = f (descPrimeList d)) :
    ∑ d ∈ n.divisors, g d = ((descPrimeList n).sublists.map f).sum := by
  let L := descPrimeList n
  have hL_nodup : L.Nodup := descPrimeList_nodup n
  have hL_prime : ∀ p ∈ L, p.Prime := fun p hp => prime_of_mem_descPrimeList hp
  have hL_gt : L.Pairwise (· > ·) := descPrimeList_pairwise_gt n
  have hsub_nodup : ∀ s ∈ L.sublists, s.Nodup := fun s hs => hL_nodup.sublist (List.mem_sublists.mp hs)
  have hsub_gt : ∀ s ∈ L.sublists, s.Pairwise (· > ·) := fun s hs =>
    hL_gt.sublist (List.mem_sublists.mp hs)
  have hsub_prime : ∀ s ∈ L.sublists, ∀ p ∈ s, p.Prime := fun s hs p hp =>
    hL_prime p ((List.mem_sublists.mp hs).subset hp)
  have hdesc_sub : ∀ s ∈ L.sublists, descPrimeList s.prod = s := by
    intro s hs
    have hsp := hsub_prime s hs
    have hsn := hsub_nodup s hs
    have hsg := hsub_gt s hs
    have hpf : s.prod.primeFactors = s.toFinset := primeFactors_list_prod hsn hsp
    have hperm : (descPrimeList s.prod).Perm s := by
      rw [List.perm_iff_count]
      intro q
      rw [(descPrimeList_nodup s.prod).count, hsn.count]
      simp [mem_descPrimeList_iff, hpf, List.mem_toFinset]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (lt_asymm h2))
      (descPrimeList_pairwise_gt s.prod) hsg
  have hsum_sub : ((L.sublists.map f).sum) = ∑ s ∈ L.sublists.toFinset, f s := by
    have hnodup_sub : L.sublists.Nodup := List.nodup_sublists.mpr hL_nodup
    rw [← List.sum_toFinset _ hnodup_sub]
  rw [hsum_sub]
  symm
  refine Finset.sum_bij (fun s _ => s.prod) ?_ ?_ ?_ ?_
  · intro s hs
    have hs' := List.mem_toFinset.mp hs
    have hprod_dvd : s.prod ∣ n := by
      rw [← prod_descPrimeList_of_squarefree hn]
      exact (List.mem_sublists.mp hs').prod_dvd_prod
    exact Nat.mem_divisors.mpr ⟨hprod_dvd, hn.ne_zero⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs1' := List.mem_toFinset.mp hs₁
    have hs2' := List.mem_toFinset.mp hs₂
    rw [← hdesc_sub s₁ hs1', heq, hdesc_sub s₂ hs2']
  · intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hdsq : Squarefree d := hn.squarefree_of_dvd hdn
    have hsub_pf : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdn hn.ne_zero
    have hsub_list : List.Sublist (descPrimeList d) L := by
      have hsub_asc : List.Sublist (d.primeFactors.sort (· ≤ ·)) (n.primeFactors.sort (· ≤ ·)) := by
        refine List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (Finset.sort_nodup _ _)
          fun p hp => (Finset.mem_sort _).mpr (hsub_pf ((Finset.mem_sort _).mp hp)))
          (Finset.pairwise_sort _ _) (Finset.pairwise_sort _ _)
      exact List.reverse_sublist.mpr hsub_asc
    refine ⟨descPrimeList d, List.mem_toFinset.mpr (List.mem_sublists.mpr hsub_list),
      prod_descPrimeList_of_squarefree hdsq⟩
  · intro s hs
    have hs' := List.mem_toFinset.mp hs
    have hprod_dvd : s.prod ∣ n := by
      rw [← prod_descPrimeList_of_squarefree hn]
      exact (List.mem_sublists.mp hs').prod_dvd_prod
    rw [hfg s.prod hprod_dvd, hdesc_sub s hs']

private lemma sum_divisors_rosserWeights_general (C : List ℕ → Prop) {n : ℕ} (hn0 : n ≠ 0) :
    (∑ d ∈ n.divisors, rosserWeightsPlus C d =
      ∑ d ∈ (∏ p ∈ n.primeFactors, p).divisors, rosserWeightsPlus C d) ∧
    (∑ d ∈ n.divisors, rosserWeightsMinus C d =
      ∑ d ∈ (∏ p ∈ n.primeFactors, p).divisors, rosserWeightsMinus C d) := by
  let m := ∏ p ∈ n.primeFactors, p
  have hm_sq : Squarefree m := Nat.squarefree_prod_primeFactors n
  have hm_dvd : m ∣ n := Nat.prod_primeFactors_dvd n
  have hsub : m.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn0 hm_dvd
  constructor
  · refine (Finset.sum_subset hsub fun d hd hdm => ?_).symm
    have hd_not_sq : ¬ Squarefree d := by
      intro hd_sq
      apply hdm
      refine Nat.mem_divisors.mpr ⟨?_, hm_sq.ne_zero⟩
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      exact Finset.prod_dvd_prod_of_subset _ _ _
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn0)
    simp [rosserWeightsPlus, hd_not_sq]
  · refine (Finset.sum_subset hsub fun d hd hdm => ?_).symm
    have hd_not_sq : ¬ Squarefree d := by
      intro hd_sq
      apply hdm
      refine Nat.mem_divisors.mpr ⟨?_, hm_sq.ne_zero⟩
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      exact Finset.prod_dvd_prod_of_subset _ _ _
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn0)
    simp [rosserWeightsMinus, hd_not_sq]

/-- General Rosser–Iwaniec weights `rosserWeightsPlus C` are global `UpperSieveWeights`
for any truncation condition `C : List ℕ → Prop`. -/
theorem rosserWeightsPlus_isUpperSieveWeights (C : List ℕ → Prop) :
    UpperSieveWeights (rosserWeightsPlus C) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases hn1 : n = 1
  · subst hn1; simp
  simp only [hn1, ↓reduceIte]
  rw [(sum_divisors_rosserWeights_general C hn0).1]
  let m := ∏ p ∈ n.primeFactors, p
  have hm_sq : Squarefree m := Nat.squarefree_prod_primeFactors n
  have hm_pf : m.primeFactors = n.primeFactors := Nat.primeFactors_prod_primeFactors n
  have hm_ne1 : m ≠ 1 := by
    intro h1
    have hpf : n.primeFactors = ∅ := by rw [← hm_pf, h1, Nat.primeFactors_one]
    rw [Nat.primeFactors_eq_empty] at hpf
    rcases hpf with rfl | rfl <;> contradiction
  have hL_ne : descPrimeList m ≠ [] := by
    intro hnil
    have h1 : m = 1 := by
      rw [← prod_descPrimeList_of_squarefree hm_sq, hnil, List.prod_nil]
    exact hm_ne1 h1
  have hrew :
      ∑ d ∈ m.divisors, rosserWeightsPlus C d =
        ((descPrimeList m).sublists.map (fun L =>
          (-1 : ℝ) ^ L.length * (if rosserCondPlus C L then (1 : ℝ) else 0))).sum := by
    refine sum_divisors_eq_sum_sublists_of_squarefree hm_sq _ _ fun d hd => ?_
    have hdsq : Squarefree d := hm_sq.squarefree_of_dvd hd
    have hlen : (descPrimeList d).length = d.primeFactors.card := by
      simp [descPrimeList, Finset.length_sort]
    have hμ_prod : (μ d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
      calc
        (μ d : ℝ) = ((μ : ArithmeticFunction ℝ) d) := rfl
        _ = (μ : ArithmeticFunction ℝ) (∏ p ∈ d.primeFactors, p) := by
            rw [Nat.prod_primeFactors_of_squarefree hdsq]
        _ = ∏ p ∈ d.primeFactors, ((μ : ArithmeticFunction ℝ) p) :=
            (ArithmeticFunction.isMultiplicative_moebius.intCast.map_prod_of_subset_primeFactors
              d d.primeFactors subset_rfl)
        _ = ∏ _p ∈ d.primeFactors, (-1 : ℝ) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            simp [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
        _ = (-1 : ℝ) ^ d.primeFactors.card := by simp
    unfold rosserWeightsPlus
    by_cases hc : rosserCondPlus C (descPrimeList d)
    · split_ifs with h
      · simp [hμ_prod, hlen]
      · exact absurd ⟨hdsq, hdsq.ne_zero, hc⟩ h
    · split_ifs with h
      · exact absurd h.2.2 hc
      · simp
  rw [hrew]
  exact (sum_sublists_rosserCond (descPrimeList m) C hL_ne).1

/-- General Rosser–Iwaniec weights `rosserWeightsMinus C` are global `LowerSieveWeights`
for any truncation condition `C : List ℕ → Prop`. -/
theorem rosserWeightsMinus_isLowerSieveWeights (C : List ℕ → Prop) :
    LowerSieveWeights (rosserWeightsMinus C) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases hn1 : n = 1
  · subst hn1; simp
  simp only [hn1, ↓reduceIte]
  rw [(sum_divisors_rosserWeights_general C hn0).2]
  let m := ∏ p ∈ n.primeFactors, p
  have hm_sq : Squarefree m := Nat.squarefree_prod_primeFactors n
  have hm_pf : m.primeFactors = n.primeFactors := Nat.primeFactors_prod_primeFactors n
  have hm_ne1 : m ≠ 1 := by
    intro h1
    have hpf : n.primeFactors = ∅ := by rw [← hm_pf, h1, Nat.primeFactors_one]
    rw [Nat.primeFactors_eq_empty] at hpf
    rcases hpf with rfl | rfl <;> contradiction
  have hL_ne : descPrimeList m ≠ [] := by
    intro hnil
    have h1 : m = 1 := by
      rw [← prod_descPrimeList_of_squarefree hm_sq, hnil, List.prod_nil]
    exact hm_ne1 h1
  have hrew :
      ∑ d ∈ m.divisors, rosserWeightsMinus C d =
        ((descPrimeList m).sublists.map (fun L =>
          (-1 : ℝ) ^ L.length * (if rosserCondMinus C L then (1 : ℝ) else 0))).sum := by
    refine sum_divisors_eq_sum_sublists_of_squarefree hm_sq _ _ fun d hd => ?_
    have hdsq : Squarefree d := hm_sq.squarefree_of_dvd hd
    have hlen : (descPrimeList d).length = d.primeFactors.card := by
      simp [descPrimeList, Finset.length_sort]
    have hμ_prod : (μ d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
      calc
        (μ d : ℝ) = ((μ : ArithmeticFunction ℝ) d) := rfl
        _ = (μ : ArithmeticFunction ℝ) (∏ p ∈ d.primeFactors, p) := by
            rw [Nat.prod_primeFactors_of_squarefree hdsq]
        _ = ∏ p ∈ d.primeFactors, ((μ : ArithmeticFunction ℝ) p) :=
            (ArithmeticFunction.isMultiplicative_moebius.intCast.map_prod_of_subset_primeFactors
              d d.primeFactors subset_rfl)
        _ = ∏ _p ∈ d.primeFactors, (-1 : ℝ) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            simp [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
        _ = (-1 : ℝ) ^ d.primeFactors.card := by simp
    unfold rosserWeightsMinus
    by_cases hc : rosserCondMinus C (descPrimeList d)
    · split_ifs with h
      · simp [hμ_prod, hlen]
      · exact absurd ⟨hdsq, hdsq.ne_zero, hc⟩ h
    · split_ifs with h
      · exact absurd h.2.2 hc
      · simp
  rw [hrew]
  exact (sum_sublists_rosserCond (descPrimeList m) C hL_ne).2

/-- The Rosser–Iwaniec `β`-sieve truncation factor `D_β([p_1, ..., p_r]) = (p_1 * ... * p_r) * p_r^β`. -/
def rosserTruncationFactor (β : ℝ) (L : List ℕ) : ℝ :=
  (L.prod : ℝ) * ((L.getLastD 1 : ℕ) : ℝ) ^ β

/-- Rosser–Iwaniec upper `β`-sieve weights (`betaSieveUpper β y`) enforcing
`D_β(p_1 ... p_j) < y` at odd prefixes `j` of the descending prime factorization. -/
def betaSieveUpper (β y : ℝ) : ℕ → ℝ :=
  rosserWeightsPlus (fun L => rosserTruncationFactor β L < y)

/-- Rosser–Iwaniec lower `β`-sieve weights (`betaSieveLower β y`) enforcing
`D_β(p_1 ... p_j) < y` at even prefixes `j ≥ 2` of the descending prime factorization. -/
def betaSieveLower (β y : ℝ) : ℕ → ℝ :=
  rosserWeightsMinus (fun L => rosserTruncationFactor β L < y)

/-- `betaSieveUpper β y` is global `UpperSieveWeights`. -/
theorem betaSieveUpper_isUpperSieveWeights (β y : ℝ) :
    UpperSieveWeights (betaSieveUpper β y) :=
  rosserWeightsPlus_isUpperSieveWeights _

/-- `betaSieveLower β y` is global `LowerSieveWeights`. -/
theorem betaSieveLower_isLowerSieveWeights (β y : ℝ) :
    LowerSieveWeights (betaSieveLower β y) :=
  rosserWeightsMinus_isLowerSieveWeights _

private lemma getLastD_eq_getLast' :
    ∀ {L : List ℕ} (h : L ≠ []) (d : ℕ), L.getLastD d = L.getLast h
  | [], h, _ => absurd rfl h
  | [a], _, _ => rfl
  | _ :: b :: t, _, d => by
      simp [List.getLastD, List.getLast]

private lemma descPrimeList_take_last_mul_last {L : List ℕ} (hL : L.Pairwise (· > ·))
    (hlen : 2 ≤ L.length) :
    (L.take (L.length - 1)).prod * L.getLast (List.ne_nil_of_length_pos (by omega)) = L.prod ∧
      L.getLast (List.ne_nil_of_length_pos (by omega)) <
        (L.take (L.length - 1)).getLast (List.ne_nil_of_length_pos (by
          rw [List.length_take]; omega)) := by
  let r := L.length
  have hr2 : 2 ≤ r := hlen
  let p_last := L[r - 1]
  let p_prev := L[r - 2]
  have htake_eq : L.take (r - 1) ++ [p_last] = L := by
    have hdrop : L.drop (r - 1) = [p_last] := by
      rw [List.drop_eq_getElem_cons (by omega)]
      have hdrop_r : L.drop r = [] := List.drop_eq_nil_iff.mpr le_rfl
      rw [show r - 1 + 1 = r by omega, hdrop_r]
    have h := List.take_append_drop (r - 1) L
    rwa [hdrop] at h
  have hprod : (L.take (r - 1)).prod * p_last = L.prod := by
    conv_rhs => rw [← htake_eq, List.prod_append, List.prod_singleton]
  have hlast_L : L.getLast (List.ne_nil_of_length_pos (by omega)) = p_last :=
    List.getLast_eq_getElem _
  have htake_len : (L.take (r - 1)).length = r - 1 := by
    rw [List.length_take]; omega
  have hlast_take :
      (L.take (r - 1)).getLast (List.ne_nil_of_length_pos (by omega)) = p_prev := by
    rw [List.getLast_eq_getElem]
    simp only [htake_len, List.getElem_take]
    rfl
  have hgt : p_last < p_prev := by
    rw [List.pairwise_iff_getElem] at hL
    exact hL (r - 2) (r - 1) (by omega) (by omega) (by omega)
  rw [hlast_L, hlast_take]
  exact ⟨hprod, hgt⟩

/-- Support bound for `betaSieveUpper`: for `1 ≤ β` and `1 < y`, `betaSieveUpper β y d = 0`
whenever `y ≤ (d : ℝ)`. -/
theorem betaSieveUpper_eq_zero_of_le {β y : ℝ} (hβ : 1 ≤ β) (hy : 1 < y) {d : ℕ}
    (hd : y ≤ (d : ℝ)) : betaSieveUpper β y d = 0 := by
  by_contra hne
  have hcond : Squarefree d ∧ d ≠ 0 ∧
      rosserCondPlus (fun L => rosserTruncationFactor β L < y) (descPrimeList d) := by
    unfold betaSieveUpper rosserWeightsPlus at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  let L := descPrimeList d
  have hL_prod : L.prod = d := prod_descPrimeList_of_squarefree hcond.1
  have hL_primes : ∀ p ∈ L, p.Prime := fun p hp => prime_of_mem_descPrimeList hp
  have hL_pos : ∀ p ∈ L, 1 ≤ p := fun p hp => (hL_primes p hp).one_le
  have hL_pref : ∀ j : ℕ, Odd j → j ≤ L.length →
      rosserTruncationFactor β (L.take j) < y :=
    (rosserCond_iff_prefixes L _).1.mp hcond.2.2
  by_cases hlen0 : L.length = 0
  · have hnil : L = [] := List.length_eq_zero_iff.mp hlen0
    have hd1 : d = 1 := by rw [← hL_prod, hnil, List.prod_nil]
    rw [hd1, Nat.cast_one] at hd
    linarith
  rcases Nat.even_or_odd L.length with heven | hodd
  · have hlen2 : 2 ≤ L.length := by
      rcases heven with ⟨k, hk⟩
      omega
    have hodd1 : Odd (L.length - 1) := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at heven
      omega
    have htrunc := hL_pref (L.length - 1) hodd1 (Nat.sub_le _ _)
    have hstep := descPrimeList_take_last_mul_last (descPrimeList_pairwise_gt d) hlen2
    have htake_ne : L.take (L.length - 1) ≠ [] := List.ne_nil_of_length_pos (by
      rw [List.length_take]; omega)
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : (L.take (L.length - 1)).getLastD 1 =
        (L.take (L.length - 1)).getLast htake_ne := getLastD_eq_getLast' htake_ne 1
    have hp_last_ge1 : (1 : ℝ) ≤ (L.getLast hL_ne : ℝ) := by
      exact_mod_cast hL_pos _ (List.getLast_mem hL_ne)
    have hp_last_lt : (L.getLast hL_ne : ℝ) < ((L.take (L.length - 1)).getLast htake_ne : ℝ) := by
      exact_mod_cast hstep.2
    have hp_pow_lt : (L.getLast hL_ne : ℝ) <
        ((L.take (L.length - 1)).getLast htake_ne : ℝ) ^ β :=
      lt_of_lt_of_le hp_last_lt (Real.self_le_rpow_of_one_le (le_trans hp_last_ge1 hp_last_lt.le) hβ)
    have hd_lt : (d : ℝ) < rosserTruncationFactor β (L.take (L.length - 1)) := by
      rw [← hL_prod, ← hstep.1, Nat.cast_mul, rosserTruncationFactor, hlast_eq]
      have hprod_pos : (0 : ℝ) < ((L.take (L.length - 1)).prod : ℝ) := by
        exact_mod_cast List.prod_pos fun p hp =>
          hL_pos p ((List.take_subset (L.length - 1) L) hp)
      exact mul_lt_mul_of_pos_left hp_pow_lt hprod_pos
    linarith
  · have htrunc := hL_pref L.length hodd le_rfl
    rw [List.take_length] at htrunc
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : L.getLastD 1 = L.getLast hL_ne := getLastD_eq_getLast' hL_ne 1
    have hp_ge1 : (1 : ℝ) ≤ (L.getLast hL_ne : ℝ) := by
      exact_mod_cast hL_pos _ (List.getLast_mem hL_ne)
    have hpow_ge1 : 1 ≤ (L.getLast hL_ne : ℝ) ^ β := Real.one_le_rpow hp_ge1 (by linarith)
    have hd_le : (d : ℝ) ≤ rosserTruncationFactor β L := by
      rw [← hL_prod, rosserTruncationFactor, hlast_eq]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hpow_ge1
    linarith

/-- Support bound for `betaSieveLower`: for `1 ≤ β`, `1 < y`, and any `d` whose prime factors
are all `< y`, `betaSieveLower β y d = 0` whenever `y ≤ (d : ℝ)`. -/
theorem betaSieveLower_eq_zero_of_le {β y : ℝ} (hβ : 1 ≤ β) (hy : 1 < y) {d : ℕ}
    (hd_primes : ∀ p ∈ d.primeFactors, (p : ℝ) < y) (hd : y ≤ (d : ℝ)) :
    betaSieveLower β y d = 0 := by
  by_contra hne
  have hcond : Squarefree d ∧ d ≠ 0 ∧
      rosserCondMinus (fun L => rosserTruncationFactor β L < y) (descPrimeList d) := by
    unfold betaSieveLower rosserWeightsMinus at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  let L := descPrimeList d
  have hL_prod : L.prod = d := prod_descPrimeList_of_squarefree hcond.1
  have hL_primes : ∀ p ∈ L, p.Prime := fun p hp => prime_of_mem_descPrimeList hp
  have hL_pos : ∀ p ∈ L, 1 ≤ p := fun p hp => (hL_primes p hp).one_le
  have hL_pref : ∀ j : ℕ, Even j → 2 ≤ j → j ≤ L.length →
      rosserTruncationFactor β (L.take j) < y :=
    (rosserCond_iff_prefixes L _).2.mp hcond.2.2
  by_cases hlen0 : L.length = 0
  · have hnil : L = [] := List.length_eq_zero_iff.mp hlen0
    have hd1 : d = 1 := by rw [← hL_prod, hnil, List.prod_nil]
    rw [hd1, Nat.cast_one] at hd
    linarith
  by_cases hlen1 : L.length = 1
  · obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen1
    have hdp : d = p := by rw [← hL_prod, hp, List.prod_singleton]
    have hp_mem : p ∈ d.primeFactors := mem_descPrimeList_iff.mp (by rw [show descPrimeList d = L from rfl, hp]; simp)
    have hpy := hd_primes p hp_mem
    rw [hdp] at hd
    linarith
  rcases Nat.even_or_odd L.length with heven | hodd
  · have hlen2 : 2 ≤ L.length := by omega
    have htrunc := hL_pref L.length heven hlen2 le_rfl
    rw [List.take_length] at htrunc
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : L.getLastD 1 = L.getLast hL_ne := getLastD_eq_getLast' hL_ne 1
    have hp_ge1 : (1 : ℝ) ≤ (L.getLast hL_ne : ℝ) := by
      exact_mod_cast hL_pos _ (List.getLast_mem hL_ne)
    have hpow_ge1 : 1 ≤ (L.getLast hL_ne : ℝ) ^ β := Real.one_le_rpow hp_ge1 (by linarith)
    have hd_le : (d : ℝ) ≤ rosserTruncationFactor β L := by
      rw [← hL_prod, rosserTruncationFactor, hlast_eq]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hpow_ge1
    linarith
  · have hlen3 : 3 ≤ L.length := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hlen2 : 2 ≤ L.length := by omega
    have hev1 : Even (L.length - 1) := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at hodd
      omega
    have htrunc := hL_pref (L.length - 1) hev1 (by omega) (Nat.sub_le _ _)
    have hstep := descPrimeList_take_last_mul_last (descPrimeList_pairwise_gt d) hlen2
    have htake_ne : L.take (L.length - 1) ≠ [] := List.ne_nil_of_length_pos (by
      rw [List.length_take]; omega)
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : (L.take (L.length - 1)).getLastD 1 =
        (L.take (L.length - 1)).getLast htake_ne := getLastD_eq_getLast' htake_ne 1
    have hp_last_ge1 : (1 : ℝ) ≤ (L.getLast hL_ne : ℝ) := by
      exact_mod_cast hL_pos _ (List.getLast_mem hL_ne)
    have hp_last_lt : (L.getLast hL_ne : ℝ) < ((L.take (L.length - 1)).getLast htake_ne : ℝ) := by
      exact_mod_cast hstep.2
    have hp_pow_lt : (L.getLast hL_ne : ℝ) <
        ((L.take (L.length - 1)).getLast htake_ne : ℝ) ^ β :=
      lt_of_lt_of_le hp_last_lt (Real.self_le_rpow_of_one_le (le_trans hp_last_ge1 hp_last_lt.le) hβ)
    have hd_lt : (d : ℝ) < rosserTruncationFactor β (L.take (L.length - 1)) := by
      rw [← hL_prod, ← hstep.1, Nat.cast_mul, rosserTruncationFactor, hlast_eq]
      have hprod_pos : (0 : ℝ) < ((L.take (L.length - 1)).prod : ℝ) := by
        exact_mod_cast List.prod_pos fun p hp =>
          hL_pos p ((List.take_subset (L.length - 1) L) hp)
      exact mul_lt_mul_of_pos_left hp_pow_lt hprod_pos
    linarith

end IwaniecShift.Rosser
