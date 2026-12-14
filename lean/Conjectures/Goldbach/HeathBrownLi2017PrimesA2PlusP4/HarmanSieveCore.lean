import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.FundamentalLemmaAsymptotic

/-!
# Rosser-Iwaniec Linear Sieve and Harman Buchstab Core

This module provides:
1. The exact Rosser-Iwaniec beta = 2 (linear) combinatorial sieve weights `rosserUpperList`
   and `rosserLowerList` on a list of distinct primes, with pointwise upper/lower bounds
   and product bound `T.prod <= D`.
2. Application of the Rosser-Iwaniec linear sieve to `siftSet X z` for any nonnegative
   arithmetic weight `f : N -> R` supported on odd integers, bounding the error by the
   standard Type I remainder sum over `oddSqfModuli D`.
3. A general Brun Fundamental Lemma comparison between any two nonnegative odd-supported
   sequences sharing the same Type I main term `M_X`.
4. The exact 4-term Harman-Buchstab decomposition identity for any `f : N -> R`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section RosserCombinatorialSieve

/-- Rosser-Iwaniec beta = 2 upper and lower sifting families on a list of distinct primes.
`isUpper = true` builds the upper-bound family `D+`, and `isUpper = false` builds `D-`. -/
def rosserList : Bool → ℕ → List ℕ → List (List ℕ)
  | true, _, [] => [[]]
  | false, D, [] => if 1 ≤ D then [[]] else []
  | true, D, p :: rest =>
      if p ≤ D then
        rosserList true D rest ++ (rosserList false (D / p) rest).map (p :: ·)
      else
        rosserList true D rest
  | false, D, p :: rest =>
      if p ^ 2 < D then
        rosserList false D rest ++ (rosserList true (D / p) rest).map (p :: ·)
      else
        []

/-- Upper-bound Rosser-Iwaniec linear sieve family. -/
def rosserUpperList (D : ℕ) (ps : List ℕ) : List (List ℕ) :=
  rosserList true D ps

/-- Lower-bound Rosser-Iwaniec linear sieve family. -/
def rosserLowerList (D : ℕ) (ps : List ℕ) : List (List ℕ) :=
  rosserList false D ps

/-- Indicator that `n` is not divisible by any element of `ps`. -/
noncomputable def indCoprimeList (ps : List ℕ) (n : ℕ) : ℝ := by
  letI := Classical.propDecidable
  exact if ∀ p ∈ ps, ¬ p ∣ n then 1 else 0

/-- Signed sieve sum over a list of divisor lists. -/
noncomputable def evalRosserList (L : List (List ℕ)) (n : ℕ) : ℝ := by
  letI := Classical.propDecidable
  exact (L.map (fun T => if T.prod ∣ n then (-1 : ℝ) ^ T.length else 0)).sum

lemma evalRosserList_nil (n : ℕ) : evalRosserList [] n = 0 := by
  unfold evalRosserList; simp

lemma evalRosserList_singleton_nil (n : ℕ) : evalRosserList [[]] n = 1 := by
  unfold evalRosserList; simp

lemma evalRosserList_append (L₁ L₂ : List (List ℕ)) (n : ℕ) :
    evalRosserList (L₁ ++ L₂) n = evalRosserList L₁ n + evalRosserList L₂ n := by
  unfold evalRosserList; simp [List.map_append, List.sum_append]

lemma rosserList_sublist :
    ∀ (ps : List ℕ) (b : Bool) (D : ℕ) (T : List ℕ),
      T ∈ rosserList b D ps → T.Sublist ps
  | [], true, _, T, hT => by
      simp only [rosserList, List.mem_singleton] at hT
      subst hT; exact List.Sublist.slnil
  | [], false, D, T, hT => by
      simp only [rosserList] at hT
      split_ifs at hT with hD
      · simp only [List.mem_singleton] at hT
        subst hT; exact List.Sublist.slnil
      · simp at hT
  | p :: rest, true, D, T, hT => by
      simp only [rosserList] at hT
      split_ifs at hT with hp
      · rcases List.mem_append.mp hT with h1 | h2
        · exact (rosserList_sublist rest true D T h1).trans (List.sublist_cons_self p rest)
        · rcases List.mem_map.mp h2 with ⟨T', hT', rfl⟩
          exact List.Sublist.cons₂ p (rosserList_sublist rest false (D / p) T' hT')
      · exact (rosserList_sublist rest true D T hT).trans (List.sublist_cons_self p rest)
  | p :: rest, false, D, T, hT => by
      simp only [rosserList] at hT
      split_ifs at hT with hp
      · rcases List.mem_append.mp hT with h1 | h2
        · exact (rosserList_sublist rest false D T h1).trans (List.sublist_cons_self p rest)
        · rcases List.mem_map.mp h2 with ⟨T', hT', rfl⟩
          exact List.Sublist.cons₂ p (rosserList_sublist rest true (D / p) T' hT')
      · simp at hT

lemma rosserList_prod_le :
    ∀ (ps : List ℕ) (b : Bool) (D : ℕ), 1 ≤ D →
      ∀ T ∈ rosserList b D ps, T.prod ≤ D
  | [], true, D, hD, T, hT => by
      simp only [rosserList, List.mem_singleton] at hT
      subst hT; simpa using hD
  | [], false, D, hD, T, hT => by
      simp only [rosserList, if_pos hD, List.mem_singleton] at hT
      subst hT; simpa using hD
  | p :: rest, true, D, hD, T, hT => by
      simp only [rosserList] at hT
      split_ifs at hT with hp
      · rcases List.mem_append.mp hT with h1 | h2
        · exact rosserList_prod_le rest true D hD T h1
        · rcases List.mem_map.mp h2 with ⟨T', hT', rfl⟩
          by_cases hp0 : p = 0
          · subst hp0; simp
          · have hDp : 1 ≤ D / p := Nat.div_pos hp (Nat.pos_of_ne_zero hp0)
            have hle := rosserList_prod_le rest false (D / p) hDp T' hT'
            simp only [List.prod_cons]
            exact (Nat.mul_le_mul_left p hle).trans (Nat.mul_div_le D p)
      · exact rosserList_prod_le rest true D hD T hT
  | p :: rest, false, D, hD, T, hT => by
      simp only [rosserList] at hT
      split_ifs at hT with hp
      · rcases List.mem_append.mp hT with h1 | h2
        · exact rosserList_prod_le rest false D hD T h1
        · rcases List.mem_map.mp h2 with ⟨T', hT', rfl⟩
          by_cases hp0 : p = 0
          · subst hp0; simp
          · have hpD : p ≤ D := by
              have : p ≤ p ^ 2 := by nlinarith
              omega
            have hDp : 1 ≤ D / p := Nat.div_pos hpD (Nat.pos_of_ne_zero hp0)
            have hle := rosserList_prod_le rest true (D / p) hDp T' hT'
            simp only [List.prod_cons]
            exact (Nat.mul_le_mul_left p hle).trans (Nat.mul_div_le D p)
      · simp at hT

lemma rosserList_nodup :
    ∀ (ps : List ℕ) (b : Bool) (D : ℕ), ps.Nodup → (rosserList b D ps).Nodup
  | [], true, _, _ => by simp [rosserList]
  | [], false, D, _ => by simp only [rosserList]; split_ifs <;> simp
  | p :: rest, true, D, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [rosserList]
      split_ifs with hp
      · rw [List.nodup_append]
        refine ⟨rosserList_nodup rest true D hnd'.2,
          (rosserList_nodup rest false (D / p) hnd'.2).map (fun _ _ h => List.cons.inj h |>.2),
          ?_⟩
        intro T₁ hT₁ T₂ hT₂ heq
        rcases List.mem_map.mp hT₂ with ⟨T', _, rfl⟩
        have hsub := rosserList_sublist rest true D T₁ hT₁
        have hp_in : p ∈ T₁ := by rw [heq]; exact List.mem_cons_self
        exact hnd'.1 (hsub.subset hp_in)
      · exact rosserList_nodup rest true D hnd'.2
  | p :: rest, false, D, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [rosserList]
      split_ifs with hp
      · rw [List.nodup_append]
        refine ⟨rosserList_nodup rest false D hnd'.2,
          (rosserList_nodup rest true (D / p) hnd'.2).map (fun _ _ h => List.cons.inj h |>.2),
          ?_⟩
        intro T₁ hT₁ T₂ hT₂ heq
        rcases List.mem_map.mp hT₂ with ⟨T', _, rfl⟩
        have hsub := rosserList_sublist rest false D T₁ hT₁
        have hp_in : p ∈ T₁ := by rw [heq]; exact List.mem_cons_self
        exact hnd'.1 (hsub.subset hp_in)
      · exact List.nodup_nil

lemma evalRosserList_map_cons {p n : ℕ} {L : List (List ℕ)}
    (hcop : ∀ T ∈ L, p.Coprime T.prod) :
    evalRosserList (L.map (p :: ·)) n =
      if p ∣ n then -evalRosserList L n else 0 := by
  induction L with
  | nil => simp [evalRosserList]
  | cons T rest ih =>
      have hcopT : p.Coprime T.prod := hcop T (by simp)
      have hcopR : ∀ T' ∈ rest, p.Coprime T'.prod := fun T' hT' => hcop T' (by simp [hT'])
      have ih' := ih hcopR
      unfold evalRosserList at ih' ⊢
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons] at ih' ⊢
      have hdvd_iff : p * T.prod ∣ n ↔ p ∣ n ∧ T.prod ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right p T.prod).trans h, (dvd_mul_left T.prod p).trans h⟩,
         fun ⟨h1, h2⟩ => hcopT.mul_dvd_of_dvd_of_dvd h1 h2⟩
      rw [ih']
      by_cases hpn : p ∣ n <;> by_cases hTn : T.prod ∣ n <;>
        simp [hdvd_iff, hpn, hTn, pow_succ] <;> ring

lemma coprime_list_prod_of_prime_not_mem {p : ℕ} {T : List ℕ}
    (hp : Nat.Prime p) (hT : ∀ q ∈ T, Nat.Prime q) (hnot : p ∉ T) :
    p.Coprime T.prod := by
  induction T with
  | nil => simp
  | cons q rest ih =>
      rw [List.prod_cons]
      have hq : Nat.Prime q := hT q (by simp)
      have hne : p ≠ q := fun h => hnot (by simp [h])
      have hcop1 : p.Coprime q := (hp.coprime_iff_not_dvd).mpr (fun hdvd =>
        hne ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one))
      have hcop2 : p.Coprime rest.prod :=
        ih (fun r hr => hT r (by simp [hr])) (fun hr => hnot (by simp [hr]))
      exact hcop1.mul_right hcop2

/-- Pointwise Rosser-Iwaniec beta = 2 linear sieve bounds for any nodup list of primes `ps`:
`evalRosserList (rosserLowerList D ps) n <= indCoprimeList ps n <= evalRosserList (rosserUpperList D ps) n`. -/
theorem rosser_pointwise_bounds :
    ∀ (ps : List ℕ), ps.Nodup → (∀ q ∈ ps, Nat.Prime q) → ∀ (D n : ℕ),
      evalRosserList (rosserLowerList D ps) n ≤ indCoprimeList ps n ∧
      indCoprimeList ps n ≤ evalRosserList (rosserUpperList D ps) n
  | [], _, _, D, n => by
      have hind : indCoprimeList [] n = 1 := by unfold indCoprimeList; simp
      rw [hind]
      constructor
      · unfold rosserLowerList rosserList
        split_ifs with hD
        · rw [evalRosserList_singleton_nil]
        · rw [evalRosserList_nil]; norm_num
      · unfold rosserUpperList rosserList
        rw [evalRosserList_singleton_nil]
  | p :: rest, hnd, hpr, D, n => by
      have hnd' := List.nodup_cons.mp hnd
      have hp : Nat.Prime p := hpr p (by simp)
      have hpr_rest : ∀ q ∈ rest, Nat.Prime q := fun q hq => hpr q (by simp [hq])
      have hcop_fn : ∀ (b : Bool) (D' : ℕ) (T : List ℕ),
          T ∈ rosserList b D' rest → p.Coprime T.prod := by
        intro b D' T hT
        have hsub := rosserList_sublist rest b D' T hT
        exact coprime_list_prod_of_prime_not_mem hp
          (fun q hq => hpr_rest q (hsub.subset hq))
          (fun hpin => hnd'.1 (hsub.subset hpin))
      have hih_D := rosser_pointwise_bounds rest hnd'.2 hpr_rest D n
      have hih_Dp := rosser_pointwise_bounds rest hnd'.2 hpr_rest (D / p) n
      unfold rosserLowerList rosserUpperList at hih_D hih_Dp
      have hind_cases :
          indCoprimeList (p :: rest) n = if p ∣ n then 0 else indCoprimeList rest n := by
        unfold indCoprimeList
        by_cases hpn : p ∣ n
        · simp [hpn]
        · by_cases hrest : ∀ q ∈ rest, ¬ q ∣ n
          · simp [hpn, hrest]
          · simp [hpn, hrest]
      have hind_nn : 0 ≤ indCoprimeList (p :: rest) n := by
        unfold indCoprimeList; split_ifs <;> norm_num
      constructor
      · -- Lower bound
        unfold rosserLowerList rosserList
        split_ifs with hp2
        · rw [evalRosserList_append, evalRosserList_map_cons (hcop_fn true (D / p))]
          rw [hind_cases]
          split_ifs with hpn
          · linarith [hih_D.1, hih_Dp.2]
          · linarith [hih_D.1]
        · rw [evalRosserList_nil]; exact hind_nn
      · -- Upper bound
        unfold rosserUpperList rosserList
        split_ifs with hpD
        · rw [evalRosserList_append, evalRosserList_map_cons (hcop_fn false (D / p))]
          rw [hind_cases]
          split_ifs with hpn
          · linarith [hih_D.2, hih_Dp.1]
          · linarith [hih_D.2]
        · rw [hind_cases]
          split_ifs with hpn
          · have : 0 ≤ indCoprimeList rest n := by unfold indCoprimeList; split_ifs <;> norm_num
            linarith [hih_D.2]
          · exact hih_D.2

/-- Map a Rosser list of prime lists to a `Finset (Finset ℕ)` for clean integration
with `Finset.sum` and `oddSqfModuli`. -/
def rosserFinset (b : Bool) (D z : ℕ) : Finset (Finset ℕ) :=
  ((rosserList b D ((oddPrimesLt z).sort (· ≥ ·))).map List.toFinset).toFinset

lemma rosserList_toFinset_injOn {ps : List ℕ} (hnd : ps.Nodup) (b : Bool) (D : ℕ) :
    ∀ T₁ ∈ rosserList b D ps, ∀ T₂ ∈ rosserList b D ps,
      T₁.toFinset = T₂.toFinset → T₁ = T₂ := by
  -- Sublists of a nodup list are uniquely determined by their element set
  have hsub_eq : ∀ {l : List ℕ}, l.Nodup →
      ∀ {a b : List ℕ}, a.Sublist l → b.Sublist l → a.toFinset = b.toFinset → a = b := by
    intro l
    induction l with
    | nil =>
        intro _ a b ha hb _
        rw [List.sublist_nil.mp ha, List.sublist_nil.mp hb]
    | cons x xs ih =>
        intro hnd_l a b ha hb hset
        have hnd' := List.nodup_cons.mp hnd_l
        cases ha with
        | cons _ ha' =>
            cases hb with
            | cons _ hb' => exact ih hnd'.2 ha' hb' hset
            | cons_cons _ hb' =>
                exfalso
                have hx_in : x ∈ a.toFinset := by rw [hset]; simp
                exact hnd'.1 (ha'.subset (List.mem_toFinset.mp hx_in))
        | cons_cons _ ha' =>
            cases hb with
            | cons _ hb' =>
                exfalso
                have hx_in : x ∈ b.toFinset := by rw [← hset]; simp
                exact hnd'.1 (hb'.subset (List.mem_toFinset.mp hx_in))
            | cons_cons _ hb' =>
                congr 1
                apply ih hnd'.2 ha' hb'
                ext y
                by_cases hyx : y = x
                · subst hyx
                  simp only [List.mem_toFinset]
                  exact ⟨fun h => absurd (ha'.subset h) hnd'.1,
                         fun h => absurd (hb'.subset h) hnd'.1⟩
                · have h1 := Finset.ext_iff.mp hset y
                  simp only [List.mem_toFinset, List.mem_cons, hyx, false_or] at h1
                  simpa only [List.mem_toFinset] using h1
  intro T₁ hT₁ T₂ hT₂ hset
  exact hsub_eq hnd (rosserList_sublist ps b D T₁ hT₁) (rosserList_sublist ps b D T₂ hT₂) hset

lemma evalRosserList_eq_finset_sum {ps : List ℕ} (hnd : ps.Nodup) (b : Bool) (D n : ℕ) :
    evalRosserList (rosserList b D ps) n =
      ∑ T ∈ ((rosserList b D ps).map List.toFinset).toFinset,
        if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0 := by
  have hnd_L : (rosserList b D ps).Nodup := rosserList_nodup ps b D hnd
  have hnd_map : ((rosserList b D ps).map List.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_L]
    exact fun T₁ hT₁ T₂ hT₂ h => rosserList_toFinset_injOn hnd b D T₁ hT₁ T₂ hT₂ h
  rw [List.sum_toFinset _ hnd_map]
  unfold evalRosserList
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro T hT
  have hT_nd : T.Nodup := hnd.sublist (rosserList_sublist ps b D T hT)
  have hprod : ∏ p ∈ T.toFinset, p = T.prod := by
    simpa using List.prod_toFinset (fun p => p) hT_nd
  have hcard : T.toFinset.card = T.length := List.toFinset_card_of_nodup hT_nd
  simp only [Function.comp_apply, hprod, hcard]
  split_ifs <;> rfl

lemma rosserFinset_subset_powerset (b : Bool) (D z : ℕ) :
    rosserFinset b D z ⊆ (oddPrimesLt z).powerset := by
  intro T hT
  unfold rosserFinset at hT
  rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨L, hL, rfl⟩
  rw [Finset.mem_powerset]
  intro p hp
  have hsub := rosserList_sublist ((oddPrimesLt z).sort (· ≥ ·)) b D L hL
  exact (Finset.mem_sort (· ≥ ·)).mp (hsub.subset (List.mem_toFinset.mp hp))

lemma rosserFinset_prod_le (b : Bool) (D z : ℕ) (hD : 1 ≤ D) :
    ∀ T ∈ rosserFinset b D z, ∏ p ∈ T, p ≤ D := by
  intro T hT
  unfold rosserFinset at hT
  rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨L, hL, rfl⟩
  have hnd_ps : ((oddPrimesLt z).sort (· ≥ ·)).Nodup := Finset.sort_nodup _ _
  have hL_nd : L.Nodup := hnd_ps.sublist (rosserList_sublist _ b D L hL)
  have hprod : ∏ p ∈ L.toFinset, p = L.prod := by
    simpa using List.prod_toFinset (fun p => p) hL_nd
  rw [hprod]
  exact rosserList_prod_le _ b D hD L hL

/-- Exact Rosser-Iwaniec linear sieve main term for `b = true` (upper) or `b = false` (lower). -/
noncomputable def rosserMainTerm (b : Bool) (D z : ℕ) (M_X : ℝ) : ℝ :=
  M_X * ∑ T ∈ rosserFinset b D z,
    (-1 : ℝ) ^ T.card * ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))

/-- Rosser-Iwaniec linear sieve upper and lower bounds on `∑ n ∈ siftSet X z, f n`
for any nonnegative odd-supported sequence `f : ℕ → ℝ`. -/
theorem rosser_sift_sum_bounds {X z D : ℕ} (hz : 2 ≤ z) (hD : 1 ≤ D)
    (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hf_even : ∀ n, 2 ∣ n → f n = 0)
    (M_X : ℝ) :
    rosserMainTerm false D z M_X -
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X|) ≤
      (∑ n ∈ siftSet X z, f n) ∧
    (∑ n ∈ siftSet X z, f n) ≤
      rosserMainTerm true D z M_X +
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X|) := by
  set ps := (oddPrimesLt z).sort (· ≥ ·)
  have hnd : ps.Nodup := Finset.sort_nodup _ _
  have hpr : ∀ q ∈ ps, Nat.Prime q := fun q hq =>
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≥ ·)).mp hq)).2
  -- Rewrite sift sum via indCoprimeList ps n
  have hsift_eq : ∑ n ∈ siftSet X z, f n =
      ∑ n ∈ Finset.Icc 2 X, f n * indCoprimeList ps n := by
    have hmem_sift : ∀ n, n ∈ siftSet X z ↔
        n ∈ Finset.Icc 2 X ∧ ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ n := by
      intro n; unfold siftSet; simp only [Finset.mem_filter]
    have hsub : siftSet X z ⊆ Finset.Icc 2 X := fun n hn => (hmem_sift n).mp hn |>.1
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro n hn
      have hn' := (hmem_sift n).mp hn
      have hcop : ∀ q ∈ ps, ¬ q ∣ n := by
        intro q hq
        have hq' := Finset.mem_filter.mp ((Finset.mem_sort (· ≥ ·)).mp hq)
        have hqIcc := Finset.mem_Icc.mp hq'.1
        exact hn'.2 q hq'.2 (by omega)
      unfold indCoprimeList
      rw [if_pos hcop, mul_one]
    · intro n hn hnot
      by_cases h2n : 2 ∣ n
      · rw [hf_even n h2n, zero_mul]
      · have hnot_cop : ¬ ∀ q ∈ ps, ¬ q ∣ n := by
          intro hcop
          apply hnot
          rw [hmem_sift]
          refine ⟨hn, fun q hq hqz hqn => ?_⟩
          by_cases hq2 : q = 2
          · subst hq2; exact h2n hqn
          · have hq3 : 3 ≤ q := by have := hq.two_le; omega
            have hq_mem : q ∈ oddPrimesLt z := by
              unfold oddPrimesLt
              simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨hq3, by omega⟩, hq⟩
            exact hcop q ((Finset.mem_sort (· ≥ ·)).mpr hq_mem) hqn
        unfold indCoprimeList
        rw [if_neg hnot_cop, mul_zero]
  -- Swap sums for any Rosser family b
  have hswap : ∀ (b : Bool),
      ∑ n ∈ Finset.Icc 2 X, f n * evalRosserList (rosserList b D ps) n =
      ∑ T ∈ rosserFinset b D z, (-1 : ℝ) ^ T.card *
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (∏ p ∈ T, p) ∣ n), f n := by
    intro b
    trans ∑ n ∈ Finset.Icc 2 X, ∑ T ∈ rosserFinset b D z,
        if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card * f n else 0
    · apply Finset.sum_congr rfl
      intro n _
      rw [evalRosserList_eq_finset_sum hnd b D n, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
  -- Bound the error between the swapped sum and rosserMainTerm
  have herr : ∀ (b : Bool),
      |(∑ T ∈ rosserFinset b D z, (-1 : ℝ) ^ T.card *
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (∏ p ∈ T, p) ∣ n), f n) -
        rosserMainTerm b D z M_X| ≤
      ∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X| := by
    intro b
    set L := rosserFinset b D z
    set g : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
    set F : ℕ → ℝ := fun d =>
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
        ((rho d : ℝ) / (d : ℝ)) * M_X|
    have hL_sub : L.image g ⊆ oddSqfModuli D := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
      have hsub := Finset.mem_powerset.mp (rosserFinset_subset_powerset b D z hT)
      have hprops := prod_oddPrimesLt_props hsub
      have hple := rosserFinset_prod_le b D z hD T hT
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hprops.2.2.1, hple⟩, hprops.1, hprops.2.1⟩
    have hL_inj : Set.InjOn g (L : Set (Finset ℕ)) :=
      prod_oddPrimesLt_inj.mono (fun T hT => Finset.mem_coe.mpr (rosserFinset_subset_powerset b D z hT))
    have hmain_eq : rosserMainTerm b D z M_X =
        ∑ T ∈ L, (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * M_X) := by
      unfold rosserMainTerm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _; ring
    rw [hmain_eq, ← Finset.sum_sub_distrib]
    have h1 : |∑ T ∈ L, ((-1 : ℝ) ^ T.card *
          (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
          (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * M_X))| ≤
        ∑ T ∈ L, F (g T) := by
      calc |∑ T ∈ L, ((-1 : ℝ) ^ T.card *
              (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
              (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * M_X))|
          ≤ ∑ T ∈ L, |(-1 : ℝ) ^ T.card *
              (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
              (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * M_X)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ T ∈ L, F (g T) := by
              apply Finset.sum_congr rfl; intro T _
              dsimp only [F]
              rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h2 : ∑ T ∈ L, F (g T) = ∑ d ∈ L.image g, F d :=
      (Finset.sum_image (fun T₁ hT₁ T₂ hT₂ h => hL_inj hT₁ hT₂ h)).symm
    have h3 : ∑ d ∈ L.image g, F d ≤ ∑ d ∈ oddSqfModuli D, F d :=
      Finset.sum_le_sum_of_subset_of_nonneg hL_sub (fun _ _ _ => abs_nonneg _)
    exact h1.trans (h2.le.trans h3)
  have hlow : ∑ n ∈ Finset.Icc 2 X, f n * evalRosserList (rosserList false D ps) n ≤
      ∑ n ∈ siftSet X z, f n := by
    rw [hsift_eq]
    exact Finset.sum_le_sum (fun n _ =>
      mul_le_mul_of_nonneg_left (rosser_pointwise_bounds ps hnd hpr D n).1 (hf_nn n))
  have hupp : ∑ n ∈ siftSet X z, f n ≤
      ∑ n ∈ Finset.Icc 2 X, f n * evalRosserList (rosserList true D ps) n := by
    rw [hsift_eq]
    exact Finset.sum_le_sum (fun n _ =>
      mul_le_mul_of_nonneg_left (rosser_pointwise_bounds ps hnd hpr D n).2 (hf_nn n))
  rw [hswap false] at hlow
  rw [hswap true] at hupp
  have herrF := (abs_le.mp (herr false)).1
  have herrT := (abs_le.mp (herr true)).2
  exact ⟨by linarith, by linarith⟩

end RosserCombinatorialSieve

section GeneralFundamentalLemma

/-- General Brun Fundamental Lemma comparison between any two nonnegative odd-supported
sequences `a` and `b` sharing the same Type I main term `M_X >= 0`. -/
theorem sift_sum_brun_comparison_general {X z k D : ℕ} (hz : 3 ≤ z) (hD : z ^ (2 * k + 1) ≤ D)
    (a b : ℕ → ℝ) (ha_nn : ∀ n, 0 ≤ a n) (ha_even : ∀ n, 2 ∣ n → a n = 0)
    (hb_nn : ∀ n, 0 ≤ b n) (hb_even : ∀ n, 2 ∣ n → b n = 0)
    (M_X : ℝ) (hM_nn : 0 ≤ M_X) :
    |(∑ n ∈ siftSet X z, a n) - (∑ n ∈ siftSet X z, b n)| ≤
      M_X * (∑ p ∈ oddPrimesLt z, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) +
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), a n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X|) +
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), b n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X|) := by
  have hA := brun_sift_sum_bounds (X := X) (z := z) (k := k) hz a ha_nn ha_even
  have hB := brun_sift_sum_bounds (X := X) (z := z) (k := k) hz b hb_nn hb_even
  set P := oddPrimesLt z
  set L_odd := P.powerset.filter (fun T => T.card ≤ 2 * k + 1)
  set L_even := P.powerset.filter (fun T => T.card ≤ 2 * k)
  set MainSum : Finset (Finset ℕ) → ℝ := fun L =>
      ∑ T ∈ L, (-1 : ℝ) ^ T.card * (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * M_X)
  have hL_sub_odd : ∀ L : Finset (Finset ℕ), L ⊆ L_odd →
      L.image (fun T => ∏ p ∈ T, p) ⊆ oddSqfModuli D := by
    intro L hL d hd
    rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
    have hT' := Finset.mem_filter.mp (hL hT)
    have hsub := Finset.mem_powerset.mp hT'.1
    have hprops := prod_oddPrimesLt_props hsub
    have hpow_le : z ^ T.card ≤ D :=
      (Nat.pow_le_pow_right (by omega : 0 < z) hT'.2).trans hD
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hprops.2.2.1, hprops.2.2.2.trans hpow_le⟩, hprops.1, hprops.2.1⟩
  have hL_inj : ∀ L : Finset (Finset ℕ), L ⊆ L_odd →
      Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (L : Set (Finset ℕ)) := fun L hL =>
    prod_oddPrimesLt_inj.mono (fun T hT => Finset.mem_coe.mpr (Finset.mem_filter.mp (hL hT)).1)
  have herr_bound : ∀ (f : ℕ → ℝ) (L : Finset (Finset ℕ)), L ⊆ L_odd →
      |(∑ T ∈ L, (-1 : ℝ) ^ T.card * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (∏ p ∈ T, p) ∣ n), f n) -
        MainSum L| ≤
      ∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X| := by
    intro f L hL
    set g : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
    set F : ℕ → ℝ := fun d =>
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
        ((rho d : ℝ) / (d : ℝ)) * M_X|
    dsimp only [MainSum]
    rw [← Finset.sum_sub_distrib]
    have h1 : |∑ T ∈ L, ((-1 : ℝ) ^ T.card * (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
          (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * M_X))| ≤
        ∑ T ∈ L, F (g T) := by
      calc |∑ T ∈ L, ((-1 : ℝ) ^ T.card * (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
              (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * M_X))|
          ≤ ∑ T ∈ L, |(-1 : ℝ) ^ T.card * (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
              (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * M_X)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ T ∈ L, F (g T) := by
              apply Finset.sum_congr rfl; intro T _
              dsimp only [F]
              rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h2 : ∑ T ∈ L, F (g T) = ∑ d ∈ L.image g, F d :=
      (Finset.sum_image (fun T₁ hT₁ T₂ hT₂ h => hL_inj L hL hT₁ hT₂ h)).symm
    have h3 : ∑ d ∈ L.image g, F d ≤ ∑ d ∈ oddSqfModuli D, F d :=
      Finset.sum_le_sum_of_subset_of_nonneg (hL_sub_odd L hL) (fun _ _ _ => abs_nonneg _)
    exact h1.trans (h2.le.trans h3)
  have hLeven_sub : L_even ⊆ L_odd := by
    intro T hT
    simp only [L_even, L_odd, Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, by omega⟩
  have hlayer_diff : MainSum L_even - MainSum L_odd =
      M_X * ∑ T ∈ P.powersetCard (2 * k + 1),
        ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
    dsimp only [MainSum]
    have hsdiff : L_odd \ L_even = P.powersetCard (2 * k + 1) := by
      ext T
      simp only [L_odd, L_even, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hle⟩, hnot⟩
        exact ⟨hsub, by by_contra hne; exact hnot ⟨hsub, by omega⟩⟩
      · rintro ⟨hsub, heq⟩
        exact ⟨⟨hsub, by omega⟩, fun h => by omega⟩
    rw [← Finset.sum_sdiff hLeven_sub, hsdiff]
    have hsub_eq : (∑ T ∈ L_even, (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * M_X)) -
        ((∑ T ∈ P.powersetCard (2 * k + 1), (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * M_X)) +
        ∑ T ∈ L_even, (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * M_X)) =
        -(∑ T ∈ P.powersetCard (2 * k + 1), (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * M_X)) := by ring
    rw [hsub_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hodd]; ring
  have hlayer_le : ∑ T ∈ P.powersetCard (2 * k + 1),
        ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) ≤
      (∑ p ∈ P, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    have hterm : ∀ T ∈ P.powersetCard (2 * k + 1),
        ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) ≤ ∏ p ∈ T, ((2 : ℝ) / (p : ℝ)) := by
      intro T hT
      have hsub := (Finset.mem_powersetCard.mp hT).1
      have hprops := prod_oddPrimesLt_props hsub
      have hrho_prod : (rho (∏ p ∈ T, p) : ℝ) ≤ ∏ _p ∈ T, (2 : ℝ) := by
        rw [← rhoCM_eq_rho_of_odd_sqf hprops.1 hprops.2.1]
        have hcm_prod : ∀ s : Finset ℕ, s ⊆ P → (rhoCM (∏ p ∈ s, p) : ℝ) ≤ ∏ _p ∈ s, (2 : ℝ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [rhoCM_one]
          | @insert x t hx ih =>
            intro hst
            rw [Finset.prod_insert hx, Finset.prod_insert hx, rhoCM_mul, Nat.cast_mul]
            have hx_pr : Nat.Prime x := (Finset.mem_filter.mp (hst (Finset.mem_insert_self x t))).2
            have hx_le : (rhoCM x : ℝ) ≤ 2 := by
              rw [rhoCM_prime hx_pr]; split_ifs <;> norm_num
            exact mul_le_mul hx_le (ih (fun p hp => hst (Finset.mem_insert_of_mem hp)))
              (Nat.cast_nonneg _) (by norm_num)
        exact hcm_prod T hsub
      rw [Finset.prod_div_distrib, ← Nat.cast_prod]
      exact div_le_div_of_nonneg_right hrho_prod (Nat.cast_nonneg _)
    calc ∑ T ∈ P.powersetCard (2 * k + 1), ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))
        ≤ ∑ T ∈ P.powersetCard (2 * k + 1), ∏ p ∈ T, ((2 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ ≤ (∑ p ∈ P, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
          sum_powersetCard_prod_le P (fun p => (2 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (2 * k + 1)
  have hdiff_le : MainSum L_even - MainSum L_odd ≤
      M_X * (∑ p ∈ P, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    rw [hlayer_diff, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlayer_le hM_nn
  have hA_low := (abs_le.mp (herr_bound a L_odd (Finset.Subset.refl _))).1
  have hA_upp := (abs_le.mp (herr_bound a L_even hLeven_sub)).2
  have hB_low := (abs_le.mp (herr_bound b L_odd (Finset.Subset.refl _))).1
  have hB_upp := (abs_le.mp (herr_bound b L_even hLeven_sub)).2
  rw [abs_le]
  exact ⟨by linarith [hA.1, hB.2, hA_low, hB_upp, hdiff_le],
         by linarith [hA.2, hB.1, hA_upp, hB_low, hdiff_le]⟩

end GeneralFundamentalLemma

section HarmanBuchstabIdentity

/-- Helper: `∑ m ∈ roughSet (X / p) p, f (p * m)` equals the sifted sum of `fun m => f (p * m)`
on `siftSet (X / p) p` plus `f p` (when `p <= X`). -/
lemma sum_roughSet_eq_siftSet_add_one {X p : ℕ} (hp : 1 ≤ p) (hpX : p ≤ X) (f : ℕ → ℝ) :
    (∑ m ∈ roughSet (X / p) p, f (p * m)) =
      f p + ∑ m ∈ siftSet (X / p) p, f (p * m) := by
  have hmem_sift : ∀ m, m ∈ siftSet (X / p) p ↔
      m ∈ Finset.Icc 2 (X / p) ∧ ∀ q : ℕ, Nat.Prime q → q < p → ¬ q ∣ m := by
    intro m; unfold siftSet; simp only [Finset.mem_filter]
  have h1_mem : 1 ∈ roughSet (X / p) p := by
    rw [mem_roughSet_iff, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.div_pos hpX hp⟩, fun q hq _ hq1 => hq.not_dvd_one hq1⟩
  have h1_not_sift : 1 ∉ siftSet (X / p) p := by
    rw [hmem_sift, Finset.mem_Icc]; omega
  have hrough_eq : roughSet (X / p) p = insert 1 (siftSet (X / p) p) := by
    ext m
    rw [mem_roughSet_iff, Finset.mem_insert, hmem_sift, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm1, hmXp⟩, hno⟩
      by_cases hm_eq : m = 1
      · exact Or.inl hm_eq
      · exact Or.inr ⟨⟨by omega, hmXp⟩, hno⟩
    · rintro (rfl | ⟨⟨hm2, hmXp⟩, hno⟩)
      · exact ⟨⟨le_rfl, Nat.div_pos hpX hp⟩, fun q hq _ hq1 => hq.not_dvd_one hq1⟩
      · exact ⟨⟨by omega, hmXp⟩, hno⟩
  rw [hrough_eq, Finset.sum_insert h1_not_sift, mul_one]

/-- Exact 2-step Buchstab-Harman identity for any `f : ℕ → ℝ` and `2 ≤ z₁ ≤ z₂ ≤ z₃`.
Splits `S(f, z₃)` into:
- `S(f, z₁)` (sifted at small threshold `z₁`),
- minus the Type II prime range `[z₂, z₃ - 1]`,
- minus the intermediate primes `[z₁, z₂ - 1]` sifted at `z'(p) = max 2 (min p (z₂ / p))`,
- plus the Type II semiprime range `p ∈ [z₁, z₂ - 1]`, `q ∈ [z'(p), p - 1]`. -/
theorem harman_two_step_buchstab {X z₁ z₂ z₃ : ℕ}
    (hz₁ : 2 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂₃ : z₂ ≤ z₃) (hz₂X : z₂ ≤ X) (f : ℕ → ℝ) :
    (∑ n ∈ siftSet X z₃, f n) =
      (∑ n ∈ siftSet X z₁, f n) -
      (∑ p ∈ (Finset.Icc z₂ (z₃ - 1)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, f (p * m)) -
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        (f p + ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f (p * m))) +
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime,
          ∑ m ∈ roughSet ((X / p) / q) q, f (p * (q * m))) := by
  have hb1 := buchstab_identity X z₂ z₃ (hz₁.trans hz₁₂) hz₂₃ f
  have hb2 := buchstab_identity X z₁ z₂ hz₁ hz₁₂ f
  have hinner :
      ∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, f (p * m) =
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        (f p + ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f (p * m))) -
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime,
          ∑ m ∈ roughSet ((X / p) / q) q, f (p * (q * m))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hpX : p ≤ X := by omega
    rw [sum_roughSet_eq_siftSet_add_one (by omega) hpX f]
    have hzp_le : max 2 (min p (z₂ / p)) ≤ p := max_le hp2 (min_le_left _ _)
    have hb_p := buchstab_identity (X / p) (max 2 (min p (z₂ / p))) p (le_max_left _ _) hzp_le
      (fun m => f (p * m))
    linarith
  linarith

end HarmanBuchstabIdentity

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
