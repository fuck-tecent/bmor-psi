import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/- SPDX-License-Identifier: Apache-2.0
Adapted from ChowlaTypicalLiouvilleCancellation by xilin3,
Goldbach proofs 3f6f61a26a5a8a6e840963ca676be046ffff9290.
Pinned reference Goldbach-Proofs/binary-goldbach-chowla
631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e, ChowlaCore.sum_gcd_tail_bound.
Here each squarefree divisor maps directly to its set of prime factors.
Only an injection into the powerset is needed for the upper bound.
-/

open Finset

private lemma sum_inv_sqrt_le (T : ℕ) :
    ∑ m ∈ Icc 1 T, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, sum_insert hnot]
    have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        push_cast at h1 ⊢
        nlinarith
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by linarith
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

private lemma card_primeFactors_le_two_log (H : ℕ) (hH : 4 ≤ H) :
    (H.primeFactors.card : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have h2pow : 2 ^ H.primeFactors.card ≤ H := by
    calc 2 ^ H.primeFactors.card
        = ∏ _p ∈ H.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ H.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ H := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd H)
  have hR : ((2 : ℝ) ^ H.primeFactors.card) ≤ (H : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      have he := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
  nlinarith

private lemma sum_primeFactors_inv_sqrt_le (H : ℕ) (hH : 4 ≤ H) :
    ∑ p ∈ H.primeFactors, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 5 * Real.sqrt (Real.log (H : ℝ)) := by
  set L : ℝ := Real.log (H : ℝ)
  have hL1 : 1 ≤ L := by
    have h4 : Real.exp 1 ≤ (H : ℝ) := by
      have hH4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) h4
  have hLpos : 0 < L := by linarith
  set T : ℕ := ⌈L⌉₊
  have hLT : L ≤ (T : ℝ) := Nat.le_ceil L
  have hT_le : (T : ℝ) ≤ 2 * L := by
    have := Nat.ceil_lt_add_one hLpos.le
    linarith
  rw [← sum_filter_add_sum_filter_not H.primeFactors (fun p => p ≤ T)]
  have hsmall : ∑ p ∈ H.primeFactors.filter (fun p => p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ) ≤
      3 * Real.sqrt L := by
    have hsub : H.primeFactors.filter (fun p => p ≤ T) ⊆ Icc 1 T := fun p hp => by
      rw [mem_filter] at hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, hp.2⟩
    calc ∑ p ∈ H.primeFactors.filter (fun p => p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ m ∈ Icc 1 T, (1 : ℝ) / Real.sqrt (m : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 * Real.sqrt (T : ℝ) := sum_inv_sqrt_le T
      _ ≤ 2 * Real.sqrt (2 * L) := by gcongr
      _ = (2 * Real.sqrt 2) * Real.sqrt L := by rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 3 * Real.sqrt L := by
          have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg L]
  have hbig : ∑ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ) ≤
      2 * Real.sqrt L := by
    have hpt : ∀ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T),
        (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 1 / Real.sqrt L := fun p hp => by
      have hpT : T < p := by have := (mem_filter.mp hp).2; omega
      have hLp : L ≤ (p : ℝ) := hLT.trans (by exact_mod_cast hpT.le)
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hLpos) (Real.sqrt_le_sqrt hLp)
    calc ∑ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ _p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T), ((1 : ℝ) / Real.sqrt L) :=
          sum_le_sum hpt
      _ = ((H.primeFactors.filter (fun p => ¬ p ≤ T)).card : ℝ) * (1 / Real.sqrt L) := by
          simp
      _ ≤ (H.primeFactors.card : ℝ) * (1 / Real.sqrt L) := by
          gcongr; exact filter_subset _ _
      _ ≤ (2 * L) * (1 / Real.sqrt L) := by
          gcongr; exact card_primeFactors_le_two_log H hH
      _ = 2 * Real.sqrt L := by
          have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
          have hspos : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
          field_simp [hspos]; linarith
  linarith

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private lemma sum_squarefree_divisors_inv_sqrt_le (H : ℕ) (hH : 4 ≤ H) :
    ∑ g ∈ H.divisors.filter Squarefree, (1 : ℝ) / Real.sqrt (g : ℝ) ≤
      Real.exp (5 * Real.sqrt (Real.log (H : ℝ))) := by
  let S := H.divisors.filter Squarefree
  have hinj : Set.InjOn Nat.primeFactors (S : Set ℕ) := by
    intro a ha b hb hab
    have h₁ := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_coe.mp ha)).2
    have h₂ := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_coe.mp hb)).2
    rw [hab] at h₁
    exact h₁.symm.trans h₂
  have hsub : S.image Nat.primeFactors ⊆ H.primeFactors.powerset := by
    intro s hs
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hs
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hg).1
    refine mem_powerset.mpr fun p hp => ?_
    obtain ⟨hp', hpg, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp', hpg.trans hd, hn⟩
  let F := fun s : Finset ℕ => (1 : ℝ) / Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ)
  have hbound : ∑ g ∈ S, (1 : ℝ) / Real.sqrt (g : ℝ) ≤ ∑ s ∈ H.primeFactors.powerset, F s := by
    calc
      _ = ∑ s ∈ S.image Nat.primeFactors, F s := by
        rw [sum_image hinj]
        refine sum_congr rfl fun g hg => ?_
        dsimp [F]
        rw [Nat.prod_primeFactors_of_squarefree (mem_filter.mp hg).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold F; positivity
  refine hbound.trans ?_
  unfold F
  have hprod : ∑ s ∈ H.primeFactors.powerset, (1 : ℝ) / Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ) =
      ∏ p ∈ H.primeFactors, (1 + (1 : ℝ) / Real.sqrt (p : ℝ)) := by
    rw [Finset.prod_one_add]
    refine sum_congr rfl fun s _ => ?_
    rw [Nat.cast_prod, Real.sqrt_prod _ fun p _ => Nat.cast_nonneg p, one_div, ← prod_inv_distrib]
    exact prod_congr rfl fun p _ => (one_div _).symm
  rw [hprod]
  calc ∏ p ∈ H.primeFactors, (1 + (1 : ℝ) / Real.sqrt (p : ℝ))
      ≤ ∏ p ∈ H.primeFactors, Real.exp ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
        real_prod_le_prod (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp ((1 : ℝ) / Real.sqrt (p : ℝ))]
    _ = Real.exp (∑ p ∈ H.primeFactors, (1 : ℝ) / Real.sqrt (p : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (5 * Real.sqrt (Real.log (H : ℝ))) :=
        Real.exp_le_exp.mpr (sum_primeFactors_inv_sqrt_le H hH)

theorem Conjectures.Goldbach.PortCorradiSquarefreeGcdTail : (by
  classical
  exact
    ∀ (H G₀ : ℕ), 4 ≤ H → 1 ≤ G₀ →
      (∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g), ((H / g : ℕ) : ℝ)) ≤
        ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * Real.exp (5 * Real.sqrt (Real.log (H : ℝ)))) := by
  intro H G₀ hH hG₀
  have hGpos : (0 : ℝ) < Real.sqrt (G₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hG₀)
  calc ∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g), ((H / g : ℕ) : ℝ)
      ≤ ∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g),
          ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * ((1 : ℝ) / Real.sqrt (g : ℝ)) := by
        refine sum_le_sum fun g hg => ?_
        have hgt : G₀ < g := (mem_filter.mp hg).2.2
        have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv : ((H / g : ℕ) : ℝ) ≤ (H : ℝ) / (g : ℝ) := by
          rw [le_div_iff₀ hgpos]
          exact_mod_cast Nat.div_mul_le_self H g
        have hsq : Real.sqrt (G₀ : ℝ) * Real.sqrt (g : ℝ) ≤ (g : ℝ) := by
          calc Real.sqrt (G₀ : ℝ) * Real.sqrt (g : ℝ)
              ≤ Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hgt.le))
                  (Real.sqrt_nonneg _)
            _ = (g : ℝ) := Real.mul_self_sqrt hgpos.le
        calc ((H / g : ℕ) : ℝ) ≤ (H : ℝ) / (g : ℝ) := hdiv
          _ ≤ (H : ℝ) / (Real.sqrt (G₀ : ℝ) * Real.sqrt (g : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg H)
                (mul_pos hGpos (Real.sqrt_pos.mpr hgpos)) hsq
          _ = ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * ((1 : ℝ) / Real.sqrt (g : ℝ)) := by ring
    _ = ((H : ℝ) / Real.sqrt (G₀ : ℝ)) *
          ∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g), (1 : ℝ) / Real.sqrt (g : ℝ) := by
        rw [← mul_sum]
    _ ≤ ((H : ℝ) / Real.sqrt (G₀ : ℝ)) *
          ∑ g ∈ H.divisors.filter Squarefree, (1 : ℝ) / Real.sqrt (g : ℝ) := by
        gcongr
        exact fun h => h.1
    _ ≤ ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * Real.exp (5 * Real.sqrt (Real.log (H : ℝ))) := by
        gcongr; exact sum_squarefree_divisors_inv_sqrt_le H hH
