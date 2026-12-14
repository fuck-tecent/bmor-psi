import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/verification/pkg3_typeI_and_obstructions/verify_w20_u4_capacity.py
Finite mass capacity duality for the pure-prime reweighting cap.
-/

namespace VisioU4CapacityDualQ1

/-- Weight on a carrier point produced by the row multipliers of the cells. -/
def cellWeight (cells : Finset ℕ) (mem : ℕ → ℕ → Prop) [DecidableRel mem]
    (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ r ∈ cells, if mem p r then y r else 0

/-- Weak duality for the finite mass capacity problem.  Row multipliers whose normalized
mass on the live carrier is at most one bound every admissible cap from below. -/
theorem finite_capacity_weak_duality
    (s : Finset ℕ) (cells : Finset ℕ) (mem : ℕ → ℕ → Prop) [DecidableRel mem]
    (live : ℕ → Prop) [DecidablePred live]
    (mass b : ℕ → ℝ) (y : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M)
    (hb_nonneg : ∀ p ∈ s, 0 ≤ b p)
    (hb_cap : ∀ p ∈ s, b p ≤ M * mass p)
    (hb_supp : ∀ p ∈ s, ¬ live p → b p = 0)
    (hmatch : ∀ r ∈ cells,
      ∑ p ∈ s.filter (fun p => mem p r), b p = ∑ p ∈ s.filter (fun p => mem p r), mass p)
    (hnorm : ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * mass p ≤ 1) :
    ∑ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), mass p) ≤ M := by
  have hval : ∑ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), mass p)
      = ∑ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), b p) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [hmatch r hr]
  have hval2 : ∑ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), b p)
      = ∑ p ∈ s, cellWeight cells mem y p * b p := by
    have hstep : ∀ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), b p)
        = ∑ p ∈ s, (if mem p r then y r * b p else 0) := by
      intro r _
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> ring
    calc ∑ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), b p)
        = ∑ r ∈ cells, ∑ p ∈ s, (if mem p r then y r * b p else 0) :=
            Finset.sum_congr rfl (fun r hr => hstep r hr)
      _ = ∑ p ∈ s, ∑ r ∈ cells, (if mem p r then y r * b p else 0) := Finset.sum_comm
      _ = ∑ p ∈ s, cellWeight cells mem y p * b p := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            simp only [cellWeight, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            split_ifs <;> ring
  have hsupp : ∑ p ∈ s, cellWeight cells mem y p * b p
      = ∑ p ∈ s.filter live, cellWeight cells mem y p * b p := by
    have hsplit : ∑ p ∈ s, cellWeight cells mem y p * b p
        = (∑ p ∈ s.filter live, cellWeight cells mem y p * b p)
          + (∑ p ∈ s.filter (fun p => ¬ live p), cellWeight cells mem y p * b p) :=
      (Finset.sum_filter_add_sum_filter_not s live (fun p => cellWeight cells mem y p * b p)).symm
    have hzero : ∑ p ∈ s.filter (fun p => ¬ live p), cellWeight cells mem y p * b p = 0 := by
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rcases Finset.mem_filter.mp hp with ⟨hps, hnl⟩
      rw [hb_supp p hps hnl, mul_zero]
    calc ∑ p ∈ s, cellWeight cells mem y p * b p
        = (∑ p ∈ s.filter live, cellWeight cells mem y p * b p)
          + (∑ p ∈ s.filter (fun p => ¬ live p), cellWeight cells mem y p * b p) := hsplit
      _ = ∑ p ∈ s.filter live, cellWeight cells mem y p * b p := by rw [hzero, add_zero]
  have hle1 : ∑ p ∈ s.filter live, cellWeight cells mem y p * b p
      ≤ ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * b p := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left (cellWeight cells mem y p) 0)
      (hb_nonneg p (Finset.mem_filter.mp hp).1)
  have hle2 : ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * b p
      ≤ ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * (M * mass p) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    exact mul_le_mul_of_nonneg_left (hb_cap p (Finset.mem_filter.mp hp).1)
      (le_max_right (cellWeight cells mem y p) 0)
  have hle3 : ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * (M * mass p)
      = M * ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * mass p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  have hle4 : M * ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * mass p ≤ M := by
    calc M * ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * mass p
        ≤ M * 1 := mul_le_mul_of_nonneg_left hnorm hM
      _ = M := mul_one M
  calc ∑ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), mass p)
      = ∑ r ∈ cells, y r * (∑ p ∈ s.filter (fun p => mem p r), b p) := hval
    _ = ∑ p ∈ s, cellWeight cells mem y p * b p := hval2
    _ = ∑ p ∈ s.filter live, cellWeight cells mem y p * b p := hsupp
    _ ≤ ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * b p := hle1
    _ ≤ ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * (M * mass p) := hle2
    _ = M * ∑ p ∈ s.filter live, max (cellWeight cells mem y p) 0 * mass p := hle3
    _ ≤ M := hle4

/-- The single cell case: one cell covering the whole carrier and one multiplier `t`. -/
theorem single_cell_weak_duality
    (s : Finset ℕ) (live : ℕ → Prop) [DecidablePred live]
    (mass b : ℕ → ℝ) (t M : ℝ)
    (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hb_nonneg : ∀ p ∈ s, 0 ≤ b p)
    (hb_cap : ∀ p ∈ s, b p ≤ M * mass p)
    (hb_supp : ∀ p ∈ s, ¬ live p → b p = 0)
    (hmass : ∑ p ∈ s, b p = ∑ p ∈ s, mass p)
    (hnorm : t * (∑ p ∈ s.filter live, mass p) ≤ 1) :
    t * (∑ p ∈ s, mass p) ≤ M := by
  have h := finite_capacity_weak_duality s ({0} : Finset ℕ) (fun p r => r = 0) live mass b
    (fun r => if r = 0 then t else 0) M hM hb_nonneg hb_cap hb_supp
    (by
      intro r hr
      have hr0 : r = 0 := Finset.mem_singleton.mp hr
      subst hr0
      simpa using hmass)
    (by
      have hcw : ∀ p, cellWeight ({0} : Finset ℕ) (fun p r => r = 0)
          (fun r => if r = 0 then t else 0) p = t := by
        intro p
        simp [cellWeight]
      simp only [hcw, max_eq_left ht, ← Finset.mul_sum]
      exact hnorm)
  simpa using h

private theorem capacity_duality_of_carrier
    (carrier : Finset ℕ) (deleted : ℕ → Prop) [DecidablePred deleted]
    (hPrimes : ∀ p ∈ carrier, Nat.Prime p)
    (h2Carrier : 2 ∈ carrier) (h2Retained : ¬ deleted 2) :
    let primes := carrier
    let logp := fun p : ℕ => Real.log p
    let num := ∑ p ∈ primes, logp p
    let den := ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p
    let M := num / den
    let b := fun p : ℕ => if deleted p then 0 else M * logp p
    0 < den ∧
    (∀ p ∈ primes, 0 ≤ b p ∧ b p ≤ M * logp p) ∧
    (∀ p ∈ primes, deleted p → b p = 0) ∧
    (∑ p ∈ primes, b p = ∑ p ∈ primes, logp p) ∧
    (∃ t : ℝ,
      (∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)),
        max t 0 * logp p = 1) ∧
      (∑ p ∈ primes, t * logp p = M)) ∧
    (∀ (b' : ℕ → ℝ) (M' : ℝ),
      (∀ p ∈ primes, 0 ≤ b' p) →
      (∀ p ∈ primes, b' p ≤ M' * logp p) →
      (∀ p ∈ primes, deleted p → b' p = 0) →
      (∑ p ∈ primes, b' p = ∑ p ∈ primes, logp p) →
      M ≤ M') := by
  intro primes logp num den M b
  have hprime : ∀ p ∈ primes, p.Prime := hPrimes
  have hlog_pos : ∀ p ∈ primes, 0 < logp p := by
    intro p hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
    exact Real.log_pos (by linarith : (1 : ℝ) < (p : ℝ))
  have hlog_nonneg : ∀ p ∈ primes, 0 ≤ logp p := fun p hp => (hlog_pos p hp).le
  have h2primes : 2 ∈ primes := h2Carrier
  have h2live : 2 ∈ primes.filter (fun p : ℕ => ¬ (deleted p)) :=
    Finset.mem_filter.mpr ⟨h2primes, h2Retained⟩
  have hnum_eq : num = ∑ p ∈ primes, logp p := rfl
  have hden_eq : den =
      ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p := rfl
  have hM_eq : M = num / den := rfl
  have hb_eq : b = fun p : ℕ => if deleted p then 0 else M * logp p := rfl
  have hnum_pos : 0 < num := by
    rw [hnum_eq]
    exact Finset.sum_pos (fun p hp => hlog_pos p hp) ⟨2, h2primes⟩
  have hden_pos : 0 < den := by
    rw [hden_eq]
    exact Finset.sum_pos (fun p hp => hlog_pos p (Finset.mem_filter.mp hp).1) ⟨2, h2live⟩
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact div_pos hnum_pos hden_pos
  refine ⟨hden_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hc : deleted p
    · simp only [hb_eq, ite_eq_left hc]
      exact ⟨le_rfl, mul_nonneg hM_pos.le (hlog_nonneg p hp)⟩
    · simp only [hb_eq, ite_eq_right hc]
      exact ⟨mul_nonneg hM_pos.le (hlog_nonneg p hp), le_rfl⟩
  · intro p hp hdel
    simp only [hb_eq, ite_eq_left hdel]
  · have hsplit : ∑ p ∈ primes, b p
        = (∑ p ∈ primes.filter (fun p : ℕ => deleted p), b p)
          + (∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), b p) :=
      (Finset.sum_filter_add_sum_filter_not primes
        (fun p : ℕ => deleted p) b).symm
    have hzero : ∑ p ∈ primes.filter (fun p : ℕ => deleted p), b p = 0 := by
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rcases Finset.mem_filter.mp hp with ⟨hps, hdel⟩
      simp only [hb_eq, ite_eq_left hdel]
    have hlive :
        ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), b p
          = M * ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p := by
      calc ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), b p
          = ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), M * logp p := by
              refine Finset.sum_congr rfl (fun p hp => ?_)
              have hnl : ¬ (deleted p) := (Finset.mem_filter.mp hp).2
              simp only [hb_eq, ite_eq_right hnl]
        _ = M * ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p := by
              rw [← Finset.mul_sum]
    have hmul :
        M * ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p = num := by
      rw [← hden_eq, hM_eq]
      calc (num / den) * den = num * (den / den) := by ring
        _ = num := by rw [div_self hden_pos.ne', mul_one]
    calc ∑ p ∈ primes, b p
        = (∑ p ∈ primes.filter (fun p : ℕ => deleted p), b p)
          + (∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), b p) := hsplit
      _ = M * ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p := by
            rw [hzero, zero_add, hlive]
      _ = num := hmul
      _ = ∑ p ∈ primes, logp p := rfl
  · refine ⟨1 / den, ?_, ?_⟩
    · have hmax : max (1 / den) 0 = 1 / den := max_eq_left (div_nonneg zero_le_one hden_pos.le)
      have hs1 : ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), max (1 / den) 0 * logp p = ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), (1 / den) * logp p := by
        refine Finset.sum_congr rfl (fun p _ => by rw [hmax])
      have hs2 : ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), (1 / den) * logp p = (1 / den) * den := by
        rw [← Finset.mul_sum, ← hden_eq]
      rw [hs1, hs2]
      calc (1 / den) * den = den / den := by ring
        _ = 1 := div_self hden_pos.ne'
    · have hv : ∑ p ∈ primes, (1 / den) * logp p = (1 / den) * num := by
        rw [← Finset.mul_sum, ← hnum_eq]
      rw [hv]
      calc (1 / den) * num = num / den := by ring
        _ = M := hM_eq.symm
  · intro b' M' hb'_nonneg hb'_cap hb'_supp hb'_mass
    have hM'_nonneg : 0 ≤ M' := by
      have hlog2 : 0 < logp 2 := hlog_pos 2 h2primes
      have hb2 : 0 ≤ b' 2 := hb'_nonneg 2 h2primes
      have hcap2 : b' 2 ≤ M' * logp 2 := hb'_cap 2 h2primes
      by_contra hneg
      have hneg' : M' < 0 := lt_of_not_ge hneg
      have hbad : M' * logp 2 < 0 := mul_neg_of_neg_of_pos hneg' hlog2
      linarith
    have hnorm' : (1 / den) * ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p ≤ 1 := by
      have hn : (1 / den) * ∑ p ∈ primes.filter (fun p : ℕ => ¬ (deleted p)), logp p = (1 / den) * den := by
        rw [← hden_eq]
      rw [hn]
      calc (1 / den) * den = den / den := by ring
        _ = 1 := div_self hden_pos.ne'
        _ ≤ 1 := le_rfl
    have h := single_cell_weak_duality primes
      (fun p : ℕ => ¬ (deleted p)) logp b' (1 / den) M'
      hM'_nonneg (div_nonneg zero_le_one hden_pos.le) hb'_nonneg hb'_cap
      (fun p hp hnl => hb'_supp p hp (not_not.mp hnl)) hb'_mass hnorm'
    calc M = num / den := hM_eq
      _ = (1 / den) * num := by ring
      _ = (1 / den) * ∑ p ∈ primes, logp p := by rw [← hnum_eq]
      _ ≤ M' := h

/-- Exact finite cap duality at `H = 2310`, modulus bound `Q = 1`, upper-half deletion:
the primal weight, the dual multiplier and the optimality of the cap. -/
theorem capacity_duality :
    let primes := (Finset.range 2310).filter Nat.Prime
    let logp := fun p : ℕ => Real.log p
    let num := ∑ p ∈ primes, logp p
    let den := ∑ p ∈ primes.filter (fun p : ℕ => ¬ (2 * p ≥ 2310 ∧ (2310 - p).Prime)), logp p
    let M := num / den
    let b := fun p : ℕ => if 2 * p ≥ 2310 ∧ (2310 - p).Prime then 0 else M * logp p
    0 < den ∧
    (∀ p ∈ primes, 0 ≤ b p ∧ b p ≤ M * logp p) ∧
    (∀ p ∈ primes, 2 * p ≥ 2310 ∧ (2310 - p).Prime → b p = 0) ∧
    (∑ p ∈ primes, b p = ∑ p ∈ primes, logp p) ∧
    (∃ t : ℝ,
      (∑ p ∈ primes.filter (fun p : ℕ => ¬ (2 * p ≥ 2310 ∧ (2310 - p).Prime)),
        max t 0 * logp p = 1) ∧
      (∑ p ∈ primes, t * logp p = M)) ∧
    (∀ (b' : ℕ → ℝ) (M' : ℝ),
      (∀ p ∈ primes, 0 ≤ b' p) →
      (∀ p ∈ primes, b' p ≤ M' * logp p) →
      (∀ p ∈ primes, 2 * p ≥ 2310 ∧ (2310 - p).Prime → b' p = 0) →
      (∑ p ∈ primes, b' p = ∑ p ∈ primes, logp p) →
      M ≤ M') := by
  have h2 : 2 ∈ (Finset.range 2310).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), by decide⟩
  have hkeep : ¬ (2 * 2 ≥ 2310 ∧ (2310 - 2).Prime) := by decide
  exact capacity_duality_of_carrier ((Finset.range 2310).filter Nat.Prime)
    (fun p : ℕ => 2 * p ≥ 2310 ∧ (2310 - p).Prime)
    (fun p hp => (Finset.mem_filter.mp hp).2) h2 hkeep


end VisioU4CapacityDualQ1
