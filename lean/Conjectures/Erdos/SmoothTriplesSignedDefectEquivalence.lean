import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open Filter

-- L-erdos-smooth-triples-signed-defect-equivalence
-- The centered expansion and the signed-discrepancy reduction follow lXiaoSel1.
-- https://github.com/lXiaoSel1/two-point-local-limit-notes/blob/9c4f1e249c4166af9ad739db46807ac317e93a2b/three-consecutive-smooth/exact-density/exact-square-root-triples-reduction.zh.md#L21-L34
theorem Conjectures.Erdos.SmoothTriplesSignedDefectEquivalence : (by
      classical
      exact ∀ (A : ℕ → ℕ → ℝ) (s : ℝ) (D c : ℕ → ℝ),
        let avg := fun (N : ℕ) (g : ℕ → ℝ) =>
          (∑ m ∈ Finset.Icc 2 (N - 1), g m) / (N : ℝ)
        let f := fun N m => A N m - s
        let L := fun (N m j : ℕ) => f N (m - 1 + j)
        (∀ j : ℕ, j < 3 → Filter.Tendsto (fun N => avg N (fun m => L N m j)) Filter.atTop (nhds 0)) →
        (∀ i j : ℕ, i < j → j < 3 →
          Filter.Tendsto (fun N => avg N (fun m => L N m i * L N m j)) Filter.atTop (nhds 0)) →
        Filter.Tendsto c Filter.atTop (nhds 0) →
        (∀ N : ℕ, 3 ≤ N → avg N (fun m => L N m 0 * L N m 1 * L N m 2) =
          -D N + c N * avg N (fun m => L N m 0 * L N m 2)) →
        (Filter.Tendsto (fun N => avg N (fun m => A N (m - 1) * A N m * A N (m + 1)))
          Filter.atTop (nhds (s ^ 3)) ↔ Filter.Tendsto D Filter.atTop (nhds 0))) := by
  intro A s D c avg f L firstMoment secondMoment correctionLimit cubicIdentity
  let T := fun N => avg N (fun m => A N (m - 1) * A N m * A N (m + 1))
  let U := fun N j => avg N (fun m => L N m j)
  let V := fun N i j => avg N (fun m => L N m i * L N m j)
  let size := fun N : ℕ => ((Finset.Icc 2 (N - 1)).card : ℝ) / N
  -- The number of centers is N - 2, so its ratio to N tends to one.
  have hsize : Tendsto size atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hNz : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard : (Finset.Icc 2 (N - 1)).card = N - 2 := by
      rw [Nat.card_Icc]
      omega
    dsimp only [size]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_ofNat, sub_div, div_self hNz]

  -- The stated identity for the cubic term leaves only terms with known limits.
  have expansion (N : ℕ) (hN : 3 ≤ N) :
      T N + D N = size N * s ^ 3 +
        (U N 0 + U N 1 + U N 2) * s ^ 2 +
        (V N 0 1 + V N 0 2 + V N 1 2) * s + c N * V N 0 2 := by
    have hp : (∑ m ∈ Finset.Icc 2 (N - 1), A N (m - 1) * A N m * A N (m + 1)) =
        ∑ m ∈ Finset.Icc 2 (N - 1), (s ^ 3 +
          (L N m 0 + L N m 1 + L N m 2) * s ^ 2 +
          (L N m 0 * L N m 1 + L N m 0 * L N m 2 + L N m 1 * L N m 2) * s +
          L N m 0 * L N m 1 * L N m 2) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm2 := (Finset.mem_Icc.mp hm).1
      dsimp only [L, f]
      rw [Nat.add_zero, show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
      ring_nf
    have correction :
        c N * V N 0 2 = avg N (fun m => L N m 0 * L N m 1 * L N m 2) + D N := by
      rw [cubicIdentity N hN, add_comm (-D N), add_assoc, neg_add_cancel, add_zero]
    rw [correction]
    dsimp only [T, U, V, size, avg]
    rw [hp]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring_nf

  -- Adding D cancels the only term whose limit is not given.
  have total : Tendsto (fun N => T N + D N) atTop (nhds (s ^ 3)) := by
    have hu := ((firstMoment 0 (by decide)).add (firstMoment 1 (by decide))).add
      (firstMoment 2 (by decide))
    have endpoints := secondMoment 0 2 (by decide) (by decide)
    have hv := ((secondMoment 0 1 (by decide) (by decide)).add endpoints).add
      (secondMoment 1 2 (by decide) (by decide))
    have h := (((hsize.mul_const (s ^ 3)).add (hu.mul_const (s ^ 2))).add
      (hv.mul_const s)).add (correctionLimit.mul endpoints)
    simp only [one_mul, zero_mul, add_zero] at h
    exact h.congr' ((eventually_ge_atTop 3).mono fun N hN => (expansion N hN).symm)

  change Tendsto T atTop (nhds (s ^ 3)) ↔ Tendsto D atTop (nhds 0)
  constructor
  · intro hT
    simpa only [add_sub_cancel_left, sub_self] using total.sub hT
  · intro hD
    simpa only [add_sub_cancel_right, sub_zero] using total.sub hD
