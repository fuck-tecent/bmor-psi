import Mathlib
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Base

/-! Section 10, Proposition A.11 (owner KTa3): absolute row sums of the raw linked part that keep
the edge weight.

* `kernel_ew_zero`: the kernel vanishes where the edge weight vanishes.
* `row_cell`: the analogue of `row_from_intervals` in which the physical rows keep the indicator
  `ew ≠ 0` (all rows, no restriction on the returning indices).
* `empty_cell_sum`: the rows in which all the arriving primes are born: at most
  `33 · 3^k / T` times the number of cofactors `d` that carry such a move with `ew ≠ 0`
  (`bornGood`).
* `raw_rows_cell`: the full absolute row sums of the raw part are at most
  `60^k (3^k ε + 33 · 3^k G)` when every cofactor gives `∑_T [bornGood] / T ≤ G V`. -/

namespace KcShift95.Wide

open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W

noncomputable section

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem kernel_ew_zero (P : ModelParamsW) (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x y : P.Space)
    (h : P.ew.w x.1.val y.1.val = 0) : P.kernelMatrix K m x y = 0 := by
  simp [K95W.MomentParams.kernelMatrix, K95W.MomentParams.prefactor, h]

set_option maxHeartbeats 1800000 in
theorem row_cell (P : ModelParamsW) (K : ℤ → ℕ → ℕ → ℂ) (m : ℕ) (x : P.Space)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hD : 1 ≤ P.D) (hYH : 4 * P.Y ≤ P.H)
    (hJ : P.Jp.card = P.k) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) (G : ℝ) (hG : 0 ≤ G)
    (h : (P.support x.2).card ≤ m → ∀ I ⊆ P.Jp,
      ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T,
        (if P.ew.w x.1.val v ≠ 0 then P.physicalRow K x.1.val x.2 v else 0) ≤
        (P.slotNumber : ℝ) * G * VV P.lam P.H (P.Jp \ I)) :
    ∑ y, ‖P.kernelMatrix K m x y‖ ≤ (60 : ℝ) ^ P.k * G := by
  have hV : 0 < VV P.lam P.H P.Jp :=
    Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  by_cases hm : (P.support x.2).card ≤ m
  · have hr := P.row_compression K m x (fun v => P.ew.w x.1.val v ≠ 0) hD hη hV
    refine le_trans (le_of_eq ?_) (hr.trans ?_)
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases he : P.ew.w x.1.val y.1.val = 0
      · simp [he, kernel_ew_zero P K m x y he]
      · simp [he]
    have hpart := P.physical_partition x.1.val x.2 (fun _ => True)
      (fun v => if P.ew.w x.1.val v ≠ 0 then P.physicalRow K x.1.val x.2 v else 0) hYH
    rw [Finset.sum_filter] at hpart
    let Z := P.Jp.powerset.filter (fun _ : Finset ℕ => True)
    let N : ℝ := P.slotNumber
    let V := VV P.lam P.H P.Jp
    have hN : 0 < N := by unfold N K95W.MomentParams.slotNumber; positivity
    have hsum : (∑ I ∈ Z, ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T,
          (if P.ew.w x.1.val v ≠ 0 then P.physicalRow K x.1.val x.2 v else 0)) ≤
          (2 : ℝ) ^ P.k * (N * G * (30 ^ P.k * V)) := by
      apply sum_const_card_bound Z _ (by positivity)
      · have hc := (Finset.card_le_card (Finset.filter_subset (fun _ : Finset ℕ => True)
          P.Jp.powerset)).trans_eq (Finset.card_powerset P.Jp)
        rw [hJ] at hc
        exact_mod_cast hc
      · intro I hI
        have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        exact (h hm I hsub).trans
          (mul_le_mul_of_nonneg_left (P.subinterval_mass I hsub hJ hv).2 (mul_nonneg hN.le hG))
    refine le_trans (mul_le_mul_of_nonneg_left (c := (2 : ℝ) ^ P.k * (N * G * (30 ^ P.k * V)))
      ?_ (P.factor_nonneg hV)) ?_
    · rw [Finset.sum_filter]
      calc _ = ∑ v ∈ P.states, (if P.allowed x.1.val v ∧ True then
              (if P.ew.w x.1.val v ≠ 0 then P.physicalRow K x.1.val x.2 v else 0) else 0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases ha : P.allowed x.1.val v <;> by_cases he : P.ew.w x.1.val v = 0 <;>
              simp [ha, he]
        _ = ∑ I ∈ Z, ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.cohort x.1.val x.2 I T,
              (if P.ew.w x.1.val v ≠ 0 then P.physicalRow K x.1.val x.2 v else 0) := by
            convert hpart
        _ ≤ _ := hsum
    · change 1 / (N * V) * _ ≤ _
      rw [show (60 : ℝ) = 2 * 30 by norm_num, mul_pow]
      apply le_of_eq
      field_simp [hN.ne', hV.ne', show V ≠ 0 from hV.ne']
  · have hz (y : P.Space) : P.kernelMatrix K m x y = 0 := by
      simp [K95W.MomentParams.kernelMatrix, hm]
    simp only [hz, norm_zero, Finset.sum_const_zero]
    positivity

theorem physical_raw_le_ew (P : ModelParamsW) {u : Vertex} (z : P.Memory) (I : Finset ℕ)
    (T : ℕ) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hD : 1 ≤ P.D) :
    ∑ v ∈ P.cohort u z I T,
        (if P.ew.w u v ≠ 0 then P.physicalRow (rawKernel P.ψ P.Y) u z v else 0) ≤
      ∑ v ∈ P.rawTargets u z I T, (if P.ew.w u v ≠ 0 then P.rowMass u z v else 0) := by
  rw [K95W.MomentParams.rawTargets, Finset.sum_filter]
  refine Finset.sum_le_sum fun v hv => ?_
  have ha := (Finset.mem_filter.mp hv).2.1
  have he : K95W.MomentParams.frequency u v = (K95W.MomentParams.departing u v : ℤ) -
      K95W.MomentParams.incoming u v ↔ K95W.MomentParams.rawDet u v := P.raw_hit_iff ha hD
  have hmass : 0 ≤ P.rowMass u z v := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hw : P.ew.w u v = 0
  · simp [hw]
  · simp only [ne_eq, hw, not_false_eq_true, ite_true]
    change ‖rawKernel P.ψ P.Y _ _ _‖ * _ ≤ _
    by_cases h : K95W.MomentParams.rawDet u v
    · rw [ite_eq_left h, rawKernel, ite_eq_left (he.mpr h), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hψ _).1]
      exact (mul_le_mul_of_nonneg_right (hψ _).2 hmass).trans_eq (one_mul _)
    · rw [ite_eq_right h, rawKernel, ite_eq_right (he.not.mpr h), norm_zero, zero_mul]

/-- A born move from `u` with arriving product `T`, cofactor `d` and nonzero edge weight. -/
def bornGood (P : ModelParamsW) (u : Vertex) (z : P.Memory) (T d : ℕ) : Prop :=
  ∃ v ∈ P.rawTargets u z ∅ T, u.2.gcd v.2 = d ∧ P.ew.w u v ≠ 0

theorem incoming_of_cohort_empty (P : ModelParamsW) {u v : Vertex} {z : P.Memory} {T : ℕ}
    (hv : v ∈ P.cohort u z ∅ T) :
    K95W.MomentParams.incoming u v = T ∧ P.allowed u v ∧ v ∈ P.states := by
  obtain ⟨hvs, ha, _, ht⟩ := Finset.mem_filter.mp hv
  refine ⟨?_, ha, hvs⟩
  have h1 : v.2 / Nat.gcd u.2 v.2 ∈ P.active := ha.2.1
  have h2 : KcThm26.CM.IsActiveProd P.lam P.H P.Jp (v.2 / Nat.gcd u.2 v.2) :=
    (Finset.mem_filter.mp h1).2
  have he : v.2 / Nat.gcd u.2 v.2 = ∏ i ∈ P.Jp, P.incomingFactor u v i :=
    (KcThm26.CM.K95W.factors_spec h2).2
  have hp : P.partProd u v (P.Jp \ ∅) = ∏ i ∈ P.Jp, P.incomingFactor u v i := by
    unfold K95W.MomentParams.partProd
    rw [Finset.sdiff_empty]
  show v.2 / Nat.gcd u.2 v.2 = T
  rw [he, ← hp, ht]

set_option maxHeartbeats 1800000 in
theorem empty_cell_sum (P : ModelParamsW) {u : Vertex} (hu : u ∈ P.states) (z : P.Memory)
    (T : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hs : 0 < P.s) :
    ∑ v ∈ P.rawTargets u z ∅ T, (if P.ew.w u v ≠ 0 then P.rowMass u z v else 0) ≤
      33 * (3 ^ P.k / (T : ℝ)) *
        ∑ d ∈ P.cofactors u.2, (if bornGood P u z T d then (1 : ℝ) else 0) := by
  set S := (P.rawTargets u z ∅ T).filter (fun v => P.ew.w u v ≠ 0) with hS
  have hL : ∑ v ∈ P.rawTargets u z ∅ T, (if P.ew.w u v ≠ 0 then P.rowMass u z v else 0) =
      ∑ v ∈ S, P.rowMass u z v := by rw [hS, Finset.sum_filter]
  rw [hL]
  have hmap : ∀ v ∈ S, u.2.gcd v.2 ∈ P.cofactors u.2 := by
    intro v hv
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    exact (P.admissible_divisor hu (incoming_of_cohort_empty P hc).2.1).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  set F := S.filter (fun v => u.2.gcd v.2 = d) with hF
  by_cases hne : F.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hg : bornGood P u z T d := by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv₀
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
      exact ⟨v₀, h3, h2, h4⟩
    rw [if_pos hg, mul_one]
    have hcard : F.card ≤ 33 := by
      apply P.raw_fixed_product (c := T * d) hu hs F
      intro v hv
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
      obtain ⟨h3, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨hc, hraw⟩ := Finset.mem_filter.mp h3
      obtain ⟨hin, ha, hvs⟩ := incoming_of_cohort_empty P hc
      have har := P.allowed_arithmetic hH hu hvs ha
      refine ⟨hvs, ?_, hraw⟩
      rw [har.2.2.2.1, hin]
      show T * u.2.gcd v.2 = T * d
      rw [h2]
    have hw : ∀ v ∈ F, P.rowMass u z v ≤ 3 ^ P.k / (T : ℝ) := by
      intro v hv
      have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1
      exact P.cohort_weight z ∅ T hc hH hJ hu
    refine (Finset.sum_le_card_nsmul F _ _ hw).trans ?_
    rw [nsmul_eq_mul]
    have h0 : (0 : ℝ) ≤ 3 ^ P.k / (T : ℝ) := by positivity
    have : (F.card : ℝ) ≤ 33 := by exact_mod_cast hcard
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have h0 : (0 : ℝ) ≤ 3 ^ P.k / (T : ℝ) := by positivity
    split <;> positivity

set_option maxHeartbeats 1800000 in
/-- The full absolute row sums of the raw part, keeping the edge weight. -/
theorem raw_rows_cell (P : ModelParamsW) (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (h40 : 40 ≤ P.firstScale)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) (Gc : ℝ) (hGc : 0 ≤ Gc)
    (hcell : (P.support x.2).card ≤ m → ∀ d ∈ P.cofactors x.1.val.2,
      ∑ T ∈ P.productsOn P.Jp,
        (if bornGood P x.1.val x.2 T d then (1 : ℝ) / (T : ℝ) else 0) ≤
        Gc * VV P.lam P.H P.Jp) :
    ∑ y, ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ ≤
      (60 : ℝ) ^ P.k * (3 ^ P.k * P.rawSaving m + 33 * 3 ^ P.k * Gc) := by
  have hJ := sc.card
  have hs : 0 < P.s := by linarith [sc.sRange.1]
  have hrs0 : 0 ≤ P.rawSaving m := by unfold K95W.MomentParams.rawSaving; positivity
  have h3 : (0 : ℝ) ≤ 3 ^ P.k := by positivity
  apply row_cell P _ m x hη sc.dOne hYH hJ hv _ (by positivity)
  intro hm I hI
  refine (Finset.sum_le_sum (fun T _ => physical_raw_le_ew P x.2 I T hψ sc.dOne)).trans ?_
  have hN : (0 : ℝ) ≤ P.slotNumber := by positivity
  have hW : 0 ≤ VV P.lam P.H (P.Jp \ I) := (P.subinterval_mass I hI hJ hv).1.le
  obtain rfl | hI' := I.eq_empty_or_nonempty
  · rw [Finset.sdiff_empty] at hW ⊢
    have hstep : ∀ T ∈ P.productsOn P.Jp,
        ∑ v ∈ P.rawTargets x.1.val x.2 ∅ T,
          (if P.ew.w x.1.val v ≠ 0 then P.rowMass x.1.val x.2 v else 0) ≤
        33 * 3 ^ P.k * ∑ d ∈ P.cofactors x.1.val.2,
          (if bornGood P x.1.val x.2 T d then (1 : ℝ) / (T : ℝ) else 0) := by
      intro T _
      refine (empty_cell_sum P x.1.property x.2 T hH hJ hs).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split <;> ring
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hc : ((P.cofactors x.1.val.2).card : ℝ) ≤ P.slotNumber := by
      exact_mod_cast P.cofactors_card hH hJ x.1.property
    have hb : ∑ d ∈ P.cofactors x.1.val.2, ∑ T ∈ P.productsOn P.Jp,
        (if bornGood P x.1.val x.2 T d then (1 : ℝ) / (T : ℝ) else 0) ≤
        (P.slotNumber : ℝ) * (Gc * VV P.lam P.H P.Jp) :=
      sum_const_card_bound _ _ (mul_nonneg hGc hW) hc (hcell hm)
    have hb' := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 33 * 3 ^ P.k)
    have hx : 0 ≤ (P.slotNumber : ℝ) * (3 ^ P.k * P.rawSaving m) * VV P.lam P.H P.Jp := by
      positivity
    nlinarith
  · have hle : ∀ T ∈ P.productsOn (P.Jp \ I),
        ∑ v ∈ P.rawTargets x.1.val x.2 I T,
          (if P.ew.w x.1.val v ≠ 0 then P.rowMass x.1.val x.2 v else 0) ≤
        ∑ v ∈ P.rawTargets x.1.val x.2 I T, P.rowMass x.1.val x.2 v := by
      intro T _
      refine Finset.sum_le_sum fun v _ => ?_
      have hmass : 0 ≤ P.rowMass x.1.val x.2 v := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      split <;> linarith
    refine (Finset.sum_le_sum hle).trans ?_
    refine (P.active_sum_raw x.1.property x.2 hI hI' hH hJ hYH hs m hm h40 hv).trans ?_
    have hx : 0 ≤ (P.slotNumber : ℝ) * (33 * 3 ^ P.k * Gc) * VV P.lam P.H (P.Jp \ I) := by
      positivity
    nlinarith

end

end KcShift95.Wide
