import Conjectures.Goldbach.KcTargetThm12Existence.UnmatchedReturn

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open scoped BigOperators

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def fullUnmatched (u : Vertex) (z : P.Memory) (v : Vertex) : Prop :=
  P.returnIndices u z v = P.Jp ∧ ∃ i ∈ P.Jp, ¬ P.matchesLine u z v i

def unmatchedFullSaving (m : ℕ) : ℝ :=
  P.scalarFactor * (33 * (P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k * (3 : ℝ) ^ P.k *
    Real.exp (-P.firstScale))

set_option maxHeartbeats 1800000 in
theorem raw_unmatched_full_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    ∑ y, (if P.fullUnmatched x.1.val x.2 y.1.val then ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ else 0) ≤
      P.unmatchedFullSaving m := by
  let u := x.1.val
  let z := x.2
  let Q := P.fullUnmatched u z
  let K := rawKernel P.ψ P.Y
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos (fun j hj => by linarith [hv j hj])
  have hf : 0 ≤ P.scalarFactor := P.factor_nonneg hV
  by_cases hm : (P.support z).card ≤ m
  · let A := P.states.filter (fun v => P.allowed u v ∧ Q v)
    have hs : A.filter (rawDet u) = P.rawUnmatchedTargets u z P.Jp 1 := by
      ext v
      simp only [A, Q, fullUnmatched, rawUnmatchedTargets, rawTargets, cohort,
        Finset.mem_filter, Finset.sdiff_self, partProd, Finset.prod_empty]
      tauto
    have hphys : ∑ v ∈ A, P.physicalRow K u z v ≤ ∑ v ∈ P.rawUnmatchedTargets u z P.Jp 1, P.rowMass u z v := by
      have he : (∑ v ∈ A.filter (rawDet u), P.rowMass u z v) =
          ∑ v ∈ A, if rawDet u v then P.rowMass u z v else 0 := by
        simp only [Finset.sum_filter]
      rw [← hs, he]
      refine Finset.sum_le_sum fun v hvA => ?_
      have ha : P.allowed u v := (Finset.mem_filter.mp hvA).2.1
      have hh : frequency u v = (departing u v : ℤ) - (incoming u v : ℤ) ↔ rawDet u v :=
        P.raw_hit_iff ha sc.dOne
      by_cases hr : rawDet u v
      · rw [ite_eq_left hr]
        have hn : 0 ≤ P.rowMass u z v := by unfold rowMass; positivity
        have he := (hψ ((frequency u v : ℝ) / (P.Y : ℝ))).2
        simp only [physicalRow, K, rawKernel, ite_eq_left (hh.mpr hr), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hψ _).1]
        exact mul_le_of_le_one_left hn he
      · simp only [physicalRow, K, rawKernel, ite_eq_right (hh.not.mpr hr), norm_zero,
          zero_mul, ite_eq_right hr, le_refl]
    have hr := P.rawUnmatched_rowMass hH sc.card x.1.property (by linarith [sc.sRange.1])
      z (I := P.Jp) le_rfl 1
    simp only [Nat.cast_one, div_one] at hr
    calc
      _ ≤ P.scalarFactor * (∑ v ∈ A, P.physicalRow K u z v) :=
        P.row_compression K m x Q sc.dOne hη hV
      _ ≤ P.scalarFactor *
          (33 * P.candidateBound u z P.Jp * ((3 : ℝ) ^ P.k * Real.exp (-P.firstScale))) :=
        mul_le_mul_of_nonneg_left (hphys.trans hr) hf
      _ ≤ _ := by
        have hcap := P.max_support_factor u z P.Jp m hH sc.card x.1.property le_rfl hm
        have hr := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 33))
            (show 0 ≤ (3 : ℝ) ^ P.k * Real.exp (-P.firstScale) by positivity)) hf
        exact hr.trans_eq (by unfold unmatchedFullSaving; ring)
  · have hzero (y : P.Space) : P.kernelMatrix K m x y = 0 := by
      have hm' : ¬ (P.support x.2).card ≤ m := hm
      simp [kernelMatrix, hm']
    change (∑ y, if Q y.1.val then ‖P.kernelMatrix K m x y‖ else 0) ≤ _
    simp only [hzero, norm_zero, ite_self, Finset.sum_const_zero]
    unfold unmatchedFullSaving
    positivity

def fullMismatchOnly (G : P.states → Prop) (x y : P.Space) : Prop :=
  (G x.1 ∧ G y.1) ∧ P.fullUnmatched x.1.val x.2 y.1.val ∧ P.rowFlag (· = ∅) y x

def rawFullMismatchOnly (G : P.states → Prop) (m : ℕ) (x y : P.Space) : ℂ :=
  if P.fullMismatchOnly G x y then P.kernelMatrix (rawKernel P.ψ P.Y) m x y else 0

def rawFullMismatchOnlyRev (G : P.states → Prop) (m : ℕ) (x y : P.Space) : ℂ :=
  if P.fullMismatchOnly G y x then P.kernelMatrix (rawKernel P.ψ P.Y) m x y else 0

set_option maxHeartbeats 1200000 in
theorem rawFullMismatchOnly_pair_bound (G : P.states → Prop) (m : ℕ) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψsymm : ∀ t, P.ψ (-t) = P.ψ t) (hYH : 4 * P.Y ≤ P.H)
    (h40 : 40 ≤ P.firstScale) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    let R := P.unmatchedFullSaving m
    let C := (180 : ℝ) ^ P.k * (33 + P.rawSaving m)
    weightedBound P.weight (fun x y => P.rawFullMismatchOnly G m x y + P.rawFullMismatchOnlyRev G m x y)
      (2 * (Real.sqrt R * Real.sqrt C)) := by
  let R := P.unmatchedFullSaving m
  let C := (180 : ℝ) ^ P.k * (33 + P.rawSaving m)
  let K := P.kernelMatrix (rawKernel P.ψ P.Y) m
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos (fun j hj => by linarith [hv j hj])
  have hf : 0 ≤ P.scalarFactor := P.factor_nonneg hV
  have hR : 0 ≤ R := by unfold R unmatchedFullSaving; positivity
  have hS : 0 ≤ P.rawSaving m := by unfold rawSaving; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hrow (x : P.Space) : ∑ y, (if P.fullMismatchOnly G x y then ‖K x y‖ else 0) ≤ R := by
    refine (Finset.sum_le_sum (fun y _ => ?_)).trans (P.raw_unmatched_full_rows m x hH sc hη hψ hv)
    by_cases h : P.fullMismatchOnly G x y
    · rw [ite_eq_left h, ite_eq_left h.2.1]
    · rw [ite_eq_right h]
      split <;> positivity
  have hcol (y : P.Space) : ∑ x, (if P.fullMismatchOnly G x y then ‖K y x‖ else 0) ≤ C := by
    have hc := P.raw_rows m y hH sc hη hψ hYH h40 hv (fun _ => True) (33 + P.rawSaving m)
      (by positivity) (fun _ => by linarith) (by linarith)
    have he : (∑ x : P.Space, if P.rowFlag (fun _ => True) y x then ‖K y x‖ else 0) =
        ∑ x : P.Space, ‖K y x‖ :=
      Finset.sum_congr rfl fun x _ => ite_eq_left (show P.rowFlag (fun _ => True) y x from trivial)
    rw [he] at hc
    calc
      _ ≤ ∑ x, ‖K y x‖ := Finset.sum_le_sum (fun x _ => by
        split <;> first | exact le_rfl | exact norm_nonneg _)
      _ ≤ _ := hc
  have hbalance := P.kernel_balance (raw_symmetry hψsymm P.Y) m
  have h₁ : weightedBound P.weight (P.rawFullMismatchOnly G m) (Real.sqrt R * Real.sqrt C) :=
    symmetric_schur P.weight_nonneg K hbalance (P.fullMismatchOnly G) hR hC hrow hcol
  have h₂ : weightedBound P.weight (P.rawFullMismatchOnlyRev G m) (Real.sqrt C * Real.sqrt R) :=
    symmetric_schur P.weight_nonneg K hbalance (fun x y => P.fullMismatchOnly G y x) hC hR hcol hrow
  have h := bound_sum h₁ h₂
  convert h using 1
  ring

end

end KcThm26.CM.MomentParams
