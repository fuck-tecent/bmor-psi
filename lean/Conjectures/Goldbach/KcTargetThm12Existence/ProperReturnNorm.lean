import Conjectures.Goldbach.KcTargetThm12Existence.PartialReturnFibers
import Conjectures.Goldbach.KcTargetThm12Existence.UnmatchedReturn

-- From PartialReturnRow.
section

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def properReturnIndex (I : Finset ℕ) : Prop := I.Nonempty ∧ (P.Jp \ I).Nonempty

def properReturnSaving (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ P.k * ((4 * (10 ^ 12 + 1) * 30 ^ P.k + 33) *
    (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-1 / 5 : ℝ)))

private theorem rawTargets_split_matched {u : Vertex} (z : P.Memory) {I : Finset ℕ}
    (hYH : 4 * P.Y ≤ P.H) :
    (∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v) =
      (∑ v ∈ P.matchedReturningTargets u z I, P.rowMass u z v) +
      ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.rawUnmatchedTargets u z I T, P.rowMass u z v := by
  let q (v : Vertex) := ∀ i ∈ I, P.matchesLine u z v i
  let Tset := P.productsOn (P.Jp \ I)
  let A := P.matchedReturningTargets u z I
  let Tf (v : Vertex) := P.partProd u v (P.Jp \ I)
  have hs (T : ℕ) :
      (P.rawTargets u z I T).filter (fun v => ¬ q v) = P.rawUnmatchedTargets u z I T := by
    ext v
    simp only [Finset.mem_filter, q, rawUnmatchedTargets]
    push Not
    rfl
  have ha (T : ℕ) : (P.rawTargets u z I T).filter q = A.filter (fun v => Tf v = T) := by
    ext v
    simp only [Finset.mem_filter, q, Tf, A, matchedReturningTargets, rawTargets, cohort]
    tauto
  have he (T : ℕ) :
      (∑ v ∈ P.rawTargets u z I T, P.rowMass u z v) =
        (∑ v ∈ A.filter (fun v => Tf v = T), P.rowMass u z v) +
        ∑ v ∈ P.rawUnmatchedTargets u z I T, P.rowMass u z v := by
    rw [← hs, ← ha]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hm (v : Vertex) (hv : v ∈ A) : Tf v ∈ Tset :=
    P.part_mem (Finset.mem_filter.mp hv).2.1 hYH Finset.sdiff_subset
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to hm]

private theorem proper_complement_mass {I : Finset ℕ} (hJ : P.Jp.card = P.k)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    1 ≤ (30 : ℝ) ^ P.k * VV P.lam P.H (P.Jp \ I) := by
  let K := P.Jp \ I
  have hcard : K.card ≤ P.k := (Finset.card_le_card Finset.sdiff_subset).trans_eq hJ
  have hW : 0 ≤ VV P.lam P.H K := Finset.prod_nonneg fun j hj => by
    linarith [hv j (Finset.mem_sdiff.mp hj).1]
  calc
    (1 : ℝ) = ∏ _ ∈ K, (1 : ℝ) := by simp
    _ ≤ ∏ j ∈ K, 30 * Vj P.lam P.H j := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      (fun j hj => by linarith [hv j (Finset.mem_sdiff.mp hj).1])
    _ = (30 : ℝ) ^ K.card * VV P.lam P.H K := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) hW

/-- The complete physical row sum for one nonempty, proper set of returns. -/
theorem raw_sum_proper_return (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y)
    (hYH : 4 * P.Y ≤ P.H) {u : Vertex} (hu : u ∈ P.states) (hs : 0 < P.s) (z : P.Memory)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) (hproper : P.properReturnIndex I) (m : ℕ)
    (hm : (P.support z).card ≤ m) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.rawTargets u z I T, P.rowMass u z v ≤
      (P.slotNumber : ℝ) * ((3 : ℝ) ^ P.k * P.properReturnSaving m) * VV P.lam P.H (P.Jp \ I) := by
  let W := VV P.lam P.H (P.Jp \ I)
  let A := P.candidateBound u z I
  let E := Real.exp (-P.firstScale)
  let Y' := (P.Y : ℝ) ^ (-1 / 5 : ℝ)
  let B := 4 * ((10 : ℝ) ^ 12 + 1)
  have hW : 0 ≤ W := (P.subinterval_mass I hI hJ hv).1.le
  have hA : 0 ≤ A := by unfold A candidateBound; positivity
  have hY' : 0 ≤ Y' := by unfold Y'; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hg := P.matchedReturning_sum hH hJ hD hY hu hs z hI hproper.1 hproper.2
  have hb := P.rawUnmatched_active_sum hH hJ hu hs z hI
  have hOne : 1 ≤ (30 : ℝ) ^ P.k * W := P.proper_complement_mass (I := I) hJ hv
  have hgood : (∑ v ∈ P.matchedReturningTargets u z I, P.rowMass u z v) ≤
      A * (3 : ℝ) ^ P.k * ((B * 30 ^ P.k) * (E + Y')) * W := by
    refine hg.trans ?_
    change A * ((3 : ℝ) ^ P.k * B * (E + Y')) ≤ _
    exact (le_mul_of_one_le_right (by positivity) hOne).trans_eq (by ring)
  have hbad : (∑ T ∈ P.productsOn (P.Jp \ I),
      ∑ v ∈ P.rawUnmatchedTargets u z I T, P.rowMass u z v) ≤
      A * (3 : ℝ) ^ P.k * (33 * (E + Y')) * W := by
    refine hb.trans ?_
    change (33 * A * (3 : ℝ) ^ P.k * E) * W ≤ _
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show E ≤ E + Y' from le_add_of_nonneg_right hY')
        (show 0 ≤ (33 : ℝ) * A * (3 : ℝ) ^ P.k by positivity)) hW
    exact he.trans_eq (by ring)
  rw [P.rawTargets_split_matched z hYH]
  calc
    _ ≤ A * (3 : ℝ) ^ P.k * (((B * 30 ^ P.k) + 33) * (E + Y')) * W :=
      (add_le_add hgood hbad).trans_eq (by ring)
    _ ≤ (P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k *
        ((3 : ℝ) ^ P.k * (((B * 30 ^ P.k) + 33) * (E + Y'))) * W := by
      calc
        _ = A * ((3 : ℝ) ^ P.k * (((B * 30 ^ P.k) + 33) * (E + Y'))) * W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (P.max_support_factor u z I m hH hJ hu hI hm)
            (by positivity)) hW
    _ = _ := by unfold properReturnSaving; dsimp only [A, B, E, Y', W]; ring

theorem raw_proper_return_rows (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hYH : 4 * P.Y ≤ P.H) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    ∑ y, (if P.rowFlag P.properReturnIndex x y then ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ else 0) ≤
      (180 : ℝ) ^ P.k * P.properReturnSaving m := by
  have hnonneg : 0 ≤ P.properReturnSaving m := by unfold properReturnSaving; positivity
  have h := P.row_from_intervals (rawKernel P.ψ P.Y) m x P.properReturnIndex
    hη sc.dOne hYH sc.card hv ((3 : ℝ) ^ P.k * P.properReturnSaving m) (by positivity) (fun hm I hI hp => by
      refine (Finset.sum_le_sum (fun T _ => P.physical_raw_le x.2 I T hψ sc.dOne)).trans ?_
      exact P.raw_sum_proper_return hH sc.card sc.dOne sc.yOne hYH x.1.property
        (by linarith [sc.sRange.1]) x.2 hI hp m hm hv)
  simpa only [show (180 : ℝ) = 60 * 3 by norm_num, mul_pow, mul_assoc] using h

end

end KcThm26.CM.MomentParams

end

-- From ProperReturnNorm.
section

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def properOnly (G : P.states → Prop) (x y : P.Space) : Prop :=
  (G x.1 ∧ G y.1) ∧ P.rowFlag P.properReturnIndex x y ∧ P.rowFlag (· = ∅) y x

def rawProperOnly (G : P.states → Prop) (m : ℕ) (x y : P.Space) : ℂ :=
  if P.properOnly G x y then P.kernelMatrix (rawKernel P.ψ P.Y) m x y else 0

def rawProperOnlyRev (G : P.states → Prop) (m : ℕ) (x y : P.Space) : ℂ :=
  if P.properOnly G y x then P.kernelMatrix (rawKernel P.ψ P.Y) m x y else 0

set_option maxHeartbeats 1200000 in
theorem rawProperOnly_pair_bound (G : P.states → Prop) (m : ℕ) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψsymm : ∀ t, P.ψ (-t) = P.ψ t) (hYH : 4 * P.Y ≤ P.H)
    (h40 : 40 ≤ P.firstScale) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    let R := (180 : ℝ) ^ P.k * P.properReturnSaving m
    let C := (180 : ℝ) ^ P.k * (33 + P.rawSaving m)
    weightedBound P.weight (fun x y => P.rawProperOnly G m x y + P.rawProperOnlyRev G m x y)
      (2 * (Real.sqrt R * Real.sqrt C)) := by
  let R := (180 : ℝ) ^ P.k * P.properReturnSaving m
  let C := (180 : ℝ) ^ P.k * (33 + P.rawSaving m)
  let K := P.kernelMatrix (rawKernel P.ψ P.Y) m
  have hR : 0 ≤ R := by unfold R properReturnSaving; positivity
  have hS : 0 ≤ P.rawSaving m := by unfold rawSaving; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hrow (x : P.Space) : ∑ y, (if P.properOnly G x y then ‖K x y‖ else 0) ≤ R := by
    refine (Finset.sum_le_sum (fun y _ => ?_)).trans
      (P.raw_proper_return_rows m x hH sc hη hψ hYH hv)
    by_cases h : P.properOnly G x y
    · rw [ite_eq_left h, ite_eq_left h.2.1]
    · simp only [ite_eq_right h]
      split <;> positivity
  have hcol (y : P.Space) : ∑ x, (if P.properOnly G x y then ‖K y x‖ else 0) ≤ C := by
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
  have h₁ : weightedBound P.weight (P.rawProperOnly G m) (Real.sqrt R * Real.sqrt C) :=
    symmetric_schur P.weight_nonneg K hbalance (P.properOnly G) hR hC hrow hcol
  have h₂ : weightedBound P.weight (P.rawProperOnlyRev G m) (Real.sqrt C * Real.sqrt R) :=
    symmetric_schur P.weight_nonneg K hbalance (fun x y => P.properOnly G y x) hC hR hcol hrow
  have h := bound_sum h₁ h₂
  convert h using 1
  ring

end

end KcThm26.CM.MomentParams

end
