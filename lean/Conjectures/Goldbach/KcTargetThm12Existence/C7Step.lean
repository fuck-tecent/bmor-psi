import Conjectures.Goldbach.KcTargetThm12Existence.RawStoreClassification
import Conjectures.Goldbach.KcTargetThm12Existence.RawStoreAdjoint
import Conjectures.Goldbach.KcTargetThm12Existence.RawBothReturning
import Conjectures.Goldbach.KcTargetThm12Existence.ProperReturnNorm
import Conjectures.Goldbach.KcTargetThm12Existence.FullUnmatchedNorm
import Conjectures.Goldbach.KcTargetThm12Existence.StrongMomentMask

-- From RawMomentSplit.
section

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

private theorem split_return_sets (S A B : Finset ℕ) (hA : A ⊆ S) (hB : B ⊆ S) (hS : S.Nonempty)
    (badA badB : Prop) (w : ℂ) :
    (if A = ∅ ∧ B = ∅ then 0 else w) =
      (if A.Nonempty ∧ B.Nonempty then w else 0) +
      ((if (A.Nonempty ∧ (S \ A).Nonempty) ∧ B = ∅ then w else 0) +
        (if (B.Nonempty ∧ (S \ B).Nonempty) ∧ A = ∅ then w else 0)) +
      (((if (A = S ∧ badA) ∧ B = ∅ then w else 0) +
        (if (B = S ∧ badB) ∧ A = ∅ then w else 0)) +
        ((if A = ∅ ∧ B = S ∧ ¬ badB then w else 0) +
          (if B = ∅ ∧ A = S ∧ ¬ badA then w else 0))) := by
  have hSne := hS.ne_empty
  have hcA : (S \ A).Nonempty ↔ A ≠ S := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    exact not_congr ⟨fun h => Finset.Subset.antisymm hA h, fun h => h ▸ Finset.Subset.rfl⟩
  have hcB : (S \ B).Nonempty ↔ B ≠ S := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    exact not_congr ⟨fun h => Finset.Subset.antisymm hB h, fun h => h ▸ Finset.Subset.rfl⟩
  obtain hzeroA | hneA := A.eq_empty_or_nonempty
  · obtain hzeroB | hneB := B.eq_empty_or_nonempty
    · simp [hzeroA, hzeroB, Ne.symm hSne]
    · by_cases hfull : B = S <;> by_cases hb : badB <;>
        simp [hzeroA, hneB, hneB.ne_empty, hfull, hb, hcB, hSne, Ne.symm hSne]
  · obtain hzeroB | hneB := B.eq_empty_or_nonempty
    · by_cases hfull : A = S <;> by_cases ha : badA <;>
        simp [hzeroB, hneA, hneA.ne_empty, hfull, ha, hcA, hSne, Ne.symm hSne]
    · simp [hneA, hneB, hneA.ne_empty, hneB.ne_empty]

set_option maxHeartbeats 1300000 in
theorem raw_masked_off_partition (G : P.states → Prop) (m : ℕ) (hH : 4 ≤ P.H)
    (hD : 1 ≤ P.D) (hJ : P.Jp.Nonempty) (hV : 0 < VV P.lam P.H P.Jp)
    (x y : P.Space) :
    P.maskedKernel G (P.offMatrix (rawKernel P.ψ P.Y) m) x y =
      P.rawBothReturning G m x y + (P.rawProperOnly G m x y + P.rawProperOnlyRev G m x y) +
        ((P.rawFullMismatchOnly G m x y + P.rawFullMismatchOnlyRev G m x y) +
          (P.storeKernelOn G m x y + P.storeKernelOnRev G m x y)) := by
  let K := P.kernelMatrix (rawKernel P.ψ P.Y) m x y
  by_cases hK : K = 0
  · have he : P.kernelMatrix (rawKernel P.ψ P.Y) m x y = 0 := hK
    simp [maskedKernel, offMatrix, rawBothReturning, rawProperOnly, rawProperOnlyRev, rawFullMismatchOnly,
      rawFullMismatchOnlyRev, storeKernelOn, storeKernelOnRev, he]
  by_cases hG : G x.1 ∧ G y.1
  swap
  · have hGr : ¬ (G y.1 ∧ G x.1) := fun h => hG ⟨h.2, h.1⟩
    simp [maskedKernel, rawBothReturning, bothReturning, rawProperOnly, rawProperOnlyRev, properOnly,
      rawFullMismatchOnly, rawFullMismatchOnlyRev, fullMismatchOnly, storeKernelOn, storeKernelOnRev, hG, hGr]
  have hGr : G y.1 ∧ G x.1 := ⟨hG.2, hG.1⟩
  obtain ⟨ha, hraw, hx, hy, ht⟩ := P.raw_entry_data hD hK
  have har := P.allowed_symm ha
  have hrawr : rawDet y.1.val x.1.val := by
    unfold rawDet det at hraw ⊢
    linear_combination -hraw
  have htr : P.lineTransition y.1.val y.2 x.1.val x.2 ≠ 0 := by
    intro hz
    have he := P.weight_transition x y
    rw [hz, mul_zero] at he
    exact (mul_ne_zero (P.weight_pos_of_V hV x).ne' ht) he
  let A := P.returnIndices x.1.val x.2 y.1.val
  let B := P.returnIndices y.1.val y.2 x.1.val
  let badA := ∃ i ∈ P.Jp, ¬ P.matchesLine x.1.val x.2 y.1.val i
  let badB := ∃ i ∈ P.Jp, ¬ P.matchesLine y.1.val y.2 x.1.val i
  have hvac : x.2 = y.2 ↔ A = ∅ ∧ B = ∅ := by
    constructor
    · intro he
      obtain ⟨hc, hd⟩ := P.lineTransition_coherent ht
      exact ⟨P.coherent_returns_empty hH ha hd he, P.coherent_returns_empty hH har hc he.symm⟩
    · intro h
      by_contra he
      have hc := P.offdiag_coverage m x y hH he hK
      have he' : A.Nonempty ∨ B.Nonempty := hc
      simp [h.1, h.2] at he'
  have hl : P.storeAllLive m x y ↔ A = ∅ ∧ B = P.Jp ∧ ¬ badB := by
    constructor
    · intro h
      obtain ⟨hf, hr, hm⟩ := P.storeAllLive_returnSets hH h
      exact ⟨hf, hr, fun hb => by
        obtain ⟨i, hi, hbad⟩ := hb
        exact hbad (hm i hi)⟩
    · rintro ⟨hf, _, hm⟩
      refine ⟨ha, hraw, hx, hy, P.storeAllMatched_of_returnSets hH ha ht hf (fun i hi => ?_)⟩
      by_contra hh
      exact hm ⟨i, hi, hh⟩
  have hr : P.storeAllLive m y x ↔ B = ∅ ∧ A = P.Jp ∧ ¬ badA := by
    constructor
    · intro h
      obtain ⟨hf, hr, hm⟩ := P.storeAllLive_returnSets hH h
      exact ⟨hf, hr, fun hb => by
        obtain ⟨i, hi, hbad⟩ := hb
        exact hbad (hm i hi)⟩
    · rintro ⟨hf, _, hm⟩
      refine ⟨har, hrawr, hy, hx, P.storeAllMatched_of_returnSets hH har htr hf (fun i hi => ?_)⟩
      by_contra hh
      exact hm ⟨i, hi, hh⟩
  have heq := split_return_sets P.Jp A B (Finset.filter_subset _ _) (Finset.filter_subset _ _) hJ badA badB K
  rw [maskedKernel, ite_eq_left hG, offMatrix]
  simpa only [hvac, rawBothReturning, bothReturning, hG, hGr,
    true_and, rowFlag, rawProperOnly, rawProperOnlyRev, properOnly, properReturnIndex,
    rawFullMismatchOnly, rawFullMismatchOnlyRev, fullMismatchOnly, fullUnmatched,
    storeKernelOn, storeKernelOnRev, hl, hr, K, A, B, badA, badB] using heq

def c7RawNorm (m : ℕ) (Q : ℝ) : ℝ :=
  let C := (180 : ℝ) ^ P.k * (33 + P.rawSaving m)
  (180 : ℝ) ^ P.k * P.rawSaving m +
    (2 * (Real.sqrt ((180 : ℝ) ^ P.k * P.properReturnSaving m) * Real.sqrt C)) +
    ((2 * (Real.sqrt (P.unmatchedFullSaving m) * Real.sqrt C)) +
      (2 * ((P.scalarFactor * Real.sqrt (1 / (P.Y : ℝ))) * Real.sqrt (Q * P.slotNumber))))

theorem raw_masked_off_contraction (G : P.states → Prop) (m : ℕ) (hH : 4 ≤ P.H)
    (hJ : P.Jp.Nonempty) (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψe : ∀ t, P.ψ (-t) = P.ψ t) (hYH : 4 * P.Y ≤ P.H)
    (h40 : 40 ≤ P.firstScale) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hgram : ∀ n r, ∑ s, ∑ v, P.storeBlockOn G m n r v * P.storeBlockOn G m n s v ≤ Q) :
    weightedBound P.weight (P.maskedKernel G (P.offMatrix (rawKernel P.ψ P.Y) m)) (P.c7RawNorm m Q) := by
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos (fun j hj => by linarith [hv j hj])
  have hK : P.maskedKernel G (P.offMatrix (rawKernel P.ψ P.Y) m) =
      fun x y => P.rawBothReturning G m x y + (P.rawProperOnly G m x y + P.rawProperOnlyRev G m x y) +
        ((P.rawFullMismatchOnly G m x y + P.rawFullMismatchOnlyRev G m x y) +
          (P.storeKernelOn G m x y + P.storeKernelOnRev G m x y)) :=
    funext (fun x => funext (fun y => P.raw_masked_off_partition G m hH sc.dOne hJ hV x y))
  rw [hK]
  exact bound_sum
    (bound_sum (P.rawBothReturning_bound G m hH sc hη hψ hψe hYH h40 hv)
      (P.rawProperOnly_pair_bound G m hH sc hη hψ hψe hYH h40 hv))
    (bound_sum (P.rawFullMismatchOnly_pair_bound G m hH sc hη hψ hψe hYH h40 hv)
      (P.storeAll_pair_contraction_of_gram G m hH sc.dOne (Nat.zero_lt_one.trans_le sc.yOne) sc.card
        hη hψ hψe hV hQ hgram))

end

end KcThm26.CM.MomentParams

end

-- From C7RawBudget.
section

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Filter

variable (P : MomentParams)

private theorem exp_le_rpow_of_scale {L B scale : ℝ} (hL : 0 < L)
    (hscale : B * Real.log L ≤ scale) {c : ℝ} (hc : 0 < c) :
    Real.exp (-scale / c) ≤ L ^ (-B / c) := by
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  calc
    -scale / c ≤ -(B * Real.log L) / c := div_le_div_of_nonneg_right (by linarith) hc.le
    _ = _ := by ring

private theorem inv_VV_le (hJ : P.Jp.card = P.k)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    1 / VV P.lam P.H P.Jp ≤ (30 : ℝ) ^ P.k := by
  have hV := VV_lower hJ hv
  refine (one_div_le_one_div_of_le (by positivity) hV).trans_eq ?_
  simp only [one_div, inv_pow, inv_inv]

private theorem store_norm_factor {Q : ℝ} (hQ : 0 ≤ Q) (hY : 0 < (P.Y : ℝ))
    (hV : 0 < VV P.lam P.H P.Jp) :
    (P.scalarFactor * Real.sqrt (1 / (P.Y : ℝ))) *
      Real.sqrt ((Q * (P.Y : ℝ)) * P.slotNumber) =
      (1 / VV P.lam P.H P.Jp) * (Real.sqrt Q / Real.sqrt (P.slotNumber : ℝ)) := by
  have hS : 0 < (P.slotNumber : ℝ) := by unfold slotNumber; positivity
  have hY' := (Real.sqrt_pos.mpr hY).ne'
  have hS' := (Real.sqrt_pos.mpr hS).ne'
  have he : Real.sqrt (P.slotNumber : ℝ) / (P.slotNumber : ℝ) =
      1 / Real.sqrt (P.slotNumber : ℝ) := by
    rw [div_eq_div_iff hS.ne' hS']
    simpa only [one_mul] using Real.mul_self_sqrt hS.le
  rw [Real.sqrt_mul (mul_nonneg hQ hY.le), Real.sqrt_mul hQ, one_div, Real.sqrt_inv]
  calc
    _ = (1 / VV P.lam P.H P.Jp) *
        (Real.sqrt Q * (Real.sqrt (P.slotNumber : ℝ) / (P.slotNumber : ℝ))) := by
      unfold scalarFactor
      field_simp [hY', hS.ne', hV.ne']
    _ = _ := by rw [he, mul_one_div]

set_option maxHeartbeats 1400000 in
/-- The sharp two powers of the slots and the mark and scale savings in C.7.
The auxiliary exponent t is strictly between F and both raw slot exponents. -/
theorem c7RawNorm_le_of_scales {t u ρ B Q : ℝ} (ht : 0 < t)
    (hu : t ≤ u / 2) (huρ : t ≤ u - ρ)
    (hB1 : 4 * (2 * (P.k : ℝ) + t) ≤ B) (hB2 : 5 * (2 * (P.k : ℝ) + 2 * t) ≤ B)
    (hQ : 0 ≤ Q) (m : ℕ) (hL : 2 ≤ LL P.H)
    (hms : (m : ℝ) ≤ LL P.H) (hmρ : (m : ℝ) ≤ 2 * (P.k : ℝ) * LL P.H ^ ρ)
    (hslots : LL P.H ^ u ≤ (P.slotNumber : ℝ))
    (hscale : B * Real.log (LL P.H) ≤ P.firstScale) (hy : LL P.H ^ B ≤ (P.Y : ℝ))
    (hJ : P.Jp.card = P.k) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    let A := (180 : ℝ) ^ P.k
    let C := A * (33 + (2 * (P.k : ℝ) + 100))
    let Cr := A * (2 * (4 * (10 ^ 12 + 1) * (30 : ℝ) ^ P.k + 33))
    let Cm := 33 * (90 : ℝ) ^ P.k
    let Cs := 2 * (30 : ℝ) ^ P.k * Real.sqrt Q
    P.c7RawNorm m (Q * (P.Y : ℝ)) ≤
      (A * (2 * (P.k : ℝ) + 100) + 2 * (Real.sqrt Cr * Real.sqrt C) +
        (2 * (Real.sqrt Cm * Real.sqrt C) + Cs)) * LL P.H ^ (-t) := by
  let L := LL P.H
  let W := VV P.lam P.H P.Jp
  let S := (P.slotNumber : ℝ)
  let D := (180 : ℝ) ^ P.k
  let c := 2 * (P.k : ℝ) + 100
  let pr := 4 * ((10 : ℝ) ^ 12 + 1) * 30 ^ P.k + 33
  have hL0 : 0 < L := by dsimp only [L]; linarith
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hY : 0 < (P.Y : ℝ) := (Real.rpow_pos_of_pos hL0 _).trans_le hy
  have hW : 0 < W := Finset.prod_pos (fun j hj => by linarith [hv j hj])
  have hS : 0 < S := (Real.rpow_pos_of_pos hL0 _).trans_le hslots
  have hU : ((m : ℝ) + 1) ^ P.k ≤ L ^ (2 * (P.k : ℝ)) := natural_power_bound hL hms
  have hExp4 : Real.exp (-P.firstScale / 4) ≤ L ^ (-(2 * (P.k : ℝ) + t)) :=
    (exp_le_rpow_of_scale hL0 hscale (by norm_num : (0 : ℝ) < 4)).trans
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hExp : Real.exp (-P.firstScale) ≤ L ^ (-(2 * (P.k : ℝ) + 2 * t)) := by
    have he := exp_le_rpow_of_scale hL0 hscale (by norm_num : (0 : ℝ) < 1)
    rw [div_one, div_one] at he
    exact he.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hYP : (P.Y : ℝ) ^ (-1 / 5 : ℝ) ≤ L ^ (-(2 * (P.k : ℝ) + 2 * t)) := by
    calc
      _ ≤ (L ^ B) ^ (-1 / 5 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hy (by norm_num)
      _ = L ^ (B * (-1 / 5 : ℝ)) := (Real.rpow_mul hL0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hExpRace : L ^ (2 * (P.k : ℝ)) * L ^ (-(2 * (P.k : ℝ) + t)) = L ^ (-t) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hExpRace2 : L ^ (2 * (P.k : ℝ)) * L ^ (-(2 * (P.k : ℝ) + 2 * t)) = L ^ (-2 * t) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hraw : P.rawSaving m ≤ c * L ^ (-t) := by
    have hshort : (m : ℝ) / S ≤ (2 * (P.k : ℝ)) * L ^ (-t) := by
      calc
        _ ≤ (2 * (P.k : ℝ) * L ^ ρ) / (L ^ u) := div_le_div₀ (by positivity) hmρ (by positivity) hslots
        _ = (2 * (P.k : ℝ)) * L ^ (ρ - u) := by rw [mul_div_assoc, ← Real.rpow_sub hL0]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have hexp : ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤ L ^ (-t) :=
      (mul_le_mul hU hExp4 (by positivity) (by positivity)).trans_eq hExpRace
    unfold rawSaving
    change (m : ℝ) / S + 100 * (((m : ℝ) + 1) ^ P.k) * Real.exp (-P.firstScale / 4) ≤ _
    rw [mul_assoc]
    exact (add_le_add hshort (mul_le_mul_of_nonneg_left hexp (by norm_num))).trans_eq (by unfold c; ring)
  have hraw1 : P.rawSaving m ≤ c := hraw.trans
    (mul_le_of_le_one_right (by unfold c; positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)))
  have hprop : D * P.properReturnSaving m ≤ D * (2 * pr) * L ^ (-2 * t) := by
    have he := (mul_le_mul hU (add_le_add hExp hYP) (by positivity) (by positivity))
    change D * (((m : ℝ) + 1) ^ P.k * (pr * (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-1 / 5 : ℝ)))) ≤ _
    calc
      _ = D * pr * (((m : ℝ) + 1) ^ P.k * (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-1 / 5 : ℝ))) := by ring
      _ ≤ D * pr * (L ^ (2 * (P.k : ℝ)) * (L ^ (-(2 * (P.k : ℝ) + 2 * t)) + L ^ (-(2 * (P.k : ℝ) + 2 * t)))) :=
        mul_le_mul_of_nonneg_left he (by unfold D pr; positivity)
      _ = _ := by rw [mul_add (L ^ (2 * (P.k : ℝ))), hExpRace2]; ring
  have hscalar : P.scalarFactor * S = 1 / W := by
    change 1 / (S * W) * S = _
    field_simp [hS.ne', hW.ne']
  have hmis : P.unmatchedFullSaving m ≤ 33 * (90 : ℝ) ^ P.k * L ^ (-2 * t) := by
    have he := (mul_le_mul hU hExp (by positivity) (by positivity)).trans_eq hExpRace2
    calc
      _ = (P.scalarFactor * S) * (33 * (3 : ℝ) ^ P.k) *
          (((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale)) := by unfold unmatchedFullSaving; dsimp only [S]; ring
      _ ≤ (30 : ℝ) ^ P.k * (33 * (3 : ℝ) ^ P.k) * L ^ (-2 * t) := by
        rw [hscalar]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (P.inv_VV_le hJ hv) (by positivity)) he (by positivity) (by positivity)
      _ = _ := by rw [show (90 : ℝ) = 30 * 3 by norm_num, mul_pow]; ring
  have hstore : 2 * ((P.scalarFactor * Real.sqrt (1 / (P.Y : ℝ))) *
      Real.sqrt ((Q * (P.Y : ℝ)) * P.slotNumber)) ≤
      (2 * (30 : ℝ) ^ P.k * Real.sqrt Q) * L ^ (-t) := by
    have hsqS : L ^ (u / 2) ≤ Real.sqrt S := by
      have hEq : Real.sqrt (L ^ u) = L ^ (u / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
        congr 1
        ring
      exact hEq ▸ Real.sqrt_le_sqrt hslots
    have hinvS : 1 / Real.sqrt S ≤ L ^ (-t) := by
      calc
        _ ≤ 1 / L ^ (u / 2) := one_div_le_one_div_of_le (by positivity) hsqS
        _ = L ^ (-(u / 2)) := by rw [Real.rpow_neg hL0.le, one_div]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [P.store_norm_factor hQ hY hW]
    calc
      _ = 2 * ((1 / W) * Real.sqrt Q * (1 / Real.sqrt S)) := by ring
      _ ≤ 2 * ((30 : ℝ) ^ P.k * Real.sqrt Q * L ^ (-t)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (P.inv_VV_le hJ hv) (by positivity))
          hinvS (by positivity) (by positivity)
      _ = _ := by ring
  have hcrude : Real.sqrt (D * (33 + P.rawSaving m)) ≤ Real.sqrt (D * (33 + c)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl hraw1) (by unfold D; positivity))
  have hsqrt {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ b * L ^ (-2 * t)) :
      Real.sqrt a ≤ Real.sqrt b * L ^ (-t) := by
    refine (Real.sqrt_le_sqrt ha).trans_eq ?_
    rw [Real.sqrt_mul hb, Real.sqrt_eq_rpow (L ^ (-2 * t)), ← Real.rpow_mul hL0.le]
    congr 2
    ring
  change D * P.rawSaving m +
      (2 * (Real.sqrt (D * P.properReturnSaving m) * Real.sqrt (D * (33 + P.rawSaving m)))) +
      ((2 * (Real.sqrt (P.unmatchedFullSaving m) * Real.sqrt (D * (33 + P.rawSaving m)))) + _) ≤ _
  have hboth := mul_le_mul_of_nonneg_left hraw (show 0 ≤ D by unfold D; positivity)
  have hpro := mul_le_mul (hsqrt (by unfold D pr; positivity) hprop) hcrude (by positivity) (by positivity)
  have hmm := mul_le_mul (hsqrt (by positivity) hmis) hcrude (by positivity) (by positivity)
  exact (add_le_add (add_le_add hboth (mul_le_mul_of_nonneg_left hpro (by norm_num)))
    (add_le_add (mul_le_mul_of_nonneg_left hmm (by norm_num)) hstore)).trans_eq (by
      dsimp only [D, c, pr, L]; ring)

end

end KcThm26.CM.MomentParams

end

-- From C7Step.
section

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open scoped BigOperators

local instance (P : MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1700000 in
theorem strong_moment_step {F : ℝ} (hF : 0 < F) {k : ℕ} (hk : 1 ≤ k) (η ψ : ℝ → ℝ)
    (hηb : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ₀ : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψe : ∀ u, ψ (-u) = ψ u) (hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ (lam : ℕ → ℝ) (Jn Rn H : ℕ), N ≤ H → ∀ Jp M N₀ Y D s t r,
      ScaleConditions lam H k Jp M N₀ Y D s t r →
      let P : MomentParams := ⟨lam, Jn, Rn, F + 2, k, η, ψ, H, Jp, M, N₀, Y, D, s, t, r⟩
      let m := k * (2 * Rn)
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      (m : ℝ) ≤ LL H →
      40 ≤ P.firstScale →
      2 * Real.exp (-P.firstScale) ≤ LL H ^ (-2 * F - 2 * (1 + 3 * (F + 2) + 2 * (k : ℝ)) - 5) →
      LL H ^ (5 * (2 * F + 2 * (1 + 3 * (F + 2) + 2 * (k : ℝ)) + 5)) ≤ (Y : ℝ) →
      LL H ^ (10 * (F + 2)) ≤ (Y : ℝ) →
      Real.log (Y : ℝ) ≤ 2 * LL H → 4 * Y ≤ H →
      ∀ (G : P.states → Prop) (Q : ℝ), 0 ≤ Q →
        (∀ n r, ∑ s, ∑ v, P.storeBlockOn G m n r v * P.storeBlockOn G m n s v ≤ Q) →
        P.c7RawNorm m Q ≤ LL H ^ (-F) / 3 →
        ‖P.maskedMoment G (2 * Rn)‖ ≤ LL H ^ (-((2 * Rn : ℕ) : ℝ) * F) := by
  let A := F + 2
  let c := 1 + 3 * A + 2 * (k : ℝ)
  obtain ⟨N, hN, hUn⟩ := unlinked_block_contraction (k := k) hF η ψ hηb hψ hψ₀
  have ht : Filter.Tendsto LL Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ H : ℕ in Filter.atTop,
      34 ≤ LL H ∧ 16 * 10 ^ 13 * (180 : ℝ) ^ k ≤ LL H :=
    (ht.eventually_ge_atTop 34).and (ht.eventually_ge_atTop (16 * 10 ^ 13 * (180 : ℝ) ^ k))
  obtain ⟨N₂, hth⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N N₂, hN.trans (le_max_left _ _), ?_⟩
  intro lam Jn Rn H hH Jp M N₀ Y D s t r sc P m hv hm h40 he hY hY10 hlogY hYH G Q hQ hGram hRaw
  have hn := (le_max_left N N₂).trans hH
  have h4 := hN.trans hn
  obtain ⟨hl, hC⟩ := hth H ((le_max_right N N₂).trans hH)
  have hJ := sc.card
  have hJn : P.Jp.Nonempty := Finset.card_pos.mp (by
    change 0 < Jp.card
    rw [hJ]
    omega)
  have hV : 0 < VV lam H Jp := Finset.prod_pos (fun j hj => by linarith [hv j hj])
  have hP : 1 ≤ P.level := Real.one_le_rpow (by change 1 ≤ LL H; linarith) (by change 0 ≤ F + 2; linarith)
  have hmaj := P.numeric_major F c h4 (by linarith) rfl hC m hm he hY
  let Qmaj := 16 * 10 ^ 13 * (180 : ℝ) ^ k * P.level ^ 3 * ((m : ℝ) + 1) ^ k
  have hQmaj : 0 ≤ Qmaj := by unfold Qmaj; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold MomentParams.majorSaving; positivity
  have hbd : 0 ≤ LL H ^ (-F) / 3 := by positivity
  have hdiag := P.global_unlinked_bound m h4 sc.dOne hJ hV hbd
    (fun _ _ hDd _ _ hvg => hUn hn sc hv hY10 hlogY hDd hvg)
  have hram := P.raw_masked_off_contraction G m h4 hJn sc hηb hψb hψe hYH h40 hv hQ hGram
  have hr := P.weighted_bound_mono _ hram hRaw
  have hmj := P.off_schur (major_symmetry hψe P.level Y) m h4 (R := Qmaj * P.majorSaving) (C := Qmaj)
    (mul_nonneg hQmaj hMs) hQmaj
    (fun x => P.major_rows m x h4 sc hηb hψb hYH hP hv Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x h4 sc hηb hψb hYH hP hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  have hm' := P.weighted_bound_mono _ hmj
    (schur_absorb (by linarith : 6 ≤ LL H) (mul_nonneg hQmaj hMs) hQmaj hmaj.1 hmaj.2)
  have hdecomp : P.maskedMatrix G m = fun x y => P.maskedKernel G (P.diagMatrix m) x y +
      P.maskedKernel G (P.offMatrix (rawKernel P.ψ P.Y) m) x y +
        -(P.maskedKernel G (P.offMatrix (majorKernel P.ψ P.level P.Y) m) x y) := by
    funext x y
    by_cases hG : G x.1 ∧ G y.1
    · by_cases hz : x.2 = y.2
      · simp [MomentParams.maskedMatrix, MomentParams.maskedKernel, hG, MomentParams.diagMatrix, MomentParams.offMatrix, hz]
      · simpa only [MomentParams.maskedMatrix, MomentParams.maskedKernel, ite_eq_left hG,
          MomentParams.diagMatrix, MomentParams.offMatrix, ite_eq_right hz, zero_add, sub_eq_add_neg] using
          P.matrix_as_split m x y
    · simp [MomentParams.maskedMatrix, MomentParams.maskedKernel, hG]
  apply P.maskedMoment_bound_of_contraction G h4 hJ hV F (2 * P.R)
  change weightedBound P.weight (P.maskedMatrix G m) (LL H ^ (-F))
  rw [hdecomp]
  refine P.weighted_bound_mono _ (bound_sum (bound_sum (P.maskedKernel_bound G hbd hdiag) hr)
    (bound_neg (P.maskedKernel_bound G hbd hm'))) ?_
  ring_nf <;> rfl

end

end KcThm26.CM

end
