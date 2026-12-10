import Mathlib
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.PropC1C6S
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.PartialReturnsS

/-!
Appendix C (Karalis-Cleveland Zenodo v4), full off-diagonal operator norm bound
for the raw kernel `P.offMatrix (rawH P.hw P.ψ P.Y) m`.

Partitions every nonzero off-diagonal entry `(x, y)` by its forward/reverse return sets
`(I, S)` and on-line status into 7 disjoint pieces:
1. Double returns (`I.Nonempty ∧ S.Nonempty`): two-sided Schur via `P3.raw_rows`.
2. Pure on-line storage (`I = ∅ ∧ S = Jp ∧ onLine y x`): `PropC1C6.store_raw_bound` + Lemma C.2.
3. Pure on-line retrieval (`S = ∅ ∧ I = Jp ∧ onLine x y`): `PropC1C6.retrieve_raw_bound` + Lemma C.2.
4-5. Off-line returns (forward / reverse): `P2.offline_row_weight` + Schur.
6-7. Proper on-line subset returns (forward / reverse): `PartialReturns.returning_lattice_count` + Schur.
-/

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace SMP

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- Weighted Schur bound for any masked submatrix of `P.kernelMatrix (rawH P.hw P.ψ P.Y) m`,
using the exact detailed-balance identity `P.kernel_balance`. -/
theorem schur_raw_mask (m : ℕ) (heven : ∀ u, P.ψ (-u) = P.ψ u)
    (Q : P.Space → P.Space → Prop) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ x, ∑ y, (if Q x y then ‖P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y‖ else 0) ≤ R)
    (hc : ∀ y, ∑ x, (if Q x y then ‖P.kernelMatrix (rawH P.hw P.ψ P.Y) m y x‖ else 0) ≤ C) :
    weightedBound P.weight
      (fun x y => if Q x y then P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y else 0)
      (Real.sqrt R * Real.sqrt C) := by
  let K := P.kernelMatrix (rawH P.hw P.ψ P.Y) m
  let M : P.Space → P.Space → ℂ := fun x y => if Q x y then K x y else 0
  refine weighted_schur P.weight_nonneg M hR hC (fun x => ?_) (fun y => ?_)
  · refine (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)).trans (hr x)
    by_cases h : Q x y <;> simp [M, K, h]
  · calc ∑ x, P.weight x * ‖M x y‖
        = ∑ x, if Q x y then P.weight x * ‖K x y‖ else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : Q x y <;> simp [M, K, h]
      _ = ∑ x, if Q x y then P.weight y * ‖K y x‖ else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : Q x y
          · simp only [h, ite_true]
            exact P.kernel_balance (rawH_symm P.hw heven P.Y) m x y
          · simp [h]
      _ = P.weight y * ∑ x, if Q x y then ‖K y x‖ else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : Q x y <;> simp [h]
      _ ≤ P.weight y * C := mul_le_mul_of_nonneg_left (hc y) (P.weight_nonneg y)
      _ = C * P.weight y := mul_comm _ _

/-- On-line predicate for a forward transition `x -> y`: every returning mark matches its stored line. -/
def onLine (x y : P.Space) : Prop :=
  ∀ i ∈ P.returnIndices x.1.val x.2 y.1.val, P.matchesLine x.1.val x.2 y.1.val i

/-- Row sum reduction of `physicalRow` for `rawKernel` to `rowMass` on `rawDet` hits. -/
private theorem physical_raw_sub_le (u : Vertex) (z : P.Memory) (T : Finset Vertex)
    (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hh : ∀ a, ‖P.hw a‖ ≤ 1) (hD : 1 ≤ P.D)
    (ha : ∀ v ∈ T, P.allowed u v) :
    ∑ v ∈ T, P.physicalRow (rawH P.hw P.ψ P.Y) u z v ≤
      ∑ v ∈ T.filter (rawDet u), P.rowMass u z v := by
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun v hv => ?_
  have he : frequency u v = (departing u v : ℤ) - incoming u v ↔ rawDet u v :=
    P.raw_hit_iff (ha v hv) hD
  have hmass : 0 ≤ P.rowMass u z v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change ‖rawH P.hw P.ψ P.Y _ _ _‖ * _ ≤ _
  by_cases h : rawDet u v
  · rw [ite_eq_left h]
    have hnorm : ‖rawH P.hw P.ψ P.Y (frequency u v) (incoming u v) (departing u v)‖ ≤ 1 := by
      refine (norm_hw_mul hh _ _ _).trans ?_
      rw [rawKernel, ite_eq_left (he.mpr h), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hψ _).1]
      exact (hψ _).2
    exact (mul_le_mul_of_nonneg_right hnorm hmass).trans_eq (one_mul _)
  · rw [ite_eq_right h, rawH, rawKernel, ite_eq_right (he.not.mpr h), mul_zero, norm_zero, zero_mul]

/-- Row sum bound for off-line forward returns (`I.Nonempty ∧ ¬ onLine`). -/
theorem offline_raw_row_le (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1) (hψ : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1) (hh : ∀ a, ‖P.hw a‖ ≤ 1)
    (hYH : 4 * P.Y ≤ P.H)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    ∑ y, (if (P.returnIndices x.1.val x.2 y.1.val).Nonempty ∧ ¬ P.onLine x y
        then ‖P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y‖ else 0) ≤
      33 * (180 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale) := by
  have hJ := sc.card
  have hV : 0 < VV P.lam P.H P.Jp :=
    Finset.prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj)
  have hs : 0 < P.s := by linarith [sc.sRange.1]
  by_cases hm : (P.support x.2).card ≤ m
  · let Qv : Vertex → Prop := fun v =>
      (P.returnIndices x.1.val x.2 v).Nonempty ∧
      ¬ ∀ i ∈ P.returnIndices x.1.val x.2 v, P.matchesLine x.1.val x.2 v i
    have hcomp := P.row_compression (rawH P.hw P.ψ P.Y) m x Qv sc.dOne hη hV
    refine le_trans (le_of_eq ?_) (hcomp.trans ?_)
    · refine Fintype.sum_equiv (Equiv.refl P.Space) _ _ fun y => ?_
      dsimp only [Equiv.refl_apply]
      have hiff : ((P.returnIndices x.1.val x.2 y.1.val).Nonempty ∧ ¬ P.onLine x y) ↔ Qv y.1.val := Iff.rfl
      by_cases h : Qv y.1.val
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    let S := P.states.filter (fun v => P.allowed x.1.val v ∧ Qv v)
    have hmapsI : ∀ v ∈ S, P.returnIndices x.1.val x.2 v ∈ P.Jp.powerset.filter Finset.Nonempty := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hv'.2.1⟩
    have hfibI := (Finset.sum_fiberwise_of_maps_to hmapsI
      (fun v => P.physicalRow (rawH P.hw P.ψ P.Y) x.1.val x.2 v)).symm
    let N : ℝ := P.slotNumber
    let V : ℝ := VV P.lam P.H P.Jp
    have hN : 0 < N := by unfold N slotNumber; positivity
    have hI_bd : ∀ I ∈ P.Jp.powerset.filter Finset.Nonempty,
        ∑ v ∈ S.filter (fun v => P.returnIndices x.1.val x.2 v = I),
          P.physicalRow (rawH P.hw P.ψ P.Y) x.1.val x.2 v ≤
          33 * N * (3 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale) *
            (30 ^ P.k * V) := by
      intro I hI
      have hIsub : I ⊆ P.Jp := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      let SI := S.filter (fun v => P.returnIndices x.1.val x.2 v = I)
      have hmapsT : ∀ v ∈ SI, P.partProd x.1.val v (P.Jp \ I) ∈ P.productsOn (P.Jp \ I) := by
        intro v hv
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
        exact P.part_mem ha hYH Finset.sdiff_subset
      rw [← Finset.sum_fiberwise_of_maps_to hmapsT]
      have hT_bd : ∀ T ∈ P.productsOn (P.Jp \ I),
          ∑ v ∈ SI.filter (fun v => P.partProd x.1.val v (P.Jp \ I) = T),
            P.physicalRow (rawH P.hw P.ψ P.Y) x.1.val x.2 v ≤
            (33 * N * (3 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale)) *
              (1 / (T : ℝ)) := by
        intro T _
        let SIT := SI.filter (fun v => P.partProd x.1.val v (P.Jp \ I) = T)
        let SITr := SIT.filter (rawDet x.1.val)
        have hsub_coh : SIT ⊆ P.cohort x.1.val x.2 I T := by
          intro v hv
          obtain ⟨hvI, hT⟩ := Finset.mem_filter.mp hv
          obtain ⟨hvS, hret⟩ := Finset.mem_filter.mp hvI
          obtain ⟨hvs, ha, _⟩ := Finset.mem_filter.mp hvS
          exact Finset.mem_filter.mpr ⟨hvs, ha, hret, hT⟩
        have hdrop : ∑ v ∈ SIT, P.physicalRow (rawH P.hw P.ψ P.Y) x.1.val x.2 v ≤
            ∑ v ∈ SITr, P.rowMass x.1.val x.2 v :=
          P.physical_raw_sub_le x.1.val x.2 SIT hψ hh sc.dOne
            (fun v hv => (Finset.mem_filter.mp (hsub_coh hv)).2.1)
        have hcard : (SITr.card : ℝ) ≤ 33 * N * ((m : ℝ) + 1) ^ P.k := by
          have hc := P.raw_cohort_card x.1.property x.2 I T hs SITr
            ((Finset.filter_subset _ _).trans hsub_coh) (fun _ hv => (Finset.mem_filter.mp hv).2)
          have hc' : (SITr.card : ℝ) ≤ 33 * P.candidateBound x.1.val x.2 I := by
            unfold candidateBound
            exact_mod_cast (by simpa only [Nat.mul_assoc] using hc :
              SITr.card ≤ 33 * ((P.cofactors x.1.val.2).card * (P.support x.2).card ^ I.card))
          have hmax := P.max_support_factor x.1.val x.2 I m hH hJ x.1.property hIsub hm
          calc (SITr.card : ℝ) ≤ 33 * P.candidateBound x.1.val x.2 I := hc'
            _ ≤ 33 * (N * ((m : ℝ) + 1) ^ P.k) := mul_le_mul_of_nonneg_left hmax (by norm_num)
            _ = 33 * N * ((m : ℝ) + 1) ^ P.k := by ring
        have hterm : ∀ v ∈ SITr,
            P.rowMass x.1.val x.2 v ≤ (3 : ℝ) ^ P.k / (T : ℝ) * Real.exp (-P.firstScale) := by
          intro v hv
          have hvSIT := (Finset.mem_filter.mp hv).1
          have hvSI := (Finset.mem_filter.mp hvSIT).1
          have hvS := (Finset.mem_filter.mp hvSI).1
          have hret : P.returnIndices x.1.val x.2 v = I := (Finset.mem_filter.mp hvSI).2
          have hnot : ¬ ∀ i ∈ I, P.matchesLine x.1.val x.2 v i := by
            rw [← hret]; exact (Finset.mem_filter.mp hvS).2.2.2
          push Not at hnot
          obtain ⟨i, hi, hoff⟩ := hnot
          have h1 := P.cohort_off_weight x.2 T (hsub_coh hvSIT) hH hJ x.1.property hi hoff
          have h2 : Real.exp (-P.logScale i) ≤ Real.exp (-P.firstScale) :=
            Real.exp_le_exp.mpr (neg_le_neg (P.firstScale_le (hIsub hi)))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        refine hdrop.trans ?_
        have hs1 := sum_const_card_bound SITr (P.rowMass x.1.val x.2)
          (by positivity : 0 ≤ (3 : ℝ) ^ P.k / (T : ℝ) * Real.exp (-P.firstScale)) hcard hterm
        exact hs1.trans_eq (by ring)
      have hsumT := sum_scaled_le (P.productsOn (P.Jp \ I)) _ (VV P.lam P.H (P.Jp \ I))
        (33 * N * (3 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale))
        (by positivity) (P.product_mass _) hT_bd
      exact hsumT.trans (mul_le_mul_of_nonneg_left (P.subinterval_mass I hIsub hJ hv).2 (by positivity))
    have hsum_all :
        ∑ v ∈ S, P.physicalRow (rawH P.hw P.ψ P.Y) x.1.val x.2 v ≤
          (2 : ℝ) ^ P.k * (33 * N * (3 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k *
            Real.exp (-P.firstScale) * (30 ^ P.k * V)) := by
      rw [hfibI]
      apply sum_const_card_bound _ _ (by positivity) _ hI_bd
      have hc := (Finset.card_le_card (Finset.filter_subset Finset.Nonempty P.Jp.powerset)).trans_eq
        (Finset.card_powerset P.Jp)
      rw [hJ] at hc
      exact_mod_cast hc
    refine le_trans (le_of_eq (congrArg (P.scalarFactor * ·)
      (Finset.sum_congr (s₂ := S) (by ext v; simp only [S, Finset.mem_filter]) fun _ _ => rfl))) ?_
    calc P.scalarFactor * ∑ v ∈ S, P.physicalRow (rawH P.hw P.ψ P.Y) x.1.val x.2 v
        ≤ P.scalarFactor * ((2 : ℝ) ^ P.k * (33 * N * (3 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k *
            Real.exp (-P.firstScale) * (30 ^ P.k * V))) :=
          mul_le_mul_of_nonneg_left hsum_all (P.factor_nonneg hV)
      _ = 33 * (180 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale) := by
          change 1 / (N * V) * _ = _
          have hVne : V ≠ 0 := hV.ne'
          rw [show (180 : ℝ) = 2 * 3 * 30 by norm_num, mul_pow, mul_pow]
          field_simp [hN.ne', hVne]
  · have hz (y : P.Space) : P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y = 0 := by simp [kernelMatrix, hm]
    simp only [hz, norm_zero, ite_self, Finset.sum_const_zero]
    positivity

/-- Row sum bound for proper on-line subset returns (`I.Nonempty ∧ I ≠ P.Jp ∧ onLine`).
Uses `PartialReturns.returning_kap_class` and `PartialReturns.returning_lattice_count`. -/
theorem subset_online_raw_row_le (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1) (hψ : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1) (hh : ∀ a, ‖P.hw a‖ ≤ 1)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    ∑ y, (if (P.returnIndices x.1.val x.2 y.1.val).Nonempty ∧
          P.returnIndices x.1.val x.2 y.1.val ≠ P.Jp ∧ P.onLine x y
        then ‖P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y‖ else 0) ≤
      (4 * 10 ^ 12 + 4) * (180 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k *
        (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)) := by
  have hJ := sc.card
  have hV_lo := VV_lower hJ hv
  have hV : 0 < VV P.lam P.H P.Jp := lt_of_lt_of_le (by positivity) hV_lo
  have hVinv : 1 / VV P.lam P.H P.Jp ≤ (30 : ℝ) ^ P.k := by
    simpa only [one_div, inv_pow, inv_inv] using
      inv_anti₀ (by positivity : (0 : ℝ) < (1 / 30 : ℝ) ^ P.k) hV_lo
  have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast sc.yOne
  by_cases hm : (P.support x.2).card ≤ m
  · let u := x.1.val
    let z := x.2
    let Qv : Vertex → Prop := fun v =>
      (P.returnIndices u z v).Nonempty ∧ P.returnIndices u z v ≠ P.Jp ∧
      ∀ i ∈ P.returnIndices u z v, P.matchesLine u z v i
    have hcomp := P.row_compression (rawH P.hw P.ψ P.Y) m x Qv sc.dOne hη hV
    refine le_trans (le_of_eq ?_) (hcomp.trans ?_)
    · refine Fintype.sum_equiv (Equiv.refl P.Space) _ _ fun y => ?_
      dsimp only [Equiv.refl_apply]
      have hiff : ((P.returnIndices u z y.1.val).Nonempty ∧
          P.returnIndices u z y.1.val ≠ P.Jp ∧ P.onLine x y) ↔ Qv y.1.val := Iff.rfl
      by_cases h : Qv y.1.val
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    let S := P.states.filter (fun v => P.allowed u v ∧ Qv v)
    let Sr := S.filter (rawDet u)
    have hdrop : ∑ v ∈ S, P.physicalRow (rawH P.hw P.ψ P.Y) u z v ≤
        ∑ v ∈ Sr, P.rowMass u z v :=
      P.physical_raw_sub_le u z S hψ hh sc.dOne (fun v hv => (Finset.mem_filter.mp hv).2.1)
    let Iset := P.Jp.powerset.filter (fun I => I.Nonempty ∧ I ≠ P.Jp)
    have hmapsI : ∀ v ∈ Sr, P.returnIndices u z v ∈ Iset := by
      intro v hv
      have hQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hQ.1, hQ.2.1⟩
    let Bstep : ℝ := (3 : ℝ) ^ P.k * (4 * 10 ^ 12 + 4) *
      (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))
    have hBstep_nn : 0 ≤ Bstep := by unfold Bstep; positivity
    have hI_bd : ∀ I ∈ Iset,
        ∑ v ∈ Sr.filter (fun v => P.returnIndices u z v = I), P.rowMass u z v ≤
          (P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k * Bstep := by
      intro I hI
      obtain ⟨hIpow, hIne, hIneJp⟩ := Finset.mem_filter.mp hI
      have hIsub : I ⊆ P.Jp := Finset.mem_powerset.mp hIpow
      let SI := Sr.filter (fun v => P.returnIndices u z v = I)
      let KeySet := P.cofactors u.2 ×ˢ Fintype.piFinset (fun _ : I => P.stored z)
      let keyOf : Vertex → ℕ × ((i : I) → ℕ) :=
        fun v => (divisor u v, fun i => P.incomingFactor u v i.val)
      have hmapsK : ∀ v ∈ SI, keyOf v ∈ KeySet := by
        intro v hv
        obtain ⟨hvSr, hret⟩ := Finset.mem_filter.mp hv
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hvSr).1).2.1
        refine Finset.mem_product.mpr ⟨(P.admissible_divisor x.1.property ha).2,
          Fintype.mem_piFinset.mpr fun i => ?_⟩
        have hi : i.val ∈ P.returnIndices u z v := hret.symm ▸ i.property
        exact (P.stored_iff z _).mpr (Finset.mem_filter.mp hi).2
      rw [← Finset.sum_fiberwise_of_maps_to hmapsK]
      have hK_card : (KeySet.card : ℝ) ≤ (P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k := by
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, P.stored_card,
          Finset.card_univ, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow]
        have hc1 : ((P.cofactors u.2).card : ℝ) ≤ P.slotNumber := by
          exact_mod_cast P.cofactors_card hH hJ x.1.property
        have hc2 : ((P.support z).card : ℝ) ≤ (m : ℝ) + 1 := by
          exact_mod_cast hm.trans (Nat.le_succ _)
        have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
        have hpow : ((P.support z).card : ℝ) ^ I.card ≤ ((m : ℝ) + 1) ^ P.k :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hc2 I.card).trans
            (pow_le_pow_right₀ h1 ((Finset.card_le_card hIsub).trans_eq hJ))
        exact mul_le_mul hc1 hpow (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      have hK_bd : ∀ dg ∈ KeySet,
          ∑ v ∈ SI.filter (fun v => keyOf v = dg), P.rowMass u z v ≤ Bstep := by
        rintro ⟨d, g⟩ _
        let F := SI.filter (fun v => keyOf v = (d, g))
        by_cases hFe : F.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hFe
          have hv₀_data : ∀ v ∈ F,
              v ∈ P.states ∧ P.allowed u v ∧ rawDet u v ∧
              P.returnIndices u z v = I ∧
              (∀ i ∈ I, P.matchesLine u z v i) ∧
              divisor u v = d ∧
              (∀ i : I, P.incomingFactor u v i.val = g i) := by
            intro v hv
            obtain ⟨hvSI, hkey⟩ := Finset.mem_filter.mp hv
            obtain ⟨hvSr, hret⟩ := Finset.mem_filter.mp hvSI
            obtain ⟨hvS, hraw⟩ := Finset.mem_filter.mp hvSr
            obtain ⟨hvs, ha, _, _, hmatch⟩ := Finset.mem_filter.mp hvS
            refine ⟨hvs, ha, hraw, hret, hret ▸ hmatch, congrArg Prod.fst hkey, ?_⟩
            intro i; exact congrFun (congrArg Prod.snd hkey) i
          obtain ⟨hv₀s, ha₀, _, _, _, hd₀, hg₀⟩ := hv₀_data v₀ hv₀
          have har₀ := P.allowed_arithmetic hH x.1.property hv₀s ha₀
          let Z : ℕ := ∏ i : I, g i
          have hZ_eq : ∀ v ∈ F, P.partProd u v I = Z := by
            intro v hv
            have hgv := (hv₀_data v hv).2.2.2.2.2.2
            unfold partProd
            rw [← Finset.prod_coe_sort I (fun i => P.incomingFactor u v i)]
            exact Finset.prod_congr rfl fun i _ => hgv i
          have hZ_dvd_inc : ∀ v ∈ F, Z ∣ incoming u v := by
            intro v hv
            have hv_act : IsActiveProd P.lam P.H P.Jp (incoming u v) :=
              (Finset.mem_filter.mp (hv₀_data v hv).2.1.2.1).2
            rw [← hZ_eq v hv]
            have hprod := (factors_spec hv_act).2
            rw [hprod, ← Finset.prod_sdiff hIsub]
            exact dvd_mul_left _ _
          have hg_in : ∀ i : I, inIntP P.lam P.H i.val (g i) := fun i => by
            rw [← hg₀ i]; exact (factors_spec har₀.1).1 i.val (hIsub i.property)
          have hinc_in : ∀ i ∈ I, inIntP P.lam P.H i (P.incomingFactor u v₀ i) :=
            fun i hi => (factors_spec har₀.1).1 i (hIsub hi)
          have hinj_inc : Set.InjOn (P.incomingFactor u v₀) (I : Set ℕ) := by
            intro i hi j hj heq
            by_contra hne
            have h1 := (hinc_in i hi).2.2
            rw [heq] at h1
            exact ADPARAMS_inInt_disjoint hH hne h1 (hinc_in j hj).2.2
          have hZ_sqf_pf := ADPARAMS_sqfree_prod I (P.incomingFactor u v₀)
            (fun i hi => (hinc_in i hi).1) hinj_inc
          have hZ_sqf : Squarefree Z := by
            rw [← hZ_eq v₀ hv₀]; exact hZ_sqf_pf.1
          have hZ_pf : Z.primeFactors = Finset.univ.image g := by
            rw [← hZ_eq v₀ hv₀]
            unfold partProd
            rw [hZ_sqf_pf.2.1]
            ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hg₀ ⟨i, hi⟩).symm⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hg₀ ⟨i, hi⟩⟩
          have hZ_pos : 1 ≤ Z := Nat.pos_of_ne_zero hZ_sqf.ne_zero
          have hZ_cop : Nat.Coprime Z u.2 := har₀.2.2.1.coprime_dvd_left (hZ_dvd_inc v₀ hv₀)
          have hd_dvd : d ∣ u.2 := hd₀ ▸ Nat.gcd_dvd_left u.2 v₀.2
          have hDd : P.D ≤ d := hd₀ ▸ ha₀.2.2.1
          -- Each factor g i is in inIntP i, so Z >= exp(firstScale) and Z / Y <= 4 * exp(-firstScale)
          have hreturn : 1 / (Z : ℝ) ≤ Real.exp (-P.firstScale) := by
            obtain ⟨i₀, hi₀⟩ := hIne
            have hgi_dvd : g ⟨i₀, hi₀⟩ ∣ Z := Finset.dvd_prod_of_mem g (Finset.mem_univ _)
            have hgi_le : (g ⟨i₀, hi₀⟩ : ℝ) ≤ (Z : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hZ_pos hgi_dvd
            have hgi_gt : Real.exp P.firstScale < (g ⟨i₀, hi₀⟩ : ℝ) :=
              (Real.exp_le_exp.mpr (P.firstScale_le (hIsub hi₀))).trans_lt (hg_in ⟨i₀, hi₀⟩).2.2.1
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) (hgi_gt.le.trans hgi_le)
          have hbirth : (Z : ℝ) / (P.Y : ℝ) ≤ 4 * Real.exp (-P.firstScale) := by
            have hsdiff_ne : (P.Jp \ I).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
              exact hIneJp (Finset.Subset.antisymm hIsub hemp)
            obtain ⟨j₀, hj₀⟩ := hsdiff_ne
            have hj₀_mem : j₀ ∈ P.Jp := (Finset.mem_sdiff.mp hj₀).1
            set T₀ := P.partProd u v₀ (P.Jp \ I)
            have hTZ : T₀ * Z = incoming u v₀ := by
              rw [← hZ_eq v₀ hv₀]
              dsimp only [T₀]
              unfold partProd
              rw [Finset.prod_sdiff hIsub]
              exact (factors_spec har₀.1).2.symm
            have hT₀_pos : 1 ≤ T₀ := by
              have hinc_pos : 1 ≤ incoming u v₀ :=
                le_trans sc.yOne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀.2.1).1).1
              by_contra h0; push Not at h0
              have : T₀ = 0 := by omega
              rw [this, zero_mul] at hTZ; omega
            have hpj_dvd : P.incomingFactor u v₀ j₀ ∣ T₀ :=
              Finset.dvd_prod_of_mem (P.incomingFactor u v₀) hj₀
            have hpj_gt : Real.exp P.firstScale < (P.incomingFactor u v₀ j₀ : ℝ) :=
              (Real.exp_le_exp.mpr (P.firstScale_le hj₀_mem)).trans_lt
                ((factors_spec har₀.1).1 j₀ hj₀_mem).2.2.1
            have hT₀_ge : Real.exp P.firstScale ≤ (T₀ : ℝ) :=
              hpj_gt.le.trans (by exact_mod_cast Nat.le_of_dvd hT₀_pos hpj_dvd)
            have hinc_le : (incoming u v₀ : ℝ) ≤ 4 * (P.Y : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀.2.1).1).2
            have hTZ_r : (T₀ : ℝ) * (Z : ℝ) = (incoming u v₀ : ℝ) := by exact_mod_cast hTZ
            rw [div_le_iff₀ hYpos, Real.exp_neg]
            calc (Z : ℝ) = (T₀ : ℝ)⁻¹ * (incoming u v₀ : ℝ) := by
                  have hTpos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast hT₀_pos
                  field_simp [hTpos.ne']; linarith only [hTZ_r]
              _ ≤ (Real.exp P.firstScale)⁻¹ * (4 * (P.Y : ℝ)) :=
                  mul_le_mul (inv_anti₀ (Real.exp_pos _) hT₀_ge) hinc_le (by positivity) (by positivity)
              _ = 4 * (Real.exp P.firstScale)⁻¹ * (P.Y : ℝ) := by ring
          -- Every v ∈ F has rowMass <= 3^k * (Z / Y)
          have hmass_le : ∀ v ∈ F, P.rowMass u z v ≤ (3 : ℝ) ^ P.k * ((Z : ℝ) / (P.Y : ℝ)) := by
            intro v hv
            obtain ⟨hvs, ha, _, hret, _, _, _⟩ := hv₀_data v hv
            have h1 := P.basic_row_weight hH hJ x.1.property hvs ha z
            rw [hret] at h1
            have hTZ : P.partProd u v (P.Jp \ I) * Z = incoming u v := by
              rw [← hZ_eq v hv]
              unfold partProd
              rw [Finset.prod_sdiff hIsub]
              exact (factors_spec (Finset.mem_filter.mp ha.2.1).2).2.symm
            have hinc_ge : (P.Y : ℝ) ≤ (incoming u v : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha.2.1).1).1
            have hinc_pos : (0 : ℝ) < (incoming u v : ℝ) := hYpos.trans_le hinc_ge
            have hT_pos : (0 : ℝ) < (P.partProd u v (P.Jp \ I) : ℝ) := by
              have hTZ_r : (P.partProd u v (P.Jp \ I) : ℝ) * (Z : ℝ) = (incoming u v : ℝ) := by
                exact_mod_cast hTZ
              nlinarith only [hTZ_r, hinc_pos, show (0 : ℝ) < (Z : ℝ) by exact_mod_cast hZ_pos]
            have hTZ_r : (P.partProd u v (P.Jp \ I) : ℝ) * (Z : ℝ) = (incoming u v : ℝ) := by
              exact_mod_cast hTZ
            have hinv : (1 : ℝ) / (P.partProd u v (P.Jp \ I) : ℝ) ≤ (Z : ℝ) / (P.Y : ℝ) := by
              rw [div_le_div_iff₀ hT_pos hYpos, one_mul]
              exact hinc_ge.trans_eq (hTZ_r.symm.trans (mul_comm _ _))
            calc P.rowMass u z v ≤ (3 : ℝ) ^ P.k / (P.partProd u v (P.Jp \ I) : ℝ) := h1
              _ = (3 : ℝ) ^ P.k * (1 / (P.partProd u v (P.Jp \ I) : ℝ)) := by ring
              _ ≤ (3 : ℝ) ^ P.k * ((Z : ℝ) / (P.Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
          -- Map F injectively into Wgood ... d ... u.1 via Prod.fst
          have hinj_fst : Set.InjOn Prod.fst (F : Set Vertex) := by
            intro v₁ hv₁ v₂ hv₂ hfst
            have hraw₁ := (hv₀_data v₁ hv₁).2.2.1
            have hraw₂ := (hv₀_data v₂ hv₂).2.2.1
            unfold rawDet at hraw₁ hraw₂
            rw [hfst] at hraw₁
            have h2 : (v₁.2 : ℤ) = (v₂.2 : ℤ) := by linarith only [hraw₁, hraw₂]
            exact Prod.ext hfst (by exact_mod_cast h2)
          have hu_good : u.1 ∈ wgS P.wbox P.Y d P.r u.1 := by
            have hh' := (P.admissible_divisor x.1.property ha₀).1
            have he := Nat.div_div_self (Nat.gcd_dvd_left u.2 v₀.2) (P.state_props x.1.property).2.1
            have h := P.state_good_block x.1.property hh' (v := u.1) (by simp [u, det, mul_comm])
            change u.1 ∈ wgS P.wbox P.Y (u.2 / (u.2 / u.2.gcd v₀.2)) P.r u.1 at h
            rwa [he, show u.2.gcd v₀.2 = d from hd₀] at h
          have hWok : PosOK P.wbox P.s P.r := fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩
          have hd_neZ : (d : ℤ) ≠ 0 := by
            have : 0 < d := lt_of_lt_of_le (by omega) (sc.dOne.trans hDd)
            exact_mod_cast this.ne'
          have hF_in : ∀ w ∈ F.image Prod.fst,
              w ∈ P.wbox ∧ (d : ℤ) ∣ det u.1 w ∧ |det u.1 w / (d : ℤ)| ≤ 17280 * (P.Y : ℤ) := by
            intro w hw
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
            obtain ⟨hvs, ha, hraw, _, _, hd_eq, _⟩ := hv₀_data v hv
            have har_v := P.allowed_arithmetic hH x.1.property hvs ha
            have hdv_eq : det u.1 v.1 = (d : ℤ) * ((incoming u v : ℤ) - (departing u v : ℤ)) := by
              have h1 : v.2 = incoming u v * d := by
                have := har_v.2.2.2.1
                change v.2 = incoming u v * divisor u v at this
                rwa [hd_eq] at this
              have h2 : u.2 = departing u v * d := by
                have := har_v.2.2.2.2
                change u.2 = departing u v * divisor u v at this
                rwa [hd_eq] at this
              unfold rawDet at hraw
              rw [hraw, h1, h2]; push_cast; ring
            have hd_uv : (d : ℤ) ∣ det u.1 v.1 := by rw [hdv_eq]; exact dvd_mul_right _ _
            have hdiv : det u.1 v.1 / (d : ℤ) = (incoming u v : ℤ) - (departing u v : ℤ) := by
              rw [hdv_eq, Int.mul_ediv_cancel_left _ hd_neZ]
            have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha.2.1).1
            have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha.1).1
            refine ⟨(P.state_props hvs).2.2.1, hd_uv, ?_⟩
            rw [hdiv, abs_le]; dsimp only [incoming, departing, divisor]; constructor <;> omega
          have hclass : ∀ w₁ ∈ F.image Prod.fst, ∀ w₂ ∈ F.image Prod.fst,
              (Z : ℤ) ∣ (kap u.1 d w₁).1 - (kap u.1 d w₂).1 ∧
              (Z : ℤ) ∣ (kap u.1 d w₁).2 - (kap u.1 d w₂).2 := by
            intro w₁ hw₁ w₂ hw₂
            obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
            obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
            obtain ⟨hv₁s, ha₁, hraw₁, _, hmatch₁, hd₁, hg₁⟩ := hv₀_data v₁ hv₁
            obtain ⟨hv₂s, ha₂, hraw₂, _, hmatch₂, hd₂, hg₂⟩ := hv₀_data v₂ hv₂
            obtain ⟨a₁, ha₁_eq⟩ : ∃ a₁ : ℕ, v₁.2 = Z * a₁ := by
              have h1 : Z ∣ incoming u v₁ := hZ_dvd_inc v₁ hv₁
              have h2 : incoming u v₁ ∣ v₁.2 := by
                have := Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 v₁.2)
                exact ⟨divisor u v₁, this.symm⟩
              exact h1.trans h2
            obtain ⟨a₂, ha₂_eq⟩ : ∃ a₂ : ℕ, v₂.2 = Z * a₂ := by
              have h1 : Z ∣ incoming u v₂ := hZ_dvd_inc v₂ hv₂
              have h2 : incoming u v₂ ∣ v₂.2 := by
                have := Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 v₂.2)
                exact ⟨divisor u v₂, this.symm⟩
              exact h1.trans h2
            have hx₁ : det u.1 v₁.1 = (Z : ℤ) * a₁ - u.2 := by
              unfold rawDet at hraw₁; rw [hraw₁, ha₁_eq, Nat.cast_mul]
            have hx₂ : det u.1 v₂.1 = (Z : ℤ) * a₂ - u.2 := by
              unfold rawDet at hraw₂; rw [hraw₂, ha₂_eq, Nat.cast_mul]
            have hdx₁ : (d : ℤ) ∣ det u.1 v₁.1 := hd₁ ▸ ha₁.2.2.2.2
            have hdx₂ : (d : ℤ) ∣ det u.1 v₂.1 := hd₂ ▸ ha₂.2.2.2.2
            have hline : ∀ p ∈ Z.primeFactors, (p : ℤ) ∣ det v₁.1 v₂.1 := by
              intro p hp
              rw [hZ_pf] at hp
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
              haveI : Fact (g i).Prime := ⟨(hg_in i).1⟩
              have hm₁ := hmatch₁ i.val i.property
              have hm₂ := hmatch₂ i.val i.property
              unfold matchesLine at hm₁ hm₂
              rw [hg₁ i] at hm₁
              rw [hg₂ i] at hm₂
              exact (line_eq_iff (P.state_props hv₁s).1 (P.state_props hv₂s).1).mp
                (Option.some.inj (hm₁.symm.trans hm₂))
            exact returning_kap_class (P.state_props x.1.property).1 hZ_sqf hZ_cop hd_dvd
              hx₁ hx₂ hdx₁ hdx₂ hline
          have hlat := returning_lattice_count hWok sc.yOne sc.dOne hDd hZ_pos sc.sRange
            hu_good (F.image Prod.fst) hF_in hclass hreturn hbirth
          rw [Finset.card_image_of_injOn hinj_fst] at hlat
          calc ∑ v ∈ F, P.rowMass u z v
              ≤ ∑ _v ∈ F, (3 : ℝ) ^ P.k * ((Z : ℝ) / (P.Y : ℝ)) := Finset.sum_le_sum hmass_le
            _ = (3 : ℝ) ^ P.k * ((F.card : ℝ) * ((Z : ℝ) / (P.Y : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (3 : ℝ) ^ P.k * ((4 * 10 ^ 12 + 4) *
                  (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) :=
                mul_le_mul_of_nonneg_left hlat (by positivity)
            _ = Bstep := by unfold Bstep; ring
        · change ∑ v ∈ F, P.rowMass u z v ≤ Bstep
          rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.sum_empty]
          exact hBstep_nn
      exact sum_const_card_bound KeySet _ hBstep_nn hK_card hK_bd
    have hsum_all : ∑ v ∈ Sr, P.rowMass u z v ≤
        (2 : ℝ) ^ P.k * ((P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k * Bstep) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmapsI]
      apply sum_const_card_bound Iset _ (by positivity) _ hI_bd
      have hc := (Finset.card_le_card (Finset.filter_subset (fun I => I.Nonempty ∧ I ≠ P.Jp) P.Jp.powerset)).trans_eq
        (Finset.card_powerset P.Jp)
      rw [hJ] at hc
      exact_mod_cast hc
    have hN : (0 : ℝ) < (P.slotNumber : ℝ) := by unfold slotNumber; positivity
    refine le_trans (le_of_eq (congrArg (P.scalarFactor * ·)
      (Finset.sum_congr (s₂ := S) (by ext v; simp only [S, u, Finset.mem_filter]) fun _ _ => rfl))) ?_
    calc P.scalarFactor * ∑ v ∈ S, P.physicalRow (rawH P.hw P.ψ P.Y) u z v
        ≤ P.scalarFactor * ∑ v ∈ Sr, P.rowMass u z v :=
          mul_le_mul_of_nonneg_left hdrop (P.factor_nonneg hV)
      _ ≤ P.scalarFactor * ((2 : ℝ) ^ P.k * ((P.slotNumber : ℝ) * ((m : ℝ) + 1) ^ P.k * Bstep)) :=
          mul_le_mul_of_nonneg_left hsum_all (P.factor_nonneg hV)
      _ = (1 / VV P.lam P.H P.Jp) * ((2 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Bstep) := by
          unfold scalarFactor
          field_simp [hN.ne', hV.ne']
      _ ≤ (30 : ℝ) ^ P.k * ((2 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Bstep) :=
          mul_le_mul_of_nonneg_right hVinv (by positivity)
      _ = (4 * 10 ^ 12 + 4) * (180 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k *
            (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)) := by
          unfold Bstep
          rw [show (180 : ℝ) = 30 * 2 * 3 by norm_num, mul_pow, mul_pow]
          ring
  · have hz (y : P.Space) : P.kernelMatrix (rawH P.hw P.ψ P.Y) m x y = 0 := by simp [kernelMatrix, hm]
    simp only [hz, norm_zero, ite_self, Finset.sum_const_zero]
    positivity

/-- Full sharp off-diagonal operator bound for `P.offMatrix (rawH P.hw P.ψ P.Y) m`
combining Lemma C.2, Proposition C.1 (storage/retrieval), double returns, off-line returns,
and proper on-line subset returns. -/
theorem raw_off_bound_sharp {k : ℕ} (hk : 1 ≤ k) :
    ∃ Y₀ : ℕ, 10 ^ 6 ≤ Y₀ ∧ ∃ C_raw : ℝ, 0 < C_raw ∧
      ∀ (P : SMP) (m : ℕ),
        P.k = k →
        4 ≤ P.H →
        ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
        (∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1) →
        (∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1) →
        (∀ u, P.ψ (-u) = P.ψ u) →
        (∀ a, ‖P.hw a‖ ≤ 1) →
        4 * P.Y ≤ P.H →
        40 ≤ P.firstScale →
        Y₀ ≤ P.Y →
        (∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) →
        (∀ hJp : P.Jp.Nonempty, ∀ x : ℕ, Squarefree x →
          (∀ p ∈ x.primeFactors, ∃ i ∈ P.Jp.erase (P.Jp.max' hJp), inIntP P.lam P.H i p) →
          (∀ i ∈ P.Jp.erase (P.Jp.max' hJp), (x.primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1) →
          (x : ℝ) ≤ Real.exp (P.logScale (P.Jp.max' hJp) / 3)) →
        ((P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1) →
        ((m : ℝ) ^ P.k *
          ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale)) ≤ 1) →
        P.rawSaving m ≤ 1 →
        weightedBound P.weight (P.offMatrix (rawH P.hw P.ψ P.Y) m)
          (C_raw * (1 / Real.sqrt (P.slotNumber : ℝ) +
            P.rawSaving m +
            Real.sqrt (((m : ℝ) + 1) ^ P.k * (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))))) := by
  obtain ⟨Y₀, hY₀_106, C_base, hC_base, hgram_all⟩ := gram_count_exists
  let C_g : ℝ := 220 + 2 * 10 ^ 17 + C_base * (2 : ℝ) ^ k
  have hCg_pos : 0 < C_g := by unfold C_g; positivity
  let C_raw : ℝ :=
    2 * (90 : ℝ) ^ k * Real.sqrt C_g +
    (180 : ℝ) ^ k +
    4 * (180 : ℝ) ^ k * Real.sqrt (34 * (4 * 10 ^ 12 + 4))
  refine ⟨Y₀, hY₀_106, C_raw, by unfold C_raw; positivity, ?_⟩
  intro P m hkP hH sc hη hψ heven hh hYH h40 hY₀ hv hC1 hJexp hC2 hraw1
  have hJ := sc.card
  have hJp_ne : P.Jp.Nonempty := Finset.card_pos.mp (by omega)
  let K := P.kernelMatrix (rawH P.hw P.ψ P.Y) m
  -- The 7 pairwise-disjoint masks on off-diagonal pairs
  let P_dbl : P.Space → P.Space → Prop := fun x y =>
    x.2 ≠ y.2 ∧ (P.returnIndices x.1.val x.2 y.1.val).Nonempty ∧
      (P.returnIndices y.1.val y.2 x.1.val).Nonempty
  let P_offF : P.Space → P.Space → Prop := fun x y =>
    x.2 ≠ y.2 ∧ P.returnIndices y.1.val y.2 x.1.val = ∅ ∧
      (P.returnIndices x.1.val x.2 y.1.val).Nonempty ∧ ¬ P.onLine x y
  let P_offR : P.Space → P.Space → Prop := fun x y =>
    x.2 ≠ y.2 ∧ P.returnIndices x.1.val x.2 y.1.val = ∅ ∧
      (P.returnIndices y.1.val y.2 x.1.val).Nonempty ∧ ¬ P.onLine y x
  let P_partF : P.Space → P.Space → Prop := fun x y =>
    x.2 ≠ y.2 ∧ P.returnIndices y.1.val y.2 x.1.val = ∅ ∧
      (P.returnIndices x.1.val x.2 y.1.val).Nonempty ∧
      P.returnIndices x.1.val x.2 y.1.val ≠ P.Jp ∧ P.onLine x y
  let P_partR : P.Space → P.Space → Prop := fun x y =>
    x.2 ≠ y.2 ∧ P.returnIndices x.1.val x.2 y.1.val = ∅ ∧
      (P.returnIndices y.1.val y.2 x.1.val).Nonempty ∧
      P.returnIndices y.1.val y.2 x.1.val ≠ P.Jp ∧ P.onLine y x
  let P_st : P.Space → P.Space → Prop := fun x y =>
    x.2 ≠ y.2 ∧ P.returnIndices x.1.val x.2 y.1.val = ∅ ∧
      P.returnIndices y.1.val y.2 x.1.val = P.Jp ∧ P.onLine y x
  let P_rt : P.Space → P.Space → Prop := fun x y =>
    x.2 ≠ y.2 ∧ P.returnIndices y.1.val y.2 x.1.val = ∅ ∧
      P.returnIndices x.1.val x.2 y.1.val = P.Jp ∧ P.onLine x y
  let mask (Q : P.Space → P.Space → Prop) : P.Space → P.Space → ℂ :=
    fun x y => if Q x y then K x y else 0
  -- Pointwise exact decomposition of offMatrix into the 7 masks
  have hsplit : P.offMatrix (rawH P.hw P.ψ P.Y) m = fun x y =>
      mask P_dbl x y + mask P_offF x y + mask P_offR x y +
      mask P_partF x y + mask P_partR x y + mask P_st x y + mask P_rt x y := by
    funext x y
    by_cases hxy : x.2 = y.2
    · simp [offMatrix, mask, P_dbl, P_offF, P_offR, P_partF, P_partR, P_st, P_rt, hxy]
    · by_cases hk0 : K x y = 0
      · simp [offMatrix, mask, K, hxy, hk0]
      · have hcov := P.offdiag_coverage m x y hH hxy hk0
        dsimp only [offMatrix, mask, P_dbl, P_offF, P_offR, P_partF, P_partR, P_st, P_rt]
        rw [ite_eq_right hxy]
        by_cases hI : (P.returnIndices x.1.val x.2 y.1.val).Nonempty
        · by_cases hS : (P.returnIndices y.1.val y.2 x.1.val).Nonempty
          · have hI0 : P.returnIndices x.1.val x.2 y.1.val ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hI
            have hS0 : P.returnIndices y.1.val y.2 x.1.val ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS
            simp [hxy, hI, hS, hI0, hS0, K]
          · have hS0 : P.returnIndices y.1.val y.2 x.1.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
            have hI0 : P.returnIndices x.1.val x.2 y.1.val ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hI
            have hS_ne_Jp : P.returnIndices y.1.val y.2 x.1.val ≠ P.Jp := by
              rw [hS0]; exact (Finset.nonempty_iff_ne_empty.mp hJp_ne).symm
            have hJp_ne0 : P.Jp ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hJp_ne
            by_cases hon : P.onLine x y
            · by_cases hIJp : P.returnIndices x.1.val x.2 y.1.val = P.Jp
              · simp [hxy, hI, hS, hS0, hI0, hS_ne_Jp, hon, hIJp, hJp_ne0, hJp_ne0.symm, K]
              · simp [hxy, hI, hS, hS0, hI0, hS_ne_Jp, hon, hIJp, K]
            · simp [hxy, hI, hS, hS0, hI0, hS_ne_Jp, hon, K]
        · have hI0 : P.returnIndices x.1.val x.2 y.1.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
          have hS : (P.returnIndices y.1.val y.2 x.1.val).Nonempty := hcov.resolve_left hI
          have hS0 : P.returnIndices y.1.val y.2 x.1.val ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS
          have hI_ne_Jp : P.returnIndices x.1.val x.2 y.1.val ≠ P.Jp := by
            rw [hI0]; exact (Finset.nonempty_iff_ne_empty.mp hJp_ne).symm
          have hJp_ne0 : P.Jp ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hJp_ne
          by_cases hon : P.onLine y x
          · by_cases hSJp : P.returnIndices y.1.val y.2 x.1.val = P.Jp
            · simp [hxy, hI, hS, hI0, hS0, hI_ne_Jp, hon, hSJp, hJp_ne0, hJp_ne0.symm, K]
            · simp [hxy, hI, hS, hI0, hS0, hI_ne_Jp, hon, hSJp, K]
          · simp [hxy, hI, hS, hI0, hS0, hI_ne_Jp, hon, K]
  -- Common row bounds from P3.raw_rows
  have hRs_nn : 0 ≤ P.rawSaving m := by unfold rawSaving; positivity
  have hrow_ne : ∀ x, ∑ y, (if P.rowFlag Finset.Nonempty x y then ‖K x y‖ else 0) ≤
      (180 : ℝ) ^ P.k * P.rawSaving m := fun x =>
    P.raw_rows m x hH sc hη hψ hYH h40 hv Finset.Nonempty _ hRs_nn
      (fun h => (Finset.not_nonempty_empty h).elim) le_rfl hh
  have hrow_all : ∀ x, ∑ y, ‖K x y‖ ≤ (180 : ℝ) ^ P.k * 34 := fun x => by
    have hall := P.raw_rows m x hH sc hη hψ hYH h40 hv (fun _ => True) 34 (by norm_num)
      (fun _ => by norm_num) (by linarith) hh
    refine le_trans ?_ hall
    refine Finset.sum_le_sum fun y _ => ?_
    simp [rowFlag, K]
  -- 1. Double return bound
  have hB_dbl : weightedBound P.weight (mask P_dbl) ((180 : ℝ) ^ P.k * P.rawSaving m) := by
    have h1 := P.schur_raw_mask m heven P_dbl (R := (180 : ℝ) ^ P.k * P.rawSaving m)
      (C := (180 : ℝ) ^ P.k * P.rawSaving m) (by positivity) (by positivity)
      (fun x => (Finset.sum_le_sum fun y _ => by
        by_cases h : P_dbl x y
        · simp only [h, ite_true, rowFlag, h.2.1]; exact le_rfl
        · simp only [h, ite_false]; split_ifs <;> positivity).trans (hrow_ne x))
      (fun y => (Finset.sum_le_sum fun x _ => by
        by_cases h : P_dbl x y
        · simp only [h, ite_true, rowFlag, h.2.2]; exact le_rfl
        · simp only [h, ite_false]; split_ifs <;> positivity).trans (hrow_ne y))
    simpa only [Real.mul_self_sqrt (show 0 ≤ (180 : ℝ) ^ P.k * P.rawSaving m by positivity)] using h1
  -- 2-3. Off-line return bounds (forward & reverse)
  let R_off : ℝ := 33 * (180 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale)
  have hRoff_nn : 0 ≤ R_off := by unfold R_off; positivity
  let C_full : ℝ := (180 : ℝ) ^ P.k * 34
  have hCfull_nn : 0 ≤ C_full := by unfold C_full; positivity
  have hB_offF : weightedBound P.weight (mask P_offF) (Real.sqrt R_off * Real.sqrt C_full) :=
    P.schur_raw_mask m heven P_offF hRoff_nn hCfull_nn
      (fun x => (Finset.sum_le_sum fun y _ => by
        by_cases h : P_offF x y
        · simp only [h, h.2.2.1, h.2.2.2, and_self, ite_true]; exact le_rfl
        · simp only [h, ite_false]; split_ifs <;> positivity).trans
          (P.offline_raw_row_le m x hH sc hη hψ hh hYH hv))
      (fun y => (Finset.sum_le_sum fun x _ => by
        split_ifs <;> [exact le_rfl; exact norm_nonneg _]).trans (hrow_all y))
  have hB_offR : weightedBound P.weight (mask P_offR) (Real.sqrt C_full * Real.sqrt R_off) :=
    P.schur_raw_mask m heven P_offR hCfull_nn hRoff_nn
      (fun x => (Finset.sum_le_sum fun y _ => by
        split_ifs <;> [exact le_rfl; exact norm_nonneg _]).trans (hrow_all x))
      (fun y => (Finset.sum_le_sum fun x _ => by
        by_cases h : P_offR x y
        · simp only [h, h.2.2.1, h.2.2.2, and_self, ite_true]; exact le_rfl
        · simp only [h, ite_false]; split_ifs <;> positivity).trans
          (P.offline_raw_row_le m y hH sc hη hψ hh hYH hv))
  -- 4-5. Proper on-line subset return bounds (forward & reverse)
  let R_part : ℝ := (4 * 10 ^ 12 + 4) * (180 : ℝ) ^ P.k * ((m : ℝ) + 1) ^ P.k *
    (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))
  have hRpart_nn : 0 ≤ R_part := by unfold R_part; positivity
  have hB_partF : weightedBound P.weight (mask P_partF) (Real.sqrt R_part * Real.sqrt C_full) :=
    P.schur_raw_mask m heven P_partF hRpart_nn hCfull_nn
      (fun x => (Finset.sum_le_sum fun y _ => by
        by_cases h : P_partF x y
        · rw [ite_eq_left h, ite_eq_left ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩]
        · rw [ite_eq_right h]; split_ifs <;> positivity).trans
          (P.subset_online_raw_row_le m x hH sc hη hψ hh hv))
      (fun y => (Finset.sum_le_sum fun x _ => by
        split_ifs <;> [exact le_rfl; exact norm_nonneg _]).trans (hrow_all y))
  have hB_partR : weightedBound P.weight (mask P_partR) (Real.sqrt C_full * Real.sqrt R_part) :=
    P.schur_raw_mask m heven P_partR hCfull_nn hRpart_nn
      (fun x => (Finset.sum_le_sum fun y _ => by
        split_ifs <;> [exact le_rfl; exact norm_nonneg _]).trans (hrow_all x))
      (fun y => (Finset.sum_le_sum fun x _ => by
        by_cases h : P_partR x y
        · rw [ite_eq_left h, ite_eq_left ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩]
        · rw [ite_eq_right h]; split_ifs <;> positivity).trans
          (P.subset_online_raw_row_le m y hH sc hη hψ hh hv))
  -- 6-7. Pure on-line storage and retrieval via Prop C.1 + Lemma C.2
  have hgram : ∀ n : P.Memory, (P.support n).card ≤ m →
      ∀ r ∈ P.storeRows, ((P.gramPairs n r).card : ℝ) ≤ C_g * (P.Y : ℝ) := by
    intro n hn r _
    have hC2_n : (((P.support n).card : ℝ) ^ P.k *
        ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
          (P.Jn : ℝ) * Real.exp (-P.firstScale)) ≤ 1) := by
      have hpow : ((P.support n).card : ℝ) ^ P.k ≤ (m : ℝ) ^ P.k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) P.k
      exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hC2
    have hg := hgram_all P n r hJp_ne hH sc hYH h40 hY₀ (hC1 hJp_ne) hJexp hC2_n
    rwa [hkP] at hg
  have hB_st : weightedBound P.weight (mask P_st)
      ((90 : ℝ) ^ P.k * Real.sqrt C_g / Real.sqrt (P.slotNumber : ℝ)) :=
    P.store_raw_bound m hH sc.dOne sc.yOne hJ hη hψ heven hh hv hCg_pos.le hgram (mask P_st)
      (fun x y hnl => by
        by_cases hst : P_st x y
        · by_cases hk0 : K x y = 0
          · simp [mask, hst, hk0]
          · exfalso
            exact hnl (P.liveStore_of_raw_entry m hH sc.dOne hk0 hst.2.1 hst.2.2.1
              (hst.2.2.1 ▸ hst.2.2.2))
        · simp [mask, hst])
      (fun x y _ => by
        dsimp only [mask, K]; split_ifs <;> [exact le_rfl; simp])
  have hB_rt : weightedBound P.weight (mask P_rt)
      ((90 : ℝ) ^ P.k * Real.sqrt C_g / Real.sqrt (P.slotNumber : ℝ)) :=
    P.retrieve_raw_bound m hH sc.dOne sc.yOne hJ hη hψ heven hh hv hCg_pos.le hgram (mask P_rt)
      (fun x y hnl => by
        by_cases hrt : P_rt x y
        · by_cases hk0 : K x y = 0
          · simp [mask, hrt, hk0]
          · exfalso
            have hk0_rev : K y x ≠ 0 := by
              intro hzero
              have hbal := P.kernel_balance (rawH_symm P.hw heven P.Y) m x y
              dsimp only [K] at hzero
              rw [hzero, norm_zero, mul_zero] at hbal
              have hwx : P.weight x = 0 := (mul_eq_zero.mp hbal).resolve_right (norm_ne_zero_iff.mpr hk0)
              have hwx_pos : 0 < P.weight x := by
                unfold weight κ
                have hVpos : 0 < VV P.lam P.H P.Jp :=
                  Finset.prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj)
                refine mul_pos (by positivity) (Finset.prod_pos fun q _ => ?_)
                unfold lineMass atom; split_ifs <;> positivity
              linarith
            exact hnl (P.liveStore_of_raw_entry m hH sc.dOne hk0_rev hrt.2.1 hrt.2.2.1
              (hrt.2.2.1 ▸ hrt.2.2.2))
        · simp [mask, hrt])
      (fun x y _ => by
        dsimp only [mask, K]; split_ifs <;> [exact le_rfl; simp])
  -- Sum all 7 bounds and absorb into C_raw * (...)
  have htot := bound_sum (bound_sum (bound_sum (bound_sum (bound_sum (bound_sum
    hB_dbl hB_offF) hB_offR) hB_partF) hB_partR) hB_st) hB_rt
  rw [← hsplit] at htot
  refine P.weighted_bound_mono _ htot ?_
  have hRoff_le : R_off ≤ R_part := by
    unfold R_off R_part
    have h1 : (33 : ℝ) ≤ 4 * 10 ^ 12 + 4 := by norm_num
    have h2 : Real.exp (-P.firstScale) ≤ Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5) := by
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) P.Y) (-(1 : ℝ) / 5)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
      h2 (Real.exp_pos _).le (by positivity)
  have hsqrt_part : Real.sqrt R_part * Real.sqrt C_full =
      (180 : ℝ) ^ P.k * Real.sqrt (34 * (4 * 10 ^ 12 + 4)) *
        Real.sqrt (((m : ℝ) + 1) ^ P.k * (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) := by
    rw [← Real.sqrt_mul hRpart_nn]
    have hrew : R_part * C_full =
        (((180 : ℝ) ^ P.k) ^ 2) * ((34 * (4 * 10 ^ 12 + 4)) *
          (((m : ℝ) + 1) ^ P.k * (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)))) := by
      unfold R_part C_full; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 34 * (4 * 10 ^ 12 + 4)), mul_assoc]
  have hsqrt_off : Real.sqrt R_off * Real.sqrt C_full ≤ Real.sqrt R_part * Real.sqrt C_full :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRoff_le) (Real.sqrt_nonneg _)
  have h1_nn : 0 ≤ 1 / Real.sqrt (P.slotNumber : ℝ) := by positivity
  have h2_nn : 0 ≤ P.rawSaving m := hRs_nn
  have h3_nn : 0 ≤ Real.sqrt (((m : ℝ) + 1) ^ P.k *
      (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) := Real.sqrt_nonneg _
  rw [hkP]
  have hsum_bd :
      (180 : ℝ) ^ k * P.rawSaving m + Real.sqrt R_off * Real.sqrt C_full +
      Real.sqrt C_full * Real.sqrt R_off + Real.sqrt R_part * Real.sqrt C_full +
      Real.sqrt C_full * Real.sqrt R_part +
      (90 : ℝ) ^ k * Real.sqrt C_g / Real.sqrt (P.slotNumber : ℝ) +
      (90 : ℝ) ^ k * Real.sqrt C_g / Real.sqrt (P.slotNumber : ℝ) ≤
      (2 * (90 : ℝ) ^ k * Real.sqrt C_g) * (1 / Real.sqrt (P.slotNumber : ℝ)) +
      (180 : ℝ) ^ k * P.rawSaving m +
      (4 * (180 : ℝ) ^ k * Real.sqrt (34 * (4 * 10 ^ 12 + 4))) *
        Real.sqrt (((m : ℝ) + 1) ^ k * (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) := by
    rw [hkP] at hsqrt_part
    have hcomm1 : Real.sqrt C_full * Real.sqrt R_off = Real.sqrt R_off * Real.sqrt C_full := mul_comm _ _
    have hcomm2 : Real.sqrt C_full * Real.sqrt R_part = Real.sqrt R_part * Real.sqrt C_full := mul_comm _ _
    rw [hcomm1, hcomm2]
    have hdiv : (90 : ℝ) ^ k * Real.sqrt C_g / Real.sqrt (P.slotNumber : ℝ) =
        ((90 : ℝ) ^ k * Real.sqrt C_g) * (1 / Real.sqrt (P.slotNumber : ℝ)) := by ring
    rw [hdiv]
    linarith only [hsqrt_off, hsqrt_part]
  refine hsum_bd.trans ?_
  have hc1 : 2 * (90 : ℝ) ^ k * Real.sqrt C_g ≤ C_raw := by
    dsimp only [C_raw]; linarith [show 0 ≤ (180 : ℝ) ^ k by positivity,
      show 0 ≤ 4 * (180 : ℝ) ^ k * Real.sqrt (34 * (4 * 10 ^ 12 + 4)) by positivity]
  have hc2 : (180 : ℝ) ^ k ≤ C_raw := by
    dsimp only [C_raw]; linarith [show 0 ≤ 2 * (90 : ℝ) ^ k * Real.sqrt C_g by positivity,
      show 0 ≤ 4 * (180 : ℝ) ^ k * Real.sqrt (34 * (4 * 10 ^ 12 + 4)) by positivity]
  have hc3 : 4 * (180 : ℝ) ^ k * Real.sqrt (34 * (4 * 10 ^ 12 + 4)) ≤ C_raw := by
    dsimp only [C_raw]; linarith [show 0 ≤ 2 * (90 : ℝ) ^ k * Real.sqrt C_g by positivity,
      show 0 ≤ (180 : ℝ) ^ k by positivity]
  rw [hkP] at h3_nn
  have ht1 := mul_le_mul_of_nonneg_right hc1 h1_nn
  have ht2 := mul_le_mul_of_nonneg_right hc2 h2_nn
  have ht3 := mul_le_mul_of_nonneg_right hc3 h3_nn
  have hdist : C_raw * (1 / Real.sqrt (P.slotNumber : ℝ) + P.rawSaving m +
        Real.sqrt (((m : ℝ) + 1) ^ k * (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)))) =
      C_raw * (1 / Real.sqrt (P.slotNumber : ℝ)) + C_raw * P.rawSaving m +
      C_raw * Real.sqrt (((m : ℝ) + 1) ^ k *
        (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) := by ring
  linarith only [ht1, ht2, ht3, hdist]

end SMP

end

end KcThm26.CM.KcShiftSharp
