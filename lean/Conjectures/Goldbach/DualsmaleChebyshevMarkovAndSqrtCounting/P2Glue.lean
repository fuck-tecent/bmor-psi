import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.PartTwo
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.FirstInv
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.LayerCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.SchlichtCont

section

open Finset Polynomial
open scoped BigOperators

namespace ChebyshevMarkovContinuum

private def nodeIndices (d : ℕ) : Finset ℕ := range (d + 1)

-- The two factors of the Lagrange weight for the first derivative.
private def lagrangeDenominator {F : Type*} [Field F] (d : ℕ) (v : ℕ → F) (i : ℕ) : F :=
  ∏ j ∈ (nodeIndices d).erase i, (v i - v j)

private def lagrangeNumerator {F : Type*} [Field F] (d : ℕ) (v : ℕ → F) (x : F) (i : ℕ) : F :=
  ∑ t ∈ ((nodeIndices d).erase i).powersetCard (d - 1), ∏ j ∈ t, (x - v j)

private theorem eval_derivative_at_nodes {F : Type*} [Field F]
    {d : ℕ} (hd : 1 ≤ d) {v : ℕ → F} (hv : Set.InjOn v (nodeIndices d))
    {Q : F[X]} (hQ : Q.natDegree ≤ d) (x : F) :
    Q.derivative.eval x =
      ∑ i ∈ nodeIndices d, Q.eval (v i) / lagrangeDenominator d v i *
        lagrangeNumerator d v x i := by
  have hdeg : Q.degree < ((nodeIndices d).card : WithBot ℕ) := by
    rw [nodeIndices, card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hQ))
  have hk : 1 < (nodeIndices d).card := by simpa [nodeIndices] using (show 0 < d by omega)
  simpa [lagrangeDenominator, lagrangeNumerator, nodeIndices] using
    (Lagrange.eval_iterate_derivative_eq_sum hv hdeg hk x)

-- The alternating extremal values of T give the signs of the real weights at 1.
private theorem chebyshev_weight_sum {d : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ nodeIndices d,
      lagrangeNumerator d (Chebyshev.node d) 1 i /
        ‖lagrangeDenominator d (Chebyshev.node d) i‖) = (d : ℝ) ^ 2 := by
  let t := Chebyshev.node d
  have hdT : (Chebyshev.T ℝ (d : ℤ)).natDegree ≤ d := by simp
  have hEval := eval_derivative_at_nodes hd (Chebyshev.strictAntiOn_node d).injOn hdT (1 : ℝ)
  have hDer : (Chebyshev.T ℝ (d : ℤ)).derivative.eval 1 = (d : ℝ) ^ 2 := by
    simpa using Chebyshev.derivative_T_eval_one (R := ℝ) (d : ℤ)
  rw [hDer] at hEval
  rw [hEval]
  apply sum_congr rfl
  intro i hi
  have hid : i ≤ d := by simpa [nodeIndices] using hi
  have hs : 0 < (-1 : ℝ) ^ i * lagrangeDenominator d t i :=
    Chebyshev.zero_lt_prod_node_sub_node hid
  have habs : ‖lagrangeDenominator d t i‖ =
      (-1 : ℝ) ^ i * lagrangeDenominator d t i := by
    rw [← abs_of_pos hs, abs_mul, abs_neg_one_pow, one_mul, Real.norm_eq_abs]
  have hn : lagrangeDenominator d t i ≠ 0 := by
    intro he
    rw [he, mul_zero] at hs
    exact lt_irrefl _ hs
  have hval : (Chebyshev.T ℝ (d : ℤ)).eval (t i) = (-1 : ℝ) ^ i :=
    Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr hid)
  change lagrangeNumerator d t 1 i / ‖lagrangeDenominator d t i‖ =
    (Chebyshev.T ℝ (d : ℤ)).eval (t i) / lagrangeDenominator d t i *
      lagrangeNumerator d t 1 i
  rw [habs, hval, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by positivity) hn) hn]
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) *
        (lagrangeNumerator d t 1 i * lagrangeDenominator d t i) := by rw [hsign, one_mul]
    _ = _ := by ring

private theorem radial_interpolation {d : ℕ} (hd : 1 ≤ d)
    (Q : ℂ[X]) (hQ : Q.natDegree ≤ d) (v : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ i, ‖(0 : ℂ) - v i‖ = 1 - Chebyshev.node d i)
    (hval : ∀ i ∈ nodeIndices d, ‖Q.eval (v i)‖ ≤ M) :
    ‖Q.derivative.eval 0‖ ≤ M * (d : ℝ) ^ 2 := by
  let t := Chebyshev.node d
  have ht : Set.InjOn t (nodeIndices d) := (Chebyshev.strictAntiOn_node d).injOn
  have hvi : Set.InjOn v (nodeIndices d) := by
    intro i hi j hj h
    apply ht hi hj
    have hv' := hv i
    rw [h, hv j] at hv'
    linarith only [hv']
  -- Reverse triangle inequality compares each complex separation to its radial separation.
  have hden (i : ℕ) :
      ‖lagrangeDenominator d t i‖ ≤ ‖lagrangeDenominator d v i‖ := by
    simp only [lagrangeDenominator, norm_prod]
    apply prod_le_prod₀ (fun j _ => norm_nonneg _)
    intro j _
    have hrev := abs_norm_sub_norm_le (0 - v i) (0 - v j)
    rw [hv i, hv j] at hrev
    change |1 - t i - (1 - t j)| ≤ ‖(0 - v i) - (0 - v j)‖ at hrev
    rw [show 1 - t i - (1 - t j) = t j - t i by ring, abs_sub_comm,
      show (0 - v i) - (0 - v j) = v j - v i by abel, norm_sub_rev] at hrev
    simpa only [Real.norm_eq_abs] using hrev
  have hnum (i : ℕ) :
      ‖lagrangeNumerator d v 0 i‖ ≤ lagrangeNumerator d t 1 i := by
    unfold lagrangeNumerator
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    simp only [norm_prod, hv, t, le_refl]
  have hdenpos (i : ℕ) (hi : i ∈ nodeIndices d) :
      0 < ‖lagrangeDenominator d t i‖ := by
    apply norm_pos_iff.mpr
    exact prod_ne_zero_iff.mpr (fun j hj =>
      sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1
        (ht (mem_erase.mp hj).2 hi h.symm)))
  rw [eval_derivative_at_nodes hd hvi hQ]
  calc
    ‖∑ i ∈ nodeIndices d, Q.eval (v i) / lagrangeDenominator d v i *
        lagrangeNumerator d v 0 i‖
        ≤ ∑ i ∈ nodeIndices d, ‖Q.eval (v i) / lagrangeDenominator d v i *
            lagrangeNumerator d v 0 i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ nodeIndices d, M *
          (lagrangeNumerator d t 1 i / ‖lagrangeDenominator d t i‖) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_div, div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div₀ (mul_nonneg hM ((norm_nonneg _).trans (hnum i)))
        (mul_le_mul (hval i hi) (hnum i) (norm_nonneg _) hM) (hdenpos i hi) (hden i)
    _ = M * (d : ℝ) ^ 2 := by rw [← mul_sum, chebyshev_weight_sum hd]

private theorem radial_node {E : Set ℂ} (hE : IsConnected E) {x y : ℂ}
    (hx : x ∈ E) (hy : y ∈ E) {r : ℝ} (hr : 0 ≤ r) (hry : r ≤ ‖y - x‖) :
    ∃ z ∈ E, ‖z - x‖ = r := by
  let f : ℂ → ℝ := fun z => ‖z - x‖
  have hf : Continuous f := by fun_prop
  have hI := hE.isPreconnected.image f hf.continuousOn
  have hx' : 0 ∈ f '' E := ⟨x, hx, by simp [f]⟩
  have hy' : ‖y - x‖ ∈ f '' E := ⟨y, hy, rfl⟩
  exact hI.Icc_subset hx' hy' ⟨hr, hry⟩

private theorem bound_from_pair {d : ℕ} (hd : 1 ≤ d) {Q : ℂ[X]}
    (hQ : Q.natDegree ≤ d) {E : Set ℂ} (hE : IsConnected E) {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ z ∈ E, ‖Q.eval z‖ ≤ M)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) (hyx : y ≠ x) :
    ‖Q.derivative.eval x‖ ≤ (2 * (d : ℝ) ^ 2 / ‖y - x‖) * M := by
  let a : ℝ := ‖y - x‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hw (i : ℕ) : ∃ z ∈ E, ‖z - x‖ = a * (1 - Chebyshev.node d i) := by
    have hi := Chebyshev.node_mem_Icc (n := d) (i := i)
    apply radial_node hE hx hy
    · exact mul_nonneg ha.le (sub_nonneg.mpr hi.2)
    · calc
        a * (1 - Chebyshev.node d i) ≤ a * 2 :=
          mul_le_mul_of_nonneg_left (by linarith only [hi.1]) ha.le
        _ = ‖y - x‖ := by dsimp [a]; ring
  choose w hwe hwr using hw
  let v (i : ℕ) : ℂ := (w i - x) / (a : ℂ)
  have hv (i : ℕ) : ‖(0 : ℂ) - v i‖ = 1 - Chebyshev.node d i := by
    change ‖(0 : ℂ) - (w i - x) / (a : ℂ)‖ = _
    rw [zero_sub, norm_neg, norm_div, hwr, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_div_cancel_left₀ _ ha.ne'
  let L : ℂ[X] := C x + C (a : ℂ) * X
  have hL : L.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le (by simp)
    exact natDegree_mul_le.trans (by simp)
  have hQL : (Q.comp L).natDegree ≤ d :=
    natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hQ hL)
  have hEval (i : ℕ) : (Q.comp L).eval (v i) = Q.eval (w i) := by
    rw [eval_comp]
    congr 1
    simp only [L, eval_add, eval_C, eval_mul, eval_X, v]
    rw [mul_comm (a : ℂ), div_mul_cancel₀ _ haC]
    abel
  have hDer : (Q.comp L).derivative.eval 0 = (a : ℂ) * Q.derivative.eval x := by
    simp [derivative_comp, L]
  have hRad := radial_interpolation hd (Q.comp L) hQL v M hM hv
    (fun i _ => hEval i ▸ hval (w i) (hwe i))
  rw [hDer, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at hRad
  calc
    ‖Q.derivative.eval x‖ ≤ (M * (d : ℝ) ^ 2) / a :=
      (le_div_iff₀ ha).mpr (by simpa only [mul_comm ‖Q.derivative.eval x‖] using hRad)
    _ = _ := by dsimp [a]; ring

private theorem four_le_exp_sum : (4 : ℝ) ≤ Real.exp 2 + Real.exp (-2) := by
  have hexp : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num]
  rw [hexp]
  have h := Real.exp_one_gt_two
  have hprod := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2) h
  linarith only [hprod, Real.exp_pos (-2)]

theorem continuum_markov :
  (∀ (d : ℕ) (Q : Polynomial ℂ) (E : Set ℂ) (M : ℝ), 1 ≤ d → Q.natDegree ≤ d → IsCompact E → IsConnected E → 0 ≤ M → (∀ z ∈ E, ‖Q.eval z‖ ≤ M) → ∀ z₁ ∈ E, ∀ z₂ ∈ E, z₁ ≠ z₂ → ∀ x ∈ E, ‖(Polynomial.derivative Q).eval x‖ ≤ ((Real.exp 2 + Real.exp (-2)) * (d : ℝ) ^ 2 / ‖z₁ - z₂‖) * M) := by
  intro d Q E M hd hQ _ hE hM hval z₁ hz₁ z₂ hz₂ hne x hx
  have hz : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - x‖ + ‖z₂ - x‖ := by
    simpa only [norm_sub_rev x z₂] using norm_sub_le_norm_sub_add_norm_sub z₁ x z₂
  have hfar : ∃ y ∈ E, ‖z₁ - z₂‖ / 2 ≤ ‖y - x‖ := by
    by_cases h : ‖z₁ - z₂‖ / 2 ≤ ‖z₁ - x‖
    · exact ⟨z₁, hz₁, h⟩
    · exact ⟨z₂, hz₂, by linarith only [htri, lt_of_not_ge h]⟩
  obtain ⟨y, hy, hyr⟩ := hfar
  have hyx : y ≠ x :=
    sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hz).trans_le hyr))
  refine (bound_from_pair hd hQ hE hM hval hx hy hyx).trans ?_
  apply mul_le_mul_of_nonneg_right _ hM
  calc
    2 * (d : ℝ) ^ 2 / ‖y - x‖ ≤ 2 * (d : ℝ) ^ 2 / (‖z₁ - z₂‖ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hz) hyr
    _ = 4 * (d : ℝ) ^ 2 / ‖z₁ - z₂‖ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right four_le_exp_sum (sq_nonneg _)) hz.le

end ChebyshevMarkovContinuum
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MacroAndFinalCore.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

private lemma multiset_log_prod {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) :
    (s.map Real.log).sum = Real.log s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have ht_prod : 0 < t.prod := Multiset.prod_pos ht
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
      Real.log_mul (ne_of_gt ha) (ne_of_gt ht_prod), ih ht]

lemma maxCritRadius_attained {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) :
    (∃ c ∈ criticalPoints P, maxCritRadius P = ‖c‖) ∧
    (∀ c ∈ criticalPoints P, ‖c‖ ≤ maxCritRadius P) ∧
    0 < maxCritRadius P := by
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
  have hc₀S : c₀ ∈ criticalPoints P := by
    rw [hset]
    exact hc₀_mem
  have hgreatest : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖c₀‖ := by
    refine ⟨⟨c₀, hc₀S, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [hset] at hc
    exact hc₀_max c hc
  have hsup : maxCritRadius P = ‖c₀‖ := hgreatest.csSup_eq
  have hc₀_ne0 : c₀ ≠ 0 := by
    intro h0
    subst h0
    have h1 : P.derivative.eval 0 = 0 := hc₀S
    rw [hP.2.2] at h1
    exact one_ne_zero h1
  refine ⟨⟨c₀, hc₀S, hsup⟩, ?_, ?_⟩
  · intro c hc
    rw [hsup]
    rw [hset] at hc
    exact hc₀_max c hc
  · rw [hsup]
    exact norm_pos_iff.mpr hc₀_ne0

theorem prop_3_1_scale_ratio_of_chebyshev_and_Mhalf (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (v c₁ : ℂ) (hv : 0 < ‖v‖)
    (hMhalf : 6 / 25 < layerMassM P v c₁ (1 / 2))
    (hCheb : (d : ℝ) * dualSmaleD0 P ≥ ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2)
    (hFirst : ‖v‖ ≤ dualSmaleD0 P * maxCritRadius P) :
    let X := (d : ℝ) * dualSmaleD0 P
    let K := 4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))
    1 / (4 * K ^ (25 * X ^ 2)) ≤ (d : ℝ) * ‖v‖ / maxCritRadius P ∧
    (d : ℝ) * ‖v‖ / maxCritRadius P ≤ X := by
  dsimp only
  set R : ℝ := maxCritRadius P
  set G : ℝ := critGeomMean P
  set Xv : ℝ := (d : ℝ) * dualSmaleD0 P
  set n : ℕ := d - 1
  set K : ℝ := 4 * (2 * Xv) ^ (1 / (n : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_lt_d : (n : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega)
  obtain ⟨⟨cR, _, _⟩, hR_ge, hR_pos⟩ := maxCritRadius_attained hd hP
  have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  obtain ⟨_, _, hne0, ⟨cD, _, hD_eq⟩, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
  have hD_nonneg : 0 ≤ dualSmaleD0 P := by
    unfold dualSmaleD0
    rw [hD_eq]
    exact secantRatio_nonneg P 0 cD
  have hcrit_pos : ∀ c ∈ criticalCopies P, 0 < ‖c‖ := by
    intro c hc
    have hne := derivative_ne_zero_of_natDegree hd hP.1
    have hmem : c ∈ criticalPoints P := (Polynomial.mem_roots hne).mp hc
    exact norm_pos_iff.mpr (hne0 c hmem)
  have hcrit_leR : ∀ c ∈ criticalCopies P, ‖c‖ ≤ R := by
    intro c hc
    have hne := derivative_ne_zero_of_natDegree hd hP.1
    exact hR_ge c ((Polynomial.mem_roots hne).mp hc)
  have hcard_n : (criticalCopies P).card = n := card_criticalCopies hd hP.1
  -- Upper bound: d * ‖v‖ / R ≤ Xv
  have hupper : (d : ℝ) * ‖v‖ / R ≤ Xv := by
    rw [div_le_iff₀ hR_pos]
    dsimp only [Xv]
    nlinarith only [hFirst, hd_pos]
  -- Show 0 < D(P) and 0 < Xv from hMhalf
  have hD_pos : 0 < dualSmaleD0 P := by
    by_contra hle
    have hD0 : dualSmaleD0 P = 0 := le_antisymm (not_lt.mp hle) hD_nonneg
    have hM0 : layerMassM P v c₁ (1 / 2) = 0 := by
      unfold layerMassM
      suffices h : (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ (1 / 2)) = 0 by
        rw [h]
        simp
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro c hc
      rcases Multiset.mem_filter.mp hc with ⟨hc_root, hc_dom⟩
      have hne := derivative_ne_zero_of_natDegree hd hP.1
      have hc_crit : c ∈ criticalPoints P := (Polynomial.mem_roots hne).mp hc_root
      have hsec : secantRatio P 0 c = ‖P.eval c / c‖ := by
        unfold secantRatio
        rw [hP.2.1, hP.2.2]
        simp
      have hle0 : ‖P.eval c / c‖ ≤ 0 := by
        rw [← hsec, ← hD0]
        exact hD_ge c hc_crit
      have hpc0 : ‖P.eval c‖ = 0 := by
        have hdiv0 : ‖P.eval c‖ / ‖c‖ = 0 := by
          rw [← norm_div]
          exact le_antisymm hle0 (norm_nonneg _)
        have hcpos : 0 < ‖c‖ := hcrit_pos c hc_root
        exact (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hcpos)
      have hset := connectedComponentIn_subset _ _ hc_dom
      linarith only [hset.2, hpc0, hv]
    linarith only [hMhalf, hM0]
  have hX_pos : 0 < Xv := mul_pos hd_pos hD_pos
  -- Show 1 ≤ R * G ≤ K
  have hprod_inv_pos : 0 < ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
    apply Multiset.prod_pos
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
    exact inv_pos.mpr (hcrit_pos c hc)
  have hG_pos : 0 < G := by
    dsimp [G, critGeomMean]
    rw [hP.1]
    exact Real.rpow_pos_of_pos hprod_inv_pos _
  have hRG_eq_rpow :
      R * G = (((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod) ^ (1 / (n : ℝ)) := by
    have hprod_eq :
        ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod =
          R ^ n * ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
      have h1 :
          ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)) =
            ((criticalCopies P).map (fun c : ℂ => R * ‖c‖⁻¹)) := by
        apply Multiset.map_congr rfl
        intro c _
        rw [div_eq_mul_inv]
      rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard_n]
    rw [hprod_eq, Real.mul_rpow (pow_nonneg (le_of_lt hR_pos) n) (le_of_lt hprod_inv_pos)]
    have hRn : (R ^ n) ^ (1 / (n : ℝ)) = R := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast (le_of_lt hR_pos) (by omega)
    rw [hRn]
    dsimp [G, critGeomMean]
    rw [hP.1]
  have hRG_ge1 : 1 ≤ R * G := by
    rw [hRG_eq_rpow]
    have hprod_ge1 : 1 ≤ ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod := by
      apply Multiset.one_le_prod
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
      rw [one_le_div (hcrit_pos c hc)]
      exact hcrit_leR c hc
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / (n : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow zero_le_one hprod_ge1 (by positivity)
  have hRG_le_K : R * G ≤ K := by
    have hpow_le : ((R * G) / 4) ^ n ≤ 2 * Xv := by
      have : ((R * G) / 4) ^ n / 2 ≤ Xv := hCheb
      linarith only [this]
    have hbase_nonneg : 0 ≤ (R * G) / 4 := by positivity
    have hrpow_le : (((R * G) / 4) ^ n) ^ (1 / (n : ℝ)) ≤ (2 * Xv) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hbase_nonneg n) hpow_le (by positivity)
    rw [one_div, Real.pow_rpow_inv_natCast hbase_nonneg (by omega), ← one_div] at hrpow_le
    dsimp only [K]
    linarith only [hrpow_le]
  have hK_ge1 : 1 ≤ K := le_trans hRG_ge1 hRG_le_K
  -- Split on xmin ≥ 1/4 vs xmin < 1/4
  set xmin : ℝ := (d : ℝ) * ‖v‖ / R
  have hxmin_pos : 0 < xmin := by positivity
  by_cases hxmin_ge : 1 / 4 ≤ xmin
  · refine ⟨?_, hupper⟩
    have hKpow : 1 ≤ K ^ (25 * Xv ^ 2) :=
      Real.one_le_rpow hK_ge1 (by positivity)
    have hle14 : 1 / (4 * K ^ (25 * Xv ^ 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hKpow]
    exact le_trans hle14 hxmin_ge
  · push Not at hxmin_ge
    set xval : ℂ → ℝ := fun c => (d : ℝ) * ‖v‖ / ‖c‖
    set Good : Multiset ℂ := (criticalCopies P).filter (fun c => 1 / 4 < xval c ∧ xval c < 2 * Xv)
    set f : ℝ := (Good.card : ℝ) / (n : ℝ)
    -- Bound M(1/2) ≤ (n / d) * (1/16 + 4 * Xv^2 * f)
    set Chalf : Multiset ℂ := (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ (1 / 2))
    have hChalf_lt : ∀ c ∈ Chalf, xval c < 2 * Xv := by
      intro c hc
      rcases Multiset.mem_filter.mp hc with ⟨hc_root, hc_dom⟩
      have hne := derivative_ne_zero_of_natDegree hd hP.1
      have hc_crit : c ∈ criticalPoints P := (Polynomial.mem_roots hne).mp hc_root
      have hc_pos : 0 < ‖c‖ := hcrit_pos c hc_root
      have hset := connectedComponentIn_subset _ _ hc_dom
      have hPgt : (1 / 2 : ℝ) * ‖v‖ < ‖P.eval c‖ := hset.2
      have hsec : secantRatio P 0 c = ‖P.eval c‖ / ‖c‖ := by
        unfold secantRatio
        rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div]
      have hPle : ‖P.eval c‖ / ‖c‖ ≤ dualSmaleD0 P := by
        rw [← hsec]
        exact hD_ge c hc_crit
      have h1 : (1 / 2 : ℝ) * (‖v‖ / ‖c‖) < dualSmaleD0 P := by
        rw [← mul_div_assoc]
        exact lt_of_lt_of_le (div_lt_div_of_pos_right hPgt hc_pos) hPle
      have h1' : ‖v‖ / ‖c‖ < 2 * dualSmaleD0 P := by linarith only [h1]
      have h2 := mul_lt_mul_of_pos_left h1' hd_pos
      dsimp only [xval, Xv]
      rw [← mul_div_assoc] at h2
      linarith only [h2]
    have hMhalf_bound :
        layerMassM P v c₁ (1 / 2) ≤ ((n : ℝ) / (d : ℝ)) * (1 / 16 + 4 * Xv ^ 2 * f) := by
      have hrewrite :
          layerMassM P v c₁ (1 / 2) = (1 / (d : ℝ)) * (Chalf.map (fun c => xval c ^ 2)).sum := by
        unfold layerMassM
        rw [hP.1, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
        congr 1
        apply Multiset.map_congr rfl
        intro c _
        dsimp only [xval]
        have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        field_simp [hdne]
      rw [hrewrite]
      have hsplit := (Multiset.filter_add_not (fun c : ℂ => 1 / 4 < xval c) Chalf).symm
      set Chalf_hi := Chalf.filter (fun c => 1 / 4 < xval c)
      set Chalf_lo := Chalf.filter (fun c => ¬ 1 / 4 < xval c)
      have hlo_sum : (Chalf_lo.map (fun c => xval c ^ 2)).sum ≤ (n : ℝ) * (1 / 16) := by
        have hterm : ∀ c ∈ Chalf_lo, xval c ^ 2 ≤ 1 / 16 := by
          intro c hc
          have hle : xval c ≤ 1 / 4 := not_lt.mp (Multiset.mem_filter.mp hc).2
          have hnn : 0 ≤ xval c := by dsimp [xval]; positivity
          nlinarith only [hle, hnn]
        have h1 : (Chalf_lo.map (fun c => xval c ^ 2)).sum ≤ (Chalf_lo.card : ℝ) * (1 / 16) := by
          have := Multiset.sum_map_le_sum_map (fun c => xval c ^ 2) (fun _ => (1 / 16 : ℝ)) hterm
          simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using this
        have hcard_le : Chalf_lo.card ≤ n := by
          rw [← hcard_n]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
            (Multiset.card_le_card (Multiset.filter_le _ _))
        have hcardR : (Chalf_lo.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hcard_le
        linarith only [h1, hcardR]
      have hhi_sum : (Chalf_hi.map (fun c => xval c ^ 2)).sum ≤ (Good.card : ℝ) * (4 * Xv ^ 2) := by
        have hterm : ∀ c ∈ Chalf_hi, xval c ^ 2 ≤ 4 * Xv ^ 2 := by
          intro c hc
          have hc_chalf : c ∈ Chalf := (Multiset.mem_filter.mp hc).1
          have hlt := hChalf_lt c hc_chalf
          have hnn : 0 ≤ xval c := by dsimp [xval]; positivity
          nlinarith only [hlt, hnn]
        have h1 : (Chalf_hi.map (fun c => xval c ^ 2)).sum ≤ (Chalf_hi.card : ℝ) * (4 * Xv ^ 2) := by
          have := Multiset.sum_map_le_sum_map (fun c => xval c ^ 2) (fun _ => 4 * Xv ^ 2) hterm
          simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using this
        have hsub : Chalf_hi ≤ Good := by
          dsimp [Chalf_hi, Chalf, Good]
          rw [Multiset.filter_filter, Multiset.le_iff_count]
          intro c
          rw [Multiset.count_filter, Multiset.count_filter]
          split_ifs with h1 h2
          · exact le_rfl
          · by_cases hcroot : c ∈ criticalCopies P
            · exact absurd ⟨h1.1, hChalf_lt c (Multiset.mem_filter.mpr ⟨hcroot, h1.2⟩)⟩ h2
            · rw [Multiset.count_eq_zero.mpr hcroot]
          · exact Nat.zero_le _
          · exact le_rfl
        have hcardR : (Chalf_hi.card : ℝ) ≤ (Good.card : ℝ) :=
          Nat.cast_le.mpr (Multiset.card_le_card hsub)
        have h4X2 : 0 ≤ 4 * Xv ^ 2 := by positivity
        nlinarith only [h1, hcardR, h4X2]
      have hsum_add :
          (Chalf.map (fun c => xval c ^ 2)).sum =
            (Chalf_hi.map (fun c => xval c ^ 2)).sum + (Chalf_lo.map (fun c => xval c ^ 2)).sum := by
        conv_lhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
      have htotal : (Chalf.map (fun c => xval c ^ 2)).sum ≤
          (n : ℝ) * (1 / 16 + 4 * Xv ^ 2 * f) := by
        have hnf : (n : ℝ) * (4 * Xv ^ 2 * f) = (Good.card : ℝ) * (4 * Xv ^ 2) := by
          dsimp only [f]
          field_simp [ne_of_gt hnR_pos]
        linarith only [hsum_add, hhi_sum, hlo_sum, hnf]
      have hmul := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 1 / (d : ℝ))
      have hre : 1 / (d : ℝ) * ((n : ℝ) * (1 / 16 + 4 * Xv ^ 2 * f)) =
          (n : ℝ) / (d : ℝ) * (1 / 16 + 4 * Xv ^ 2 * f) := by ring
      linarith only [hmul, hre]
    have hf_gt : 1 / (25 * Xv ^ 2) < f := by
      have hf_nonneg : 0 ≤ f := by dsimp [f]; positivity
      have hnd_lt1 : (n : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hn_lt_d
      have hpos_rhs : 0 < 1 / 16 + 4 * Xv ^ 2 * f := by positivity
      have h1 : 6 / 25 < 1 / 16 + 4 * Xv ^ 2 * f := by
        nlinarith only [hMhalf, hMhalf_bound, hnd_lt1, hpos_rhs]
      rw [div_lt_iff₀ (by positivity)]
      linarith only [h1]
    -- Log bound: f * log(1 / (4 * xmin)) ≤ log K
    have hlog_sum :
        ((criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖))).sum ≤ (n : ℝ) * Real.log K := by
      have hpos_list : ∀ r ∈ (criticalCopies P).map (fun c : ℂ => R / ‖c‖), 0 < r := by
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
        exact div_pos hR_pos (hcrit_pos c hc)
      have hlog_prod :
          ((criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖))).sum =
            Real.log (((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod) := by
        have hcomp : (criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖)) =
            ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).map Real.log := by
          rw [Multiset.map_map]
          rfl
        rw [hcomp]
        exact multiset_log_prod hpos_list
      rw [hlog_prod]
      have hprod_pos : 0 < ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod :=
        Multiset.prod_pos hpos_list
      have hpow_eq : (R * G) ^ n = ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod := by
        rw [hRG_eq_rpow, one_div]
        exact Real.rpow_inv_natCast_pow (le_of_lt hprod_pos) (by omega)
      rw [← hpow_eq, Real.log_pow]
      have hlog_le : Real.log (R * G) ≤ Real.log K :=
        Real.log_le_log (by linarith only [hRG_ge1]) hRG_le_K
      nlinarith only [hlog_le, hnR_pos]
    have hlog_good :
        (Good.card : ℝ) * Real.log (1 / (4 * xmin)) ≤
          ((criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖))).sum := by
      have hsplit := (Multiset.filter_add_not (fun c : ℂ => 1 / 4 < xval c ∧ xval c < 2 * Xv) (criticalCopies P)).symm
      conv_rhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
      have hrest_nonneg :
          0 ≤ (((criticalCopies P).filter (fun c => ¬ (1 / 4 < xval c ∧ xval c < 2 * Xv))).map
            (fun c : ℂ => Real.log (R / ‖c‖))).sum := by
        apply Multiset.sum_nonneg
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
        have hc_root := (Multiset.mem_filter.mp hc).1
        exact Real.log_nonneg ((one_le_div (hcrit_pos c hc_root)).mpr (hcrit_leR c hc_root))
      have hgood_ge :
          (Good.card : ℝ) * Real.log (1 / (4 * xmin)) ≤
            (Good.map (fun c : ℂ => Real.log (R / ‖c‖))).sum := by
        have hterm : ∀ c ∈ Good, Real.log (1 / (4 * xmin)) ≤ Real.log (R / ‖c‖) := by
          intro c hc
          have hc_root := (Multiset.mem_filter.mp hc).1
          have hxc_gt : 1 / 4 < xval c := (Multiset.mem_filter.mp hc).2.1
          have hratio : R / ‖c‖ = xval c / xmin := by
            dsimp only [xval, xmin]
            field_simp [ne_of_gt hd_pos, ne_of_gt hv, ne_of_gt (hcrit_pos c hc_root), ne_of_gt hR_pos]
          rw [hratio]
          apply Real.log_le_log (by positivity)
          rw [div_le_div_iff₀ (by positivity) hxmin_pos]
          nlinarith only [hxc_gt, hxmin_pos]
        have h1 := Multiset.sum_map_le_sum_map (fun _ => Real.log (1 / (4 * xmin)))
          (fun c => Real.log (R / ‖c‖)) hterm
        simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using h1
      linarith only [hgood_ge, hrest_nonneg]
    have hf_log : f * Real.log (1 / (4 * xmin)) ≤ Real.log K := by
      have h1 : (Good.card : ℝ) * Real.log (1 / (4 * xmin)) ≤ (n : ℝ) * Real.log K :=
        le_trans hlog_good hlog_sum
      dsimp only [f]
      rw [div_mul_eq_mul_div, div_le_iff₀ hnR_pos]
      linarith only [h1]
    have hlog_pos : 0 < Real.log (1 / (4 * xmin)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hxmin_ge]))
    have hlog_bound : Real.log (1 / (4 * xmin)) ≤ Real.log (K ^ (25 * Xv ^ 2)) := by
      rw [Real.log_rpow (by linarith only [hK_ge1] : 0 < K)]
      have h1 : (1 / (25 * Xv ^ 2)) * Real.log (1 / (4 * xmin)) ≤ f * Real.log (1 / (4 * xmin)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hf_gt) (le_of_lt hlog_pos)
      have h2 : (1 / (25 * Xv ^ 2)) * Real.log (1 / (4 * xmin)) ≤ Real.log K := le_trans h1 hf_log
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 25 * Xv ^ 2)
      have hne : 25 * Xv ^ 2 ≠ 0 := by positivity
      have h4 : 25 * Xv ^ 2 * (1 / (25 * Xv ^ 2) * Real.log (1 / (4 * xmin))) =
          Real.log (1 / (4 * xmin)) := by
        field_simp [hne]
      linarith only [h3, h4]
    have hexp_le : 1 / (4 * xmin) ≤ K ^ (25 * Xv ^ 2) := by
      have hKpow_pos : 0 < K ^ (25 * Xv ^ 2) := Real.rpow_pos_of_pos (by linarith only [hK_ge1]) _
      rwa [Real.log_le_log_iff (by positivity) hKpow_pos] at hlog_bound
    have hlower : 1 / (4 * K ^ (25 * Xv ^ 2)) ≤ xmin := by
      have hKpow_pos : 0 < K ^ (25 * Xv ^ 2) := Real.rpow_pos_of_pos (by linarith only [hK_ge1]) _
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : 0 < 4 * xmin)).mp hexp_le
      nlinarith only [h1]
    exact ⟨hlower, hupper⟩

end DualSmale.Proofs
end
end


section

namespace DualSmale.Proofs

theorem radius_factor_le {d : ℕ} (hd : 3600 ≤ d)
    {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    4 * (4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (25 * X ^ 2) ≤ 5 * (10 : ℝ) ^ 15 := by
  let n : ℝ := ((d - 1 : ℕ) : ℝ)
  have hn : (3599 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast (show 3599 ≤ d - 1 by omega)
  have hn0 : 0 < n := by linarith
  let K : ℝ := 4 * (2 * X) ^ (1 / n)
  let B : ℝ := 4 * (2 : ℝ) ^ (1 / n)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKB : K ≤ B := by
    dsimp [K, B]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (by norm_num)
  have hB : 1 ≤ B := by
    dsimp [B]
    have ht : 1 ≤ (2 : ℝ) ^ (1 / n) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hexp : 25 * X ^ 2 ≤ (25 : ℝ) := by
    nlinarith only [mul_nonneg hX0 (sub_nonneg.mpr hX1), hX1]
  have hpow : K ^ (25 * X ^ 2) ≤ B ^ (25 : ℝ) :=
    (Real.rpow_le_rpow hK hKB (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hB hexp)
  have hbnd : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 101 / 100 := by
    have hp : (2 : ℝ) ≤ ((101 : ℝ) / 100) ^ (100 : ℕ) := by norm_num
    have ht := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hp
      (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 101 / 100),
      show (↑(100 : ℕ) : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one] at ht
    exact ht
  have hnexp : (1 / n) * 25 ≤ 1 / 100 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0]
    linarith
  have hBpow : B ^ (25 : ℝ) ≤ (4 : ℝ) ^ (25 : ℕ) * (101 / 100) := by
    dsimp [B]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hnexp).trans hbnd) (by positivity)
  calc
    4 * K ^ (25 * X ^ 2) ≤ 4 * ((4 : ℝ) ^ (25 : ℕ) * (101 / 100)) :=
      mul_le_mul_of_nonneg_left (hpow.trans hBpow) (by norm_num)
    _ ≤ 5 * (10 : ℝ) ^ 15 := by norm_num

end DualSmale.Proofs
end


section

open scoped BigOperators

namespace DualSmale.Proofs

theorem sqrt_counting_of_scaled_log_tail {d : ℕ} (hd : 3600 ≤ d)
    (c : Fin (d - 1) → ℂ) (hmin : ∀ j, 1 / 4 ≤ ‖c j‖)
    (htail : ∀ r : ℝ, 0 < r →
      (∑ j, logPos (2 * r / ‖c j‖)) ≤
        Real.log (5 * (10 : ℝ) ^ 15 / (2 * r)) + 4 * Real.sqrt ((d : ℝ) * r))
    (r : ℝ) (hr : 0 < r) :
    ((Finset.univ.filter (fun j => ‖c j‖ ≤ r)).card : ℝ) ≤
      14 * Real.sqrt ((d : ℝ) * r) := by
  classical
  let s : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => ‖c j‖ ≤ r)
  change (s.card : ℝ) ≤ _
  by_cases hrmin : 1 / 4 ≤ r
  · have hterm (j : Fin (d - 1)) (hj : j ∈ s) : Real.log 2 ≤ logPos (2 * r / ‖c j‖) := by
      have hpos : 0 < ‖c j‖ := lt_of_lt_of_le (by norm_num) (hmin j)
      have hle : ‖c j‖ ≤ r := (Finset.mem_filter.mp hj).2
      have harg : 2 ≤ 2 * r / ‖c j‖ := (le_div_iff₀ hpos).mpr (by linarith)
      exact (Real.log_le_log (by norm_num) harg).trans (le_max_right _ _)
    have hcount : (s.card : ℝ) * Real.log 2 ≤ ∑ j, logPos (2 * r / ‖c j‖) := by
      calc
        _ = ∑ _j ∈ s, Real.log 2 := by simp
        _ ≤ ∑ j ∈ s, logPos (2 * r / ‖c j‖) := Finset.sum_le_sum hterm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => le_max_left _ _)
    have hlog : Real.log (5 * (10 : ℝ) ^ 15 / (2 * r)) ≤ 60 * Real.log 2 := by
      have harg : 5 * (10 : ℝ) ^ 15 / (2 * r) ≤ (2 : ℝ) ^ 60 := by
        apply (div_le_iff₀ (by positivity)).mpr
        norm_num
        linarith
      simpa [Real.log_pow] using Real.log_le_log (by positivity) harg
    have hlog_lo : 1 / 2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1; norm_num
    have hdR : (3600 : ℝ) ≤ d := by exact_mod_cast hd
    have hprod : (900 : ℝ) ≤ (d : ℝ) * r := by
      have h := mul_le_mul hdR hrmin (by norm_num) (by positivity : (0 : ℝ) ≤ d)
      norm_num at h
      exact h
    have hsqrt : 30 ≤ Real.sqrt ((d : ℝ) * r) := by
      convert Real.sqrt_le_sqrt hprod using 1
      norm_num
    have h := hcount.trans ((htail r hr).trans (add_le_add_left hlog _))
    by_contra hbad
    have hbig : 14 * Real.sqrt ((d : ℝ) * r) < s.card := lt_of_not_ge hbad
    have hp := mul_lt_mul_of_pos_right hbig (by linarith : 0 < Real.log 2)
    have hbound := mul_le_mul_of_nonneg_left hlog_lo (show
        0 ≤ 14 * Real.sqrt ((d : ℝ) * r) - 60 by linarith)
    nlinarith only [h, hp, hbound, hsqrt]
  · have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j hj =>
      hrmin ((hmin j).trans (Finset.mem_filter.mp hj).2))
    rw [hs, Finset.card_empty]
    positivity

end DualSmale.Proofs
end


section

open Polynomial
open scoped BigOperators

namespace DualSmale.Proofs

theorem normalized_copy_bounds {d : ℕ} (hd : 3600 ≤ d) (c : Fin (d - 1) → ℂ)
    (hc : ∀ j, c j ≠ 0) (hmin : ∀ j, 1 / 4 ≤ ‖c j‖)
    (hweak : ∀ j, ‖normalizedEval d c (c j)‖ ≤ ‖c j‖ / (d : ℝ))
    {v c₁ : ℂ} (hv : ‖v‖ = 1)
    (hv_eval : (criticalPolynomial c).eval c₁ = v)
    (hc₁ : (criticalPolynomial c).derivative.eval c₁ = 0)
    (hmass : 6 / 25 < layerMassM (criticalPolynomial c) v c₁ (1 / 2)) :
    ((∃ j, (d : ℝ) ≤ ‖c j‖) ∧ (∀ j, ‖c j‖ ≤ 5 * (10 : ℝ) ^ 15 * (d : ℝ))) ∧
    (∀ r : ℝ, 0 < r → ((Finset.univ.filter (fun j => ‖c j‖ ≤ r)).card : ℝ) ≤
      14 * Real.sqrt ((d : ℝ) * r)) := by
  classical
  let P := criticalPolynomial c
  have hd2 : 2 ≤ d := by omega
  have hP := normalized_criticalPolynomial hd2 c hc
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hv_pos : 0 < ‖v‖ := hv.symm ▸ zero_lt_one
  have ha : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  have hrat (j : Fin (d - 1)) : secantRatio P 0 (c j) ≤ 1 / (d : ℝ) := by
    unfold secantRatio
    rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div, eval_criticalPolynomial hd2]
    calc
      _ ≤ (‖c j‖ / (d : ℝ)) / ‖c j‖ :=
        div_le_div_of_nonneg_right (hweak j) (norm_nonneg _)
      _ = _ := by field_simp [hdR.ne', norm_ne_zero_iff.mpr (hc j)]
  obtain ⟨_, _, _, ⟨cD, hcD, hPD⟩, hDmax⟩ := dualSmaleD_attained d hd2 P hP.1 0 ha
  obtain ⟨jD, rfl⟩ := (crit_iff_index c hc cD).mp hcD
  let X : ℝ := (d : ℝ) * dualSmaleD0 P
  have hX_le : X ≤ 1 := by
    dsimp [X, dualSmaleD0]
    rw [hPD, mul_comm (d : ℝ)]
    exact (le_div_iff₀ hdR).mp (hrat jD)
  obtain ⟨⟨cR, hcR, hRe⟩, hR_ge, hRpos⟩ := maxCritRadius_attained hd2 hP
  let R := maxCritRadius P
  have hc₁_R : ‖c₁‖ ≤ R := hR_ge c₁ hc₁
  obtain ⟨j₁, hj₁⟩ := (crit_iff_index c hc c₁).mp hc₁
  have hFirst : ‖v‖ ≤ dualSmaleD0 P * R := by
    have hsec := hDmax c₁ hc₁
    unfold secantRatio at hsec
    rw [hP.2.1, hP.2.2, hv_eval, sub_zero, sub_zero, mul_one, norm_div] at hsec
    have hc₁_pos : 0 < ‖c₁‖ := by rw [← hj₁]; exact norm_pos_iff.mpr (hc j₁)
    exact ((div_le_iff₀ hc₁_pos).mp hsec).trans
      (mul_le_mul_of_nonneg_left hc₁_R (le_trans (by positivity : 0 ≤ ‖v‖ / ‖c₁‖) hsec))
  have hX_pos : 0 < X := mul_pos hdR (pos_of_mul_pos_left (hv_pos.trans_le hFirst) hRpos.le)
  have hCheb := prop_3_1_chebyshev_first_display d hd2 P hP
  obtain ⟨hlower, hupper⟩ :=
    prop_3_1_scale_ratio_of_chebyshev_and_Mhalf d hd2 P hP v c₁ hv_pos hmass hCheb hFirst
  change 1 / (4 * (4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (25 * X ^ 2)) ≤
    (d : ℝ) * ‖v‖ / R at hlower
  change (d : ℝ) * ‖v‖ / R ≤ X at hupper
  have hRd : (d : ℝ) ≤ R := by
    rw [hv, mul_one] at hupper
    exact (div_le_one₀ hRpos).mp (hupper.trans hX_le)
  have hRmax : R ≤ 5 * (10 : ℝ) ^ 15 * (d : ℝ) := by
    rw [hv, mul_one] at hlower
    have hden : 0 < 4 * (4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (25 * X ^ 2) := by
      positivity
    have hle := (div_le_div_iff₀ hden hRpos).mp hlower
    rw [one_mul, mul_comm (d : ℝ)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (radius_factor_le hd hX_pos.le hX_le) hdR.le)
  constructor
  · obtain ⟨jR, hjR⟩ := (crit_iff_index c hc cR).mp hcR
    exact ⟨⟨jR, by rwa [hjR, ← hRe]⟩, fun j =>
      (hR_ge _ ((crit_iff_index c hc (c j)).mpr ⟨j, rfl⟩)).trans hRmax⟩
  · apply sqrt_counting_of_scaled_log_tail hd c hmin
    intro r hr
    let s := 2 * r / R
    have hs : 0 < s := by positivity
    have htail := (prop_3_2_radial_tail d hd2 P hP s hs).1.trans
      (prop_3_2_radial_tail d hd2 P hP s hs).2
    change ((criticalCopies P).map (fun z => logPos (s / (‖z‖ / R)))).sum ≤
      Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s) at htail
    have hsum :
        ((criticalCopies P).map (fun z => logPos (s / (‖z‖ / R)))).sum =
          ∑ j, logPos (2 * r / ‖c j‖) := by
      rw [criticalCopies_criticalPolynomial c hc, Multiset.map_map]
      change (∑ j, logPos (s / (‖c j‖ / R))) = _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      dsimp [s]
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hRpos.ne']
    rw [hsum] at htail
    refine htail.trans (add_le_add ?_ ?_)
    · have harg : X / ((d : ℝ) * s) ≤ 5 * (10 : ℝ) ^ 15 / (2 * r) := by
        have h₁ := mul_le_mul hX_le hRmax hRpos.le (zero_le_one : (0 : ℝ) ≤ 1)
        rw [one_mul] at h₁
        calc
          X / ((d : ℝ) * s) = (X * R / (d : ℝ)) / (2 * r) := by
            dsimp [s]
            field_simp
          _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hdR).mpr h₁) (by positivity)
      exact Real.log_le_log (by positivity) harg
    · have harg : 8 * s ≤ 16 * (r / (d : ℝ)) := by
        have hle := div_le_div_of_nonneg_left hr.le hdR hRd
        calc
          8 * s = 16 * (r / R) := by dsimp [s]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hle (by norm_num)
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) hdR.le).trans ?_
      have hsqrt : (d : ℝ) * Real.sqrt (r / (d : ℝ)) = Real.sqrt ((d : ℝ) * r) := by
        calc
          _ = Real.sqrt ((d : ℝ) ^ 2) * Real.sqrt (r / (d : ℝ)) := by rw [Real.sqrt_sq hdR.le]
          _ = Real.sqrt ((d : ℝ) ^ 2 * (r / (d : ℝ))) := by rw [Real.sqrt_mul (sq_nonneg (d : ℝ))]
          _ = _ := by congr 1; field_simp
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
      nlinarith only [hsqrt]


end DualSmale.Proofs
end


section

open Filter Set
open scoped Topology BigOperators

namespace DualSmale.Proofs

set_option maxHeartbeats 1000000 in
theorem exists_rescaled_first_inverse {d : ℕ} (hd : 3600 ≤ d) (ζ : Fin (d - 1) → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) (hne : ∃ i j, ζ i ≠ ζ j)
    (hbad : ¬ ∃ k : Fin (d - 1),
      1 ≤ ‖criticalQuotient (fun j => ζ k / ζ j)‖ ∧
      ((∃ i j, ζ i ≠ ζ j) → 1 < ‖criticalQuotient (fun j => ζ k / ζ j)‖)) :
    ∃ (ρ : ℝ) (c : Fin (d - 1) → ℂ) (A : ℂ),
      0 < ρ ∧ (∀ j, c j = ζ j / (ρ : ℂ)) ∧
      (∀ j, c j ≠ 0) ∧ (∃ i j, c i ≠ c j) ∧ ‖A‖ = 1 ∧
      (∀ j, ‖normalizedEval d c (c j)‖ ≤ ‖c j‖ / (d : ℝ)) ∧
      ∃ (f_c : ℂ → ℂ) (j₁ : Fin (d - 1)),
        IsFirstInverseBranch (criticalPolynomial c) f_c 1 ∧
        IsFirstSingularTarget (criticalPolynomial c) f_c 1 A (c j₁) := by
  have hd2 : 2 ≤ d := by omega
  have hP := normalized_criticalPolynomial hd2 ζ hζ
  obtain ⟨f, ρ, v, z₁, hinv, hsing⟩ :=
    exists_first_inverse_branch_and_singular_target d hd2 (criticalPolynomial ζ) hP
  have hρ := hinv.1
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hcancel (z : ℂ) : (ρ : ℂ) * (z / (ρ : ℂ)) = z := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hρc]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨j₁, hj₁⟩ := (crit_iff_index ζ hζ z₁).mp hsing.2.1
  let c : Fin (d - 1) → ℂ := fun j => ζ j / (ρ : ℂ)
  let A : ℂ := v / (ρ : ℂ)
  let f_c : ℂ → ℂ := fun w => f ((ρ : ℂ) * w) / (ρ : ℂ)
  have hc : ∀ j, c j ≠ 0 := fun j => div_ne_zero (hζ j) hρc
  have hcne : ∃ i j, c i ≠ c j := by
    obtain ⟨i, j, hij⟩ := hne
    exact ⟨i, j, fun heq => hij ((div_left_inj₀ hρc).mp heq)⟩
  have hA : ‖A‖ = 1 := by
    simp [A, hsing.1, Complex.norm_real, Real.norm_of_nonneg hρ.le, hρ.ne']
  have hscale (z : ℂ) :
      normalizedEval d c z = normalizedEval d ζ ((ρ : ℂ) * z) / (ρ : ℂ) := by
    simpa [c, mul_div_cancel_left₀ _ hρc] using
      normalizedEval_div_scale ζ hρc ((ρ : ℂ) * z)
  have hweakζ (j : Fin (d - 1)) : ‖criticalQuotient (fun k => ζ j / ζ k)‖ ≤ 1 := by
    by_contra hj
    have hlt := lt_of_not_ge hj
    exact hbad ⟨j, hlt.le, fun _ => hlt⟩
  have hweak (j : Fin (d - 1)) : ‖normalizedEval d c (c j)‖ ≤ ‖c j‖ / (d : ℝ) := by
    have hj : ‖criticalQuotient (fun k => c j / c k)‖ ≤ 1 := by
      have hratio (k : Fin (d - 1)) : c j / c k = ζ j / ζ k := by
        dsimp [c]
        rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hρc]
      simpa only [hratio] using hweakζ j
    rw [normalizedEval, norm_mul, norm_div, Complex.norm_natCast]
    exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hd0) hj
  have hmaps : MapsTo (fun w : ℂ => (ρ : ℂ) * w) (Metric.ball 0 1) (Metric.ball 0 ρ) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hw
  have hf0 : f_c 0 = 0 := by simp [f_c, hinv.2.2.1]
  have hfd : DifferentiableOn ℂ f_c (Metric.ball 0 1) := by
    have hmul : Differentiable ℂ (fun w : ℂ => (ρ : ℂ) * w) := by fun_prop
    exact (hinv.2.1.comp hmul.differentiableOn hmaps).div_const _
  have hPinv (w : ℂ) (hw : w ∈ Metric.ball 0 1) : normalizedEval d c (f_c w) = w := by
    calc
      normalizedEval d c (f_c w) = normalizedEval d ζ ((ρ : ℂ) * f_c w) / (ρ : ℂ) :=
        hscale (f_c w)
      _ = (criticalPolynomial ζ).eval (f ((ρ : ℂ) * w)) / (ρ : ℂ) :=
        congrArg (fun z : ℂ => z / (ρ : ℂ)) ((congrArg (normalizedEval d ζ)
          (hcancel (f ((ρ : ℂ) * w)))).trans (eval_criticalPolynomial hd2 ζ _).symm)
      _ = w := by
        rw [hinv.2.2.2.1 _ (hmaps hw), mul_div_cancel_left₀ _ hρc]
  have hF : Tendsto (fun t : ℝ => f_c ((t : ℂ) * A)) (𝓝[<] 1) (𝓝 (c j₁)) := by
    have hpath : (fun t : ℝ => f_c ((t : ℂ) * A)) =
        (fun t : ℝ => f ((t : ℂ) * v) / (ρ : ℂ)) := by
      funext t
      change f ((ρ : ℂ) * ((t : ℂ) * (v / (ρ : ℂ)))) / (ρ : ℂ) = _
      rw [← mul_div_assoc (t : ℂ), hcancel]
    have hdiv : Continuous (fun z : ℂ => z / (ρ : ℂ)) := continuous_id.div_const _
    rw [hpath, show c j₁ = z₁ / (ρ : ℂ) from congrArg (fun z : ℂ => z / (ρ : ℂ)) hj₁]
    exact hdiv.continuousAt.tendsto.comp hsing.2.2.2
  have hPa : normalizedEval d c (c j₁) = A := by
    calc
      _ = normalizedEval d ζ ((ρ : ℂ) * c j₁) / (ρ : ℂ) := hscale _
      _ = (criticalPolynomial ζ).eval z₁ / (ρ : ℂ) :=
        congrArg (fun z : ℂ => z / (ρ : ℂ)) ((congrArg (normalizedEval d ζ)
          ((hcancel (ζ j₁)).trans hj₁)).trans (eval_criticalPolynomial hd2 ζ _).symm)
      _ = A := congrArg (fun z : ℂ => z / (ρ : ℂ)) hsing.2.2.1
  let Q := criticalPolynomial c
  have hQc : Q.derivative.eval (c j₁) = 0 := (crit_iff_index c hc (c j₁)).mpr ⟨j₁, rfl⟩
  have hQa : Q.eval (c j₁) = A := (eval_criticalPolynomial hd2 c _).trans hPa
  have hQsing : IsFirstSingularTarget Q f_c 1 A (c j₁) := ⟨hA, hQc, hQa, hF⟩
  have hQinv : IsFirstInverseBranch Q f_c 1 :=
    firstInverseBranch_of_singularTarget zero_lt_one hfd hf0
      (fun w hw => (eval_criticalPolynomial hd2 c _).trans (hPinv w hw)) hQsing
  exact ⟨ρ, c, A, hρ, fun _ => rfl, hc, hcne, hA, hweak, f_c, j₁, hQinv, hQsing⟩

end DualSmale.Proofs
end


section

open Filter Set
open scoped Topology BigOperators

namespace DualSmale.Proofs

set_option maxHeartbeats 1000000 in
theorem rescaled_critical_bounds {d : ℕ} (hd : 3600 ≤ d) (ζ : Fin (d - 1) → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) (hne : ∃ i j, ζ i ≠ ζ j)
    (hbad : ¬ ∃ k : Fin (d - 1),
      1 ≤ ‖criticalQuotient (fun j => ζ k / ζ j)‖ ∧
      ((∃ i j, ζ i ≠ ζ j) → 1 < ‖criticalQuotient (fun j => ζ k / ζ j)‖)) :
    ∃ (ρ : ℝ) (c : Fin (d - 1) → ℂ) (A : ℂ),
      0 < ρ ∧ (∀ j, c j = ζ j / (ρ : ℂ)) ∧
      (∀ j, c j ≠ 0) ∧ (∃ i j, c i ≠ c j) ∧ ‖A‖ = 1 ∧
      (∀ j, ‖normalizedEval d c (c j)‖ ≤ ‖c j‖ / (d : ℝ)) ∧
      (∃ (f_c : ℂ → ℂ) (j₁ : Fin (d - 1)),
        InjOn f_c (Metric.ball 0 1) ∧ f_c 0 = 0 ∧
        (∀ w ∈ Metric.ball 0 1, normalizedEval d c (f_c w) = w) ∧
        Tendsto (fun t : ℝ => f_c ((t : ℂ) * A)) (𝓝[<] 1) (𝓝 (c j₁)) ∧
        normalizedEval d c (c j₁) = A) ∧
      ((∃ j, (d : ℝ) ≤ ‖c j‖) ∧
        (∀ j, ‖c j‖ ≤ 5 * (10 : ℝ) ^ 15 * (d : ℝ))) ∧
      (∀ r : ℝ, 0 < r → ((Finset.univ.filter (fun j => ‖c j‖ ≤ r)).card : ℝ) ≤
        14 * Real.sqrt ((d : ℝ) * r)) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨ρ, c, A, hρ, hc_scale, hc, hcne, hA, hweak, f_c, j₁, hQinv, hQsing⟩ :=
    exists_rescaled_first_inverse hd ζ hζ hne hbad
  let Q := criticalPolynomial c
  have hQ := normalized_criticalPolynomial hd2 c hc
  have hQa : Q.eval (c j₁) = A := hQsing.2.2.1
  have hQc : Q.derivative.eval (c j₁) = 0 := hQsing.2.1
  have hPa : normalizedEval d c (c j₁) = A := (eval_criticalPolynomial hd2 c _).symm.trans hQa
  have hPinv (w : ℂ) (hw : w ∈ Metric.ball 0 1) : normalizedEval d c (f_c w) = w :=
    (eval_criticalPolynomial hd2 c _).symm.trans (hQinv.2.2.2.1 w hw)
  have hfinj : InjOn f_c (Metric.ball 0 1) := by
    intro w hw w' hw' heq
    rw [← hQinv.2.2.2.1 w hw, ← hQinv.2.2.2.1 w' hw', heq]
  have hm := layerMass_lt hd2 hQ hQinv hQsing
    (h := 1 / 2) (by norm_num) (by norm_num)
  have hmass : 6 / 25 < layerMassM Q A (c j₁) (1 / 2) := by norm_num at hm ⊢; exact hm
  have hmin (j : Fin (d - 1)) : 1 / 4 ≤ ‖c j‖ :=
    first_inverse_crit_ge_quarter hQ hQinv ((crit_iff_index c hc (c j)).mpr ⟨j, rfl⟩)
  obtain ⟨hradius, hcount⟩ := normalized_copy_bounds hd c hc hmin hweak hA hQa hQc hmass
  exact ⟨ρ, c, A, hρ, hc_scale, hc, hcne, hA, hweak, ⟨f_c, j₁, hfinj, hQinv.2.2.1, hPinv, hQsing.2.2.2, hPa⟩,
    hradius, hcount⟩

end DualSmale.Proofs
end
