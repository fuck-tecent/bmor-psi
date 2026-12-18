import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner001
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner002
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

section

namespace Singmaster

open Set Polynomial Matrix

theorem exists_iteratedDeriv_eq_zero : ∀ (n : ℕ) {f : ℝ → ℝ} {U : Set ℝ} (x : Fin (n + 1) → ℝ),
    IsOpen U → ContDiffOn ℝ n f U → StrictMono x → Icc (x 0) (x (Fin.last n)) ⊆ U →
    (∀ i, f (x i) = 0) → ∃ ξ ∈ Icc (x 0) (x (Fin.last n)), iteratedDeriv n f ξ = 0
  | 0, f, U, x, _, _, _, _, hz => ⟨x 0, ⟨le_rfl, le_rfl⟩, by simpa using hz 0⟩
  | n + 1, f, U, x, hU, hf, hx, hsub, hz => by
    have key : ∀ i : Fin (n + 1), ∃ c ∈ Ioo (x i.castSucc) (x i.succ), deriv f c = 0 := by
      intro i
      refine exists_deriv_eq_zero (hx Fin.castSucc_lt_succ) (hf.continuousOn.mono ?_)
        (by rw [hz, hz])
      exact (Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))).trans
        hsub
    choose ξ hξ hξ0 using key
    have hξmono : StrictMono ξ := by
      intro i j hij
      calc ξ i < x i.succ := (hξ i).2
        _ ≤ x j.castSucc := hx.monotone (by
            rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.1 hij)
        _ < ξ j := (hξ j).1
    have hsub' : Icc (ξ 0) (ξ (Fin.last n)) ⊆ Icc (x 0) (x (Fin.last (n + 1))) := by
      apply Icc_subset_Icc
      · simpa using (hξ 0).1.le
      · simpa using (hξ (Fin.last n)).2.le
    have hf' : ContDiffOn ℝ n (deriv f) U := hf.deriv_of_isOpen hU (by norm_cast)
    obtain ⟨c, hc, hc0⟩ := exists_iteratedDeriv_eq_zero n ξ hU hf' hξmono (hsub'.trans hsub) hξ0
    exact ⟨c, hsub' hc, by rw [iteratedDeriv_succ']; exact hc0⟩

theorem iteratedDeriv_eval (p : ℝ[X]) (j : ℕ) :
    iteratedDeriv j (fun x => p.eval x) = fun x => (derivative^[j] p).eval x := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', show deriv (fun x => p.eval x) = fun x => p.derivative.eval x from
      funext fun x => p.deriv, ih, Function.iterate_succ_apply]

theorem iterate_derivative_sum_fin (k : ℕ) (c : Fin (k + 1) → ℝ) (x : ℝ) :
    (derivative^[k] (∑ r : Fin (k + 1), C (c r) * X ^ (r : ℕ))).eval x =
      k.factorial * c (Fin.last k) := by
  rw [iterate_derivative_sum, eval_finsetSum, Fin.sum_univ_castSucc, Finset.sum_eq_zero]
  · rw [zero_add, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul]
    simp only [Fin.val_last, Nat.descFactorial_self, Nat.sub_self, pow_zero, eval_mul, eval_C,
      eval_smul, eval_one, smul_eq_mul, mul_one]
    ring
  · intro r _
    simp [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
      Nat.descFactorial_eq_zero_iff_lt.2 r.isLt]

theorem sum_card_Ioi_fin (k : ℕ) :
    ∑ i : Fin (k + 1), (Finset.Ioi i).card = k * (k + 1) / 2 := by
  have h1 : ∑ i : Fin (k + 1), (Finset.Ioi i).card = ∑ i ∈ Finset.range (k + 1), (k - i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => k - i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.card_Ioi]
    omega
  have h2 := Finset.sum_range_reflect (fun i => i) (k + 1)
  have h3 := Finset.sum_range_id_mul_two (k + 1)
  simp only [Nat.add_sub_cancel] at h2 h3
  rw [h1, h2, Nat.mul_comm k]
  omega

open scoped Classical in

theorem card_integer_values_le {k : ℕ} {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hU : IsOpen U)
    (haU : Icc a b ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hpos : ∀ y ∈ Icc a b, 0 < |iteratedDeriv k f y|)
    (hsmall : ∀ y ∈ Icc a b,
      |iteratedDeriv k f y| / k.factorial * (b - a) ^ (k * (k + 1) / 2) < 1) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ z : ℤ, f m = z).card ≤ k := by
  set S := (Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ z : ℤ, f m = z
  by_contra hcon
  push Not at hcon

  set m : Fin (k + 1) → ℤ := fun i => S.orderEmbOfFin rfl (Fin.castLE hcon i) with hm_def
  have hm_mono : StrictMono m := fun i j hij =>
    (S.orderEmbOfFin rfl).strictMono ((Fin.castLE_lt_castLE_iff hcon).2 hij)
  have hmS : ∀ i, m i ∈ S := fun i => S.orderEmbOfFin_mem rfl _
  have hmab : ∀ i, (m i : ℝ) ∈ Icc a b := by
    intro i
    have h := (Finset.mem_filter.1 (hmS i)).1
    rw [Finset.mem_Icc] at h
    exact ⟨Int.ceil_le.1 h.1, Int.le_floor.1 h.2⟩
  have hz : ∀ i, ∃ z : ℤ, f (m i) = z := fun i => (Finset.mem_filter.1 (hmS i)).2
  choose z hz using hz
  set v : Fin (k + 1) → ℝ := fun i => (m i : ℝ) with hv_def
  have hv_mono : StrictMono v := fun i j hij => Int.cast_lt.2 (hm_mono hij)

  set V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := vandermonde v with hV_def
  set Vz : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := vandermonde m with hVz_def
  have hVmap : V = Vz.map (Int.castRingHom ℝ) := by
    ext i j
    simp [hV_def, hVz_def, vandermonde_apply, hv_def]
  set y : Fin (k + 1) → ℝ := fun i => (z i : ℝ) with hy_def
  have hdet_pos : 0 < V.det := by
    rw [hV_def, det_vandermonde]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      sub_pos.2 (hv_mono (Finset.mem_Ioi.1 hj))
  set c : Fin (k + 1) → ℝ := (V.det)⁻¹ • (V.adjugate *ᵥ y) with hc_def
  have hVc : V *ᵥ c = y := by
    rw [hc_def, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      inv_mul_cancel₀ hdet_pos.ne', one_smul]
  have hdc : V.det * c (Fin.last k) = (V.adjugate *ᵥ y) (Fin.last k) := by
    rw [hc_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]

  obtain ⟨w, hw⟩ : ∃ w : ℤ, V.det * c (Fin.last k) = w := by
    refine ⟨(Vz.adjugate *ᵥ z) (Fin.last k), ?_⟩
    have hadj : (Vz.map (Int.castRingHom ℝ)).adjugate = Vz.adjugate.map (Int.castRingHom ℝ) := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_adjugate (Int.castRingHom ℝ) Vz).symm
    rw [hdc, hVmap, hadj]
    simp [mulVec, dotProduct, hy_def]

  set P : ℝ[X] := ∑ r : Fin (k + 1), C (c r) * X ^ (r : ℕ) with hP_def
  have hPv : ∀ i, P.eval (v i) = f (v i) := by
    intro i
    have h := congrFun hVc i
    simp only [mulVec, dotProduct, hV_def, vandermonde_apply, hy_def] at h
    rw [hP_def, eval_finsetSum, hz i]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hPdiff : ContDiff ℝ k fun x => P.eval x := by
    have := Polynomial.contDiff_aeval (𝕜 := ℝ) P k
    simpa [Polynomial.coe_aeval_eq_eval] using this

  have hsubU : Icc (v 0) (v (Fin.last k)) ⊆ U :=
    (Icc_subset_Icc (hmab 0).1 (hmab _).2).trans haU
  obtain ⟨ξ, hξ, hξ0⟩ := exists_iteratedDeriv_eq_zero k (f := fun x => f x - P.eval x) v hU
    (hf.sub hPdiff.contDiffOn) hv_mono hsubU (fun i => by simp [hPv i])
  have hξab : ξ ∈ Icc a b := Icc_subset_Icc (hmab 0).1 (hmab _).2 hξ
  have hfξ : ContDiffAt ℝ k f ξ := hf.contDiffAt (hU.mem_nhds (haU hξab))
  have hderiv : iteratedDeriv k f ξ = k.factorial * c (Fin.last k) := by
    have h := iteratedDeriv_fun_sub (n := k) hfξ hPdiff.contDiffAt (x := ξ)
    rw [hξ0, iteratedDeriv_eval] at h
    simp only [hP_def, iterate_derivative_sum_fin] at h
    linarith

  have hL : 0 ≤ b - a := sub_nonneg.2 ((hmab 0).1.trans (hmab 0).2)
  have hdet_le : V.det ≤ (b - a) ^ (k * (k + 1) / 2) := by
    rw [hV_def, det_vandermonde, ← sum_card_Ioi_fin, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j hj =>
      (sub_pos.2 (hv_mono (Finset.mem_Ioi.1 hj))).le) fun i _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun j hj => (sub_pos.2 (hv_mono (Finset.mem_Ioi.1 hj))).le)
      fun j _ => ?_
    exact sub_le_sub (hmab j).2 (hmab i).1

  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hc_ne : c (Fin.last k) ≠ 0 := by
    intro h0
    have := hpos ξ hξab
    rw [hderiv, h0, mul_zero, abs_zero] at this
    exact lt_irrefl _ this
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hw
    exact hc_ne ((mul_eq_zero.1 hw).resolve_left hdet_pos.ne')
  have hw1 : (1 : ℝ) ≤ |(w : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hw_ne
  have hsm := hsmall ξ hξab
  rw [hderiv, abs_mul, abs_of_pos hfact, mul_div_cancel_left₀ _ hfact.ne'] at hsm
  have : |(w : ℝ)| < 1 := by
    rw [← hw, abs_mul, abs_of_pos hdet_pos]
    calc V.det * |c (Fin.last k)| ≤ (b - a) ^ (k * (k + 1) / 2) * |c (Fin.last k)| :=
          mul_le_mul_of_nonneg_right hdet_le (abs_nonneg _)
      _ = |c (Fin.last k)| * (b - a) ^ (k * (k + 1) / 2) := mul_comm _ _
      _ < 1 := hsm
  linarith

end Singmaster

end

section

namespace Singmaster

open Set

private theorem choose_lt_choose_of_le_half {n r s : ℕ} (hrs : r < s) (hs : 2 * s ≤ n) :
    n.choose r < n.choose s := by
  have h1 : n.choose r < n.choose (r + 1) := by
    by_contra hcon
    have h2 := Nat.choose_succ_right_eq n r
    have h3 : 0 < n.choose r := Nat.choose_pos (by omega)
    have h4 : n.choose r * (n - r) ≤ n.choose r * (r + 1) := by
      rw [← h2]
      exact Nat.mul_le_mul_right _ (not_lt.1 hcon)
    have := Nat.le_of_mul_le_mul_left h4 h3
    omega
  exact h1.trans_le (choose_le_choose_of_le_half hrs hs)

private theorem row_lt_of_col_lt {n m n' m' : ℕ} (h : n.choose m = n'.choose m')
    (hm : 2 * m ≤ n) (hlt : m' < m) : n < n' := by
  by_contra hcon
  have h1 : n'.choose m' ≤ n.choose m' := Nat.choose_le_choose _ (not_lt.1 hcon)
  have h2 : n.choose m' < n.choose m := choose_lt_choose_of_le_half hlt hm
  omega

private theorem log_bounds {t n m : ℕ} (ht : 2 ≤ t) (h : n.choose m = t) (hm : 2 * m ≤ n) :
    Real.log t ≤ n * Real.log 2 ∧ m * Real.log 2 ≤ Real.log t := by
  have hlt : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  constructor
  · have h1 : (t : ℝ) ≤ 2 ^ n := by
      have := Nat.choose_le_two_pow n m
      rw [h] at this
      exact_mod_cast this
    calc Real.log t ≤ Real.log (2 ^ n) := Real.log_le_log hlt h1
      _ = n * Real.log 2 := by rw [Real.log_pow]
  · have h1 : (2 : ℝ) ^ m ≤ t := by
      have := two_pow_le_choose hm
      rw [h] at this
      exact_mod_cast this
    calc (m : ℝ) * Real.log 2 = Real.log (2 ^ m) := by rw [Real.log_pow]
      _ ≤ Real.log t := Real.log_le_log (by positivity) h1

private theorem row_le_of_small_col {n n₂ k m : ℕ} (hkm : k < m) (hm : 2 * m ≤ n)
    (h₂ : n₂ ≤ 2 * n) (h : n.choose m = n₂.choose k) : n ≤ (4 * (k + 1)) ^ (k + 1) := by
  have hn : 0 < n := by omega
  have h1 : n.choose (k + 1) ≤ n.choose m := choose_le_choose_of_le_half hkm hm
  have h2 : n₂.choose k ≤ n₂ ^ k := Nat.choose_le_pow n₂ k
  have h3 : (n + 1 - (k + 1)) ^ (k + 1) ≤ (k + 1).factorial * n.choose (k + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial n (k + 1)
  have h4 : (k + 1).factorial ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow (k + 1)
  have h5 : n ≤ 2 * (n + 1 - (k + 1)) := by omega
  have h6 : n ^ (k + 1) ≤ (2 * (n + 1 - (k + 1))) ^ (k + 1) := Nat.pow_le_pow_left h5 _
  have h7 : n.choose (k + 1) ≤ (2 * n) ^ k :=
    calc n.choose (k + 1) ≤ n₂.choose k := h1.trans h.le
      _ ≤ n₂ ^ k := h2
      _ ≤ (2 * n) ^ k := Nat.pow_le_pow_left h₂ _
  have h8 : n ^ (k + 1) ≤ 2 ^ (k + 1) * ((k + 1) ^ (k + 1) * (2 * n) ^ k) :=
    calc n ^ (k + 1) ≤ (2 * (n + 1 - (k + 1))) ^ (k + 1) := h6
      _ = 2 ^ (k + 1) * (n + 1 - (k + 1)) ^ (k + 1) := mul_pow _ _ _
      _ ≤ 2 ^ (k + 1) * ((k + 1).factorial * n.choose (k + 1)) := Nat.mul_le_mul_left _ h3
      _ ≤ 2 ^ (k + 1) * ((k + 1) ^ (k + 1) * (2 * n) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h7)
  have h9 : n * n ^ k ≤ (2 ^ (k + 1) * (k + 1) ^ (k + 1) * 2 ^ k) * n ^ k := by
    calc n * n ^ k = n ^ (k + 1) := (pow_succ' n k).symm
      _ ≤ _ := h8
      _ = _ := by rw [mul_pow]; ring
  have h10 := Nat.le_of_mul_le_mul_right h9 (Nat.pow_pos hn)
  calc n ≤ 2 ^ (k + 1) * (k + 1) ^ (k + 1) * 2 ^ k := h10
    _ ≤ 2 ^ (k + 1) * (k + 1) ^ (k + 1) * 2 ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = (4 * (k + 1)) ^ (k + 1) := by
        rw [mul_pow, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring

private theorem digamma_strictMonoOn : StrictMonoOn digammaR (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx => ?_
  · exact fun x hx => (hasDerivAt_digammaR hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    rw [(hasDerivAt_digammaR hx).deriv]
    exact trigammaR_pos hx

private noncomputable def logBin (x y : ℝ) : ℝ :=
  Real.log (Real.Gamma (y + 1)) - Real.log (Real.Gamma (x + 1)) -
    Real.log (Real.Gamma (y - x + 1))

private theorem log_binomR_eq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (binomR y x) = logBin x y := by
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < y + 1)
  have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1)
  have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < y - x + 1)
  rw [binomR, logBin, Real.log_div h1.ne' (mul_pos h2 h3).ne', Real.log_mul h2.ne' h3.ne']
  ring

private theorem hasDerivAt_logBin {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    HasDerivAt (logBin x) (digammaR (y + 1) - digammaR (y - x + 1)) y := by
  have h1 : HasDerivAt (fun z : ℝ => Real.log (Real.Gamma (z + 1))) (digammaR (y + 1)) y := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < y + 1)).comp y
      ((hasDerivAt_id y).add_const 1)
    exact this.congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun z : ℝ => Real.log (Real.Gamma (z - x + 1)))
      (digammaR (y - x + 1)) y := by
    have := (hasDerivAt_log_Gamma (by linarith : 0 < y - x + 1)).comp y
      (((hasDerivAt_id y).sub_const x).add_const 1)
    exact this.congr_deriv (mul_one _)
  have := (h1.sub (hasDerivAt_const y (Real.log (Real.Gamma (x + 1))))).sub h2
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun z => rfl

private theorem logBin_strictMonoOn {x : ℝ} (hx : 0 < x) : StrictMonoOn (logBin x) (Ici x) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici x) ?_ fun y hy => ?_
  · exact fun y hy => (hasDerivAt_logBin hx hy).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hy
    have hy' : x < y := hy
    rw [(hasDerivAt_logBin hx hy'.le).deriv, sub_pos]
    exact digamma_strictMonoOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
      (by linarith)

private theorem logGamma_pair_le {x m n : ℝ} (hx : 0 < x) (hxm : x ≤ m) (hn : 2 * m ≤ n) :
    Real.log (Real.Gamma (m + 1)) + Real.log (Real.Gamma (n - m + 1)) ≤
      Real.log (Real.Gamma (x + 1)) + Real.log (Real.Gamma (n - x + 1)) := by
  rcases hxm.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hd : 0 < n - 2 * x := by linarith
  set l := (n - x - m) / (n - 2 * x) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hd]; linarith
  have hlm : l * (n - 2 * x) = n - x - m := div_mul_cancel₀ _ hd.ne'
  have hconv := Real.convexOn_log_Gamma
  have hxa : x + 1 ∈ Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hxb : n - x + 1 ∈ Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have h1 := hconv.2 hxa hxb hl0 (sub_nonneg.2 hl1) (by ring)
  have h2 := hconv.2 hxa hxb (sub_nonneg.2 hl1) hl0 (by ring)
  simp only [smul_eq_mul, Function.comp_apply] at h1 h2
  have e1 : l * (x + 1) + (1 - l) * (n - x + 1) = m + 1 := by linarith
  have e2 : (1 - l) * (x + 1) + l * (n - x + 1) = n - m + 1 := by linarith
  rw [e1] at h1
  rw [e2] at h2
  linarith

private theorem le_fT_of_binomR {t x m n : ℝ} (ht : 1 < t) (hx : 0 < x) (hxm : x ≤ m)
    (hn : 2 * m ≤ n) (hb : binomR n m = t) : n ≤ fT t x := by
  by_contra hcon
  have hlt : fT t x < n := not_le.1 hcon
  have hxN := lt_fT ht hx
  have hm : 0 < m := lt_of_lt_of_le hx hxm
  have hxn : x ≤ n := by linarith
  have hmn : m ≤ n := by linarith
  have h1 : logBin x (fT t x) < logBin x n :=
    logBin_strictMonoOn hx (Set.mem_Ici.2 hxN.le) (Set.mem_Ici.2 hxn) hlt
  have h2 : logBin x (fT t x) = Real.log t := by
    rw [← log_binomR_eq hx hxN.le, binomR_fT ht hx]
  have h3 : logBin m n = Real.log t := by
    rw [← log_binomR_eq hm hmn, hb]
  have h4 := logGamma_pair_le hx hxm hn
  have h5 : logBin x n ≤ logBin m n := by
    unfold logBin
    linarith
  linarith

private theorem interval_estimates : ∃ m₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ t m₂ m : ℝ, m₀ ≤ t → m₀ ≤ m₂ → m₂ < m → 2 * m ≤ fT t m →
    (∀ x ∈ Icc m₂ m, 2 * x ≤ fT t x ∧
      c * fT t x * (Real.log t / x ^ 2) ^ 2 ≤ iteratedDeriv 2 (fT t) x ∧
      iteratedDeriv 2 (fT t) x ≤ C * fT t x * (Real.log t / x ^ 2) ^ 2) ∧
    (∀ x ∈ Icc m₂ m, fT t x ≤ max (fT t m₂) (fT t m)) ∧
    fT t m + -deriv (fT t) m * (m - m₂) ≤ fT t m₂ ∧
    c * (fT t m - 2 * m) * Real.log t / m ^ 2 ≤ -deriv (fT t) m := by
  obtain ⟨m₀, hm₀, c, hc, C, hC, hest⟩ := fT_estimates
  refine ⟨max m₀ 2, lt_max_of_lt_left hm₀, c, hc, C, hC, fun t m₂ m ht hm₂ hlt hn => ?_⟩
  have ht0 : m₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 < t := by have := (le_max_right m₀ 2).trans ht; linarith
  have hm₂0 : m₀ ≤ m₂ := (le_max_left _ _).trans hm₂
  have hm₂p : 0 < m₂ := lt_of_lt_of_le hm₀ hm₂0
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hfx : ∀ x ∈ Icc m₂ m, 2 * x ≤ fT t x := fun x hx => by
    have hxp : 0 < x := lt_of_lt_of_le hm₂p hx.1
    have := le_fT_of_binomR ht1 hxp hx.2 hn (binomR_fT ht1 (by linarith [hx.2, hx.1]))
    linarith [hx.2]
  have hbd : ∀ x ∈ Icc m₂ m, 2 * x ≤ fT t x ∧
      c * fT t x * (Real.log t / x ^ 2) ^ 2 ≤ iteratedDeriv 2 (fT t) x ∧
      iteratedDeriv 2 (fT t) x ≤ C * fT t x * (Real.log t / x ^ 2) ^ 2 := fun x hx => by
    have h := hest t x (hm₂0.trans hx.1) ht0 (hfx x hx)
    exact ⟨hfx x hx, h.2.2.1, h.2.2.2⟩
  have hsub : Icc m₂ m ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hm₂p hx.1
  have hconv : ConvexOn ℝ (Icc m₂ m) (fT t) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
      ((contDiffOn_fT ht1).continuousOn.mono hsub) ?_ ?_ ?_
    · rw [interior_Icc]
      exact ((contDiffOn_fT ht1).differentiableOn (by norm_num)).mono
        (Ioo_subset_Icc_self.trans hsub)
    · rw [interior_Icc]
      have h1 : ContDiffOn ℝ 1 (deriv (fT t)) (Ioi 0) :=
        (contDiffOn_fT_infty ht1).deriv_of_isOpen isOpen_Ioi (by norm_num)
      exact (h1.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans hsub)
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
      rw [← iteratedDeriv_eq_iterate]
      have h1 := (hbd x hx').2.1
      have hxp : 0 < x := hsub hx'
      have h2 : 0 < fT t x := by linarith [(hbd x hx').1]
      have : 0 ≤ c * fT t x * (Real.log t / x ^ 2) ^ 2 := by positivity
      linarith
  have hmI : m ∈ Icc m₂ m := ⟨hlt.le, le_rfl⟩
  have hm₂I : m₂ ∈ Icc m₂ m := ⟨le_rfl, hlt.le⟩
  have hdiff : DifferentiableAt ℝ (fT t) m :=
    ((contDiffOn_fT ht1).differentiableOn (by norm_num) m (hsub hmI)).differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hmI))
  have hsl := hconv.slope_le_deriv hm₂I hmI hlt hdiff
  rw [slope_def_field] at hsl
  have hmm : 0 < m - m₂ := sub_pos.2 hlt
  rw [div_le_iff₀ hmm] at hsl
  refine ⟨hbd, fun x hx => hconv.le_max_of_mem_Icc hm₂I hmI hx, by nlinarith, ?_⟩
  exact (hest t m (hm₂0.trans hlt.le) ht0 hn).2.1.1

private theorem exp_loglog_le {ε' : ℝ} (h0 : 0 < ε') :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L : ℝ, L₁ ≤ L →
      Real.exp (Real.log L ^ (1 - ε')) ≤ L ^ ((1 : ℝ) / 8) := by
  refine ⟨Real.exp ((8 : ℝ) ^ (1 / ε')), Real.one_le_exp (by positivity), fun L hL => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hℓ : (8 : ℝ) ^ (1 / ε') ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  have h8 : (1 : ℝ) ≤ 8 ^ (1 / ε') := Real.one_le_rpow (by norm_num) (by positivity)
  have hℓ0 : 0 < Real.log L := by linarith
  have h1 : (8 : ℝ) ≤ Real.log L ^ ε' := by
    calc (8 : ℝ) = ((8 : ℝ) ^ (1 / ε')) ^ ε' := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ h0.ne', Real.rpow_one]
      _ ≤ Real.log L ^ ε' := Real.rpow_le_rpow (by positivity) hℓ h0.le
  have h2 : Real.log L ^ (1 - ε') ≤ Real.log L / 8 := by
    rw [Real.rpow_sub hℓ0, Real.rpow_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.rpow_def_of_pos hL0]
  exact Real.exp_le_exp.2 (by linarith)

private theorem kane_size {c D m n L l2 d : ℝ} (hc : 0 < c) (hl2 : 0 < l2) (hD1 : 1 ≤ D)
    (hm : 0 < m) (h2mn : 2 * m ≤ n) (hmL : m * l2 ≤ L)
    (hDm : c * (n - 2 * m) * L / m ^ 2 ≤ d) (hdD : d ≤ D) :
    n ≤ (1 / (c * l2) + 2) * D * m := by
  have hkey : c * (n - 2 * m) * L ≤ D * m ^ 2 :=
    (div_le_iff₀ (by positivity)).1 (hDm.trans hdD)
  have hkey2 : c * l2 * (n - 2 * m) ≤ D * m := by
    have h1 : c * (n - 2 * m) * (m * l2) ≤ c * (n - 2 * m) * L :=
      mul_le_mul_of_nonneg_left hmL (mul_nonneg hc.le (by linarith only [h2mn]))
    have h2 : c * l2 * (n - 2 * m) * m ≤ D * m * m := by
      nlinarith only [h1, hkey]
    exact le_of_mul_le_mul_right h2 hm
  have hq : 0 < c * l2 := by positivity
  have h1 : (n - 2 * m : ℝ) ≤ D * m / (c * l2) := by
    rw [le_div_iff₀ hq]; linarith only [hkey2]
  have h2 : (1 / (c * l2) + 2) * D * m = D * m / (c * l2) + 2 * (D * m) := by
    field_simp
  have h3 : 2 * m ≤ 2 * (D * m) := by nlinarith only [hD1, hm]
  linarith only [h1, h2, h3]

private theorem kane_large {C K A D u L m : ℝ} (hK2 : 2 < K) (hA1 : 2 * K + 1 ≤ A)
    (hAu : A < u) (hu8 : u ^ 8 = L) (hDu : D ≤ u) (hD1 : 1 ≤ D) (hLK : L ≤ K * D * m)
    (hCA : 16 * C * K ^ 4 ≤ A) (hC : 0 < C) (hm : 0 < m) :
    2 * u < m ∧ 16 * C * K ^ 3 * D ^ 6 < m := by
  have hu1 : 1 ≤ u := by linarith only [hK2, hA1, hAu]
  have hu0 : 0 ≤ u := by linarith only [hu1]
  have hu7 : u ^ 7 ≤ K * m := by
    have h1 : u * u ^ 7 ≤ u * (K * m) := by
      have : u ^ 8 = u * u ^ 7 := by ring
      rw [← this, hu8]
      calc L ≤ K * D * m := hLK
        _ ≤ K * u * m := by
          have : 0 ≤ K * m := by have : 0 < K := by linarith only [hK2]
                                 positivity
          nlinarith only [this, hDu]
        _ = u * (K * m) := by ring
    exact le_of_mul_le_mul_left h1 (by linarith only [hu1])
  refine ⟨?_, ?_⟩
  · have hu6 : u ≤ u ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h1 : u * u ≤ u ^ 7 := by
      calc u * u ≤ u * u ^ 6 := mul_le_mul_of_nonneg_left hu6 hu0
        _ = u ^ 7 := by ring
    have h2 : u * (2 * K + 1) ≤ u * A := mul_le_mul_of_nonneg_left hA1 hu0
    have h3 : u * A < u * u := mul_lt_mul_of_pos_left hAu (by linarith only [hu1])
    have h4 : K * (2 * u) < K * m := by nlinarith only [h1, h2, h3, hu7, hu0, hK2]
    exact lt_of_mul_lt_mul_left h4 (by linarith only [hK2])
  · have h1 : D ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by linarith only [hD1]) hDu 6
    have hCK : 16 * C * K ^ 4 < u := by linarith only [hCA, hAu]
    have h2 : K * (16 * C * K ^ 3 * D ^ 6) ≤ 16 * C * K ^ 4 * u ^ 6 := by
      have : K * (16 * C * K ^ 3 * D ^ 6) = 16 * C * K ^ 4 * D ^ 6 := by ring
      rw [this]
      have : 0 < K := by linarith only [hK2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 16 * C * K ^ 4 * u ^ 6 < u * u ^ 6 :=
      mul_lt_mul_of_pos_right hCK (by positivity)
    have h4 : K * (16 * C * K ^ 3 * D ^ 6) < K * m := by
      calc _ ≤ _ := h2
        _ < _ := h3
        _ = u ^ 7 := by ring
        _ ≤ _ := hu7
    exact lt_of_mul_lt_mul_left h4 (by linarith only [hK2])

open scoped Classical in

private theorem two_lt_card_of_three {f : ℝ → ℝ} {a b : ℝ} {x y z : ℕ} (hxy : x < y)
    (hyz : y < z) (ha : a ≤ x) (hb : (z : ℝ) ≤ b) (hx : ∃ w : ℤ, f x = w)
    (hy : ∃ w : ℤ, f y = w) (hz : ∃ w : ℤ, f z = w) :
    2 < ((Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ w : ℤ, f m = w).card := by
  have hmem : ∀ k : ℕ, x ≤ k → k ≤ z → (∃ w : ℤ, f k = w) →
      (k : ℤ) ∈ (Finset.Icc ⌈a⌉ ⌊b⌋).filter fun m : ℤ => ∃ w : ℤ, f m = w := by
    intro k hk1 hk2 hw
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
    · push_cast
      exact ha.trans (by exact_mod_cast hk1)
    · push_cast
      exact (by exact_mod_cast hk2 : (k : ℝ) ≤ z).trans hb
    · simpa using hw
  rw [Finset.two_lt_card_iff]
  exact ⟨x, y, z, hmem x le_rfl (by omega) hx, hmem y (by omega) (by omega) hy,
    hmem z (by omega) le_rfl hz, by omega, by omega, by omega⟩

set_option maxHeartbeats 600000 in

theorem no_three_close_solutions : ∀ ε' : ℝ, 0 < ε' → ε' < 1 → ∃ t₀ : ℝ,
    ∀ t n m n₁ m₁ n₂ m₂ : ℕ, t₀ ≤ t →
    n.choose m = t → n₁.choose m₁ = t → n₂.choose m₂ = t →
    2 * m ≤ n → 2 * m₁ ≤ n₁ → 2 * m₂ ≤ n₂ → m₂ < m₁ → m₁ < m →
    (m : ℝ) - m₂ ≤ Real.exp (Real.log (Real.log t) ^ (1 - ε')) →
    (n₂ : ℝ) - n ≤ Real.exp (Real.log (Real.log t) ^ (1 - ε')) → False := by
  intro ε' h0 _
  obtain ⟨m₀, hm₀, c, hc, C, hC, hint⟩ := interval_estimates
  obtain ⟨L₁, hL₁, hLE⟩ := exp_loglog_le h0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set K : ℝ := 1 / (c * Real.log 2) + 2 with hK
  have hK2 : 2 < K := by have : 0 < 1 / (c * Real.log 2) := by positivity
                         linarith
  set A : ℝ := 16 * C * K ^ 4 + 2 * K + 1 with hA
  have hA1 : 2 * K + 1 ≤ A := by have : 0 ≤ 16 * C * K ^ 4 := by positivity
                                 linarith
  set M₀ : ℕ := ⌈m₀⌉₊ with hM₀
  set Lmax : ℝ := max (max L₁ 2) (max (((4 * M₀) ^ M₀ : ℕ) + 1) (A ^ 8 + 1)) with hLmax
  refine ⟨max (Real.exp Lmax) m₀, ?_⟩
  intro t n m n₁ m₁ n₂ m₂ ht h h₁ h₂ hmn hmn₁ hmn₂ h21 h1m hmD hnD
  have htp : (0 : ℝ) < t :=
    lt_of_lt_of_le (Real.exp_pos _) ((le_max_left _ _).trans ht)
  have hLm : Lmax ≤ Real.log t := (Real.le_log_iff_exp_le htp).2 ((le_max_left _ _).trans ht)
  have hm₀t : m₀ ≤ (t : ℝ) := (le_max_right _ _).trans ht
  set L : ℝ := Real.log t with hL
  have hL2 : 2 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLm)
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLm)
  have hLM : (((4 * M₀) ^ M₀ : ℕ) : ℝ) + 1 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLm)
  have hLA : A ^ 8 + 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLm)
  have ht2' : (2 : ℝ) ≤ t := by
    have h2L : (2 : ℝ) ≤ Lmax := (le_max_right _ _).trans (le_max_left _ _)
    have : Real.exp 2 ≤ t := (Real.exp_le_exp.2 h2L).trans ((le_max_left _ _).trans ht)
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have ht2 : 2 ≤ t := by exact_mod_cast ht2'
  have hL0 : 0 < L := by linarith

  set u : ℝ := L ^ ((1 : ℝ) / 8) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have hu8 : u ^ 8 = L := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hAu : A < u := by
    by_contra hcon
    have := pow_le_pow_left₀ hu0 (not_lt.1 hcon) 8
    linarith
  set D : ℝ := Real.exp (Real.log L ^ (1 - ε')) with hD
  have hD1 : 1 ≤ D :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hDu : D ≤ u := hLE L hLL₁
  have hu1 : 1 ≤ u := by linarith
  have huL : u ≤ L := by
    rw [hu]
    calc L ^ ((1 : ℝ) / 8) ≤ L ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = L := Real.rpow_one L

  obtain ⟨hm₂0, -⟩ := pos_lt_of_choose_eq ht2 h₂
  obtain ⟨hm₁0, -⟩ := pos_lt_of_choose_eq ht2 h₁
  have hm0 : 0 < m := by omega
  obtain ⟨hnL, hmL⟩ := log_bounds ht2 h hmn
  obtain ⟨hn₂L, -⟩ := log_bounds ht2 h₂ hmn₂
  have hnn₂ : n < n₂ := row_lt_of_col_lt (h.trans h₂.symm) hmn (by omega)
  have hLn : L ≤ n :=
    calc L ≤ n * Real.log 2 := hnL
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left hlog2'.le (Nat.cast_nonneg _)
      _ = n := mul_one _
  have hDn : D ≤ n := by linarith only [hDu, huL, hLn]
  have hn₂n : (n₂ : ℝ) ≤ 2 * n := by linarith only [hnD, hDn]
  have hn₂n' : n₂ ≤ 2 * n := by exact_mod_cast hn₂n

  have hm₂M : M₀ ≤ m₂ := by
    by_contra hcon
    have h1 := row_le_of_small_col (by omega : m₂ < m) hmn hn₂n' (h.trans h₂.symm)
    have h2 : (4 * (m₂ + 1)) ^ (m₂ + 1) ≤ (4 * M₀) ^ M₀ :=
      calc (4 * (m₂ + 1)) ^ (m₂ + 1) ≤ (4 * M₀) ^ (m₂ + 1) :=
            Nat.pow_le_pow_left (by omega) _
        _ ≤ (4 * M₀) ^ M₀ := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (n : ℝ) ≤ (((4 * M₀) ^ M₀ : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    linarith
  have hm₂m₀ : m₀ ≤ (m₂ : ℝ) := (Nat.le_ceil m₀).trans (by exact_mod_cast hm₂M)

  have hnf : (n : ℝ) = fT t m := natCast_eq_fT ht2 hm0 h
  have hn₂f : (n₂ : ℝ) = fT t m₂ := natCast_eq_fT ht2 hm₂0 h₂
  have hn₁f : (n₁ : ℝ) = fT t m₁ := natCast_eq_fT ht2 hm₁0 h₁
  have hm₂m : (m₂ : ℝ) < m := by exact_mod_cast (by omega : m₂ < m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have h2mn : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2mf : 2 * (m : ℝ) ≤ fT t m := by rw [← hnf]; exact h2mn
  obtain ⟨hA', hmax, hB, hDm⟩ := hint t m₂ m hm₀t hm₂m₀ hm₂m h2mf
  rw [← hnf, ← hn₂f] at hB
  rw [← hnf] at hDm
  have hm1r : (1 : ℝ) ≤ m - m₂ := by
    have : m₂ + 1 ≤ m := by omega
    have : ((m₂ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    push_cast at this
    linarith only [this]
  have hd0 : 0 ≤ -deriv (fT (t : ℝ)) (m : ℝ) :=
    le_trans (div_nonneg (mul_nonneg (mul_nonneg hc.le (by linarith only [h2mn])) hL0.le)
      (sq_nonneg _)) hDm
  have hdD : -deriv (fT (t : ℝ)) (m : ℝ) ≤ D := by
    have h1 : -deriv (fT (t : ℝ)) (m : ℝ) ≤ -deriv (fT (t : ℝ)) (m : ℝ) * (m - m₂) :=
      le_mul_of_one_le_right hd0 hm1r
    linarith only [h1, hB, hnD]
  have hkey : c * (n - 2 * m) * L ≤ D * m ^ 2 :=
    (div_le_iff₀ (by positivity)).1 (hDm.trans hdD)
  have hnK : (n : ℝ) ≤ K * D * m :=
    kane_size hc hlog2 hD1 hmpos h2mn hmL hDm hdD
  have hLK : L ≤ K * D * m := hLn.trans hnK
  obtain ⟨hm2u, hbig⟩ := kane_large hK2 hA1 hAu hu8 hDu hD1 hLK
    (by rw [hA]; linarith only [hK2]) hC hmpos

  have hsubU : Icc (m₂ : ℝ) m ⊆ Ioi 0 := fun x hx =>
    lt_of_lt_of_le (Nat.cast_pos.2 hm₂0) hx.1
  have hn₂n' : (n : ℝ) ≤ n₂ := by exact_mod_cast hnn₂.le
  have hsmall : ∀ x ∈ Icc (m₂ : ℝ) m,
      |iteratedDeriv 2 (fT (t : ℝ)) x| / ((2 : ℕ).factorial : ℝ) *
        ((m : ℝ) - m₂) ^ (2 * (2 + 1) / 2) < 1 := by
    intro x hx
    obtain ⟨hx2, hlow, hup⟩ := hA' x hx
    have hxpos : (0 : ℝ) < x := hsubU hx
    have hfpos : 0 < fT (t : ℝ) x := by linarith only [hx2, hxpos]
    have hd2 : 0 ≤ iteratedDeriv 2 (fT (t : ℝ)) x := le_trans (by positivity) hlow
    rw [abs_of_nonneg hd2]
    have hfle : fT (t : ℝ) x ≤ 2 * K * D * m := by
      have := hmax x hx
      rw [← hn₂f, ← hnf, max_eq_left hn₂n'] at this
      have h1 : (n : ℝ) ≤ K * D * m := hnK
      linarith only [this, hn₂n, h1]
    have hxm : (m : ℝ) / 2 ≤ x := by linarith only [hx.1, hmD, hDu, hm2u]
    have hr : L / x ^ 2 ≤ 4 * K * D / m := by
      rw [div_le_div_iff₀ (by positivity) hmpos]
      have h1 : (m : ℝ) ^ 2 / 4 ≤ x ^ 2 := by nlinarith only [hxm, hmpos]
      have h2 : L * m ≤ K * D * m * m := mul_le_mul_of_nonneg_right hLK hmpos.le
      have h3 : 0 < K * D := by positivity
      nlinarith only [h1, h2, h3]
    have hr0 : 0 ≤ L / x ^ 2 := by positivity
    have h1 : iteratedDeriv 2 (fT (t : ℝ)) x ≤ C * (2 * K * D * m) * (4 * K * D / m) ^ 2 :=
      hup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfle hC.le)
        (pow_le_pow_left₀ hr0 hr 2) (sq_nonneg _) (by positivity))
    have h2 : C * (2 * K * D * m) * (4 * K * D / m) ^ 2 = 32 * C * K ^ 3 * D ^ 3 / m := by
      field_simp
      ring
    have hp : ((m : ℝ) - m₂) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by linarith only [hm₂m]) hmD 3
    have e1 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have e2 : 2 * (2 + 1) / 2 = 3 := by norm_num
    rw [e1, e2]
    calc iteratedDeriv 2 (fT (t : ℝ)) x / 2 * ((m : ℝ) - m₂) ^ 3
        ≤ (32 * C * K ^ 3 * D ^ 3 / m) / 2 * D ^ 3 := by
          gcongr
          exact h1.trans h2.le
      _ = 16 * C * K ^ 3 * D ^ 6 / m := by ring
      _ < 1 := (div_lt_one hmpos).2 hbig
  have hpos : ∀ y ∈ Icc (m₂ : ℝ) m, 0 < |iteratedDeriv 2 (fT (t : ℝ)) y| := by
    intro y hy
    obtain ⟨hy2, hlow, -⟩ := hA' y hy
    have hypos : (0 : ℝ) < y := hsubU hy
    have hfpos : 0 < fT (t : ℝ) y := by linarith only [hy2, hypos]
    exact abs_pos.2 (lt_of_lt_of_le (by positivity) hlow).ne'
  have hcard := card_integer_values_le (k := 2) isOpen_Ioi hsubU
    (contDiffOn_fT (by linarith only [ht2'] : (1 : ℝ) < t)) hpos hsmall
  refine absurd hcard (not_le.2 (two_lt_card_of_three h21 h1m ?_ le_rfl ?_ ?_ ?_))
  · exact le_rfl
  · exact ⟨n₂, by rw [Int.cast_natCast, ← hn₂f]⟩
  · exact ⟨n₁, by rw [Int.cast_natCast, ← hn₁f]⟩
  · exact ⟨n, by rw [Int.cast_natCast, ← hnf]⟩

private theorem two_mul_rpow_le {r s ℓ : ℝ} (hr1 : r ≤ 1) (hrs : r < s)
    (hℓ : (2 : ℝ) ^ (1 / (s - r)) ≤ ℓ) : (2 * ℓ) ^ r ≤ ℓ ^ s := by
  have h2 : (1 : ℝ) ≤ 2 ^ (1 / (s - r)) := Real.one_le_rpow (by norm_num) (by
    have : 0 < s - r := by linarith
    positivity)
  have hℓ0 : 0 < ℓ := by linarith
  have h3 : (2 : ℝ) ≤ ℓ ^ (s - r) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (s - r))) ^ (s - r) := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ (by linarith),
            Real.rpow_one]
      _ ≤ ℓ ^ (s - r) := Real.rpow_le_rpow (by positivity) hℓ (by linarith)
  have h4 : (2 : ℝ) ^ r ≤ 2 := by
    calc (2 : ℝ) ^ r ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
      _ = 2 := Real.rpow_one 2
  have h5 : ℓ ^ s = ℓ ^ r * ℓ ^ (s - r) := by
    rw [← Real.rpow_add hℓ0]; congr 1; ring
  rw [Real.mul_rpow (by norm_num) hℓ0.le, h5]
  have hpos : 0 ≤ ℓ ^ r := by positivity
  nlinarith [mul_le_mul h4 h3 (by norm_num) (by norm_num), hpos]

theorem mrstt_of_distanceBound (hD : DistanceBound) : MRSTT := by
  intro ε h0 h1
  obtain ⟨N₀, hN₀⟩ := hD (ε / 2) (by positivity) (by linarith)
  have hab : (2 : ℝ) / 3 + ε / 2 < 2 / 3 + ε := by linarith
  have ha0 : (0 : ℝ) < 2 / 3 + ε := by linarith
  set r : ℝ := (2 / 3 + ε / 2) / (2 / 3 + ε) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one ha0]; exact hab
  have hrab : (2 : ℝ) / 3 + ε / 2 = (2 / 3 + ε) * r := by rw [hr]; field_simp
  set ε' : ℝ := (1 - r) / 2 with hε'
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  have hε'1 : ε' < 1 := by rw [hε']; linarith
  obtain ⟨t₀, ht₀⟩ := no_three_close_solutions ε' hε'0 hε'1
  set ℓ₀ : ℝ := (2 : ℝ) ^ (1 / (1 - ε' - r)) with hℓ₀
  have hℓ₀1 : 1 ≤ ℓ₀ := Real.one_le_rpow (by norm_num) (by
    have : 0 < 1 - ε' - r := by rw [hε']; linarith
    positivity)
  set Lmin : ℝ := max (max N₀ 3) (Real.exp ℓ₀) with hLmin
  set T : ℝ := max t₀ (Real.exp Lmin) with hT
  refine ⟨⌈T⌉₊, fun t ht => ?_⟩
  have htT : T ≤ t := (Nat.le_ceil T).trans (by exact_mod_cast ht)
  have htp : (0 : ℝ) < t := lt_of_lt_of_le (Real.exp_pos _) ((le_max_right _ _).trans htT)
  have hLm : Lmin ≤ Real.log t := (Real.le_log_iff_exp_le htp).2 ((le_max_right _ _).trans htT)
  have ht₀t : t₀ ≤ (t : ℝ) := (le_max_left _ _).trans htT
  set L : ℝ := Real.log t with hL
  have hLN : N₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLm)
  have hL3 : 3 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLm)
  have hLℓ : Real.exp ℓ₀ ≤ L := (le_max_right _ _).trans hLm
  have hℓL : ℓ₀ ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith)).2 hLℓ
  have ht2 : 2 ≤ t := by
    have h3 : Real.exp 3 ≤ t := (Real.le_log_iff_exp_le htp).1 hL3
    have h4 : (2 : ℝ) ≤ t := by linarith [Real.add_one_le_exp (3 : ℝ)]
    exact_mod_cast h4
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2'' : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrε : r < 1 - ε' := by rw [hε']; linarith
  have key : ∀ p₂ ∈ {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1},
      ∀ p₁ ∈ {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1},
      ∀ p ∈ {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1},
      p₂.2 < p₁.2 → p₁.2 < p.2 → False := by
    rintro ⟨n₂, m₂⟩ ⟨h2c, h2e, h2h⟩ ⟨n₁, m₁⟩ ⟨h1c, -, h1h⟩ ⟨n, m⟩ ⟨hc, -, hh⟩ h21 h1m
    dsimp only at h2c h2e h2h h1c h1h hc hh h21 h1m
    obtain ⟨hm₂0, -⟩ := pos_lt_of_choose_eq ht2 h2c
    obtain ⟨hn₂L, hmL⟩ := log_bounds ht2 h2c h2h
    have hn₂L' : L ≤ n₂ :=
      calc L ≤ n₂ * Real.log 2 := hn₂L
        _ ≤ n₂ * 1 := mul_le_mul_of_nonneg_left hlog2'.le (Nat.cast_nonneg _)
        _ = n₂ := mul_one _
    have hn₂pos : (0 : ℝ) < n₂ := by linarith only [hL3, hn₂L']
    have hd := hN₀ n m n₂ m₂ hm₂0 (by omega) hh h2h (hc.trans h2c.symm)
      (by linarith only [hLN, hn₂L'])
    have hx1 : 1 ≤ Real.log n₂ := by
      refine (Real.le_log_iff_exp_le hn₂pos).2 ?_
      have := Real.exp_one_lt_d9
      linarith only [this, hL3, hn₂L']
    have hx0 : 0 ≤ Real.log n₂ := by linarith only [hx1]
    have hm₂pos : (0 : ℝ) < m₂ := Nat.cast_pos.2 hm₂0
    have hEm : Real.exp (Real.log n₂ ^ ((2 : ℝ) / 3 + ε / 2)) ≤ m₂ :=
      (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hx1 hab.le)).trans h2e
    have hxa : Real.log n₂ ^ ((2 : ℝ) / 3 + ε) ≤ 2 * Real.log L := by
      have h3 : Real.log n₂ ^ ((2 : ℝ) / 3 + ε) ≤ Real.log m₂ :=
        (Real.le_log_iff_exp_le hm₂pos).2 h2e
      have h4 : (m₂ : ℝ) ≤ 2 * L := by nlinarith only [hmL, hlog2'', hm₂pos]
      have h5 : Real.log m₂ ≤ Real.log (2 * L) := Real.log_le_log hm₂pos h4
      rw [Real.log_mul (by norm_num) (by linarith only [hL3])] at h5
      have h6 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith only [hL3])
      linarith only [h3, h5, h6]
    have hED : Real.exp (Real.log n₂ ^ ((2 : ℝ) / 3 + ε / 2)) ≤
        Real.exp (Real.log L ^ (1 - ε')) := by
      refine Real.exp_le_exp.2 ?_
      calc Real.log n₂ ^ ((2 : ℝ) / 3 + ε / 2)
          = (Real.log n₂ ^ ((2 : ℝ) / 3 + ε)) ^ r := by
            rw [hrab, Real.rpow_mul hx0]
        _ ≤ (2 * Real.log L) ^ r := Real.rpow_le_rpow (by positivity) hxa hr0.le
        _ ≤ Real.log L ^ (1 - ε') := two_mul_rpow_le hr1.le hrε hℓL
    exact ht₀ t n m n₁ m₁ n₂ m₂ ht₀t hc h1c h2c hh h1h h2h h21 h1m
      (hd.1.le.trans hED) ((hd.2 hEm).le.trans hED)
  have hfin : {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}.Finite :=
    (Finset.finite_toSet (reps t)).subset fun p hp =>
      Finset.mem_coe.2 ((mem_reps ht2).2 hp.1)
  by_contra hcon
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 (not_le.1 hcon)
  have hne : ∀ p q : ℕ × ℕ, p.1.choose p.2 = t → 2 * p.2 ≤ p.1 → q.1.choose q.2 = t →
      2 * q.2 ≤ q.1 → p ≠ q → p.2 ≠ q.2 := fun p q hp hp' hq hq' hpq h2 =>
    hpq (halfReps_injOn_snd ht2 (Finset.mem_coe.2 ((mem_halfReps ht2).2 ⟨hp, hp'⟩))
      (Finset.mem_coe.2 ((mem_halfReps ht2).2 ⟨hq, hq'⟩)) h2)
  have h12 := hne x y hx.1 hx.2.2 hy.1 hy.2.2 hxy
  have h13 := hne x z hx.1 hx.2.2 hz.1 hz.2.2 hxz
  have h23 := hne y z hy.1 hy.2.2 hz.1 hz.2.2 hyz
  rcases Nat.lt_or_gt_of_ne h12 with a1 | a1 <;> rcases Nat.lt_or_gt_of_ne h13 with a2 | a2 <;>
    rcases Nat.lt_or_gt_of_ne h23 with a3 | a3 <;>
  first
    | omega
    | exact key x hx y hy z hz (by omega) (by omega)
    | exact key x hx z hz y hy (by omega) (by omega)
    | exact key y hy x hx z hz (by omega) (by omega)
    | exact key y hy z hz x hx (by omega) (by omega)
    | exact key z hz x hx y hy (by omega) (by omega)
    | exact key z hz y hy x hx (by omega) (by omega)

end Singmaster

end

section

namespace Singmaster

open Set intervalIntegral MeasureTheory
open scoped Real

noncomputable def oscH (k : ℕ) (A B t : ℝ) : ℝ := A + (k + 1) * B / t ^ k

noncomputable def oscH' (k : ℕ) (B t : ℝ) : ℝ := -((k + 1) * k * B) / t ^ (k + 1)

theorem continuous_eC : Continuous eC := by
  unfold eC
  fun_prop

theorem hasDerivAt_inv_pow (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / s ^ m) (-(m : ℝ) / t ^ (m + 1)) t := by
  have h := (hasDerivAt_pow m t).inv (pow_ne_zero m ht)
  simp only [one_div]
  convert h using 1
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

theorem hasDerivAt_oscF (k : ℕ) (A B : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => A / s + B / s ^ (k + 1)) (-(oscH k A B t) / t ^ 2) t := by
  have h1 := (hasDerivAt_inv_pow 1 ht).const_mul A
  have h2 := (hasDerivAt_inv_pow (k + 1) ht).const_mul B
  have h := h1.add h2
  convert h using 1
  · ext s; simp [div_eq_mul_inv]
  · unfold oscH
    rcases k with _ | k
    · simp; field_simp; ring
    · field_simp
      push_cast
      ring

theorem hasDerivAt_oscH (k : ℕ) (A B : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (oscH k A B) (oscH' k B t) t := by
  have h := ((hasDerivAt_inv_pow k ht).const_mul ((k + 1) * B)).const_add A
  convert h using 1
  · ext s; simp [oscH, div_eq_mul_inv]
  · unfold oscH'
    field_simp

theorem eC_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => eC (f s)) (2 * π * Complex.I * f' * eC (f t)) t := by
  have h1 := (h.ofReal_comp.const_mul (2 * π * Complex.I)).cexp
  exact h1.congr_deriv (by simp only [eC]; ring)

theorem osc_U {P a b : ℝ} (hP : 1 ≤ P) (haP : P ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * P)
    (k : ℕ) (A B T : ℝ) (hT : 0 < T) (hh : ∀ t ∈ Icc a b, T ≤ |oscH k A B t|) :
    ‖∫ t in a..b, eC (A / t + B / t ^ (k + 1))‖ ≤ 8 * P ^ 2 / T := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => by linarith [ht.1]
  have hne : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (hpos t ht).ne'
  have hh0 : ∀ t ∈ Icc a b, oscH k A B t ≠ 0 := fun t ht h0 => by
    have := hh t ht
    rw [h0, abs_zero] at this
    linarith
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  let F : ℝ → ℝ := fun s => A / s + B / s ^ (k + 1)
  let v : ℝ → ℝ := fun s => (oscH k A B s)⁻¹
  let v' : ℝ → ℝ := fun s => -(oscH' k B s) / (oscH k A B s) ^ 2
  let w : ℝ → ℝ := fun s => s ^ 2 * v s
  let w' : ℝ → ℝ := fun s => 2 * s * v s + s ^ 2 * v' s
  have hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t := fun t ht =>
    (hasDerivAt_oscH k A B (hne t ht)).inv (hh0 t ht)
  have hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t := by
    intro t ht
    have := (hasDerivAt_pow 2 t).mul (hv t ht)
    convert this using 1
    simp only [w']
    push_cast
    ring
  have hFd : ∀ t ∈ Icc a b, HasDerivAt F (-(oscH k A B t) / t ^ 2) t := fun t ht =>
    hasDerivAt_oscF k A B (hne t ht)

  have hcF : ContinuousOn F (Icc a b) := fun t ht => (hFd t ht).continuousAt.continuousWithinAt
  have hch : ContinuousOn (oscH k A B) (Icc a b) := fun t ht =>
    (hasDerivAt_oscH k A B (hne t ht)).continuousAt.continuousWithinAt
  have hch' : ContinuousOn (oscH' k B) (Icc a b) := by
    unfold oscH'
    fun_prop (disch := exact fun t ht => pow_ne_zero _ (hne t ht))
  have hcv : ContinuousOn v (Icc a b) := hch.inv₀ hh0
  have hcv' : ContinuousOn v' (Icc a b) :=
    hch'.neg.div (hch.pow 2) (fun t ht => pow_ne_zero _ (hh0 t ht))
  have hcw : ContinuousOn w (Icc a b) := by
    change ContinuousOn (fun s => s ^ 2 * v s) _
    exact ContinuousOn.mul (f := fun s : ℝ => s ^ 2) (g := v) (continuousOn_id.pow 2) hcv
  have hcw' : ContinuousOn w' (Icc a b) := by
    have h1 : ContinuousOn (fun s : ℝ => 2 * s * v s) (Icc a b) :=
      ContinuousOn.mul (f := fun s : ℝ => 2 * s) (g := v) (continuousOn_id.const_mul 2) hcv
    have h2 : ContinuousOn (fun s : ℝ => s ^ 2 * v' s) (Icc a b) :=
      ContinuousOn.mul (f := fun s : ℝ => s ^ 2) (g := v') (continuousOn_id.pow 2) hcv'
    exact h1.add h2
  have hcE : ContinuousOn (fun t => eC (F t)) (Icc a b) := continuous_eC.comp_continuousOn hcF
  have hint1 : IntervalIntegrable (fun t => eC (F t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcE.integrableOn_Icc
  have hint2 : IntervalIntegrable (fun t => ((w' t : ℝ) : ℂ) * eC (F t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (Complex.continuous_ofReal.comp_continuousOn hcw').mul hcE |>.integrableOn_Icc

  have hG : ∀ t ∈ uIcc a b, HasDerivAt (fun s => ((w s : ℝ) : ℂ) * eC (F s))
      ((((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) t := by
    intro t ht
    rw [hu] at ht
    have h1 := (hw t ht).ofReal_comp.mul (eC_hasDerivAt (hFd t ht))
    convert h1 using 1
    have hwF : (w t : ℝ) * (-(oscH k A B t) / t ^ 2) = -1 := by
      have := hh0 t ht
      have := hne t ht
      simp only [w, v]
      field_simp
    have hwF' : ((w t : ℝ) : ℂ) * (((-(oscH k A B t) / t ^ 2 : ℝ)) : ℂ) = -1 := by
      exact_mod_cast hwF
    linear_combination (-(2 * π * Complex.I * eC (F t))) * hwF'
  have hint3 : IntervalIntegrable
      (fun t => (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) volume a b := by
    have : (fun t => (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) =
        fun t => ((w' t : ℝ) : ℂ) * eC (F t) - (2 * π * Complex.I) * eC (F t) := by
      ext t; ring
    rw [this]
    exact hint2.sub (hint1.const_mul _)
  have hftc := integral_eq_sub_of_hasDerivAt hG hint3
  have hsplit : ∫ t in a..b, (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t) =
      (∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)) -
        (2 * π * Complex.I) * ∫ t in a..b, eC (F t) := by
    have : (fun t => (((w' t : ℝ) : ℂ) - 2 * π * Complex.I) * eC (F t)) =
        fun t => ((w' t : ℝ) : ℂ) * eC (F t) - (2 * π * Complex.I) * eC (F t) := by
      ext t; ring
    rw [this, integral_sub hint2 (hint1.const_mul _), intervalIntegral.integral_const_mul]

  have hvb : ∀ t ∈ Icc a b, |v t| ≤ T⁻¹ := fun t ht => by
    simp only [v]
    rw [abs_inv]
    exact inv_anti₀ hT (hh t ht)
  have htb : ∀ t ∈ Icc a b, t ≤ 2 * P := fun t ht => ht.2.trans hb
  have hwb : ∀ t ∈ Icc a b, |w t| ≤ 4 * P ^ 2 * T⁻¹ := by
    intro t ht
    simp only [w]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have h0 : t ^ 2 ≤ 4 * P ^ 2 := by nlinarith [htb t ht, (hpos t ht).le]
    calc t ^ 2 * |v t| ≤ (4 * P ^ 2) * T⁻¹ :=
          mul_le_mul h0 (hvb t ht) (abs_nonneg _) (by positivity)
      _ = _ := rfl

  obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ Icc a b, |v' t| = σ * v' t := by
    have hv'eq : ∀ t ∈ Icc a b, v' t = ((k + 1) * k * B) *
        (1 / (t ^ (k + 1) * (oscH k A B t) ^ 2)) := by
      intro t ht
      have := hne t ht
      have := hh0 t ht
      simp only [v', oscH']
      field_simp
    have hpp : ∀ t ∈ Icc a b, 0 ≤ 1 / (t ^ (k + 1) * (oscH k A B t) ^ 2) := fun t ht => by
      have := (hpos t ht).le
      positivity
    by_cases hB : 0 ≤ B
    · refine ⟨1, by simp, fun t ht => ?_⟩
      rw [one_mul, abs_of_nonneg]
      rw [hv'eq t ht]
      exact mul_nonneg (by positivity) (hpp t ht)
    · refine ⟨-1, by simp, fun t ht => ?_⟩
      rw [neg_one_mul, abs_of_nonpos]
      rw [hv'eq t ht]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 hB).le) (hpp t ht)
  have hint_abs : IntervalIntegrable (fun t => |v' t|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcv'.abs.integrableOn_Icc
  have hint_v' : IntervalIntegrable v' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcv'.integrableOn_Icc
  have hvv : ∫ t in a..b, v' t = v b - v a :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hv t (hu ▸ ht)) hint_v'
  have hvab : |v b - v a| ≤ 2 * T⁻¹ := by
    have h1 := hvb b ⟨hab, le_rfl⟩
    have h2 := hvb a ⟨le_rfl, hab⟩
    calc |v b - v a| ≤ |v b| + |v a| := abs_sub _ _
      _ ≤ 2 * T⁻¹ := by linarith
  have hiabs : ∫ t in a..b, |v' t| ≤ 2 * T⁻¹ := by
    have : ∫ t in a..b, |v' t| = σ * ∫ t in a..b, v' t := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr (fun t ht => hσv t (hu ▸ ht))
    rw [this, hvv]
    calc σ * (v b - v a) ≤ |σ * (v b - v a)| := le_abs_self _
      _ = |v b - v a| := by rw [abs_mul, hσ, one_mul]
      _ ≤ _ := hvab

  have hJ : ‖∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)‖ ≤ 12 * P ^ 2 * T⁻¹ := by
    have hg : IntervalIntegrable (fun t => 4 * P * T⁻¹ + 4 * P ^ 2 * |v' t|) volume a b :=
      (intervalIntegrable_const).add (hint_abs.const_mul _)
    refine (norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall ?_) hg).trans ?_
    · intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, norm_eC, mul_one, Real.norm_eq_abs]
      have hv1 := hvb t ht'
      have hv2 := hσv t ht'
      have ht0 := (hpos t ht').le
      have ht2 := htb t ht'
      have h3 : t ^ 2 ≤ 4 * P ^ 2 := by nlinarith
      calc |w' t| ≤ |2 * t * v t| + |t ^ 2 * v' t| := abs_add_le _ _
        _ = 2 * t * |v t| + t ^ 2 * |v' t| := by
          rw [abs_mul (2 * t), abs_mul (t ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t),
            abs_of_nonneg (sq_nonneg t)]
        _ ≤ 4 * P * T⁻¹ + 4 * P ^ 2 * |v' t| := by
          have e1 : 2 * t * |v t| ≤ 4 * P * T⁻¹ :=
            mul_le_mul (by linarith) hv1 (abs_nonneg _) (by positivity)
          have e2 : t ^ 2 * |v' t| ≤ 4 * P ^ 2 * |v' t| :=
            mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
          linarith
    · rw [integral_add (intervalIntegrable_const) (hint_abs.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      have hba : b - a ≤ P := by linarith
      have hTi : 0 < T⁻¹ := inv_pos.2 hT
      have e1 : (b - a) * (4 * P * T⁻¹) ≤ P * (4 * P * T⁻¹) :=
        mul_le_mul_of_nonneg_right hba (by positivity)
      have e2 : 4 * P ^ 2 * ∫ t in a..b, |v' t| ≤ 4 * P ^ 2 * (2 * T⁻¹) :=
        mul_le_mul_of_nonneg_left hiabs (by positivity)
      nlinarith

  have hE : (2 * π * Complex.I) * ∫ t in a..b, eC (F t) =
      (∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)) -
        ((((w b : ℝ) : ℂ) * eC (F b)) - (((w a : ℝ) : ℂ) * eC (F a))) := by
    rw [← hftc, hsplit]; ring
  have hnorm : 2 * π * ‖∫ t in a..b, eC (F t)‖ ≤ 20 * (P ^ 2 * T⁻¹) := by
    have h1 : ‖(2 * π * Complex.I) * ∫ t in a..b, eC (F t)‖ =
        2 * π * ‖∫ t in a..b, eC (F t)‖ := by
      rw [norm_mul]
      congr 1
      rw [norm_mul, norm_mul]
      simp [abs_of_pos Real.pi_pos]
    rw [← h1, hE]
    have hGb : ‖((w b : ℝ) : ℂ) * eC (F b)‖ ≤ 4 * P ^ 2 * T⁻¹ := by
      rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hwb b ⟨hab, le_rfl⟩
    have hGa : ‖((w a : ℝ) : ℂ) * eC (F a)‖ ≤ 4 * P ^ 2 * T⁻¹ := by
      rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hwb a ⟨le_rfl, hab⟩
    calc _ ≤ ‖∫ t in a..b, ((w' t : ℝ) : ℂ) * eC (F t)‖ +
          ‖((w b : ℝ) : ℂ) * eC (F b) - ((w a : ℝ) : ℂ) * eC (F a)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := norm_sub_le (((w b : ℝ) : ℂ) * eC (F b)) (((w a : ℝ) : ℂ) * eC (F a))
        nlinarith
  have hX : 0 ≤ P ^ 2 * T⁻¹ := by positivity
  have hpi : 3 < π := Real.pi_gt_three
  have hnn := norm_nonneg (∫ t in a..b, eC (F t))
  rw [div_eq_mul_inv]
  nlinarith

theorem mul_sub_le_abs_sub {g g' : ℝ → ℝ} {a b μ : ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hs : (∀ t ∈ Icc a b, μ ≤ g' t) ∨ (∀ t ∈ Icc a b, g' t ≤ -μ)) {s t : ℝ}
    (hs' : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : t ≤ s) :
    μ * (s - t) ≤ |g s - g t| := by
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  rcases hs with hs | hs
  · have hmono : MonotoneOn (fun x => g x - μ * x) (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun x => g' x - μ * 1)
        ?_ ?_ ?_
      · intro x hx
        exact ((hg x hx).sub (hasDerivAt_id x |>.const_mul μ)).continuousAt.continuousWithinAt
      · intro x hx
        rw [hint] at hx
        exact ((hg x (Ioo_subset_Icc_self hx)).sub
          ((hasDerivAt_id x).const_mul μ)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have := hs x (Ioo_subset_Icc_self hx)
        simp only [mul_one]; linarith
    have := hmono ht hs' hst
    simp only at this
    have h2 := le_abs_self (g s - g t)
    nlinarith
  · have hmono : MonotoneOn (fun x => -g x - μ * x) (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (f' := fun x => -g' x - μ * 1) ?_ ?_ ?_
      · intro x hx
        exact ((hg x hx).neg.sub (hasDerivAt_id x |>.const_mul μ)).continuousAt.continuousWithinAt
      · intro x hx
        rw [hint] at hx
        exact ((hg x (Ioo_subset_Icc_self hx)).neg.sub
          ((hasDerivAt_id x).const_mul μ)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have := hs x (Ioo_subset_Icc_self hx)
        simp only [mul_one]; linarith
    have := hmono ht hs' hst
    simp only at this
    have h2 := neg_le_abs (g s - g t)
    nlinarith

theorem osc_one_lt {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) : 1 < P :=
  (Real.log_pos_iff hP0.le).1 (by linarith)

theorem osc_pow_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {k : ℕ}
    (hk : (k : ℝ) ≤ Real.log P ^ (99 : ℝ)) {t : ℝ} (ht0 : P ≤ t)
    (ht : t ≤ P + P / Real.log P ^ (100 : ℝ)) : t ^ k ≤ 2 * P ^ k := by
  have hL0 : 0 < Real.log P := by linarith
  have h99 : 0 < Real.log P ^ (99 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hD : Real.log P ^ (100 : ℝ) = Real.log P ^ (99 : ℝ) * Real.log P := by
    rw [← Real.rpow_add_one hL0.ne']; norm_num
  have hx : (k : ℝ) * (1 / Real.log P ^ (100 : ℝ)) ≤ 1 / 4 := by
    rw [hD, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hx0 : 0 ≤ 1 / Real.log P ^ (100 : ℝ) := by positivity
  have h1 : t ≤ P * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
    have : P * (1 + 1 / Real.log P ^ (100 : ℝ)) = P + P / Real.log P ^ (100 : ℝ) := by ring
    linarith
  have h2 : t ^ k ≤ (P * (1 + 1 / Real.log P ^ (100 : ℝ))) ^ k :=
    pow_le_pow_left₀ (by linarith) h1 k
  have h3 : (1 + 1 / Real.log P ^ (100 : ℝ)) ^ k ≤ 2 := by
    calc (1 + 1 / Real.log P ^ (100 : ℝ)) ^ k
        ≤ (Real.exp (1 / Real.log P ^ (100 : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 / Real.log P ^ (100 : ℝ))]) k
      _ = Real.exp ((k : ℝ) * (1 / Real.log P ^ (100 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 hx
      _ ≤ 2 := by
        have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
        linarith [show (1 : ℝ) / (1 - 1 / 4) ≤ 2 by norm_num]
  calc t ^ k ≤ (P * (1 + 1 / Real.log P ^ (100 : ℝ))) ^ k := h2
    _ = P ^ k * (1 + 1 / Real.log P ^ (100 : ℝ)) ^ k := mul_pow _ _ _
    _ ≤ P ^ k * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * P ^ k := mul_comm _ _

theorem osc_integrable (k : ℕ) (A B : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t => eC (A / t + B / t ^ (k + 1))) volume x y := by
  refine ContinuousOn.intervalIntegrable ?_
  have hF : ContinuousOn (fun t : ℝ => A / t + B / t ^ (k + 1)) (uIcc x y) := by
    intro t ht
    have : 0 < t := lt_of_lt_of_le (lt_min hx hy) ht.1
    exact (hasDerivAt_oscF k A B this.ne').continuousAt.continuousWithinAt
  exact continuous_eC.comp_continuousOn hF

theorem osc_cut {P a b : ℝ} (hP : 1 ≤ P) (haP : P ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * P)
    (k : ℕ) (A B T μ : ℝ) (hT : 0 < T) (hμ : 0 < μ)
    (hsign : (∀ t ∈ Icc a b, μ ≤ oscH' k B t) ∨ (∀ t ∈ Icc a b, oscH' k B t ≤ -μ)) :
    ‖∫ t in a..b, eC (A / t + B / t ^ (k + 1))‖ ≤ 16 * P ^ 2 / T + 4 * T / μ := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => by linarith [ht.1]
  have hX : 0 ≤ 8 * P ^ 2 / T := by positivity
  have hY : 0 ≤ 4 * T / μ := by positivity
  by_cases hex : ∃ c ∈ Icc a b, |oscH k A B c| < T
  · obtain ⟨c, hc, hcT⟩ := hex
    have hd : ∀ t ∈ Icc a b, HasDerivAt (oscH k A B) (oscH' k B t) t := fun t ht =>
      hasDerivAt_oscH k A B (hpos t ht).ne'
    set r := 2 * T / μ with hr
    have hr0 : 0 < r := by positivity
    have hμr : μ * r = 2 * T := by rw [hr]; field_simp
    have hlow : ∀ t ∈ Icc a b, t ≤ c - r → T ≤ |oscH k A B t| := by
      intro t ht htc
      have h1 := mul_sub_le_abs_sub hd hsign hc ht (by linarith : t ≤ c)
      have h2 : μ * r ≤ μ * (c - t) := mul_le_mul_of_nonneg_left (by linarith) hμ.le
      have h3 := abs_sub (oscH k A B c) (oscH k A B t)
      linarith
    have hhigh : ∀ t ∈ Icc a b, c + r ≤ t → T ≤ |oscH k A B t| := by
      intro t ht htc
      have h1 := mul_sub_le_abs_sub hd hsign ht hc (by linarith : c ≤ t)
      have h2 : μ * r ≤ μ * (t - c) := mul_le_mul_of_nonneg_left (by linarith) hμ.le
      have h3 := abs_sub (oscH k A B t) (oscH k A B c)
      linarith
    obtain ⟨α, haα, hαc, hcα, hL⟩ : ∃ α, a ≤ α ∧ α ≤ c ∧ c - r ≤ α ∧
        ‖∫ t in a..α, eC (A / t + B / t ^ (k + 1))‖ ≤ 8 * P ^ 2 / T := by
      by_cases hca : c - r ≤ a
      · exact ⟨a, le_rfl, hc.1, hca, by simp [hX]⟩
      · rw [not_le] at hca
        refine ⟨c - r, hca.le, by linarith, le_rfl, ?_⟩
        refine osc_U hP haP hca.le (by linarith [hc.2]) k A B T hT (fun t ht => hlow t ?_ ht.2)
        exact ⟨ht.1, by linarith [ht.2, hc.2]⟩
    obtain ⟨β, hcβ, hβb, hβc, hR⟩ : ∃ β, c ≤ β ∧ β ≤ b ∧ β ≤ c + r ∧
        ‖∫ t in β..b, eC (A / t + B / t ^ (k + 1))‖ ≤ 8 * P ^ 2 / T := by
      by_cases hcb : b ≤ c + r
      · exact ⟨b, hc.2, le_rfl, hcb, by simp [hX]⟩
      · rw [not_le] at hcb
        refine ⟨c + r, by linarith, hcb.le, le_rfl, ?_⟩
        refine osc_U hP (by linarith [hc.1]) hcb.le hb k A B T hT (fun t ht => hhigh t ?_ ht.1)
        exact ⟨by linarith [ht.1, hc.1], ht.2⟩
    have hmid : ‖∫ t in α..β, eC (A / t + B / t ^ (k + 1))‖ ≤ 4 * T / μ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => eC (A / t + B / t ^ (k + 1))) (a := α) (b := β) (C := 1)
        (fun x _ => (norm_eC _).le)
      rw [abs_of_nonneg (by linarith)] at this
      have e : 4 * T / μ = 2 * r := by rw [hr]; ring
      rw [e]
      linarith
    have hαI : α ∈ Icc a b := ⟨haα, hαc.trans hc.2⟩
    have hβI : β ∈ Icc a b := ⟨hc.1.trans hcβ, hβb⟩
    have hii : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        IntervalIntegrable (fun t => eC (A / t + B / t ^ (k + 1))) volume x y :=
      fun x hx y hy => osc_integrable k A B (hpos x hx) (hpos y hy)
    have hsplit : ∫ t in a..b, eC (A / t + B / t ^ (k + 1)) =
        ((∫ t in a..α, eC (A / t + B / t ^ (k + 1))) +
          ∫ t in α..β, eC (A / t + B / t ^ (k + 1))) +
          ∫ t in β..b, eC (A / t + B / t ^ (k + 1)) := by
      rw [integral_add_adjacent_intervals (hii a ⟨le_rfl, hab⟩ α hαI) (hii α hαI β hβI),
        integral_add_adjacent_intervals
          ((hii a ⟨le_rfl, hab⟩ α hαI).trans (hii α hαI β hβI)) (hii β hβI b ⟨hab, le_rfl⟩)]
    rw [hsplit]
    calc _ ≤ ‖(∫ t in a..α, eC (A / t + B / t ^ (k + 1))) +
          ∫ t in α..β, eC (A / t + B / t ^ (k + 1))‖ +
          ‖∫ t in β..b, eC (A / t + B / t ^ (k + 1))‖ := norm_add_le _ _
      _ ≤ (‖∫ t in a..α, eC (A / t + B / t ^ (k + 1))‖ +
          ‖∫ t in α..β, eC (A / t + B / t ^ (k + 1))‖) +
          ‖∫ t in β..b, eC (A / t + B / t ^ (k + 1))‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ 16 * P ^ 2 / T + 4 * T / μ := by
        have : 16 * P ^ 2 / T = 8 * P ^ 2 / T + 8 * P ^ 2 / T := by ring
        linarith
  · push Not at hex
    have := osc_U hP haP hab hb k A B T hT (fun t ht => hex t ht)
    have e : 16 * P ^ 2 / T = 8 * P ^ 2 / T + 8 * P ^ 2 / T := by ring
    linarith

end Singmaster

end

section

namespace Singmaster

open Set intervalIntegral MeasureTheory
open scoped Real

noncomputable def Iavg (P : ℝ) (g : ℝ → ℂ) : ℂ :=
  ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), g t

private theorem norm_Iavg_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) (g : ℝ → ℂ) {C : ℝ}
    (h : ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), g t‖ ≤ C) :
    ‖Iavg P g‖ ≤ C * Real.log P ^ (100 : ℝ) / P := by
  have hL0 : 0 < Real.log P := by linarith
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
  unfold Iavg
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_div]
  calc Real.log P ^ (100 : ℝ) / P * ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), g t‖
      ≤ Real.log P ^ (100 : ℝ) / P * C := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem norm_Iavg_pow_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {j : ℕ} (hj : 1 ≤ j)
    (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) :
    ‖Iavg P (fun t => eC (M / t ^ j))‖ ≤ 16 / Real.log P ^ (900 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hP1 := osc_one_lt hP0 hP
  have hL0 : 0 < Real.log P := by linarith
  have hk : (k : ℝ) ≤ Real.log P ^ (99 : ℝ) := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact this.trans hjL
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hE : 0 < Real.log P ^ (1000 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hE9 : 0 < Real.log P ^ (900 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h1000 : Real.log P ^ (1000 : ℝ) = Real.log P ^ (900 : ℝ) * Real.log P ^ (100 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hδ : 0 ≤ P / Real.log P ^ (100 : ℝ) := by positivity
  have hδP : P / Real.log P ^ (100 : ℝ) ≤ P := div_le_self hP0.le hD1
  have hTpos : 0 < P * Real.log P ^ (1000 : ℝ) / 2 := by positivity
  refine (norm_Iavg_le hP0 hP _ (C := 8 * P ^ 2 / (P * Real.log P ^ (1000 : ℝ) / 2)) ?_).trans ?_
  · have := osc_U hP1.le le_rfl (by linarith : P ≤ P + P / Real.log P ^ (100 : ℝ))
      (by linarith) k 0 M _ hTpos ?_
    · simpa only [zero_div, zero_add] using this
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hp := osc_pow_le hP0 hP hk ht.1 ht.2
      have htk : 0 < t ^ k := pow_pos ht0 k
      unfold oscH
      rw [zero_add, abs_div, abs_mul, abs_of_pos htk, le_div_iff₀ htk]
      have h1 : (k + 1 : ℝ) = |((k : ℝ) + 1)| := by rw [abs_of_nonneg (by positivity)]
      rw [← h1]
      have h2 : |M| ≤ ((k : ℝ) + 1) * |M| := by
        nlinarith [abs_nonneg M, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h3 : P ^ (k + 1) * Real.log P ^ (1000 : ℝ) ≤ |M| := hM
      have h4 : P * Real.log P ^ (1000 : ℝ) / 2 * t ^ k ≤
          P * Real.log P ^ (1000 : ℝ) / 2 * (2 * P ^ k) :=
        mul_le_mul_of_nonneg_left hp hTpos.le
      have h5 : P * Real.log P ^ (1000 : ℝ) / 2 * (2 * P ^ k) =
          P ^ (k + 1) * Real.log P ^ (1000 : ℝ) := by ring
      linarith
  · have : 8 * P ^ 2 / (P * Real.log P ^ (1000 : ℝ) / 2) * Real.log P ^ (100 : ℝ) / P =
        16 / Real.log P ^ (900 : ℝ) := by
      rw [h1000]; field_simp; ring
    rw [this]

theorem norm_Iavg_two_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {j : ℕ} (hj : 2 ≤ j)
    (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) (A : ℝ) {M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) :
    ‖Iavg P (fun t => eC (A / t + M / t ^ j))‖ ≤ 40 / Real.log P ^ (400 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hP1 := osc_one_lt hP0 hP
  have hL0 : 0 < Real.log P := by linarith
  have hjL' : ((k + 1 : ℕ) : ℝ) ≤ Real.log P ^ (99 : ℝ) := hjL
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hE : 0 < Real.log P ^ (1000 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hE5 : 0 < Real.log P ^ (500 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hE4 : 0 < Real.log P ^ (400 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h1000 : Real.log P ^ (1000 : ℝ) = Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have h500 : Real.log P ^ (500 : ℝ) = Real.log P ^ (400 : ℝ) * Real.log P ^ (100 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hδ : 0 ≤ P / Real.log P ^ (100 : ℝ) := by positivity
  have hδP : P / Real.log P ^ (100 : ℝ) ≤ P := div_le_self hP0.le hD1
  have hμ : 0 < Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ) := by positivity
  have hT : 0 < P * Real.log P ^ (500 : ℝ) := by positivity
  refine (norm_Iavg_le hP0 hP _ (C := 16 * P ^ 2 / (P * Real.log P ^ (500 : ℝ)) +
    4 * (P * Real.log P ^ (500 : ℝ)) /
      (Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ))) ?_).trans ?_
  · refine osc_cut hP1.le le_rfl (by linarith) (by linarith) k A M _ _ hT hμ ?_

    have key : ∀ t ∈ Icc P (P + P / Real.log P ^ (100 : ℝ)),
        Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ) * t ^ (k + 1) ≤
          ((k : ℝ) + 1) * k * |M| := by
      intro t ht
      have hp := osc_pow_le hP0 hP hjL' ht.1 ht.2
      have h2 : (2 : ℝ) ≤ ((k : ℝ) + 1) * k := by nlinarith
      rw [← h1000]
      have h3 : Real.log P ^ (1000 : ℝ) * t ^ (k + 1) ≤
          Real.log P ^ (1000 : ℝ) * (2 * P ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hp hE.le
      nlinarith [abs_nonneg M, pow_pos hP0 (k + 1)]
    rcases le_or_gt 0 M with hM0 | hM0
    · right
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have := key t ht
      rw [abs_of_nonneg hM0] at this
      unfold oscH'
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (pow_pos ht0 _)]
      linarith
    · left
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have := key t ht
      rw [abs_of_neg hM0] at this
      unfold oscH'
      have e : -(((k : ℝ) + 1) * k * M) / t ^ (k + 1) = (((k : ℝ) + 1) * k * -M) / t ^ (k + 1) := by
        ring
      rw [e, le_div_iff₀ (pow_pos ht0 _)]
      linarith
  · have : (16 * P ^ 2 / (P * Real.log P ^ (500 : ℝ)) +
        4 * (P * Real.log P ^ (500 : ℝ)) / (Real.log P ^ (500 : ℝ) * Real.log P ^ (500 : ℝ))) *
          Real.log P ^ (100 : ℝ) / P = 20 / Real.log P ^ (400 : ℝ) := by
      rw [h500]; field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) hE4.le

theorem norm_Iavg_sub_one_le {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) (K : ℝ) :
    ‖Iavg P (fun t => eC (K / t)) - 1‖ ≤ 7 * |K| / P := by
  have hL0 : 0 < Real.log P := by linarith
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hδ : 0 < P / Real.log P ^ (100 : ℝ) := by positivity
  have hcont : ∀ x ∈ Icc P (P + P / Real.log P ^ (100 : ℝ)), 0 < x := fun x hx => by
    linarith [hx.1]
  have hint : IntervalIntegrable (fun t => eC (K / t)) volume P
      (P + P / Real.log P ^ (100 : ℝ)) := by
    have := osc_integrable 0 K 0 (x := P) (y := P + P / Real.log P ^ (100 : ℝ)) hP0
      (by linarith)
    simpa using this
  have h1 : Iavg P (fun t => eC (K / t)) - 1 =
      ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ *
        ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), (eC (K / t) - 1) := by
    unfold Iavg
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    have hne : ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    simp only [add_sub_cancel_left, mul_sub]
    rw [Complex.real_smul, mul_one]
    field_simp
  rw [h1, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => eC (K / t) - 1) (a := P) (b := P + P / Real.log P ^ (100 : ℝ))
    (C := 7 * |K| / P) (by
      intro x hx
      have hx' : P < x := by rw [uIoc_of_le (by linarith)] at hx; exact hx.1
      have hx0 : 0 < x := by linarith
      have h2 : ‖eC (K / x) - 1‖ ≤ 2 * π * |K / x| := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * (K / x))
        have e : eC (K / x) = Complex.exp (Complex.I * ((2 * π * (K / x) : ℝ) : ℂ)) := by
          rw [eC]; push_cast; ring_nf
        rw [e]
        refine this.trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have h3 : |K / x| ≤ |K| / P := by
        rw [abs_div, abs_of_pos hx0]
        exact div_le_div_of_nonneg_left (abs_nonneg K) hP0 hx'.le
      have h4 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
      calc ‖eC (K / x) - 1‖ ≤ 2 * π * |K / x| := h2
        _ ≤ 7 * (|K| / P) := by
          apply mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
        _ = 7 * |K| / P := by ring)
  have hb' : ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), (eC (K / t) - 1)‖ ≤
      7 * |K| / P * (P / Real.log P ^ (100 : ℝ)) := by
    have e : P + P / Real.log P ^ (100 : ℝ) - P = P / Real.log P ^ (100 : ℝ) := by ring
    rw [e, abs_of_pos hδ] at hb
    exact hb
  calc (P / Real.log P ^ (100 : ℝ))⁻¹ *
        ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), (eC (K / t) - 1)‖
      ≤ (P / Real.log P ^ (100 : ℝ))⁻¹ * (7 * |K| / P * (P / Real.log P ^ (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = 7 * |K| / P := by field_simp

end Singmaster

end
