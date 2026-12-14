import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Pack
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Scale
import Conjectures.Goldbach.Ogp03IntervalBoth

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


open ChowlaPoolTypeI ASingle

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, Ogp03IntervalBoth. Apply either orientation
only when its controlled coefficient actually has the large-prime law.
-/

variable {z : Params} {H q h a T b k k' : ℕ} {A K : ℝ} {f g : ℕ → ℂ}

lemma nz_sum {V : Finset ℕ} (ha : 1 ≤ a) (hv : V ⊆ ap a T q b)
    (f g : ℕ → ℂ) (h : ℕ) :
    (∑ n ∈ V, f n * g (n+h)) = ∑ n ∈ V, nz f n * nz g (n+h) := by
  refine sum_congr rfl fun n hn => ?_
  have hx := ha.trans (mem_Ico.mp (mem_filter.mp (hv hn)).1).1
  rw [nz_eq hx,nz_eq (show 0 < n+h by omega)]

lemma cancel (hr : Progress z.κ K A H k k') (hfit : Fit z H)
    (hd0 : 0 < z.δ) (hd1 : z.δ < 1) (hed : z.κ ≤ z.δ)
    (hK : 0 < K) (hA : 1 ≤ A)
    (ha : 1 ≤ a) (hend : a+T+h ≤ H) (hh : 1 ≤ h) (hd : h ∣ H)
    (hh' : (h:ℝ) ≤ z.L^K) (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ z.L^K)
    (hz : h ≤ bigZ z.κ H ∧ ∀ j < poolB z.κ H, ∀ p ∈ poolH z.κ H j, p ≤ bigZ z.κ H)
    (ht : (H:ℝ)/z.L^A ≤ budget z T q)
    (hf : Raw f) (hg : Raw g) (hf1 : f 1 = 1) (hg1 : g 1 = 1) :
    ‖∑ n ∈ ap a T q b, f n*g (n+h)‖ ≤ 4*budget z T q +
      ‖∑ n ∈ remnant z a T q b h H k k' f g, f n*g (n+h)‖ := by
  have hl := hfit.hl
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hl) hfit.lH hK.le
  have hw := hr a T q b h ha hend hh hd (hh'.trans hpow) hq (hq'.trans hpow)
  have hc : 2 * ((H:ℝ)/(Real.log H)^A) ≤ 2*budget z T q := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ ht) (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _)
      (Real.rpow_le_rpow (zero_le_one.trans hl) hfit.lH (zero_le_one.trans hA))
  have hnn : 0 ≤ 2*budget z T q := by unfold budget; positivity
  have hu (u : ℕ → ℂ) (hU : Bdd (nz u)) (hM : z.forced u) :
      Uniform (bigZ z.κ H) h (nz u) :=
    factors hU (Large.matches hM hl hfit.lH hd1 hed hd0) hz.1
  let S := ap a T q b
  let P := skip z g H k
  let Q := fun n => skip z f H k' (n+h)
  let U := S.filter (fun n => ¬ P n)
  let F := fun n => f n * g (n+h)
  have hmain : ‖∑ n ∈ S.filter P, F n‖ ≤ 2*budget z T q := by
    by_cases hm : z.forced g
    · unfold F
      rw [nz_sum ha (show S.filter P ⊆ ap a T q b from filter_subset _ _)]
      have he : S.filter P = S.filter (Typical z.κ H k) := by ext; simp [P,skip,hm]
      rw [he]
      exact (hw _ _ (hu g (hg.extend hg1) hm) (hf.extend hf1)).1.trans hc
    simpa [P,skip,hm] using hnn
  have hnext : ‖∑ n ∈ U.filter Q, F n‖ ≤ 2*budget z T q := by
    by_cases hm : z.forced f
    · have hf' := hu f (hf.extend hf1) hm
      let V := S.filter fun n => Typical z.κ H k' (n+h)
      have he : U.filter Q = V.filter (fun n => ¬ P n) := by
        ext n
        simp only [U,V,Q,skip,hm,true_and,mem_filter,and_right_comm]
      unfold F
      rw [he,nz_sum ha (show V.filter (fun n => ¬ P n) ⊆ ap a T q b from
        (filter_subset _ _).trans (filter_subset _ _))]
      by_cases hm' : z.forced g
      · have heq : (∑ n ∈ V.filter (fun n => ¬ P n), nz f n * nz g (n+h)) =
            ∑ n ∈ V, missed z.κ H k (nz f) n * nz g (n+h) := by
          rw [sum_filter]
          simp only [P,skip,hm',true_and,missed,ite_mul,zero_mul]
        rw [heq]
        exact (hw _ _ (uniform_missed hd hz.2 hf' k) (hg.extend hg1)).2.trans hc
      have hV : V.filter (fun n => ¬ P n) = V := by ext; simp [P,skip,hm']
      rw [hV]
      exact (hw _ _ hf' (hg.extend hg1)).2.trans hc
    simpa [Q,skip,hm] using hnn
  change ‖∑ n ∈ S, F n‖ ≤ 4*budget z T q + ‖∑ n ∈ U.filter (fun n => ¬ Q n), F n‖
  rw [← sum_filter_add_sum_filter_not S P]
  refine (norm_add_le _ _).trans ?_
  change _ + ‖∑ n ∈ U, F n‖ ≤ _
  rw [← sum_filter_add_sum_filter_not U Q]
  exact (add_le_add hmain ((norm_add_le _ _).trans (add_le_add hnext le_rfl))).trans_eq
    (by ring)
end Ogp.Amp
