import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRoughAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRoughSums
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.RoughBjsAux

/-!
# Mertens, PNT, Rough-Number, and Singular-Series Building Blocks for Chen (1978)

Re-exports `MertensAndRoughAux`, `MertensAndRoughSums`, and `RoughBjsAux`, and completes
the Zero-ODE sharp rough-number upper bound `roughCount_le_sharp` (`C_om = 0.575`, `u ≥ 7/4`).
-/

namespace Chen1978

open Filter MeasureTheory Topology Finset
open scoped BigOperators Classical

/-! ### 3. Elementary Numerical Bounds and Sharp `0.575` Bound for `u ≥ 7 / 4` -/

private lemma log_one_add_le_pade {w : ℝ} (hw : 0 ≤ w) :
    Real.log (1 + w) ≤ w * (6 + w) / (6 + 4 * w) := by
  let f : ℝ → ℝ := fun t => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) w,
      HasDerivAt f (4 * t ^ 3 / ((6 + 4 * t) ^ 2 * (1 + t))) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1t : 1 + t ≠ 0 := by linarith
    have h64 : 6 + 4 * t ≠ 0 := by linarith
    have hnum : HasDerivAt (fun s : ℝ => s * (6 + s)) (1 * (6 + t) + t * (0 + 1)) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_const t (6 : ℝ)).add (hasDerivAt_id t))
    have hden : HasDerivAt (fun s : ℝ => 6 + 4 * s) (0 + 4 * 1) t :=
      (hasDerivAt_const t (6 : ℝ)).add ((hasDerivAt_id t).const_mul 4)
    have hq := hnum.div hden h64
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * (0 + 1)) t :=
      (Real.hasDerivAt_log h1t).comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
    convert hq.sub hlog using 1
    field_simp
    ring
  have hf_cont : ContinuousOn f (Set.Icc 0 w) := fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 w)) := fun t ht =>
    (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hf_nn : ∀ t ∈ interior (Set.Icc 0 w), 0 ≤ deriv f t := fun t ht => by
    have ht' := interior_subset ht
    rw [(hf_deriv t ht').deriv]
    have ht0 : 0 ≤ t := ht'.1
    positivity
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 w) hf_cont hf_diff hf_nn
  have hle := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at hle hf0
  linarith

private lemma log_three_div_two_lt : Real.log (3 / 2 : ℝ) < 4055 / 10000 := by
  have hexp : (3 / 2 : ℝ) < Real.exp (4055 / 10000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4055 / 10000) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  calc Real.log (3 / 2 : ℝ) < Real.log (Real.exp (4055 / 10000)) := Real.log_lt_log (by norm_num) hexp
    _ = 4055 / 10000 := Real.log_exp _

private lemma log_five_div_three_gt : (5107 / 10000 : ℝ) < Real.log (5 / 3 : ℝ) := by
  have hexp : Real.exp (5107 / 10000) < 5 / 3 := by
    have hbd := Real.exp_bound (x := (5107 / 10000 : ℝ)) (by norm_num) (by decide : 0 < 6)
    have hle := (abs_le.mp hbd).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hle
    linarith
  calc (5107 / 10000 : ℝ) = Real.log (Real.exp (5107 / 10000)) := (Real.log_exp _).symm
    _ < Real.log (5 / 3 : ℝ) := Real.log_lt_log (Real.exp_pos _) hexp

private lemma log_176_div_100_lt : Real.log (176 / 100 : ℝ) < 5654 / 10000 := by
  have hexp : (176 / 100 : ℝ) < Real.exp (5654 / 10000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5654 / 10000) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  calc Real.log (176 / 100 : ℝ) < Real.log (Real.exp (5654 / 10000)) := Real.log_lt_log (by norm_num) hexp
    _ = 5654 / 10000 := Real.log_exp _

private lemma one_add_log_sub_one_div_le {u : ℝ} (hu : 2 ≤ u) :
    (1 + Real.log (u - 1)) / u ≤ 5682 / 10000 := by
  have hu1_pos : 0 < u - 1 := by linarith
  have hlog : Real.log ((u - 1) / (176 / 100)) ≤ (u - 1) / (176 / 100) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hu1_pos.ne' (by norm_num)] at hlog
  have h176 := log_176_div_100_lt
  rw [div_le_iff₀ (by linarith : 0 < u)]
  linarith

private lemma u_f_eq_log_sub_one {r : ℝ} (hr2 : 2 ≤ r) (hr3 : r ≤ 3) :
    BjsBridge.u_f r = Real.log (r - 1) := by
  have hI := BjsBridge.u_f_integral_eq (a := 2) le_rfl hr2
  rw [BjsBridge.u_f_le_two le_rfl, sub_zero] at hI
  rw [hI]
  have hcongr : ∫ t in (2 : ℝ)..r, BjsBridge.u_F (t - 1) / (t - 1) =
      ∫ t in (2 : ℝ)..r, (1 : ℝ) / (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hr2] at ht
    rw [BjsBridge.u_F_on_zero_three (by linarith [ht.1]) (by linarith [ht.2])]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) r, HasDerivAt (fun s : ℝ => Real.log (s - 1)) ((1 : ℝ) / (t - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hr2] at ht
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    exact ((hasDerivAt_id t).sub_const (1 : ℝ)).log ht1
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t - 1)) volume 2 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr2]
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun t ht => by
      show t - 1 ≠ 0; linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma u_F_four_le : BjsBridge.u_F 4 ≤ 11484 / 10000 := by
  have hI := BjsBridge.u_F_integral_eq (a := 3) (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)
  rw [BjsBridge.u_F_on_zero_three (by norm_num) le_rfl] at hI
  have hcongr : ∫ t in (3 : ℝ)..4, BjsBridge.u_f (t - 1) / (t - 1) =
      ∫ t in (3 : ℝ)..4, Real.log (t - 2) / (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    rw [u_f_eq_log_sub_one (by linarith [ht.1]) (by linarith [ht.2])]
    ring_nf
  let g : ℝ → ℝ := fun t => 1 / 4 - (27 / 8) / (t - 3 / 2) + 4 / (t - 1)
  have hi1 : IntervalIntegrable (fun t : ℝ => Real.log (t - 2) / (t - 1)) volume 3 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)]
    have hlog : ContinuousOn (fun t : ℝ => Real.log (t - 2)) (Set.Icc 3 4) :=
      Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) fun t ht => by
        show t - 2 ≠ 0; linarith [ht.1]
    exact hlog.div (continuousOn_id.sub continuousOn_const) fun t ht => by linarith [ht.1]
  have hi2 : IntervalIntegrable g volume 3 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)]
    have h1 : ContinuousOn (fun t : ℝ => (27 / 8 : ℝ) / (t - 3 / 2)) (Set.Icc 3 4) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun t ht => by
        show t - 3 / 2 ≠ 0; linarith [ht.1]
    have h2 : ContinuousOn (fun t : ℝ => (4 : ℝ) / (t - 1)) (Set.Icc 3 4) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun t ht => by
        show t - 1 ≠ 0; linarith [ht.1]
    exact (continuousOn_const.sub h1).add h2
  have hmono : ∫ t in (3 : ℝ)..4, Real.log (t - 2) / (t - 1) ≤ ∫ t in (3 : ℝ)..4, g t := by
    refine intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 fun t ht => ?_
    have hpade := log_one_add_le_pade (w := t - 3) (by linarith [ht.1])
    have h1w : 1 + (t - 3) = t - 2 := by ring
    rw [h1w] at hpade
    have hdiv := div_le_div_of_nonneg_right hpade (by linarith [ht.1] : 0 ≤ t - 1)
    refine hdiv.trans_eq ?_
    dsimp only [g]
    have h1 : t - 1 ≠ 0 := by linarith [ht.1]
    have h2 : t - 3 / 2 ≠ 0 := by linarith [ht.1]
    have h3' : 6 + 4 * (t - 3) = 4 * (t - 3 / 2) := by ring
    rw [h3']
    apply mul_right_cancel₀ (mul_ne_zero h1 h2)
    have ha : (t - 3) * (6 + (t - 3)) / (4 * (t - 3 / 2)) / (t - 1) * ((t - 1) * (t - 3 / 2)) =
        (t - 3) * (6 + (t - 3)) / 4 := by
      rw [← mul_assoc, div_mul_cancel₀ _ h1, ← div_div, div_mul_cancel₀ _ h2]
    have hb : (1 / 4 - 27 / 8 / (t - 3 / 2) + 4 / (t - 1)) * ((t - 1) * (t - 3 / 2)) =
        (1 / 4) * ((t - 1) * (t - 3 / 2)) - (27 / 8) * (t - 1) + 4 * (t - 3 / 2) := by
      rw [add_mul, sub_mul]
      have hb1 : 27 / 8 / (t - 3 / 2) * ((t - 1) * (t - 3 / 2)) = 27 / 8 * (t - 1) := by
        rw [mul_comm (t - 1), ← mul_assoc, div_mul_cancel₀ _ h2]
      have hb2 : 4 / (t - 1) * ((t - 1) * (t - 3 / 2)) = 4 * (t - 3 / 2) := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1]
      rw [hb1, hb2]
    rw [ha, hb]; ring
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) 4,
      HasDerivAt (fun s : ℝ => s / 4 - (27 / 8) * Real.log (s - 3 / 2) + 4 * Real.log (s - 1)) (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    have h1 : t - 3 / 2 ≠ 0 := by linarith [ht.1]
    have h2 : t - 1 ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := by simpa using (hasDerivAt_id t).div_const 4
    have hd2 : HasDerivAt (fun s : ℝ => (27 / 8 : ℝ) * Real.log (s - 3 / 2))
        ((27 / 8 : ℝ) * (1 / (t - 3 / 2))) t :=
      (((hasDerivAt_id t).sub_const (3 / 2 : ℝ)).log h1).const_mul (27 / 8 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ => (4 : ℝ) * Real.log (s - 1))
        ((4 : ℝ) * (1 / (t - 1))) t :=
      (((hasDerivAt_id t).sub_const (1 : ℝ)).log h2).const_mul (4 : ℝ)
    exact ((hd1.sub hd2).add hd3).congr_deriv (by dsimp only [g]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi2
  have hval : ∫ t in (3 : ℝ)..4, g t = 1 / 4 - (27 / 8) * Real.log (5 / 3) + 4 * Real.log (3 / 2) := by
    rw [hftc]
    have h53 : Real.log ((4 : ℝ) - 3 / 2) - Real.log ((3 : ℝ) - 3 / 2) = Real.log (5 / 3) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have h32 : Real.log ((4 : ℝ) - 1) - Real.log ((3 : ℝ) - 1) = Real.log (3 / 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlt1 := log_three_div_two_lt
  have hgt2 := log_five_div_three_gt
  linarith

private lemma roughCount_case2_decomp {x y : ℝ} (hy : 2 ≤ y) (hxy : x ≤ y ^ (3 : ℝ)) :
    roughCount x y ≤ 2 + primeCount x +
      ∑ p ∈ (Finset.Icc (Nat.ceil y) (Nat.floor (Real.sqrt x))).filter Nat.Prime,
        primeCount (x / (p : ℝ)) := by
  by_cases hx_nn : 0 ≤ x
  swap
  · push Not at hx_nn
    have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    unfold roughCount; rw [hfl]; simp
    have h1 := primeCount_nonneg x
    have h2 : 0 ≤ ∑ p ∈ (Finset.Icc (Nat.ceil y) (Nat.floor (Real.sqrt x))).filter Nat.Prime,
        primeCount (x / (p : ℝ)) := Finset.sum_nonneg fun _ _ => primeCount_nonneg _
    linarith
  unfold roughCount
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → y ≤ (p : ℝ))
  set P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  set Pr := (Finset.Icc (Nat.ceil y) (Nat.floor (Real.sqrt x))).filter Nat.Prime
  set Semi := Pr.sigma fun p => (Finset.Icc 1 ⌊x / (p : ℝ)⌋₊).filter Nat.Prime
  set S_semi := S.filter (fun n => n ≠ 1 ∧ ¬ n.Prime ∧ n ≠ ⌊x⌋₊)
  have hsplit : S ⊆ (P ∪ {1, ⌊x⌋₊}) ∪ S_semi := by
    intro n hn
    by_cases h1 : n = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h1]))
    · by_cases hp : n.Prime
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hp⟩))
      · by_cases hfl : n = ⌊x⌋₊
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hfl]))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h1, hp, hfl⟩)
  have hsemi_card : S_semi.card ≤ Semi.card := by
    refine Finset.card_le_card_of_injOn (fun n => (⟨n.minFac, n / n.minFac⟩ : (p : ℕ) × ℕ)) ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hn1, hnp, hnfl⟩
      rcases Finset.mem_filter.mp hnS with ⟨hI, hrough⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn_ge1, hn_le⟩
      have hn2 : 2 ≤ n := by omega
      have hpP : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hpsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hp_ge_y : y ≤ (n.minFac : ℝ) :=
        hrough n.minFac (Nat.mem_primeFactors.mpr ⟨hpP, hpdvd, by omega⟩)
      have hp_le_sqrt : n.minFac ≤ ⌊Real.sqrt x⌋₊ := by
        refine Nat.le_floor (Real.le_sqrt_of_sq_le ?_)
        rw [sq]
        exact (by exact_mod_cast hpsq : (n.minFac : ℝ) * (n.minFac : ℝ) ≤ (n : ℝ)).trans
          ((by exact_mod_cast hn_le : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_nn))
      have hm_eq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hpdvd
      have hm_ge2 : 2 ≤ n / n.minFac := by
        have : n.minFac ≤ n / n.minFac := by
          have := Nat.le_div_iff_mul_le hpP.pos |>.mpr hpsq
          exact this
        have := hpP.two_le; omega
      have hm_prime : (n / n.minFac).Prime := by
        by_contra hm_np
        have hqP : (n / n.minFac).minFac.Prime := Nat.minFac_prime (by omega)
        have hqdvd : (n / n.minFac).minFac ∣ n / n.minFac := Nat.minFac_dvd _
        have hqsq : (n / n.minFac).minFac * (n / n.minFac).minFac ≤ n / n.minFac := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega) hm_np
        have hq_ge_y : y ≤ ((n / n.minFac).minFac : ℝ) :=
          hrough _ (Nat.mem_primeFactors.mpr ⟨hqP, dvd_trans hqdvd (Nat.div_dvd_of_dvd hpdvd), by omega⟩)
        have hcub : y ^ (3 : ℝ) ≤ (n : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h1 : y ^ 3 ≤ (n.minFac : ℝ) * ((n / n.minFac).minFac : ℝ) * ((n / n.minFac).minFac : ℝ) := by
            have hy0 : 0 ≤ y := by linarith
            have hp0 : (0 : ℝ) ≤ (n.minFac : ℝ) := by linarith
            have hq0 : (0 : ℝ) ≤ ((n / n.minFac).minFac : ℝ) := by linarith
            calc y ^ 3 = y * y * y := by ring
              _ ≤ (n.minFac : ℝ) * ((n / n.minFac).minFac : ℝ) * ((n / n.minFac).minFac : ℝ) :=
                mul_le_mul (mul_le_mul hp_ge_y hq_ge_y hy0 hp0) hq_ge_y hy0 (mul_nonneg hp0 hq0)
          have h2 : n.minFac * ((n / n.minFac).minFac * (n / n.minFac).minFac) ≤ n := by
            calc n.minFac * ((n / n.minFac).minFac * (n / n.minFac).minFac)
                ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_left _ hqsq
              _ = n := hm_eq
          have h2R : (n.minFac : ℝ) * ((n / n.minFac).minFac : ℝ) * ((n / n.minFac).minFac : ℝ) ≤ (n : ℝ) := by
            have : ((n.minFac * ((n / n.minFac).minFac * (n / n.minFac).minFac) : ℕ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast h2
            push_cast at this; linarith
          exact h1.trans h2R
        have hn_le_x : (n : ℝ) ≤ x :=
          (by exact_mod_cast hn_le : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_nn)
        have hnx_eq : (n : ℝ) = x := le_antisymm hn_le_x (hxy.trans hcub)
        exact hnfl (by rw [← hnx_eq, Nat.floor_natCast])
      have hm_le : n / n.minFac ≤ ⌊x / (n.minFac : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by exact_mod_cast hpP.pos)]
        have h1 : ((n / n.minFac : ℕ) : ℝ) * (n.minFac : ℝ) = (n : ℝ) := by
          rw [mul_comm, ← Nat.cast_mul, hm_eq]
        rw [h1]
        exact (by exact_mod_cast hn_le : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_nn)
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hp_ge_y, hp_le_sqrt⟩, hpP⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_trans (by decide) hm_ge2, hm_le⟩, hm_prime⟩⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : n₁.minFac = n₂.minFac := congrArg Sigma.fst heq
      have h2 : n₁ / n₁.minFac = n₂ / n₂.minFac := by
        have := Sigma.ext_iff.mp heq
        simpa [h1] using this.2
      calc n₁ = n₁.minFac * (n₁ / n₁.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n₁)).symm
        _ = n₂.minFac * (n₂ / n₂.minFac) := by rw [h2, h1]
        _ = n₂ := Nat.mul_div_cancel' (Nat.minFac_dvd n₂)
  have hcard : S.card ≤ P.card + 2 + Semi.card := by
    calc S.card ≤ ((P ∪ {1, ⌊x⌋₊}) ∪ S_semi).card := Finset.card_le_card hsplit
      _ ≤ (P ∪ {1, ⌊x⌋₊}).card + S_semi.card := Finset.card_union_le _ _
      _ ≤ (P.card + ({1, ⌊x⌋₊} : Finset ℕ).card) + Semi.card :=
          Nat.add_le_add (Finset.card_union_le _ _) hsemi_card
      _ ≤ P.card + 2 + Semi.card := Nat.add_le_add_right (Nat.add_le_add_left Finset.card_le_two _) _
  have hSemi_eq : (Semi.card : ℝ) = ∑ p ∈ Pr, primeCount (x / (p : ℝ)) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    rfl
  have hR : (S.card : ℝ) ≤ (P.card : ℝ) + 2 + (Semi.card : ℝ) := by exact_mod_cast hcard
  rw [hSemi_eq] at hR
  change (S.card : ℝ) ≤ 2 + (P.card : ℝ) + ∑ p ∈ Pr, primeCount (x / (p : ℝ))
  linarith

private lemma integral_one_div_t_mul_u_sub_t {u : ℝ} (hu : 2 < u) :
    ∫ t in (1 : ℝ)..(u / 2), 1 / (t * (u - t)) = Real.log (u - 1) / u := by
  have hu0 : u ≠ 0 := by linarith
  have h1u : (1 : ℝ) ≤ u / 2 := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (u / 2),
      HasDerivAt (fun s : ℝ => (Real.log s - Real.log (u - s)) / u) (1 / (t * (u - t))) t := by
    intro t ht
    rw [Set.uIcc_of_le h1u] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hut : u - t ≠ 0 := by linarith [ht.2]
    have h1 := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun s : ℝ => Real.log (u - s)) ((u - t)⁻¹ * (0 - 1)) t :=
      (Real.hasDerivAt_log hut).comp t ((hasDerivAt_const t u).sub (hasDerivAt_id t))
    convert (h1.sub h2).div_const u using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * (u - t))) volume 1 (u / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h1u]
    exact continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun t ht => mul_ne_zero (by show t ≠ 0; linarith [ht.1]) (by show u - t ≠ 0; linarith [ht.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hu2 : u - u / 2 = u / 2 := by ring
  rw [hu2]
  simp only [Real.log_one, sub_self, zero_div, zero_sub, neg_div, sub_neg_eq_add, zero_add]

private lemma primeBinY_case2_sum_le {y u : ℝ} (hy : 2 ≤ y) (hu2 : 2 < u) (hu3 : u ≤ 3)
    (M : ℕ) (hM : 0 < M) (hMge : (1000 : ℝ) ≤ (M : ℝ))
    (hmert : 2 * (ChenMertens.mertensC + 1) / Real.log y ≤ 1 / (4000 * (M : ℝ))) :
    ∑ p ∈ primeBinY y 1 (u / 2), 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) ≤
      Real.log (u - 1) / u + 1 / 2000 := by
  have hy_gt1 : 1 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set h : ℝ := (u / 2 - 1) / (M : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (by linarith) hMpos.le
  have hh_le : h ≤ 1 / 2000 := by
    dsimp only [h]
    rw [div_le_div_iff₀ hMpos (by norm_num)]
    linarith
  let t : ℕ → ℝ := fun j => 1 + (j : ℝ) * h
  have ht0 : t 0 = 1 := by simp [t]
  have htM : t M = u / 2 := by
    dsimp only [t, h]; field_simp [hMpos.ne']; ring
  have ht_step : ∀ j : ℕ, t j ≤ t (j + 1) := fun j => by dsimp only [t]; push_cast; linarith
  have ht_ge1 : ∀ j : ℕ, 1 ≤ t j := fun j => by dsimp only [t]; exact le_add_of_nonneg_right (by positivity)
  have ht_le_u2 : ∀ j ≤ M, t j ≤ u / 2 := fun j hj => by
    rw [← htM]; dsimp only [t]
    have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hjR hh_nn)
  have hbin_part := primeBinY_sum_partition hy_gt1 ht_step
    (fun p => 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y))) M
  rw [ht0, htM] at hbin_part
  have hbin_bound : ∑ p ∈ primeBinY y 1 (u / 2), 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) ≤
      (∑ j ∈ Finset.range M, (1 / (u - t (j + 1))) * Real.log (t (j + 1) / t j)) + 1 / 4000 := by
    rw [hbin_part]
    have h1 : ∑ j ∈ Finset.range M, ∑ p ∈ primeBinY y (t j) (t (j + 1)),
          1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) ≤
        ∑ j ∈ Finset.range M, ((1 / (u - t (j + 1))) * Real.log (t (j + 1) / t j) + 1 / (4000 * (M : ℝ))) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      have ht1_le : t (j + 1) ≤ u / 2 := ht_le_u2 (j + 1) hjM
      have hut1_ge1 : 1 ≤ u - t (j + 1) := by linarith
      have hstep1 : ∑ p ∈ primeBinY y (t j) (t (j + 1)),
            1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) ≤
          (1 / (u - t (j + 1))) * ∑ p ∈ primeBinY y (t j) (t (j + 1)), (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeBinY_iff.mp hp).1.pos
        have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hy_gt1 hp
        rw [one_div_mul_one_div, mul_comm (u - t (j + 1)) (p : ℝ)]
        exact one_div_le_one_div_of_le (mul_pos hp_pos (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith [hlogp.2]) hp_pos.le)
      have hYtj : 2 ≤ y ^ t j := by
        calc (2 : ℝ) ≤ y := hy
          _ = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ ≤ y ^ t j := Real.rpow_le_rpow_of_exponent_le hy_gt1.le (ht_ge1 j)
      have hmb := (abs_le.mp (primeBinY_recip_sub_log_bound hy_gt1 (by linarith [ht_ge1 j]) (ht_step j) hYtj)).2
      have hmono : 2 * (ChenMertens.mertensC + 1) / (t j * Real.log y) ≤
          2 * (ChenMertens.mertensC + 1) / Real.log y :=
        div_le_div_of_nonneg_left (by linarith [ChenMertens.mertensC_pos]) hlog_y_pos
          (le_mul_of_one_le_left hlog_y_pos.le (ht_ge1 j))
      have hsum_le : ∑ p ∈ primeBinY y (t j) (t (j + 1)), (1 : ℝ) / (p : ℝ) ≤
          Real.log (t (j + 1) / t j) + 1 / (4000 * (M : ℝ)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (by linarith : 0 ≤ u - t (j + 1)))
      have hinv1 : (1 / (u - t (j + 1))) * (1 / (4000 * (M : ℝ))) ≤ 1 / (4000 * (M : ℝ)) := by
        have : 1 / (u - t (j + 1)) ≤ 1 := by rw [div_le_one (by linarith)]; exact hut1_ge1
        exact mul_le_of_le_one_left (by positivity) this
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hMcan : (M : ℝ) * (1 / (4000 * (M : ℝ))) = 1 / 4000 := by
      field_simp [hMpos.ne']
    linarith
  have hriemann_le : ∑ j ∈ Finset.range M, (1 / (u - t (j + 1))) * Real.log (t (j + 1) / t j) ≤
      Real.log (u - 1) / u + 1 / 4000 := by
    have hint_part := intervalIntegral_sum_partition_1978 (t := t) (g := fun s : ℝ => 1 / (s * (u - s))) M
      (fun j hj => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (ht_step j)]
        exact continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
          fun s hs => mul_ne_zero (by show s ≠ 0; linarith [ht_ge1 j, hs.1])
            (by show u - s ≠ 0; linarith [ht_le_u2 (j + 1) hj, hs.2]))
    rw [ht0, htM, integral_one_div_t_mul_u_sub_t hu2] at hint_part
    have hdiff_le : (∑ j ∈ Finset.range M, (1 / (u - t (j + 1))) * Real.log (t (j + 1) / t j)) -
        Real.log (u - 1) / u ≤ h * Real.log (u / 2) := by
      rw [hint_part, ← Finset.sum_sub_distrib]
      calc ∑ j ∈ Finset.range M,
              ((1 / (u - t (j + 1))) * Real.log (t (j + 1) / t j) -
                ∫ s in (t j)..(t (j + 1)), 1 / (s * (u - s)))
          ≤ ∑ j ∈ Finset.range M, h * Real.log (t (j + 1) / t j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjM : j < M := Finset.mem_range.mp hj
            have htj_pos : 0 < t j := by linarith [ht_ge1 j]
            have ht1_le : t (j + 1) ≤ u / 2 := ht_le_u2 (j + 1) hjM
            have hlog_int := integral_one_div_eq_log_div_1978 htj_pos (ht_step j)
            have hi1 : IntervalIntegrable (fun s : ℝ => (1 / (u - t (j + 1))) * ((1 : ℝ) / s)) volume (t j) (t (j + 1)) := by
              refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun s hs => ?_)).intervalIntegrable
              rw [Set.uIcc_of_le (ht_step j)] at hs; show s ≠ 0; linarith [htj_pos, hs.1]
            have hi2 : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / (s * (u - s))) volume (t j) (t (j + 1)) := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le (ht_step j)]
              exact continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
                fun s hs => mul_ne_zero (by show s ≠ 0; linarith [htj_pos, hs.1])
                  (by show u - s ≠ 0; linarith [ht1_le, hs.2])
            have hi3 : IntervalIntegrable (fun s : ℝ => h * ((1 : ℝ) / s)) volume (t j) (t (j + 1)) := by
              refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun s hs => ?_)).intervalIntegrable
              rw [Set.uIcc_of_le (ht_step j)] at hs; show s ≠ 0; linarith [htj_pos, hs.1]
            have hrew1 : (1 / (u - t (j + 1))) * Real.log (t (j + 1) / t j) =
                ∫ s in (t j)..(t (j + 1)), (1 / (u - t (j + 1))) * ((1 : ℝ) / s) := by
              rw [intervalIntegral.integral_const_mul, hlog_int]
            rw [hrew1, ← intervalIntegral.integral_sub hi1 hi2]
            calc ∫ s in (t j)..(t (j + 1)), ((1 / (u - t (j + 1))) * ((1 : ℝ) / s) - 1 / (s * (u - s)))
                ≤ ∫ s in (t j)..(t (j + 1)), h * ((1 : ℝ) / s) := by
                  refine intervalIntegral.integral_mono_on (ht_step j) (hi1.sub hi2) hi3 fun s hs => ?_
                  have hs_pos : 0 < s := by linarith [htj_pos, hs.1]
                  have hus : 1 ≤ u - s := by linarith [hs.2, ht1_le]
                  have hut1 : 1 ≤ u - t (j + 1) := by linarith [ht1_le]
                  have hdiff_t : t (j + 1) - t j = h := by dsimp only [t]; push_cast; ring
                  have hsub_le : 1 / (u - t (j + 1)) - 1 / (u - s) ≤ h := by
                    have heq : 1 / (u - t (j + 1)) - 1 / (u - s) = (t (j + 1) - s) / ((u - t (j + 1)) * (u - s)) := by
                      have ha : u - t (j + 1) ≠ 0 := by linarith
                      have hb : u - s ≠ 0 := by linarith
                      field_simp [ha, hb]; ring
                    rw [heq]
                    have hnum : t (j + 1) - s ≤ h := by linarith [hs.1]
                    have hden1 : 1 ≤ (u - t (j + 1)) * (u - s) := one_le_mul_of_one_le_of_one_le hut1 hus
                    exact (div_le_self (by linarith [hs.2]) hden1).trans hnum
                  have hfactor : (1 / (u - t (j + 1))) * ((1 : ℝ) / s) - 1 / (s * (u - s)) =
                      (1 / (u - t (j + 1)) - 1 / (u - s)) * ((1 : ℝ) / s) := by
                    rw [sub_mul, show (1 / (u - s)) * ((1 : ℝ) / s) = 1 / (s * (u - s)) by
                      rw [one_div_mul_one_div, mul_comm]]
                  rw [hfactor]
                  exact mul_le_mul_of_nonneg_right hsub_le (one_div_nonneg.mpr hs_pos.le)
              _ = h * Real.log (t (j + 1) / t j) := by rw [intervalIntegral.integral_const_mul, hlog_int]
        _ = h * ∑ j ∈ Finset.range M, Real.log (t (j + 1) / t j) := (Finset.mul_sum _ _ _).symm
        _ = h * Real.log (u / 2) := by
            congr 1
            have hlog_sum : ∀ k : ℕ, ∑ j ∈ Finset.range k, Real.log (t (j + 1) / t j) = Real.log (t k / t 0) := by
              intro k; induction k with
              | zero => simp
              | succ q ihq =>
                rw [Finset.sum_range_succ, ihq]
                have h0 : 0 < t 0 := by linarith [ht_ge1 0]
                have hq : 0 < t q := by linarith [ht_ge1 q]
                have hq1 : 0 < t (q + 1) := by linarith [ht_ge1 (q + 1)]
                rw [← Real.log_mul (div_pos hq h0).ne' (div_pos hq1 hq).ne']
                congr 1; field_simp [h0.ne', hq.ne']
            rw [hlog_sum M, ht0, htM, div_one]
    have hlog_u2 : Real.log (u / 2) ≤ 1 / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < u / 2)
      linarith
    have hnn : 0 ≤ Real.log (u / 2) := Real.log_nonneg (by linarith)
    have hprod : h * Real.log (u / 2) ≤ 1 / 4000 :=
      (mul_le_mul hh_le hlog_u2 hnn (by norm_num)).trans_eq (by norm_num)
    linarith
  linarith

private lemma roughCount_case2_le {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ x y : ℝ,
      (N : ℝ) ^ α ≤ y → y ^ (2 : ℝ) < x → x ≤ y ^ (3 : ℝ) → x ≤ (N : ℝ) →
      roughCount x y ≤ (571 / 1000 : ℝ) * x / Real.log y := by
  obtain ⟨N₁, hN₁4, hpnt⟩ := primeCount_le_asymp hα (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨N₂, hN₂4, hlog2⟩ := SieveDirect.exists_nat_log_pow_le_rpow (c := 1 / 2000) (α := α) (by norm_num) hα 1
  set N₃ : ℕ := Nat.ceil (Real.exp (8000000 * (ChenMertens.mertensC + 1) / α + 1))
  set N₄ : ℕ := Nat.ceil ((4000 : ℝ) ^ (α⁻¹))
  set N₀ : ℕ := max N₁ (max N₂ (max N₃ N₄))
  refine ⟨N₀, le_trans hN₁4 (le_max_left _ _), fun N hN x y hYlo hy2x hxy3 hxN => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hy4000 : 4000 ≤ y := by
    have h1 : (4000 : ℝ) ^ (α⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    calc (4000 : ℝ) = ((4000 : ℝ) ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
      _ ≤ y := hYlo
  have hy_gt1 : 1 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlog_y_ge : α * Real.log (N : ℝ) ≤ Real.log y := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
      _ ≤ Real.log y := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hYlo
  set u : ℝ := Real.log x / Real.log y
  have hx_pos : 0 < x := lt_trans (Real.rpow_pos_of_pos (by linarith) _) hy2x
  have hu_gt2 : 2 < u := by
    dsimp only [u]; rw [lt_div_iff₀ hlog_y_pos]
    calc 2 * Real.log y = Real.log (y ^ (2 : ℝ)) := (Real.log_rpow (by linarith) 2).symm
      _ < Real.log x := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) hy2x
  have hu_le3 : u ≤ 3 := by
    dsimp only [u]; rw [div_le_iff₀ hlog_y_pos]
    calc Real.log x ≤ Real.log (y ^ (3 : ℝ)) := Real.log_le_log hx_pos hxy3
      _ = 3 * Real.log y := Real.log_rpow (by linarith) 3
  have hx_ge_y : y ≤ x := by
    have h1 : y ≤ y ^ (2 : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy_gt1.le (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hsqrt_eq : Real.sqrt x = y ^ (u / 2) := by
    rw [Real.sqrt_eq_rpow]
    have hxy_u : y ^ u = x := by
      rw [Real.rpow_def_of_pos (by linarith)]
      have : Real.log y * u = Real.log x := by dsimp only [u]; field_simp [hlog_y_pos.ne']
      rw [this, Real.exp_log hx_pos]
    calc x ^ (1 / 2 : ℝ) = (y ^ u) ^ (1 / 2 : ℝ) := by rw [hxy_u]
      _ = y ^ (u * (1 / 2 : ℝ)) := (Real.rpow_mul (by linarith) _ _).symm
      _ = y ^ (u / 2) := by ring_nf
  have hdecomp := roughCount_case2_decomp (by linarith : 2 ≤ y) hxy3
  have hpnt_x : primeCount x ≤ (1001 / 1000 : ℝ) * (1 / u) * (x / Real.log y) := by
    have h1 := hpnt N ((le_max_left _ _).trans hN) x (hYlo.trans hx_ge_y)
    refine h1.trans_eq ?_
    have hlogx : Real.log x = u * Real.log y := by dsimp only [u]; field_simp [hlog_y_pos.ne']
    rw [hlogx]; ring
  set Pr := (Finset.Icc (Nat.ceil y) (Nat.floor (Real.sqrt x))).filter Nat.Prime
  have hsum_semi : ∑ p ∈ Pr, primeCount (x / (p : ℝ)) ≤
      (1001 / 1000 : ℝ) * (x / Real.log y) *
        ∑ p ∈ Pr, 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
    rcases Finset.mem_Icc.mp hI with ⟨hp_lo, hp_hi⟩
    have hp_ge_y : y ≤ (p : ℝ) := Nat.ceil_le.mp hp_lo
    have hp_le_sq : (p : ℝ) ≤ Real.sqrt x :=
      (by exact_mod_cast hp_hi : (p : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg x))
    have hxp_ge_y : y ≤ x / (p : ℝ) := by
      have hsq : y ≤ Real.sqrt x := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [show y ^ (2 : ℝ) = y ^ (2 : ℕ) by norm_cast] at hy2x
        linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [le_div_iff₀ hp_pos]
      have h1 : y * (p : ℝ) ≤ Real.sqrt x * Real.sqrt x := mul_le_mul hsq hp_le_sq hp_pos.le (Real.sqrt_nonneg x)
      rwa [Real.mul_self_sqrt hx_pos.le] at h1
    have h1 := hpnt N ((le_max_left _ _).trans hN) (x / (p : ℝ)) (hYlo.trans hxp_ge_y)
    refine h1.trans_eq ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_xp : Real.log (x / (p : ℝ)) = (u - Real.log (p : ℝ) / Real.log y) * Real.log y := by
      rw [Real.log_div hx_pos.ne' hp_pos.ne']
      dsimp only [u]; field_simp [hlog_y_pos.ne']
    rw [hlog_xp]
    have hden_ne : u - Real.log (p : ℝ) / Real.log y ≠ 0 := by
      have hlp : Real.log (p : ℝ) ≤ (u / 2) * Real.log y := by
        calc Real.log (p : ℝ) ≤ Real.log (Real.sqrt x) := Real.log_le_log hp_pos hp_le_sq
          _ = Real.log (y ^ (u / 2)) := by rw [hsqrt_eq]
          _ = (u / 2) * Real.log y := Real.log_rpow (by linarith) _
      have : Real.log (p : ℝ) / Real.log y ≤ u / 2 := (div_le_iff₀ hlog_y_pos).mpr hlp
      linarith
    field_simp [hp_pos.ne', hlog_y_pos.ne', hden_ne]
    ring
  have hPr_sum_le : ∑ p ∈ Pr, 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) ≤
      Real.log (u - 1) / u + 1 / 1000 := by
    have hPr_sub : Pr ⊆ primeBinY y 1 (u / 2) ∪ {⌊Real.sqrt x⌋₊} := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
      rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
      by_cases heq : p = ⌊Real.sqrt x⌋₊
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr heq)
      · refine Finset.mem_union_left _ (mem_primeBinY_iff.mpr ⟨hpp, ?_, ?_⟩)
        · rw [Real.rpow_one]; exact Nat.ceil_le.mp h1
        · rw [← hsqrt_eq]
          have hlt : p < ⌊Real.sqrt x⌋₊ := lt_of_le_of_ne h2 heq
          exact lt_of_lt_of_le (by exact_mod_cast hlt) (Nat.floor_le (Real.sqrt_nonneg x))
    have hterm_nn : ∀ p ∈ primeBinY y 1 (u / 2) ∪ {⌊Real.sqrt x⌋₊},
        0 ≤ 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hy_gt1 hp1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeBinY_iff.mp hp1).1.pos
        exact one_div_nonneg.mpr (mul_nonneg hp_pos.le (by linarith [hlogp.2]))
      · have hp_eq : p = ⌊Real.sqrt x⌋₊ := Finset.mem_singleton.mp hp2
        have hsq_ge : y ≤ Real.sqrt x := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [show y ^ (2 : ℝ) = y ^ (2 : ℕ) by norm_cast] at hy2x; linarith
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          rw [hp_eq]; have : 1 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by push_cast; linarith); exact_mod_cast this
        have hlp : Real.log (p : ℝ) ≤ (u / 2) * Real.log y := by
          rw [hp_eq]
          calc Real.log ((⌊Real.sqrt x⌋₊ : ℝ)) ≤ Real.log (Real.sqrt x) :=
                Real.log_le_log (by rw [← hp_eq]; exact hp_pos) (Nat.floor_le (Real.sqrt_nonneg x))
            _ = (u / 2) * Real.log y := by rw [hsqrt_eq, Real.log_rpow (by linarith)]
        have : Real.log (p : ℝ) / Real.log y ≤ u / 2 := (div_le_iff₀ hlog_y_pos).mpr hlp
        exact one_div_nonneg.mpr (mul_nonneg hp_pos.le (by linarith))
    have hsplit1 : ∑ p ∈ Pr, 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) ≤
        (∑ p ∈ primeBinY y 1 (u / 2), 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y))) +
        1 / ((⌊Real.sqrt x⌋₊ : ℝ) * (u - Real.log ((⌊Real.sqrt x⌋₊ : ℝ)) / Real.log y)) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hPr_sub fun p hp _ => hterm_nn p hp
      have hui := Finset.sum_union_inter (s₁ := primeBinY y 1 (u / 2)) (s₂ := {⌊Real.sqrt x⌋₊})
        (f := fun p => 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)))
      have hinter : 0 ≤ ∑ p ∈ primeBinY y 1 (u / 2) ∩ {⌊Real.sqrt x⌋₊},
          1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) :=
        Finset.sum_nonneg fun p hp => hterm_nn p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)
      simp only [Finset.sum_singleton] at hui
      linarith
    have hsing_le : 1 / ((⌊Real.sqrt x⌋₊ : ℝ) * (u - Real.log ((⌊Real.sqrt x⌋₊ : ℝ)) / Real.log y)) ≤
        1 / 3000 := by
      have hsq_ge : y ≤ Real.sqrt x := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [show y ^ (2 : ℝ) = y ^ (2 : ℕ) by norm_cast] at hy2x; linarith
      have hfl_ge : 3000 ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt x); linarith
      have hlp : Real.log ((⌊Real.sqrt x⌋₊ : ℝ)) / Real.log y ≤ u / 2 := by
        rw [div_le_iff₀ hlog_y_pos]
        calc Real.log ((⌊Real.sqrt x⌋₊ : ℝ)) ≤ Real.log (Real.sqrt x) :=
              Real.log_le_log (by linarith) (Nat.floor_le (Real.sqrt_nonneg x))
          _ = (u / 2) * Real.log y := by rw [hsqrt_eq, Real.log_rpow (by linarith)]
      have hden : 3000 ≤ (⌊Real.sqrt x⌋₊ : ℝ) * (u - Real.log ((⌊Real.sqrt x⌋₊ : ℝ)) / Real.log y) := by
        have h1 : 1 ≤ u - Real.log ((⌊Real.sqrt x⌋₊ : ℝ)) / Real.log y := by linarith
        exact le_mul_of_one_le_right (by linarith) h1 |> le_trans hfl_ge
      exact one_div_le_one_div_of_le (by norm_num) hden
    have hmert_err : 2 * (ChenMertens.mertensC + 1) / Real.log y ≤ 1 / (4000 * ((1000 : ℕ) : ℝ)) := by
      have hN3N : N₃ ≤ N := (le_max_left N₃ N₄).trans ((le_max_right N₂ _).trans ((le_max_right N₁ _).trans hN))
      have hNge : Real.exp (8000000 * (ChenMertens.mertensC + 1) / α + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hN3N)
      have hlogN_ge : 8000000 * (ChenMertens.mertensC + 1) / α + 1 ≤ Real.log (N : ℝ) := by
        calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
      have hlogY_ge' : 8000000 * (ChenMertens.mertensC + 1) ≤ Real.log y := by
        have hmul := mul_le_mul_of_nonneg_left hlogN_ge hα.le
        have hsimp : α * (8000000 * (ChenMertens.mertensC + 1) / α + 1) =
            8000000 * (ChenMertens.mertensC + 1) + α := by field_simp [hα.ne']
        rw [hsimp] at hmul
        linarith only [hmul, hlog_y_ge, hα]
      rw [div_le_div_iff₀ hlog_y_pos (by norm_num)]
      norm_num
      linarith [ChenMertens.mertensC_pos]
    have hbin_main := primeBinY_case2_sum_le (by linarith) hu_gt2 hu_le3 1000 (by norm_num) (by norm_num) hmert_err
    linarith
  have h2_small : (2 : ℝ) ≤ (1 / 1000 : ℝ) * (x / Real.log y) := by
    have hl := hlog2 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    rw [pow_one] at hl
    have hlog_y_leN : Real.log y ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) (hx_ge_y.trans hxN)
    have h1 : Real.log y ≤ (1 / 2000 : ℝ) * x :=
      hlog_y_leN.trans (hl.trans (mul_le_mul_of_nonneg_left (hYlo.trans hx_ge_y) (by norm_num)))
    rw [show (1 / 1000 : ℝ) * (x / Real.log y) = ((1 / 1000 : ℝ) * x) / Real.log y by ring, le_div_iff₀ hlog_y_pos]
    linarith
  have h5682 := one_add_log_sub_one_div_le hu_gt2.le
  have hcomb : (1 / 1000 : ℝ) * (x / Real.log y) + (1001 / 1000 : ℝ) * (1 / u) * (x / Real.log y) +
      (1001 / 1000 : ℝ) * (x / Real.log y) * (Real.log (u - 1) / u + 1 / 1000) ≤
      (571 / 1000 : ℝ) * x / Real.log y := by
    have hfac : (1 / 1000 : ℝ) * (x / Real.log y) + (1001 / 1000 : ℝ) * (1 / u) * (x / Real.log y) +
        (1001 / 1000 : ℝ) * (x / Real.log y) * (Real.log (u - 1) / u + 1 / 1000) =
        ((1001 / 1000 : ℝ) * ((1 + Real.log (u - 1)) / u + 1 / 1000) + 1 / 1000) * (x / Real.log y) := by ring
    rw [hfac, show (571 / 1000 : ℝ) * x / Real.log y = (571 / 1000 : ℝ) * (x / Real.log y) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hx_pos.le hlog_y_pos.le)
  have hsemi_bd : (1001 / 1000 : ℝ) * (x / Real.log y) *
      ∑ p ∈ Pr, 1 / ((p : ℝ) * (u - Real.log (p : ℝ) / Real.log y)) ≤
      (1001 / 1000 : ℝ) * (x / Real.log y) * (Real.log (u - 1) / u + 1 / 1000) :=
    mul_le_mul_of_nonneg_left hPr_sum_le (by positivity)
  linarith

private lemma roughCount_case3_decomp {x y : ℝ} (hx : 0 ≤ x) (_hy : 2 ≤ y) :
    roughCount x y ≤ roughCount x (x ^ (1 / 3 : ℝ)) +
      ∑ p ∈ (Finset.Ico (Nat.ceil y) (Nat.ceil (x ^ (1 / 3 : ℝ)))).filter Nat.Prime,
        roughCount (x / (p : ℝ)) (p : ℝ) := by
  unfold roughCount
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → y ≤ (p : ℝ))
  set S1 := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → x ^ (1 / 3 : ℝ) ≤ (p : ℝ))
  set S2 := S.filter (fun n : ℕ => ¬ ∀ p : ℕ, p ∈ n.primeFactors → x ^ (1 / 3 : ℝ) ≤ (p : ℝ))
  set Pr := (Finset.Ico (Nat.ceil y) (Nat.ceil (x ^ (1 / 3 : ℝ)))).filter Nat.Prime
  set Pairs := Pr.sigma fun p =>
    (Finset.Icc 1 ⌊x / (p : ℝ)⌋₊).filter (fun m : ℕ => ∀ q : ℕ, q ∈ m.primeFactors → (p : ℝ) ≤ (q : ℝ))
  have hsub : S ⊆ S1 ∪ S2 := by
    intro n hn
    by_cases h : ∀ p : ℕ, p ∈ n.primeFactors → x ^ (1 / 3 : ℝ) ≤ (p : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h⟩)
  have hS2_card : S2.card ≤ Pairs.card := by
    refine Finset.card_le_card_of_injOn (fun n => (⟨n.minFac, n / n.minFac⟩ : (p : ℕ) × ℕ)) ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hnot⟩
      rcases Finset.mem_filter.mp hnS with ⟨hI, hrough⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn1, hnx⟩
      push Not at hnot
      obtain ⟨r, hrpf, hrlt⟩ := hnot
      have hn2 : 2 ≤ n := by
        have hr2 := (Nat.prime_of_mem_primeFactors hrpf).two_le
        have hrdvd := Nat.dvd_of_mem_primeFactors hrpf
        exact hr2.trans (Nat.le_of_dvd (by omega) hrdvd)
      have hpP : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hp_le_r : n.minFac ≤ r :=
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hrpf).two_le (Nat.dvd_of_mem_primeFactors hrpf)
      have hp_ge_y : y ≤ (n.minFac : ℝ) :=
        hrough n.minFac (Nat.mem_primeFactors.mpr ⟨hpP, hpdvd, by omega⟩)
      have hp_lt_x3 : (n.minFac : ℝ) < x ^ (1 / 3 : ℝ) := lt_of_le_of_lt (by exact_mod_cast hp_le_r) hrlt
      have hm_eq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hpdvd
      have hm1 : 1 ≤ n / n.minFac := by
        have hpos : 0 < n / n.minFac := by
          by_contra h0
          have hz : n / n.minFac = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hm_eq; omega
        exact hpos
      have hm_le : n / n.minFac ≤ ⌊x / (n.minFac : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by exact_mod_cast hpP.pos)]
        have h1 : ((n / n.minFac : ℕ) : ℝ) * (n.minFac : ℝ) = (n : ℝ) := by
          rw [mul_comm, ← Nat.cast_mul, hm_eq]
        rw [h1]
        exact (by exact_mod_cast hnx : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
      have hm_rough : ∀ q : ℕ, q ∈ (n / n.minFac).primeFactors → (n.minFac : ℝ) ≤ (q : ℝ) := by
        intro q hq
        have hqP := Nat.prime_of_mem_primeFactors hq
        have hqdvd := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hpdvd)
        exact_mod_cast Nat.minFac_le_of_dvd hqP.two_le hqdvd
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hp_ge_y, Nat.lt_ceil.mpr hp_lt_x3⟩, hpP⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hm_rough⟩⟩
    · intro n₁ _ n₂ _ heq
      have h1 : n₁.minFac = n₂.minFac := congrArg Sigma.fst heq
      have h2 : n₁ / n₁.minFac = n₂ / n₂.minFac := by
        have := Sigma.ext_iff.mp heq; simpa [h1] using this.2
      calc n₁ = n₁.minFac * (n₁ / n₁.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n₁)).symm
        _ = n₂.minFac * (n₂ / n₂.minFac) := by rw [h2, h1]
        _ = n₂ := Nat.mul_div_cancel' (Nat.minFac_dvd n₂)
  have hcard : S.card ≤ S1.card + Pairs.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (Nat.add_le_add_left hS2_card _))
  have hPairs_eq : (Pairs.card : ℝ) =
      ∑ p ∈ Pr, (((Finset.Icc 1 ⌊x / (p : ℝ)⌋₊).filter (fun m : ℕ => ∀ q : ℕ, q ∈ m.primeFactors → (p : ℝ) ≤ (q : ℝ))).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  have hR : (S.card : ℝ) ≤ (S1.card : ℝ) + (Pairs.card : ℝ) := by exact_mod_cast hcard
  rwa [hPairs_eq] at hR

private lemma integral_inv_sq_eq {b : ℝ} (hb : 1 ≤ b) :
    ∫ t in (1 : ℝ)..b, (1 : ℝ) / t ^ 2 = 1 - 1 / b := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) b, HasDerivAt (fun s : ℝ => -(1 : ℝ) / s) ((1 : ℝ) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h : HasDerivAt (fun s : ℝ => -(1 : ℝ) / s) ((0 * t - (-1) * 1) / t ^ 2) t :=
      (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht0
    exact h.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume 1 b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (by show t ≠ 0; linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma primeBinY_case3_sum_le {y u : ℝ} (hy : 2 ≤ y) (hu3 : 3 < u) (hu4 : u ≤ 4)
    (M : ℕ) (hM : 0 < M) (hMge : (1000 : ℝ) ≤ (M : ℝ))
    (hmert : 2 * (ChenMertens.mertensC + 1) / Real.log y ≤ 1 / (2000 * (M : ℝ))) :
    ∑ p ∈ primeBinY y 1 (u / 3), 1 / ((p : ℝ) * (Real.log (p : ℝ) / Real.log y)) ≤
      (1 - 3 / u) + 1 / 1000 := by
  have hy_gt1 : 1 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set h : ℝ := (u / 3 - 1) / (M : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (by linarith) hMpos.le
  have hh_le : h ≤ 1 / 3000 := by
    dsimp only [h]
    rw [div_le_div_iff₀ hMpos (by norm_num)]
    linarith
  let t : ℕ → ℝ := fun j => 1 + (j : ℝ) * h
  have ht0 : t 0 = 1 := by simp [t]
  have htM : t M = u / 3 := by dsimp only [t, h]; field_simp [hMpos.ne']; ring
  have ht_step : ∀ j : ℕ, t j ≤ t (j + 1) := fun j => by dsimp only [t]; push_cast; linarith
  have ht_ge1 : ∀ j : ℕ, 1 ≤ t j := fun j => by dsimp only [t]; exact le_add_of_nonneg_right (by positivity)
  have hbin_part := primeBinY_sum_partition hy_gt1 ht_step
    (fun p => 1 / ((p : ℝ) * (Real.log (p : ℝ) / Real.log y))) M
  rw [ht0, htM] at hbin_part
  have hbin_bd : ∑ p ∈ primeBinY y 1 (u / 3), 1 / ((p : ℝ) * (Real.log (p : ℝ) / Real.log y)) ≤
      (∑ j ∈ Finset.range M, (1 / t j) * Real.log (t (j + 1) / t j)) + 1 / 2000 := by
    rw [hbin_part]
    have h1 : ∑ j ∈ Finset.range M, ∑ p ∈ primeBinY y (t j) (t (j + 1)),
          1 / ((p : ℝ) * (Real.log (p : ℝ) / Real.log y)) ≤
        ∑ j ∈ Finset.range M, ((1 / t j) * Real.log (t (j + 1) / t j) + 1 / (2000 * (M : ℝ))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have htj1 : 1 ≤ t j := ht_ge1 j
      have hstep1 : ∑ p ∈ primeBinY y (t j) (t (j + 1)),
            1 / ((p : ℝ) * (Real.log (p : ℝ) / Real.log y)) ≤
          (1 / t j) * ∑ p ∈ primeBinY y (t j) (t (j + 1)), (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeBinY_iff.mp hp).1.pos
        have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hy_gt1 hp
        rw [one_div_mul_one_div, mul_comm (t j) (p : ℝ)]
        exact one_div_le_one_div_of_le (mul_pos hp_pos (by linarith))
          (mul_le_mul_of_nonneg_left hlogp.1 hp_pos.le)
      have hYtj : 2 ≤ y ^ t j := by
        calc (2 : ℝ) ≤ y := hy
          _ = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ ≤ y ^ t j := Real.rpow_le_rpow_of_exponent_le hy_gt1.le htj1
      have hmb := (abs_le.mp (primeBinY_recip_sub_log_bound hy_gt1 (by linarith) (ht_step j) hYtj)).2
      have hmono : 2 * (ChenMertens.mertensC + 1) / (t j * Real.log y) ≤
          2 * (ChenMertens.mertensC + 1) / Real.log y :=
        div_le_div_of_nonneg_left (by linarith [ChenMertens.mertensC_pos]) hlog_y_pos
          (le_mul_of_one_le_left hlog_y_pos.le htj1)
      have hsum_le : ∑ p ∈ primeBinY y (t j) (t (j + 1)), (1 : ℝ) / (p : ℝ) ≤
          Real.log (t (j + 1) / t j) + 1 / (2000 * (M : ℝ)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (by linarith : 0 ≤ t j))
      have hinv1 : (1 / t j) * (1 / (2000 * (M : ℝ))) ≤ 1 / (2000 * (M : ℝ)) :=
        mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by linarith)]; exact htj1)
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hMcan : (M : ℝ) * (1 / (2000 * (M : ℝ))) = 1 / 2000 := by
      field_simp [hMpos.ne']
    linarith
  have hriemann_le : ∑ j ∈ Finset.range M, (1 / t j) * Real.log (t (j + 1) / t j) ≤
      (1 - 3 / u) + 1 / 2000 := by
    have hint_part := intervalIntegral_sum_partition_1978 (t := t) (g := fun s : ℝ => (1 : ℝ) / s ^ 2) M
      (fun j _ => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (ht_step j)]
        exact continuousOn_const.div (continuousOn_id.pow 2)
          fun s hs => pow_ne_zero 2 (by show s ≠ 0; linarith [ht_ge1 j, hs.1]))
    rw [ht0, htM, integral_inv_sq_eq (by linarith : 1 ≤ u / 3),
      show 1 - 1 / (u / 3) = 1 - 3 / u by field_simp [show u ≠ 0 by linarith]] at hint_part
    have hdiff_le : (∑ j ∈ Finset.range M, (1 / t j) * Real.log (t (j + 1) / t j)) - (1 - 3 / u) ≤
        h * Real.log (u / 3) := by
      rw [hint_part, ← Finset.sum_sub_distrib]
      calc ∑ j ∈ Finset.range M,
              ((1 / t j) * Real.log (t (j + 1) / t j) - ∫ s in (t j)..(t (j + 1)), (1 : ℝ) / s ^ 2)
          ≤ ∑ j ∈ Finset.range M, h * Real.log (t (j + 1) / t j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have htj1 : 1 ≤ t j := ht_ge1 j
            have hlog_int := integral_one_div_eq_log_div_1978 (by linarith) (ht_step j)
            have hi1 : IntervalIntegrable (fun s : ℝ => (1 / t j) * ((1 : ℝ) / s)) volume (t j) (t (j + 1)) := by
              refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun s hs => ?_)).intervalIntegrable
              rw [Set.uIcc_of_le (ht_step j)] at hs; show s ≠ 0; linarith [htj1, hs.1]
            have hi2 : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / s ^ 2) volume (t j) (t (j + 1)) := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le (ht_step j)]
              exact continuousOn_const.div (continuousOn_id.pow 2)
                fun s hs => pow_ne_zero 2 (by show s ≠ 0; linarith [htj1, hs.1])
            have hi3 : IntervalIntegrable (fun s : ℝ => h * ((1 : ℝ) / s)) volume (t j) (t (j + 1)) := by
              refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun s hs => ?_)).intervalIntegrable
              rw [Set.uIcc_of_le (ht_step j)] at hs; show s ≠ 0; linarith [htj1, hs.1]
            have hrew1 : (1 / t j) * Real.log (t (j + 1) / t j) =
                ∫ s in (t j)..(t (j + 1)), (1 / t j) * ((1 : ℝ) / s) := by
              rw [intervalIntegral.integral_const_mul, hlog_int]
            rw [hrew1, ← intervalIntegral.integral_sub hi1 hi2]
            calc ∫ s in (t j)..(t (j + 1)), ((1 / t j) * ((1 : ℝ) / s) - 1 / s ^ 2)
                ≤ ∫ s in (t j)..(t (j + 1)), h * ((1 : ℝ) / s) := by
                  refine intervalIntegral.integral_mono_on (ht_step j) (hi1.sub hi2) hi3 fun s hs => ?_
                  have hs1 : 1 ≤ s := htj1.trans hs.1
                  have hdiff_t : t (j + 1) - t j = h := by dsimp only [t]; push_cast; ring
                  have hsub_le : 1 / t j - 1 / s ≤ h := by
                    have heq : 1 / t j - 1 / s = (s - t j) / (t j * s) := by
                      field_simp [show t j ≠ 0 by linarith, show s ≠ 0 by linarith]
                    rw [heq]
                    exact (div_le_self (by linarith [hs.1]) (one_le_mul_of_one_le_of_one_le htj1 hs1)).trans
                      (by linarith [hs.2])
                  have hfac : (1 / t j) * ((1 : ℝ) / s) - 1 / s ^ 2 = (1 / t j - 1 / s) * ((1 : ℝ) / s) := by
                    field_simp [show t j ≠ 0 by linarith, show s ≠ 0 by linarith]
                  rw [hfac]
                  exact mul_le_mul_of_nonneg_right hsub_le (one_div_nonneg.mpr (by linarith))
              _ = h * Real.log (t (j + 1) / t j) := by rw [intervalIntegral.integral_const_mul, hlog_int]
        _ = h * ∑ j ∈ Finset.range M, Real.log (t (j + 1) / t j) := (Finset.mul_sum _ _ _).symm
        _ = h * Real.log (u / 3) := by
            congr 1
            have hlog_sum : ∀ k : ℕ, ∑ j ∈ Finset.range k, Real.log (t (j + 1) / t j) = Real.log (t k / t 0) := by
              intro k; induction k with
              | zero => simp
              | succ q ihq =>
                rw [Finset.sum_range_succ, ihq]
                have h0 : 0 < t 0 := by linarith [ht_ge1 0]
                have hq : 0 < t q := by linarith [ht_ge1 q]
                have hq1 : 0 < t (q + 1) := by linarith [ht_ge1 (q + 1)]
                rw [← Real.log_mul (div_pos hq h0).ne' (div_pos hq1 hq).ne']
                congr 1; field_simp [h0.ne', hq.ne']
            rw [hlog_sum M, ht0, htM, div_one]
    have hlog_u3 : Real.log (u / 3) ≤ 1 / 3 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < u / 3)
      linarith
    have hnn : 0 ≤ Real.log (u / 3) := Real.log_nonneg (by linarith)
    have hprod : h * Real.log (u / 3) ≤ 1 / 2000 :=
      (mul_le_mul hh_le hlog_u3 hnn (by norm_num)).trans (by norm_num)
    linarith
  linarith

private lemma roughCount_case3_le {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ x y : ℝ,
      (N : ℝ) ^ α ≤ y → y ^ (3 : ℝ) < x → x ≤ y ^ (4 : ℝ) → x ≤ (N : ℝ) →
      roughCount x y ≤ (575 / 1000 : ℝ) * x / Real.log y := by
  obtain ⟨N₁, hN₁4, hcase2⟩ := roughCount_case2_le hα
  set N₂ : ℕ := Nat.ceil (Real.exp (4000000 * (ChenMertens.mertensC + 1) / α + 1))
  set N₃ : ℕ := Nat.ceil ((2 : ℝ) ^ (α⁻¹))
  set N₀ : ℕ := max N₁ (max N₂ N₃)
  refine ⟨N₀, le_trans hN₁4 (le_max_left _ _), fun N hN x y hYlo hy3x hxy4 hxN => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hy2 : 2 ≤ y := by
    have h1 : (2 : ℝ) ^ (α⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
    calc (2 : ℝ) = ((2 : ℝ) ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
      _ ≤ y := hYlo
  have hy_gt1 : 1 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlog_y_ge : α * Real.log (N : ℝ) ≤ Real.log y := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
      _ ≤ Real.log y := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hYlo
  have hx_pos : 0 < x := lt_trans (Real.rpow_pos_of_pos (by linarith) _) hy3x
  set u : ℝ := Real.log x / Real.log y
  have hu_gt3 : 3 < u := by
    dsimp only [u]; rw [lt_div_iff₀ hlog_y_pos]
    calc 3 * Real.log y = Real.log (y ^ (3 : ℝ)) := (Real.log_rpow (by linarith) 3).symm
      _ < Real.log x := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) hy3x
  have hu_le4 : u ≤ 4 := by
    dsimp only [u]; rw [div_le_iff₀ hlog_y_pos]
    calc Real.log x ≤ Real.log (y ^ (4 : ℝ)) := Real.log_le_log hx_pos hxy4
      _ = 4 * Real.log y := Real.log_rpow (by linarith) 4
  have hx13_eq : x ^ (1 / 3 : ℝ) = y ^ (u / 3) := by
    have hxy_u : y ^ u = x := by
      rw [Real.rpow_def_of_pos (by linarith)]
      have : Real.log y * u = Real.log x := by dsimp only [u]; field_simp [hlog_y_pos.ne']
      rw [this, Real.exp_log hx_pos]
    calc x ^ (1 / 3 : ℝ) = (y ^ u) ^ (1 / 3 : ℝ) := by rw [hxy_u]
      _ = y ^ (u * (1 / 3 : ℝ)) := (Real.rpow_mul (by linarith) _ _).symm
      _ = y ^ (u / 3) := by ring_nf
  have hdecomp := roughCount_case3_decomp hx_pos.le hy2
  have hpart1 : roughCount x (x ^ (1 / 3 : ℝ)) ≤ (571 / 1000 : ℝ) * (3 / u) * (x / Real.log y) := by
    have hy1_ge : (N : ℝ) ^ α ≤ x ^ (1 / 3 : ℝ) := by
      refine hYlo.trans ?_
      rw [hx13_eq]
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ (u / 3) := Real.rpow_le_rpow_of_exponent_le hy_gt1.le (by linarith)
    have hx13_gt1 : 1 < x ^ (1 / 3 : ℝ) := by
      rw [hx13_eq]; exact Real.one_lt_rpow hy_gt1 (by linarith)
    have hsq_lt : (x ^ (1 / 3 : ℝ)) ^ (2 : ℝ) < x := by
      have hx_gt1 : 1 < x := lt_of_le_of_lt (Real.one_le_rpow hy_gt1.le (by norm_num)) hy3x
      rw [← Real.rpow_mul hx_pos.le]
      calc x ^ ((1 / 3 : ℝ) * 2) < x ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hx_gt1 (by norm_num)
        _ = x := Real.rpow_one x
    have hcub_le : x ≤ (x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul hx_pos.le]; norm_num
    have h1 := hcase2 N ((le_max_left _ _).trans hN) x (x ^ (1 / 3 : ℝ)) hy1_ge hsq_lt hcub_le hxN
    refine h1.trans_eq ?_
    rw [hx13_eq, Real.log_rpow (by linarith)]
    field_simp [hlog_y_pos.ne', show u ≠ 0 by linarith]
  have hPr_eq : (Finset.Ico (Nat.ceil y) (Nat.ceil (x ^ (1 / 3 : ℝ)))).filter Nat.Prime = primeBinY y 1 (u / 3) := by
    unfold primeBinY; rw [Real.rpow_one, hx13_eq]
  rw [hPr_eq] at hdecomp
  have hpart2_1 : ∑ p ∈ primeBinY y 1 (u / 3), roughCount (x / (p : ℝ)) (p : ℝ) ≤
      (571 / 1000 : ℝ) * (x / Real.log y) *
        ∑ p ∈ primeBinY y 1 (u / 3), 1 / ((p : ℝ) * (Real.log (p : ℝ) / Real.log y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases mem_primeBinY_iff.mp hp with ⟨hpp, hplo, hphi⟩
    rw [Real.rpow_one] at hplo
    rw [← hx13_eq] at hphi
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp_ge_Nα : (N : ℝ) ^ α ≤ (p : ℝ) := hYlo.trans hplo
    have hp2_lt : (p : ℝ) ^ (2 : ℝ) < x / (p : ℝ) := by
      rw [lt_div_iff₀ hp_pos]
      have h1 : (p : ℝ) ^ (3 : ℝ) < (x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow hp_pos.le hphi (by norm_num)
      rw [← Real.rpow_mul hx_pos.le, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at h1
      have h2 : (p : ℝ) ^ (2 : ℝ) * (p : ℝ) = (p : ℝ) ^ (3 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]; ring
      rw [h2]; exact h1
    have hxp_le : x / (p : ℝ) ≤ (p : ℝ) ^ (3 : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      have h1 : x ≤ (p : ℝ) ^ (4 : ℝ) := hxy4.trans (Real.rpow_le_rpow (by linarith) hplo (by norm_num))
      have h2 : (p : ℝ) ^ (3 : ℝ) * (p : ℝ) = (p : ℝ) ^ (4 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]; ring
      rw [h2]; exact h1
    have hxp_leN : x / (p : ℝ) ≤ (N : ℝ) :=
      (div_le_self hx_pos.le (by exact_mod_cast hpp.one_le)).trans hxN
    have h1 := hcase2 N ((le_max_left _ _).trans hN) (x / (p : ℝ)) (p : ℝ) hp_ge_Nα hp2_lt hxp_le hxp_leN
    refine h1.trans_eq ?_
    have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hp_pos.ne', hlog_y_pos.ne', hlogp_ne]
  have hsum_inv_t : ∑ p ∈ primeBinY y 1 (u / 3), 1 / ((p : ℝ) * (Real.log (p : ℝ) / Real.log y)) ≤
      (1 - 3 / u) + 1 / 1000 := by
    have hmert_err : 2 * (ChenMertens.mertensC + 1) / Real.log y ≤ 1 / (2000 * ((1000 : ℕ) : ℝ)) := by
      have hN2N : N₂ ≤ N := (le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hN)
      have hNge : Real.exp (4000000 * (ChenMertens.mertensC + 1) / α + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hN2N)
      have hlogN_ge : 4000000 * (ChenMertens.mertensC + 1) / α + 1 ≤ Real.log (N : ℝ) := by
        calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
      have hlogY_ge' : 4000000 * (ChenMertens.mertensC + 1) ≤ Real.log y := by
        have hmul := mul_le_mul_of_nonneg_left hlogN_ge hα.le
        have hsimp : α * (4000000 * (ChenMertens.mertensC + 1) / α + 1) =
            4000000 * (ChenMertens.mertensC + 1) + α := by field_simp [hα.ne']
        rw [hsimp] at hmul
        linarith only [hmul, hlog_y_ge, hα]
      rw [div_le_div_iff₀ hlog_y_pos (by norm_num)]
      norm_num
      linarith [ChenMertens.mertensC_pos]
    exact primeBinY_case3_sum_le hy2 hu_gt3 hu_le4 1000 (by norm_num) (by norm_num) hmert_err
  have hpart2 : ∑ p ∈ primeBinY y 1 (u / 3), roughCount (x / (p : ℝ)) (p : ℝ) ≤
      (571 / 1000 : ℝ) * (x / Real.log y) * ((1 - 3 / u) + 1 / 1000) :=
    hpart2_1.trans (mul_le_mul_of_nonneg_left hsum_inv_t (by positivity))
  have hcomb : (571 / 1000 : ℝ) * (3 / u) * (x / Real.log y) +
      (571 / 1000 : ℝ) * (x / Real.log y) * ((1 - 3 / u) + 1 / 1000) ≤
      (575 / 1000 : ℝ) * x / Real.log y := by
    have hfac : (571 / 1000 : ℝ) * (3 / u) * (x / Real.log y) +
        (571 / 1000 : ℝ) * (x / Real.log y) * ((1 - 3 / u) + 1 / 1000) =
        ((571 / 1000 : ℝ) * (1001 / 1000 : ℝ)) * (x / Real.log y) := by ring
    rw [hfac, show (575 / 1000 : ℝ) * x / Real.log y = (575 / 1000 : ℝ) * (x / Real.log y) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hx_pos.le hlog_y_pos.le)
  linarith

/-- Required Theorem 4b: Sharp `C_om = 0.575` upper bound on `roughCount x y` for `y^{7/4} ≤ x ≤ N`. -/
theorem roughCount_le_sharp {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ x y : ℝ,
      (N : ℝ) ^ α ≤ y → y ^ (7 / 4 : ℝ) ≤ x → x ≤ (N : ℝ) →
      roughCount x y ≤ (575 / 1000 : ℝ) * x / Real.log y := by
  obtain ⟨N₁, hN₁4, hpnt⟩ := primeCount_le_asymp hα (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨N₂, hN₂4, hcase2⟩ := roughCount_case2_le hα
  obtain ⟨N₃, hN₃4, hcase3⟩ := roughCount_case3_le hα
  obtain ⟨N₄, hN₄4, hbjs⟩ := roughCount_bjs_upper hα (s₀ := 4) (by norm_num) (by norm_num : (0 : ℝ) < 4 / 10000)
  obtain ⟨N₅, hN₅4, hlog5⟩ := SieveDirect.exists_nat_log_pow_le_rpow (c := 1 / 2000) (α := α) (by norm_num) hα 1
  set N₆ : ℕ := Nat.ceil ((2 : ℝ) ^ (α⁻¹))
  set N₀ : ℕ := max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆))))
  refine ⟨N₀, le_trans hN₁4 (le_max_left _ _), fun N hN x y hYlo hy74x hxN => ?_⟩
  have hN_1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_3 : N₃ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_4 : N₄ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_5 : N₅ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hN_6 : N₆ ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hy2 : 2 ≤ y := by
    have h1 : (2 : ℝ) ^ (α⁻¹) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_6)
    calc (2 : ℝ) = ((2 : ℝ) ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
      _ ≤ y := hYlo
  have hy_gt1 : 1 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hx_ge_y : y ≤ x := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ (7 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy_gt1.le (by norm_num)
      _ ≤ x := hy74x
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt x (y ^ (2 : ℝ)) with hle2 | hgt2
  · -- Case 1: 7/4 ≤ u ≤ 2
    have h1 := roughCount_le_two_add_primeCount_of_le_sq hy2 hle2
    have h2 := hpnt N hN_1 x (hYlo.trans hx_ge_y)
    have hlogx_ge : (7 / 4 : ℝ) * Real.log y ≤ Real.log x := by
      calc (7 / 4 : ℝ) * Real.log y = Real.log (y ^ (7 / 4 : ℝ)) := (Real.log_rpow (by linarith) _).symm
        _ ≤ Real.log x := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hy74x
    have hdiv_le : x / Real.log x ≤ (4 / 7 : ℝ) * (x / Real.log y) := by
      have h := div_le_div_of_nonneg_left hx_pos.le (by positivity : 0 < (7 / 4 : ℝ) * Real.log y) hlogx_ge
      refine h.trans_eq ?_; ring
    have h2_small : (2 : ℝ) ≤ (1 / 1000 : ℝ) * (x / Real.log y) := by
      have hl := hlog5 N hN_5; rw [pow_one] at hl
      have hlog_y_leN : Real.log y ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) (hx_ge_y.trans hxN)
      have hle : Real.log y ≤ (1 / 2000 : ℝ) * x :=
        hlog_y_leN.trans (hl.trans (mul_le_mul_of_nonneg_left (hYlo.trans hx_ge_y) (by norm_num)))
      rw [show (1 / 1000 : ℝ) * (x / Real.log y) = ((1 / 1000 : ℝ) * x) / Real.log y by ring, le_div_iff₀ hlog_y_pos]
      linarith
    have hcomb : (1 / 1000 : ℝ) * (x / Real.log y) + (1001 / 1000 : ℝ) * ((4 / 7 : ℝ) * (x / Real.log y)) ≤
        (575 / 1000 : ℝ) * x / Real.log y := by
      rw [show (575 / 1000 : ℝ) * x / Real.log y = (575 / 1000 : ℝ) * (x / Real.log y) by ring]
      have hmul := mul_le_mul_of_nonneg_right (by norm_num : (1 / 1000 : ℝ) + (1001 / 1000 : ℝ) * (4 / 7 : ℝ) ≤ 575 / 1000)
        (div_nonneg hx_pos.le hlog_y_pos.le)
      linarith
    have hpnt_bd : (1 + 1 / 1000 : ℝ) * (x / Real.log x) ≤ (1001 / 1000 : ℝ) * ((4 / 7 : ℝ) * (x / Real.log y)) := by
      rw [show (1 + 1 / 1000 : ℝ) = 1001 / 1000 by norm_num]
      exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    linarith
  · rcases le_or_gt x (y ^ (3 : ℝ)) with hle3 | hgt3
    · -- Case 2: 2 < u ≤ 3
      refine (hcase2 N hN_2 x y hYlo hgt2 hle3 hxN).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hx_pos.le) hlog_y_pos.le
    · rcases le_or_gt x (y ^ (4 : ℝ)) with hle4 | hgt4
      · -- Case 3: 3 < u ≤ 4
        exact hcase3 N hN_3 x y hYlo hgt3 hle4 hxN
      · -- Case 4: u > 4
        have hb := hbjs N hN_4 x y hYlo hgt4.le hxN
        have hmax_eq : max (1 : ℝ) (4 - 4 / 10000) = 39996 / 10000 := by norm_num
        rw [hmax_eq] at hb
        have huF_le : BjsBridge.u_F (39996 / 10000) ≤ 11484 / 10000 :=
          (BjsBridge.u_F_monotoneOn (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)).trans u_F_four_le
        have hF_le : BuchstabSwitching.buchstabF 2 (39996 / 10000) + 4 / 10000 ≤ 575 / 1000 := by
          rw [BjsBridge.buchstabF_two_eq (by norm_num)]
          linarith
        exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hF_le hx_pos.le) hlog_y_pos.le)

end Chen1978
