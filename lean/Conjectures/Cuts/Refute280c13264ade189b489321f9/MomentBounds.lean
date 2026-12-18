import Conjectures.Cuts.Refute280c13264ade189b489321f9.PairCounting

/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted to Mathlib 4.36 and split into modules for the platform.
Source: https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/arxiv-1701-08900-second-moment
Formalization by Mira Leung, following Tohid Atashbar's disproof.
Original disproof and verification: https://hexagonmath.org/abs/2611.01507v1
-/

namespace StableMarketCounterexample

open Filter MeasureTheory Finset
open scoped Topology BigOperators Nat

/- ### Module 4: First Moment Upper Bound -/

lemma prod_A0_le {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    ∏ j : Fin n, A0 x j ≤
      Real.exp 3 * ((1 - Real.exp (-(∑ i, x i))) / (∑ i, x i)) ^ n := by
  have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
  let s : ℝ := ∑ i : Fin n, x i
  have hs_pos : 0 < s := by
    have h0 : 0 < x ⟨0, hn⟩ := (hx01 ⟨0, hn⟩).1
    have hle : x ⟨0, hn⟩ ≤ s :=
      Finset.single_le_sum (f := x) (fun i _ ↦ le_of_lt (hx01 i).1) (mem_univ _)
    linarith
  let F : ℝ := (1 - Real.exp (-s)) / s
  have hF_nn : 0 ≤ F := by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (by linarith) (le_of_lt hs_pos)
  have hA0_le : ∀ j : Fin n,
      A0 x j ≤ (if x j ≤ s / 2 then 1 else Real.exp 1) * F * Real.exp (2 * x j / s) := by
    intro j
    have hsub_sum : ∑ i ∈ Finset.univ.erase j, x i = s - x j := by
      have h := Finset.add_sum_erase Finset.univ x (mem_univ j)
      linarith
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∏ i ∈ Finset.univ.erase j, (1 - x i * t) ≤ Real.exp (-(s - x j) * t) := by
      intro t ht
      have h1 : ∏ i ∈ Finset.univ.erase j, (1 - x i * t) ≤
          ∏ i ∈ Finset.univ.erase j, Real.exp (-(x i * t)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2])
          (fun i _ ↦ one_sub_le_exp_neg (x i * t))
      refine h1.trans (le_of_eq ?_)
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, hsub_sum]
      ring_nf
    have hA0_exp : A0 x j ≤ ∫ t in (0 : ℝ)..1, Real.exp (-(s - x j) * t) := by
      unfold A0
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ hpt
      · exact (continuous_finsetProd _ fun i _ ↦
          continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
      · exact (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).intervalIntegrable _ _
    by_cases hhalf : x j ≤ s / 2
    · rw [ite_eq_left hhalf, one_mul]
      have hsj_pos : 0 < s - x j := by linarith
      rw [integral_exp_neg_mul hsj_pos] at hA0_exp
      refine hA0_exp.trans ?_
      have hexp_le : Real.exp (-s) ≤ Real.exp (-(s - x j)) :=
        Real.exp_le_exp.mpr (by linarith [(hx01 j).1])
      have hnum_le : 1 - Real.exp (-(s - x j)) ≤ 1 - Real.exp (-s) := by linarith
      have hdiv1 : (1 - Real.exp (-(s - x j))) / (s - x j) ≤ (1 - Real.exp (-s)) / (s - x j) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hsj_pos)
      refine hdiv1.trans ?_
      have hratio : (1 - Real.exp (-s)) / (s - x j) = F * (s / (s - x j)) := by
        dsimp only [F]; field_simp [hs_pos.ne', hsj_pos.ne']
      rw [hratio]
      refine mul_le_mul_of_nonneg_left ?_ hF_nn
      have hfrac : s / (s - x j) ≤ 1 + 2 * x j / s := by
        have h1 : s / (s - x j) = 1 + x j / (s - x j) := by
          field_simp [hsj_pos.ne']; ring
        rw [h1]
        have h2 : x j / (s - x j) ≤ x j / (s / 2) :=
          div_le_div_of_nonneg_left (le_of_lt (hx01 j).1) (by linarith) (by linarith)
        have h3 : x j / (s / 2) = 2 * x j / s := by field_simp [hs_pos.ne']
        linarith
      exact hfrac.trans (by linarith [Real.add_one_le_exp (2 * x j / s)])
    · rw [ite_eq_right hhalf]
      have hA0_e : A0 x j ≤ Real.exp 1 * F := by
        refine hA0_exp.trans ?_
        have hle_int : ∫ t in (0 : ℝ)..1, Real.exp (-(s - x j) * t) ≤
            ∫ t in (0 : ℝ)..1, Real.exp 1 * Real.exp (-s * t) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
          · exact (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).intervalIntegrable _ _
          · exact (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable _ _
          · rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have := (hx01 j).2; nlinarith [ht.1, ht.2]
        refine hle_int.trans (le_of_eq ?_)
        rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hs_pos]
      have hexp_ge1 : 1 ≤ Real.exp (2 * x j / s) :=
        Real.one_le_exp (div_nonneg (by linarith [(hx01 j).1]) (le_of_lt hs_pos))
      have hnn : 0 ≤ Real.exp 1 * F := by positivity
      nlinarith
  have hprod_le : ∏ j : Fin n, A0 x j ≤
      ∏ j : Fin n, ((if x j ≤ s / 2 then 1 else Real.exp 1) * F * Real.exp (2 * x j / s)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ hA0_le j)
    unfold A0
    exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
  refine hprod_le.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hsum_exp : ∑ j : Fin n, 2 * x j / s = 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change 2 * s / s = 2
    field_simp [hs_pos.ne']
  rw [hsum_exp]
  have hbig_card : ((Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ x j ≤ s / 2)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    by_contra hne
    have h1 : s / 2 < x j₁ := not_le.mp (mem_filter.mp hj₁).2
    have h2 : s / 2 < x j₂ := not_le.mp (mem_filter.mp hj₂).2
    have hpair : x j₁ + x j₂ ≤ s := by
      have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ le_of_lt (hx01 i).1)
      rwa [Finset.sum_pair hne] at hle
    linarith
  have hprod_e : (∏ j : Fin n, if x j ≤ s / 2 then (1 : ℝ) else Real.exp 1) ≤ Real.exp 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hge1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    calc (Real.exp 1) ^ ((Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ x j ≤ s / 2)).card
        ≤ (Real.exp 1) ^ 1 := pow_le_pow_right₀ hge1 hbig_card
      _ = Real.exp 1 := pow_one _
  have h3 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have hFpow_nn : 0 ≤ F ^ n := pow_nonneg hF_nn n
  have he2_nn : 0 ≤ Real.exp 2 := le_of_lt (Real.exp_pos 2)
  change (∏ j : Fin n, if x j ≤ s / 2 then (1 : ℝ) else Real.exp 1) * F ^ n * Real.exp 2 ≤
    Real.exp 3 * F ^ n
  calc (∏ j : Fin n, if x j ≤ s / 2 then (1 : ℝ) else Real.exp 1) * F ^ n * Real.exp 2
      ≤ Real.exp 1 * F ^ n * Real.exp 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_e hFpow_nn) he2_nn
    _ = (Real.exp 1 * Real.exp 2) * F ^ n := by ring
    _ = Real.exp 3 * F ^ n := by rw [h3]

lemma lintegral_Ioi_exp_mul_one_sub_pow_le (n : ℕ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) ≤
      ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) := by
  let g : ℝ → ENNReal := fun s ↦ ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n)
  have hsup : ∀ s : ℝ, Set.indicator (Set.Ioi (0 : ℝ)) g s =
      ⨆ k : ℕ, Set.indicator (Set.Ioc (0 : ℝ) (k : ℝ)) g s := by
    intro s
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hs]
      refine le_antisymm ?_ ?_
      · obtain ⟨k, hk⟩ := exists_nat_ge s
        refine le_iSup_of_le k ?_
        rw [Set.indicator_of_mem (show s ∈ Set.Ioc (0 : ℝ) (k : ℝ) from ⟨hs, hk⟩)]
      · refine iSup_le fun k ↦ ?_
        by_cases hsk : s ≤ (k : ℝ)
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioc (0 : ℝ) (k : ℝ) from ⟨hs, hsk⟩)]
        · rw [Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc (0 : ℝ) (k : ℝ)) ↦ hsk h.2)]; exact bot_le
    · rw [Set.indicator_of_notMem hs]
      symm
      refine eq_bot_iff.mpr (iSup_le fun k ↦ ?_)
      rw [Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc (0 : ℝ) (k : ℝ)) ↦ hs h.1)]
      exact le_rfl
  rw [← lintegral_indicator measurableSet_Ioi]
  have hsup_fn : Set.indicator (Set.Ioi (0 : ℝ)) g =
      fun s ↦ ⨆ k : ℕ, Set.indicator (Set.Ioc (0 : ℝ) (k : ℝ)) g s := funext hsup
  rw [hsup_fn, lintegral_iSup]
  · refine iSup_le fun k ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc]
    have hnn : ∀ s ∈ Set.Ioc (0 : ℝ) (k : ℝ),
        0 ≤ Real.exp (-s) * (1 - Real.exp (-s)) ^ n := by
      intro s hs
      have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith) n)
    have hint : IntegrableOn (fun s ↦ Real.exp (-s) * (1 - Real.exp (-s)) ^ n)
        (Set.Ioc (0 : ℝ) (k : ℝ)) volume :=
      ((Real.continuous_exp.comp continuous_neg).mul
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg k)]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (k : ℝ),
        HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
          (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-s)) s := by
        have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        exact ((hasDerivAt_const s (1 : ℝ)).sub he).congr_deriv (by ring)
      have h2 := ((h1.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ))
      refine h2.congr_deriv ?_
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast; field_simp [hne]
    have hint_iv : IntervalIntegrable
        (fun s ↦ Real.exp (-s) * (1 - Real.exp (-s)) ^ n) volume 0 (k : ℝ) :=
      ((Real.continuous_exp.comp continuous_neg).mul
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).intervalIntegrable
        _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    simp only [neg_zero, Real.exp_zero, sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle1 : 1 - Real.exp (-(k : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-(k : ℝ))]
    have hge0 : 0 ≤ 1 - Real.exp (-(k : ℝ)) := by
      have : Real.exp (-(k : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    exact pow_le_one₀ hge0 hle1
  · intro k
    refine Measurable.indicator ?_ measurableSet_Ioc
    exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).mul
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).measurable
  · intro k₁ k₂ hk s
    dsimp only
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (k₁ : ℝ)
    · have hs2 : s ∈ Set.Ioc (0 : ℝ) (k₂ : ℝ) :=
        ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hk)⟩
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs2]
    · rw [Set.indicator_of_notMem hs]; exact bot_le

lemma Jval_empty_le {n : ℕ} (hn : 2 ≤ n) :
    Jval (∅ : Finset (Fin n)) ≤
      Real.exp 3 / ((n - 1).factorial : ℝ) *
        (2 / (((n + 1 : ℕ) : ℝ) * Real.log n) +
          Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hnn_J : ∀ x ∈ unitCube n, 0 ≤ integrandJ (∅ : Finset (Fin n)) x := by
    intro x hx
    have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
    unfold integrandJ
    simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
    refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx01 i).2)
      (Finset.prod_nonneg fun j _ ↦ ?_)
    unfold A0
    exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
  have hint_J : IntegrableOn (integrandJ (∅ : Finset (Fin n))) (unitCube n) volume := by
    refine integrableOn_unitCube_of_continuous ?_
    unfold integrandJ
    simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
    exact (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.sub (continuous_apply i) : Continuous (fun x : Fin n → ℝ ↦ 1 - x i))).mul
      (continuous_finsetProd _ fun j _ ↦ continuous_A0 j)
  let g : ℝ → ENNReal := fun s ↦ ENNReal.ofReal (Real.exp (-s) * ((1 - Real.exp (-s)) / s) ^ n)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.mul
      (((measurable_const.sub (Real.continuous_exp.comp continuous_neg).measurable).div
        measurable_id).pow_const n))
  have hofReal_le : ENNReal.ofReal (Jval (∅ : Finset (Fin n))) ≤
      ENNReal.ofReal (Real.exp 3 / ((n - 1).factorial : ℝ)) *
        ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) := by
    unfold Jval
    rw [ofReal_integral_eq_lintegral_ofReal hint_J
      (ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hnn_J)]
    have hpt : ∀ x ∈ unitCube n,
        ENNReal.ofReal (integrandJ (∅ : Finset (Fin n)) x) ≤
          ENNReal.ofReal (Real.exp 3) * g (∑ i, x i) := by
      intro x hx
      have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 3))]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold integrandJ
      simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
      have h1 : ∏ i : Fin n, (1 - x i) ≤ Real.exp (-(∑ i : Fin n, x i)) := by
        calc ∏ i : Fin n, (1 - x i)
            ≤ ∏ i : Fin n, Real.exp (-x i) :=
              Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hx01 i).2)
                (fun i _ ↦ one_sub_le_exp_neg (x i))
          _ = Real.exp (-(∑ i : Fin n, x i)) := by
              rw [← Real.exp_sum, Finset.sum_neg_distrib]
      have h2 := prod_A0_le hn1 hx
      have hA_nn : 0 ≤ ∏ j : Fin n, A0 x j :=
        Finset.prod_nonneg fun j _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
          Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
      have hmul := mul_le_mul h1 h2 hA_nn (le_of_lt (Real.exp_pos _))
      linarith
    have hstep1 : ∫⁻ x in unitCube n, ENNReal.ofReal (integrandJ (∅ : Finset (Fin n)) x) ≤
        ENNReal.ofReal (Real.exp 3) * ∫⁻ x in unitCube n, g (∑ i, x i) := by
      have hm : Measurable (fun x : Fin n → ℝ ↦ g (∑ i, x i)) :=
        hg_meas.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      rw [← lintegral_const_mul _ hm]
      exact setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hpt
    have hsub : unitCube n ⊆ posOrthant n := fun x hx i _ ↦ (hx i (Set.mem_univ i)).1
    have hstep2 : ∫⁻ x in unitCube n, g (∑ i, x i) ≤
        ∫⁻ x in posOrthant n, g (∑ i, x i) * ∏ _i : Fin n, ENNReal.ofReal (x _i ^ 0) := by
      have hprod1 : ∀ x : Fin n → ℝ,
          g (∑ i, x i) * ∏ _i : Fin n, ENNReal.ofReal (x _i ^ 0) = g (∑ i, x i) := by
        intro x; simp
      simp_rw [hprod1]
      exact lintegral_mono_set hsub
    have horth := lintegral_posOrthant_sum_mul_pow hn1 (fun _ : Fin n ↦ 0) hg_meas
    simp only [Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at horth
    calc ∫⁻ x in unitCube n, ENNReal.ofReal (integrandJ (∅ : Finset (Fin n)) x)
        ≤ ENNReal.ofReal (Real.exp 3) *
            ∫⁻ x in posOrthant n, g (∑ i, x i) * ∏ i : Fin n, ENNReal.ofReal (x i ^ 0) :=
          hstep1.trans (mul_le_mul_right hstep2 _)
      _ = ENNReal.ofReal (Real.exp 3) *
            (ENNReal.ofReal (1 / ((n - 1).factorial : ℝ)) *
              ∫⁻ s in Set.Ioi (0 : ℝ), g s * ENNReal.ofReal (s ^ (n - 1))) := by
          rw [horth]
      _ = ENNReal.ofReal (Real.exp 3 / ((n - 1).factorial : ℝ)) *
            ∫⁻ s in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 3)), mul_one_div]
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          have hs_pos : 0 < s := hs
          dsimp only [g]
          have hnn1 : 0 ≤ Real.exp (-s) * ((1 - Real.exp (-s)) / s) ^ n := by
            have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            exact mul_nonneg (le_of_lt (Real.exp_pos _))
              (pow_nonneg (div_nonneg (by linarith) (le_of_lt hs_pos)) n)
          rw [← ENNReal.ofReal_mul hnn1]
          congr 1
          rw [div_pow, mul_assoc]
          have hpow : s ^ n = s ^ (n - 1) * s := by
            conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
          rw [hpow]
          field_simp [hs_pos.ne']
  let c : ℝ := Real.log n / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) c ∪ Set.Ioi c := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hs; by_cases hsc : s ≤ c; exact Or.inl ⟨hs, hsc⟩; exact Or.inr (lt_of_not_ge hsc)
    · rintro (⟨hs, _⟩ | hsc); exact hs; exact lt_trans hc_pos hsc
  have h1d :
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
        ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n) +
          Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
    rw [hsplit_set]
    refine (lintegral_union_le _ _ _).trans ?_
    have hlow :
        ∫⁻ s in Set.Ioc (0 : ℝ) c,
            ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
          ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
      have hexpc : Real.exp (-c) = 1 / Real.sqrt n := by
        have hsq : Real.exp c ^ 2 = (n : ℝ) := by
          rw [← Real.exp_nat_mul]; dsimp only [c]; ring_nf
          exact Real.exp_log (by positivity)
        have hsqrt : Real.exp c = Real.sqrt n := by
          rw [← hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos c))]
        rw [Real.exp_neg, hsqrt, one_div]
      have hpt_low : ∀ s ∈ Set.Ioc (0 : ℝ) c,
          ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
            ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) *
              ENNReal.ofReal (Real.exp (-s)) := by
        intro s hs
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_split : (1 - Real.exp (-s)) ^ n =
            (1 - Real.exp (-s)) * (1 - Real.exp (-s)) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
        have h1 : (1 - Real.exp (-s)) / s ≤ 1 := by
          rw [div_le_one hs.1]; linarith [one_sub_le_exp_neg s]
        have h2 : 1 - Real.exp (-s) ≤ Real.exp (-(1 / Real.sqrt n)) := by
          have hexp_le : Real.exp (-c) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith [hs.2])
          rw [hexpc] at hexp_le
          linarith [one_sub_le_exp_neg (1 / Real.sqrt n)]
        have hnn_base : 0 ≤ 1 - Real.exp (-s) := by
          have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
          linarith
        have h3 : (1 - Real.exp (-s)) ^ (n - 1) ≤
            Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) := by
          calc (1 - Real.exp (-s)) ^ (n - 1)
              ≤ (Real.exp (-(1 / Real.sqrt n))) ^ (n - 1) := pow_le_pow_left₀ hnn_base h2 _
            _ = Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have hrew : Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s =
            ((1 - Real.exp (-s)) / s) * (1 - Real.exp (-s)) ^ (n - 1) * Real.exp (-s) := by
          rw [hpow_split]; ring
        rw [hrew]
        have h4 : ((1 - Real.exp (-s)) / s) * (1 - Real.exp (-s)) ^ (n - 1) ≤
            1 * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) :=
          mul_le_mul h1 h3 (pow_nonneg hnn_base _) zero_le_one
        have he_nn : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
        nlinarith
      calc ∫⁻ s in Set.Ioc (0 : ℝ) c,
              ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s)
          ≤ ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) *
              ∫⁻ s in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (Real.exp (-s)) := by
            have hm : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s))) :=
              ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable
            rw [← lintegral_const_mul _ hm]
            exact setLIntegral_mono' measurableSet_Ioc hpt_low
        _ ≤ ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) * ENNReal.ofReal 1 := by
            refine mul_le_mul_right ?_ _
            have hint_e : IntegrableOn (fun s ↦ Real.exp (-s)) (Set.Ioc (0 : ℝ) c) volume :=
              (Real.continuous_exp.comp continuous_neg).integrableOn_Ioc
            rw [← ofReal_integral_eq_lintegral_ofReal hint_e
              (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ le_of_lt (Real.exp_pos _))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← intervalIntegral.integral_of_le (le_of_lt hc_pos)]
            have hd : ∀ s ∈ Set.uIcc (0 : ℝ) c,
                HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-s)) s := by
              intro s _
              exact ((hasDerivAt_neg s).exp.neg).congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
            simp only [neg_zero, Real.exp_zero, sub_neg_eq_add]
            linarith [Real.exp_pos (-c)]
        _ = ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by simp
    have hhigh :
        ∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
          ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n)) := by
      have hpt_high : ∀ s ∈ Set.Ioi c,
          ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
            ENNReal.ofReal (2 / Real.log n) *
              ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) := by
        intro s hs
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs_pos : 0 < s := lt_trans hc_pos hs
        have hinv : 1 / s ≤ 2 / Real.log n := by
          have : 1 / s ≤ 1 / c := one_div_le_one_div_of_le hc_pos (le_of_lt hs)
          have heq : 1 / c = 2 / Real.log n := by dsimp only [c]; field_simp [hlog_pos.ne']
          linarith
        have hnn : 0 ≤ Real.exp (-s) * (1 - Real.exp (-s)) ^ n := by
          have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith) n)
        calc Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s
            = (1 / s) * (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) := by ring
          _ ≤ (2 / Real.log n) * (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) :=
              mul_le_mul_of_nonneg_right hinv hnn
      calc ∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s)
          ≤ ENNReal.ofReal (2 / Real.log n) *
              ∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) := by
            have hm : Measurable (fun s : ℝ ↦
                ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n)) :=
              ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).mul
                ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).measurable
            rw [← lintegral_const_mul _ hm]
            exact setLIntegral_mono' measurableSet_Ioi hpt_high
        _ ≤ ENNReal.ofReal (2 / Real.log n) *
              ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) :=
            mul_le_mul_right (lintegral_mono_set (Set.Ioi_subset_Ioi (le_of_lt hc_pos))) _
        _ ≤ ENNReal.ofReal (2 / Real.log n) * ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_right (lintegral_Ioi_exp_mul_one_sub_pow_le n) _
        _ = ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc (∫⁻ s in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s)) +
          (∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s))
        ≤ ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) +
            ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n)) := add_le_add hlow hhigh
      _ = ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n) +
            Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  have hfinal := hofReal_le.trans (mul_le_mul_right h1d _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hfinal
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal

lemma eventually_expectedNumStableMatchings_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      StableMarriage.Unbalanced.expectedNumStableMatchings n (n + 1) ≤
        C₁ * (n : ℝ) / Real.log n := by
  refine ⟨3 * Real.exp 3, by positivity, ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt n / 2) ^ 4 * Real.exp (-(Real.sqrt n / 2)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n / 2) Filter.atTop Filter.atTop := by
      have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact hsqrt.atTop_div_const (by norm_num)
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h1
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt n / 2) ^ 4 * Real.exp (-(Real.sqrt n / 2)) ≤ (1 / 32 : ℝ) :=
    htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))
  filter_upwards [Filter.eventually_ge_atTop 4, hev_small] with n hn hsmall
  have hn2 : 2 ≤ n := by omega
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog_le_n : Real.log n ≤ n := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)]
  rw [expectedNumStableMatchings_eq_Jval]
  have hJ := Jval_empty_le hn2
  have hfac_ratio :
      ((n + 1).factorial : ℝ) / ((n - 1).factorial : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have h1 : (n + 1).factorial = (n + 1) * n * (n - 1).factorial := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      ring
    rw [h1]
    have hne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hne]
  have hbound1 :
      ((n + 1).factorial : ℝ) * Jval (∅ : Finset (Fin n)) ≤
        Real.exp 3 * (2 * (n : ℝ) / Real.log n +
          (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
    have hmul := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ ((n + 1).factorial : ℝ))
    refine hmul.trans (le_of_eq ?_)
    have hrew : ((n + 1).factorial : ℝ) * (Real.exp 3 / ((n - 1).factorial : ℝ)) =
        Real.exp 3 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      rw [← hfac_ratio]; ring
    rw [← mul_assoc, hrew]
    have hnp1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hnp1, hlog_pos.ne']
  refine hbound1.trans ?_
  have hexp_tail :
      (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤ 1 := by
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have harg : Real.sqrt n / 2 ≤ ((n - 1 : ℕ) : ℝ) / Real.sqrt n := by
      rw [div_le_div_iff₀ (by norm_num) hsqrt_pos, Real.mul_self_sqrt (by positivity)]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hexp_le : Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤
        Real.exp (-(Real.sqrt n / 2)) := Real.exp_le_exp.mpr (by linarith)
    have hpow4 : (Real.sqrt n / 2) ^ 4 = (n : ℝ) ^ 2 / 16 := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      calc (Real.sqrt n / 2) ^ 4 = (Real.sqrt n ^ 2) ^ 2 / 16 := by ring
        _ = (n : ℝ) ^ 2 / 16 := by rw [hsq]
    have hnn_poly : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      push_cast
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have he_nn : 0 ≤ Real.exp (-(Real.sqrt n / 2)) := le_of_lt (Real.exp_pos _)
    have h1 : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤
        2 * (n : ℝ) ^ 2 * Real.exp (-(Real.sqrt n / 2)) :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hnn_poly he_nn)
    rw [hpow4] at hsmall
    linarith
  have hone_le : (1 : ℝ) ≤ (n : ℝ) / Real.log n := (one_le_div hlog_pos).mpr hlog_le_n
  have he3_nn : 0 ≤ Real.exp 3 := le_of_lt (Real.exp_pos 3)
  have hsum_le :
      2 * (n : ℝ) / Real.log n +
        (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤
      3 * ((n : ℝ) / Real.log n) := by
    have : 2 * (n : ℝ) / Real.log n = 2 * ((n : ℝ) / Real.log n) := by ring
    linarith
  calc Real.exp 3 * (2 * (n : ℝ) / Real.log n +
          (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)))
      ≤ Real.exp 3 * (3 * ((n : ℝ) / Real.log n)) := mul_le_mul_of_nonneg_left hsum_le he3_nn
    _ = 3 * Real.exp 3 * (n : ℝ) / Real.log n := by ring

/- ### Module 5: Second Moment Asymptotic Lower Bound -/

lemma tendsto_log_add_one_div_sqrt :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log n + 1) / Real.sqrt n) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  ring

set_option maxHeartbeats 800000 in
lemma integrandJ_lower_on_omega {n : ℕ} (hn : 300 ≤ n)
    (hL2 : (2 : ℝ) ≤ Real.log n)
    (hrat : (Real.log n + 1) / Real.sqrt n ≤ (1 / 400 : ℝ))
    (D : Finset (Fin n)) (hD : D.card ≤ 2 * (Nat.sqrt n / 4))
    {x : Fin n → ℝ} (hx_pos : x ∈ posOrthant n)
    (hx_sum : ∑ i, x i ∈ Set.Icc (Real.log n) (Real.log n + 1))
    (hx_sq : ∑ i, x i ^ 2 ≤ 16 * (Real.log n + 1) ^ 2 / (n : ℝ)) :
    (Real.exp (-260) / 2 / (n : ℝ)) *
        ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + D.card)) ≤
      integrandJ D x := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : 1 ≤ n := by omega
  let m : ℕ := D.card
  let L : ℝ := Real.log n
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt n / 2 := by
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (le_of_lt hn_pos), sq]
      exact_mod_cast Nat.sqrt_le n
    have h3 : (m : ℝ) * 2 ≤ (Nat.sqrt n : ℝ) := by
      have : m * 2 ≤ Nat.sqrt n := by omega
      exact_mod_cast this
    linarith
  have hm_le_n : m ≤ n := by
    have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  let lam : ℝ := 16 * (L + 1) ^ 2 / (n : ℝ)
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_le : lam ≤ 1 / 4 := by
    have hrew : lam = 16 * ((L + 1) / Real.sqrt n) ^ 2 := by
      dsimp only [lam]; rw [div_pow, hsqrt_sq]; ring
    rw [hrew]
    have hnn : 0 ≤ (L + 1) / Real.sqrt n := by positivity
    nlinarith [hrat]
  have hx_half : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2 := by
    intro i
    have hpos : 0 < x i := hx_pos i (Set.mem_univ i)
    have hsq_le : x i ^ 2 ≤ 1 / 4 := by
      have hterm : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n ↦ x j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      linarith [hx_sq, hlam_le]
    exact ⟨hpos, by nlinarith⟩
  let s : ℝ := ∑ i : Fin n, x i
  let Q : ℝ := ∑ i : Fin n, x i ^ 2
  have hsL : L ≤ s := hx_sum.1
  have hsU : s ≤ L + 1 := hx_sum.2
  have hs_pos : 0 < s := by linarith
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hQ_le : Q ≤ lam := hx_sq
  have hprod_1x : Real.exp (-2) / (n : ℝ) ≤ ∏ i : Fin n, (1 - x i) := by
    have h1 : ∏ i : Fin n, Real.exp (-x i - x i ^ 2) ≤ ∏ i : Fin n, (1 - x i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ le_of_lt (Real.exp_pos _))
        (fun i _ ↦ exp_neg_sub_sq_le_one_sub (le_of_lt (hx_half i).1) (hx_half i).2)
    refine le_trans ?_ h1
    rw [← Real.exp_sum]
    have hsum : ∑ i : Fin n, (-x i - x i ^ 2) = -s - Q := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; rfl
    rw [hsum]
    have hexpL : Real.exp (-L) = 1 / (n : ℝ) := by
      rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
    have h2 : Real.exp (-2) / (n : ℝ) = Real.exp (-(L + 1) - 1) := by
      have : Real.exp (-(L + 1) - 1) = Real.exp (-2) * Real.exp (-L) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this, hexpL]; ring
    rw [h2]
    exact Real.exp_le_exp.mpr (by linarith [hlam_le])
  have hprod_t_lb : ∀ (j : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      Real.exp (-s * t) * (1 - Q * t ^ 2) ≤ ∏ i ∈ Finset.univ.erase j, (1 - x i * t) := by
    intro j t ht
    have h1 : ∏ i : Fin n, (1 - x i * t) ≤ ∏ i ∈ Finset.univ.erase j, (1 - x i * t) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
      have hfac : 1 - x j * t ≤ 1 := by have := (hx_half j).1; nlinarith [ht.1]
      have hnn : 0 ≤ ∏ i ∈ Finset.univ.erase j, (1 - x i * t) :=
        Finset.prod_nonneg fun i _ ↦ by have := hx_half i; nlinarith [ht.1, ht.2]
      nlinarith
    refine le_trans ?_ h1
    have h2 : ∏ i : Fin n, Real.exp (-(x i * t) - (x i * t) ^ 2) ≤
        ∏ i : Fin n, (1 - x i * t) :=
      Finset.prod_le_prod₀ (fun i _ ↦ le_of_lt (Real.exp_pos _)) fun i _ ↦
        exp_neg_sub_sq_le_one_sub (by have := (hx_half i).1; nlinarith [ht.1])
          (by have := (hx_half i).2; nlinarith [ht.1, ht.2])
    refine le_trans ?_ h2
    rw [← Real.exp_sum]
    have hsum : ∑ i : Fin n, (-(x i * t) - (x i * t) ^ 2) = -s * t + -(Q * t ^ 2) := by
      have hterm : ∀ i : Fin n, -(x i * t) - (x i * t) ^ 2 = -(x i * t) + -(x i ^ 2 * t ^ 2) :=
        fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      change -(s * t) + -(Q * t ^ 2) = _
      ring
    rw [hsum, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    linarith [Real.add_one_le_exp (-(Q * t ^ 2))]
  have hexp_s : Real.exp (-s) ≤ 1 / (n : ℝ) := by
    calc Real.exp (-s) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  have hQ_s2 : Q / s ^ 2 ≤ 64 / (n : ℝ) := by
    have hLs : (L + 1) / L ≤ 2 := by rw [div_le_iff₀ hL_pos]; linarith
    have h1 : Q / s ^ 2 ≤ lam / L ^ 2 :=
      div_le_div₀ (le_of_lt hlam_pos) hQ_le (sq_pos_of_pos hL_pos)
        (sq_le_sq' (by linarith) hsL)
    refine h1.trans ?_
    have h2 : lam / L ^ 2 = 16 * ((L + 1) / L) ^ 2 / (n : ℝ) := by
      dsimp only [lam]; field_simp [hn_pos.ne', hL_pos.ne']
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
    have hnn : 0 ≤ (L + 1) / L := by positivity
    nlinarith
  have hA0_lb : ∀ j : Fin n, (1 - 129 / (n : ℝ)) / s ≤ A0 x j := by
    intro j
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t) * (1 - Q * t ^ 2))
        volume 0 1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable
        _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ∏ i ∈ Finset.univ.erase j, (1 - x i * t))
        volume 0 1 :=
      (continuous_finsetProd _ fun i _ ↦
        continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hmon : ∫ t in (0 : ℝ)..1, Real.exp (-s * t) * (1 - Q * t ^ 2) ≤ A0 x j :=
      intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 (hprod_t_lb j)
    refine le_trans ?_ hmon
    have hrew : (fun t : ℝ ↦ Real.exp (-s * t) * (1 - Q * t ^ 2)) =
        fun t ↦ Real.exp (-s * t) - Q * (t ^ 2 * Real.exp (-s * t)) := by ext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t)) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Q * (t ^ 2 * Real.exp (-s * t))) volume 0 1 :=
      (continuous_const.mul ((continuous_id.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_exp_neg_mul hs_pos]
    have hsq := integral_sq_mul_exp_neg_mul_le hs_pos
    have hstep : (1 - Real.exp (-s)) / s - Q * (2 / s ^ 3) ≤
        (1 - Real.exp (-s)) / s - Q * ∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-s * t) := by
      nlinarith
    refine le_trans ?_ hstep
    have hcomb : (1 - Real.exp (-s)) / s - Q * (2 / s ^ 3) =
        (1 - Real.exp (-s) - 2 * (Q / s ^ 2)) / s := by field_simp [hs_pos.ne']
    rw [hcomb]
    have h129 : (1 : ℝ) / (n : ℝ) + 2 * (64 / (n : ℝ)) = 129 / (n : ℝ) := by ring
    exact div_le_div_of_nonneg_right (by linarith only [hexp_s, hQ_s2, h129]) (le_of_lt hs_pos)
  have hA1_lb : ∀ j : Fin n, (1 - 400 * (L + 1) / (n : ℝ)) / s ^ 2 ≤ A1 x j := by
    intro j
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t * (Real.exp (-s * t) * (1 - Q * t ^ 2)))
        volume 0 1 :=
      (continuous_id.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))))).intervalIntegrable
        _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * ∏ i ∈ Finset.univ.erase j, (1 - x i * t))
        volume 0 1 := by
      apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_id
      exact continuous_finsetProd (Finset.univ.erase j)
        (f := fun i (t : ℝ) ↦ 1 - x i * t) fun i _ ↦ by fun_prop
    have hmon : ∫ t in (0 : ℝ)..1, t * (Real.exp (-s * t) * (1 - Q * t ^ 2)) ≤ A1 x j :=
      intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun t ht ↦
        mul_le_mul_of_nonneg_left (hprod_t_lb j t ht) ht.1
    refine le_trans ?_ hmon
    have hrew : (fun t : ℝ ↦ t * (Real.exp (-s * t) * (1 - Q * t ^ 2))) =
        fun t ↦ t * Real.exp (-s * t) - Q * (t ^ 3 * Real.exp (-s * t)) := by ext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-s * t)) volume 0 1 :=
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Q * (t ^ 3 * Real.exp (-s * t))) volume 0 1 :=
      (continuous_const.mul ((continuous_id.pow 3).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_mul_exp_neg_mul hs_pos]
    have hcube := integral_cube_mul_exp_neg_mul_le hs_pos
    have hstep : (1 - (1 + s) * Real.exp (-s)) / s ^ 2 - Q * (6 / s ^ 4) ≤
        (1 - (1 + s) * Real.exp (-s)) / s ^ 2 -
          Q * ∫ t in (0 : ℝ)..1, t ^ 3 * Real.exp (-s * t) := by
      nlinarith
    refine le_trans ?_ hstep
    have hcomb : (1 - (1 + s) * Real.exp (-s)) / s ^ 2 - Q * (6 / s ^ 4) =
        (1 - (1 + s) * Real.exp (-s) - 6 * (Q / s ^ 2)) / s ^ 2 := by field_simp [hs_pos.ne']
    rw [hcomb]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
    have h1s_exp : (1 + s) * Real.exp (-s) ≤ 2 * (L + 1) / (n : ℝ) := by
      have h1s : 1 + s ≤ 2 * (L + 1) := by linarith only [hsU, hL2]
      have hmul := mul_le_mul h1s hexp_s (le_of_lt (Real.exp_pos _)) (by linarith only [hL2])
      have hmul_eq : 2 * (L + 1) * (1 / (n : ℝ)) = 2 * (L + 1) / (n : ℝ) := by ring
      linarith only [hmul, hmul_eq]
    have h6Q : 6 * (Q / s ^ 2) ≤ 384 * (L + 1) / (n : ℝ) := by
      have h384_eq : 6 * (64 / (n : ℝ)) = 384 / (n : ℝ) := by ring
      have h6le : 6 * (Q / s ^ 2) ≤ 384 / (n : ℝ) := by linarith only [hQ_s2, h384_eq]
      have h384 : 384 / (n : ℝ) ≤ 384 * (L + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hL2]) (le_of_lt hn_pos)
      linarith only [h6le, h384]
    have h400 : 2 * (L + 1) / (n : ℝ) + 384 * (L + 1) / (n : ℝ) ≤ 400 * (L + 1) / (n : ℝ) := by
      have hnn : 0 ≤ (L + 1) / (n : ℝ) := by positivity
      have ha : 2 * (L + 1) / (n : ℝ) + 384 * (L + 1) / (n : ℝ) =
          386 * ((L + 1) / (n : ℝ)) := by ring
      have hb : 400 * (L + 1) / (n : ℝ) = 400 * ((L + 1) / (n : ℝ)) := by ring
      linarith only [hnn, ha, hb]
    linarith only [h1s_exp, h6Q, h400]
  have hA0_prod : Real.exp (-258) / s ^ (n - m) ≤ ∏ j ∈ Finset.univ \ D, A0 x j := by
    have hw_nn : 0 ≤ 129 / (n : ℝ) := by positivity
    have hw_le : 129 / (n : ℝ) ≤ 1 / 2 := by
      have hn300 : (300 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hbase_nn : 0 ≤ (1 - 129 / (n : ℝ)) / s :=
      div_nonneg (by linarith only [hw_le]) (le_of_lt hs_pos)
    have h1 : ∏ _j ∈ Finset.univ \ D, ((1 - 129 / (n : ℝ)) / s) ≤
        ∏ j ∈ Finset.univ \ D, A0 x j :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hbase_nn) (fun j _ ↦ hA0_lb j)
    refine le_trans ?_ h1
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin, div_pow]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hs_pos) _)
    have hbase_ge : Real.exp (-258 / (n : ℝ)) ≤ 1 - 129 / (n : ℝ) := by
      have h2 := exp_neg_sub_sq_le_one_sub hw_nn hw_le
      refine le_trans ?_ h2
      refine Real.exp_le_exp.mpr ?_
      have hsq : (129 / (n : ℝ)) ^ 2 ≤ 129 / (n : ℝ) := by nlinarith only [hw_le, hw_nn]
      have h2x : -258 / (n : ℝ) = -2 * (129 / (n : ℝ)) := by ring
      linarith only [hsq, h2x]
    calc Real.exp (-258) = Real.exp (-258 / (n : ℝ)) ^ n := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
      _ ≤ (1 - 129 / (n : ℝ)) ^ n :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase_ge n
      _ ≤ (1 - 129 / (n : ℝ)) ^ (n - m) :=
          pow_le_pow_of_le_one (by linarith only [hw_le]) (by linarith only [hw_nn])
            (Nat.sub_le n m)
  have hA1_prod : (1 / 2 : ℝ) / s ^ (2 * m) ≤ ∏ j ∈ D, A1 x j := by
    have hw_le : 400 * (L + 1) / (n : ℝ) ≤ 1 := by
      have h1 : 400 * (L + 1) / (n : ℝ) = 400 * ((L + 1) / Real.sqrt n) / Real.sqrt n := by
        have : 400 * ((L + 1) / Real.sqrt n) / Real.sqrt n =
            400 * (L + 1) / Real.sqrt n ^ 2 := by ring
        rw [this, hsqrt_sq]
      rw [h1]
      have hsqrt1 : 1 ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      rw [div_le_one hsqrt_pos]
      linarith [hrat]
    have hbase_nn : 0 ≤ (1 - 400 * (L + 1) / (n : ℝ)) / s ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg s)
    have h1 : ∏ _j ∈ D, ((1 - 400 * (L + 1) / (n : ℝ)) / s ^ 2) ≤ ∏ j ∈ D, A1 x j :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hbase_nn) (fun j _ ↦ hA1_lb j)
    refine le_trans ?_ h1
    rw [Finset.prod_const, div_pow, ← pow_mul]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hs_pos) _)
    have hber := one_sub_mul_le_pow hw_le m
    refine le_trans ?_ hber
    have hm_err : (m : ℝ) * (400 * (L + 1) / (n : ℝ)) ≤ 1 / 2 := by
      calc (m : ℝ) * (400 * (L + 1) / (n : ℝ))
          ≤ (Real.sqrt n / 2) * (400 * (L + 1) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_le_sqrt (by positivity)
        _ = 200 * ((L + 1) / Real.sqrt n) := by
            field_simp [hsqrt_pos.ne', hn_pos.ne']
            rw [hsqrt_sq]; ring
        _ ≤ 1 / 2 := by linarith [hrat]
    linarith
  have hprod_A : Real.exp (-258) / 2 / s ^ (n + m) ≤
      ∏ j : Fin n, if j ∈ D then A1 x j else A0 x j := by
    have hsplit_prod :
        (∏ j : Fin n, if j ∈ D then A1 x j else A0 x j) =
          (∏ j ∈ D, A1 x j) * (∏ j ∈ Finset.univ \ D, A0 x j) := by
      rw [Finset.prod_ite]
      congr 1
      · refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext j; simp
      · refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext j; simp
    rw [hsplit_prod]
    have hA0_nn : 0 ≤ Real.exp (-258) / s ^ (n - m) :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt hs_pos) _)
    have hA1_nn : 0 ≤ ∏ j ∈ D, A1 x j :=
      le_trans (div_nonneg (by norm_num) (pow_nonneg (le_of_lt hs_pos) _)) hA1_prod
    have hmul := mul_le_mul hA1_prod hA0_prod hA0_nn hA1_nn
    refine le_trans (le_of_eq ?_) hmul
    have hpow : s ^ (2 * m) * s ^ (n - m) = s ^ (n + m) := by
      rw [← pow_add]; congr 1; omega
    rw [div_mul_div_comm, hpow]; ring
  unfold integrandJ
  have hxD_nn : 0 ≤ ∏ i ∈ D, x i := Finset.prod_nonneg fun i _ ↦ le_of_lt (hx_half i).1
  have hPA_nn : 0 ≤ Real.exp (-258) / 2 / s ^ (n + m) :=
    div_nonneg (by positivity) (pow_nonneg (le_of_lt hs_pos) _)
  have h1x_nn : 0 ≤ ∏ i : Fin n, (1 - x i) :=
    le_trans (by positivity) hprod_1x
  have hcomb1 := mul_le_mul hprod_1x hprod_A hPA_nn h1x_nn
  have hcomb2 := mul_le_mul_of_nonneg_left hcomb1 hxD_nn
  have hexp260 : Real.exp (-2) * Real.exp (-258) = Real.exp (-260) := by
    rw [← Real.exp_add]; norm_num
  have hlhs_eq :
      (Real.exp (-260) / 2 / (n : ℝ)) * ((∏ i ∈ D, x i) / s ^ (n + m)) =
        (∏ i ∈ D, x i) * ((Real.exp (-2) / (n : ℝ)) * (Real.exp (-258) / 2 / s ^ (n + m))) := by
    rw [← hexp260]; ring
  rw [hlhs_eq]
  simpa only [mul_assoc] using hcomb2

lemma omega_mass_lower {n : ℕ} (hn1 : 1 ≤ n) (hL_pos : 0 < Real.log n)
    (D : Finset (Fin n)) :
    let L := Real.log n
    let lam := 16 * (L + 1) ^ 2 / (n : ℝ)
    let Ω : Set (Fin n → ℝ) :=
      {x | (x ∈ posOrthant n ∧ ∑ i, x i ∈ Set.Icc L (L + 1)) ∧ ∑ i, x i ^ 2 ≤ lam}
    ENNReal.ofReal ((5 / 8 : ℝ) / (((n + D.card - 1).factorial : ℝ) * (L + 1))) ≤
      ∫⁻ x in Ω, ENNReal.ofReal ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + D.card)) := by
  intro L lam Ω
  have hn_pos : (0 : ℝ) < n := by positivity
  have hLp1_pos : 0 < L + 1 := by linarith
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let m : ℕ := D.card
  let R : Set (Fin n → ℝ) := {x | x ∈ posOrthant n ∧ ∑ i, x i ∈ Set.Icc L (L + 1)}
  have hR_meas : MeasurableSet R :=
    (measurableSet_posOrthant n).inter
      (measurableSet_Icc.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
  have hΩ_meas : MeasurableSet Ω :=
    hR_meas.inter (measurableSet_Iic.preimage
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2))
  let h_w : (Fin n → ℝ) → ENNReal := fun x ↦
    ENNReal.ofReal ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + m))
  let I_inv : ENNReal := ∫⁻ s in Set.Icc L (L + 1), ENNReal.ofReal (1 / s)
  have hI_inv_ge : ENNReal.ofReal (1 / (L + 1)) ≤ I_inv := by
    have hvol : volume (Set.Icc L (L + 1)) = 1 := by rw [Real.volume_Icc]; norm_num
    calc ENNReal.ofReal (1 / (L + 1))
        = ENNReal.ofReal (1 / (L + 1)) * volume (Set.Icc L (L + 1)) := by rw [hvol, mul_one]
      _ = ∫⁻ _s in Set.Icc L (L + 1), ENNReal.ofReal (1 / (L + 1)) := by rw [setLIntegral_const]
      _ ≤ I_inv := setLIntegral_mono' measurableSet_Icc fun s hs ↦
          ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by linarith [hs.1]) hs.2)
  have hI_inv_lt_top : I_inv < ⊤ := by
    have hle : I_inv ≤ ENNReal.ofReal (1 / L) * volume (Set.Icc L (L + 1)) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Icc fun s hs ↦
        ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hL_pos hs.1)
    rw [Real.volume_Icc] at hle
    exact lt_of_le_of_lt hle (by simp [ENNReal.ofReal_lt_top])
  let f_s : ℝ → ENNReal := Set.indicator (Set.Icc L (L + 1))
    (fun s ↦ ENNReal.ofReal (1 / s ^ (n + m)))
  have hf_s_meas : Measurable f_s :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const _))).indicator
      measurableSet_Icc
  let aD : Fin n → ℕ := fun i ↦ if i ∈ D then 1 else 0
  have haD_sum : ∑ i : Fin n, (aD i + 1) - 1 = n + m - 1 := by
    have h1 : ∑ i : Fin n, aD i = m := by dsimp only [aD, m]; rw [Finset.sum_boole]; simp
    have h2 : ∑ i : Fin n, (aD i + 1) = (∑ i : Fin n, aD i) + n := by
      rw [Finset.sum_add_distrib]; simp
    rw [h2, h1]; omega
  have haD_fac : (∏ i : Fin n, ((aD i).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp only [aD]; split_ifs <;> simp
  have hR_main : ∫⁻ x in R, h_w x =
      ENNReal.ofReal (1 / ((n + m - 1).factorial : ℝ)) * I_inv := by
    have hrew_R : ∫⁻ x in R, h_w x =
        ∫⁻ x in posOrthant n, f_s (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ aD i) := by
      rw [← lintegral_indicator hR_meas, ← lintegral_indicator (measurableSet_posOrthant n)]
      congr 1; ext x
      by_cases hx : x ∈ posOrthant n
      · rw [Set.indicator_of_mem hx]
        by_cases hs : ∑ i, x i ∈ Set.Icc L (L + 1)
        · rw [Set.indicator_of_mem (show x ∈ R from ⟨hx, hs⟩)]
          dsimp only [f_s, h_w]
          rw [Set.indicator_of_mem hs]
          have hs_pos : 0 < ∑ i, x i := by linarith [hs.1]
          have hprod_eq : (∏ i : Fin n, ENNReal.ofReal (x i ^ aD i)) =
              ENNReal.ofReal (∏ i ∈ D, x i) := by
            rw [← ENNReal.ofReal_prod_of_nonneg
              (fun i _ ↦ pow_nonneg (le_of_lt (hx i (Set.mem_univ i))) _)]
            congr 1
            have hterm : ∀ i : Fin n, x i ^ aD i = if i ∈ D then x i else 1 := by
              intro i; dsimp only [aD]; split_ifs <;> simp
            simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one]
            refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext i; simp
          rw [hprod_eq, ← ENNReal.ofReal_mul
            (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _))]
          congr 1; ring
        · rw [Set.indicator_of_notMem (fun (h : x ∈ R) ↦ hs h.2)]
          dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun (h : x ∈ R) ↦ hx h.1)]
    rw [hrew_R, lintegral_posOrthant_sum_mul_pow hn1 aD hf_s_meas, haD_sum, haD_fac]
    congr 1
    dsimp only [I_inv]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
    congr 1; ext s
    by_cases hs : s ∈ Set.Icc L (L + 1)
    · have hs_pos : 0 < s := by linarith [hs.1]
      rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs_pos), Set.indicator_of_mem hs]
      dsimp only [f_s]
      rw [Set.indicator_of_mem hs,
        ← ENNReal.ofReal_mul (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _))]
      congr 1
      have hpow : s ^ (n + m) = s ^ (n + m - 1) * s := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n + m), pow_succ]
      rw [hpow]; field_simp [hs_pos.ne']
    · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs0, Set.indicator_of_notMem hs]
        dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem hs0, Set.indicator_of_notMem hs]
  have hR_sq : ∀ k : Fin n,
      ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x ≤
        ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) * I_inv := by
    intro k
    let ak : Fin n → ℕ := fun i ↦ aD i + if i = k then 2 else 0
    have hak_sum : ∑ i : Fin n, (ak i + 1) - 1 = n + m + 1 := by
      have h1 : ∑ i : Fin n, (ak i + 1) = (∑ i : Fin n, (aD i + 1)) + 2 := by
        have hterm : ∀ i : Fin n, ak i + 1 = (aD i + 1) + if i = k then 2 else 0 :=
          fun i ↦ by dsimp only [ak]; omega
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      have h2 : ∑ i : Fin n, (aD i + 1) = n + m := by
        have hsum_aD : ∑ i : Fin n, aD i = m := by dsimp only [aD, m]; rw [Finset.sum_boole]; simp
        rw [Finset.sum_add_distrib, hsum_aD]; simp [add_comm]
      rw [h1, h2]; omega
    have hak_fac : (∏ i : Fin n, ((ak i).factorial : ℝ)) ≤ 6 := by
      have hsplit := Finset.mul_prod_erase Finset.univ (fun i ↦ ((ak i).factorial : ℝ)) (mem_univ k)
      rw [← hsplit]
      have hrest : ∏ i ∈ Finset.univ.erase k, ((ak i).factorial : ℝ) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ k := (mem_erase.mp hi).1
        dsimp only [ak, aD]; rw [ite_eq_right hne, add_zero]; split_ifs <;> simp
      rw [hrest, mul_one]
      dsimp only [ak, aD]; rw [ite_eq_left rfl]
      split_ifs <;> norm_num
    have hrew_k : ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x =
        ∫⁻ x in posOrthant n, f_s (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ ak i) := by
      rw [← lintegral_indicator hR_meas, ← lintegral_indicator (measurableSet_posOrthant n)]
      congr 1; ext x
      by_cases hx : x ∈ posOrthant n
      · rw [Set.indicator_of_mem hx]
        by_cases hs : ∑ i, x i ∈ Set.Icc L (L + 1)
        · rw [Set.indicator_of_mem (show x ∈ R from ⟨hx, hs⟩)]
          dsimp only [f_s, h_w]
          rw [Set.indicator_of_mem hs]
          have hs_pos : 0 < ∑ i, x i := by linarith [hs.1]
          have hprod_eq : (∏ i : Fin n, ENNReal.ofReal (x i ^ ak i)) =
              ENNReal.ofReal (x k ^ 2 * ∏ i ∈ D, x i) := by
            rw [← ENNReal.ofReal_prod_of_nonneg
              (fun i _ ↦ pow_nonneg (le_of_lt (hx i (Set.mem_univ i))) _)]
            congr 1
            have hterm : ∀ i : Fin n,
                x i ^ ak i = (if i = k then x i ^ 2 else 1) * (if i ∈ D then x i else 1) := by
              intro i
              by_cases hik : i = k
              · subst hik
                by_cases hkD : i ∈ D
                · simp [ak, aD, hkD]; ring
                · simp [ak, aD, hkD]
              · by_cases hiD : i ∈ D <;> simp [ak, aD, hik, hiD]
            simp_rw [hterm, Finset.prod_mul_distrib]
            congr 1
            · simp
            · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext i; simp
          rw [hprod_eq, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _))]
          congr 1; ring
        · rw [Set.indicator_of_notMem (fun (h : x ∈ R) ↦ hs h.2)]
          dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun (h : x ∈ R) ↦ hx h.1)]
    rw [hrew_k, lintegral_posOrthant_sum_mul_pow hn1 ak hf_s_meas, hak_sum]
    have hfac_le : ENNReal.ofReal ((∏ i : Fin n, ((ak i).factorial : ℝ)) /
        ((n + m + 1).factorial : ℝ)) ≤ ENNReal.ofReal (6 / ((n + m + 1).factorial : ℝ)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hak_fac (by positivity))
    have hs_int_le :
        ∫⁻ s in Set.Ioi (0 : ℝ), f_s s * ENNReal.ofReal (s ^ (n + m + 1)) ≤
          ENNReal.ofReal ((L + 1) ^ 2) * I_inv := by
      have hm_inv : Measurable (fun s : ℝ ↦ ENNReal.ofReal (1 / s)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
      dsimp only [I_inv]
      rw [← lintegral_const_mul _ hm_inv, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ Set.Icc L (L + 1)
      · have hs_pos : 0 < s := by linarith [hs.1]
        rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs_pos), Set.indicator_of_mem hs]
        dsimp only [f_s]
        rw [Set.indicator_of_mem hs,
          ← ENNReal.ofReal_mul (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _)),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrew : 1 / s ^ (n + m) * s ^ (n + m + 1) = s := by
          rw [pow_succ]; field_simp [hs_pos.ne']
        rw [hrew]
        have hs_eq : s = s ^ 2 * (1 / s) := by field_simp [hs_pos.ne']
        have hle : s ^ 2 * (1 / s) ≤ (L + 1) ^ 2 * (1 / s) :=
          mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith only [hs.1, hL_pos]) hs.2)
            (by positivity)
        linarith only [hs_eq, hle]
      · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hs0, Set.indicator_of_notMem hs]
          dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
        · rw [Set.indicator_of_notMem hs0, Set.indicator_of_notMem hs]
    calc ENNReal.ofReal ((∏ i, ((ak i).factorial : ℝ)) / ((n + m + 1).factorial : ℝ)) *
            ∫⁻ s in Set.Ioi (0 : ℝ), f_s s * ENNReal.ofReal (s ^ (n + m + 1))
        ≤ ENNReal.ofReal (6 / ((n + m + 1).factorial : ℝ)) *
            (ENNReal.ofReal ((L + 1) ^ 2) * I_inv) := mul_le_mul' hfac_le hs_int_le
      _ = ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) * I_inv := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hmarkov : ∫⁻ x in R, h_w x ≤
      (∫⁻ x in Ω, h_w x) +
        ENNReal.ofReal (1 / lam) * ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x := by
    have hpt : ∀ x ∈ R, h_w x ≤ Set.indicator Ω h_w x +
        ENNReal.ofReal (1 / lam) * ∑ k : Fin n, (ENNReal.ofReal (x k ^ 2) * h_w x) := by
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ]; exact le_self_add
      · rw [Set.indicator_of_notMem hxΩ, zero_add]
        have hgt : lam < ∑ k : Fin n, x k ^ 2 := not_le.mp fun hle ↦ hxΩ ⟨hx, hle⟩
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have hge1 : (1 : ENNReal) ≤ ENNReal.ofReal (1 / lam * ∑ k : Fin n, x k ^ 2) := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [one_div, inv_mul_eq_div, one_le_div hlam_pos]
          exact le_of_lt hgt
        calc h_w x = 1 * h_w x := (one_mul _).symm
          _ ≤ ENNReal.ofReal (1 / lam * ∑ k : Fin n, x k ^ 2) * h_w x :=
              mul_le_mul_left hge1 _
    have hhw_meas : Measurable h_w :=
      ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun i _ ↦
        measurable_pi_apply i).div
        ((Finset.measurable_sum (Finset.univ : Finset (Fin n))
          (f := fun i (x : Fin n → ℝ) ↦ x i) fun i _ ↦ measurable_pi_apply i).pow_const (n + D.card)))
    have hsum_meas : ∀ k : Fin n,
        Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (x k ^ 2) * h_w x) :=
      fun k ↦ (ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).pow_const 2)).mul hhw_meas
    calc ∫⁻ x in R, h_w x
        ≤ ∫⁻ x in R, (Set.indicator Ω h_w x +
            ENNReal.ofReal (1 / lam) * ∑ k : Fin n, (ENNReal.ofReal (x k ^ 2) * h_w x)) :=
          setLIntegral_mono' hR_meas hpt
      _ = (∫⁻ x in R, Set.indicator Ω h_w x) +
            ENNReal.ofReal (1 / lam) *
              ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x := by
          rw [lintegral_add_left (hhw_meas.indicator hΩ_meas),
            lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hsum_meas k),
            lintegral_finsetSum _ fun k _ ↦ hsum_meas k]
      _ = (∫⁻ x in Ω, h_w x) +
            ENNReal.ofReal (1 / lam) *
              ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x := by
          congr 1
          rw [lintegral_indicator hΩ_meas, Measure.restrict_restrict hΩ_meas,
            Set.inter_eq_left.mpr (show Ω ⊆ R from fun _ hx ↦ hx.1)]
  have htail_le :
      ENNReal.ofReal (1 / lam) * ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x ≤
        ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv := by
    have hsum_le : ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x ≤
        ∑ _k : Fin n, ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) * I_inv :=
      Finset.sum_le_sum fun k _ ↦ hR_sq k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hcoeff : (1 / lam) * ((n : ℝ) * (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ))) ≤
        (3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ) := by
      have hfac_ge :
          (n : ℝ) ^ 2 * ((n + m - 1).factorial : ℝ) ≤ ((n + m + 1).factorial : ℝ) := by
        have hnat : n * n * (n + m - 1).factorial ≤ (n + m + 1).factorial := by
          obtain ⟨q, hq⟩ : ∃ q, n + m = q + 1 := ⟨n + m - 1, by omega⟩
          rw [hq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
          have h1 : n ≤ q + 1 := by omega
          have h2 : n ≤ q + 2 := by omega
          have hmul : n * n ≤ (q + 2) * (q + 1) := Nat.mul_le_mul h2 h1
          calc n * n * q.factorial
              ≤ (q + 2) * (q + 1) * q.factorial := Nat.mul_le_mul_right _ hmul
            _ = (q + 1 + 1) * ((q + 1) * q.factorial) := by ring
        rw [sq]
        exact_mod_cast hnat
      have h1 : 1 / lam * ((n : ℝ) * (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ))) =
          (3 / 8 : ℝ) * ((n : ℝ) ^ 2 / ((n + m + 1).factorial : ℝ)) := by
        dsimp only [lam]; field_simp [hn_pos.ne', hLp1_pos.ne']; ring
      rw [h1]
      have hdiv : (n : ℝ) ^ 2 / ((n + m + 1).factorial : ℝ) ≤
          1 / ((n + m - 1).factorial : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hfac_ge]
      calc (3 / 8 : ℝ) * ((n : ℝ) ^ 2 / ((n + m + 1).factorial : ℝ))
          ≤ (3 / 8 : ℝ) * (1 / ((n + m - 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = (3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ) := by ring
    calc ENNReal.ofReal (1 / lam) * ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x
        ≤ ENNReal.ofReal (1 / lam) *
            ((n : ENNReal) * (ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) *
              I_inv)) := mul_le_mul_right hsum_le _
      _ = ENNReal.ofReal (1 / lam * ((n : ℝ) *
            (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)))) * I_inv := by
          rw [← ENNReal.ofReal_natCast n, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) _
  have hineq : ENNReal.ofReal (1 / ((n + m - 1).factorial : ℝ)) * I_inv ≤
      (∫⁻ x in Ω, h_w x) +
        ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv :=
    hR_main ▸ hmarkov.trans (add_le_add_right htail_le _)
  have hsplit : ENNReal.ofReal (1 / ((n + m - 1).factorial : ℝ)) * I_inv =
      ENNReal.ofReal ((5 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv +
        ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  rw [hsplit] at hineq
  have hfin : ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_inv_lt_top.ne
  have hsub := (ENNReal.add_le_add_iff_right hfin).mp hineq
  calc ENNReal.ofReal ((5 / 8 : ℝ) / (((n + m - 1).factorial : ℝ) * (L + 1)))
      = ENNReal.ofReal ((5 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) *
          ENNReal.ofReal (1 / (L + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        have hfac_ne : ((n + m - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfac_ne, hLp1_pos.ne']
    _ ≤ ENNReal.ofReal ((5 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv :=
        mul_le_mul_right hI_inv_ge _
    _ ≤ ∫⁻ x in Ω, h_w x := hsub

lemma eventually_Jval_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ D : Finset (Fin n), D.card ≤ 2 * (Nat.sqrt n / 4) →
        c₀ / (((n + D.card - 1).factorial : ℝ) * (n : ℝ) * (Real.log n + 1)) ≤ Jval D := by
  refine ⟨5 * Real.exp (-260) / 16, by positivity, ?_⟩
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 2)
  have hev_rat : ∀ᶠ n : ℕ in Filter.atTop, (Real.log n + 1) / Real.sqrt n ≤ (1 / 400 : ℝ) :=
    tendsto_log_add_one_div_sqrt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400))
  filter_upwards [Filter.eventually_ge_atTop 300, hev_log, hev_rat] with n hn hL2 hrat D hD
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : 1 ≤ n := by omega
  let L : ℝ := Real.log n
  have hL_pos : 0 < L := by linarith
  let lam : ℝ := 16 * (L + 1) ^ 2 / (n : ℝ)
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hlam_le : lam ≤ 1 / 4 := by
    have hrew : lam = 16 * ((L + 1) / Real.sqrt n) ^ 2 := by
      dsimp only [lam]; rw [div_pow, hsqrt_sq]; ring
    rw [hrew]
    have hnn : 0 ≤ (L + 1) / Real.sqrt n := by positivity
    nlinarith [hrat]
  let Ω : Set (Fin n → ℝ) :=
    {x | (x ∈ posOrthant n ∧ ∑ i, x i ∈ Set.Icc L (L + 1)) ∧ ∑ i, x i ^ 2 ≤ lam}
  have hΩ_meas : MeasurableSet Ω :=
    ((measurableSet_posOrthant n).inter
      (measurableSet_Icc.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))).inter
      (measurableSet_Iic.preimage
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2))
  have hΩ_sub : Ω ⊆ unitCube n := by
    intro x hx i _
    have hpos : 0 < x i := hx.1.1 i (Set.mem_univ i)
    have hsq_le : x i ^ 2 ≤ 1 / 4 := by
      have hterm : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n ↦ x j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      linarith [hx.2, hlam_le]
    exact ⟨hpos, by nlinarith⟩
  have hnn_J : ∀ x ∈ unitCube n, 0 ≤ integrandJ D x := by
    intro x hx
    have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
    unfold integrandJ
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ le_of_lt (hx01 i).1)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx01 i).2))
      (Finset.prod_nonneg fun j _ ↦ ?_)
    split_ifs
    · unfold A1
      exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg ht.1 (Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2])
    · unfold A0
      exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
  have hint_J : IntegrableOn (integrandJ D) (unitCube n) volume := by
    refine integrableOn_unitCube_of_continuous ?_
    unfold integrandJ
    refine Continuous.mul (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
      (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.sub (continuous_apply i) : Continuous (fun x : Fin n → ℝ ↦ 1 - x i)))) ?_
    refine continuous_finsetProd (Finset.univ : Finset (Fin n))
      (f := fun j x ↦ if j ∈ D then A1 x j else A0 x j) fun j _ ↦ ?_
    split_ifs
    · exact continuous_A1 j
    · exact continuous_A0 j
  let h_w : (Fin n → ℝ) → ENNReal := fun x ↦
    ENNReal.ofReal ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + D.card))
  have hhw_meas : Measurable h_w :=
    ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun i _ ↦
      measurable_pi_apply i).div
      ((Finset.measurable_sum (Finset.univ : Finset (Fin n))
          (f := fun i (x : Fin n → ℝ) ↦ x i) fun i _ ↦ measurable_pi_apply i).pow_const (n + D.card)))
  have hΩ_mass := omega_mass_lower hn1 hL_pos D
  have hJ_ofReal :
      ENNReal.ofReal (5 * Real.exp (-260) / 16 /
          (((n + D.card - 1).factorial : ℝ) * (n : ℝ) * (L + 1))) ≤
        ENNReal.ofReal (Jval D) := by
    unfold Jval
    rw [ofReal_integral_eq_lintegral_ofReal hint_J
      (ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hnn_J)]
    calc ENNReal.ofReal (5 * Real.exp (-260) / 16 /
            (((n + D.card - 1).factorial : ℝ) * (n : ℝ) * (L + 1)))
        = ENNReal.ofReal (Real.exp (-260) / 2 / (n : ℝ)) *
            ENNReal.ofReal ((5 / 8 : ℝ) / (((n + D.card - 1).factorial : ℝ) * (L + 1))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hfac_ne : ((n + D.card - 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hLp1_ne : L + 1 ≠ 0 := by linarith only [hL_pos]
          field_simp [hn_pos.ne', hfac_ne, hLp1_ne]; ring
      _ ≤ ENNReal.ofReal (Real.exp (-260) / 2 / (n : ℝ)) * ∫⁻ x in Ω, h_w x :=
          mul_le_mul_right hΩ_mass _
      _ = ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (-260) / 2 / (n : ℝ)) * h_w x := by
          rw [lintegral_const_mul _ hhw_meas]
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal (integrandJ D x) := by
          refine setLIntegral_mono' hΩ_meas fun x hx ↦ ?_
          dsimp only [h_w]
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (integrandJ_lower_on_omega hn hL2 hrat D hD hx.1.1 hx.1.2 hx.2)
      _ ≤ ∫⁻ x in unitCube n, ENNReal.ofReal (integrandJ D x) :=
          lintegral_mono_set hΩ_sub
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hnn_J)).mp hJ_ofReal

lemma factorial_ratio_ge {n m : ℕ} (hn : 1 ≤ n) (hm : 4 * m ^ 2 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤
      ((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
        (((n - m).factorial : ℝ) * ((n + m - 1).factorial : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm2_le : 2 * m ≤ n := by nlinarith
  have hm_le : m ≤ n := by omega
  have hind : ∀ k : ℕ, k ≤ m →
      (n : ℝ) ^ 2 * (1 - 2 * (m : ℝ) / (n : ℝ)) ^ k ≤
        ((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
          (((n - k).factorial : ℝ) * ((n + k - 1).factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero, add_zero]
      have hfac : (n + 1).factorial = (n + 1) * n * (n - 1).factorial := by
        obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]; ring
      rw [hfac]
      have hne1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      have hrew : ((n : ℝ) + 1) * (n : ℝ) * ((n - 1).factorial : ℝ) * (n.factorial : ℝ) /
          ((n.factorial : ℝ) * ((n - 1).factorial : ℝ)) = ((n : ℝ) + 1) * (n : ℝ) := by
        field_simp [hne1, hne2]
      rw [hrew]
      nlinarith
    | succ k ih =>
      intro hk1
      have hih := ih (by omega)
      have hstep_eq :
          ((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
              (((n - (k + 1)).factorial : ℝ) * ((n + (k + 1) - 1).factorial : ℝ)) =
            (((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
              (((n - k).factorial : ℝ) * ((n + k - 1).factorial : ℝ))) *
              (((n - k : ℕ) : ℝ) / ((n + k : ℕ) : ℝ)) := by
        have hf1 : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          rw [← this]
        have hf2 : (n + (k + 1) - 1).factorial = (n + k) * (n + k - 1).factorial := by
          have : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
          rw [this, Nat.factorial_succ]
          have : n + k - 1 + 1 = n + k := by omega
          rw [this]
        rw [hf1, hf2]
        have hne1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : ((n + k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne4 : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hne1, hne2, hne3, hne4]
      rw [hstep_eq, pow_succ (1 - 2 * (m : ℝ) / (n : ℝ)) k, ← mul_assoc]
      have hbase_nn : 0 ≤ 1 - 2 * (m : ℝ) / (n : ℝ) := by
        have hle : 2 * (m : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast hm2_le
        linarith only [hle]
      have hfac_ge : 1 - 2 * (m : ℝ) / (n : ℝ) ≤ ((n - k : ℕ) : ℝ) / ((n + k : ℕ) : ℝ) := by
        have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
        have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        have hadd : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := Nat.cast_add n k
        rw [hsub, hadd]
        have hrew : ((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ)) =
            1 - 2 * (k : ℝ) / ((n : ℝ) + (k : ℝ)) := by
          have hne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hrew]
        have hdiv : 2 * (k : ℝ) / ((n : ℝ) + (k : ℝ)) ≤ 2 * (m : ℝ) / (n : ℝ) := by
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
          have hden : (n : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
          exact div_le_div₀ (by positivity) (by linarith only [hkm]) hn_pos hden
        linarith only [hdiv]
      exact mul_le_mul hih hfac_ge hbase_nn (by positivity)
  have hbase_le : 2 * (m : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hm2_le
  have hber := one_sub_mul_le_pow hbase_le m
  have herr : (m : ℝ) * (2 * (m : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have h4 : 4 * (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm
    have hrew : (m : ℝ) * (2 * (m : ℝ) / (n : ℝ)) = 2 * (m : ℝ) ^ 2 / (n : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hn_pos (by norm_num)]
    linarith only [h4]
  have hhalf : (1 / 2 : ℝ) ≤ (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m := by linarith only [hber, herr]
  calc (1 / 2 : ℝ) * (n : ℝ) ^ 2
      = (n : ℝ) ^ 2 * (1 / 2 : ℝ) := by ring
    _ ≤ (n : ℝ) ^ 2 * (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hhalf (sq_nonneg _)
    _ ≤ _ := hind m le_rfl

lemma eventually_secondMoment_ge :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c₂ * (n : ℝ) ^ 2 / Real.log n ≤
        StableMarriage.Unbalanced.secondMomentNumStableMatchings n (n + 1) := by
  obtain ⟨c₀, hc₀_pos, hev_J⟩ := eventually_Jval_lower
  refine ⟨c₀ / 2304, by positivity, ?_⟩
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  filter_upwards [Filter.eventually_ge_atTop 1024, hev_log, hev_J] with n hn hL1 hJ
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith only [hL1]
  have hLp1_pos : 0 < Real.log n + 1 := by linarith only [hL1]
  let f : ℕ → ℝ := fun m ↦
    c₀ / (((n + m - 1).factorial : ℝ) * (n : ℝ) * (Real.log n + 1))
  have hsum_lb := secondMomentNumStableMatchings_ge_sum n f hJ
  refine le_trans ?_ hsum_lb
  have hsqrt_ge : 32 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hterm_lb : ∀ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
      ∀ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
        c₀ / 18 * (n : ℝ) / (Real.log n + 1) ≤
          ((n + 1).factorial : ℝ) *
            ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
              (numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b)) := by
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    have hab_le_half : 2 * (a + b) ≤ Nat.sqrt n := by omega
    have h4m2 : 4 * (a + b) ^ 2 ≤ n := by
      have hsq : (2 * (a + b)) ^ 2 ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left hab_le_half 2
      have hle : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
      nlinarith
    have hab_le_n : a + b ≤ n := by nlinarith
    have hchoose : (n.choose a : ℝ) * ((n - a).choose b : ℝ) =
        (n.factorial : ℝ) /
          ((a.factorial : ℝ) * (b.factorial : ℝ) * ((n - (a + b)).factorial : ℝ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ n by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ n - a by omega)
      have h3 : n - a - b = n - (a + b) := by omega
      rw [h3] at h2
      have hnat : n.choose a * (n - a).choose b *
          (a.factorial * b.factorial * (n - (a + b)).factorial) = n.factorial := by
        calc n.choose a * (n - a).choose b *
              (a.factorial * b.factorial * (n - (a + b)).factorial)
            = n.choose a * a.factorial *
                ((n - a).choose b * b.factorial * (n - (a + b)).factorial) := by ring
          _ = n.choose a * a.factorial * (n - a).factorial := by rw [h2]
          _ = n.factorial := h1
      have hcast : ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) *
          ((a.factorial : ℝ) * (b.factorial : ℝ) * ((n - (a + b)).factorial : ℝ)) =
          (n.factorial : ℝ) := by exact_mod_cast hnat
      have hden : (a.factorial : ℝ) * (b.factorial : ℝ) * ((n - (a + b)).factorial : ℝ) ≠ 0 := by
        positivity
      exact eq_div_of_mul_eq hden hcast
    have hda : (a.factorial : ℝ) / 3 ≤ (numDerangements a : ℝ) :=
      numDerangements_ge_factorial_div_three a ha.1
    have hdb : (b.factorial : ℝ) / 3 ≤ (numDerangements b : ℝ) :=
      numDerangements_ge_factorial_div_three b hb.1
    have hda_div : (1 / 3 : ℝ) ≤ (numDerangements a : ℝ) / (a.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (a.factorial : ℝ))]
      linarith only [hda]
    have hdb_div : (1 / 3 : ℝ) ≤ (numDerangements b : ℝ) / (b.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (b.factorial : ℝ))]
      linarith only [hdb]
    have hrat := factorial_ratio_ge hn1 h4m2
    have hrew :
        ((n + 1).factorial : ℝ) *
            ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
              (numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b)) =
          (((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
            (((n - (a + b)).factorial : ℝ) * ((n + (a + b) - 1).factorial : ℝ))) *
          ((numDerangements a : ℝ) / (a.factorial : ℝ)) *
          ((numDerangements b : ℝ) / (b.factorial : ℝ)) *
          (c₀ / ((n : ℝ) * (Real.log n + 1))) := by
      rw [hchoose]; dsimp only [f]
      have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfnm : ((n - (a + b)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfnp : ((n + (a + b) - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfa, hfb, hfnm, hfnp, hn_pos.ne', hLp1_pos.ne']
    rw [hrew]
    have hprod3 :
        (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (1 / 3 : ℝ) * (1 / 3 : ℝ) ≤
          (((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
            (((n - (a + b)).factorial : ℝ) * ((n + (a + b) - 1).factorial : ℝ))) *
          ((numDerangements a : ℝ) / (a.factorial : ℝ)) *
          ((numDerangements b : ℝ) / (b.factorial : ℝ)) := by
      have h12 := mul_le_mul hrat hda_div (by norm_num) (by positivity)
      exact mul_le_mul h12 hdb_div (by norm_num) (by positivity)
    have hprod4 := mul_le_mul_of_nonneg_right hprod3
      (by positivity : 0 ≤ c₀ / ((n : ℝ) * (Real.log n + 1)))
    refine le_trans (le_of_eq ?_) hprod4
    field_simp [hn_pos.ne', hLp1_pos.ne']; ring
  let K : ℕ := (Finset.Icc 2 (Nat.sqrt n / 4)).card
  have hK_eq : K = Nat.sqrt n / 4 - 1 := by
    dsimp only [K]; rw [Nat.card_Icc]; omega
  have hK_sq : (n : ℝ) / 64 ≤ (K : ℝ) ^ 2 := by
    have hnat : n ≤ 64 * K ^ 2 := by
      have h1 : Nat.sqrt n + 1 ≤ 8 * K := by omega
      have h2 : n < (Nat.sqrt n + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt n
      have h3 : (Nat.sqrt n + 1) ^ 2 ≤ (8 * K) ^ 2 := Nat.pow_le_pow_left h1 2
      nlinarith
    have hreal : (n : ℝ) ≤ 64 * (K : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith only [hreal]
  have hsum_ge :
      (K : ℝ) ^ 2 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) ≤
        ((n + 1).factorial : ℝ) *
          ∑ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
            ∑ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
              ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
                (numDerangements a : ℝ) * (numDerangements b : ℝ)) * f (a + b) := by
    rw [Finset.mul_sum]
    calc (K : ℝ) ^ 2 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1))
        = ∑ _a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
            ∑ _b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
              (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, K]; ring
      _ ≤ ∑ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
            ((n + 1).factorial : ℝ) *
              ∑ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
                ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
                  (numDerangements a : ℝ) * (numDerangements b : ℝ)) * f (a + b) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b hb ↦ hterm_lb a ha b hb
  refine le_trans ?_ hsum_ge
  have hL_double : Real.log n + 1 ≤ 2 * Real.log n := by linarith only [hL1]
  have h1 : (n : ℝ) / 64 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) ≤
      (K : ℝ) ^ 2 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) :=
    mul_le_mul_of_nonneg_right hK_sq (by positivity)
  refine le_trans ?_ h1
  have h2 : c₀ / 2304 * (n : ℝ) ^ 2 / Real.log n =
      (n : ℝ) / 64 * (c₀ / 18 * (n : ℝ) / (2 * Real.log n)) := by
    field_simp [hlog_pos.ne']; ring
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hLp1_pos hL_double

end StableMarketCounterexample
