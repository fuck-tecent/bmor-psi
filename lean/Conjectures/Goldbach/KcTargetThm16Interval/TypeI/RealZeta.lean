import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs

/-!
Real-variable Dirichlet series and Euler product identities for Lemma 8.4
(Karalis-Cleveland, Section 8.3): real zeta bounds via MVT, Dirichlet convolution
with log, multiplicative coefficient c_H(n), and V_a * E(N, z) = S_a(N).
-/

namespace KcThm16.TypeI

open Finset Filter Topology

noncomputable section

/-- Real zeta sum on positive integers: sum_{n >= 1} n^(-(1+sigma)). -/
def zetaR (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then (n : ℝ) ^ (-(1 + σ)) else 0

/-- Negative real derivative of zeta: sum_{n >= 1} (log n) * n^(-(1+sigma)). -/
def zetaLogR (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) else 0

theorem summable_zetaR {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => if 1 ≤ n then (n : ℝ) ^ (-(1 + σ)) else 0) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + σ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h1
  split_ifs with hn
  · rw [Real.rpow_neg (Nat.cast_nonneg n)]
  · positivity

theorem summable_zetaLogR {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) else 0) := by
  have h1 : Summable (fun n : ℕ => (2 / σ) * ((n : ℝ) ^ (1 + σ / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (2 / σ)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h1
  · split_ifs with hn
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
    · exact le_rfl
  · split_ifs with hn
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (σ / 2) / (σ / 2) :=
        Real.log_le_rpow_div hn0.le (by linarith)
      have hmul : (n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (-(1 + σ)) = ((n : ℝ) ^ (1 + σ / 2))⁻¹ := by
        rw [← Real.rpow_add hn0, ← Real.rpow_neg hn0.le]
        congr 1; ring
      calc Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ))
          ≤ ((n : ℝ) ^ (σ / 2) / (σ / 2)) * (n : ℝ) ^ (-(1 + σ)) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = (2 / σ) * ((n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (-(1 + σ))) := by ring
        _ = (2 / σ) * ((n : ℝ) ^ (1 + σ / 2))⁻¹ := by rw [hmul]
    · positivity

/-- Elementary MVT step for x^(-1-sigma) on [a, a+1]. -/
lemma mvt_rpow_step {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 < σ) :
    (a + 1) ^ (-(1 + σ)) ≤ (a ^ (-σ) - (a + 1) ^ (-σ)) / σ ∧
      (a ^ (-σ) - (a + 1) ^ (-σ)) / σ ≤ a ^ (-(1 + σ)) := by
  let g : ℝ → ℝ := fun x => -(x ^ (-σ)) / σ
  have hderiv : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt g (x ^ (-(1 + σ))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := -σ)).neg.div_const σ
    refine h1.congr_deriv ?_
    have hexp : -σ - 1 = -(1 + σ) := by ring
    rw [hexp]
    field_simp [hσ.ne']
  have hcont : ContinuousOn g (Set.Icc a (a + 1)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo a (a + 1)) :=
    fun x hx => (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => x ^ (-(1 + σ)))
    (by linarith : a < a + 1) hcont (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hval : (g (a + 1) - g a) / (a + 1 - a) = (a ^ (-σ) - (a + 1) ^ (-σ)) / σ := by
    dsimp only [g]; ring
  rw [hval] at hslope
  have hc0 : 0 < c := by linarith [hc.1]
  have ha0 : 0 < a := by linarith
  have hneg : -(1 + σ) ≤ 0 := by linarith
  constructor
  · rw [← hslope]
    exact Real.rpow_le_rpow_of_nonpos hc0 hc.2.le hneg
  · rw [← hslope]
    exact Real.rpow_le_rpow_of_nonpos ha0 hc.1.le hneg

theorem zetaR_bounds {σ : ℝ} (hσ : 0 < σ) :
    1 / σ ≤ zetaR σ ∧ zetaR σ ≤ 1 / σ + 1 := by
  have hsum := summable_zetaR hσ
  have hlow : ∀ M : ℕ, 1 ≤ M →
      (1 - ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ ≤
        ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(1 + σ)) := by
    intro M hM
    have hstep : ∀ n ∈ Finset.Icc 1 M,
        ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) / σ ≤ (n : ℝ) ^ (-(1 + σ)) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      simpa only [Nat.cast_add, Nat.cast_one] using (mvt_rpow_step hn1 hσ).2
    have htele : ∑ n ∈ Finset.Icc 1 M, (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) / σ) =
        (1 - ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ := by
      rw [← Finset.sum_div]
      congr 1
      have hIcc : Finset.Icc 1 M = (Finset.range M).image (fun k => k + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hsub := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-σ)) M
      simpa using hsub
    rw [← htele]
    exact Finset.sum_le_sum hstep
  have hup : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(1 + σ)) ≤ 1 / σ + 1 := by
    intro M hM
    rcases eq_or_lt_of_le hM with rfl | hM2
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
      have : 0 ≤ 1 / σ := by positivity
      linarith
    · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, Real.one_rpow]
      have hshift : Finset.Icc 2 M = (Finset.Icc 1 (M - 1)).image (fun k => k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
      rw [hshift, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hstep : ∀ k ∈ Finset.Icc 1 (M - 1),
          ((k + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        simpa only [Nat.cast_add, Nat.cast_one] using (mvt_rpow_step hk1 hσ).1
      have hsum_le := Finset.sum_le_sum hstep
      have htele : ∑ k ∈ Finset.Icc 1 (M - 1), (((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ) =
          (1 - ((M : ℕ) : ℝ) ^ (-σ)) / σ := by
        rw [← Finset.sum_div]
        congr 1
        have hIcc : Finset.Icc 1 (M - 1) = (Finset.range (M - 1)).image (fun k => k + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
        have hsub := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-σ)) (M - 1)
        have hMsub : M - 1 + 1 = M := by omega
        rw [hMsub] at hsub
        simpa using hsub
      rw [htele] at hsum_le
      have hMnn : 0 ≤ (M : ℝ) ^ (-σ) := by positivity
      have hdiv : (1 - (M : ℝ) ^ (-σ)) / σ ≤ 1 / σ :=
        div_le_div_of_nonneg_right (by linarith) hσ.le
      linarith
  have hpart : ∀ M : ℕ,
      ∑ n ∈ Finset.range (M + 1), (if 1 ≤ n then (n : ℝ) ^ (-(1 + σ)) else 0) =
        ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(1 + σ)) := by
    intro M
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have htend : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(1 + σ)))
      atTop (nhds (zetaR σ)) := by
    have h0 := hsum.hasSum.tendsto_sum_nat
    have h1 := h0.comp (tendsto_add_atTop_nat 1)
    exact h1.congr (fun M => hpart M)
  constructor
  · have hlim : Tendsto (fun M : ℕ => (1 - ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ)
        atTop (nhds ((1 - 0) / σ)) := by
      have hr : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-σ)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hσ).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact (tendsto_const_nhds.sub hr).div_const σ
    rw [sub_zero] at hlim
    exact le_of_tendsto_of_tendsto' hlim htend (fun M => by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, sub_self, zero_div]
        exact Finset.sum_nonneg (fun _ _ => by positivity)
      · exact hlow M hM)
  · exact le_of_tendsto' htend (fun M => by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
        positivity
      · exact hup M hM)

/-- Elementary MVT step for (log x) * x^(-1-sigma) on [a, a+1] for a >= 3. -/
lemma mvt_log_rpow_step {a σ : ℝ} (ha : 3 ≤ a) (hσ : 0 < σ) :
    Real.log (a + 1) * (a + 1) ^ (-(1 + σ)) ≤
      ((σ * Real.log a + 1) * a ^ (-σ) - (σ * Real.log (a + 1) + 1) * (a + 1) ^ (-σ)) / σ ^ 2 ∧
    ((σ * Real.log a + 1) * a ^ (-σ) - (σ * Real.log (a + 1) + 1) * (a + 1) ^ (-σ)) / σ ^ 2 ≤
      Real.log a * a ^ (-(1 + σ)) := by
  let h : ℝ → ℝ := fun x => -((σ * Real.log x + 1) * x ^ (-σ)) / σ ^ 2
  have hderiv : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt h (Real.log x * x ^ (-(1 + σ))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t => σ * Real.log t + 1) (σ * x⁻¹) x := by
      simpa using ((Real.hasDerivAt_log hx0.ne').const_mul σ).add_const 1
    have hd2 : HasDerivAt (fun t => t ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := -σ)
    have hprod := (hd1.mul hd2).neg.div_const (σ ^ 2)
    refine hprod.congr_deriv ?_
    have hx1 : x⁻¹ * x ^ (-σ) = x ^ (-(1 + σ)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 1; ring
    have hexp : -σ - 1 = -(1 + σ) := by ring
    rw [hexp]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    calc -((σ * x⁻¹) * x ^ (-σ) + (σ * Real.log x + 1) * ((-σ) * x ^ (-(1 + σ)))) / σ ^ 2
        = -(σ * (x⁻¹ * x ^ (-σ)) - σ ^ 2 * Real.log x * x ^ (-(1 + σ)) - σ * x ^ (-(1 + σ))) / σ ^ 2 := by ring
      _ = -(σ * x ^ (-(1 + σ)) - σ ^ 2 * Real.log x * x ^ (-(1 + σ)) - σ * x ^ (-(1 + σ))) / σ ^ 2 := by rw [hx1]
      _ = (σ ^ 2 * (Real.log x * x ^ (-(1 + σ)))) / σ ^ 2 := by ring
      _ = Real.log x * x ^ (-(1 + σ)) := mul_div_cancel_left₀ _ hσ2
  have hcont : ContinuousOn h (Set.Icc a (a + 1)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun x => Real.log x * x ^ (-(1 + σ)))
    (by linarith : a < a + 1) hcont (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hval : (h (a + 1) - h a) / (a + 1 - a) =
      ((σ * Real.log a + 1) * a ^ (-σ) - (σ * Real.log (a + 1) + 1) * (a + 1) ^ (-σ)) / σ ^ 2 := by
    dsimp only [h]; ring
  rw [hval] at hslope
  -- x ↦ log x * x^(-(1+σ)) is antitone on [3, ∞)
  have hanti : AntitoneOn (fun x : ℝ => Real.log x * x ^ (-(1 + σ))) (Set.Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
    · intro x hx
      have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
      exact ((Real.continuousAt_log hx0.ne').mul
        (Real.continuousAt_rpow_const x _ (Or.inl hx0.ne'))).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      exact ((Real.hasDerivAt_log hx0.ne').mul
        (Real.hasDerivAt_rpow_const (Or.inl hx0.ne'))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx3 : 3 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      have hd : HasDerivAt (fun t : ℝ => Real.log t * t ^ (-(1 + σ)))
          (x⁻¹ * x ^ (-(1 + σ)) + Real.log x * (-(1 + σ) * x ^ (-(1 + σ) - 1))) x :=
        (Real.hasDerivAt_log hx0.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hx0.ne'))
      rw [hd.deriv]
      have hx1 : x⁻¹ * x ^ (-(1 + σ)) = x ^ (-(1 + σ) - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 1; ring
      rw [hx1]
      have hlog3 : 1 ≤ Real.log x := by
        have h1 : 1 ≤ Real.log 3 :=
          (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three.le
        exact h1.trans (Real.log_le_log (by norm_num) hx3.le)
      have hfac : 1 + Real.log x * -(1 + σ) ≤ 0 := by nlinarith
      calc x ^ (-(1 + σ) - 1) + Real.log x * (-(1 + σ) * x ^ (-(1 + σ) - 1))
          = (1 + Real.log x * -(1 + σ)) * x ^ (-(1 + σ) - 1) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hfac (by positivity)
  have ha_mem : a ∈ Set.Ici (3 : ℝ) := Set.mem_Ici.mpr ha
  have hc_mem : c ∈ Set.Ici (3 : ℝ) := Set.mem_Ici.mpr (by linarith [hc.1])
  have ha1_mem : a + 1 ∈ Set.Ici (3 : ℝ) := Set.mem_Ici.mpr (by linarith)
  constructor
  · rw [← hslope]; exact hanti hc_mem ha1_mem hc.2.le
  · rw [← hslope]; exact hanti ha_mem hc_mem hc.1.le

theorem zetaLogR_bounds {σ : ℝ} (hσ : 0 < σ) :
    ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ)) / σ ^ 2 ≤ zetaLogR σ ∧
      zetaLogR σ ≤ ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ)) / σ ^ 2 + 4 := by
  have hsum := summable_zetaLogR hσ
  have htail0 : Tendsto (fun M : ℕ =>
      (σ * Real.log ((M + 1 : ℕ) : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ)) atTop (nhds 0) := by
    have hlog := (isLittleO_log_rpow_atTop (show 0 < σ / 2 by linarith)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun x : ℝ => Real.log x * x ^ (-σ)) atTop (nhds 0) := by
      have hr : Tendsto (fun x : ℝ => (Real.log x / x ^ (σ / 2)) * x ^ (-(σ / 2)))
          atTop (nhds (0 * 0)) := hlog.mul (tendsto_rpow_neg_atTop (by linarith))
      rw [mul_zero] at hr
      refine hr.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hx.le,
        ← Real.rpow_add hx]
      congr 2; ring
    have h2 : Tendsto (fun x : ℝ => (σ * Real.log x + 1) * x ^ (-σ)) atTop (nhds 0) := by
      have hcomb := (h1.const_mul σ).add (tendsto_rpow_neg_atTop hσ)
      rw [mul_zero, add_zero] at hcomb
      refine hcomb.congr (fun x => by ring)
    exact h2.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hpart : ∀ M : ℕ,
      ∑ n ∈ Finset.range (M + 1),
          (if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) else 0) =
        ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) := by
    intro M
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have htend : Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)))
      atTop (nhds (zetaLogR σ)) :=
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr (fun M => hpart M)
  have hlow : ∀ M : ℕ, 3 ≤ M →
      ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ) -
          (σ * Real.log ((M + 1 : ℕ) : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) := by
    intro M hM
    have hsub : Finset.Icc 3 M ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_left (by omega)
    have hge : ∑ n ∈ Finset.Icc 3 M, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) ≤
        ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ =>
        mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1)) (by positivity))
    refine le_trans ?_ hge
    have hstep : ∀ n ∈ Finset.Icc 3 M,
        ((σ * Real.log (n : ℝ) + 1) * (n : ℝ) ^ (-σ) -
          (σ * Real.log ((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) ^ (-σ)) / σ ^ 2 ≤
          Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) := by
      intro n hn
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      simpa only [Nat.cast_add, Nat.cast_one] using (mvt_log_rpow_step hn3 hσ).2
    have htele : ∑ n ∈ Finset.Icc 3 M,
        (((σ * Real.log (n : ℝ) + 1) * (n : ℝ) ^ (-σ) -
          (σ * Real.log ((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) ^ (-σ)) / σ ^ 2) =
        ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ) -
          (σ * Real.log ((M + 1 : ℕ) : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ ^ 2 := by
      rw [← Finset.sum_div]
      congr 1
      have hIcc : Finset.Icc 3 M = (Finset.range (M - 2)).image (fun k => k + 3) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 3, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hts := Finset.sum_range_sub'
        (fun k : ℕ => (σ * Real.log ((k + 3 : ℕ) : ℝ) + 1) * ((k + 3 : ℕ) : ℝ) ^ (-σ)) (M - 2)
      have hM3 : M - 2 + 3 = M + 1 := by omega
      rw [hM3] at hts
      simpa only [Nat.zero_add, Nat.cast_ofNat, Nat.add_assoc] using hts
    rw [← htele]
    exact Finset.sum_le_sum hstep
  have hup : ∀ M : ℕ, 4 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) ≤
        ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ)) / σ ^ 2 + 4 := by
    intro M hM
    have hsplit : Finset.Icc 1 M = {1, 2, 3} ∪ Finset.Icc 4 M := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 M) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have := (Finset.mem_Icc.mp hy).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h123 : ∑ n ∈ ({1, 2, 3} : Finset ℕ), Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) ≤ 4 := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [Nat.cast_one, Real.log_one, zero_mul, zero_add, Nat.cast_ofNat]
      have h2le : (2 : ℝ) ^ (-(1 + σ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have h3le : (3 : ℝ) ^ (-(1 + σ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hl3 : Real.log 3 ≤ 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      nlinarith
    have htail : ∑ n ∈ Finset.Icc 4 M, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) ≤
        ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ)) / σ ^ 2 := by
      have hshift : Finset.Icc 4 M = (Finset.Icc 3 (M - 1)).image (fun k => k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
      rw [hshift, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hstep : ∀ k ∈ Finset.Icc 3 (M - 1),
          Real.log ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤
            ((σ * Real.log (k : ℝ) + 1) * (k : ℝ) ^ (-σ) -
              (σ * Real.log ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ ^ 2 := by
        intro k hk
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        simpa only [Nat.cast_add, Nat.cast_one] using (mvt_log_rpow_step hk3 hσ).1
      have hsum_le := Finset.sum_le_sum hstep
      have htele : ∑ k ∈ Finset.Icc 3 (M - 1),
          (((σ * Real.log (k : ℝ) + 1) * (k : ℝ) ^ (-σ) -
            (σ * Real.log ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ)) / σ ^ 2) =
          ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ) -
            (σ * Real.log (M : ℝ) + 1) * (M : ℝ) ^ (-σ)) / σ ^ 2 := by
        rw [← Finset.sum_div]
        congr 1
        have hIcc : Finset.Icc 3 (M - 1) = (Finset.range (M - 3)).image (fun k => k + 3) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨x - 3, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
        have hts := Finset.sum_range_sub'
          (fun k : ℕ => (σ * Real.log ((k + 3 : ℕ) : ℝ) + 1) * ((k + 3 : ℕ) : ℝ) ^ (-σ)) (M - 3)
        have hM3 : M - 3 + 3 = M := by omega
        rw [hM3] at hts
        simpa only [Nat.zero_add, Nat.cast_ofNat, Nat.add_assoc] using hts
      rw [htele] at hsum_le
      have hMnn : 0 ≤ (σ * Real.log (M : ℝ) + 1) * (M : ℝ) ^ (-σ) :=
        mul_nonneg (by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : 1 ≤ M))])
          (by positivity)
      exact hsum_le.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    linarith
  constructor
  · have hlim : Tendsto (fun M : ℕ =>
        ((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ) -
          (σ * Real.log ((M + 1 : ℕ) : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) ^ (-σ)) / σ ^ 2)
        atTop (nhds (((σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ) - 0) / σ ^ 2)) :=
      (tendsto_const_nhds.sub htail0).div_const (σ ^ 2)
    rw [sub_zero] at hlim
    exact le_of_tendsto_of_tendsto hlim htend (eventually_atTop.mpr ⟨3, hlow⟩)
  · exact le_of_tendsto htend (eventually_atTop.mpr ⟨4, hup⟩)

theorem tendsto_zetaR_inv_zero :
    Tendsto (fun σ : ℝ => (zetaR σ)⁻¹) (𝓝[>] 0) (nhds 0) := by
  refine squeeze_zero_norm' ?_ (continuous_id.continuousWithinAt.mono (Set.subset_univ _))
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  have hz := (zetaR_bounds hσ0).1
  have hzpos : 0 < zetaR σ := lt_of_lt_of_le (by positivity) hz
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzpos)]
  calc (zetaR σ)⁻¹ ≤ (1 / σ)⁻¹ := inv_anti₀ (by positivity) hz
    _ = σ := by field_simp

theorem tendsto_zetaLogR_div_zetaR_sq :
    Tendsto (fun σ : ℝ => zetaLogR σ / (zetaR σ) ^ 2) (𝓝[>] 0) (nhds 1) := by
  have h1 : Tendsto (fun σ : ℝ => σ * zetaR σ) (𝓝[>] 0) (nhds 1) := by
    have hhi : Tendsto (fun σ : ℝ => (1 : ℝ) + σ) (𝓝[>] 0) (nhds 1) := by
      have hc : Continuous (fun σ : ℝ => (1 : ℝ) + σ) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := hσ
      have := (zetaR_bounds hσ0).1
      rw [one_div, inv_le_iff_one_le_mul₀' hσ0] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := hσ
      have := (zetaR_bounds hσ0).2
      have hmul := mul_le_mul_of_nonneg_left this hσ0.le
      rw [mul_add, mul_one_div_cancel hσ0.ne', mul_one] at hmul
      exact hmul
  have h2 : Tendsto (fun σ : ℝ => σ ^ 2 * zetaLogR σ) (𝓝[>] 0) (nhds 1) := by
    have hbase : Tendsto (fun σ : ℝ => (σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ)) (𝓝[>] 0) (nhds 1) := by
      have hc : Continuous (fun σ : ℝ => (σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ)) := by fun_prop
      have h0 := hc.continuousAt (x := 0)
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun σ : ℝ => (σ * Real.log 3 + 1) * (3 : ℝ) ^ (-σ) + 4 * σ ^ 2)
        (𝓝[>] 0) (nhds 1) := by
      have hsq : Tendsto (fun σ : ℝ => 4 * σ ^ 2) (𝓝[>] 0) (nhds 0) := by
        have hc : Continuous (fun σ : ℝ => 4 * σ ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hbase.add hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := hσ
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ0
      have := (zetaLogR_bounds hσ0).1
      rw [div_le_iff₀ hσ2] at this
      linarith
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := hσ
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ0
      have := (zetaLogR_bounds hσ0).2
      have hmul := mul_le_mul_of_nonneg_left this hσ2.le
      rw [mul_add, mul_div_cancel₀ _ hσ2.ne'] at hmul
      linarith
  have hq := h2.div (h1.pow 2) (by norm_num)
  rw [one_pow, div_one] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  dsimp only [Pi.div_apply]
  field_simp [hσ0.ne']

/-- Helper: any predicate `P : ℕ → Prop` selecting integers `p >= 3` yields a multipliable
    product `prod' (if P p then 1 - 1/(p-1)^2 else 1)`. -/
theorem multipliable_one_sub_sq (P : ℕ → Prop) [DecidablePred P] (hP : ∀ p, P p → 3 ≤ p) :
    Multipliable (fun p : ℕ => if P p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  let f : ℕ → ℝ := fun p => if P p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_pos : ∀ p, 0 < f p := by
    intro p; dsimp only [f]; split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p h
      have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
    · exact one_pos
  have hlog_sum : Summable (fun p : ℕ => Real.log (f p)) := by
    have hdom : Summable (fun p : ℕ => (8 : ℝ) * ((p : ℝ) ^ (2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 8
    refine Summable.of_norm_bounded hdom fun p => ?_
    dsimp only [f]
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p h
      have hden_pos : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      set u := 1 / ((p : ℝ) - 1) ^ 2
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 1 / 4 := by
        dsimp only [u]; rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith
      have h1u_pos : 0 < 1 - u := by linarith
      have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u_pos.le (by linarith)
      have hlog_lb : -(2 * u) ≤ Real.log (1 - u) := by
        have hinv := Real.one_sub_inv_le_log_of_pos h1u_pos
        have hstep : -(2 * u) ≤ 1 - (1 - u)⁻¹ := by
          have : 1 - (1 - u)⁻¹ = -(u / (1 - u)) := by field_simp [h1u_pos.ne']; ring
          rw [this, neg_le_neg_iff, div_le_iff₀ h1u_pos]; nlinarith
        exact hstep.trans hinv
      rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg, Real.rpow_two]
      have hsq : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hp2_pos : 0 < (p : ℝ) ^ 2 := by positivity
      have hu_p : 2 * u ≤ 8 * ((p : ℝ) ^ 2)⁻¹ := by
        dsimp only [u]
        rw [← div_eq_mul_inv, mul_one_div, div_le_div_iff₀ hden_pos hp2_pos]
        linarith
      linarith
    · rw [Real.log_one, norm_zero]; positivity
  have hprod : HasProd f (Real.exp (∑' p : ℕ, Real.log (f p))) := by
    rw [HasProd]
    have ht := (Real.continuous_exp.tendsto _).comp hlog_sum.hasSum
    refine ht.congr fun s => ?_
    simp only [Function.comp_apply, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => Real.exp_log (hf_pos p)
  exact hprod.multipliable

/-- Splitting a positive convergent infinite product over a finite set `S`. -/
theorem tprod_split_finset_one_sub_sq (P : ℕ → Prop) [DecidablePred P] (hP : ∀ p, P p → 3 ≤ p)
    (S : Finset ℕ) :
    (∏' p : ℕ, if P p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      (∏ p ∈ S, if P p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏' p : ℕ, if p ∉ S ∧ P p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  let f : ℕ → ℝ := fun p => if P p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let g : ℕ → ℝ := fun p => if p ∉ S ∧ P p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hlog_eq : ∀ (Q : ℕ → Prop) [DecidablePred Q], (∀ p, Q p → 3 ≤ p) →
      Summable (fun p : ℕ => Real.log (if Q p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) ∧
      (∏' p : ℕ, if Q p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
        Real.exp (∑' p : ℕ, Real.log (if Q p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) := by
    intro Q _ hQ
    let hfun : ℕ → ℝ := fun p => if Q p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    have hf_pos : ∀ p, 0 < hfun p := by
      intro p; dsimp only [hfun]; split_ifs with h
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQ p h
        have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        linarith
      · exact one_pos
    have hlog_sum : Summable (fun p : ℕ => Real.log (hfun p)) := by
      have hdom : Summable (fun p : ℕ => (8 : ℝ) * ((p : ℝ) ^ (2 : ℝ))⁻¹) :=
        (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 8
      refine Summable.of_norm_bounded hdom fun p => ?_
      dsimp only [hfun]
      split_ifs with h
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQ p h
        have hden_pos : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
        set u := 1 / ((p : ℝ) - 1) ^ 2
        have hu_pos : 0 < u := by positivity
        have hu_le : u ≤ 1 / 4 := by
          dsimp only [u]; rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith
        have h1u_pos : 0 < 1 - u := by linarith
        have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u_pos.le (by linarith)
        have hlog_lb : -(2 * u) ≤ Real.log (1 - u) := by
          have hinv := Real.one_sub_inv_le_log_of_pos h1u_pos
          have hstep : -(2 * u) ≤ 1 - (1 - u)⁻¹ := by
            have : 1 - (1 - u)⁻¹ = -(u / (1 - u)) := by field_simp [h1u_pos.ne']; ring
            rw [this, neg_le_neg_iff, div_le_iff₀ h1u_pos]; nlinarith
          exact hstep.trans hinv
        rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg, Real.rpow_two]
        have hsq : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hp2_pos : 0 < (p : ℝ) ^ 2 := by positivity
        have hu_p : 2 * u ≤ 8 * ((p : ℝ) ^ 2)⁻¹ := by
          dsimp only [u]
          rw [← div_eq_mul_inv, mul_one_div, div_le_div_iff₀ hden_pos hp2_pos]; linarith
        linarith
      · rw [Real.log_one, norm_zero]; positivity
    have hprod : HasProd hfun (Real.exp (∑' p : ℕ, Real.log (hfun p))) := by
      rw [HasProd]
      have ht := (Real.continuous_exp.tendsto _).comp hlog_sum.hasSum
      refine ht.congr fun s => ?_
      simp only [Function.comp_apply, Real.exp_sum]
      exact Finset.prod_congr rfl fun p _ => Real.exp_log (hf_pos p)
    exact ⟨hlog_sum, hprod.tprod_eq⟩
  obtain ⟨hsf, hpf⟩ := hlog_eq P hP
  obtain ⟨hsg, hpg⟩ := hlog_eq (fun p => p ∉ S ∧ P p) (fun p h => hP p h.2)
  change (∏' p : ℕ, f p) = (∏ p ∈ S, f p) * (∏' p : ℕ, g p)
  rw [hpf, hpg]
  have hsum_split : (∑' p : ℕ, Real.log (f p)) =
      (∑ p ∈ S, Real.log (f p)) + (∑' p : ℕ, Real.log (g p)) := by
    have h1 := Summable.sum_add_tsum_compl (s := S) hsf
    have h2 : (∑' p : (((S : Set ℕ)ᶜ) : Set ℕ), Real.log (f p.1)) = ∑' p : ℕ, Real.log (g p) := by
      rw [tsum_subtype ((S : Set ℕ)ᶜ) (fun p => Real.log (f p))]
      refine tsum_congr fun p => ?_
      dsimp only [Set.indicator, f, g]
      by_cases hpS : p ∈ S
      · simp [hpS]
      · simp [hpS]
    change (∑' p : ℕ, Real.log (f p)) = (∑ p ∈ S, Real.log (f p)) + (∑' p : ℕ, Real.log (g p))
    rw [← h2]
    exact h1.symm
  rw [hsum_split, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun p _ => Real.exp_log ?_
  dsimp only [f]; split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p h
    have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    linarith
  · exact one_pos

/-- The Euler constant E(N, z) of Lemma 8.4. -/
def Econst (N : ℕ) (z : ℝ) : ℝ :=
  (∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
    (∏ p ∈ N.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
    (∏' p : ℕ, if Nat.Prime p ∧ z < (p : ℝ) ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)

/-- The finite sieve product V_a of Step 3 of Proposition 8.3. -/
def Va (N a : ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ ((Finset.Icc 1 ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ ¬ p ∣ a * N)),
    (1 - (1 : ℝ) / ((p : ℝ) - 1))

/-- Exact Euler product identity V_a * E(N, z) = S_a(N) (Section 8.3 Step 5). -/
theorem Va_mul_Econst_eq_Sa {N a : ℕ} {z : ℝ} (hN : 2 ≤ N) (hEven : Even N)
    (hz : 2 ≤ z) (ha1 : 1 ≤ a) (hcop : Nat.Coprime a N)
    (ha_le : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) :
    Va N a z * Econst N z = KcThm16.Sa N a := by
  have hN0 : N ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
  have h2z : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have h2_not_a : ¬ 2 ∣ a := fun h => by
    have := Nat.dvd_gcd h h2N
    rw [hcop.gcd_eq_one] at this
    omega
  -- Local algebraic identity for p > 2: (1 - 1/(p-1)) / (1 - 1/p) = 1 - 1/(p-1)^2
  have hrat : ∀ p : ℕ, 2 < p →
      (1 - (1 : ℝ) / ((p : ℝ) - 1)) * (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
        1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
    ring
  have hrat_dvd : ∀ p : ℕ, 2 < p →
      (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
        (1 - 1 / ((p : ℝ) - 1) ^ 2) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2ne : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hp0, hp1, hp2ne]
    ring
  -- Convergence of the twin-prime product C_2
  let fC2 : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hfC2_ne : ∀ p : ℕ, fC2 p ≠ 0 := by
    intro p
    dsimp only [fC2]
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
        rw [div_lt_one (by nlinarith)]; nlinarith
      linarith
    · exact one_ne_zero
  have hfC2_mp : Multipliable fC2 :=
    multipliable_one_sub_sq (fun p => Nat.Prime p ∧ 2 < p) (fun _ h => h.2)
  -- Split the infinite product fC2 at Finset S := (Icc 1 ⌊z⌋₊).filter Nat.Prime ∪ N.primeFactors
  let Pz : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  let S : Finset ℕ := Pz ∪ N.primeFactors
  have h2Pz : 2 ∈ Pz := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2z⟩, Nat.prime_two⟩
  have hC2_split : ∏' p : ℕ, fC2 p =
      (∏ p ∈ S, fC2 p) *
        ∏' p : ℕ, if Nat.Prime p ∧ z < (p : ℝ) ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    have hsplit := tprod_split_finset_one_sub_sq (fun p => Nat.Prime p ∧ 2 < p) (fun _ h => h.2) S
    rw [show (∏' p : ℕ, fC2 p) = ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 from rfl,
      hsplit]
    congr 1
    refine tprod_congr fun p => ?_
    have hiff : (p ∉ S ∧ Nat.Prime p ∧ 2 < p) ↔ (Nat.Prime p ∧ z < (p : ℝ) ∧ ¬ p ∣ N) := by
      constructor
      · rintro ⟨hpS, hpr, _⟩
        have hnd : ¬ p ∣ N := fun h => hpS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, h, hN0⟩))
        have hgt : z < (p : ℝ) := by
          by_contra hle; push Not at hle
          exact hpS (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hle⟩, hpr⟩))
        exact ⟨hpr, hgt, hnd⟩
      · rintro ⟨hpr, hgt, hnd⟩
        have hpS : p ∉ S := fun hmem => by
          rcases Finset.mem_union.mp hmem with h1 | h2
          · have hle : p ≤ ⌊z⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
            have : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hle) (Nat.floor_le (by linarith))
            linarith
          · exact hnd (Nat.dvd_of_mem_primeFactors h2)
        have hp2 : 2 < p := by
          have : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz hgt
          exact_mod_cast this
        exact ⟨hpS, hpr, hp2⟩
    simp only [hiff]
  -- Now compare the finite products over S
  have hS_disj : Disjoint Pz (N.primeFactors.filter (fun p : ℕ => z < (p : ℝ))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hle : p ≤ ⌊z⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have hgt : z < (p : ℝ) := (Finset.mem_filter.mp hp2).2
    have : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hle) (Nat.floor_le (by linarith))
    linarith
  have hS_eq : S = Pz ∪ N.primeFactors.filter (fun p : ℕ => z < (p : ℝ)) := by
    ext p
    simp only [S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hgt : z < (p : ℝ)
        · exact Or.inr ⟨h, hgt⟩
        · push Not at hgt
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hgt⟩, hpr⟩)
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
  have ha_sub_Pz : a.primeFactors ⊆ Pz := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (ha_le p hp)⟩, hpr⟩
  have hdisj_aN : Disjoint a.primeFactors N.primeFactors := hcop.disjoint_primeFactors
  have hVa_eq : Va N a z = ∏ p ∈ S,
      if p ∣ a * N then (1 : ℝ) else (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    unfold Va
    symm
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    congr 1
    ext p
    simp only [S, Pz, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨h1 | ⟨hpr, hdvd, _⟩, hnd⟩
      · exact ⟨h1.1, h1.2, hnd⟩
      · exact absurd (dvd_mul_of_dvd_right hdvd a) hnd
    · rintro ⟨⟨h1, h2⟩, hpr, hnd⟩
      exact ⟨Or.inl ⟨⟨h1, h2⟩, hpr⟩, hnd⟩
  have hE_fin : (∏ p ∈ Pz, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
      (∏ p ∈ N.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 - (1 : ℝ) / (p : ℝ))⁻¹) =
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    rw [hS_eq, Finset.prod_union hS_disj]
  have h2S : 2 ∈ S := Finset.mem_union_left _ h2Pz
  have hfin_eq : (∏ p ∈ S, (if p ∣ a * N then (1 : ℝ) else (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
      (1 - (1 : ℝ) / (p : ℝ))⁻¹) =
      2 * (∏ p ∈ S, fC2 p) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
        (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hNsub : N.primeFactors ⊆ S := Finset.subset_union_right
    have hasub : a.primeFactors ⊆ S := ha_sub_Pz.trans Finset.subset_union_left
    have hN_on_S : (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
        ∏ p ∈ S, if p ∈ N.primeFactors ∧ 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
      rw [← Finset.prod_subset hNsub]
      · refine Finset.prod_congr rfl fun p hp => ?_; simp [hp]
      · intro p _ hpN; simp [hpN]
    have ha_on_S : (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∏ p ∈ S, if p ∈ a.primeFactors then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
      rw [← Finset.prod_subset hasub]
      · refine Finset.prod_congr rfl fun p hp => ?_; simp [hp]
      · intro p _ hpa; simp [hpa]
    have h2_on_S : (∏ p ∈ S, if p = 2 then (2 : ℝ) else 1) = 2 := by
      rw [Finset.prod_ite_eq' S 2 (fun _ => (2 : ℝ)), ite_eq_left h2S]
    have hrhs : (2 : ℝ) * (∏ p ∈ S, fC2 p) *
        (∏ p ∈ S, if p ∈ N.primeFactors ∧ 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
        (∏ p ∈ S, if p ∈ a.primeFactors then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
        ∏ p ∈ S, ((if p = 2 then (2 : ℝ) else 1) * fC2 p *
          (if p ∈ N.primeFactors ∧ 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
          (if p ∈ a.primeFactors then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) := by
      simp only [Finset.prod_mul_distrib, h2_on_S]
    rw [hN_on_S, ha_on_S, hrhs]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr : p.Prime := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · exact Nat.prime_of_mem_primeFactors h2
    by_cases hp2 : p = 2
    · subst hp2
      have h2aN : 2 ∣ a * N := dvd_mul_of_dvd_right h2N a
      have h2_not_amem : 2 ∉ a.primeFactors := fun h => h2_not_a (Nat.dvd_of_mem_primeFactors h)
      simp only [h2aN, ite_true, fC2, lt_irrefl, and_false, ite_false, h2_not_amem]
      norm_num
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
      have hf_eq : fC2 p = 1 - 1 / ((p : ℝ) - 1) ^ 2 := ite_eq_left ⟨hpr, hp_gt2⟩
      by_cases hpN : p ∈ N.primeFactors
      · have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj_aN hpN
        have hdvd : p ∣ a * N := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpN) a
        simp only [hdvd, ite_true, hp2, ite_false, hf_eq, hpN, hp_gt2, and_self, hpa,
          one_mul, mul_one]
        exact hrat_dvd p hp_gt2
      · by_cases hpa : p ∈ a.primeFactors
        · have hdvd : p ∣ a * N := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hpa) N
          simp only [hdvd, ite_true, hp2, ite_false, hf_eq, hpN, false_and, hpa,
            one_mul, mul_one]
          exact hrat_dvd p hp_gt2
        · have hnd : ¬ p ∣ a * N := by
            intro h
            rcases hpr.dvd_mul.mp h with h1 | h2
            · exact hpa (Nat.mem_primeFactors.mpr ⟨hpr, h1, ha0⟩)
            · exact hpN (Nat.mem_primeFactors.mpr ⟨hpr, h2, hN0⟩)
          simp only [hnd, ite_false, hp2, hf_eq, hpN, false_and, hpa, one_mul, mul_one]
          exact hrat p hp_gt2
  unfold KcThm16.Sa KcThm16.Sval Econst
  change Va N a z * (((∏ p ∈ Pz, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
      (∏ p ∈ N.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 - (1 : ℝ) / (p : ℝ))⁻¹)) *
      (∏' p : ℕ, if Nat.Prime p ∧ z < (p : ℝ) ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) = _
  rw [hVa_eq, hE_fin, ← mul_assoc, ← Finset.prod_mul_distrib, hfin_eq]
  have hC2' : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      (∏ p ∈ S, fC2 p) *
        ∏' p : ℕ, if Nat.Prime p ∧ z < (p : ℝ) ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 :=
    hC2_split
  rw [hC2']
  ring

end

end KcThm16.TypeI
