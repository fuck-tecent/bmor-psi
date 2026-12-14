import Mathlib
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Window
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Mellin
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Model
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Spectrum
import Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve

open MeasureTheory Real Filter Set Topology
open FixedEvenDirectSpectrumBudgetCentralCount.Window
open FixedEvenDirectSpectrumBudgetCentralCount.Mellin

noncomputable section
namespace FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic

/-!
### Kernel integrals and block-sum sieve reduction for `1 ≤ k ≤ N`
-/

lemma integral_k0_univ {B : ℝ} (hB : 0 < B) :
    (∫ x : ℝ, B / (1 + 2 * B * |x - 1 / 2|) ^ 2) = 1 := by
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => B / (1 + 2 * B * |y|) ^ 2) (1 / 2 : ℝ)
  rw [hshift]
  have heq : (fun y : ℝ => B / (1 + 2 * B * |y|) ^ 2) =
      fun y : ℝ => B * ((1 + (2 * B) * |y|)⁻¹ ^ 2) := by
    ext y; rw [inv_pow, div_eq_mul_inv]
  rw [heq, integral_const_mul, integral_inv_one_add_B_abs_sq (by positivity : 0 < 2 * B)]
  field_simp [hB.ne']

lemma integrable_k0 {B : ℝ} (hB : 0 < B) :
    Integrable (fun x : ℝ => B / (1 + 2 * B * |x - 1 / 2|) ^ 2) := by
  have h1 : Integrable (fun y : ℝ => B / (1 + 2 * B * |y|) ^ 2) := by
    have heq : (fun y : ℝ => B / (1 + 2 * B * |y|) ^ 2) =
        fun y : ℝ => B * ((1 + (2 * B) * |y|)⁻¹ ^ 2) := by
      ext y; rw [inv_pow, div_eq_mul_inv]
    rw [heq]
    exact (integrable_inv_one_add_B_abs_sq (by positivity : 0 < 2 * B)).const_mul B
  exact h1.comp_sub_right (1 / 2 : ℝ)

lemma integral_k0_tail_real {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    (∫ x in Iic (1 / 2 - C / B) ∪ Ici (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) ≤
      1 / (1 + 2 * C) := by
  have hint_full := integrable_k0 hB
  have hunion : (∫ x in Iic (1 / 2 - C / B) ∪ Ici (1 / 2 + C / B),
      B / (1 + 2 * B * |x - 1 / 2|) ^ 2) ≤
      (∫ x in Iic (1 / 2 - C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) +
      (∫ x in Ici (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) := by
    rw [← integral_indicator (measurableSet_Iic.union measurableSet_Ici),
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_add (hint_full.indicator measurableSet_Iic) (hint_full.indicator measurableSet_Ici)]
    refine integral_mono (hint_full.indicator (measurableSet_Iic.union measurableSet_Ici))
      ((hint_full.indicator measurableSet_Iic).add (hint_full.indicator measurableSet_Ici)) fun x => ?_
    have hnn : 0 ≤ B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by positivity
    by_cases h1 : x ∈ Iic (1 / 2 - C / B)
    · by_cases h2 : x ∈ Ici (1 / 2 + C / B)
      · rw [indicator_of_mem (Or.inl h1), indicator_of_mem h1, indicator_of_mem h2]; linarith
      · rw [indicator_of_mem (Or.inl h1), indicator_of_mem h1, indicator_of_notMem h2, add_zero]
    · by_cases h2 : x ∈ Ici (1 / 2 + C / B)
      · rw [indicator_of_mem (Or.inr h2), indicator_of_notMem h1, indicator_of_mem h2, zero_add]
      · rw [indicator_of_notMem (by rintro (h | h) <;> contradiction),
          indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
  have hright : (∫ x in Ici (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) =
      1 / (2 * (1 + 2 * C)) := by
    rw [integral_Ici_eq_integral_Ioi]
    let F : ℝ → ℝ := fun x => -(1 / 2) * (1 + 2 * B * (x - 1 / 2))⁻¹
    have hderiv : ∀ x ∈ Ici (1 / 2 + C / B),
        HasDerivAt F (B / (1 + 2 * B * (x - 1 / 2)) ^ 2) x := by
      intro x hx
      have hge : 1 / 2 + C / B ≤ x := mem_Ici.mp hx
      have hpos : 0 < 1 + 2 * B * (x - 1 / 2) := by
        have : 0 ≤ x - 1 / 2 := by linarith [div_nonneg hC hB.le]
        positivity
      have hd1 : HasDerivAt (fun t => 1 + 2 * B * (t - 1 / 2)) (2 * B) x := by
        have := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).sub_const (1 / 2)).const_mul (2 * B))
        exact this.congr_deriv (by ring)
      exact ((hd1.inv hpos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv (by field_simp [hpos.ne'])
    have htend : Tendsto F atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => 1 + 2 * B * (x - 1 / 2)) atTop atTop :=
        tendsto_const_nhds.add_atTop
          ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity : 0 < 2 * B))
      simpa [F] using (tendsto_inv_atTop_zero.comp hlin).const_mul (-(1 / 2 : ℝ))
    have hcongr : (∫ x in Ioi (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) =
        ∫ x in Ioi (1 / 2 + C / B), B / (1 + 2 * B * (x - 1 / 2)) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        rw [abs_of_nonneg (by linarith [mem_Ioi.mp hx, div_nonneg hC hB.le])]
    have hint_r : IntegrableOn (fun x => B / (1 + 2 * B * (x - 1 / 2)) ^ 2) (Ioi (1 / 2 + C / B)) :=
      hint_full.integrableOn.congr_fun (fun x hx => by
        dsimp only; rw [abs_of_nonneg (by linarith [mem_Ioi.mp hx, div_nonneg hC hB.le])])
        measurableSet_Ioi
    rw [hcongr, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_r htend]
    simp only [F, zero_sub, neg_mul, neg_neg, add_sub_cancel_left]
    have hBC : 2 * B * (C / B) = 2 * C := by field_simp [hB.ne']
    rw [hBC]; field_simp [(by positivity : (1 + 2 * C) ≠ 0)]
  have hleft : (∫ x in Iic (1 / 2 - C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) =
      ∫ x in Ici (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
    have htrans := integral_sub_left_eq_self
      (fun x => (Ici (1 / 2 + C / B)).indicator (fun x => B / (1 + 2 * B * |x - 1 / 2|) ^ 2) x) volume (1 : ℝ)
    rw [← htrans]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hmem : 1 - x ∈ Ici (1 / 2 + C / B) ↔ x ∈ Iic (1 / 2 - C / B) := by
      simp only [mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    have habs : |(1 - x) - 1 / 2| = |x - 1 / 2| := by
      rw [show (1 - x) - 1 / 2 = -(x - 1 / 2) by ring, abs_neg]
    dsimp only
    by_cases hx : x ∈ Iic (1 / 2 - C / B)
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), habs]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]
  have hsum_eq : 1 / (2 * (1 + 2 * C)) + 1 / (2 * (1 + 2 * C)) = 1 / (1 + 2 * C) := by
    field_simp [(by positivity : (1 + 2 * C) ≠ 0)]; ring
  linarith

lemma integral_Hlog_kernel_Icc_two {B : ℝ} (hB : 1 ≤ B) :
    (∫ x in Icc (0 : ℝ) 2, 1 / (1 + 2 * B * |x - 1 / 2|)) ≤ 3 * Real.log (1 + B) / B := by
  have hB0 : 0 < B := by linarith
  have hcont : Continuous (fun x : ℝ => 1 / (1 + 2 * B * |x - 1 / 2|)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).abs))
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)]
  have h01 : (∫ x in (0 : ℝ)..1, 1 / (1 + 2 * B * |x - 1 / 2|)) = Real.log (1 + B) / B := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
    exact integral_Hlog_kernel_full hB0
  have h12 : (∫ x in (1 : ℝ)..2, 1 / (1 + 2 * B * |x - 1 / 2|)) ≤ 1 / B := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
    have hpt : ∀ x ∈ Icc (1 : ℝ) 2, 1 / (1 + 2 * B * |x - 1 / 2|) ≤ 1 / B := by
      intro x hx
      have hge : 1 / 2 ≤ |x - 1 / 2| := by
        rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
      have hden : B ≤ 1 + 2 * B * |x - 1 / 2| := by nlinarith
      exact one_div_le_one_div_of_le hB0 hden
    calc (∫ x in Icc (1 : ℝ) 2, 1 / (1 + 2 * B * |x - 1 / 2|))
        ≤ ∫ _x in Icc (1 : ℝ) 2, (1 / B) :=
          setIntegral_mono_on hcont.integrableOn_Icc
            (integrableOn_const (hs := (measure_Icc_lt_top (μ := volume)).ne)) measurableSet_Icc hpt
      _ = 1 / B := by
          rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by norm_num : (0 : ℝ) ≤ 2 - 1)]
          ring
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log (1 + B) := by
    have h2 : Real.exp 1 ≤ (1 + B) ^ 2 := by
      have := Real.exp_one_lt_d9
      nlinarith
    have hl := Real.log_le_log (Real.exp_pos 1) h2
    rw [Real.log_exp, Real.log_pow] at hl
    push_cast at hl; linarith
  have hdiv : 1 / B ≤ 2 * Real.log (1 + B) / B := div_le_div_of_nonneg_right hlog2 hB0.le
  have hsum_eq : Real.log (1 + B) / B + 2 * Real.log (1 + B) / B = 3 * Real.log (1 + B) / B := by ring
  linarith

private lemma sum_disjoint_block_integrals {F : ℝ → ℝ} {Ω : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hF_nn : ∀ x, 0 ≤ F x) (hF_int : IntegrableOn F Ω) (S_q : Finset ℕ)
    (hsub : ∀ q ∈ S_q, Ioo ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d) ⊆ Ω) :
    (∑ q ∈ S_q, ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), F x) ≤
      ∫ x in Ω, F x := by
  have heq : (∑ q ∈ S_q, ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), F x) =
      ∑ q ∈ S_q, ∫ x in Ioo ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), F x :=
    Finset.sum_congr rfl fun q _ => integral_Icc_eq_integral_Ioo
  rw [heq]
  have hdisj : (S_q : Set ℕ).PairwiseDisjoint (fun q => Ioo ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((q₁ + 1 : ℕ) : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hlt
      have : ((q₁ + 1 : ℕ) : ℝ) * d ≤ (q₂ : ℝ) * d := mul_le_mul_of_nonneg_right hle hd.le
      linarith [hx₁.2, hx₂.1]
    · have hle : ((q₂ + 1 : ℕ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hgt
      have : ((q₂ + 1 : ℕ) : ℝ) * d ≤ (q₁ : ℝ) * d := mul_le_mul_of_nonneg_right hle hd.le
      linarith [hx₂.2, hx₁.1]
  rw [← MeasureTheory.integral_biUnion_finset S_q (fun _ _ => measurableSet_Ioo) hdisj
    (fun q hq => hF_int.mono_set (hsub q hq))]
  refine setIntegral_mono_set hF_int (Eventually.of_forall hF_nn) ?_
  refine Eventually.of_forall fun x hx => ?_
  simp only [mem_iUnion] at hx
  obtain ⟨q, hq, hxq⟩ := hx
  exact hsub q hq hxq

lemma exists_N_block (B₁ : ℝ) :
    ∃ N_blk : ℕ, 16 ≤ N_blk ∧ ∀ N : ℕ, N_blk ≤ N →
      let B := Real.log (Real.log (N : ℝ))
      let H := Nat.floor ((N : ℝ) / B)
      max B₁ 2 ≤ B ∧ 1 ≤ H ∧ (N : ℝ) ^ (9 / 10 : ℝ) ≤ (H : ℝ) ∧ H ≤ N ∧
        (H : ℝ) ≤ (N : ℝ) / B := by
  have htend_B : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (htend_B.eventually (eventually_ge_atTop (max B₁ 2)))
  have htend_rpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (htend_rpow.eventually (eventually_ge_atTop (40 : ℝ)))
  refine ⟨max 16 (max N1 N2), le_max_left _ _, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  intro B H
  have hB_ge : max B₁ 2 ≤ B := hN1 N hN1'
  have hB2 : 2 ≤ B := (le_max_right B₁ 2).trans hB_ge
  have hB0 : 0 < B := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hB_le : B ≤ 20 * (N : ℝ) ^ (1 / 20 : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have h1 : B ≤ Real.log (N : ℝ) := (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 20 : ℝ))
    rw [Real.log_rpow hNpos] at h2
    linarith
  have h40 : (40 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := hN2 N hN2'
  have hN910_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
  have hdiv_ge : (N : ℝ) ^ (9 / 10 : ℝ) + 1 ≤ (N : ℝ) / B := by
    rw [le_div_iff₀ hB0]
    have hsplit : (N : ℝ) ^ (9 / 10 : ℝ) * ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    have h1 : ((N : ℝ) ^ (9 / 10 : ℝ) + 1) * B ≤ (2 * (N : ℝ) ^ (9 / 10 : ℝ)) * (20 * (N : ℝ) ^ (1 / 20 : ℝ)) :=
      mul_le_mul (by linarith) hB_le hB0.le (by positivity)
    have h2 : 40 * (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) ≤
        (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
      have : 0 ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by positivity
      nlinarith
    linarith
  have hH_le_div : (H : ℝ) ≤ (N : ℝ) / B := Nat.floor_le (by positivity)
  have hH_ge : (N : ℝ) ^ (9 / 10 : ℝ) ≤ (H : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((N : ℝ) / B)
    linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := hN910_ge1.trans hH_ge
    exact_mod_cast this
  have hHN : H ≤ N := by
    have h1 : (H : ℝ) ≤ (N : ℝ) := hH_le_div.trans (div_le_self hNpos.le (by linarith))
    exact_mod_cast h1
  exact ⟨hB_ge, hH1, hH_ge, hHN, hH_le_div⟩


/-!
### Factored helper bounds for `1 ≤ k ≤ N`
-/

private lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤ (∑ x ∈ t a, f x) + (∑ x ∈ s.biUnion t, f x) := by
      have hadd := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma pp_sum_bound {N k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {K_val : ℝ} (hKv : 0 ≤ K_val) {w : ℕ → ℝ}
    (hw : ∀ m ∈ Finset.Ico 1 (k * N), 0 ≤ w m ∧ w m ≤ K_val) :
    (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
      (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => ¬ (m.Prime ∧ (k * N - m).Prime)),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) * w m) ≤
      (16 * K_val / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) := by
  set X := k * N
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hX2 : 2 ≤ X := by have := Nat.mul_le_mul hk1 hN2; omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let Snp := (Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ IsPrimePow (X - m) ∧
    ¬ (m.Prime ∧ (X - m).Prime))
  have hsum_eq : (∑ m ∈ (Finset.Ico 1 X).filter (fun m => ¬ (m.Prime ∧ (X - m).Prime)),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) * w m) =
      ∑ m ∈ Snp, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) * w m := by
    refine (Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)).symm
    · simp only [Snp, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.2.2⟩
    · simp only [Snp, Finset.mem_filter] at hm hnot
      have hfail : ¬ (IsPrimePow m ∧ IsPrimePow (X - m)) := fun h => hnot ⟨hm.1, h.1, h.2, hm.2⟩
      rcases not_and_or.mp hfail with h1 | h2
      · have hz : ArithmeticFunction.vonMangoldt m = 0 := by
          rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right h1]
        rw [hz]; ring
      · have hz : ArithmeticFunction.vonMangoldt (X - m) = 0 := by
          rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right h2]
        rw [hz]; ring
  rw [hsum_eq]
  have hsum_le : (∑ m ∈ Snp, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) * w m) ≤
      (Snp.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * K_val) := by
    calc _ ≤ ∑ _m ∈ Snp, ((Real.log (X : ℝ)) ^ 2 * K_val) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmI := (Finset.mem_filter.mp hm).1
          have hmI' := Finset.mem_Ico.mp hmI
          exact mul_le_mul (vonMangoldt_mul_le_sq_log hmI'.1 hmI'.2) (hw m hmI).2 (hw m hmI).1 (sq_nonneg _)
      _ = (Snp.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * K_val) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := nonprime_pair_card_le X hX2
  have hlogX : Real.log (X : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hXle : (X : ℝ) ≤ (N : ℝ) ^ 2 := by
      unfold X; rw [sq]; exact_mod_cast Nat.mul_le_mul_right N hkN
    have hl := Real.log_le_log hXpos hXle
    rw [Real.log_pow] at hl; push_cast at hl; exact hl
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hlogX3 : (Real.log (X : ℝ)) ^ 3 ≤ 8 * (Real.log (N : ℝ)) ^ 3 := by
    have := pow_le_pow_left₀ hlogX_nn hlogX 3
    linarith [show (2 * Real.log (N : ℝ)) ^ 3 = 8 * (Real.log (N : ℝ)) ^ 3 by ring]
  have hpref : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) ≤ 1 / (X : ℝ) := by
    have hXeq : (X : ℝ) = (k : ℝ) * (N : ℝ) := by unfold X; push_cast; rfl
    rw [hXeq, div_le_div_iff₀ (by positivity) (by positivity)]
    have htot : (N.totient : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.totient_le N
    nlinarith [show 0 < (k : ℝ) * (N : ℝ) by positivity]
  have hsqrt_le : Real.sqrt (X : ℝ) / (X : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by
    have hsqX : Real.sqrt (X : ℝ) / (X : ℝ) = 1 / Real.sqrt (X : ℝ) := by
      rw [div_eq_div_iff hXpos.ne' (Real.sqrt_pos.mpr hXpos).ne', one_mul, Real.mul_self_sqrt hXpos.le]
    rw [hsqX]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hNpos)
      (Real.sqrt_le_sqrt (by exact_mod_cast (show N ≤ X by unfold X; exact Nat.le_mul_of_pos_left N (by omega))))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
          (∑ m ∈ Snp, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) * w m)
      ≤ (1 / (X : ℝ)) * ((2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2)) *
          ((Real.log (X : ℝ)) ^ 2 * K_val)) := by
        refine mul_le_mul hpref
          (hsum_le.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
          (Finset.sum_nonneg fun m hm =>
            mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
              (hw m (Finset.mem_filter.mp hm).1).1) (by positivity)
    _ = (Real.sqrt (X : ℝ) / (X : ℝ)) * ((2 * K_val / Real.log 2) * (Real.log (X : ℝ)) ^ 3) := by ring
    _ ≤ (1 / Real.sqrt (N : ℝ)) * ((2 * K_val / Real.log 2) * (8 * (Real.log (N : ℝ)) ^ 3)) :=
        mul_le_mul hsqrt_le (mul_le_mul_of_nonneg_left hlogX3 (by positivity)) (by positivity) (by positivity)
    _ = (16 * K_val / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) := by ring

private lemma sieve_H0_bound {N k H : ℕ} {B C_W C_sieve : ℝ}
    (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hH1 : 1 ≤ H)
    (hB : 1 ≤ B) (hCW : 0 < C_W) (hCs : 0 < C_sieve) (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    (hH_div : (H : ℝ) ≤ (N : ℝ) / B)
    (hsieve_q : ∀ A : ℕ, (((Finset.Ico A (A + H)).filter (fun p =>
        p < k * N ∧ p.Prime ∧ (k * N - p).Prime)).card : ℝ) ≤
      C_sieve * ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (P_m : ℕ → Prop) [DecidablePred P_m] (Ω : Set ℝ)
    (hΩ : ∀ q : ℕ, q < (k * N) / H + 1 →
      (∃ m ∈ Finset.Ico (q * H) (q * H + H), 1 ≤ m ∧ m < k * N ∧ P_m m) →
      Ioo ((q : ℝ) * ((H : ℝ) / ((k * N : ℕ) : ℝ)))
        (((q + 1 : ℕ) : ℝ) * ((H : ℝ) / ((k * N : ℕ) : ℝ))) ⊆ Ω) :
    (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
      (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => m.Prime ∧ (k * N - m).Prime ∧ P_m m),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
          H0 B ((m : ℝ) / ((k * N : ℕ) : ℝ))) ≤
      288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
        (∫ x in Ω, B / (1 + 2 * B * |x - 1 / 2|) ^ 2) := by
  set X := k * N
  have hB0 : 0 < B := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hX2 : 2 ≤ X := by have := Nat.mul_le_mul hk1 hN2; omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  set Q := X / H + 1
  set d : ℝ := (H : ℝ) / (X : ℝ)
  have hd_pos : 0 < d := div_pos hHpos hXpos
  have hd_le : d ≤ 1 / B := by
    have hXge : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N (by omega : 0 < k)
    calc (H : ℝ) / (X : ℝ) ≤ ((N : ℝ) / B) / (X : ℝ) := div_le_div_of_nonneg_right hH_div hXpos.le
      _ = ((N : ℝ) / (X : ℝ)) / B := by ring
      _ ≤ 1 / B := div_le_div_of_nonneg_right ((div_le_one hXpos).mpr hXge) hB0.le
  let activeQ := (Finset.range Q).filter (fun q =>
    ∃ m ∈ Finset.Ico (q * H) (q * H + H), 1 ≤ m ∧ m < X ∧ P_m m)
  have hcover : (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧ P_m m) ⊆
      activeQ.biUnion (fun q => (Finset.Ico (q * H) (q * H + H)).filter
        (fun m => m < X ∧ m.Prime ∧ (X - m).Prime)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, activeQ, Finset.mem_range] at hm ⊢
    refine ⟨m / H, ⟨?_, ⟨m, ⟨Nat.div_mul_le_self m H, ?_⟩, hm.1.1, hm.1.2, hm.2.2.2⟩⟩,
      ⟨Nat.div_mul_le_self m H, ?_⟩, hm.1.2, hm.2.1, hm.2.2.1⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2.le)
    · have := Nat.lt_div_mul_add (a := m) (by omega : 0 < H); omega
    · have := Nat.lt_div_mul_add (a := m) (by omega : 0 < H); omega
  have hF_nn : ∀ m, 0 ≤ ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
      H0 B ((m : ℝ) / (X : ℝ)) := fun m =>
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
      (setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Pwin_nonneg hM _ _))
  have hsum_blocks := (Finset.sum_le_sum_of_subset_of_nonneg hcover fun m _ _ => hF_nn m).trans
    (finset_sum_biUnion_le activeQ _ _ hF_nn)
  have hlogX_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
    have hXle : (X : ℝ) ≤ (N : ℝ) ^ 2 := by
      unfold X; rw [sq]; exact_mod_cast Nat.mul_le_mul_right N hkN
    have hl := Real.log_le_log hXpos hXle
    rw [Real.log_pow] at hl; push_cast at hl
    have hnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    nlinarith [pow_le_pow_left₀ hnn hl 2]
  have hblock_each : ∀ q ∈ activeQ,
      (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        (∑ m ∈ (Finset.Ico (q * H) (q * H + H)).filter (fun m => m < X ∧ m.Prime ∧ (X - m).Prime),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            H0 B ((m : ℝ) / (X : ℝ))) ≤
        288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by
    intro q _
    set Bq := (Finset.Ico (q * H) (q * H + H)).filter (fun m => m < X ∧ m.Prime ∧ (X - m).Prime)
    set Iq := ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), B / (1 + 2 * B * |x - 1 / 2|) ^ 2
    have hlen_eq : ((q + 1 : ℕ) : ℝ) * d - (q : ℝ) * d = d := by push_cast; ring
    have hterm_le : ∀ m ∈ Bq,
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          H0 B ((m : ℝ) / (X : ℝ)) ≤
        (Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * (9 / d) * Iq) := by
      intro m hm
      simp only [Bq, Finset.mem_filter, Finset.mem_Ico] at hm
      have hm1 : 1 ≤ m := hm.2.2.1.one_le
      have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hm1) hXpos
      have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hm.2.1)
      have hH0 := (H0_integrable_and_bound hB hCW hM hW hr0 hr1).2
      have hr_mem : (m : ℝ) / (X : ℝ) ∈ Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d) := by
        constructor
        · have h1 : ((q * H : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1.1
          rw [Nat.cast_mul] at h1
          calc (q : ℝ) * d = (q : ℝ) * (H : ℝ) / (X : ℝ) := by unfold d; ring
            _ ≤ (m : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right h1 hXpos.le
        · have h2 : (m : ℝ) ≤ ((q * H + H : ℕ) : ℝ) := by exact_mod_cast hm.1.2.le
          rw [Nat.cast_add, Nat.cast_mul] at h2
          calc (m : ℝ) / (X : ℝ) ≤ ((q : ℝ) * (H : ℝ) + (H : ℝ)) / (X : ℝ) :=
                div_le_div_of_nonneg_right h2 hXpos.le
            _ = ((q + 1 : ℕ) : ℝ) * d := by unfold d; push_cast; ring
      have hblk_bd := block_H0_bound hB0 (by linarith : (q : ℝ) * d ≤ ((q + 1 : ℕ) : ℝ) * d)
        (by rw [hlen_eq]; exact hd_le) hr_mem
      rw [hlen_eq] at hblk_bd
      have hker_le : B / (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) ^ 2 ≤ (9 / d) * Iq := by
        rw [show (9 / d) * Iq = 9 * Iq / d by ring, le_div_iff₀ hd_pos]; linarith
      have hH0_le : H0 B ((m : ℝ) / (X : ℝ)) ≤ 4 * C_W ^ 2 * ((9 / d) * Iq) := by
        have : 4 * C_W ^ 2 * B / (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) ^ 2 =
            4 * C_W ^ 2 * (B / (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) ^ 2) := by ring
        rw [this] at hH0
        exact hH0.trans (mul_le_mul_of_nonneg_left hker_le (by positivity))
      have hH0_nn : 0 ≤ H0 B ((m : ℝ) / (X : ℝ)) :=
        setIntegral_nonneg measurableSet_Ioi fun v hv =>
          mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Pwin_nonneg hM _ _)
      refine mul_le_mul (vonMangoldt_mul_le_sq_log hm1 hm.2.1) (hH0_le.trans_eq (by ring))
        hH0_nn (sq_nonneg _)
    have hcard_sieve : (Bq.card : ℝ) ≤
        C_sieve * (X : ℝ) / (X.totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := hsieve_q (q * H)
    have hIq_nn : 0 ≤ Iq := setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity
    have hsum_q : (∑ m ∈ Bq, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
        H0 B ((m : ℝ) / (X : ℝ))) ≤
        (Bq.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * (9 / d) * Iq)) := by
      calc _ ≤ ∑ _m ∈ Bq, ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * (9 / d) * Iq)) :=
            Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have htot_rat := totient_ratio_rpow_le (by omega : 1 ≤ N) hk1
    have halg : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        ((C_sieve * (X : ℝ) / (X.totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          ((4 * (Real.log (N : ℝ)) ^ 2) * (4 * C_W ^ 2 * (9 / d) * Iq))) =
        144 * C_W ^ 2 * C_sieve *
          ((N.totient : ℝ) / (N : ℝ) * ((X : ℝ) / (X.totient : ℝ))) * Iq := by
      have hXeq : (X : ℝ) = (k : ℝ) * (N : ℝ) := by unfold X; push_cast; rfl
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have htotX_pos : (0 : ℝ) < (X.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < X)
      unfold d; rw [hXeq]
      field_simp [hkpos.ne', hNpos.ne', hHpos.ne', htotX_pos.ne', hlogN_pos.ne']; ring
    calc (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
            (∑ m ∈ Bq, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              H0 B ((m : ℝ) / (X : ℝ)))
        ≤ (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
            ((C_sieve * (X : ℝ) / (X.totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) *
              ((4 * (Real.log (N : ℝ)) ^ 2) * (4 * C_W ^ 2 * (9 / d) * Iq))) := by
          refine mul_le_mul_of_nonneg_left (hsum_q.trans ?_) (by positivity)
          exact mul_le_mul hcard_sieve
            (mul_le_mul_of_nonneg_right hlogX_le (by positivity)) (by positivity) (by positivity)
      _ = 144 * C_W ^ 2 * C_sieve *
            ((N.totient : ℝ) / (N : ℝ) * ((X : ℝ) / (X.totient : ℝ))) * Iq := halg
      _ ≤ 144 * C_W ^ 2 * C_sieve * (2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ)) * Iq := by gcongr
      _ = 288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * Iq := by ring
  calc (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
          (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧ P_m m),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              H0 B ((m : ℝ) / (X : ℝ)))
      ≤ ∑ q ∈ activeQ, (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
          (∑ m ∈ (Finset.Ico (q * H) (q * H + H)).filter (fun m => m < X ∧ m.Prime ∧ (X - m).Prime),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              H0 B ((m : ℝ) / (X : ℝ))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum_blocks (by positivity)
    _ ≤ ∑ q ∈ activeQ, (288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) :=
        Finset.sum_le_sum hblock_each
    _ = 288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∑ q ∈ activeQ, ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d),
            B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∫ x in Ω, B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_disjoint_block_integrals hd_pos (fun _ => by positivity)
          (integrable_k0 hB0).integrableOn activeQ (fun q hq => by
            have ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
            exact hΩ q (Finset.mem_range.mp hq1) hq2)

private lemma sieve_Hlog_bound {N k H : ℕ} {B C_W C_sieve : ℝ}
    (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hH1 : 1 ≤ H)
    (hB : 1 ≤ B) (hCW : 0 < C_W) (hCs : 0 < C_sieve) (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    (hH_div : (H : ℝ) ≤ (N : ℝ) / B)
    (hsieve_q : ∀ A : ℕ, (((Finset.Ico A (A + H)).filter (fun p =>
        p < k * N ∧ p.Prime ∧ (k * N - p).Prime)).card : ℝ) ≤
      C_sieve * ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) :
    (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
      (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => m.Prime ∧ (k * N - m).Prime),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
          Hlog B ((m : ℝ) / ((k * N : ℕ) : ℝ))) ≤
      576 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * (Real.log (1 + B) / B) := by
  set X := k * N
  have hB0 : 0 < B := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hX2 : 2 ≤ X := by have := Nat.mul_le_mul hk1 hN2; omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  set Q := X / H + 1
  set d : ℝ := (H : ℝ) / (X : ℝ)
  have hd_pos : 0 < d := div_pos hHpos hXpos
  have hd_le : d ≤ 1 / B := by
    have hXge : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N (by omega : 0 < k)
    calc (H : ℝ) / (X : ℝ) ≤ ((N : ℝ) / B) / (X : ℝ) := div_le_div_of_nonneg_right hH_div hXpos.le
      _ = ((N : ℝ) / (X : ℝ)) / B := by ring
      _ ≤ 1 / B := div_le_div_of_nonneg_right ((div_le_one hXpos).mpr hXge) hB0.le
  have hcover : (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime) ⊆
      (Finset.range Q).biUnion (fun q => (Finset.Ico (q * H) (q * H + H)).filter
        (fun m => m < X ∧ m.Prime ∧ (X - m).Prime)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range] at hm ⊢
    refine ⟨m / H, Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2.le),
      ⟨Nat.div_mul_le_self m H, ?_⟩, hm.1.2, hm.2.1, hm.2.2⟩
    have := Nat.lt_div_mul_add (a := m) (by omega : 0 < H); omega
  have hF_nn : ∀ m, 0 ≤ ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
      Hlog B ((m : ℝ) / (X : ℝ)) := fun m =>
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
      (setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (abs_nonneg _))
          (Pwin_nonneg hM _ _))
  have hsum_blocks := (Finset.sum_le_sum_of_subset_of_nonneg hcover fun m _ _ => hF_nn m).trans
    (finset_sum_biUnion_le (Finset.range Q) _ _ hF_nn)
  have hlogX_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
    have hXle : (X : ℝ) ≤ (N : ℝ) ^ 2 := by
      unfold X; rw [sq]; exact_mod_cast Nat.mul_le_mul_right N hkN
    have hl := Real.log_le_log hXpos hXle
    rw [Real.log_pow] at hl; push_cast at hl
    have hnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    nlinarith [pow_le_pow_left₀ hnn hl 2]
  have hblock_each : ∀ q ∈ Finset.range Q,
      (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        (∑ m ∈ (Finset.Ico (q * H) (q * H + H)).filter (fun m => m < X ∧ m.Prime ∧ (X - m).Prime),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            Hlog B ((m : ℝ) / (X : ℝ))) ≤
        192 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), 1 / (1 + 2 * B * |x - 1 / 2|) := by
    intro q _
    set Bq := (Finset.Ico (q * H) (q * H + H)).filter (fun m => m < X ∧ m.Prime ∧ (X - m).Prime)
    set Iq := ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), 1 / (1 + 2 * B * |x - 1 / 2|)
    have hlen_eq : ((q + 1 : ℕ) : ℝ) * d - (q : ℝ) * d = d := by push_cast; ring
    have hterm_le : ∀ m ∈ Bq,
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          Hlog B ((m : ℝ) / (X : ℝ)) ≤
        (Real.log (X : ℝ)) ^ 2 * (8 * C_W ^ 2 * (3 / d) * Iq) := by
      intro m hm
      simp only [Bq, Finset.mem_filter, Finset.mem_Ico] at hm
      have hm1 : 1 ≤ m := hm.2.2.1.one_le
      have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hm1) hXpos
      have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hm.2.1)
      have hHlog := (Hlog_integrable_and_bound hB hCW hM hW hr0 hr1).2
      have hr_mem : (m : ℝ) / (X : ℝ) ∈ Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d) := by
        constructor
        · have h1 : ((q * H : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1.1
          rw [Nat.cast_mul] at h1
          calc (q : ℝ) * d = (q : ℝ) * (H : ℝ) / (X : ℝ) := by unfold d; ring
            _ ≤ (m : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right h1 hXpos.le
        · have h2 : (m : ℝ) ≤ ((q * H + H : ℕ) : ℝ) := by exact_mod_cast hm.1.2.le
          rw [Nat.cast_add, Nat.cast_mul] at h2
          calc (m : ℝ) / (X : ℝ) ≤ ((q : ℝ) * (H : ℝ) + (H : ℝ)) / (X : ℝ) :=
                div_le_div_of_nonneg_right h2 hXpos.le
            _ = ((q + 1 : ℕ) : ℝ) * d := by unfold d; push_cast; ring
      have hblk_bd := block_Hlog_bound hB0 (by linarith : (q : ℝ) * d ≤ ((q + 1 : ℕ) : ℝ) * d)
        (by rw [hlen_eq]; exact hd_le) hr_mem
      rw [hlen_eq] at hblk_bd
      have hker_le : 1 / (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) ≤ (3 / d) * Iq := by
        rw [show (3 / d) * Iq = 3 * Iq / d by ring, le_div_iff₀ hd_pos]; linarith
      have hHlog_le : Hlog B ((m : ℝ) / (X : ℝ)) ≤ 8 * C_W ^ 2 * ((3 / d) * Iq) := by
        have : 8 * C_W ^ 2 / (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) =
            8 * C_W ^ 2 * (1 / (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|)) := by ring
        rw [this] at hHlog
        exact hHlog.trans (mul_le_mul_of_nonneg_left hker_le (by positivity))
      have hHlog_nn : 0 ≤ Hlog B ((m : ℝ) / (X : ℝ)) :=
        setIntegral_nonneg measurableSet_Ioi fun v hv =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (abs_nonneg _))
            (Pwin_nonneg hM _ _)
      refine mul_le_mul (vonMangoldt_mul_le_sq_log hm1 hm.2.1) (hHlog_le.trans_eq (by ring))
        hHlog_nn (sq_nonneg _)
    have hcard_sieve : (Bq.card : ℝ) ≤
        C_sieve * (X : ℝ) / (X.totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := hsieve_q (q * H)
    have hIq_nn : 0 ≤ Iq := setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity
    have hsum_q : (∑ m ∈ Bq, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
        Hlog B ((m : ℝ) / (X : ℝ))) ≤
        (Bq.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (8 * C_W ^ 2 * (3 / d) * Iq)) := by
      calc _ ≤ ∑ _m ∈ Bq, ((Real.log (X : ℝ)) ^ 2 * (8 * C_W ^ 2 * (3 / d) * Iq)) :=
            Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have htot_rat := totient_ratio_rpow_le (by omega : 1 ≤ N) hk1
    have halg : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        ((C_sieve * (X : ℝ) / (X.totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          ((4 * (Real.log (N : ℝ)) ^ 2) * (8 * C_W ^ 2 * (3 / d) * Iq))) =
        96 * C_W ^ 2 * C_sieve *
          ((N.totient : ℝ) / (N : ℝ) * ((X : ℝ) / (X.totient : ℝ))) * Iq := by
      have hXeq : (X : ℝ) = (k : ℝ) * (N : ℝ) := by unfold X; push_cast; rfl
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have htotX_pos : (0 : ℝ) < (X.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < X)
      unfold d; rw [hXeq]
      field_simp [hkpos.ne', hNpos.ne', hHpos.ne', htotX_pos.ne', hlogN_pos.ne']; ring
    calc (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
            (∑ m ∈ Bq, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              Hlog B ((m : ℝ) / (X : ℝ)))
        ≤ (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
            ((C_sieve * (X : ℝ) / (X.totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) *
              ((4 * (Real.log (N : ℝ)) ^ 2) * (8 * C_W ^ 2 * (3 / d) * Iq))) := by
          refine mul_le_mul_of_nonneg_left (hsum_q.trans ?_) (by positivity)
          exact mul_le_mul hcard_sieve
            (mul_le_mul_of_nonneg_right hlogX_le (by positivity)) (by positivity) (by positivity)
      _ = 96 * C_W ^ 2 * C_sieve *
            ((N.totient : ℝ) / (N : ℝ) * ((X : ℝ) / (X.totient : ℝ))) * Iq := halg
      _ ≤ 96 * C_W ^ 2 * C_sieve * (2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ)) * Iq := by gcongr
      _ = 192 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * Iq := by ring
  have hcont_klog : Continuous (fun x : ℝ => 1 / (1 + 2 * B * |x - 1 / 2|)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).abs))
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
  have hsub2 : ∀ q ∈ Finset.range Q,
      Ioo ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d) ⊆ Icc (0 : ℝ) 2 := by
    intro q hq x hx
    have hqlt : q ≤ X / H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hqH : (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right H hqlt).trans (Nat.div_mul_le_self X H)
    have hhi : ((q + 1 : ℕ) : ℝ) * d ≤ 2 := by
      have : ((q + 1 : ℕ) : ℝ) * d = (q : ℝ) * (H : ℝ) / (X : ℝ) + d := by
        unfold d; push_cast; ring
      rw [this]
      have h1 : (q : ℝ) * (H : ℝ) / (X : ℝ) ≤ 1 := (div_le_one hXpos).mpr hqH
      have h2 : d ≤ 1 := hd_le.trans ((div_le_one hB0).mpr hB)
      linarith
    exact ⟨by linarith [hx.1, mul_nonneg (Nat.cast_nonneg q) hd_pos.le], by linarith [hx.2]⟩
  calc (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
          (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              Hlog B ((m : ℝ) / (X : ℝ)))
      ≤ ∑ q ∈ Finset.range Q, (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
          (∑ m ∈ (Finset.Ico (q * H) (q * H + H)).filter (fun m => m < X ∧ m.Prime ∧ (X - m).Prime),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              Hlog B ((m : ℝ) / (X : ℝ))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum_blocks (by positivity)
    _ ≤ ∑ q ∈ Finset.range Q, (192 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d), 1 / (1 + 2 * B * |x - 1 / 2|)) :=
        Finset.sum_le_sum hblock_each
    _ = 192 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∑ q ∈ Finset.range Q, ∫ x in Icc ((q : ℝ) * d) (((q + 1 : ℕ) : ℝ) * d),
            1 / (1 + 2 * B * |x - 1 / 2|) := by rw [← Finset.mul_sum]
    _ ≤ 192 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
          ∫ x in Icc (0 : ℝ) 2, 1 / (1 + 2 * B * |x - 1 / 2|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_disjoint_block_integrals hd_pos (fun _ => by positivity)
          hcont_klog.integrableOn_Icc (Finset.range Q) hsub2
    _ ≤ 192 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * (3 * Real.log (1 + B) / B) :=
        mul_le_mul_of_nonneg_left (integral_Hlog_kernel_Icc_two hB) (by positivity)
    _ = 576 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * (Real.log (1 + B) / B) := by ring

private lemma uniform_cCoeff_bound {N k H : ℕ} {B C_W C_sieve : ℝ}
    (hN2 : 2 ≤ N) (he : Even N) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hH1 : 1 ≤ H)
    (hB : 1 ≤ B) (hCW : 0 < C_W) (hCs : 0 < C_sieve) (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    (hH_div : (H : ℝ) ≤ (N : ℝ) / B)
    (hpp_le1 : B * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ≤ 1)
    (hsieve_q : ∀ A : ℕ, (((Finset.Ico A (A + H)).filter (fun p =>
        p < k * N ∧ p.Prime ∧ (k * N - p).Prime)).card : ℝ) ≤
      C_sieve * ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (u : ℝ) :
    ‖cCoeff N k B u‖ ≤
      (288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 + 64 * C_W ^ 2 / Real.log 2 +
        4 * C_W ^ 2 * (2 : ℝ) ^ 205) * (k : ℝ) ^ (1 / 200 : ℝ) := by
  have hB0 : 0 < B := by linarith
  have hMod := Mellin.Mod_bounds hB hCW hM hW
  set X := k * N
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hH0_le_const : ∀ m ∈ Finset.Ico 1 X,
      0 ≤ H0 B ((m : ℝ) / (X : ℝ)) ∧ H0 B ((m : ℝ) / (X : ℝ)) ≤ 4 * C_W ^ 2 * B := by
    intro m hm
    have hmI := Finset.mem_Ico.mp hm
    have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hmI.1) hXpos
    have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)
    refine ⟨setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Pwin_nonneg hM _ _), ?_⟩
    have h := (H0_integrable_and_bound hB hCW hM hW hr0 hr1).2
    have hden : 1 ≤ (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) ^ 2 := by
      have : 1 ≤ 1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2| := by
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg ((m : ℝ) / (X : ℝ) - 1 / 2))]
      nlinarith
    exact h.trans (div_le_self (by positivity) hden)
  have hact_bd : ‖actualC N k B u‖ ≤
      288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) +
        64 * C_W ^ 2 / Real.log 2 := by
    unfold actualC
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N),
        ((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
          Hc B ((m : ℝ) / (X : ℝ)) u‖ ≤
        ∑ m ∈ Finset.Ico 1 X,
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            H0 B ((m : ℝ) / (X : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hle1 : (∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N),
          ‖((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
            Hc B ((m : ℝ) / (X : ℝ)) u‖) ≤
          ∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              H0 B ((m : ℝ) / (X : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)]
        have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hmI.1) hXpos
        have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)
        have hH0 := H0_integrable_and_bound hB hCW hM hW hr0 hr1
        exact mul_le_mul_of_nonneg_left (Hc_norm_le hM hH0.1 u)
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
      exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ =>
        mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
          (hH0_le_const m hm).1)
    have hsplit : (∑ m ∈ Finset.Ico 1 X,
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          H0 B ((m : ℝ) / (X : ℝ))) =
        (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            H0 B ((m : ℝ) / (X : ℝ))) +
        (∑ m ∈ (Finset.Ico 1 X).filter (fun m => ¬ (m.Prime ∧ (X - m).Prime)),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            H0 B ((m : ℝ) / (X : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpr := sieve_H0_bound hN2 hk1 hkN hH1 hB hCW hCs hM hW hH_div hsieve_q
      (fun _ => True) univ (fun _ _ _ => subset_univ _)
    have hpr_eq : (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧ True) =
        (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime) := by ext m; simp
    rw [hpr_eq, Measure.restrict_univ, integral_k0_univ hB0, mul_one] at hpr
    have hnp := pp_sum_bound hN2 hk1 hkN (by positivity : 0 ≤ 4 * C_W ^ 2 * B) hH0_le_const
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnp' : (16 * (4 * C_W ^ 2 * B) / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ≤
        64 * C_W ^ 2 / Real.log 2 := by
      have heq : (16 * (4 * C_W ^ 2 * B) / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) =
          (64 * C_W ^ 2 / Real.log 2) * (B * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hpp_le1 (by positivity)).trans_eq (mul_one _)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2))
    rw [hsplit, mul_add] at hmul
    linarith only [hmul, hpr, hnp, hnp']
  have hmod_bd : ‖(((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) * ModC B u‖ ≤
      4 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (S_nonneg X))]
    have hModC_bd : ‖ModC B u‖ ≤ 4 * C_W ^ 2 := by
      unfold ModC
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : (∫ v in Ioi (0 : ℝ), ‖(v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
          ((Mellin.Mod B v : ℝ) : ℂ)‖) = ∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mellin.Mod B v := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hv0 : 0 < v := mem_Ioi.mp hv
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real,
          Real.norm_of_nonneg (Mellin.Mod_nonneg hM v hv0.le)]
        have hre : ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1).re = 1 / 100 := by simp; norm_num
        rw [hre]
      rw [heq]; exact hMod.2.1
    have hS := totient_mul_S_rpow_le hN2 he hk1
    calc (N.totient : ℝ) / (N : ℝ) * S X * ‖ModC B u‖
        ≤ ((2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ)) * (4 * C_W ^ 2) :=
          mul_le_mul hS hModC_bd (norm_nonneg _) (by positivity)
      _ = 4 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) := by ring
  have hk_rpow1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 200 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpp_k : 64 * C_W ^ 2 / Real.log 2 ≤ (64 * C_W ^ 2 / Real.log 2) * (k : ℝ) ^ (1 / 200 : ℝ) :=
    le_mul_of_one_le_right (by positivity) hk_rpow1
  unfold cCoeff
  have htri := norm_sub_le (actualC N k B u) ((((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) * ModC B u)
  linarith only [htri, hact_bd, hmod_bd, hCpp_k]

private lemma freezing_cCoeff_bound {N k H : ℕ} {B C_W C_sieve : ℝ}
    (hN2 : 2 ≤ N) (he : Even N) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hH1 : 1 ≤ H)
    (hB : 1 ≤ B) (hCW : 0 < C_W) (hCs : 0 < C_sieve) (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    (hH_div : (H : ℝ) ≤ (N : ℝ) / B)
    (hsieve_q : ∀ A : ℕ, (((Finset.Ico A (A + H)).filter (fun p =>
        p < k * N ∧ p.Prime ∧ (k * N - p).Prime)).card : ℝ) ≤
      C_sieve * ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (u t : ℝ) (ht : |t| ≤ 1) :
    ‖cCoeff N k B (u + t) - cCoeff N k B u‖ ≤
      (576 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 + 128 * C_W ^ 2 / Real.log 2 +
        8 * C_W ^ 2 * (2 : ℝ) ^ 205) * (k : ℝ) ^ (1 / 200 : ℝ) *
        (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) := by
  have hB0 : 0 < B := by linarith
  have hMod := Mellin.Mod_bounds hB hCW hM hW
  set X := k * N
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hHlog_le_const : ∀ m ∈ Finset.Ico 1 X,
      0 ≤ Hlog B ((m : ℝ) / (X : ℝ)) ∧ Hlog B ((m : ℝ) / (X : ℝ)) ≤ 8 * C_W ^ 2 := by
    intro m hm
    have hmI := Finset.mem_Ico.mp hm
    have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hmI.1) hXpos
    have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)
    refine ⟨setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (abs_nonneg _))
          (Pwin_nonneg hM _ _), ?_⟩
    have h := (Hlog_integrable_and_bound hB hCW hM hW hr0 hr1).2
    have hden : 1 ≤ 1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2| := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg ((m : ℝ) / (X : ℝ) - 1 / 2))]
    exact h.trans (div_le_self (by positivity) hden)
  have hact_sub : ‖actualC N k B (u + t) - actualC N k B u‖ ≤
      576 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * (Real.log (1 + B) / B) +
        (128 * C_W ^ 2 / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) := by
    unfold actualC
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N),
        (((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
            Hc B ((m : ℝ) / (X : ℝ)) (u + t) -
          ((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
            Hc B ((m : ℝ) / (X : ℝ)) u)‖ ≤
        ∑ m ∈ Finset.Ico 1 X,
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            Hlog B ((m : ℝ) / (X : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hle1 : (∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N),
          ‖(((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
              Hc B ((m : ℝ) / (X : ℝ)) (u + t) -
            ((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
              Hc B ((m : ℝ) / (X : ℝ)) u)‖) ≤
          ∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
              Hlog B ((m : ℝ) / (X : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
        rw [← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)]
        have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hmI.1) hXpos
        have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)
        have hH0 := H0_integrable_and_bound hB hCW hM hW hr0 hr1
        have hHL := Hlog_integrable_and_bound hB hCW hM hW hr0 hr1
        exact mul_le_mul_of_nonneg_left (Hc_sub_norm_le hM hr0 hr1 hH0.1 hHL.1 u t ht)
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
      exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ =>
        mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
          (hHlog_le_const m hm).1)
    have hsplit : (∑ m ∈ Finset.Ico 1 X,
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          Hlog B ((m : ℝ) / (X : ℝ))) =
        (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            Hlog B ((m : ℝ) / (X : ℝ))) +
        (∑ m ∈ (Finset.Ico 1 X).filter (fun m => ¬ (m.Prime ∧ (X - m).Prime)),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            Hlog B ((m : ℝ) / (X : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpr := sieve_Hlog_bound hN2 hk1 hkN hH1 hB hCW hCs hM hW hH_div hsieve_q
    have hnp := pp_sum_bound hN2 hk1 hkN (by positivity : 0 ≤ 8 * C_W ^ 2) hHlog_le_const
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2))
    rw [hsplit, mul_add] at hmul
    have h128 : (16 * (8 * C_W ^ 2) / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) =
        (128 * C_W ^ 2 / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) := by ring
    linarith only [hmul, hpr, hnp, h128]
  have hmod_sub : ‖(((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) * (ModC B (u + t) - ModC B u)‖ ≤
      8 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * (Real.log (1 + B) / B) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (S_nonneg X))]
    have hS := totient_mul_S_rpow_le hN2 he hk1
    have hMsub := hMod.2.2.2.2.2 u t ht
    calc (N.totient : ℝ) / (N : ℝ) * S X * ‖ModC B (u + t) - ModC B u‖
        ≤ ((2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ)) * (8 * C_W ^ 2 * Real.log (1 + B) / B) :=
          mul_le_mul hS hMsub (norm_nonneg _) (by positivity)
      _ = 8 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * (Real.log (1 + B) / B) := by ring
  have heq_sub : cCoeff N k B (u + t) - cCoeff N k B u =
      (actualC N k B (u + t) - actualC N k B u) -
        (((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) * (ModC B (u + t) - ModC B u) := by
    unfold cCoeff; ring
  rw [heq_sub]
  have htri := norm_sub_le (actualC N k B (u + t) - actualC N k B u)
    ((((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) * (ModC B (u + t) - ModC B u))
  have hk_rpow1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 200 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB_nn : 0 ≤ Real.log (1 + B) / B := div_nonneg (Real.log_nonneg (by linarith)) hB0.le
  have hpp_nn : 0 ≤ (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    positivity
  have hC1 : (128 * C_W ^ 2 / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ≤
      (128 * C_W ^ 2 / Real.log 2) * (k : ℝ) ^ (1 / 200 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) := by
    have heq : (128 * C_W ^ 2 / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) =
        (128 * C_W ^ 2 / Real.log 2) * 1 * ((Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_rpow1 (by positivity)) hpp_nn
  have hA_nn : 0 ≤ (576 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 + 8 * C_W ^ 2 * (2 : ℝ) ^ 205) *
      (k : ℝ) ^ (1 / 200 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) := by positivity
  have hB_nn : 0 ≤ (128 * C_W ^ 2 / Real.log 2) * (k : ℝ) ^ (1 / 200 : ℝ) * (Real.log (1 + B) / B) := by
    positivity
  linarith only [htri, hact_sub, hmod_sub, hC1, hA_nn, hB_nn]

private lemma actualC_central_split {N k H : ℕ} {B C_W C_sieve C : ℝ}
    (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hH1 : 1 ≤ H)
    (hB : 1 ≤ B) (hCW : 0 < C_W) (hCs : 0 < C_sieve) (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    (hH_div : (H : ℝ) ≤ (N : ℝ) / B)
    (hsieve_q : ∀ A : ℕ, (((Finset.Ico A (A + H)).filter (fun p =>
        p < k * N ∧ p.Prime ∧ (k * N - p).Prime)).card : ℝ) ≤
      C_sieve * ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ) * (H : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (hC2 : 2 ≤ C) (u : ℝ) :
    ‖actualC N k B u‖ ≤
      288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) / C +
      4 * C_W ^ 2 * (k : ℝ) * B * (((k * N).totient : ℝ) / ((k * N : ℕ) : ℝ) ^ 2) *
        (Real.log ((k * N : ℕ) : ℝ)) ^ 2 *
        (((Finset.Ico 1 (k * N)).filter (fun m => m.Prime ∧ (k * N - m).Prime ∧
          |(m : ℝ) - ((k * N : ℕ) : ℝ) / 2| ≤ C * ((k * N : ℕ) : ℝ) / B)).card : ℝ) +
      (64 * C_W ^ 2 / Real.log 2) * B * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) := by
  have hB0 : 0 < B := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set X := k * N
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hH0_le_const : ∀ m ∈ Finset.Ico 1 X,
      0 ≤ H0 B ((m : ℝ) / (X : ℝ)) ∧ H0 B ((m : ℝ) / (X : ℝ)) ≤ 4 * C_W ^ 2 * B := by
    intro m hm
    have hmI := Finset.mem_Ico.mp hm
    have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hmI.1) hXpos
    have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)
    refine ⟨setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Pwin_nonneg hM _ _), ?_⟩
    have h := (H0_integrable_and_bound hB hCW hM hW hr0 hr1).2
    have hden : 1 ≤ (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) ^ 2 := by
      have : 1 ≤ 1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2| := by
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg ((m : ℝ) / (X : ℝ) - 1 / 2))]
      nlinarith
    exact h.trans (div_le_self (by positivity) hden)
  have hact_le_Ico : ‖actualC N k B u‖ ≤
      (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        (∑ m ∈ Finset.Ico 1 X,
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            H0 B ((m : ℝ) / (X : ℝ))) := by
    unfold actualC
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun m hm => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ =>
        mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
          (hH0_le_const m hm).1)
    have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)]
    have hr0 : 0 < (m : ℝ) / (X : ℝ) := div_pos (by exact_mod_cast hmI.1) hXpos
    have hr1 : (m : ℝ) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)
    have hH0 := H0_integrable_and_bound hB hCW hM hW hr0 hr1
    exact mul_le_mul_of_nonneg_left (Hc_norm_le hM hH0.1 u)
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  let F := fun m : ℕ =>
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
      H0 B ((m : ℝ) / (X : ℝ))
  have hsplit1 : (∑ m ∈ Finset.Ico 1 X, F m) =
      (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime), F m) +
      (∑ m ∈ (Finset.Ico 1 X).filter (fun m => ¬ (m.Prime ∧ (X - m).Prime)), F m) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit2 : (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime), F m) =
      (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
          |(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B), F m) +
      (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
          ¬ (|(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)), F m) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime))
      (fun m => |(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)]
    congr 1 <;> (refine Finset.sum_congr (by ext m; simp [and_assoc]) fun _ _ => rfl)
  set Ω_tail : Set ℝ := Iic (1 / 2 - (C - 1) / B) ∪ Ici (1 / 2 + (C - 1) / B)
  have htail_sub : ∀ q : ℕ, q < X / H + 1 →
      (∃ m ∈ Finset.Ico (q * H) (q * H + H), 1 ≤ m ∧ m < X ∧
        ¬ (|(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)) →
      Ioo ((q : ℝ) * ((H : ℝ) / (X : ℝ))) (((q + 1 : ℕ) : ℝ) * ((H : ℝ) / (X : ℝ))) ⊆ Ω_tail := by
    intro q _ ⟨m, hmI, _, _, hm_gt⟩ x hx
    have hgt : C * (X : ℝ) / B < |(m : ℝ) - (X : ℝ) / 2| := lt_of_not_ge hm_gt
    have hr_gt : C / B < |(m : ℝ) / (X : ℝ) - 1 / 2| := by
      have heq : |(m : ℝ) - (X : ℝ) / 2| = (X : ℝ) * |(m : ℝ) / (X : ℝ) - 1 / 2| := by
        calc |(m : ℝ) - (X : ℝ) / 2|
            = |(X : ℝ) * ((m : ℝ) / (X : ℝ) - 1 / 2)| := by congr 1; field_simp [hXpos.ne']
          _ = |(X : ℝ)| * |(m : ℝ) / (X : ℝ) - 1 / 2| := abs_mul _ _
          _ = (X : ℝ) * |(m : ℝ) / (X : ℝ) - 1 / 2| := by rw [abs_of_pos hXpos]
      rw [heq, show C * (X : ℝ) / B = (X : ℝ) * (C / B) by ring] at hgt
      exact lt_of_mul_lt_mul_left hgt hXpos.le
    have hd_le : (H : ℝ) / (X : ℝ) ≤ 1 / B := by
      have hXge : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N (by omega : 0 < k)
      calc (H : ℝ) / (X : ℝ) ≤ ((N : ℝ) / B) / (X : ℝ) := div_le_div_of_nonneg_right hH_div hXpos.le
        _ = ((N : ℝ) / (X : ℝ)) / B := by ring
        _ ≤ 1 / B := div_le_div_of_nonneg_right ((div_le_one hXpos).mpr hXge) hB0.le
    have hrm_mem : (q : ℝ) * ((H : ℝ) / (X : ℝ)) ≤ (m : ℝ) / (X : ℝ) ∧
        (m : ℝ) / (X : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * ((H : ℝ) / (X : ℝ)) := by
      have hmI' := Finset.mem_Ico.mp hmI
      constructor
      · have h1 : ((q * H : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmI'.1
        rw [Nat.cast_mul] at h1
        calc (q : ℝ) * ((H : ℝ) / (X : ℝ)) = (q : ℝ) * (H : ℝ) / (X : ℝ) := by ring
          _ ≤ (m : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right h1 hXpos.le
      · have h2 : (m : ℝ) ≤ ((q * H + H : ℕ) : ℝ) := by exact_mod_cast hmI'.2.le
        rw [Nat.cast_add, Nat.cast_mul] at h2
        calc (m : ℝ) / (X : ℝ) ≤ ((q : ℝ) * (H : ℝ) + (H : ℝ)) / (X : ℝ) :=
              div_le_div_of_nonneg_right h2 hXpos.le
          _ = ((q + 1 : ℕ) : ℝ) * ((H : ℝ) / (X : ℝ)) := by push_cast; ring
    have hxm : |x - (m : ℝ) / (X : ℝ)| ≤ 1 / B := by
      have hlen : ((q + 1 : ℕ) : ℝ) * ((H : ℝ) / (X : ℝ)) - (q : ℝ) * ((H : ℝ) / (X : ℝ)) =
          (H : ℝ) / (X : ℝ) := by push_cast; ring
      exact (abs_le.mpr ⟨by linarith [hx.1, hrm_mem.2, hlen], by linarith [hx.2, hrm_mem.1, hlen]⟩).trans hd_le
    have hx_ge : (C - 1) / B ≤ |x - 1 / 2| := by
      have htri := abs_add_le (x - 1 / 2) ((m : ℝ) / (X : ℝ) - x)
      rw [show x - 1 / 2 + ((m : ℝ) / (X : ℝ) - x) = (m : ℝ) / (X : ℝ) - 1 / 2 by ring,
        abs_sub_comm ((m : ℝ) / (X : ℝ)) x] at htri
      have : (C - 1) / B = C / B - 1 / B := by ring
      linarith
    rcases le_or_gt (x - 1 / 2) 0 with hle | hgt'
    · rw [abs_of_nonpos hle] at hx_ge; exact Or.inl (by simp only [mem_Iic]; linarith)
    · rw [abs_of_pos hgt'] at hx_ge; exact Or.inr (by simp only [mem_Ici]; linarith)
  have htail_bd := sieve_H0_bound hN2 hk1 hkN hH1 hB hCW hCs hM hW hH_div hsieve_q
    (fun m => ¬ (|(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)) Ω_tail htail_sub
  have htail_int := integral_k0_tail_real hB0 (by linarith : 0 ≤ C - 1)
  have hinv_C : 1 / (1 + 2 * (C - 1)) ≤ 1 / C :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have htail_fin : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
      (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
          ¬ (|(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)), F m) ≤
      288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) / C := by
    calc _ ≤ 288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) *
            (∫ x in Ω_tail, B / (1 + 2 * B * |x - 1 / 2|) ^ 2) := htail_bd
      _ ≤ 288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) * (1 / C) :=
          mul_le_mul_of_nonneg_left (htail_int.trans hinv_C) (by positivity)
      _ = _ := by ring
  have hcnt_bd : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
      (∑ m ∈ (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
          |(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B), F m) ≤
      4 * C_W ^ 2 * (k : ℝ) * B * ((X.totient : ℝ) / (X : ℝ) ^ 2) * (Real.log (X : ℝ)) ^ 2 *
        (((Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
          |(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)).card : ℝ) := by
    set S_cnt := (Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
      |(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)
    have hsum_c : (∑ m ∈ S_cnt, F m) ≤ (S_cnt.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * B)) := by
      calc _ ≤ ∑ _m ∈ S_cnt, ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * B)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmI := (Finset.mem_filter.mp hm).1
            have hmI' := Finset.mem_Ico.mp hmI
            exact mul_le_mul (vonMangoldt_mul_le_sq_log hmI'.1 hmI'.2) (hH0_le_const m hmI).2
              (hH0_le_const m hmI).1 (sq_nonneg _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have htot_le : (N.totient : ℝ) ≤ (X.totient : ℝ) := by
      have hdvd : N.totient ∣ X.totient := Nat.totient_dvd_of_dvd (dvd_mul_left N k)
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (by have := Nat.mul_le_mul hk1 hN2; omega)) hdvd
    have hpref_cnt : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) ≤
        (k : ℝ) * ((X.totient : ℝ) / (X : ℝ) ^ 2) := by
      have hXeq : (X : ℝ) = (k : ℝ) * (N : ℝ) := by unfold X; push_cast; rfl
      rw [hXeq]
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [show (k : ℝ) * ((X.totient : ℝ) / ((k : ℝ) * (N : ℝ)) ^ 2) =
          (X.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) by field_simp [hkpos.ne', hNpos.ne']]
      exact div_le_div_of_nonneg_right htot_le (by positivity)
    calc (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) * (∑ m ∈ S_cnt, F m)
        ≤ ((k : ℝ) * ((X.totient : ℝ) / (X : ℝ) ^ 2)) *
            ((S_cnt.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * B))) :=
          mul_le_mul hpref_cnt hsum_c
            (Finset.sum_nonneg fun m hm =>
              mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
                (hH0_le_const m (Finset.mem_filter.mp hm).1).1) (by positivity)
      _ = 4 * C_W ^ 2 * (k : ℝ) * B * ((X.totient : ℝ) / (X : ℝ) ^ 2) * (Real.log (X : ℝ)) ^ 2 *
            (S_cnt.card : ℝ) := by ring
  have hnp_bd := pp_sum_bound hN2 hk1 hkN (by positivity : 0 ≤ 4 * C_W ^ 2 * B) hH0_le_const
  have hnp_eq : (16 * (4 * C_W ^ 2 * B) / Real.log 2) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) =
      (64 * C_W ^ 2 / Real.log 2) * B * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) := by ring
  rw [hsplit1, hsplit2, mul_add, mul_add] at hact_le_Ico
  linarith only [hact_le_Ico, htail_fin, hcnt_bd, hnp_bd, hnp_eq]

/-!
### Master arithmetic bounds theorem
-/

lemma arithmetic_master_bounds :
    ∃ (C_unif C_frz C_tail C_cnt C_pp C_hi : ℝ) (N_arith : ℕ),
      0 < C_unif ∧ 0 < C_frz ∧ 0 < C_tail ∧ 0 < C_cnt ∧ 0 < C_pp ∧ 0 < C_hi ∧
      16 ≤ N_arith ∧
      ∀ N : ℕ, N_arith ≤ N → Even N →
        let B := Real.log (Real.log (N : ℝ))
        2 ≤ B ∧
        Continuous (f N B) ∧
        (∀ θ : ℝ, Integrable (fun u : ℝ => max 0 (Real.log ((1 + u ^ 2) * ‖f N B u‖ / B ^ θ)))) ∧
        (∀ u : ℝ,
          let z : ℂ := ((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
          2 * (Real.pi : ℂ) * f N B u =
            (1 - (2 : ℂ) ^ (-z)) * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-z) * cCoeff N (k + 1) B u) ∧
        (∀ u : ℝ, Summable (fun k : ℕ =>
          ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖)) ∧
        (∀ u : ℝ, (∑' k : ℕ, if N ≤ k then
            ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) ≤
          C_hi * B * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ))) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ u : ℝ,
          ‖cCoeff N k B u‖ ≤ C_unif * (k : ℝ) ^ (1 / 200 : ℝ)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ u t : ℝ, |t| ≤ 1 →
          ‖cCoeff N k B (u + t) - cCoeff N k B u‖ ≤
            C_frz * (k : ℝ) ^ (1 / 200 : ℝ) *
              (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ))) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ C : ℝ, 2 ≤ C → ∀ u : ℝ,
          ‖actualC N k B u‖ ≤
            C_tail * (k : ℝ) ^ (1 / 200 : ℝ) / C +
            C_cnt * (k : ℝ) * B * (((k * N).totient : ℝ) / ((k * N : ℕ) : ℝ) ^ 2) *
              (Real.log ((k * N : ℕ) : ℝ)) ^ 2 *
              (((Finset.Ico 1 (k * N)).filter (fun m => m.Prime ∧ (k * N - m).Prime ∧
                |(m : ℝ) - ((k * N : ℕ) : ℝ) / 2| ≤ C * ((k * N : ℕ) : ℝ) / B)).card : ℝ) +
            C_pp * B * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) := by
  obtain ⟨B₁, C_W, hB₁, hCW, hW_all⟩ := W_pointwise_bound
  obtain ⟨C_sieve, hCs_pos, N_sieve, _, hsieve⟩ :=
    Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve
  obtain ⟨N_blk, hNblk_16, hblk⟩ := exists_N_block B₁
  have htend_pp : Tendsto (fun N : ℕ =>
      Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    have hlog_bd : ∀ N : ℕ, 16 ≤ N →
        0 ≤ Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ∧
        Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ≤
          (10 : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog1 : 1 ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (N : ℝ))
        simpa [Real.log_exp] using this
      have hB_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlog1
      have hB_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlog_rpow : Real.log (N : ℝ) ≤ 10 * (N : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 10 : ℝ))
        rw [Real.log_rpow hNpos] at h; linarith
      refine ⟨by positivity, ?_⟩
      rw [Real.sqrt_eq_rpow]
      have hpow4 : Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 ≤
          (10 * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 4 := by
        have h1 : Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 4 := by
          have : (Real.log (N : ℝ)) ^ 4 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hB_le (by positivity)
        exact h1.trans (pow_le_pow_left₀ (by linarith) hlog_rpow 4)
      calc Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 / 2 : ℝ)
          ≤ (10 * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hpow4 (by positivity)
        _ = (10 : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 10 : ℝ)) 4, ← Real.rpow_mul hNpos.le,
              mul_div_assoc, ← Real.rpow_sub hNpos]
            norm_num
    have htend0 : Tendsto (fun N : ℕ => (10 : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
      simpa using h.const_mul ((10 : ℝ) ^ 4)
    refine squeeze_zero' (eventually_atTop.mpr ⟨16, fun N hN => (hlog_bd N hN).1⟩)
      (eventually_atTop.mpr ⟨16, fun N hN => (hlog_bd N hN).2⟩) htend0
  obtain ⟨N_pp, hNpp⟩ := eventually_atTop.mp (htend_pp.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))
  set Z401 : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ))
  have hZ401_pos : 0 < Z401 := by
    have hsum := summable_nat_add_one_rpow (401 / 400) (by norm_num)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ)))
      (hsum.le_tsum 0 fun k _ => by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 + 64 * C_W ^ 2 / Real.log 2 + 4 * C_W ^ 2 * (2 : ℝ) ^ 205,
    576 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205 + 128 * C_W ^ 2 / Real.log 2 + 8 * C_W ^ 2 * (2 : ℝ) ^ 205,
    288 * C_W ^ 2 * C_sieve * (2 : ℝ) ^ 205,
    4 * C_W ^ 2,
    64 * C_W ^ 2 / Real.log 2,
    4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * Z401,
    max N_blk (max N_sieve N_pp),
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    hNblk_16.trans (le_max_left _ _), ?_⟩
  intro N hN he B
  have hN_blk : N_blk ≤ N := (le_max_left _ _).trans hN
  have hN_sieve : N_sieve ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_pp : N_pp ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN16 : 16 ≤ N := hNblk_16.trans hN_blk
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hB_ge, hH1, hH_rpow, hHN, hH_div⟩ := hblk N hN_blk
  have hB1 : B₁ ≤ B := (le_max_left B₁ 2).trans hB_ge
  have hB2 : 2 ≤ B := (le_max_right B₁ 2).trans hB_ge
  have hB_ge1 : 1 ≤ B := by linarith
  obtain ⟨hM, hW⟩ := hW_all B hB1
  have hdir := f_dirichlet_and_budget hN16 he hB_ge1 hCW hM hW
  have hpp_le1 : B * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ≤ 1 := hNpp N hN_pp
  refine ⟨hB2, hdir.1, hdir.2.1, hdir.2.2.1, hdir.2.2.2.1, hdir.2.2.2.2, ?_, ?_, ?_⟩
  · intro k hk1 hkN u
    exact uniform_cCoeff_bound hN2 he hk1 hkN hH1 hB_ge1 hCW hCs_pos hM hW hH_div hpp_le1
      (fun A => hsieve N k A _ hN_sieve he hk1 hkN hH_rpow hHN) u
  · intro k hk1 hkN u t ht
    exact freezing_cCoeff_bound hN2 he hk1 hkN hH1 hB_ge1 hCW hCs_pos hM hW hH_div
      (fun A => hsieve N k A _ hN_sieve he hk1 hkN hH_rpow hHN) u t ht
  · intro k hk1 hkN C hC2 u
    exact actualC_central_split hN2 hk1 hkN hH1 hB_ge1 hCW hCs_pos hM hW hH_div
      (fun A => hsieve N k A _ hN_sieve he hk1 hkN hH_rpow hHN) hC2 u

end FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic
end
