import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesFrequencyDensity
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesFrequencyConvergence
-- Ported from AnalyticNumberTheory.DirichletSeries.FrequencyVerticalBounds in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex Filter
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ} {r : ℝ}

private lemma norm_term_le_shift {s : ℂ} (hs : r ≤ s.re) {m n : ℕ} (hn : n ≤ m) :
    ‖a m * Complex.exp (-s * F m)‖ ≤
      Real.exp (-(s.re-r)*F n) * (‖a m‖ * Real.exp (-r * F m)) := by
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [show -s.re * F m = -(s.re-r)*F m + -r*F m by ring, Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (F.strictMono.monotone hn) (neg_nonpos.mpr (sub_nonneg.mpr hs))))
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

theorem AbsConvergesAt.norm_sum_sub_partialSum_le (h : F.AbsConvergesAt a (r : ℂ))
    {s : ℂ} (hs : r ≤ s.re) (n : ℕ) :
    ‖F.sum a s - F.partialSum a s n‖ ≤ Real.exp (-(s.re-r)*F n) *
      ∑' k, ‖a (k+n)‖ * Real.exp (-r*F (k+n)) := by
  let c (k : ℕ) := a k * Complex.exp (-s * F k)
  let b (k : ℕ) := ‖a k‖ * Real.exp (-r * F k)
  let D := Real.exp (-(s.re-r)*F n)
  have hsc : F.AbsConvergesAt a s := h.of_re_le (w := s) hs
  have ht : Summable c := hsc
  have hb : Summable b := by
    simpa only [b, Complex.ofReal_re] using (F.absConvergesAt_iff (a := a) (s := (r : ℂ))).mp h
  have htail : Summable (fun k => ‖c (k+n)‖) :=
    (summable_nat_add_iff (f := fun k => ‖c k‖) n).mpr ht.norm
  have hmajor : Summable (fun k => D * b (k+n)) :=
    ((summable_nat_add_iff (f := b) n).mpr hb).mul_left D
  have hsplit : F.sum a s - F.partialSum a s n = ∑' k, c (k+n) := by
    rw [hsc.sum_eq_tsum]
    exact sub_eq_of_eq_add' (ht.sum_add_tsum_nat_add n).symm
  rw [hsplit]
  calc
    ‖∑' k, c (k+n)‖ ≤ ∑' k, ‖c (k+n)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' k, D * b (k+n) := htail.tsum_le_tsum
      (fun k => norm_term_le_shift (F := F) (a := a) (s := s) (m := k+n) (n := n)
        hs (Nat.le_add_left n k)) hmajor
    _ = _ := by rw [tsum_mul_left]

theorem AbsConvergesAt.norm_sum_le_right_halfPlane (h : F.AbsConvergesAt a (r : ℂ)) {s : ℂ}
    (hs : r ≤ s.re) : ‖F.sum a s‖ ≤ ∑' k, ‖a k‖ * Real.exp (-r*F k) := by
  have H := h.norm_sum_sub_partialSum_le hs 0
  simp only [partialSum, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.add_zero] at H
  apply H.trans
  apply mul_le_of_le_one_left (tsum_nonneg fun _ => by positivity)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hs)) (F.nonneg 0))

theorem AbsConvergesAt.tendsto_scaled_remainder_re_atTop (h : F.AbsConvergesAt a (r : ℂ)) (n : ℕ) :
    Tendsto (fun s : ℂ => Complex.exp (s * F n) * (F.sum a s - F.partialSum a s n))
      (comap Complex.re atTop) (𝓝 (a n)) := by
  let M := ∑' k, ‖a (k+(n+1))‖ * Real.exp (-r * F (k+(n+1)))
  have hre : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  have hgap := sub_neg.mpr (F.strictMono (Nat.lt_succ_self n))
  have hlim := (Real.tendsto_exp_atBot.comp (hre.const_mul_atTop_of_neg hgap)).const_mul
    (M * Real.exp (r * F (n+1)))
  have htail : Tendsto (fun s : ℂ => Complex.exp (s * F n) * (F.sum a s - F.partialSum a s (n+1)))
      (comap Complex.re atTop) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hlim)
    filter_upwards [hre.eventually_ge_atTop r] with s hs
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      _ ≤ Real.exp (s.re*F n) * (Real.exp (-(s.re-r)*F (n+1)) * M) :=
        mul_le_mul_of_nonneg_left (h.norm_sum_sub_partialSum_le hs (n+1)) (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, mul_comm _ M, mul_assoc M, ← Real.exp_add]
        congr 2
        ring
  have H := htail.add_const (a n)
  rw [zero_add] at H
  apply H.congr
  intro s
  rw [F.partialSum_succ]
  have he : Complex.exp (s * F n) * Complex.exp (-s * F n) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  linear_combination (-(a n)) * he

theorem AbsConvergesAt.exists_halfPlane_lower_bound (h : F.AbsConvergesAt a (r : ℂ))
    {n : ℕ} (hn : a n ≠ 0) (hprev : ∀ k < n, a k = 0) :
    ∃ B : ℝ, ∀ s : ℂ, B ≤ s.re →
      ‖a n‖ / 2 * Real.exp (-s.re * F n) ≤ ‖F.sum a s‖ := by
  have hp (s : ℂ) : F.partialSum a s n = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hprev k (Finset.mem_range.mp hk), zero_mul]
  have H := (h.tendsto_scaled_remainder_re_atTop n).norm
  simp only [hp, sub_zero, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at H
  have hpos := norm_pos_iff.mpr hn
  have he := H.eventually_const_lt (by linarith : ‖a n‖/2 < ‖a n‖)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_comap.mp he)
  refine ⟨B, fun s hs => ?_⟩
  have hh := (hB s.re hs s rfl).le
  have hx := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-s.re*F n)).le
  rwa [mul_right_comm (Real.exp _) _ _, ← Real.exp_add,
    show s.re*F n + -s.re*F n = 0 by ring, Real.exp_zero, one_mul] at hx

theorem AbsConvergesAt.exists_zeroFree_halfPlane (h : F.AbsConvergesAt a (r : ℂ)) (ha : ∃ n, a n ≠ 0) :
    ∃ B : ℝ, ∀ s : ℂ, B ≤ s.re → F.sum a s ≠ 0 := by
  classical
  let n := Nat.find ha
  have hn : a n ≠ 0 := Nat.find_spec ha
  obtain ⟨B, hB⟩ := h.exists_halfPlane_lower_bound hn (fun k hk => not_not.mp (Nat.find_min ha hk))
  refine ⟨B, fun s hs => ?_⟩
  exact norm_pos_iff.mp ((mul_pos (half_pos (norm_pos_iff.mpr hn)) (Real.exp_pos _)).trans_le (hB s hs))

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

end

end

section


noncomputable section

open Complex Filter
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) (a : ℕ → ℂ)

theorem norm_partialSum_le_of_re_ge {β : ℝ} {s : ℂ} (hs : β ≤ s.re) (N : ℕ) :
    ‖F.partialSum a s N‖ ≤ ∑ n ∈ Finset.range N, ‖a n‖ * Real.exp (-β * F n) := by
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro n _
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hs) (F.nonneg n))) (norm_nonneg _)

variable {F a}

theorem ConvergesAt.uniform_vertical_remainder {r β : ℝ} (h : F.ConvergesAt a (r : ℂ)) (hr : r < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (s : ℂ), β ≤ s.re →
      ‖F.sum a s - F.partialSum a s (n+1)‖ ≤
        K * (1 + |s.im|) * Real.exp (-(β-r) * F n) := by
  obtain ⟨C, hC, hb⟩ := h.exists_bound
  let δ := β-r
  have hδ : 0 < δ := sub_pos.mpr hr
  refine ⟨C*(2+δ⁻¹), by positivity, ?_⟩
  intro n s hs
  let z := s - (r : ℂ)
  have hd : δ ≤ z.re := by simpa [δ, z] using sub_le_sub_right hs r
  have hd0 := hδ.trans_le hd
  have hz : (r : ℂ) + z = s := add_sub_cancel _ _
  have H := F.norm_partialSum_sub_sum_le a (s₀ := (r : ℂ)) (z := z) (α := 0)
    (fun u _ => by simpa using hb u) hd0 n
  rw [hz, sub_zero] at H
  have hnorm : ‖z‖ ≤ z.re + |s.im| := by
    simpa [z, abs_of_pos (sub_pos.mpr (hr.trans_le hs))] using Complex.norm_le_abs_re_add_abs_im z
  have hratio : ‖z‖ / z.re ≤ 1 + |s.im| / δ := by
    calc
      _ ≤ (z.re + |s.im|) / z.re := div_le_div_of_nonneg_right hnorm hd0.le
      _ = 1 + |s.im| / z.re := by rw [add_div, div_self hd0.ne']
      _ ≤ _ := by gcongr
  have hlin : 1 + ‖z‖ / z.re ≤ (2+δ⁻¹) * (1+|s.im|) := by
    simp only [div_eq_mul_inv] at hratio ⊢
    nlinarith only [hratio, inv_nonneg.mpr hδ.le, abs_nonneg s.im]
  rw [norm_sub_rev]
  apply H.trans
  calc
    _ ≤ C * ((2+δ⁻¹) * (1+|s.im|)) * Real.exp (-δ * F n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlin hC)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (F.nonneg n)))
        (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem norm_sum_le_linear_halfPlane {β : ℝ} (hβ : F.abscissa a < (β : EReal)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, β ≤ s.re → ‖F.sum a s‖ ≤ C * (1 + |s.im|) := by
  obtain ⟨r, hr, hrβ⟩ := exists_real_of_abscissa_lt hβ
  obtain ⟨K, hK, hrem⟩ := hr.uniform_vertical_remainder hrβ
  let B := ∑ n ∈ Finset.range 1, ‖a n‖ * Real.exp (-β * F n)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨K+B, add_nonneg hK hB, fun s hs => ?_⟩
  have hd : Real.exp (-(β-r)*F 0) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hrβ.le)) (F.nonneg 0))
  calc
    ‖F.sum a s‖ ≤ ‖F.sum a s - F.partialSum a s 1‖ + ‖F.partialSum a s 1‖ := norm_le_norm_sub_add _ _
    _ ≤ K*(1+|s.im|)*Real.exp (-(β-r)*F 0) + B := add_le_add (hrem 0 s hs) (F.norm_partialSum_le_of_re_ge a hs 1)
    _ ≤ K*(1+|s.im|)*1 + B := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg hB (abs_nonneg s.im)]

theorem uniform_sublinear_vertical_growth {β : ℝ} (hβ : F.abscissa a < (β : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ s : ℂ, β ≤ s.re → T ≤ |s.im| → ‖F.sum a s‖ ≤ ε * |s.im| := by
  obtain ⟨r, hr, hrβ⟩ := exists_real_of_abscissa_lt hβ
  obtain ⟨K, _, hrem⟩ := hr.uniform_vertical_remainder hrβ
  have hlim : Tendsto (fun n => K * Real.exp (-(β-r)*F n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (F.tendsto_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hrβ)))).const_mul K
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (by linarith : 0 < ε/4)).exists
  let B := ∑ j ∈ Finset.range (n+1), ‖a j‖ * Real.exp (-β * F j)
  refine ⟨max 1 (2*B/ε), zero_le_one.trans (le_max_left _ _), fun s hs ht => ?_⟩
  have h1 : 1 ≤ |s.im| := (le_max_left _ _).trans ht
  have hB := (div_le_iff₀ hε).mp ((le_max_right _ _).trans ht)
  have hR := hrem n s hs
  have he := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ 1+|s.im|)
  calc
    ‖F.sum a s‖ ≤ ‖F.sum a s - F.partialSum a s (n+1)‖ + ‖F.partialSum a s (n+1)‖ := norm_le_norm_sub_add _ _
    _ ≤ K*(1+|s.im|)*Real.exp (-(β-r)*F n) + B := add_le_add hR (F.norm_partialSum_le_of_re_ge a hs (n+1))
    _ ≤ _ := by nlinarith only [he, hB, mul_nonneg hε.le (sub_nonneg.mpr h1)]

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

end

end
