import Mathlib
import Conjectures.Erdos.EpsMrtL2ShortVariance
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

-- Following the argument of lXiaoSel1. See the public source modules above.

namespace SmoothPrincipalAux

noncomputable def sm (X : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0

theorem sm_mul (X : ℝ) (n m : ℕ) : sm X (n * m) = sm X n * sm X m := by
  have h : n * m ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) ↔
      n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) ∧
      m ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) :=
    ⟨fun h => ⟨Nat.mem_smoothNumbers_of_dvd h (dvd_mul_right n m),
      Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left m n)⟩,
      fun h => Nat.mul_mem_smoothNumbers h.1 h.2⟩
  by_cases hn : n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) <;>
    by_cases hm : m ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) <;>
    simp [sm, h, hn, hm]

theorem sm_one (X : ℝ) : sm X 1 = 1 := by
  exact if_pos (Nat.mem_smoothNumbers.mpr (by simp))

theorem sm_small (X : ℝ) (p : ℕ) (hp : 0 < p) (h : (p : ℝ) ≤ Real.sqrt X) : sm X p = 1 :=
  if_pos (Nat.mem_smoothNumbers_of_lt hp (Nat.lt_succ_of_le (Nat.le_floor h)))

theorem sm_cases (X : ℝ) (n : ℕ) : sm X n = 0 ∨ sm X n = 1 := by
  unfold sm
  split <;> simp

theorem center_size : |1 - Real.log 2| ≤ 1 := by
  have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have k := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [abs_le]
  constructor <;> linarith

end SmoothPrincipalAux

namespace SmoothPrincipalAux

open Filter

private theorem rateInv {h : ℝ} (hh : 0 < h) :
    h ^ (-4/5 : ℝ) = 1 / h ^ (4/5 : ℝ) := by
  rw [show (-4/5 : ℝ) = -(4/5 : ℝ) by norm_num, Real.rpow_neg hh.le, one_div]

private theorem rateLog {h : ℝ} (hh : 0 < h) :
    Real.log h / h ≤ 5 * h ^ (-4/5 : ℝ) := by
  apply (div_le_iff₀ hh).mpr
  rw [mul_assoc, ← Real.rpow_add_one hh.ne', show (-4/5 : ℝ) + 1 = 1/5 by norm_num]
  calc
    Real.log h ≤ h ^ (1/5 : ℝ) / (1/5 : ℝ) :=
      Real.log_le_rpow_div hh.le (by norm_num)
    _ = 5 * h ^ (1/5 : ℝ) := by ring

private theorem rateCompare {h L z : ℝ} (hh : 1 ≤ h) (hL : 8 ≤ L)
    (hz : L / 2 ≤ z) (hs : h ≤ L ^ (1/1000 : ℝ)) :
    1 / z ^ (1/100 : ℝ) ≤ h ^ (-4/5 : ℝ) ∧
    1 / L ^ (1/100 : ℝ) ≤ h ^ (-4/5 : ℝ) := by
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hz1 : 1 ≤ z := by linarith only [hL, hz]
  have hz0 : 0 ≤ z := zero_le_one.trans hz1
  have hLz : L ≤ z ^ 2 := by
    have hz2 : 2 ≤ z := by linarith only [hL, hz]
    linarith only [hz, mul_le_mul_of_nonneg_right hz2 hz0]
  have hp : h ^ (4/5 : ℝ) ≤ L ^ (1/1000 : ℝ) :=
    (Real.rpow_le_self_of_one_le hh (by norm_num : (4/5 : ℝ) ≤ 1)).trans hs
  have hp0 := Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) (4/5 : ℝ)
  rw [rateInv (zero_lt_one.trans_le hh)]
  constructor
  · apply one_div_le_one_div_of_le hp0
    calc
      h ^ (4/5 : ℝ) ≤ L ^ (1/1000 : ℝ) := hp
      _ ≤ (z ^ 2) ^ (1/1000 : ℝ) :=
        Real.rpow_le_rpow (zero_le_one.trans hL1) hLz (by norm_num)
      _ = z ^ (((2 : ℕ) : ℝ) * (1/1000 : ℝ)) :=
        (Real.rpow_natCast_mul hz0 2 (1/1000 : ℝ)).symm
      _ ≤ z ^ (1/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
  · apply one_div_le_one_div_of_le hp0
    exact hp.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))

private theorem rateWindow {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z)
    (hh : 1 ≤ Real.log H) (hs : 2 * Real.log H ≤ Real.log Z) :
    H ≤ Z ∧ H / Z ≤ (Real.log H) ^ (-4/5 : ℝ) := by
  have hh0 := zero_lt_one.trans_le hh
  have hsq : H ^ 2 ≤ Z := by
    apply (Real.log_le_log_iff (pow_pos hH 2) hZ).mp
    rw [Real.log_pow, Nat.cast_two]
    exact hs
  constructor
  · exact (Real.log_le_log_iff hH hZ).mp (by linarith only [hh, hs])
  · rw [rateInv hh0]
    apply (div_le_div_iff₀ hZ (Real.rpow_pos_of_pos hh0 (4/5 : ℝ))).mpr
    have hpow : (Real.log H) ^ (4/5 : ℝ) ≤ H :=
      (Real.rpow_le_self_of_one_le hh (by norm_num : (4/5 : ℝ) ≤ 1)).trans
        (Real.log_le_self hH.le)
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left hpow hH.le).trans (by simpa only [sq] using hsq)

set_option maxHeartbeats 500000 in
private theorem rateBand {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) (hL : 8 ≤ Real.log X)
    (hs : 4 ≤ (Real.log X) ^ (2/3 : ℝ))
    (hb : |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ)) :
    2 * (Real.log X) ^ (1/1000 : ℝ) ≤ Real.log Z ∧
    Real.sqrt X ≤ Z ∧ 3 * Z ≤ X ^ 2 ∧
    (Real.log X)/2 ≤ Real.log Z ∧ Real.log Z ≤ 2 * Real.log X := by
  have hL1 : 1 ≤ Real.log X := by linarith only [hL]
  have hL0 := zero_lt_one.trans_le hL1
  have ht : 4 * (Real.log X) ^ (1/3 : ℝ) ≤ Real.log X := by
    calc
      _ ≤ (Real.log X) ^ (2/3 : ℝ) * (Real.log X) ^ (1/3 : ℝ) :=
        mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hL0.le _)
      _ = Real.log X := by
        rw [← Real.rpow_add hL0, show (2/3 : ℝ) + 1/3 = 1 by norm_num, Real.rpow_one]
  rw [Real.log_div hZ.ne' hX.ne'] at hb
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  have hz : Real.log X / 2 ≤ Real.log Z := by linarith only [hlo, hL, ht]
  refine ⟨?_, ?_, ?_, hz, ?_⟩
  · have hp : (Real.log X) ^ (1/1000 : ℝ) ≤ (Real.log X) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith only [hp, ht, hz]
  · apply (Real.log_le_log_iff (Real.sqrt_pos.mpr hX) hZ).mp
    rwa [Real.log_sqrt hX.le]
  · apply (Real.log_le_log_iff (mul_pos (by norm_num : (0 : ℝ) < 3) hZ) (pow_pos hX 2)).mp
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hZ.ne', Real.log_pow, Nat.cast_two]
    linarith only [hhi, hL, ht, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  · linarith only [hhi, hL, ht]

theorem rates : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    H ≤ Z ∧ 0 < Real.log H ∧
    (Real.log (Real.log H) / Real.log H + 1 / (Real.log Z) ^ (1/100 : ℝ)) ≤
      C * (Real.log H) ^ (-4/5 : ℝ) ∧
    H / Z ≤ (Real.log H) ^ (-4/5 : ℝ) ∧
    1 / (Real.log X) ^ (1/100 : ℝ) ≤ (Real.log H) ^ (-4/5 : ℝ) ∧
    Real.sqrt X ≤ Z ∧ 3 * Z ≤ X ^ 2 ∧
    (Real.log X)/2 ≤ Real.log Z ∧ Real.log Z ≤ 2 * Real.log X := by
  refine ⟨6, by norm_num, ?_⟩
  have ht : Tendsto (fun X : ℝ => (Real.log X) ^ (2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8),
    ht.eventually (eventually_ge_atTop 4)] with X hX hL hs
  intro Z H hZ hb hH hu
  have hH0 : 0 < H := by linarith only [hH]
  have hh : 1 ≤ Real.log H :=
    (Real.le_log_iff_exp_le hH0).mpr (Real.exp_one_lt_three.le.trans (by linarith only [hH]))
  have hh0 := zero_lt_one.trans_le hh
  obtain ⟨hsmall, hroot, hbig, hzlo, hzhi⟩ := rateBand hX hZ hL hs hb
  obtain ⟨hHZ, herr⟩ := rateWindow hH0 hZ hh (by linarith only [hu, hsmall])
  obtain ⟨hZrate, hXrate⟩ := rateCompare hh hL hzlo hu
  refine ⟨hHZ, hh0, ?_, herr, hXrate, hroot, hbig, hzlo, hzhi⟩
  linarith only [rateLog hh0, hZrate]

end SmoothPrincipalAux

namespace SmoothPrincipalAux

set_option maxHeartbeats 1200000 in
theorem closed_of_prefix (f : ℕ → ℂ) (Z η : ℝ) (hZ : 100 ≤ Z) (hη : 0 ≤ η)
    (hb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (hp : ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
      ‖∑ n ∈ Finset.Icc 1 ⌊W⌋₊, f n‖ ≤ W * η) :
    ‖((1 / Z : ℝ) : ℂ) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, f n‖ ≤
      3 * η + 1 / Z := by
  have hZpos : 0 < Z := by linarith
  have hZ2 : Z ≤ 2 * Z := by linarith
  let A := Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊
  let B := Finset.Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊
  have hB : ‖∑ n ∈ B, f n‖ ≤ 3 * Z * η := by
    have hI : ∀ N : ℕ, Finset.Ioc 0 N = Finset.Icc 1 N :=
      fun N => (Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) N).symm
    have hsum := Finset.sum_Ioc_consecutive f (Nat.zero_le _) (Nat.floor_mono hZ2)
    simp only [hI] at hsum
    have heq : (∑ n ∈ B, f n) =
        (∑ n ∈ Finset.Icc 1 ⌊2 * Z⌋₊, f n) - ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, f n := by
      rw [← hsum, add_sub_cancel_left]
    rw [heq]
    refine (norm_sub_le _ _).trans ((add_le_add (hp _ hZ2 le_rfl) (hp _ le_rfl hZ2)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hη
  -- The missing lower endpoint contributes only when Z is an integer.
  have hBA : B ⊆ A := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr
      ⟨max_le (Nat.zero_lt_of_lt hn₁) ((Nat.ceil_le_floor_add_one Z).trans hn₁), hn₂⟩
  have hd : A \ B ⊆ ({⌊Z⌋₊} : Finset ℕ) := by
    intro n hn
    obtain ⟨hnA, hnB⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hnA
    have hle : n ≤ ⌊Z⌋₊ := le_of_not_gt fun hlt => hnB (Finset.mem_Ioc.mpr ⟨hlt, hn₂⟩)
    exact Finset.mem_singleton.mpr
      (le_antisymm hle ((Nat.floor_le_ceil Z).trans ((le_max_right _ _).trans hn₁)))
  have herr : ‖∑ n ∈ A \ B, f n‖ ≤ 1 := by
    refine (norm_sum_le _ f).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hd (fun n _ _ => norm_nonneg (f n))).trans ?_
    rw [Finset.sum_singleton]
    exact hb _ (Nat.floor_pos.mpr (by linarith : 1 ≤ Z))
  have hall : ‖∑ n ∈ A, f n‖ ≤ 1 + 3 * Z * η := by
    rw [← Finset.sum_sdiff hBA]
    exact (norm_add_le _ _).trans (add_le_add herr hB)
  have hinv : 0 ≤ 1 / Z := by positivity
  rw [norm_mul, Complex.norm_of_nonneg hinv]
  refine (mul_le_mul_of_nonneg_left hall hinv).trans ?_
  exact le_of_eq (by field_simp <;> ring)

open MeasureTheory

set_option maxHeartbeats 1600000 in
theorem win_norm_integrable (a : ℕ → ℝ) (H : ℝ) {l u : ℝ} (hl : l ≤ u) :
    IntervalIntegrable (fun t => ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, a n)
      MeasureTheory.volume l u := by
  have hid : Measurable (fun t : ℝ => t) := measurable_id
  have hm : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, a n) := by
    have hs : Measurable (fun p : ℕ × ℕ => ∑ n ∈ Finset.Ioc p.1 p.2, a n) := measurable_of_countable _
    have hpair : Measurable (fun t : ℝ => (⌊t⌋₊, ⌊t + H⌋₊)) :=
      hid.nat_floor.prodMk (hid.add_const H).nat_floor
    have hcomp := hs.comp hpair
    exact hcomp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable
    (∑ n ∈ Finset.Iic ⌊u + H⌋₊, ‖a n‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hs : Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊ ⊆ Finset.Iic ⌊u + H⌋₊ := by
    intro n hn
    exact Finset.mem_Iic.mpr ((Finset.mem_Ioc.mp hn).2.trans
      (Nat.floor_mono (add_le_add ht.2 le_rfl)))
  exact (norm_sum_le _ a).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => norm_nonneg (a n)))

end SmoothPrincipalAux

namespace SmoothPrincipalAux

open MeasureTheory MrtShortVariance

set_option maxHeartbeats 1600000 in
theorem shortWin_integrable (a : ℕ → ℂ) (H : ℝ) {l u : ℝ} (hlu : l ≤ u) :
    IntervalIntegrable (fun t => ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, a n‖) volume l u := by
  have hid : Measurable (fun t : ℝ => t) := measurable_id
  have hm : Measurable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, a n‖) := by
    have hs : Measurable (fun p : ℕ × ℕ => ‖∑ n ∈ Finset.Ioc p.1 p.2, a n‖) := measurable_of_countable _
    have hpair : Measurable (fun t : ℝ => (⌊t⌋₊, ⌊t + H⌋₊)) :=
      hid.nat_floor.prodMk (hid.add_const H).nat_floor
    have hcomp := hs.comp hpair
    exact hcomp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlu]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable
    (∑ n ∈ Finset.Iic ⌊u + H⌋₊, ‖a n‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hs : Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊ ⊆ Finset.Iic ⌊u + H⌋₊ := by
    intro n hn
    exact Finset.mem_Iic.mpr ((Finset.mem_Ioc.mp hn).2.trans
      (Nat.floor_mono (add_le_add ht.2 le_rfl)))
  rw [norm_norm]
  exact (norm_sum_le _ a).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => norm_nonneg (a n)))

theorem excess_integrable (a : ℕ → ℂ) (H c : ℝ) {l u : ℝ} (hlu : l ≤ u) :
    IntervalIntegrable (fun t => max (‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, a n‖ - c) 0)
      volume l u := by
  have hi := (shortWin_integrable a H hlu).sub (intervalIntegrable_const (c := c))
  have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume l u := intervalIntegrable_const
  exact ⟨Integrable.sup hi.1 hz.1, Integrable.sup hi.2 hz.2⟩

private theorem excess_le_residual (f : ℕ → ℂ) (t x : ℝ) (c : ℂ) {H : ℝ} (hH : 0 < H) :
    max (‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ - H * ‖c‖) 0 ≤
      H * ‖MrtShortVariance.residual f t c H x‖ := by
  have he : H * ‖shortMean f x H‖ = ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ := by
    rw [shortMean, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hH), ← mul_assoc, mul_one_div_cancel hH.ne', one_mul]
  have hp : ‖phaseMean t x H * c‖ ≤ ‖c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg c) (norm_phaseMean_le t x hH)
  refine max_le ?_ (mul_nonneg hH.le (norm_nonneg _))
  rw [← he, ← mul_sub, MrtShortVariance.residual]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub le_rfl hp).trans (norm_sub_norm_le _ _)) hH.le

private theorem integrate_residual_bound (F R : ℝ → ℝ) {Z H B E : ℝ}
    (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hE : 0 < E)
    (hF : IntervalIntegrable F volume Z (2 * Z))
    (hR : IntervalIntegrable (fun x => R x ^ 2) volume Z (2 * Z))
    (hpoint : ∀ x, F x ≤ H * R x)
    (hvar : (∫ x in Z..2 * Z, R x ^ 2) ≤ B * Z * E ^ 2) :
    (∫ x in Z..2 * Z, F x) ≤ (B + 1) * Z * H * E := by
  have hc : IntervalIntegrable (fun _ : ℝ => E ^ 2) volume Z (2 * Z) :=
    intervalIntegrable_const
  have hy (x : ℝ) : E * F x ≤ H * (R x ^ 2 + E ^ 2) := by
    calc
      _ ≤ E * (H * R x) := mul_le_mul_of_nonneg_left (hpoint x) hE.le
      _ = H * (E * R x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        nlinarith only [sq_nonneg (E - R x), sq_nonneg E, sq_nonneg (R x)]) hH
  apply le_of_mul_le_mul_left _ hE
  calc
    _ = ∫ x in Z..2 * Z, E * F x := (intervalIntegral.integral_const_mul E F).symm
    _ ≤ ∫ x in Z..2 * Z, H * (R x ^ 2 + E ^ 2) :=
      intervalIntegral.integral_mono (by linarith) (hF.const_mul E)
        ((hR.add hc).const_mul H) hy
    _ = H * ((∫ x in Z..2 * Z, R x ^ 2) + (2 * Z - Z) * E ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hR hc,
        intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ H * (B * Z * E ^ 2 + (2 * Z - Z) * E ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hvar le_rfl) hH
    _ = _ := by ring

private theorem short_error_bound {Z H : ℝ} (hH : 10 ≤ H) (hHZ : H ≤ Z) :
    0 < Real.log (Real.log H) / Real.log H + 1 / (Real.log Z) ^ (1 / 100 : ℝ) ∧
    errorRate Z H ≤
      (Real.log (Real.log H) / Real.log H + 1 / (Real.log Z) ^ (1 / 100 : ℝ)) ^ 2 := by
  have hlH := MrtShortVariance.log_gt_one hH
  have hlZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have ha : 0 ≤ Real.log (Real.log H) / Real.log H :=
    div_nonneg (Real.log_nonneg hlH.le) (by linarith)
  have hb : 0 < 1 / (Real.log Z) ^ (1 / 100 : ℝ) :=
    one_div_pos.mpr (Real.rpow_pos_of_pos hlZ _)
  have hs : (1 / (Real.log Z) ^ (1 / 100 : ℝ)) ^ 2 =
      1 / (Real.log Z) ^ (1 / 50 : ℝ) := by
    rw [div_pow, one_pow, sq, ← Real.rpow_add hlZ,
      show (1 / 100 : ℝ) + 1 / 100 = 1 / 50 by norm_num]
  refine ⟨add_pos_of_nonneg_of_pos ha hb, ?_⟩
  rw [errorRate, ← hs]
  nlinarith only [mul_nonneg ha hb.le]

private theorem open_variance (f : ℕ → ℂ) (t : ℝ) (c : ℂ) {Z H : ℝ} (hZ : 0 < Z) :
    (∫ x in Z..2 * Z, ‖MrtShortVariance.residual f t c H x‖ ^ 2) =
      (∫ x in Z..2 * Z, ‖closedMean f x H - phaseMean t x H * c‖ ^ 2) := by
  apply intervalIntegral.integral_congr_ae
  rw [Set.uIoc_of_le (show Z ≤ 2 * Z by linarith)]
  filter_upwards [(Set.countable_range (fun n : ℕ => (n : ℝ))).ae_notMem
    (volume : Measure ℝ)] with x hx hxI
  rw [MrtShortVariance.residual, closedMean_eq_shortMean (hZ.trans (Set.mem_Ioc.mp hxI).1) hx]

set_option maxHeartbeats 1200000 in
theorem variance_to_mean :
    ∃ B : ℝ, 0 < B ∧ ∀ Z H : ℝ, 100 ≤ H → H ≤ Z → ∀ f : ℕ → ℂ,
      f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
      (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
      ∃ t₀ : ℝ, |t₀| ≤ Z ∧
      (∫ x in Z..2 * Z, max (‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ -
        H * ‖((1 / Z : ℝ) : ℂ) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊,
          f n * Complex.exp (((-t₀ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)‖) 0) ≤
        B * Z * H * (Real.log (Real.log H) / Real.log H +
          1 / (Real.log Z) ^ (1 / 100 : ℝ)) := by
  classical
  obtain ⟨B, hB, hM⟩ := Conjectures.Erdos.EpsMrtL2ShortVariance
  refine ⟨B + 1, by positivity, ?_⟩
  intro Z H hH hHZ f h1 hf hmul
  have h10 : 10 ≤ H := by linarith
  have hHp : 0 < H := by linarith
  have hZ : 0 < Z := hHp.trans_le hHZ
  obtain ⟨t, ht, hvar⟩ := hM Z H h10 hHZ f h1 hf hmul
  refine ⟨t, ht, ?_⟩
  let c : ℂ := ((1 / Z : ℝ) : ℂ) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊,
    f n * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hb : (∫ x in Z..2 * Z, ‖MrtShortVariance.residual f t c H x‖ ^ 2) ≤ B * Z * errorRate Z H := by
    rw [open_variance f t c hZ]
    simpa only [closedMean, phaseMean, OAI.TwoPointCorrelations.halaszPowerPhase,
      neg_neg, c, errorRate] using hvar
  obtain ⟨hE, hr⟩ := short_error_bound h10 hHZ
  exact integrate_residual_bound _ (fun x => ‖MrtShortVariance.residual f t c H x‖) hZ.le hHp.le hE
    (excess_integrable f H (H * ‖c‖) (by linarith : Z ≤ 2 * Z))
    (intervalIntegrable_residual_sq f hf t c hHp hZ.le (by linarith : 0 ≤ 2 * Z))
    (fun x => excess_le_residual f t x c hHp)
    (hb.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hB.le hZ.le)))

end SmoothPrincipalAux

namespace SmoothPrincipalAux

open MeasureTheory

private theorem coverShift (P : ℝ → ℝ) (hP : Monotone P) (Z H : ℝ) (hH : 0 ≤ H) :
    H * (P (2 * Z) - P (Z + H)) ≤
      ∫ t in Z..2 * Z, P (t + H) - P t := by
  have hi (x y : ℝ) : IntervalIntegrable P volume x y := hP.intervalIntegrable
  have hs : Monotone (fun t : ℝ => P (t + H)) := by
    intro x y hxy
    exact hP (show x + H ≤ y + H by linarith only [hxy])
  have his : IntervalIntegrable (fun t : ℝ => P (t + H)) volume Z (2 * Z) :=
    hs.intervalIntegrable
  have hdiff : (∫ t in Z..2 * Z, P (t + H) - P t) =
      (∫ t in 2 * Z..2 * Z + H, P t) - (∫ t in Z..Z + H, P t) := by
    rw [intervalIntegral.integral_sub his (hi Z (2 * Z)),
      intervalIntegral.integral_comp_add_right P H]
    exact intervalIntegral.integral_interval_sub_interval_comm'
      (hi (Z + H) (2 * Z + H)) (hi Z (2 * Z)) (hi (Z + H) Z)
  have hright : H * P (2 * Z) ≤ ∫ t in 2 * Z..2 * Z + H, P t := by
    calc
      H * P (2 * Z) = ∫ _t in 2 * Z..2 * Z + H, P (2 * Z) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      _ ≤ _ := intervalIntegral.integral_mono_on (f := fun _ => P (2 * Z))
        (le_add_of_nonneg_right hH)
        intervalIntegrable_const (hi (2 * Z) (2 * Z + H)) (fun _ ht => hP ht.1)
  have hleft : (∫ t in Z..Z + H, P t) ≤ H * P (Z + H) := by
    calc
      _ ≤ (∫ _t in Z..Z + H, P (Z + H)) :=
        intervalIntegral.integral_mono_on (g := fun _ => P (Z + H))
          (le_add_of_nonneg_right hH)
          (hi Z (Z + H)) intervalIntegrable_const (fun _ ht => hP ht.2)
      _ = H * P (Z + H) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  rw [hdiff, mul_sub]
  exact sub_le_sub hright hleft

private theorem coverEdge (w : ℕ → ℝ) (Z H : ℝ) (hH : 100 ≤ H) (hZ : H ≤ Z)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1) :
    (∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, w n) - 4 * H ≤
      ∑ n ∈ Finset.Ioc ⌊Z + H⌋₊ ⌊2 * Z⌋₊, w n := by
  let E := Finset.Icc (max 1 ⌈Z⌉₊) ⌊Z + H⌋₊
  let M := Finset.Ioc ⌊Z + H⌋₊ ⌊2 * Z⌋₊
  have hsub : Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊ ⊆ E ∪ M := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    rcases le_or_gt n ⌊Z + H⌋₊ with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hl, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Ioc.mpr ⟨h, hu⟩))
  have hd : Disjoint E M := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hnm
    exact (not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hnm).1
  have hsize : (E.card : ℝ) ≤ 4 * H := by
    dsimp only [E]
    rw [Nat.card_Icc]
    have hb : (⌊Z + H⌋₊ : ℝ) ≤ Z + H := Nat.floor_le (by linarith only [hH, hZ])
    have ha : Z ≤ ((max 1 ⌈Z⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil Z).trans (Nat.cast_le.mpr (le_max_right _ _))
    rcases le_total (max 1 ⌈Z⌉₊) (⌊Z + H⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
      linarith only [ha, hb, hH]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      linarith only [hH]
  have hsmall : (∑ n ∈ E, w n) ≤ 4 * H := by
    calc
      _ ≤ ∑ _n ∈ E, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hw1 n)
      _ = (E.card : ℝ) := by simp
      _ ≤ _ := hsize
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∑ n ∈ E ∪ M, w n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw0 n)
    _ = (∑ n ∈ M, w n) + (∑ n ∈ E, w n) := by rw [Finset.sum_union hd, add_comm]
    _ ≤ _ := add_le_add le_rfl hsmall

theorem cover (w : ℕ → ℝ) (Z H : ℝ) (hH : 100 ≤ H) (hZ : H ≤ Z)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1) :
    H * (∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, w n) - 4 * H ^ 2 ≤
      ∫ t in Z..2 * Z, ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, w n := by
  have hH0 : 0 ≤ H := by linarith only [hH]
  let P : ℝ → ℝ := fun t => ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, w n
  have hp : Monotone P := by
    intro x y hxy
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)) (fun n _ _ => hw0 n)
  have hsum (x y : ℝ) (hxy : x ≤ y) :
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, w n) = P y - P x := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact Finset.sum_Ioc_consecutive w (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
  have hwin : (fun t : ℝ => ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, w n) =
      (fun t : ℝ => P (t + H) - P t) := by
    funext t
    exact hsum t (t + H) (le_add_of_nonneg_right hH0)
  have hedge := coverEdge w Z H hH hZ hw0 hw1
  rw [hsum (Z + H) (2 * Z) (by linarith only [hZ])] at hedge
  rw [hwin]
  calc
    _ = H * ((∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, w n) - 4 * H) := by ring
    _ ≤ H * (P (2 * Z) - P (Z + H)) := mul_le_mul_of_nonneg_left hedge hH0
    _ ≤ _ := coverShift P hp Z H hH0

end SmoothPrincipalAux

namespace SmoothPrincipalAux

open MeasureTheory

private theorem abs_of_upper_integral (U V : ℝ → ℝ) {Z c M e : ℝ} (hZ : 0 ≤ Z)
    (hU : IntervalIntegrable U volume Z (2 * Z))
    (hV : IntervalIntegrable V volume Z (2 * Z))
    (hpoint : ∀ x, max (U x - c) 0 ≤ V x)
    (hlo : Z * c - e ≤ ∫ x in Z..2 * Z, U x)
    (hhi : (∫ x in Z..2 * Z, V x) ≤ M) :
    (∫ x in Z..2 * Z, |U x - c|) ≤ 2 * M + e := by
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume Z (2 * Z) := intervalIntegrable_const
  have hp (x : ℝ) : |U x - c| ≤ 2 * V x - (U x - c) := by
    have h₁ := (le_max_left (U x - c) 0).trans (hpoint x)
    have h₂ := (le_max_right (U x - c) 0).trans (hpoint x)
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have h : (∫ x in Z..2 * Z, |U x - c|) ≤
      ∫ x in Z..2 * Z, 2 * V x - (U x - c) :=
    intervalIntegral.integral_mono (by linarith only [hZ]) (hU.sub hc).abs
      ((hV.const_mul 2).sub (hU.sub hc)) hp
  rw [intervalIntegral.integral_sub (hV.const_mul 2) (hU.sub hc),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hU hc,
    intervalIntegral.integral_const, smul_eq_mul] at h
  linarith only [h, hlo, hhi]

set_option maxHeartbeats 1200000 in
theorem osc :
    ∃ B : ℝ, 0 < B ∧ ∀ Z H : ℝ, 100 ≤ H → H ≤ Z → ∀ w : ℕ → ℝ,
      w 1 = 1 → (∀ n, 0 ≤ w n ∧ w n ≤ 1) → (∀ a b, w (a * b) = w a * w b) →
      (∫ t in Z..2 * Z, |(∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, w n) -
        (H / Z) * (∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, w n)|) ≤
        B * Z * H * (Real.log (Real.log H) / Real.log H +
          1 / (Real.log Z) ^ (1 / 100 : ℝ)) + 4 * H ^ 2 := by
  obtain ⟨B, hB, hmean⟩ := variance_to_mean
  refine ⟨2 * B, by positivity, ?_⟩
  intro Z H hH hHZ w hw1 hw hmul
  have hZ : 0 < Z := by linarith only [hH, hHZ]
  have hzu : Z ≤ 2 * Z := by linarith only [hZ]
  let f : ℕ → ℂ := fun n => (w n : ℂ)
  have hf1 : f 1 = 1 := by simp only [f, hw1, Complex.ofReal_one]
  have hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1 := by
    intro n _
    change ‖(w n : ℂ)‖ ≤ 1
    rw [Complex.norm_of_nonneg (hw n).1]
    exact (hw n).2
  have hfm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b _ _ _
    simp only [f, hmul, Complex.ofReal_mul]
  obtain ⟨t, _, hvar⟩ := hmean Z H hH hHZ f hf1 hf hfm
  let W := Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊
  let p : ℕ → ℂ := fun n => Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let d := H * ‖((1 / Z : ℝ) : ℂ) * ∑ n ∈ W, f n * p n‖
  let c := (H / Z) * ∑ n ∈ W, w n
  have hd : d ≤ c := by
    have hs : ‖∑ n ∈ W, f n * p n‖ ≤ ∑ n ∈ W, w n := by
      refine (norm_sum_le W (fun n => f n * p n)).trans (Finset.sum_le_sum ?_)
      intro n _
      apply le_of_eq
      dsimp only [f, p]
      rw [norm_mul, Complex.norm_of_nonneg (hw n).1, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp only [d, c]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 1 / Z), ← mul_assoc, mul_one_div]
    exact mul_le_mul_of_nonneg_left hs (div_nonneg (by linarith only [hH]) hZ.le)
  let U : ℝ → ℝ := fun x => ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, w n
  let V : ℝ → ℝ := fun x => max (‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ - d) 0
  have hp (x : ℝ) : max (U x - c) 0 ≤ V x := by
    have hs : U x ≤ ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ := by
      dsimp only [U, f]
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    exact max_le_max (sub_le_sub hs hd) le_rfl
  have hlo : Z * c - 4 * H ^ 2 ≤ ∫ x in Z..2 * Z, U x := by
    dsimp only [c]
    rw [← mul_assoc, mul_div_cancel₀ H hZ.ne']
    exact cover w Z H hH hHZ (fun n => (hw n).1) (fun n => (hw n).2)
  have hV : IntervalIntegrable V volume Z (2 * Z) := excess_integrable f H d hzu
  refine (abs_of_upper_integral U V hZ.le (win_norm_integrable w H hzu) hV hp hlo hvar).trans_eq ?_
  ring

end SmoothPrincipalAux

namespace SmoothPrincipalAux

open Filter

theorem count_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∀ Z : ℝ, 0 < Z → |Real.log (Z / X)| ≤ (Real.log X) ^ (1 / 3 : ℝ) →
      ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1 / 1000 : ℝ) →
        (q : ℝ) ≤ Real.sqrt X ∧
        (q : ℝ) * (((Nat.primesLE ⌊W⌋₊).card : ℝ) + 1) ≤
          C * W * (1 / (Real.log X) ^ (1 / 100 : ℝ)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2 * (Real.log 4 + 2), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * M)] with X hX h4 hXM
  intro Z hZ hZX W hZW _hWZ q _hq hqX
  have hL : 0 < Real.log X := by linarith only [h4]
  have hL1 : 1 ≤ Real.log X := by linarith only [h4]
  have hsqrt (a : ℝ) (ha : a ≤ 1 / 2) :
      (Real.log X) ^ a ≤ Real.sqrt (Real.log X) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 ha
  refine ⟨hqX.trans ((hsqrt (1 / 1000) (by norm_num)).trans
    (Real.sqrt_le_sqrt (Real.log_le_self hX.le))), ?_⟩
  -- The same Chebyshev threshold works for every W above Z.
  have hhalf : Real.sqrt (Real.log X) ≤ Real.log X / 2 := by
    apply (Real.sqrt_le_left (show 0 ≤ Real.log X / 2 by positivity)).mpr
    nlinarith only [h4, sq_nonneg (Real.log X - 4)]
  have hscale : Real.log X ≤ 2 * Real.log W := by
    rw [Real.log_div hZ.ne' hX.ne'] at hZX
    have hsmall := (hsqrt (1 / 3) (by norm_num)).trans hhalf
    linarith only [(abs_le.mp hZX).1, hsmall, Real.log_le_log hZ hZW]
  have hlogW : 0 < Real.log W := by linarith only [hL, hscale]
  have hself := Real.log_le_self (hZ.le.trans hZW)
  have hMW : M ≤ W := by linarith only [hXM, hscale, hself]
  have hpi : ((Nat.primesLE ⌊W⌋₊).card : ℝ) * Real.log W ≤ (Real.log 4 + 1) * W := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (le_div_iff₀ hlogW).mp (hM W hMW)
  have hD : 0 < (Real.log X) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hL _
  have hcost : (q : ℝ) * (Real.log X) ^ (1 / 100 : ℝ) ≤ Real.log X := by
    refine (mul_le_mul_of_nonneg_right hqX hD.le).trans ?_
    rw [← Real.rpow_add hL]
    calc
      _ ≤ (Real.log X) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = Real.log X := Real.rpow_one _
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hD]
  calc
    _ = ((q : ℝ) * (Real.log X) ^ (1 / 100 : ℝ)) *
        (((Nat.primesLE ⌊W⌋₊).card : ℝ) + 1) := by ring
    _ ≤ 2 * Real.log W * (((Nat.primesLE ⌊W⌋₊).card : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (hcost.trans hscale) (by positivity)
    _ ≤ 2 * (Real.log 4 + 2) * W := by
      linear_combination 2 * hpi + 2 * hself

end SmoothPrincipalAux

namespace SmoothPrincipalAux

open Filter AnalyticNumberTheory.PrimeDistribution

private theorem primeRateSplit {W y : ℝ} (hy : 0 ≤ y) (hyw : y ≤ W) :
    (∑ p ∈ (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => y < (p : ℝ)), 1 / (p : ℝ)) =
    (∑ p ∈ Nat.primesLE ⌊W⌋₊, (p : ℝ)⁻¹) - (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) := by
  have hf : (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => ¬ y < (p : ℝ)) = Nat.primesLE ⌊y⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt, Nat.le_floor_iff hy]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨Nat.le_floor (h.1.trans hyw), h.2⟩, h.1⟩
  have h := Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊W⌋₊)
    (fun p : ℕ => y < (p : ℝ)) (fun p : ℕ => (p : ℝ)⁻¹)
  rw [hf] at h
  simp only [one_div]
  exact eq_sub_of_add_eq h

private theorem primeRateEndpoint {x L r : ℝ} (hx : 2 ≤ x) (hr : 0 < r)
    (hrL : r ≤ L) (hlog : L / 2 ≤ Real.log x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) -
      (Real.log (Real.log x) + meisselMertensConstant)| ≤
      4 * mertensOneBound * (1 / r) := by
  have hx0 := Real.log_pos (one_lt_two.trans_le hx)
  have hrl : r ≤ 2 * Real.log x := by linarith only [hrL, hlog]
  refine (abs_mertens_two_sub_le hx).trans ?_
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ hx0 hr).mpr
  linarith only [mul_le_mul_of_nonneg_left hrl mertensOneBound_pos.le]

private theorem primeRateLogDiff {a b L t r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (htr : t * r ≤ L)
    (hbl : L / 2 ≤ b) (hab : a - b ≤ 2 * t) :
    Real.log a - Real.log b ≤ 4 * (1 / r) := by
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
  rw [div_sub_one hb.ne', ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ hb hr).mpr
  linarith only [mul_le_mul_of_nonneg_right hab hr.le, htr, hbl]

set_option maxHeartbeats 600000 in
private theorem primeRateRange {X Z W y t : ℝ}
    (hX : 4 ≤ X) (hL : 1 ≤ Real.log X) (ht : 1 ≤ t) (htL : 2 * t ≤ Real.log X)
    (hZ : 0 < Z) (hb : |Real.log (Z/X)| ≤ t) (hzw : Z ≤ W) (hwz : W ≤ 2 * Z)
    (hxy : Real.sqrt X ≤ y) (hymax : y ≤ max (Real.sqrt X) (Real.sqrt W)) :
    2 ≤ y ∧ y ≤ W ∧ Real.log X / 2 ≤ Real.log y ∧ Real.log X / 2 ≤ Real.log W ∧
    Real.log W - 2 * Real.log y ≤ 2 * t ∧ 2 * Real.log y - Real.log W ≤ 2 * t := by
  have hX0 : 0 < X := by linarith only [hX]
  have hw0 := hZ.trans_le hzw
  have hy0 := (Real.sqrt_pos.mpr hX0).trans_le hxy
  have hy2 : 2 ≤ y := (Real.le_sqrt_of_sq_le (by linarith only [hX] : (2 : ℝ)^2 ≤ X)).trans hxy
  have hylog := Real.log_le_log (Real.sqrt_pos.mpr hX0) hxy
  rw [Real.log_sqrt hX0.le] at hylog
  rw [Real.log_div hZ.ne' hX0.ne'] at hb
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  have hwlo := Real.log_le_log hZ hzw
  have hwhi := Real.log_le_log hw0 hwz
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hZ.ne'] at hwhi
  have hwl : Real.log X / 2 ≤ Real.log W := by linarith only [hlo, htL, hwlo]
  have hu : Real.log y ≤ Real.log W ∧ 2 * Real.log y - Real.log W ≤ 2 * t := by
    rcases le_max_iff.mp hymax with h | h
    · have h' := Real.log_le_log hy0 h
      rw [Real.log_sqrt hX0.le] at h'
      exact ⟨h'.trans hwl, by linarith only [h', hwlo, hlo, ht]⟩
    · have h' := Real.log_le_log hy0 h
      rw [Real.log_sqrt hw0.le] at h'
      constructor <;> linarith only [h', hL, hwl, ht]
  refine ⟨hy2, (Real.log_le_log_iff hy0 hw0).mp hu.1, hylog, hwl, ?_, hu.2⟩
  linarith only [hwhi, hhi, ht, hylog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 600000 in
private theorem primeRateCombine {W y L t r : ℝ} (hL : 1 ≤ L)
    (hr : 0 < r) (hrL : r ≤ L) (htr : t * r ≤ L)
    (hy2 : 2 ≤ y) (hyw : y ≤ W) (hyl : L / 2 ≤ Real.log y) (hwl : L / 2 ≤ Real.log W)
    (hup : Real.log W - 2 * Real.log y ≤ 2 * t)
    (hdown : 2 * Real.log y - Real.log W ≤ 2 * t) :
    |(∑ p ∈ (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => y < (p : ℝ)), 1 / (p : ℝ)) -
      Real.log 2| ≤ (8 * mertensOneBound + 4) * (1 / r) := by
  have hy0 : 0 ≤ y := by linarith only [hy2]
  have ha : 0 < Real.log W := by linarith only [hL, hwl]
  have hylog : 0 < Real.log y := by linarith only [hL, hyl]
  have hb : 0 < 2 * Real.log y := by linarith only [hylog]
  have hbl : L / 2 ≤ 2 * Real.log y := by linarith only [hyl, hylog]
  have hf := primeRateLogDiff ha hb hr htr hbl hup
  have hg := primeRateLogDiff hb ha hr htr hwl hdown
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hylog.ne'] at hf hg
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp (primeRateEndpoint (hy2.trans hyw) hr hrL hwl)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (primeRateEndpoint hy2 hr hrL hyl)
  rw [primeRateSplit hy0 hyw, abs_le]
  constructor
  · linarith only [hw₁, hy₂, hg]
  · linarith only [hw₂, hy₁, hf]

theorem prime_rate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
    ∀ y : ℝ, Real.sqrt X ≤ y → y ≤ max (Real.sqrt X) (Real.sqrt W) →
    |(∑ p ∈ (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => y < (p : ℝ)), 1 / (p : ℝ)) -
      Real.log 2| ≤ C * (1 / (Real.log X) ^ (1/100 : ℝ)) := by
  refine ⟨8 * mertensOneBound + 4, by linarith only [mertensOneBound_pos], ?_⟩
  have ht : Tendsto (fun X : ℝ => (Real.log X) ^ (1/100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 2)] with X hX hL hr2
  intro Z hZ hb W hzw hwz y hxy hymax
  let t := (Real.log X) ^ (1/3 : ℝ)
  let r := (Real.log X) ^ (1/100 : ℝ)
  change 2 ≤ r at hr2
  have hr : 0 < r := by linarith only [hr2]
  have hrL : r ≤ Real.log X :=
    Real.rpow_le_self_of_one_le hL (by norm_num : (1/100 : ℝ) ≤ 1)
  have ht1 : 1 ≤ t := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1/3)
  have htr : t * r ≤ Real.log X := by
    dsimp only [t, r]
    rw [← Real.rpow_add (zero_lt_one.trans_le hL)]
    exact Real.rpow_le_self_of_one_le hL (by norm_num)
  have htL : 2 * t ≤ Real.log X := by
    linarith only [htr, mul_le_mul_of_nonneg_left hr2 (zero_le_one.trans ht1)]
  obtain ⟨hy2, hyw, hyl, hwl, hup, hdown⟩ :=
    primeRateRange hX hL ht1 htL hZ hb hzw hwz hxy hymax
  exact primeRateCombine hL hr hrL htr hy2 hyw hyl hwl hup hdown

end SmoothPrincipalAux

open Filter Finset

noncomputable section
namespace SmoothPrincipalAux

private def countUnit (q n : ℕ) : ℝ := if Nat.Coprime n q then 1 else 0

private def countBlock (q N : ℕ) : ℝ :=
  ∑ i ∈ range N, countUnit q (i + 1)

private def countDensity (q : ℕ) : ℝ := countBlock q q / (q : ℝ)

private lemma countUnit_nonneg (q n : ℕ) : 0 ≤ countUnit q n := by
  unfold countUnit
  split <;> norm_num

private lemma countBlock_bounds (q N : ℕ) :
    0 ≤ countBlock q N ∧ countBlock q N ≤ (N : ℝ) := by
  unfold countBlock
  constructor
  · exact sum_nonneg fun i _ => countUnit_nonneg q (i + 1)
  · calc
      _ ≤ ∑ _i ∈ range N, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        unfold countUnit
        split <;> norm_num
      _ = _ := by simp

private lemma countDensity_bounds {q : ℕ} (hq : 0 < q) :
    0 ≤ countDensity q ∧ countDensity q ≤ 1 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  exact ⟨div_nonneg (countBlock_bounds q q).1 hqr.le,
    (div_le_one hqr).mpr (countBlock_bounds q q).2⟩

private lemma countBlock_add (q N : ℕ) :
    countBlock q (q + N) = countBlock q q + countBlock q N := by
  unfold countBlock
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show q + i + 1 = i + 1 + q by omega]
  simp only [countUnit, Nat.coprime_add_self_left]

private lemma countBlock_error {q : ℕ} (hq : 0 < q) (N : ℕ) :
    |countBlock q N - (N : ℝ) * countDensity q| ≤ (q : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N < q
    · have hN : (N : ℝ) ≤ q := by exact_mod_cast h.le
      obtain ⟨hb₀, hb₁⟩ := countBlock_bounds q N
      obtain ⟨hd₀, hd₁⟩ := countDensity_bounds hq
      have hN₀ : (0 : ℝ) ≤ N := by positivity
      have hm₀ := mul_nonneg hN₀ hd₀
      have hm₁ := mul_le_mul_of_nonneg_left hd₁ hN₀
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hrec := ih (N - q) (by omega)
      have hqeq : countBlock q q = (q : ℝ) * countDensity q :=
        (mul_div_cancel₀ _ (by positivity : (q : ℝ) ≠ 0)).symm
      rw [show N = q + (N - q) by omega, countBlock_add, Nat.cast_add,
        hqeq, add_mul, add_sub_add_left_eq_sub]
      exact hrec

private lemma countUnit_icc (q N : ℕ) :
    (∑ n ∈ Icc 1 N, countUnit q n) = countBlock q N := by
  symm
  unfold countBlock
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    exact Nat.add_right_cancel hij
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rfl

private lemma countUnit_error {q : ℕ} (hq : 0 < q) {W : ℝ} (hW : 0 ≤ W) :
    |(∑ n ∈ Icc 1 ⌊W⌋₊, countUnit q n) - W * countDensity q| ≤ 2 * (q : ℝ) := by
  rw [countUnit_icc]
  obtain ⟨ha, hb⟩ := abs_le.mp (countBlock_error hq ⌊W⌋₊)
  obtain ⟨hd₀, hd₁⟩ := countDensity_bounds hq
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hm₀ := mul_le_mul_of_nonneg_right (Nat.floor_le hW) hd₀
  have hm₁ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one W).le hd₀
  rw [add_mul, one_mul] at hm₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma countUnit_multiples {q p : ℕ} (hp : 0 < p) (hpq : p.Coprime q)
    {W : ℝ} (hW : 0 ≤ W) :
    (∑ n ∈ Icc 1 ⌊W⌋₊, if p ∣ n then countUnit q n else 0) =
      ∑ m ∈ Icc 1 ⌊W / (p : ℝ)⌋₊, countUnit q m := by
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hub (m : ℕ) : m ≤ ⌊W / (p : ℝ)⌋₊ ↔ p * m ≤ ⌊W⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg hW hpr.le), Nat.le_floor_iff hW, Nat.cast_mul,
      le_div_iff₀' hpr]
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hl, (hub m).mp hu⟩, dvd_mul_right p m⟩
  · intro m hm n hn hmn
    exact Nat.mul_left_cancel hp hmn
  · intro n hn
    obtain ⟨hn', hd⟩ := mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn'
    have hm : 1 ≤ m := by
      by_contra! hz
      rw [show m = 0 by omega, Nat.mul_zero] at hl
      omega
    exact ⟨m, mem_Icc.mpr ⟨hm, (hub m).mpr hu⟩, rfl⟩
  · intro m hm
    change countUnit q m = countUnit q (p * m)
    unfold countUnit
    by_cases h : m.Coprime q
    · rw [if_pos h, if_pos (Nat.coprime_mul_iff_left.mpr ⟨hpq, h⟩)]
    · have hpm : ¬ (p * m).Coprime q := fun e => h (Nat.coprime_mul_iff_left.mp e).2
      rw [if_neg h, if_neg hpm]

private abbrev countPrimes (W y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => y < (p : ℝ))

private def countLayer (W y : ℝ) (q n : ℕ) : ℝ :=
  ∑ p ∈ countPrimes W y, if p ∣ n then countUnit q n else 0

private def countRough (X : ℝ) (q n : ℕ) : ℝ :=
  if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 0 else countUnit q n

private lemma countRough_nonneg (X : ℝ) (q n : ℕ) : 0 ≤ countRough X q n := by
  unfold countRough
  split
  · exact le_rfl
  · exact countUnit_nonneg q n

private lemma countRough_le_layer (X W : ℝ) (q : ℕ) {n : ℕ}
    (hn : n ∈ Icc 1 ⌊W⌋₊) :
    countRough X q n ≤ countLayer W (Real.sqrt X) q n := by
  have hnn (p : ℕ) (_ : p ∈ countPrimes W (Real.sqrt X)) :
      (0 : ℝ) ≤ if p ∣ n then countUnit q n else 0 := by
    split
    · exact countUnit_nonneg q n
    · exact le_rfl
  unfold countRough countLayer
  split
  · exact sum_nonneg hnn
  · rename_i hs
    rw [Nat.mem_smoothNumbers'] at hs
    push Not at hs
    obtain ⟨p, hp, hd, hcut⟩ := hs
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    have hm : p ∈ countPrimes W (Real.sqrt X) := by
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hd).trans hu, hp⟩, ?_⟩
      exact (Nat.floor_lt (Real.sqrt_nonneg X)).mp (by omega)
    have hh := single_le_sum hnn hm
    rw [if_pos hd] at hh
    exact hh

set_option maxHeartbeats 1200000 in
private lemma countLayer_le_rough {X W y : ℝ} (hW : 0 ≤ W)
    (hXy : Real.sqrt X ≤ y) (hWy : Real.sqrt W ≤ y) (q : ℕ) {n : ℕ}
    (hn : n ∈ Icc 1 ⌊W⌋₊) :
    countLayer W y q n ≤ countRough X q n := by
  unfold countLayer
  by_cases he : ∃ p ∈ countPrimes W y, p ∣ n
  · obtain ⟨p, hp, hd⟩ := he
    obtain ⟨hp₀, hp₁⟩ := mem_filter.mp hp
    have hpp := (Nat.mem_primesLE.mp hp₀).2
    have hs : n ∉ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) := by
      intro h
      have hlo := (Nat.floor_lt (Real.sqrt_nonneg X)).mpr (hXy.trans_lt hp₁)
      have hhi := Nat.mem_smoothNumbers'.mp h p hpp hd
      omega
    rw [sum_eq_single_of_mem p hp]
    · rw [if_pos hd, countRough, if_neg hs]
    · intro r hr hne
      apply if_neg
      intro hdr
      obtain ⟨hr₀, hr₁⟩ := mem_filter.mp hr
      have hrp := (Nat.mem_primesLE.mp hr₀).2
      have hprod := ((Nat.coprime_primes hrp hpp).mpr hne).mul_dvd_of_dvd_of_dvd hdr hd
      obtain ⟨hn₀, hn₁⟩ := mem_Icc.mp hn
      have hu := (Nat.le_floor_iff hW).mp ((Nat.le_of_dvd hn₀ hprod).trans hn₁)
      rw [Nat.cast_mul] at hu
      have hlt : W < (r : ℝ) * (p : ℝ) := calc
        W = Real.sqrt W * Real.sqrt W := (Real.mul_self_sqrt hW).symm
        _ ≤ (r : ℝ) * Real.sqrt W :=
          mul_le_mul_of_nonneg_right (hWy.trans hr₁.le) (Real.sqrt_nonneg W)
        _ < (r : ℝ) * (p : ℝ) :=
          mul_lt_mul_of_pos_left (hWy.trans_lt hp₁) ((Real.sqrt_nonneg W).trans_lt
            (hWy.trans_lt hr₁))
      exact (not_lt_of_ge hu) hlt
  · rw [sum_eq_zero]
    · exact countRough_nonneg X q n
    · intro p hp
      exact if_neg fun hd => he ⟨p, hp, hd⟩

set_option maxHeartbeats 1200000 in
private lemma countLayer_error {q : ℕ} (hq : 0 < q) {W y : ℝ}
    (hW : 0 ≤ W) (hqy : (q : ℝ) ≤ y) :
    |(∑ n ∈ Icc 1 ⌊W⌋₊, countLayer W y q n) -
        W * countDensity q * (∑ p ∈ countPrimes W y, 1 / (p : ℝ))| ≤
      2 * (q : ℝ) * ((Nat.primesLE ⌊W⌋₊).card : ℝ) := by
  unfold countLayer
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ countPrimes W y, 2 * (q : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp₀, hp₁⟩ := mem_filter.mp hp
      have hpp := (Nat.mem_primesLE.mp hp₀).2
      have hlt : q < p := by exact_mod_cast hqy.trans_lt hp₁
      have hpq := Nat.coprime_of_lt_prime hq.ne' hlt hpp
      have hpr : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      rw [countUnit_multiples hpp.pos hpq hW,
        show W * countDensity q * (1 / (p : ℝ)) = (W / (p : ℝ)) * countDensity q by ring]
      exact countUnit_error hq (div_nonneg hW hpr.le)
    _ = 2 * (q : ℝ) * ((countPrimes W y).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : countPrimes W y ⊆ Nat.primesLE ⌊W⌋₊ := filter_subset _ _
      exact_mod_cast card_le_card hsub

private lemma countLayer_rate {q : ℕ} (hq : 0 < q) {W y D : ℝ}
    (hW : 0 ≤ W) (hqy : (q : ℝ) ≤ y)
    (hD : |(∑ p ∈ countPrimes W y, 1 / (p : ℝ)) - Real.log 2| ≤ D) :
    |(∑ n ∈ Icc 1 ⌊W⌋₊, countLayer W y q n) - W * countDensity q * Real.log 2| ≤
      2 * (q : ℝ) * ((Nat.primesLE ⌊W⌋₊).card : ℝ) + W * D := by
  obtain ⟨hd₀, hd₁⟩ := countDensity_bounds hq
  have hm : W * countDensity q ≤ W := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ hW
  have he := countLayer_error hq hW hqy
  let P := ∑ p ∈ countPrimes W y, 1 / (p : ℝ)
  let S := ∑ n ∈ Icc 1 ⌊W⌋₊, countLayer W y q n
  calc
    _ = |(S - W * countDensity q * P) + W * countDensity q * (P - Real.log 2)| := by
      change |S - W * countDensity q * Real.log 2| = _
      congr 1
      ring
    _ ≤ |S - W * countDensity q * P| + |W * countDensity q * (P - Real.log 2)| :=
      abs_add_le _ _
    _ ≤ _ := by
      refine add_le_add he ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg hW hd₀)]
      exact mul_le_mul hm hD (abs_nonneg _) hW

private lemma countRough_rate {q : ℕ} (hq : 0 < q) {X W D : ℝ}
    (hW : 0 ≤ W) (hqx : (q : ℝ) ≤ Real.sqrt X)
    (hprime : ∀ y : ℝ, Real.sqrt X ≤ y → y ≤ max (Real.sqrt X) (Real.sqrt W) →
      |(∑ p ∈ (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => y < (p : ℝ)), 1 / (p : ℝ)) -
        Real.log 2| ≤ D) :
    |(∑ n ∈ Icc 1 ⌊W⌋₊, countRough X q n) - W * countDensity q * Real.log 2| ≤
      2 * (q : ℝ) * ((Nat.primesLE ⌊W⌋₊).card : ℝ) + W * D := by
  let y := max (Real.sqrt X) (Real.sqrt W)
  have hxy : Real.sqrt X ≤ y := le_max_left _ _
  have hwy : Real.sqrt W ≤ y := le_max_right _ _
  have hlo := (abs_le.mp (countLayer_rate hq hW (hqx.trans hxy) (hprime y hxy le_rfl))).1
  have hhi := (abs_le.mp (countLayer_rate hq hW hqx (hprime _ le_rfl hxy))).2
  apply abs_le.mpr
  constructor
  · exact hlo.trans (sub_le_sub (sum_le_sum fun _ hn => countLayer_le_rough hW hxy hwy q hn)
      le_rfl)
  · exact (sub_le_sub (sum_le_sum fun _ hn => countRough_le_layer X W q hn) le_rfl).trans hhi

private lemma countCentered_eq (X W : ℝ) (q : ℕ) :
    (∑ n ∈ Icc 1 ⌊W⌋₊, if Nat.Coprime n q then
      (if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then (1 : ℝ) else 0) -
        (1 - Real.log 2) else 0) =
      Real.log 2 * (∑ n ∈ Icc 1 ⌊W⌋₊, countUnit q n) -
        (∑ n ∈ Icc 1 ⌊W⌋₊, countRough X q n) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  unfold countRough countUnit
  split_ifs <;> ring

set_option maxHeartbeats 1200000 in
theorem count_bound {q : ℕ} (hq : 0 < q) {X W D : ℝ}
    (hW : 0 ≤ W) (hqx : (q : ℝ) ≤ Real.sqrt X)
    (hprime : ∀ y : ℝ, Real.sqrt X ≤ y → y ≤ max (Real.sqrt X) (Real.sqrt W) →
      |(∑ p ∈ (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => y < (p : ℝ)), 1 / (p : ℝ)) -
        Real.log 2| ≤ D) :
    |∑ n ∈ Icc 1 ⌊W⌋₊, if Nat.Coprime n q then
      (if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then (1 : ℝ) else 0) -
        (1 - Real.log 2) else 0| ≤
      2 * (q : ℝ) * (((Nat.primesLE ⌊W⌋₊).card : ℝ) + 1) + W * D := by
  rw [countCentered_eq]
  have hlog₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog₁ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hunit :
      |Real.log 2 * ((∑ n ∈ Icc 1 ⌊W⌋₊, countUnit q n) - W * countDensity q)| ≤
        2 * (q : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlog₀]
    exact (mul_le_mul hlog₁ (countUnit_error hq hW) (abs_nonneg _) zero_le_one).trans
      (one_mul _).le
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hunit
  obtain ⟨hr₀, hr₁⟩ := abs_le.mp (countRough_rate hq hW hqx hprime)
  exact abs_le.mpr ⟨by linarith only [hu₀, hr₁], by linarith only [hu₁, hr₀]⟩

theorem count_rate
    (hprime : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Z : ℝ, 0 < Z → |Real.log (Z / X)| ≤ (Real.log X) ^ (1 / 3 : ℝ) →
      ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
      ∀ y : ℝ, Real.sqrt X ≤ y → y ≤ max (Real.sqrt X) (Real.sqrt W) →
      |(∑ p ∈ (Nat.primesLE ⌊W⌋₊).filter (fun p : ℕ => y < (p : ℝ)), 1 / (p : ℝ)) -
        Real.log 2| ≤ C * (1 / (Real.log X) ^ (1 / 100 : ℝ)))
    (hcost : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Z : ℝ, 0 < Z → |Real.log (Z / X)| ≤ (Real.log X) ^ (1 / 3 : ℝ) →
      ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1 / 1000 : ℝ) →
      (q : ℝ) ≤ Real.sqrt X ∧ (q : ℝ) * (((Nat.primesLE ⌊W⌋₊).card : ℝ) + 1) ≤
        C * W * (1 / (Real.log X) ^ (1 / 100 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Z : ℝ, 0 < Z → |Real.log (Z / X)| ≤ (Real.log X) ^ (1 / 3 : ℝ) →
      ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1 / 1000 : ℝ) →
      |∑ n ∈ Icc 1 ⌊W⌋₊, if Nat.Coprime n q then
        (if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then (1 : ℝ) else 0) -
          (1 - Real.log 2) else 0| ≤ C * W * (1 / (Real.log X) ^ (1 / 100 : ℝ)) := by
  obtain ⟨Cp, hCp, hp⟩ := hprime
  obtain ⟨Cc, hCc, hc⟩ := hcost
  refine ⟨2 * Cc + Cp, by positivity, ?_⟩
  filter_upwards [hp, hc] with X hpX hcX
  intro Z hZ hZX W hZW hWZ q hq hqX
  obtain ⟨hqx, hcount⟩ := hcX Z hZ hZX W hZW hWZ q hq hqX
  have he := count_bound hq (hZ.le.trans hZW) hqx (hpX Z hZ hZX W hZW hWZ)
  exact he.trans (by linarith only [hcount])

end SmoothPrincipalAux
end

namespace SmoothPrincipalAux

open Filter

noncomputable def gate (q n : ℕ) : ℝ := if Nat.Coprime n q then 1 else 0

noncomputable def masked (X : ℝ) (q n : ℕ) : ℝ := sm X n * gate q n

noncomputable def coeff (X : ℝ) (q n : ℕ) : ℝ :=
  if Nat.Coprime n q then sm X n - (1 - Real.log 2) else 0

theorem gate_good (q : ℕ) :
    gate q 1 = 1 ∧ (∀ n, 0 ≤ gate q n ∧ gate q n ≤ 1) ∧
    ∀ a b, gate q (a * b) = gate q a * gate q b := by
  refine ⟨by simp [gate], ?_, ?_⟩
  · intro n
    unfold gate
    split <;> norm_num
  · intro a b
    unfold gate
    by_cases h : a.Coprime q
    · by_cases k : b.Coprime q
      · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨h, k⟩), if_pos h, if_pos k, one_mul]
      · have hn : ¬ (a * b).Coprime q := fun e => k (Nat.coprime_mul_iff_left.mp e).2
        rw [if_neg hn, if_neg k, mul_zero]
    · have hn : ¬ (a * b).Coprime q := fun e => h (Nat.coprime_mul_iff_left.mp e).1
      rw [if_neg hn, if_neg h, zero_mul]

theorem masked_good (X : ℝ) (q : ℕ) :
    masked X q 1 = 1 ∧ (∀ n, 0 ≤ masked X q n ∧ masked X q n ≤ 1) ∧
    ∀ a b, masked X q (a * b) = masked X q a * masked X q b := by
  obtain ⟨h1, hb, hm⟩ := gate_good q
  refine ⟨by simp [masked, sm_one, h1], ?_, ?_⟩
  · intro n
    rcases sm_cases X n with h | h
    · simp [masked, h]
    · simpa [masked, h] using hb n
  · intro a b
    unfold masked
    rw [sm_mul, hm]
    ring

theorem coeff_sum (X : ℝ) (q : ℕ) (I : Finset ℕ) :
    (∑ n ∈ I, coeff X q n) =
      (∑ n ∈ I, masked X q n) - (1 - Real.log 2) * ∑ n ∈ I, gate q n := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold coeff masked gate
  split_ifs <;> ring

theorem coeff_bound (X : ℝ) (q n : ℕ) : |coeff X q n| ≤ 1 := by
  unfold coeff
  split
  · rcases sm_cases X n with h | h
    · rw [h, zero_sub, abs_neg]
      exact center_size
    · rw [h, sub_sub_cancel, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · norm_num

set_option maxHeartbeats 1200000 in
theorem long_center :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Z : ℝ, 0 < Z → |Real.log (Z / X)| ≤ (Real.log X) ^ (1/3 : ℝ) → 100 ≤ Z →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/1000 : ℝ) →
    |(1 / Z) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, coeff X q n| ≤
      E * (1 / (Real.log X) ^ (1/100 : ℝ)) + 1 / Z := by
  obtain ⟨A, hA, hp⟩ := count_rate prime_rate count_cost
  refine ⟨3 * A, by positivity, ?_⟩
  filter_upwards [hp, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with X hX hx
  intro Z hz hzx hZ q hq hqX
  let d := 1 / (Real.log X) ^ (1 / 100 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let f : ℕ → ℂ := fun n => (coeff X q n : ℂ)
  have hb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1 := by
    intro n _
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using coeff_bound X q n
  have hw : ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
      ‖∑ n ∈ Finset.Icc 1 ⌊W⌋₊, f n‖ ≤ W * (A * d) := by
    intro W hlo hhi
    unfold f
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    have he : |∑ n ∈ Finset.Icc 1 ⌊W⌋₊, coeff X q n| ≤ A * W * d :=
      hX Z hz hzx W hlo hhi q hq hqX
    exact he.trans_eq (by ring)
  have h := closed_of_prefix f Z (A * d) hZ (by positivity) hb hw
  unfold f at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans_eq (by unfold d; ring)

end SmoothPrincipalAux

namespace SmoothPrincipalAux

open MeasureTheory Filter

noncomputable def deviation (Z H : ℝ) (w : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, w n) -
    (H / Z) * (∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, w n)

private theorem center_point (X Z H : ℝ) (q : ℕ) (t : ℝ) :
    |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, coeff X q n| ≤
      (|deviation Z H (masked X q) t| + |deviation Z H (gate q) t|) +
        |(H / Z) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, coeff X q n| := by
  let I := Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊
  have he : (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, coeff X q n) =
      (deviation Z H (masked X q) t - (1 - Real.log 2) * deviation Z H (gate q) t) +
        (H / Z) * ∑ n ∈ I, coeff X q n := by
    rw [coeff_sum, coeff_sum]
    unfold deviation I
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) center_size

set_option maxHeartbeats 1200000 in
private theorem center_integral (X Z H : ℝ) (q : ℕ) (hz : 0 < Z) (hh : 0 < H)
    (K P : ℝ)
    (h₁ : (∫ t in Z..2 * Z, |deviation Z H (masked X q) t|) ≤ K)
    (h₂ : (∫ t in Z..2 * Z, |deviation Z H (gate q) t|) ≤ K)
    (h₃ : |(1 / Z) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, coeff X q n| ≤ P) :
    (∫ t in Z..2 * Z, |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, coeff X q n|) ≤
      K + K + Z * (H * P) := by
  let c := |(H / Z) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, coeff X q n|
  have hc : c ≤ H * P := by
    unfold c
    rw [show H / Z = H * (1 / Z) by ring, mul_assoc, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left h₃ hh.le
  have hu : Z ≤ 2 * Z := by linarith
  have hi (w : ℕ → ℝ) : IntervalIntegrable (fun t => |deviation Z H w t|) volume Z (2 * Z) :=
    ((win_norm_integrable w H hu).sub
      (intervalIntegrable_const (c := (H / Z) *
        ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, w n))).abs
  have hconst : IntervalIntegrable (fun _ : ℝ => c) volume Z (2 * Z) := intervalIntegrable_const
  calc
    _ ≤ ∫ t in Z..2 * Z, (|deviation Z H (masked X q) t| + |deviation Z H (gate q) t|) + c :=
      intervalIntegral.integral_mono hu (win_norm_integrable (coeff X q) H hu).abs
        (((hi (masked X q)).add (hi (gate q))).add hconst) (center_point X Z H q)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add ((hi (masked X q)).add (hi (gate q))) hconst,
        intervalIntegral.integral_add (hi (masked X q)) (hi (gate q)),
        intervalIntegral.integral_const, smul_eq_mul, show 2 * Z - Z = Z by ring]
      exact add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left hc hz.le)

end SmoothPrincipalAux

set_option maxHeartbeats 2400000 in
theorem Conjectures.Erdos.SmoothTriplesPrincipalSmoothShortMeanPositivePart : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let a : ℕ → ℝ := fun n => if Nat.Coprime n q then f n - s else 0
    (∫ t in Z..2*Z, |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n|) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ)) := by
  classical
  obtain ⟨B, hB, hb⟩ := SmoothPrincipalAux.osc
  obtain ⟨A, hA, ha⟩ := SmoothPrincipalAux.long_center
  obtain ⟨D, hD, hd⟩ := SmoothPrincipalAux.rates
  refine ⟨2 * (B * D + 4) + (A + 1), by positivity, ?_⟩
  filter_upwards [ha, hd] with X haX hdX
  intro Z H hz hzx hh hu q hq hqh
  obtain ⟨hHZ, hlog, herr, hsmall, hcut, _⟩ := hdX Z H hz hzx hh hu
  let d := (Real.log H) ^ (-4/5 : ℝ)
  have hH : 0 < H := by linarith
  obtain ⟨ha1, hab, ham⟩ := SmoothPrincipalAux.masked_good X q
  obtain ⟨hg1, hgb, hgm⟩ := SmoothPrincipalAux.gate_good q
  have h₁ := hb Z H hh hHZ (SmoothPrincipalAux.masked X q) ha1 hab ham
  have h₂ := hb Z H hh hHZ (SmoothPrincipalAux.gate q) hg1 hgb hgm
  have h₃ := haX Z hz hzx (hh.trans hHZ) q hq (hqh.trans hu)
  have hk : B * Z * H * (Real.log (Real.log H) / Real.log H +
      1 / (Real.log Z) ^ (1 / 100 : ℝ)) + 4 * H ^ 2 ≤
      (B * D + 4) * Z * H * d := by
    have hbd : H ≤ d * Z := (div_le_iff₀ hz).mp hsmall
    have he := mul_le_mul_of_nonneg_left herr (show 0 ≤ B * Z * H by positivity)
    have hj := mul_le_mul_of_nonneg_left hbd hH.le
    unfold d at *
    linarith only [he, hj]
  have hp : A * (1 / (Real.log X) ^ (1 / 100 : ℝ)) + 1 / Z ≤ (A + 1) * d := by
    rw [add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hcut hA.le)
      ((div_le_div_of_nonneg_right (by linarith : 1 ≤ H) hz.le).trans hsmall)
  refine (SmoothPrincipalAux.center_integral X Z H q hz hH _ _ (h₁.trans hk) (h₂.trans hk) (h₃.trans hp)).trans ?_
  exact le_of_eq (by unfold d; ring)
