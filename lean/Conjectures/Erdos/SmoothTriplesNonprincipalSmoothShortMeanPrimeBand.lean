import Mathlib
import Conjectures.Erdos.EpsMrtL2ShortVariance
import Conjectures.Erdos.EpsColemanVkPrimeSum
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Erdos.EpsMrtHalaszBound

-- Following the argument of lXiaoSel1. See the public source modules above.

namespace SmoothNonprincipalAux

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

def good (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)

noncomputable def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

theorem norm_phase (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_mul (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    phase t (a * b) = phase t a * phase t b := by
  unfold phase
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_sub (s t : ℝ) (p : ℕ) :
    phase s p * star (phase t p) = phase (s - t) p := by
  unfold phase
  change _ * (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    sub_mul, Complex.ofReal_sub, sub_mul, mul_neg, sub_eq_add_neg]

theorem good.twist {f : ℕ → ℂ} (hf : good f) (t : ℝ) :
    good (fun n => f n * phase t n) := by
  refine ⟨by simp [hf.1, phase], ?_, ?_⟩
  · intro n hn
    rw [norm_mul, norm_phase, mul_one]
    exact hf.2.1 n hn
  · intro a b ha hb hc
    change f (a * b) * phase t (a * b) = (f a * phase t a) * (f b * phase t b)
    rw [hf.2.2 a b ha hb hc, phase_mul t ha hb]
    ring

theorem character_good {q : ℕ} (χ : DirichletCharacter ℂ q) :
    good (fun n : ℕ => χ (n : ZMod q)) := by
  refine ⟨by simp, fun n _ => χ.norm_le_one _, ?_⟩
  intro a b _ _ _
  change χ ((a * b : ℕ) : ZMod q) = χ (a : ZMod q) * χ (b : ZMod q)
  rw [Nat.cast_mul, map_mul]

theorem good.mask {f : ℕ → ℂ} (hf : good f) (X : ℝ) :
    good (fun n => (sm X n : ℂ) * f n) := by
  refine ⟨by simp [sm_one, hf.1], ?_, ?_⟩
  · intro n hn
    rcases sm_cases X n with h | h
    · simp [h]
    · simpa [h] using hf.2.1 n hn
  · intro a b ha hb hc
    change (sm X (a * b) : ℂ) * f (a * b) = ((sm X a : ℂ) * f a) * ((sm X b : ℂ) * f b)
    rw [sm_mul, Complex.ofReal_mul, hf.2.2 a b ha hb hc]
    ring

end SmoothNonprincipalAux

namespace SmoothNonprincipalAux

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

end SmoothNonprincipalAux

namespace SmoothNonprincipalAux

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

end SmoothNonprincipalAux

namespace SmoothNonprincipalAux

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

end SmoothNonprincipalAux

namespace SmoothNonprincipalAux

open Filter
open AnalyticNumberTheory.PrimeDistribution

-- Use the real-argument estimate underlying Mertens1874ThreePrimeTheorems.
-- The lower endpoint is included, as in EpsColemanVkPrimeSum.
noncomputable def bandLow (X : ℝ) : ℝ :=
  Real.exp ((Real.log X) ^ (3 / 4 : ℝ))

noncomputable def primeBand (X : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊Real.sqrt X⌋₊).filter (fun p : ℕ => bandLow X ≤ (p : ℝ))

private noncomputable def colemanBand (X : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊X / 2⌋₊).filter (fun p : ℕ => bandLow X ≤ (p : ℝ))

noncomputable def bandLoss : ℝ := Real.log 2 + 4 * mertensOneBound

noncomputable def bandTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) : ℂ :=
  (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ)

private theorem band_mertens {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ Real.log x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log x) + meisselMertensConstant)| ≤ 2 * mertensOneBound := by
  simp only [one_div]
  exact (abs_mertens_two_sub_le hx).trans
    (div_le_self (mul_nonneg (by norm_num) mertensOneBound_pos.le) hl)

private theorem band_sqrt_mass {X : ℝ} (hX : 4 ≤ X) (hL : 2 ≤ Real.log X) :
    Real.log (Real.log X) - Real.log 2 + meisselMertensConstant - 2 * mertensOneBound ≤
      ∑ p ∈ Nat.primesLE ⌊Real.sqrt X⌋₊, (1 : ℝ) / (p : ℝ) := by
  have hx : 0 ≤ X := by linarith only [hX]
  have hl : 0 < Real.log X := by linarith only [hL]
  have hs : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith only [hX])
  have hsl : 1 ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hx]
    linarith only [hL]
  have h := (abs_le.mp (band_mertens hs hsl)).1
  rw [Real.log_sqrt hx, Real.log_div hl.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
  linarith only [h]

theorem band_mass {X : ℝ} (hX : 4 ≤ X) (hL : 2 ≤ Real.log X) :
    Real.log (Real.log X) / 4 - bandLoss ≤
      ∑ p ∈ primeBand X, (1 : ℝ) / (p : ℝ) := by
  have hl : 1 ≤ Real.log X := by linarith only [hL]
  have hr : 1 ≤ (Real.log X) ^ (3 / 4 : ℝ) := Real.one_le_rpow hl (by norm_num)
  have hy : 2 ≤ bandLow X := by
    unfold bandLow
    exact le_trans (by linarith only [hr]) (Real.add_one_le_exp ((Real.log X) ^ (3 / 4 : ℝ)))
  have hyl : 1 ≤ Real.log (bandLow X) := by
    rw [bandLow, Real.log_exp]
    exact hr
  have hll : Real.log (Real.log (bandLow X)) = (3 / 4 : ℝ) * Real.log (Real.log X) := by
    rw [bandLow, Real.log_exp, Real.log_rpow (zero_lt_one.trans_le hl)]
  have hu := (abs_le.mp (band_mertens hy hyl)).2
  rw [hll] at hu
  have hs : primeBand X ⊆ Nat.primesLE ⌊Real.sqrt X⌋₊ := Finset.filter_subset _ _
  have hcover : Nat.primesLE ⌊Real.sqrt X⌋₊ \ primeBand X ⊆ Nat.primesLE ⌊bandLow X⌋₊ := by
    intro p hp
    obtain ⟨hp', hnot⟩ := Finset.mem_sdiff.mp hp
    have hpy : (p : ℝ) ≤ bandLow X := by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨hp', h.le⟩)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpy, Nat.prime_of_mem_primesLE hp'⟩
  have hc : (∑ p ∈ Nat.primesLE ⌊Real.sqrt X⌋₊ \ primeBand X, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE ⌊bandLow X⌋₊, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
  rw [Finset.sum_sdiff_eq_sub hs] at hc
  unfold bandLoss
  linarith only [band_sqrt_mass hX hL, hu, hc]

private theorem band_tail {X : ℝ} (hX : 4 ≤ X) (hL : 2 ≤ Real.log X) :
    (∑ p ∈ colemanBand X \ primeBand X, (1 : ℝ) / (p : ℝ)) ≤ bandLoss := by
  have hhalf : X / 2 ≤ X := by linarith only [hX]
  have hsub : colemanBand X \ primeBand X ⊆
      Nat.primesLE ⌊X⌋₊ \ Nat.primesLE ⌊Real.sqrt X⌋₊ := by
    intro p hp
    obtain ⟨hp', hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpc, hpy⟩ := Finset.mem_filter.mp hp'
    exact Finset.mem_sdiff.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hhalf) hpc,
      fun hps => hnot (Finset.mem_filter.mpr ⟨hps, hpy⟩)⟩
  have hs : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [hX]))
  have hu := (abs_le.mp (band_mertens (x := X) (by linarith only [hX])
    (by linarith only [hL]))).2
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊ \ Nat.primesLE ⌊Real.sqrt X⌋₊, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ bandLoss := by
      rw [Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hs))]
      unfold bandLoss
      linarith only [hu, band_sqrt_mass hX hL]

-- Coleman at scale X suffices for every frequency up to X^2, including zero.
set_option maxHeartbeats 1200000 in
theorem band_cancel :
    ∃ C : ℝ, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1 / 1000 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ t : ℝ, |t| ≤ X ^ 2 → ‖∑ p ∈ primeBand X, bandTerm χ t p‖ ≤ C := by
  obtain ⟨B, _, hB⟩ := Conjectures.Erdos.EpsColemanVkPrimeSum
  refine ⟨B + bandLoss, ?_⟩
  filter_upwards [hB, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with X hcol hX hL
  intro q hq hqX χ hχ t ht
  have hx : 0 < X := by linarith only [hX]
  have hl : 1 ≤ Real.log X := by linarith only [hL]
  have hbig : X ≤ 2 * X ^ 2 := by nlinarith only [hX, sq_nonneg (X - 1)]
  have hq' : (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ) := by
    calc
      _ ≤ (Real.log X) ^ (1 / 1000 : ℝ) := hqX
      _ ≤ (Real.log X) ^ (1 / 125 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (zero_le_one.trans hl) (Real.log_le_log hx hbig) (by norm_num)
  have hfull : ‖∑ p ∈ colemanBand X, bandTerm χ t p‖ ≤ B := by
    refine le_trans (le_of_eq ?_) (hcol q hq hq' χ t ht (Or.inl hχ))
    apply congrArg (fun z : ℂ => ‖z‖)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    unfold colemanBand bandLow
    constructor
    · intro hp
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp hp)
    · intro hp
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp hp)
  have hsqrt : Real.sqrt X ≤ X / 2 := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ X / 2)).mpr
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hX)]
  have hsub : primeBand X ⊆ colemanBand X := by
    intro p hp
    obtain ⟨hps, hpy⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hsqrt) hps, hpy⟩
  have htail : ‖∑ p ∈ colemanBand X \ primeBand X, bandTerm χ t p‖ ≤ bandLoss := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) (band_tail hX hL))
    intro p _
    rw [bandTerm, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (Nat.cast_nonneg p)
  have he : (∑ p ∈ primeBand X, bandTerm χ t p) =
      (∑ p ∈ colemanBand X, bandTerm χ t p) -
        ∑ p ∈ colemanBand X \ primeBand X, bandTerm χ t p := by
    rw [Finset.sum_sdiff_eq_sub hsub, sub_sub_cancel]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hfull htail)

set_option maxHeartbeats 1200000 in
theorem band_distance : ∀ᶠ X : ℝ in Filter.atTop,
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1 / 1000 : ℝ) →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    ∀ W : ℝ, Real.sqrt X ≤ W →
    ∀ f : ℕ → ℂ, (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt X → f p = χ (p : ZMod q)) →
    ∀ t : ℝ, |t| ≤ X ^ 2 → Real.log (Real.log X) / 8 ≤
      ∑ p ∈ Nat.primesLE ⌊W⌋₊,
        (1 - (f p * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) / (p : ℝ) := by
  obtain ⟨C, hC⟩ := band_cancel
  have hll : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hC, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    hll.eventually (eventually_ge_atTop (8 * (bandLoss + C)))] with X hc hX hL hcut
  change 8 * (bandLoss + C) ≤ Real.log (Real.log X) at hcut
  intro q hq hqX χ hχ W hW f hf hagree t ht
  have hre := (Complex.re_le_norm _).trans (hc q hq hqX χ hχ t ht)
  let d : ℕ → ℝ := fun p =>
    (1 - (f p * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) / (p : ℝ)
  have hsub : primeBand X ⊆ Nat.primesLE ⌊W⌋₊ := by
    intro p hp
    exact Nat.primesLE_mono (Nat.floor_mono hW) (Finset.mem_filter.mp hp).1
  calc
    Real.log (Real.log X) / 8 ≤ (∑ p ∈ primeBand X, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ primeBand X, bandTerm χ t p).re := by
      linarith only [band_mass hX hL, hre, hcut]
    _ = ∑ p ∈ primeBand X, d p := by
      rw [Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hps := (Finset.mem_filter.mp hp).1
      have hple : (p : ℝ) ≤ Real.sqrt X :=
        (Nat.le_floor_iff (Real.sqrt_nonneg X)).mp (Nat.le_of_mem_primesLE hps)
      dsimp only [d]
      rw [hagree p (Nat.prime_of_mem_primesLE hps) hple, bandTerm,
        Complex.div_natCast_re, sub_div]
    _ ≤ ∑ p ∈ Nat.primesLE ⌊W⌋₊, d p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro p hp _
      dsimp only [d]
      apply div_nonneg _ (Nat.cast_nonneg p)
      apply sub_nonneg.mpr
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hf p (Nat.prime_of_mem_primesLE hp).pos

end SmoothNonprincipalAux

namespace SmoothNonprincipalAux

private theorem logs {L l : ℝ} (hL : 4 ≤ L) (hl : L / 2 ≤ l) :
    L ^ (1 / 100 : ℝ) ≤ l ^ (1 / 4 : ℝ) := by
  have h1 : 1 ≤ l := by linarith
  have h2 : L ≤ l ^ 2 := by nlinarith [sq_nonneg (l - 2)]
  calc
    _ ≤ (l ^ 2) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by linarith) h2 (by norm_num)
    _ = l ^ (2 * (1 / 100) : ℝ) := by
      rw [Real.rpow_mul (by linarith : 0 ≤ l), Real.rpow_two]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

set_option maxHeartbeats 1200000 in
theorem twisted_mean :
    ∃ A : ℝ, 0 < A ∧ ∀ X Z : ℝ, 4 ≤ Real.log X → 100 ≤ Z →
    Real.log X / 2 ≤ Real.log Z → 3 * Z ≤ X ^ 2 →
    ∀ f : ℕ → ℂ, good f →
    (∀ W : ℝ, Z ≤ W → W ≤ 2 * Z → ∀ t : ℝ, |t| ≤ X ^ 2 →
      Real.log (Real.log X) / 8 ≤ ∑ p ∈ Nat.primesLE ⌊W⌋₊,
        (1 - (f p * phase t p).re) / (p : ℝ)) →
    ∀ s : ℝ, |s| ≤ Z →
    ‖((1 / Z : ℝ) : ℂ) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, f n * phase s n‖ ≤
        A * (1 / (Real.log X) ^ (1 / 100 : ℝ)) + 1 / Z := by
  obtain ⟨B, hB, hb⟩ := Conjectures.Erdos.EpsMrtHalaszBound
  refine ⟨6 * B, by positivity, ?_⟩
  intro X Z hL hZ hZL hZX f hf hd s hs
  let g := fun n => f n * phase s n
  have hg : good g := hf.twist s
  have hpos : 0 < Real.log X := by linarith
  let δ := 1 / (Real.log X) ^ (1 / 100 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hp : ∀ W : ℝ, Z ≤ W → W ≤ 2 * Z →
      ‖∑ n ∈ Finset.Icc 1 ⌊W⌋₊, g n‖ ≤ W * (B * (δ + δ)) := by
    intro W hlo hhi
    have hw : 10 ≤ W := by linarith
    let S := {v : ℝ | ∃ t : ℝ, |t| ≤ W ∧
      v = ∑ p ∈ Nat.primesLE ⌊W⌋₊, (1 - (g p * star (phase t p)).re) / (p : ℝ)}
    have hne : S.Nonempty := by
      refine ⟨_, 0, ?_, rfl⟩
      rw [abs_zero]
      linarith
    have hM : Real.log (Real.log X) / 8 ≤ sInf S := by
      apply le_csInf hne
      rintro v ⟨t, ht, rfl⟩
      have hst : |s - t| ≤ X ^ 2 := by
        have ht' := abs_sub_le s 0 t
        rw [sub_zero, zero_sub, abs_neg] at ht'
        linarith only [ht', hs, ht, hhi, hZX]
      simpa only [g, mul_assoc, phase_sub] using hd W hlo hhi (s - t) hst
    have h1 : Real.exp (-sInf S / 4) ≤ δ := by
      unfold δ
      rw [Real.rpow_def_of_pos hpos, one_div, ← Real.exp_neg, Real.exp_le_exp]
      have hll := Real.log_nonneg (by linarith : 1 ≤ Real.log X)
      linarith
    have h2 : 1 / (Real.log W) ^ (1 / 4 : ℝ) ≤ δ := by
      apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos _)
      exact logs hL (hZL.trans (Real.log_le_log (by linarith : 0 < Z) hlo))
    calc
      _ ≤ B * W * (Real.exp (-sInf S / 4) + 1 / (Real.log W) ^ (1 / 4 : ℝ)) :=
        hb W hw g hg.1 hg.2.1 hg.2.2
      _ ≤ B * W * (δ + δ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (mul_nonneg hB.le (by linarith))
      _ = _ := by ring
  refine (closed_of_prefix g Z (B * (δ + δ)) hZ (by positivity) hg.2.1 hp).trans ?_
  change 3 * (B * (δ + δ)) + 1 / Z ≤ 6 * B * δ + 1 / Z
  exact le_of_eq (by ring)

end SmoothNonprincipalAux

namespace SmoothNonprincipalAux

open MeasureTheory Filter

private theorem integrate_excess (f : ℕ → ℂ) (Z H c R : ℝ) (hz : 0 < Z)
    (h : (∫ t in Z..2 * Z, max (‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, f n‖ - c) 0) ≤ R) :
    (∫ t in Z..2 * Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, f n‖) ≤ R + Z * c := by
  have hz2 : Z ≤ 2 * Z := by linarith
  have hi := excess_integrable f H c hz2
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume Z (2 * Z) := intervalIntegrable_const
  calc
    _ ≤ ∫ t in Z..2 * Z, max (‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, f n‖ - c) 0 + c := by
      apply intervalIntegral.integral_mono hz2 (shortWin_integrable f H hz2) (hi.add hc)
      intro t
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const,
        smul_eq_mul, show 2 * Z - Z = Z by ring]
      exact add_le_add h le_rfl

set_option maxHeartbeats 1600000 in
theorem uniform_twisted :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    ∀ f : ℕ → ℂ, good f →
    (∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt X → f p = χ (p : ZMod q)) →
    (∫ t in Z..2 * Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, f n‖) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ) := by
  obtain ⟨B, hB, hv⟩ := variance_to_mean
  obtain ⟨A, hA, ht⟩ := twisted_mean
  obtain ⟨D, hD, hr⟩ := rates
  refine ⟨B * D + (A + 1), by positivity, ?_⟩
  filter_upwards [band_distance, hr,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4)] with X hd hrX hX
  intro Z H hz hb hh hu q hq hqH χ hχ f hf he
  obtain ⟨hHZ, hlH, hrate, hsmall, hxrate, hroot, hbig, hlo, _⟩ := hrX Z H hz hb hh hu
  have hH : 0 < H := by linarith
  have hZ := hh.trans hHZ
  obtain ⟨t, htZ, herr⟩ := hv Z H hh hHZ f hf.1 hf.2.1 hf.2.2
  let m := ‖((1 / Z : ℝ) : ℂ) * ∑ n ∈ Finset.Icc (max 1 ⌈Z⌉₊) ⌊2 * Z⌋₊, f n * phase (-t) n‖
  let d := (Real.log H) ^ (-4/5 : ℝ)
  have hm : m ≤ (A + 1) * d := by
    have hmean := ht X Z hX hZ hlo hbig f hf
      (fun W hW _ => hd q hq (hqH.trans hu) χ hχ W (hroot.trans hW) f hf.2.1 he)
      (-t) (by rwa [abs_neg])
    have h₁ : 1 / Z ≤ d := (div_le_div_of_nonneg_right (by linarith : 1 ≤ H) hz.le).trans hsmall
    rw [add_mul, one_mul]
    exact hmean.trans (add_le_add (mul_le_mul_of_nonneg_left hxrate hA.le) h₁)
  calc
    _ ≤ B * Z * H * (Real.log (Real.log H) / Real.log H +
          1 / (Real.log Z) ^ (1 / 100 : ℝ)) + Z * (H * m) :=
      integrate_excess f Z H (H * m) _ hz herr
    _ ≤ B * Z * H * (D * d) + Z * (H * ((A + 1) * d)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hrate (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hH.le) hz.le)
    _ = _ := by unfold d; ring

theorem center_complex (a b : ℕ → ℂ) (Z H s K : ℝ) (hz : 0 < Z) (hs : |s| ≤ 1)
    (ha : (∫ t in Z..2 * Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖) ≤ K)
    (hb : (∫ t in Z..2 * Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, b n‖) ≤ K) :
    (∫ t in Z..2 * Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, (a n - (s : ℂ) * b n)‖) ≤ 2 * K := by
  have h : Z ≤ 2 * Z := by linarith
  have hi := shortWin_integrable a H h
  have hj := shortWin_integrable b H h
  calc
    _ ≤ ∫ t in Z..2 * Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖ +
          ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, b n‖ := by
      apply intervalIntegral.integral_mono h
        (shortWin_integrable (fun n => a n - (s : ℂ) * b n) H h) (hi.add hj)
      intro t
      change ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, (a n - (s : ℂ) * b n)‖ ≤
        ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖ + ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, b n‖
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
    _ ≤ _ := by rw [intervalIntegral.integral_add hi hj, two_mul K]; exact add_le_add ha hb

end SmoothNonprincipalAux

set_option maxHeartbeats 2400000 in
theorem Conjectures.Erdos.SmoothTriplesNonprincipalSmoothShortMeanPrimeBand : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let a : ℕ → ℂ := fun n => ((f n - s : ℝ) : ℂ) * χ (n : ZMod q)
    (∫ t in Z..2*Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ)) := by
  classical
  obtain ⟨C, hC, hc⟩ := SmoothNonprincipalAux.uniform_twisted
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hc] with X hX
  intro Z H hz hb hh hu q hq hqH χ hχ
  let b : ℕ → ℂ := fun n => χ (n : ZMod q)
  let a : ℕ → ℂ := fun n => (SmoothNonprincipalAux.sm X n : ℂ) * b n
  have hg : SmoothNonprincipalAux.good b := SmoothNonprincipalAux.character_good χ
  have h := hX Z H hz hb hh hu q hq hqH χ hχ
  have h₁ := h a (hg.mask X) (by
    intro p hp hpx
    simp [a, b, SmoothNonprincipalAux.sm_small X p hp.pos hpx])
  have h₂ := h b hg (fun _ _ _ => rfl)
  have h₃ := SmoothNonprincipalAux.center_complex a b Z H (1 - Real.log 2) _ hz SmoothNonprincipalAux.center_size h₁ h₂
  simp only [a, b, SmoothNonprincipalAux.sm, ← sub_mul, ← Complex.ofReal_sub] at h₃
  simpa only [mul_assoc] using h₃
