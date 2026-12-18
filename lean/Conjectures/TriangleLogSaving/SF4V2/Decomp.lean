import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.SF4V2.Variance

namespace Conjectures.TriangleLogSaving.SF4V2

open Finset Real MeasureTheory

noncomputable section

/-- Exact numerator of `U(a, h, Y, y)` in `SF4V2`. -/
def sf4NumU (Φ : ℝ → ℝ) (a : ℕ) (h Y y : ℝ) : ℂ :=
  ∑' q : ℕ, if q = 0 then (0 : ℂ) else ((sf4V a q - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y (q : ℝ)

/-- Exact `U(a, h, Y, y)` in `SF4V2`. -/
def sf4U (Φ : ℝ → ℝ) (a : ℕ) (h Y y : ℝ) : ℂ :=
  sf4NumU Φ a h Y y / (((a : ℝ) * sf4H a h y : ℝ) : ℂ)

/-- Exact numerator of `T(a, D, h, Y, y)` in `SF4V2`. -/
def sf4NumT (Φ : ℝ → ℝ) (a D : ℕ) (h Y y : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h ^ (51 / 100 : ℝ)⌋₊,
    let M := d * r ^ 2
    ((sf4C a d * sf4Mu r : ℝ) : ℂ) * ∑' q : ℤ,
      (((if (M : ℤ) ∣ q then 1 else 0) - 1 / (M : ℝ) : ℝ) : ℂ) * sf4K Φ a h Y y (q : ℝ)

/-- Exact `T(a, D, h, Y, y)` in `SF4V2`. -/
def sf4T (Φ : ℝ → ℝ) (a D : ℕ) (h Y y : ℝ) : ℂ :=
  sf4NumT Φ a D h Y y / (((a : ℝ) * sf4H a h y : ℝ) : ℂ)

/-- Fiber sum `S_d(y) = ∑_{n ≥ 1} μ(n)^2 * k(a, h, Y, y, d * n)`. -/
def sf4Sd (Φ : ℝ → ℝ) (a : ℕ) (h Y y : ℝ) (d : ℕ) : ℂ :=
  ∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)

/-- Measurability of `y ↦ sf4K Φ a h Y y q`. -/
lemma sf4K_measurable {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (a : ℕ) (h Y q : ℝ) :
    Measurable (fun y : ℝ => sf4K Φ a h Y y q) := by
  unfold sf4K sf4H
  exact (sf4F_continuous hΦ hsupp).measurable.comp
    (((measurable_const.div measurable_id).sub measurable_const).div
      (measurable_const.div (measurable_id.pow_const 2)))

/-- Helper: uniform summable bound on `q^3 * ‖sf4K Φ a h Y y (q+1)‖` over `y ∈ [1, 3/2]`. -/
private lemma sf4K_cube_uniform_bound {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a : ℕ} (ha : 1 ≤ a) {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      Summable (fun q : ℕ => ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) ∧
      (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) ≤ M := by
  obtain ⟨C6, hC6, hb6⟩ := sf4F_decay hΦ hsupp 6
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let Xmax : ℝ := (a : ℝ) * Y
  let Hmax : ℝ := (a : ℝ) * h
  have hXmax : 0 < Xmax := mul_pos ha0 hY
  have hHmax : 0 < Hmax := mul_pos ha0 hh
  let Q₀ : ℕ := ⌈2 * Xmax⌉₊ + 1
  -- Uniform majorant independent of `y ∈ [1, 3/2]`:
  let maj : ℕ → ℝ := fun q =>
    if q + 1 ≤ Q₀ then ((Q₀ : ℝ) ^ 3 * C6)
    else C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3
  have hmaj_sum : Summable maj := by
    have htail : Summable (fun q : ℕ => C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3) := by
      have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
      exact (h1.mul_left (C6 * (2 * Hmax) ^ 6)).congr (fun q => by rw [div_eq_mul_inv])
    have hfin : Summable (fun q : ℕ => if q + 1 ≤ Q₀ then ((Q₀ : ℝ) ^ 3 * C6) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range Q₀) (fun q hq => by
        have : ¬ (q + 1 ≤ Q₀) := by simp only [Finset.mem_range] at hq; omega
        exact ite_eq_right this)
    refine Summable.of_nonneg_of_le (fun q => by unfold maj; split_ifs <;> positivity) (fun q => ?_) (hfin.add htail)
    unfold maj
    split_ifs <;> linarith [show 0 ≤ C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3 by positivity]
  refine ⟨∑' q : ℕ, maj q, tsum_nonneg (fun q => by unfold maj; split_ifs <;> positivity), ?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
  have hHy_le : sf4H a h y ≤ Hmax := by unfold sf4H Hmax; exact div_le_self (by positivity) (by nlinarith [hy.1])
  have hx_le : (a : ℝ) * Y / y ≤ Xmax := div_le_self (by positivity) hy.1
  have hdom : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ ≤ maj q := by
    intro q
    unfold maj
    split_ifs with hq
    · have hq3 : ((q + 1 : ℕ) : ℝ) ^ 3 ≤ (Q₀ : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq) 3
      have hF : ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ ≤ C6 :=
        (hb6 _).trans (div_le_self hC6.le (one_le_pow₀ (by linarith [abs_nonneg (((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y)])))
      exact mul_le_mul hq3 hF (norm_nonneg _) (by positivity)
    · have hq_gt : 2 * Xmax ≤ ((q + 1 : ℕ) : ℝ) := by
        have h1 : Q₀ ≤ q + 1 := by omega
        have h2 : (Q₀ : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : 2 * Xmax ≤ (⌈2 * Xmax⌉₊ : ℝ) := Nat.le_ceil _
        unfold Q₀ at h2; push_cast at h2 ⊢; linarith only [h2, h3]
      have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hdiff : ((q + 1 : ℕ) : ℝ) / (2 * Hmax) ≤
          |((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y| := by
        rw [abs_div, abs_of_pos hHy0, abs_sub_comm, abs_of_nonneg (by linarith)]
        calc ((q + 1 : ℕ) : ℝ) / (2 * Hmax) = (((q + 1 : ℕ) : ℝ) / 2) / Hmax := by ring
          _ ≤ (((q + 1 : ℕ) : ℝ) - (a : ℝ) * Y / y) / Hmax :=
              div_le_div_of_nonneg_right (by linarith) hHmax.le
          _ ≤ (((q + 1 : ℕ) : ℝ) - (a : ℝ) * Y / y) / sf4H a h y :=
              div_le_div_of_nonneg_left (by linarith) hHy0 hHy_le
      have hpow : (((q + 1 : ℕ) : ℝ) / (2 * Hmax)) ^ 6 ≤
          (1 + |((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y|) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      have hF : ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ ≤ C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 6 := by
        calc ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
            ≤ C6 / (1 + |((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y|) ^ 6 := hb6 _
          _ ≤ C6 / (((q + 1 : ℕ) : ℝ) / (2 * Hmax)) ^ 6 :=
              div_le_div_of_nonneg_left hC6.le (by positivity) hpow
          _ = C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 6 := by field_simp [hqpos.ne', hHmax.ne']
      calc ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
          ≤ ((q + 1 : ℕ) : ℝ) ^ 3 * (C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
        _ = C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3 := by field_simp [hqpos.ne']
  have hsum : Summable (fun q : ℕ => ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom hmaj_sum
  exact ⟨hsum, hsum.tsum_le_tsum hdom hmaj_sum⟩

/-- Integrability of `err y = W y * ‖U a h Y y - T a D h Y y‖ ^ 2` on `ℝ`. -/
lemma sf4_integrable_err {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hsuppΦ : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hsuppW : ∀ x : ℝ, (x ∉ Set.Ioo (1 : ℝ) (3 / 2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1)
    {a D : ℕ} (ha : 1 ≤ a) {h Y : ℝ} (hh : 2 ≤ h) (hY : 0 < Y) :
    MeasureTheory.Integrable (fun y : ℝ => W y * ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hh0 : 0 < h := by linarith
  -- Measurability of `err` on `ℝ`:
  have hDen_meas : Measurable (fun y : ℝ => (((a : ℝ) * sf4H a h y : ℝ) : ℂ)) := by
    unfold sf4H
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_const.div (measurable_id.pow_const 2)))
  have hNumU_meas : Measurable (sf4NumU Φ a h Y) := by
    have hterm : ∀ q : ℕ, Measurable (fun y : ℝ =>
        if q = 0 then (0 : ℂ) else ((sf4V a q - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
      intro q
      by_cases hq : q = 0
      · simp only [hq, ite_true]; exact measurable_const
      · simp only [hq, ite_false]
        exact measurable_const.mul (sf4K_measurable hΦ hsuppΦ a h Y (q : ℝ))
    exact Measurable.tsum hterm
  have hU_meas : Measurable (sf4U Φ a h Y) := hNumU_meas.div hDen_meas
  have hNumT_meas : Measurable (sf4NumT Φ a D h Y) := by
    unfold sf4NumT
    refine Finset.measurable_sum _ (fun d _ => Finset.measurable_sum _ (fun r _ => ?_))
    have hterm : ∀ q : ℤ, Measurable (fun y : ℝ =>
        (((if ((d * r ^ 2 : ℕ) : ℤ) ∣ q then 1 else 0) - 1 / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) *
          sf4K Φ a h Y y (q : ℝ)) := fun q =>
      measurable_const.mul (sf4K_measurable hΦ hsuppΦ a h Y (q : ℝ))
    exact measurable_const.mul (Measurable.tsum hterm)
  have hT_meas : Measurable (sf4T Φ a D h Y) := hNumT_meas.div hDen_meas
  have herr_meas : Measurable (fun y : ℝ => W y * ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2) :=
    (hW 0).continuous.measurable.mul ((hU_meas.sub hT_meas).norm.pow_const 2)
  -- Uniform bound on `y ∈ [1, 3/2]`:
  obtain ⟨M3, hM3, hcube⟩ := sf4K_cube_uniform_bound hΦ hsuppΦ ha hh0 hY
  obtain ⟨C2, hC2, hb2⟩ := sf4F_decay hΦ hsuppΦ 2
  let M_int : ℝ := (1 + |sf4M a|) * M3
  -- Uniform bound on `∑' q : ℤ, ‖sf4K Φ a h Y y q‖` for `y ∈ [1, 3/2]`:
  let Qz : ℕ := ⌈2 * ((a : ℝ) * Y)⌉₊ + 1
  let majZ : ℤ → ℝ := fun q =>
    if |((q : ℝ))| ≤ (Qz : ℝ) then C2 else C2 * (2 * ((a : ℝ) * h)) ^ 2 / (q : ℝ) ^ 2
  have hmajZ_sum : Summable majZ := by
    have htail : Summable (fun q : ℤ => if q = 0 then (0 : ℝ) else C2 * (2 * ((a : ℝ) * h)) ^ 2 / (q : ℝ) ^ 2) := by
      have h1 : Summable (fun q : ℤ => |(q : ℝ)| ^ (-(2 : ℝ))) :=
        Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_nonneg_of_le (fun q => by split_ifs <;> positivity) (fun q => ?_)
        (h1.mul_left (C2 * (2 * ((a : ℝ) * h)) ^ 2))
      split_ifs with hq
      · positivity
      · rw [Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, div_eq_mul_inv]
    have hfin : Summable (fun q : ℤ => if |(q : ℝ)| ≤ (Qz : ℝ) then C2 else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(Qz : ℤ)) (Qz : ℤ)) (fun q hq => by
        have hnot : ¬ |(q : ℝ)| ≤ (Qz : ℝ) := by
          intro hle
          have h1 := abs_le.mp hle
          have hlo : -(Qz : ℤ) ≤ q := by exact_mod_cast (by push_cast; linarith : ((-(Qz : ℤ) : ℤ) : ℝ) ≤ (q : ℝ))
          have hhi : q ≤ (Qz : ℤ) := by exact_mod_cast h1.2
          exact hq (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
        exact ite_eq_right hnot)
    refine Summable.of_nonneg_of_le (fun q => by unfold majZ; split_ifs <;> positivity) (fun q => ?_) (hfin.add htail)
    unfold majZ
    by_cases h1 : |(q : ℝ)| ≤ (Qz : ℝ)
    · simp only [h1, ite_true]
      have hnn : 0 ≤ (if q = 0 then (0 : ℝ) else C2 * (2 * ((a : ℝ) * h)) ^ 2 / (q : ℝ) ^ 2) := by
        split_ifs <;> positivity
      linarith only [hnn]
    · simp only [h1, ite_false, zero_add]
      have hq0 : q ≠ 0 := by
        intro h0; subst h0; exact h1 (by simp)
      simp only [hq0, ite_false, le_rfl]
  have hK_Z_bd : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      Summable (fun q : ℤ => ‖sf4K Φ a h Y y (q : ℝ)‖) ∧
      (∑' q : ℤ, ‖sf4K Φ a h Y y (q : ℝ)‖) ≤ ∑' q : ℤ, majZ q := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
    have hHy_le : sf4H a h y ≤ (a : ℝ) * h := by unfold sf4H; exact div_le_self (by positivity) (by nlinarith [hy.1])
    have hx_le : (a : ℝ) * Y / y ≤ (a : ℝ) * Y := div_le_self (by positivity) hy.1
    have hdom : ∀ q : ℤ, ‖sf4K Φ a h Y y (q : ℝ)‖ ≤ majZ q := by
      intro q
      unfold majZ
      split_ifs with hq
      · exact (hb2 _).trans (div_le_self hC2.le (one_le_pow₀ (by linarith [abs_nonneg (((a : ℝ) * Y / y - (q : ℝ)) / sf4H a h y)])))
      · push Not at hq
        have h2x : 2 * ((a : ℝ) * Y) ≤ |(q : ℝ)| := by
          have h1 : 2 * ((a : ℝ) * Y) ≤ (⌈2 * ((a : ℝ) * Y)⌉₊ : ℝ) := Nat.le_ceil _
          unfold Qz at hq; push_cast at hq; linarith
        have hqpos : 0 < |(q : ℝ)| := by linarith [show 0 < 2 * ((a : ℝ) * Y) by positivity]
        have hdist : |(q : ℝ)| / 2 ≤ |(a : ℝ) * Y / y - (q : ℝ)| := by
          have htri : |(q : ℝ)| - |(a : ℝ) * Y / y| ≤ |(a : ℝ) * Y / y - (q : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (q : ℝ) ((a : ℝ) * Y / y)
            rwa [abs_sub_comm] at this
          rw [abs_of_pos (show 0 < (a : ℝ) * Y / y by positivity)] at htri
          linarith only [htri, hx_le, h2x]
        have harg : |(q : ℝ)| / (2 * ((a : ℝ) * h)) ≤ |((a : ℝ) * Y / y - (q : ℝ)) / sf4H a h y| := by
          rw [abs_div, abs_of_pos hHy0]
          calc |(q : ℝ)| / (2 * ((a : ℝ) * h)) = (|(q : ℝ)| / 2) / ((a : ℝ) * h) := by ring
            _ ≤ |(a : ℝ) * Y / y - (q : ℝ)| / ((a : ℝ) * h) := div_le_div_of_nonneg_right hdist (by positivity)
            _ ≤ |(a : ℝ) * Y / y - (q : ℝ)| / sf4H a h y := div_le_div_of_nonneg_left (abs_nonneg _) hHy0 hHy_le
        calc ‖sf4K Φ a h Y y (q : ℝ)‖ ≤ C2 / (1 + |((a : ℝ) * Y / y - (q : ℝ)) / sf4H a h y|) ^ 2 := hb2 _
          _ ≤ C2 / (|(q : ℝ)| / (2 * ((a : ℝ) * h))) ^ 2 :=
              div_le_div_of_nonneg_left hC2.le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          _ = C2 * (2 * ((a : ℝ) * h)) ^ 2 / (q : ℝ) ^ 2 := by
              rw [div_pow, sq_abs]; field_simp [hqpos.ne', (show (2 : ℝ) * ((a : ℝ) * h) ≠ 0 by positivity)]
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hmajZ_sum
    exact ⟨hs, hs.tsum_le_tsum hdom hmajZ_sum⟩
  let M_T : ℝ := (∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h ^ (51 / 100 : ℝ)⌋₊, |sf4C a d * sf4Mu r| * 2) *
    (∑' q : ℤ, majZ q)
  let M_all : ℝ := (9 / (4 * (a : ℝ) ^ 2 * h) * (M_int + M_T)) ^ 2
  have hdom_int : Integrable (Set.indicator (Set.Icc (1 : ℝ) (3 / 2)) (fun _ => M_all)) :=
    integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine hdom_int.mono' herr_meas.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hsuppW y).2.1 (sq_nonneg _))]
  by_cases hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)
  · rw [Set.indicator_of_mem hy]
    have hW1 : W y ≤ 1 := (hsuppW y).2.2
    have hden_ge : (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h ≤ ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ := by
      have hy0_pos : 0 < y := by linarith only [hy.1]
      have hpos_den : 0 < (a : ℝ) * sf4H a h y := by unfold sf4H; positivity
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_den]
      unfold sf4H
      have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith only [hy.1, hy.2]
      have hy0 : 0 < y ^ 2 := sq_pos_of_pos hy0_pos
      rw [mul_div_assoc', le_div_iff₀ hy0]
      have hmul : (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h * y ^ 2 ≤ (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h * (9 / 4) :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith only [hmul, show (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h * (9 / 4) = (a : ℝ) * ((a : ℝ) * h) by ring]
    have hU_bd : ‖sf4NumU Φ a h Y y‖ ≤ M_int := by
      unfold sf4NumU
      have hzero_add : (∑' q : ℕ, if q = 0 then (0 : ℂ) else ((sf4V a q - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y (q : ℝ)) =
          ∑' q : ℕ, ((sf4V a (q + 1) - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ) := by
        have hsum_full : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else ((sf4V a q - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
          rw [← summable_nat_add_iff 1]
          exact (sf4K_weighted_summable hΦ hsuppΦ ha hh0 (Y := Y) hy).of_norm.congr (fun q => by simp)
        rw [hsum_full.tsum_eq_zero_add]
        simp
      rw [hzero_add]
      have hterm : ∀ q : ℕ, ‖((sf4V a (q + 1) - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ ≤
          (1 + |sf4M a|) * (((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by
        intro q
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hv : |sf4V a (q + 1)| ≤ ((q + 1 : ℕ) : ℝ) ^ 3 := by
          rw [abs_of_nonneg (sf4V_nonneg a (q + 1))]
          have h1 : sf4V a (q + 1) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := sf4V_le_sq a (q + 1)
          have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
          exact h1.trans (pow_le_pow_right₀ hq1 (by norm_num))
        have h1q3 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos q)
        have hcoef : |sf4V a (q + 1) - sf4M a| ≤ (1 + |sf4M a|) * ((q + 1 : ℕ) : ℝ) ^ 3 := by
          have := (abs_sub (sf4V a (q + 1)) (sf4M a)).trans (add_le_add hv le_rfl)
          nlinarith [abs_nonneg (sf4M a)]
        calc |sf4V a (q + 1) - sf4M a| * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
            ≤ ((1 + |sf4M a|) * ((q + 1 : ℕ) : ℝ) ^ 3) * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ :=
              mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
          _ = _ := by ring
      have hsum_w := sf4K_weighted_summable hΦ hsuppΦ ha hh0 (Y := Y) hy
      calc ‖∑' q : ℕ, ((sf4V a (q + 1) - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
          ≤ ∑' q : ℕ, ‖((sf4V a (q + 1) - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ :=
            norm_tsum_le_tsum_norm hsum_w
        _ ≤ ∑' q : ℕ, (1 + |sf4M a|) * (((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) :=
            hsum_w.tsum_le_tsum hterm ((hcube y hy).1.mul_left _)
        _ = (1 + |sf4M a|) * ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ := tsum_mul_left
        _ ≤ M_int := mul_le_mul_of_nonneg_left (hcube y hy).2 (by positivity)
    have hT_bd : ‖sf4NumT Φ a D h Y y‖ ≤ M_T := by
      unfold sf4NumT M_T
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hM1 : (1 : ℝ) ≤ ((d * r ^ 2 : ℕ) : ℝ) := by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        exact_mod_cast (show 1 ≤ d * r ^ 2 by nlinarith)
      have hterm : ∀ q : ℤ, ‖(((if ((d * r ^ 2 : ℕ) : ℤ) ∣ q then 1 else 0) - 1 / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) *
          sf4K Φ a h Y y (q : ℝ)‖ ≤ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by
        intro q
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : |if ((d * r ^ 2 : ℕ) : ℤ) ∣ q then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |1 / ((d * r ^ 2 : ℕ) : ℝ)| ≤ 1 := by
          rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ hM1 (by positivity)
        exact (abs_sub _ _).trans (by linarith)
      have hsum_q : Summable (fun q : ℤ => ‖(((if ((d * r ^ 2 : ℕ) : ℤ) ∣ q then 1 else 0) - 1 / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) *
          sf4K Φ a h Y y (q : ℝ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ((hK_Z_bd y hy).1.mul_left 2)
      calc ‖∑' q : ℤ, _‖ ≤ ∑' q : ℤ, ‖(((if ((d * r ^ 2 : ℕ) : ℤ) ∣ q then 1 else 0) - 1 / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) *
              sf4K Φ a h Y y (q : ℝ)‖ := norm_tsum_le_tsum_norm hsum_q
        _ ≤ ∑' q : ℤ, 2 * ‖sf4K Φ a h Y y (q : ℝ)‖ := hsum_q.tsum_le_tsum hterm ((hK_Z_bd y hy).1.mul_left 2)
        _ = 2 * ∑' q : ℤ, ‖sf4K Φ a h Y y (q : ℝ)‖ := tsum_mul_left
        _ ≤ 2 * ∑' q : ℤ, majZ q := mul_le_mul_of_nonneg_left (hK_Z_bd y hy).2 (by norm_num)
    have hdiff_bd : ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ≤ 9 / (4 * (a : ℝ) ^ 2 * h) * (M_int + M_T) := by
      unfold sf4U sf4T
      rw [← sub_div, norm_div]
      have hnum : ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ ≤ M_int + M_T :=
        (norm_sub_le _ _).trans (add_le_add hU_bd hT_bd)
      calc ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ / ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖
          ≤ (M_int + M_T) / ((4 / 9 : ℝ) * (a : ℝ) ^ 2 * h) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden_ge
        _ = 9 / (4 * (a : ℝ) ^ 2 * h) * (M_int + M_T) := by field_simp [ha0.ne', hh0.ne']
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff_bd 2
    calc W y * ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2
        ≤ 1 * M_all := mul_le_mul hW1 hsq (sq_nonneg _) zero_le_one
      _ = M_all := one_mul _
  · rw [Set.indicator_of_notMem hy]
    have hnot : y ∉ Set.Ioo (1 : ℝ) (3 / 2) := fun h => hy ⟨h.1.le, h.2.le⟩
    rw [(hsuppW y).1 hnot, zero_mul]

/-- Fubini convolution identity on `ℕ × ℕ` for `∑_{q ≥ 1} v(a, q) k(q)`. -/
private lemma sf4_fubini_v {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a : ℕ} (ha : 1 ≤ a) {h Y y : ℝ} (hh : 0 < h) (hY : 0 < Y) (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    Summable (fun p : ℕ × ℕ =>
      ‖(sf4C a (p.1 + 1) : ℂ) * (((sf4Mu (p.2 + 1)) ^ 2 : ℝ) : ℂ) *
        sf4K Φ a h Y y (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ)‖) ∧
    Summable (fun d : ℕ => ‖(sf4C a (d + 1) : ℂ) * sf4Sd Φ a h Y y (d + 1)‖) ∧
    (∑' q : ℕ, if q = 0 then (0 : ℂ) else (sf4V a q : ℂ) * sf4K Φ a h Y y (q : ℝ)) =
      ∑' d : ℕ, (sf4C a (d + 1) : ℂ) * sf4Sd Φ a h Y y (d + 1) := by
  obtain ⟨M3, hM3, hcube⟩ := sf4K_cube_uniform_bound hΦ hsupp ha hh hY
  obtain ⟨hsum_q3, hle_q3⟩ := hcube y hy
  let f : ℕ × ℕ → ℂ := fun p =>
    (sf4C a (p.1 + 1) : ℂ) * (((sf4Mu (p.2 + 1)) ^ 2 : ℝ) : ℂ) *
      sf4K Φ a h Y y (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ)
  have hf_norm_sum : Summable (fun p : ℕ × ℕ => ‖f p‖) := by
    refine summable_of_sum_le (c := M3) (fun _ => norm_nonneg _) (fun s => ?_)
    let Qmax : ℕ := s.sup (fun p => (p.1 + 1) * (p.2 + 1))
    -- Group `p ∈ s` by fiber `q = (p.1 + 1) * (p.2 + 1) ∈ Icc 1 Qmax`!
    have hmap : ∀ p ∈ s, (p.1 + 1) * (p.2 + 1) ∈ Finset.Icc 1 Qmax := fun p hp =>
      Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), Finset.le_sup (f := fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) hp⟩
    have hfib : (∑ p ∈ s, ‖f p‖) =
        ∑ q ∈ Finset.Icc 1 Qmax, ∑ p ∈ s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q), ‖f p‖ :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    rw [hfib]
    have hper_q : ∀ q ∈ Finset.Icc 1 Qmax,
        (∑ p ∈ s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q), ‖f p‖) ≤
          (q : ℝ) ^ 3 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hcard : ((s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q)).card : ℝ) ≤ (q : ℝ) := by
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + 1) (s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 : (p₁.1 + 1) * (p₁.2 + 1) = q := (Finset.mem_filter.mp hp₁).2
          have h2 : (p₂.1 + 1) * (p₂.2 + 1) = q := (Finset.mem_filter.mp hp₂).2
          have h1' : p₁.1 = p₂.1 := by dsimp only at heq; omega
          have h2' : p₁.2 + 1 = p₂.2 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p₁.1) (by rw [h1, ← h2, h1'])
          exact Prod.ext h1' (by omega)
        have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 + 1) (s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q))
            (Finset.Icc 1 q) := by
          intro p hp
          have heq : (p.1 + 1) * (p.2 + 1) = q := (Finset.mem_filter.mp hp).2
          exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by nlinarith⟩
        have hle := Finset.card_le_card_of_injOn _ hmaps hinj
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
        exact_mod_cast hle
      have hterm : ∀ p ∈ s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q),
          ‖f p‖ ≤ (q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by
        intro p hp
        have heq : (p.1 + 1) * (p.2 + 1) = q := (Finset.mem_filter.mp hp).2
        unfold f
        rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (sf4Mu (p.2 + 1)))]
        have hc : |sf4C a (p.1 + 1)| ≤ (q : ℝ) ^ 2 := by
          refine (sf4C_abs_le_sq a (p.1 + 1)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
          exact_mod_cast (show p.1 + 1 ≤ q by nlinarith)
        have hmu : (sf4Mu (p.2 + 1)) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one (p.2 + 1)) 2
          rwa [sq_abs, one_pow] at this
        have hprod : |sf4C a (p.1 + 1)| * (sf4Mu (p.2 + 1)) ^ 2 ≤ (q : ℝ) ^ 2 := by
          nlinarith [abs_nonneg (sf4C a (p.1 + 1)), sq_nonneg (sf4Mu (p.2 + 1))]
        exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      calc (∑ p ∈ s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q), ‖f p‖)
          ≤ ∑ _p ∈ s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q), ((q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖) :=
            Finset.sum_le_sum hterm
        _ = ((s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q)).card : ℝ) * ((q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * ((q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (q : ℝ) ^ 3 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by ring
    have hsum_Icc : (∑ q ∈ Finset.Icc 1 Qmax, (q : ℝ) ^ 3 * ‖sf4K Φ a h Y y (q : ℝ)‖) =
        ∑ q ∈ Finset.range Qmax, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ := by
      have hset : Finset.Icc 1 Qmax = (Finset.range Qmax).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨q - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hset, Finset.sum_map]; rfl
    calc (∑ q ∈ Finset.Icc 1 Qmax, ∑ p ∈ s.filter (fun p => (p.1 + 1) * (p.2 + 1) = q), ‖f p‖)
        ≤ ∑ q ∈ Finset.Icc 1 Qmax, (q : ℝ) ^ 3 * ‖sf4K Φ a h Y y (q : ℝ)‖ := Finset.sum_le_sum hper_q
      _ = ∑ q ∈ Finset.range Qmax, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ := hsum_Icc
      _ ≤ ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ :=
          hsum_q3.sum_le_tsum (Finset.range Qmax) (fun _ _ => by positivity)
      _ ≤ M3 := hle_q3
  have hf_sum : Summable f := hf_norm_sum.of_norm
  have hrow_sum : ∀ d : ℕ, Summable (fun n : ℕ => ‖f (d, n)‖) := fun d =>
    hf_norm_sum.comp_injective (fun a b h => by cases h; rfl)
  have hd_norm_sum : Summable (fun d : ℕ => ‖(sf4C a (d + 1) : ℂ) * sf4Sd Φ a h Y y (d + 1)‖) := by
    have houter : Summable (fun d : ℕ => ∑' n : ℕ, ‖f (d, n)‖) := hf_norm_sum.prod
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) houter
    have hmul : (sf4C a (d + 1) : ℂ) * sf4Sd Φ a h Y y (d + 1) = ∑' n : ℕ, f (d, n) := by
      unfold sf4Sd f; rw [← tsum_mul_left]; refine tsum_congr (fun n => by ring)
    rw [hmul]
    exact norm_tsum_le_tsum_norm (hrow_sum d)
  refine ⟨hf_norm_sum, hd_norm_sum, ?_⟩
  -- Compute `∑' p, f p` in two ways: by rows (`∑' d, c(d+1) * S_{d+1}`) and by product fiber `q = (d+1)*(n+1) - 1`!
  have hway1 : (∑' p : ℕ × ℕ, f p) = ∑' d : ℕ, (sf4C a (d + 1) : ℂ) * sf4Sd Φ a h Y y (d + 1) := by
    rw [hf_sum.tsum_prod]
    refine tsum_congr (fun d => ?_)
    unfold sf4Sd f; rw [← tsum_mul_left]; refine tsum_congr (fun n => by ring)
  have hway2 : (∑' p : ℕ × ℕ, f p) = ∑' q : ℕ, (sf4V a (q + 1) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ) := by
    let g_fib : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
    rw [← (hf_sum.hasSum.tsum_fiberwise g_fib).tsum_eq]
    refine tsum_congr (fun q => ?_)
    -- Biject fiber `g_fib ⁻¹' {q}` with `(q + 1).divisors`!
    let S_q : Finset (ℕ × ℕ) := (q + 1).divisors.image (fun d => (d - 1, (q + 1) / d - 1))
    have hmem_S : ∀ p : ℕ × ℕ, p ∈ g_fib ⁻¹' {q} ↔ p ∈ S_q := by
      intro p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g_fib, S_q, Finset.mem_image, Nat.mem_divisors]
      constructor
      · intro h
        have hmul : (p.1 + 1) * (p.2 + 1) = q + 1 := by
          have : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        refine ⟨p.1 + 1, ⟨⟨p.2 + 1, hmul.symm⟩, Nat.succ_ne_zero q⟩, ?_⟩
        ext
        · simp
        · simp only [← hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos p.1), Nat.add_sub_cancel]
      · rintro ⟨d, ⟨hdvd, _⟩, rfl⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos q)
        have hq1 : 1 ≤ (q + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) hdvd) hd1
        have h1 : d - 1 + 1 = d := by omega
        have h2 : (q + 1) / d - 1 + 1 = (q + 1) / d := by omega
        rw [h1, h2, Nat.mul_div_cancel' hdvd, Nat.add_sub_cancel]
    have hfib_eq : (∑' (p : g_fib ⁻¹' {q}), f p.1) =
        ∑ d ∈ (q + 1).divisors, f (d - 1, (q + 1) / d - 1) := by
      have hbi : Function.Bijective (fun (d : (q + 1).divisors) =>
          (⟨(d.1 - 1, (q + 1) / d.1 - 1), (hmem_S _).mpr (Finset.mem_image_of_mem _ d.2)⟩ :
            g_fib ⁻¹' {q})) := by
        constructor
        · intro d₁ d₂ heq
          have hfst : d₁.1 - 1 = d₂.1 - 1 := congrArg (fun x => x.1.1) heq
          have h1 : 1 ≤ d₁.1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d₁.2) (Nat.succ_pos q)
          have h2 : 1 ≤ d₂.1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d₂.2) (Nat.succ_pos q)
          exact Subtype.ext (by omega)
        · rintro ⟨p, hp⟩
          have hp' : (p.1 + 1) * (p.2 + 1) - 1 = q := hp
          have hmul : (p.1 + 1) * (p.2 + 1) = q + 1 := by
            have : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega
          refine ⟨⟨p.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.2 + 1, hmul.symm⟩, Nat.succ_ne_zero q⟩⟩, ?_⟩
          apply Subtype.ext; ext
          · simp
          · simp only [← hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos p.1), Nat.add_sub_cancel]
      rw [← (Equiv.ofBijective _ hbi).tsum_eq, tsum_fintype, Finset.univ_eq_attach]
      rw [← Finset.sum_attach (q + 1).divisors (fun d => f (d - 1, (q + 1) / d - 1))]
      rfl
    rw [hfib_eq, sf4V_eq_conv a (Nat.succ_pos q)]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdvd : d ∣ q + 1 := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos q)
    have hq1 : 1 ≤ (q + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) hdvd) hd1
    have h1 : d - 1 + 1 = d := by omega
    have h2 : (q + 1) / d - 1 + 1 = (q + 1) / d := by omega
    unfold f
    rw [h1, h2, Nat.mul_div_cancel' hdvd]
    push_cast; rfl
  have hzero_add : (∑' q : ℕ, if q = 0 then (0 : ℂ) else (sf4V a q : ℂ) * sf4K Φ a h Y y (q : ℝ)) =
      ∑' q : ℕ, (sf4V a (q + 1) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ) := by
    have hsum_v : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else (sf4V a q : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hsum_q3).of_norm
      simp only [Nat.succ_ne_zero, ite_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sf4V_nonneg a (q + 1))]
      have h1 : sf4V a (q + 1) ≤ ((q + 1 : ℕ) : ℝ) ^ 3 :=
        (sf4V_le_sq a (q + 1)).trans (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos q) (by norm_num))
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [hsum_v.tsum_eq_zero_add]
    simp
  rw [hzero_add, ← hway2, hway1]

/-- Helper: split the `ℤ`-sum `(1_{M∣q} - 1/M) * sf4K q` for `M = d * r^2` into `n ≥ 1` (`r^2 ∣ n`) and `m ≥ 0` (`-M*m`). -/
private lemma sf4_inner_r_split {Φ : ℝ → ℝ} (a d r : ℕ) (h Y y : ℝ)
    (hd1 : 1 ≤ d) (hr1 : 1 ≤ r)
    (hK_Z_sum : Summable (fun q : ℤ => ‖sf4K Φ a h Y y (q : ℝ)‖))
    (hK_Z_zero : (∑' q : ℤ, sf4K Φ a h Y y (q : ℝ)) = 0) :
    (∑' q : ℤ, (((if ((d * r ^ 2 : ℕ) : ℤ) ∣ q then 1 else 0) - 1 / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) *
      sf4K Φ a h Y y (q : ℝ)) =
    (∑' n : ℕ, (if r ^ 2 ∣ (n + 1) then (1 : ℂ) else 0) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) +
    (∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))) := by
  let M : ℕ := d * r ^ 2
  have hMpos : 0 < M := Nat.mul_pos hd1 (pow_pos hr1 2)
  have hs1 : Summable (fun q : ℤ => (if (M : ℤ) ∣ q then (1 : ℂ) else 0) * sf4K Φ a h Y y (q : ℝ)) := by
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hK_Z_sum).of_norm
    rw [norm_mul]; split_ifs <;> simp
  have hs2 : Summable (fun q : ℤ => ((1 / (M : ℝ) : ℝ) : ℂ) * sf4K Φ a h Y y (q : ℝ)) :=
    hK_Z_sum.of_norm.mul_left _
  have hsub_Z : (∑' q : ℤ, (((if (M : ℤ) ∣ q then 1 else 0) - 1 / (M : ℝ) : ℝ) : ℂ) * sf4K Φ a h Y y (q : ℝ)) =
      (∑' q : ℤ, (if (M : ℤ) ∣ q then (1 : ℂ) else 0) * sf4K Φ a h Y y (q : ℝ)) -
      ((1 / (M : ℝ) : ℝ) : ℂ) * (∑' q : ℤ, sf4K Φ a h Y y (q : ℝ)) := by
    rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
    refine tsum_congr (fun q => ?_)
    split_ifs <;> (push_cast; ring)
  rw [hsub_Z, hK_Z_zero, mul_zero, sub_zero]
  have hM_sumZ : Summable (fun m : ℤ => sf4K Φ a h Y y (((M : ℤ) * m : ℤ) : ℝ)) :=
    hK_Z_sum.of_norm.comp_injective (fun m₁ m₂ hab => mul_left_cancel₀ (by exact_mod_cast hMpos.ne') hab)
  have hbij_Z : (∑' q : ℤ, (if (M : ℤ) ∣ q then (1 : ℂ) else 0) * sf4K Φ a h Y y (q : ℝ)) =
      ∑' m : ℤ, sf4K Φ a h Y y (((M : ℤ) * m : ℤ) : ℝ) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => (M : ℤ) * m.1) ?_ ?_ ?_
    · intro m₁ m₂ heq; dsimp only at heq; exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hMpos.ne') heq)
    · intro q hq
      simp only [Function.mem_support, ne_eq] at hq
      have hdvd : (M : ℤ) ∣ q := by by_contra hnd; rw [ite_eq_right hnd, zero_mul] at hq; exact hq rfl
      rcases hdvd with ⟨m, rfl⟩
      exact ⟨⟨m, fun hm => by simp only [dvd_mul_right, ite_true, one_mul] at hq; exact hq hm⟩, rfl⟩
    · intro m; simp
  have hM_pos_s : Summable (fun m : ℕ => sf4K Φ a h Y y (((M : ℤ) * (m : ℤ) : ℤ) : ℝ)) :=
    hM_sumZ.comp_injective (show Function.Injective (fun m : ℕ => (m : ℤ)) from Nat.cast_injective)
  have hM_neg_s : Summable (fun m : ℕ => sf4K Φ a h Y y (((M : ℤ) * -((m : ℤ) + 1) : ℤ) : ℝ)) :=
    hM_sumZ.comp_injective (show Function.Injective (fun m : ℕ => -((m : ℤ) + 1)) from fun m₁ m₂ h => by dsimp only at h; omega)
  rw [hbij_Z, tsum_of_nat_of_neg_add_one (f := fun k : ℤ => sf4K Φ a h Y y (((M : ℤ) * k : ℤ) : ℝ)) hM_pos_s hM_neg_s]
  have hpos_M : (∑' m : ℕ, sf4K Φ a h Y y (((M : ℤ) * (m : ℤ) : ℤ) : ℝ)) =
      sf4K Φ a h Y y 0 + ∑' m : ℕ, sf4K Φ a h Y y ((M * (m + 1) : ℕ) : ℝ) := by
    rw [hM_pos_s.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, Int.cast_zero, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hneg_M : (∑' m : ℕ, sf4K Φ a h Y y (-((M * m : ℕ) : ℝ))) =
      sf4K Φ a h Y y 0 + ∑' m : ℕ, sf4K Φ a h Y y (((M : ℤ) * -((m : ℤ) + 1) : ℤ) : ℝ) := by
    have hs : Summable (fun m : ℕ => sf4K Φ a h Y y (-((M * m : ℕ) : ℝ))) := by
      have := hM_sumZ.comp_injective (show Function.Injective (fun m : ℕ => -(m : ℤ)) from fun m₁ m₂ h => by dsimp only at h; omega)
      exact this.congr (fun m => by simp [mul_neg])
    rw [hs.tsum_eq_zero_add]
    simp only [mul_zero, Nat.cast_zero, neg_zero, Int.cast_mul, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_neg]
  have hpos_bij : (∑' m : ℕ, sf4K Φ a h Y y ((M * (m + 1) : ℕ) : ℝ)) =
      ∑' n : ℕ, (if r ^ 2 ∣ (n + 1) then (1 : ℂ) else 0) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ) := by
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => r ^ 2 * (m.1 + 1) - 1) ?_ ?_ ?_
    · intro m₁ m₂ heq
      dsimp only at heq
      have h1 : 1 ≤ r ^ 2 * (m₁.1 + 1) := Nat.mul_pos (pow_pos hr1 2) (Nat.succ_pos _)
      have h2 : 1 ≤ r ^ 2 * (m₂.1 + 1) := Nat.mul_pos (pow_pos hr1 2) (Nat.succ_pos _)
      have heq' : r ^ 2 * (m₁.1 + 1) = r ^ 2 * (m₂.1 + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left (pow_pos hr1 2) heq'
      exact Subtype.ext (by omega)
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hdvd : r ^ 2 ∣ n + 1 := by by_contra hnd; rw [ite_eq_right hnd, zero_mul] at hn; exact hn rfl
      rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by by_contra h0; push Not at h0; interval_cases k; simp at hk
      refine ⟨⟨k - 1, ?_⟩, ?_⟩
      · intro h0
        dsimp only at h0
        have hrew : d * (n + 1) = M * (k - 1 + 1) := by
          unfold M; rw [show k - 1 + 1 = k by omega, hk]; ring
        rw [← hrew] at h0
        rw [h0, mul_zero] at hn
        exact hn rfl
      · simp only [show k - 1 + 1 = k by omega, ← hk, Nat.add_sub_cancel]
    · intro m
      have h1 : r ^ 2 * (m.1 + 1) - 1 + 1 = r ^ 2 * (m.1 + 1) := by
        have : 1 ≤ r ^ 2 * (m.1 + 1) := Nat.mul_pos (pow_pos hr1 2) (Nat.succ_pos _)
        omega
      simp only [h1, dvd_mul_right, ite_true, one_mul]
      refine congrArg (sf4K Φ a h Y y) ?_
      unfold M; push_cast; ring
  rw [hpos_M, hneg_M, hpos_bij]
  ring

/-- Exact algebraic decomposition of `sf4NumU - sf4NumT` into 5 pieces on `y ∈ [1, 3/2]`. -/
lemma sf4_num_diff_decomp {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a D : ℕ} (ha : 1 ≤ a) (hD : 1 ≤ D) {h Y y : ℝ} (hh : 5 ≤ h) (hY : h ^ (5 / 2 : ℝ) ≤ Y)
    (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
    let b_h : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
    let D₁ : ℕ := max D ⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊
    let D₂ : ℕ := max D₁ ⌊2 * (a : ℝ) * h⌋₊
    sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y =
      (∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) *
        ∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) +
      (∑ d ∈ Finset.Ioc D D₁, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) +
      (∑ d ∈ Finset.Ioc D₁ D₂, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) +
      (∑' d : ℕ, (sf4C a (D₂ + 1 + d) : ℂ) * sf4Sd Φ a h Y y (D₂ + 1 + d)) +
      ((sf4M a : ℂ) * (∑' m : ℕ, sf4K Φ a h Y y (-(m : ℝ))) -
       ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
         ∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))) := by
  intro R_cut b_h D₁ D₂
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hy0 : 0 < y := by linarith [hy.1]
  have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
  have hHy_ge2 : 2 ≤ sf4H a h y := by
    unfold sf4H
    have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rw [le_div_iff₀ (sq_pos_of_pos hy0)]
    nlinarith
  -- Poisson vanishing for step `M = 1`: `∑' q : ℤ, sf4K Φ a h Y y q = 0`!
  have hpois := sf4F_tsum_int_eq_zero hΦ hsupp (x := (a : ℝ) * Y / y) hHy0 (M := 1) le_rfl (by simpa using hHy_ge2)
  have hK_Z_sum : Summable (fun q : ℤ => ‖sf4K Φ a h Y y (q : ℝ)‖) := by
    refine hpois.1.congr (fun q => ?_); unfold sf4K; simp
  have hK_Z_zero : (∑' q : ℤ, sf4K Φ a h Y y (q : ℝ)) = 0 := by
    have := hpois.2; unfold sf4K; simpa using this
  -- Split `sf4NumU`: `∑_{q ≥ 1} v(a, q) k(q) - m(a) ∑_{q ≥ 1} k(q)`
  have hsum_k_pos : Summable (fun q : ℕ => ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by
    have := hK_Z_sum.comp_injective (show Function.Injective (fun q : ℕ => ((q + 1 : ℕ) : ℤ)) from fun q₁ q₂ h => by dsimp only at h; omega)
    exact this.congr (fun q => by simp)
  have hsum_k_nonpos : Summable (fun m : ℕ => ‖sf4K Φ a h Y y (-(m : ℝ))‖) := by
    have := hK_Z_sum.comp_injective (show Function.Injective (fun m : ℕ => -(m : ℤ)) from fun m₁ m₂ h => by dsimp only at h; omega)
    exact this.congr (fun m => by simp)
  have hk_pos_eq_neg : -(∑' q : ℕ, sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)) =
      ∑' m : ℕ, sf4K Φ a h Y y (-(m : ℝ)) := by
    have hs_pos : Summable (fun n : ℕ => sf4K Φ a h Y y ((n : ℤ) : ℝ)) :=
      hK_Z_sum.of_norm.comp_injective (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective)
    have hs_neg : Summable (fun n : ℕ => sf4K Φ a h Y y ((-((n : ℤ) + 1) : ℤ) : ℝ)) :=
      hK_Z_sum.of_norm.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from fun n₁ n₂ h => by dsimp only at h; omega)
    have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => sf4K Φ a h Y y (k : ℝ)) hs_pos hs_neg
    rw [hK_Z_zero] at hsplit
    have hpos_split : (∑' n : ℕ, sf4K Φ a h Y y ((n : ℤ) : ℝ)) =
        sf4K Φ a h Y y 0 + ∑' n : ℕ, sf4K Φ a h Y y ((n + 1 : ℕ) : ℝ) := by
      rw [hs_pos.tsum_eq_zero_add]
      simp
    have hneg_split : (∑' m : ℕ, sf4K Φ a h Y y (-(m : ℝ))) =
        sf4K Φ a h Y y 0 + ∑' n : ℕ, sf4K Φ a h Y y ((-((n : ℤ) + 1) : ℤ) : ℝ) := by
      rw [hsum_k_nonpos.of_norm.tsum_eq_zero_add]
      simp
    rw [hpos_split] at hsplit
    rw [hneg_split]
    linear_combination hsplit
  have hNumU_split : sf4NumU Φ a h Y y =
      (∑' q : ℕ, if q = 0 then (0 : ℂ) else (sf4V a q : ℂ) * sf4K Φ a h Y y (q : ℝ)) +
      (sf4M a : ℂ) * (∑' m : ℕ, sf4K Φ a h Y y (-(m : ℝ))) := by
    have hsum_v : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else (sf4V a q : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      obtain ⟨_, _, hcube⟩ := sf4K_cube_uniform_bound hΦ hsupp ha hh0 hY0
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) (hcube y hy).1).of_norm
      simp only [Nat.succ_ne_zero, ite_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sf4V_nonneg a (q + 1))]
      exact mul_le_mul_of_nonneg_right
        ((sf4V_le_sq a (q + 1)).trans (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos q) (by norm_num)))
        (norm_nonneg _)
    have hsum_m : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else (sf4M a : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      exact (hsum_k_pos.of_norm.mul_left (sf4M a : ℂ)).congr (fun q => by simp)
    have hsub : sf4NumU Φ a h Y y =
        (∑' q : ℕ, if q = 0 then (0 : ℂ) else (sf4V a q : ℂ) * sf4K Φ a h Y y (q : ℝ)) -
        (∑' q : ℕ, if q = 0 then (0 : ℂ) else (sf4M a : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
      rw [← hsum_v.tsum_sub hsum_m]
      unfold sf4NumU
      refine tsum_congr (fun q => ?_)
      by_cases hq : q = 0
      · simp [hq]
      · simp only [hq, ite_false]; push_cast; ring
    have hm_rew : (∑' q : ℕ, if q = 0 then (0 : ℂ) else (sf4M a : ℂ) * sf4K Φ a h Y y (q : ℝ)) =
        (sf4M a : ℂ) * ∑' q : ℕ, sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ) := by
      rw [hsum_m.tsum_eq_zero_add]
      simp only [ite_true, zero_add, Nat.succ_ne_zero, ite_false, tsum_mul_left]
    rw [hsub, hm_rew, ← hk_pos_eq_neg]
    ring
  -- Use `sf4_fubini_v` and split `∑' d : ℕ` into `Icc 1 D`, `Ioc D D₁`, `Ioc D₁ D₂`, and `d > D₂`!
  obtain ⟨_, hd_norm_sum, hfub⟩ := sf4_fubini_v hΦ hsupp ha hh0 hY0 hy
  have hd_sum := hd_norm_sum.of_norm
  have hD_le_D₁ : D ≤ D₁ := le_max_left _ _
  have hD₁_le_D₂ : D₁ ≤ D₂ := le_max_left _ _
  have hsplit_d : (∑' d : ℕ, (sf4C a (d + 1) : ℂ) * sf4Sd Φ a h Y y (d + 1)) =
      (∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) +
      (∑ d ∈ Finset.Ioc D D₁, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) +
      (∑ d ∈ Finset.Ioc D₁ D₂, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) +
      (∑' d : ℕ, (sf4C a (D₂ + 1 + d) : ℂ) * sf4Sd Φ a h Y y (D₂ + 1 + d)) := by
    have htail := hd_sum.sum_add_tsum_nat_add D₂
    have hrange_eq : (∑ d ∈ Finset.range D₂, (sf4C a (d + 1) : ℂ) * sf4Sd Φ a h Y y (d + 1)) =
        ∑ d ∈ Finset.Icc 1 D₂, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d := by
      have hset : Finset.Icc 1 D₂ = (Finset.range D₂).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hset, Finset.sum_map]; rfl
    have hIcc_split : (∑ d ∈ Finset.Icc 1 D₂, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) =
        (∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) +
        (∑ d ∈ Finset.Ioc D D₁, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) +
        (∑ d ∈ Finset.Ioc D₁ D₂, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) := by
      have h1 : Finset.Icc 1 D₂ = Finset.Icc 1 D₁ ∪ Finset.Ioc D₁ D₂ := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 D₁) (Finset.Ioc D₁ D₂) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have h2 : Finset.Icc 1 D₁ = Finset.Icc 1 D ∪ Finset.Ioc D D₁ := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj2 : Disjoint (Finset.Icc 1 D) (Finset.Ioc D D₁) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [h1, Finset.sum_union hdisj1, h2, Finset.sum_union hdisj2]
    have hshift : (∑' d : ℕ, (sf4C a (d + D₂ + 1) : ℂ) * sf4Sd Φ a h Y y (d + D₂ + 1)) =
        ∑' d : ℕ, (sf4C a (D₂ + 1 + d) : ℂ) * sf4Sd Φ a h Y y (D₂ + 1 + d) :=
      tsum_congr (fun d => by rw [show d + D₂ + 1 = D₂ + 1 + d by omega])
    rw [← htail, hrange_eq, hIcc_split, hshift]
  -- Rewrite `sf4NumT`:
  have hNumT_eq : sf4NumT Φ a D h Y y =
      (∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) *
        ∑' n : ℕ, ((∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ (n + 1) then sf4Mu r else 0 : ℝ) : ℂ) *
          sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) +
      (∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
        ∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))) := by
    unfold sf4NumT
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    -- For each `r ∈ Icc 1 R_cut`, simplify the inner `ℤ`-sum via `sf4_inner_r_split`!
    have hsum_r_eq : (∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
        ∑' q : ℤ, (((if ((d * r ^ 2 : ℕ) : ℤ) ∣ q then 1 else 0) - 1 / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) *
          sf4K Φ a h Y y (q : ℝ)) =
        (∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
          ∑' n : ℕ, (if r ^ 2 ∣ (n + 1) then (1 : ℂ) else 0) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) +
        (∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
          ∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r hr => by
        rw [sf4_inner_r_split a d r h Y y hd1 (Finset.mem_Icc.mp hr).1 hK_Z_sum hK_Z_zero, mul_add])
    rw [hsum_r_eq]
    refine congrArg (· + _) ?_
    have hsum_dn : Summable (fun n : ℕ => ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) := by
      have := hK_Z_sum.comp_injective (show Function.Injective (fun n : ℕ => ((d * (n + 1) : ℕ) : ℤ)) from
        fun n₁ n₂ hab => by
          dsimp only at hab
          have : d * (n₁ + 1) = d * (n₂ + 1) := by exact_mod_cast hab
          have := Nat.eq_of_mul_eq_mul_left hd1 this; omega)
      exact this.congr (fun n => by simp)
    have hsum_r_n : ∀ r ∈ Finset.Icc 1 R_cut,
        Summable (fun n : ℕ => ((if r ^ 2 ∣ (n + 1) then sf4Mu r else 0 : ℝ) : ℂ) *
          sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) := by
      intro r _
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_dn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (one_mul _)
      split_ifs; exact sf4Mu_abs_le_one r; simp
    have hpull : (∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
        ∑' n : ℕ, (if r ^ 2 ∣ (n + 1) then (1 : ℂ) else 0) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) =
        (sf4C a d : ℂ) * ∑ r ∈ Finset.Icc 1 R_cut,
          ∑' n : ℕ, ((if r ^ 2 ∣ (n + 1) then sf4Mu r else 0 : ℝ) : ℂ) *
            sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [show ((sf4C a d * sf4Mu r : ℝ) : ℂ) = (sf4C a d : ℂ) * (sf4Mu r : ℂ) by push_cast; rfl,
        mul_assoc, ← tsum_mul_left]
      refine congrArg ((sf4C a d : ℂ) * ·) (tsum_congr (fun n => by split_ifs <;> simp))
    rw [hpull, ← Summable.tsum_finsetSum hsum_r_n]
    refine congrArg ((sf4C a d : ℂ) * ·) (tsum_congr (fun n => ?_))
    rw [← Finset.sum_mul]; push_cast; rfl
  -- Combine `hNumU_split`, `hfub`, `hsplit_d`, `hNumT_eq` and combine the `Icc 1 D` sums!
  have hhead_sub : (∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d) -
      (∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) *
        ∑' n : ℕ, ((∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ (n + 1) then sf4Mu r else 0 : ℝ) : ℂ) *
          sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) *
        ∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsum_dn : Summable (fun n : ℕ => ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) := by
      have := hK_Z_sum.comp_injective (show Function.Injective (fun n : ℕ => ((d * (n + 1) : ℕ) : ℤ)) from
        fun n₁ n₂ hab => by
          dsimp only at hab
          have : d * (n₁ + 1) = d * (n₂ + 1) := by exact_mod_cast hab
          have := Nat.eq_of_mul_eq_mul_left hd1 this; omega)
      exact this.congr (fun n => by simp)
    have hsA : Summable (fun n : ℕ => (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_dn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : (sf4Mu (n + 1)) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one (n + 1)) 2; rwa [sq_abs, one_pow] at this
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
    have hsB : Summable (fun n : ℕ => ((∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ (n + 1) then sf4Mu r else 0 : ℝ) : ℂ) *
        sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsum_dn.mul_left (R_cut : ℝ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc |∑ r ∈ Finset.Icc 1 R_cut, _| ≤ ∑ r ∈ Finset.Icc 1 R_cut, |if r ^ 2 ∣ (n + 1) then sf4Mu r else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.Icc 1 R_cut, (1 : ℝ) := Finset.sum_le_sum (fun r _ => by
            split_ifs; exact sf4Mu_abs_le_one r; simp)
        _ = (R_cut : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            have : R_cut + 1 - 1 = R_cut := by omega
            rw [this]
    rw [← mul_sub]
    refine congrArg ((sf4C a d : ℂ) * ·) ?_
    unfold sf4Sd
    rw [← hsA.tsum_sub hsB]
    refine tsum_congr (fun n => ?_)
    unfold b_h; push_cast; ring
  rw [hNumU_split, hfub, hsplit_d, hNumT_eq]
  linear_combination hhead_sub

/-- `L²` bound on `Tail3Sum` (`d > D₂ ≥ 2 * a * h`) via `sf4_large_d_L2` + `lintegral_tsum`. -/
lemma sf4_tail3_L2_bound {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a D : ℕ) (h Y : ℝ), 1 ≤ a → 1 ≤ D → 5 ≤ h → h ^ (5 / 2 : ℝ) ≤ Y →
      let D₂ : ℕ := max (max D ⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊) ⌊2 * (a : ℝ) * h⌋₊
      let S_tail : ℝ := ∑' d : ℕ, if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)
      let Tail3 : ℝ → ℂ := fun y => ∑' d : ℕ, (sf4C a (D₂ + 1 + d) : ℂ) * sf4Sd Φ a h Y y (D₂ + 1 + d)
      IntegrableOn (fun y : ℝ => ‖Tail3 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Tail3 y‖ ^ 2) ≤
        C * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h := by
  obtain ⟨C3, hC3, hlg⟩ := sf4_large_d_L2 hΦ hsupp
  refine ⟨C3, hC3, ?_⟩
  intro a D h Y ha hD hh hY D₂ S_tail Tail3
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hD_le_D₂ : D ≤ D₂ := (le_max_left _ _).trans (le_max_left _ _)
  let k : ℕ → ℕ := fun d => D₂ + 1 + d
  have hk_gt_D : ∀ d, D < k d := fun d => by unfold k; omega
  have hk_gt_2ah : ∀ d, 2 * (a : ℝ) * h < (k d : ℝ) := fun d => by
    have h1 : ⌊2 * (a : ℝ) * h⌋₊ ≤ D₂ := le_max_right _ _
    have h2 : (⌊2 * (a : ℝ) * h⌋₊ : ℝ) + 1 ≤ (k d : ℝ) := by
      unfold k; exact_mod_cast (show ⌊2 * (a : ℝ) * h⌋₊ + 1 ≤ D₂ + 1 + d by omega)
    linarith [Nat.lt_floor_add_one (2 * (a : ℝ) * h)]
  let w : ℕ → ℝ := fun d => |sf4C a (k d)| / (k d : ℝ) ^ (1 / 8 : ℝ)
  have hw_nn : ∀ d, 0 ≤ w d := fun d => by unfold w; positivity
  have hw_sum : Summable w :=
    (sf4C_div_rpow_one_eighth_summable ha).comp_injective (fun a b h => by unfold k at h; omega)
  have hStail_sum : Summable (fun d : ℕ => if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [positivity; exact le_rfl])
      (sf4C_div_rpow_one_eighth_summable ha)
  have hStail_nn : 0 ≤ S_tail := tsum_nonneg (fun d => by split_ifs <;> positivity)
  have hw_tsum_le : (∑' d : ℕ, w d) ≤ S_tail := by
    have hcomp := tsum_comp_le_tsum_of_inj hStail_sum (fun d => by split_ifs <;> positivity)
      (show Function.Injective k from fun a b h => by unfold k at h; omega)
    refine (le_of_eq ?_).trans hcomp
    refine tsum_congr (fun d => ?_)
    have hnot : ¬ (k d ≤ D) := not_le.mpr (hk_gt_D d)
    simp only [Function.comp_apply, ite_eq_right hnot, w]
  let g : ℕ → ℝ → ℝ := fun d y => ∑' n : ℕ, ‖sf4K Φ a h Y y ((k d * (n + 1) : ℕ) : ℝ)‖
  have hg_meas : ∀ d : ℕ, Measurable (g d) := fun d =>
    Measurable.tsum (fun n => (sf4K_measurable hΦ hsupp a h Y _).norm)
  have hTail3_meas : Measurable (fun y : ℝ => ‖Tail3 y‖ ^ 2) := by
    unfold Tail3 sf4Sd
    refine (Measurable.norm (Measurable.tsum (fun d => measurable_const.mul
      (Measurable.tsum (fun n => measurable_const.mul (sf4K_measurable hΦ hsupp a h Y _)))))).pow_const 2
  -- Pointwise `ENNReal` Cauchy-Schwarz bound on `y ∈ [1, 3/2]`:
  have hpt_enn : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      ENNReal.ofReal (‖Tail3 y‖ ^ 2) ≤
        ENNReal.ofReal S_tail * ∑' d : ℕ, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) := by
    intro y hy
    obtain ⟨_, hd_norm_sum, _⟩ := sf4_fubini_v hΦ hsupp ha hh0 hY0 hy
    have hsum_t3 : Summable (fun d : ℕ => ‖(sf4C a (k d) : ℂ) * sf4Sd Φ a h Y y (k d)‖) := by
      have := hd_norm_sum.comp_injective
        (show Function.Injective (fun d : ℕ => D₂ + d) from fun d₁ d₂ h => by dsimp only at h; omega)
      exact this.congr (fun d => by simp only [Function.comp_apply]; unfold k; rw [show D₂ + d + 1 = D₂ + 1 + d by omega])
    let ad : ℕ → ℝ := fun d => ‖(sf4C a (k d) : ℂ) * sf4Sd Φ a h Y y (k d)‖
    have had_le : ∀ d : ℕ, ad d ≤ |sf4C a (k d)| * g d y := fun d => by
      unfold ad g sf4Sd
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hkd_sum : Summable (fun n : ℕ => ‖sf4K Φ a h Y y ((k d * (n + 1) : ℕ) : ℝ)‖) :=
        (hlg a (k d) h Y ha (by linarith) hY (hk_gt_2ah d)).1 y hy
      have hterm_le : ∀ n : ℕ, ‖(((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((k d * (n + 1) : ℕ) : ℝ)‖ ≤
          ‖sf4K Φ a h Y y ((k d * (n + 1) : ℕ) : ℝ)‖ := fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : (sf4Mu (n + 1)) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one (n + 1)) 2; rwa [sq_abs, one_pow] at this
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
      have hsd_sum : Summable (fun n : ℕ => ‖(((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((k d * (n + 1) : ℕ) : ℝ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hkd_sum
      exact (norm_tsum_le_tsum_norm hsd_sum).trans (hsd_sum.tsum_le_tsum hterm_le hkd_sum)
    have hfin_enn : ∀ N : ℕ, ENNReal.ofReal ((∑ d ∈ Finset.range N, ad d) ^ 2) ≤
        ENNReal.ofReal S_tail * ∑' d : ℕ, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) := by
      intro N
      have hcs_real : (∑ d ∈ Finset.range N, ad d) ^ 2 ≤
          S_tail * ∑ d ∈ Finset.range N, w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2 := by
        have hle_g : (∑ d ∈ Finset.range N, ad d) ≤ ∑ d ∈ Finset.range N, |sf4C a (k d)| * g d y :=
          Finset.sum_le_sum (fun d _ => had_le d)
        have hsq_g := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hle_g 2
        -- Cauchy-Schwarz via `Finset.sum_mul_sq_le_sq_mul_sq`!
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
          (fun d => Real.sqrt (w d))
          (fun d => Real.sqrt (w d) * (k d : ℝ) ^ (1 / 8 : ℝ) * g d y)
        have hprod_eq : (∑ d ∈ Finset.range N, Real.sqrt (w d) * (Real.sqrt (w d) * (k d : ℝ) ^ (1 / 8 : ℝ) * g d y)) =
            ∑ d ∈ Finset.range N, |sf4C a (k d)| * g d y := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          have hkd0 : (0 : ℝ) < (k d : ℝ) := by unfold k; positivity
          have hsqw : Real.sqrt (w d) * Real.sqrt (w d) = w d := Real.mul_self_sqrt (hw_nn d)
          calc Real.sqrt (w d) * (Real.sqrt (w d) * (k d : ℝ) ^ (1 / 8 : ℝ) * g d y)
              = (Real.sqrt (w d) * Real.sqrt (w d)) * (k d : ℝ) ^ (1 / 8 : ℝ) * g d y := by ring
            _ = w d * (k d : ℝ) ^ (1 / 8 : ℝ) * g d y := by rw [hsqw]
            _ = |sf4C a (k d)| * g d y := by unfold w; field_simp [(Real.rpow_pos_of_pos hkd0 _).ne']
        have hsq1 : (∑ d ∈ Finset.range N, (Real.sqrt (w d)) ^ 2) ≤ S_tail := by
          have heq : (∑ d ∈ Finset.range N, (Real.sqrt (w d)) ^ 2) = ∑ d ∈ Finset.range N, w d :=
            Finset.sum_congr rfl (fun d _ => Real.sq_sqrt (hw_nn d))
          rw [heq]
          exact (hw_sum.sum_le_tsum (Finset.range N) (fun d _ => hw_nn d)).trans hw_tsum_le
        have hsq2 : (∑ d ∈ Finset.range N, (Real.sqrt (w d) * (k d : ℝ) ^ (1 / 8 : ℝ) * g d y) ^ 2) =
            ∑ d ∈ Finset.range N, w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2 := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          have hkd0 : (0 : ℝ) < (k d : ℝ) := by unfold k; positivity
          rw [mul_pow, mul_pow, Real.sq_sqrt (hw_nn d), ← Real.rpow_natCast ((k d : ℝ) ^ (1 / 8 : ℝ)) 2,
            ← Real.rpow_mul hkd0.le]
          norm_num
        rw [hprod_eq, hsq2] at hcs
        exact hsq_g.trans (hcs.trans (mul_le_mul_of_nonneg_right hsq1 (Finset.sum_nonneg (fun d _ => by positivity))))
      calc ENNReal.ofReal ((∑ d ∈ Finset.range N, ad d) ^ 2)
          ≤ ENNReal.ofReal (S_tail * ∑ d ∈ Finset.range N, w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) :=
            ENNReal.ofReal_le_ofReal hcs_real
        _ = ENNReal.ofReal S_tail * ENNReal.ofReal (∑ d ∈ Finset.range N, w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) :=
            ENNReal.ofReal_mul hStail_nn
        _ = ENNReal.ofReal S_tail * ∑ d ∈ Finset.range N, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun d _ => by positivity)]
        _ ≤ ENNReal.ofReal S_tail * ∑' d : ℕ, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_le_tsum (Finset.range N)) zero_le
    have htend : Filter.Tendsto (fun N : ℕ => ENNReal.ofReal ((∑ d ∈ Finset.range N, ad d) ^ 2))
        Filter.atTop (nhds (ENNReal.ofReal ((∑' d : ℕ, ad d) ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp hsum_t3.hasSum.tendsto_sum_nat
    have hlim_le : ENNReal.ofReal ((∑' d : ℕ, ad d) ^ 2) ≤
        ENNReal.ofReal S_tail * ∑' d : ℕ, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) :=
      le_of_tendsto htend (Filter.Eventually.of_forall hfin_enn)
    have hnorm_le : ‖Tail3 y‖ ^ 2 ≤ (∑' d : ℕ, ad d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm hsum_t3) 2
    exact (ENNReal.ofReal_le_ofReal hnorm_le).trans hlim_le
  -- Integrate `hpt_enn` over `y ∈ [1, 3/2]` via `lintegral_tsum`!
  have hlint_le : (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (‖Tail3 y‖ ^ 2)) ≤
      ENNReal.ofReal (C3 * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h) := by
    have hstep1 : (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (‖Tail3 y‖ ^ 2)) ≤
        ∫⁻ y in Set.Icc (1 : ℝ) (3 / 2),
          ENNReal.ofReal S_tail * ∑' d : ℕ, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) :=
      MeasureTheory.lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpt_enn)
    have hper_d : ∀ d : ℕ,
        (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2)) ≤
          ENNReal.ofReal (w d * (C3 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h)) := by
      intro d
      obtain ⟨_, hg_int, hg_le⟩ := hlg a (k d) h Y ha (by linarith) hY (hk_gt_2ah d)
      have hkd0 : (0 : ℝ) < (k d : ℝ) := by unfold k; positivity
      have hint_scaled : IntegrableOn (fun y => w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
        hg_int.const_mul (w d * (k d : ℝ) ^ (1 / 4 : ℝ))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_scaled
        (Filter.Eventually.of_forall (fun _ => by positivity)), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkd_pow : (k d : ℝ) ^ (1 / 4 : ℝ) * ((a : ℝ) * h / (k d : ℝ)) ≤ (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h := by
        have hkd34 : (2 * (a : ℝ) * h) ^ (3 / 4 : ℝ) ≤ (k d : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (hk_gt_2ah d).le (by norm_num)
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        have hkd34' : ((a : ℝ) * h) ^ (3 / 4 : ℝ) ≤ (k d : ℝ) ^ (3 / 4 : ℝ) := by
          calc ((a : ℝ) * h) ^ (3 / 4 : ℝ) = 1 * ((a : ℝ) * h) ^ (3 / 4 : ℝ) := (one_mul _).symm
            _ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * ((a : ℝ) * h) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2ge1 (by positivity)
            _ = (2 * ((a : ℝ) * h)) ^ (3 / 4 : ℝ) := (Real.mul_rpow (by norm_num) (by positivity)).symm
            _ = (2 * (a : ℝ) * h) ^ (3 / 4 : ℝ) := by ring_nf
            _ ≤ (k d : ℝ) ^ (3 / 4 : ℝ) := hkd34
        have hrew : (k d : ℝ) ^ (1 / 4 : ℝ) * ((a : ℝ) * h / (k d : ℝ)) = (a : ℝ) * h / (k d : ℝ) ^ (3 / 4 : ℝ) := by
          have h1 : (k d : ℝ) ^ (1 / 4 : ℝ) * (k d : ℝ) ^ (3 / 4 : ℝ) = (k d : ℝ) := by
            rw [← Real.rpow_add hkd0]; norm_num
          rw [mul_div_assoc', div_eq_div_iff hkd0.ne' (Real.rpow_pos_of_pos hkd0 (3 / 4 : ℝ)).ne']
          calc (k d : ℝ) ^ (1 / 4 : ℝ) * ((a : ℝ) * h) * (k d : ℝ) ^ (3 / 4 : ℝ)
              = (a : ℝ) * h * ((k d : ℝ) ^ (1 / 4 : ℝ) * (k d : ℝ) ^ (3 / 4 : ℝ)) := by ring
            _ = (a : ℝ) * h * (k d : ℝ) := by rw [h1]
        rw [hrew]
        calc (a : ℝ) * h / (k d : ℝ) ^ (3 / 4 : ℝ)
            ≤ (a : ℝ) * h / ((a : ℝ) * h) ^ (3 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hkd34'
          _ = ((a : ℝ) * h) ^ (1 / 4 : ℝ) := by
              rw [show (a : ℝ) * h / ((a : ℝ) * h) ^ (3 / 4 : ℝ) =
                ((a : ℝ) * h) ^ (1 : ℝ) / ((a : ℝ) * h) ^ (3 / 4 : ℝ) by rw [Real.rpow_one],
                ← Real.rpow_sub (by positivity)]; norm_num
          _ = (a : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := Real.mul_rpow ha0.le hh0.le
          _ ≤ (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h := by
              rw [Real.sqrt_eq_rpow]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity)
      calc w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (∫ y in Set.Icc (1 : ℝ) (3 / 2), (g d y) ^ 2)
          ≤ w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (C3 * ((a : ℝ) * h / (k d : ℝ))) :=
            mul_le_mul_of_nonneg_left hg_le (by positivity)
        _ = w d * C3 * ((k d : ℝ) ^ (1 / 4 : ℝ) * ((a : ℝ) * h / (k d : ℝ))) := by ring
        _ ≤ w d * C3 * ((a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h) :=
            mul_le_mul_of_nonneg_left hkd_pow (by positivity)
        _ = w d * (C3 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h) := by ring
    have hm_d : ∀ d : ℕ,
        AEMeasurable (fun y : ℝ => ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2))
          (volume.restrict (Set.Icc (1 : ℝ) (3 / 2))) := fun d =>
      ((measurable_const.mul ((hg_meas d).pow_const 2)).ennreal_ofReal).aemeasurable
    calc (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (‖Tail3 y‖ ^ 2))
        ≤ ∫⁻ y in Set.Icc (1 : ℝ) (3 / 2),
            ENNReal.ofReal S_tail * ∑' d : ℕ, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) := hstep1
      _ = ENNReal.ofReal S_tail * ∫⁻ y in Set.Icc (1 : ℝ) (3 / 2),
            ∑' d : ℕ, ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) :=
          MeasureTheory.lintegral_const_mul' (ENNReal.ofReal S_tail) _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal S_tail * ∑' d : ℕ,
            ∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (w d * (k d : ℝ) ^ (1 / 4 : ℝ) * (g d y) ^ 2) := by
          rw [MeasureTheory.lintegral_tsum hm_d]
      _ ≤ ENNReal.ofReal S_tail * ∑' d : ℕ, ENNReal.ofReal (w d * (C3 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left (tsum_le_tsum hper_d) zero_le
      _ = ENNReal.ofReal S_tail * ENNReal.ofReal (∑' d : ℕ, w d * (C3 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) (hw_sum.mul_right _)]
      _ = ENNReal.ofReal (S_tail * ((∑' d : ℕ, w d) * (C3 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h))) := by
          rw [tsum_mul_right, ← ENNReal.ofReal_mul hStail_nn]
      _ ≤ ENNReal.ofReal (C3 * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hw_tsum_le (show 0 ≤ C3 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h by positivity))
            hStail_nn
          linarith only [h1, show S_tail * (S_tail * (C3 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h)) =
            C3 * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h by ring]
  have hfin : HasFiniteIntegral (fun y : ℝ => ‖Tail3 y‖ ^ 2) (volume.restrict (Set.Icc (1 : ℝ) (3 / 2))) := by
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hInt : IntegrableOn (fun y : ℝ => ‖Tail3 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
    ⟨hTail3_meas.aestronglyMeasurable, hfin⟩
  refine ⟨hInt, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    hTail3_meas.aestronglyMeasurable]
  calc (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (‖Tail3 y‖ ^ 2)).toReal
      ≤ (ENNReal.ofReal (C3 * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = C3 * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h := ENNReal.toReal_ofReal (by positivity)

end
end Conjectures.TriangleLogSaving.SF4V2
