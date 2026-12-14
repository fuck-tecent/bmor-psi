import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open MeasureTheory Real Finset
noncomputable section
namespace PsEA

def f (t : ℝ) := (log t)⁻¹

lemma log_lb {t : ℝ} (ht : 2 ≤ t) : 1 / 2 ≤ log t := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  exact le_trans (by linarith) (Real.log_le_log (by norm_num : (0:ℝ) < 2) ht)

lemma df {t : ℝ} (ht : 2 ≤ t) : HasDerivAt f (-t⁻¹ / log t ^ 2) t :=
  (Real.hasDerivAt_log (by linarith : t ≠ 0)).inv (by linarith [log_lb ht])

lemma dc (X : ℝ) : ContinuousOn (deriv f) (Set.Icc 2 X) := by
  have cp : ContinuousOn (fun x : ℝ => -x⁻¹ / log x ^ 2) (Set.Icc 2 X) := by
    have ht : ∀ t ∈ Set.Icc (2:ℝ) X, t ≠ 0 := fun t h => by linarith [h.1]
    exact ((continuousOn_id.inv₀ ht).neg).div
      ((continuousOn_id.log ht).pow 2)
      (fun t h => pow_ne_zero 2 (by change log t ≠ 0; linarith [log_lb h.1]))
  exact cp.congr (fun _ h => (df h.1).deriv)

lemma trim (c : ℕ → ℝ) (c0 : c 0 = 0) (c1 : c 1 = 0) (N : ℕ) :
    (∑ k ∈ Icc 0 N, c k) = ∑ k ∈ Icc 2 N, c k := by
  symm
  refine Finset.sum_subset (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hi).2⟩) ?_
  intro k hk hn
  simp only [mem_Icc] at hk hn
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact c0
  · exact c1

def S (a : ℕ → ℝ) (t : ℝ) := ∑ n ∈ Icc 2 ⌊t⌋₊, a n * log (n : ℝ)

lemma parts (a : ℕ → ℝ) (X : ℝ) (hX : 2 ≤ X) :
    (∑ n ∈ Icc 2 ⌊X⌋₊, a n) - (∫ t in (2:ℝ)..X, f t) =
      (f X * (S a X - X) + f 2 * 2) -
      (∫ t in (2:ℝ)..X, deriv f t * S a t - deriv f t * t) := by
  let c : ℕ → ℝ := fun n => a n * log (n:ℝ)
  have c0 : c 0 = 0 := by simp [c]
  have c1 : c 1 = 0 := by simp [c]
  have cS (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, c n = S a t := trim c c0 c1 _
  have di : IntegrableOn (deriv f) (Set.Icc 2 X) volume := (dc X).integrableOn_Icc
  have hA := sum_mul_eq_sub_integral_mul₁ (f := f) c c0 c1 X
    (fun _ ht => (df ht.1).differentiableAt) di
  have ht : (∑ n ∈ Icc 0 ⌊X⌋₊, f n * c n) = ∑ n ∈ Icc 2 ⌊X⌋₊, a n := by
    rw [trim (fun n => f n * c n) (by simp [c0]) (by simp [c1])]
    refine sum_congr rfl fun n hn => ?_
    have hpos : 1 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hp := (log_pos hpos).ne'
    change (log (n:ℝ))⁻¹ * (a n * log (n:ℝ)) = _
    field_simp
  rw [ht] at hA
  simp_rw [cS] at hA
  rw [← intervalIntegral.integral_of_le hX] at hA
  have hB := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := deriv f) (v := fun t => t) (v' := fun _ => 1)
    (a := 2) (b := X)
    (by rw [Set.uIcc_of_le hX]; exact fun _ ht => (df ht.1).differentiableAt.hasDerivAt)
    (fun t _ => hasDerivAt_id' t)
    ((dc X).intervalIntegrable_of_Icc hX) intervalIntegrable_const
  simp only [mul_one] at hB
  have hI : IntervalIntegrable (fun t => deriv f t * S a t) volume 2 X :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hX).mpr
      (integrableOn_mul_sum_Icc (m := 2) c (by norm_num) di)
  have hJ : IntervalIntegrable (fun t => deriv f t * t) volume 2 X :=
    ((dc X).mul continuousOn_id).intervalIntegrable_of_Icc hX
  rw [hA,hB,intervalIntegral.integral_sub hI hJ]
  ring

lemma integral_bound (a : ℕ → ℝ) (X P : ℝ) (hX : 2 ≤ X) (hP : 0 ≤ P)
    (h : ∀ t : ℝ, 2 ≤ t → t ≤ X → |S a t - t| ≤ 8 * √t * log t * P) :
    |∫ t in (2:ℝ)..X, deriv f t * S a t - deriv f t * t| ≤ 32 * √X * P := by
  have hI : IntervalIntegrable (fun t => deriv f t * S a t) volume 2 X :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hX).mpr
      (integrableOn_mul_sum_Icc (m := 2) (fun n => a n * log (n:ℝ)) (by norm_num)
        (dc X).integrableOn_Icc)
  have hJ : IntervalIntegrable (fun t => deriv f t * t) volume 2 X :=
    ((dc X).mul continuousOn_id).intervalIntegrable_of_Icc hX
  let u : ℝ → ℝ := fun t => 32 * P * (1 / (2 * √t))
  have uI : IntervalIntegrable u volume 2 X := by
    refine ContinuousOn.intervalIntegrable_of_Icc hX ?_
    exact continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.mul continuous_sqrt.continuousOn)
      (fun t ht => by have hpos : 0 < t := by linarith [ht.1]
                      exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Real.sqrt_pos.2 hpos).ne'))
  have eq : (∫ t in (2:ℝ)..X, u t) = 32 * P * √X - 32 * P * √2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 32 * P * √t) ?_ uI
    rw [Set.uIcc_of_le hX]
    intro t ht
    exact (hasDerivAt_sqrt (by linarith [ht.1] : t ≠ 0)).const_mul (32 * P)
  refine (intervalIntegral.abs_integral_le_integral_abs hX).trans ?_
  have he : (∫ t in (2:ℝ)..X, u t) ≤ 32 * √X * P := by
    rw [eq, mul_right_comm 32 P (√X)]
    exact sub_le_self _ (by positivity)
  refine le_trans (intervalIntegral.integral_mono_on hX (hI.sub hJ).abs uI ?_) he
  intro t ht
  have tp : 0 < t := by linarith [ht.1]
  have lp : 0 < log t := by linarith [log_lb ht.1]
  have sp : 0 < √t := Real.sqrt_pos.2 tp
  rw [← mul_sub, abs_mul, (df ht.1).deriv, abs_div, abs_neg, abs_of_pos (inv_pos.mpr tp),
      abs_of_pos (pow_pos lp 2)]
  refine (mul_le_mul_of_nonneg_left (h t ht.1 ht.2) (by positivity : 0 ≤ t⁻¹ / log t ^ 2)).trans ?_
  calc
    _ = 8 * P / √t / log t := by field_simp; nlinarith [Real.sq_sqrt tp.le]
    _ ≤ 8 * P / √t / (1 / 2) := by gcongr; exact log_lb ht.1
    _ = u t := by unfold u; ring

lemma conclude (a : ℕ → ℝ) (X P : ℝ) (hX : 2 ≤ X) (hP : 1 ≤ P)
    (h : ∀ t : ℝ, 2 ≤ t → t ≤ X → |S a t - t| ≤ 8 * √t * log t * P) :
    |(∑ n ∈ Icc 2 ⌊X⌋₊, a n) - (∫ t in (2:ℝ)..X, f t)| ≤ 44 * √X * P := by
  have hPP : 0 ≤ P := by linarith
  have hXP : 1 ≤ √X * P := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (by linarith)) hP
  have he : |f X * (S a X - X)| ≤ 8 * √X * P := by
    have hp := log_pos (show 1 < X by linarith)
    rw [abs_mul,f,abs_of_pos (inv_pos.mpr hp)]
    refine (mul_le_mul_of_nonneg_left (h X hX le_rfl) (inv_pos.mpr hp).le).trans ?_
    field_simp
    exact le_rfl
  have h2 : |f 2 * 2| ≤ 4 := by
    have hp := log_pos (by norm_num : (1:ℝ) < 2)
    rw [f, abs_of_pos (by positivity)]
    field_simp
    linarith [log_lb (show (2:ℝ) ≤ 2 by rfl)]
  rw [parts a X hX]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add he h2))
    (integral_bound a X P hX hPP h) |>.trans ?_)
  linarith
end PsEA

open scoped BigOperators
namespace R23

theorem weightBound (a : ℕ → ℝ) {d D X : ℝ} (hd : 1 ≤ d) (hD : 0 ≤ D)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ d)
    (hH : ∀ x : ℝ, 3 ≤ x →
      |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * Real.log (n : ℝ)) - x| ≤
        Real.sqrt x * (Real.log (2*x) * D + d * Real.log (2*x)^2))
    (hX : 3 ≤ X) (t : ℝ) (ht : 2 ≤ t) (htX : t ≤ X) :
    |(∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n * Real.log (n : ℝ)) - t| ≤
      8 * Real.sqrt t * Real.log t * (D + d * Real.log (2*X)) := by
  have h2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have ht0 : 0 < t := by linarith
  have hl : (1/2 : ℝ) ≤ Real.log t :=
    h2.trans (Real.log_le_log (by norm_num) ht)
  have hlogmul : Real.log (2*t) = Real.log 2 + Real.log t :=
    Real.log_mul (by norm_num) ht0.ne'
  have hlt : Real.log (2*t) ≤ 2 * Real.log t := by
    rw [hlogmul]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) ht]
  have hLX : 1 ≤ Real.log (2*X) := by
    have h := Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
      (by linarith : X ≠ 0)
    rw [h]
    linarith [hl, Real.log_le_log ht0 htX]
  have hstep : d ≤ D + d * Real.log (2*X) := by
    linarith [mul_le_mul_of_nonneg_left hLX (by linarith : 0 ≤ d)]
  have hs : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ t by linarith)
  have hr : 0 ≤ D+d*Real.log (2*X) := by linarith
  by_cases ht3 : 3 ≤ t
  · have hLL : Real.log (2*t) ≤ Real.log (2*X) := Real.log_le_log
      (by positivity) (by linarith)
    have hnon : 0 ≤ Real.log (2*t) := by rw [hlogmul]; linarith
    have hDD : D + d*Real.log (2*t) ≤ D + d*Real.log (2*X) := by
      linarith [mul_le_mul_of_nonneg_left hLL (by linarith : 0 ≤ d)]
    calc
      _ ≤ Real.sqrt t * (Real.log (2*t)*D + d*Real.log (2*t)^2) := hH t ht3
      _ = Real.sqrt t * (Real.log (2*t) * (D+d*Real.log (2*t))) := by ring
      _ ≤ Real.sqrt t * ((2 * Real.log t) * (D+d*Real.log (2*X))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hlt hDD (by positivity) (by linarith)) (by positivity)
      _ ≤ _ := by
        have hh : 2 * (Real.sqrt t * Real.log t * (D+d*Real.log (2*X))) ≤
            8 * (Real.sqrt t * Real.log t * (D+d*Real.log (2*X))) := by
          have hnn : 0 ≤ Real.sqrt t * Real.log t * (D+d*Real.log (2*X)) := by positivity
          linarith
        convert hh using 1 <;> ring
  · have hf : ⌊t⌋₊ = 2 := (Nat.floor_eq_iff ht0.le).2 (by norm_num; exact ⟨ht, lt_of_not_ge ht3⟩)
    rw [hf, Finset.Icc_self, Finset.sum_singleton]
    norm_num only [Nat.cast_ofNat]
    have hlogu : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
    have hah := ha 2
    have hA : 0 ≤ a 2 * Real.log 2 := mul_nonneg hah.1 (by linarith)
    have hB : a 2 * Real.log 2 ≤ d := by
      have := mul_le_mul_of_nonneg_left hlogu hah.1
      linarith
    apply abs_le.2
    have hlarge : 4 * d ≤ 8 * Real.sqrt t * Real.log t * (D+d*Real.log (2*X)) := by
      have hm : (1:ℝ) * (1/2) ≤ Real.sqrt t * Real.log t :=
        mul_le_mul hs hl (by norm_num) (by positivity)
      have hh := mul_le_mul hm hstep (by linarith : 0 ≤ d) (by positivity : 0 ≤ Real.sqrt t * Real.log t)
      linarith
    exact ⟨by linarith, by linarith⟩

end R23

theorem Conjectures.Erdos.Ea14PrimePartialSum : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℕ → ℝ) (d D : ℝ), 1 ≤ d → 0 ≤ D → (∀ n, 0 ≤ a n ∧ a n ≤ d) →
    (∀ x : ℝ, 3 ≤ x →
      |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * Real.log (n : ℝ)) - x| ≤
        Real.sqrt x * (Real.log (2*x) * D + d * Real.log (2*x)^2)) →
    ∀ X : ℝ, 3 ≤ X →
    |(∑ n ∈ Finset.Icc 2 ⌊X⌋₊, a n) - ∫ t in (2 : ℝ)..X, (Real.log t)⁻¹| ≤
      C * Real.sqrt X * (D + d * Real.log (2*X))) := by
  refine ⟨44, by norm_num, ?_⟩
  intro a d D hd hD ha hH X hX
  have h2 : 2 ≤ X := by linarith
  have lX : 1 ≤ log (2 * X) := by
    rw [log_mul (by norm_num) (by linarith : X ≠ 0)]
    linarith [PsEA.log_lb h2, PsEA.log_lb (show (2:ℝ) ≤ 2 by rfl)]
  have hP : 1 ≤ D + d * log (2*X) :=
    (one_le_mul_of_one_le_of_one_le hd lX).trans (le_add_of_nonneg_left hD)
  exact PsEA.conclude a X _ h2 hP (R23.weightBound a hd hD ha hH hX)
