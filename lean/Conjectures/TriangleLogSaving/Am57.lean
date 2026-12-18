import Mathlib

namespace Freq57

lemma far {m : ℕ} (w a v : Fin m → ℝ) (B r : ℝ) (hb : 0 ≤ B)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, 0 ≤ v i) (hr : 0 < r)
    (hg : ∀ i, 0 < |w i| → v i ≤ 2/|w i|)
    (hc : ∀ t : ℝ, r ≤ t → (∑ i, if |w i| ≤ t then a i else 0) ≤ B*t)
    (k : ℕ) (hk : ∀ i, |w i| ≤ 2^k * r) :
    (∑ i, if r < |w i| then a i * (v i)^2 else 0) ≤ 16*B/r := by
  induction k generalizing r with
  | zero =>
    have h : ∀ i, ¬ r < |w i| := fun i => not_lt.mpr (by simpa using hk i)
    simp only [h, ite_false, Finset.sum_const_zero]
    positivity
  | succ k ih =>
    have hr' : 0 < 2*r := by positivity
    have hcut := ih (2*r) hr' (fun t ht => hc t (by linarith))
      (fun i => by rw [← mul_assoc, ← pow_succ]; exact hk i)
    calc
      _ ≤ ∑ i, ((if |w i| ≤ 2*r then a i else 0)*(2/r)^2 +
            (if 2*r < |w i| then a i*(v i)^2 else 0)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases ht : |w i| ≤ 2*r
        · rw [ite_eq_left ht, ite_eq_right (not_lt.mpr ht), add_zero]
          split_ifs with hp
          · have e := (hg i (hr.trans hp)).trans
              (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hr hp.le)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv i) e 2) (ha i)
          · exact mul_nonneg (ha i) (sq_nonneg _)
        · have h : r < |w i| := by linarith
          rw [ite_eq_left h, ite_eq_left (not_le.mp ht), ite_eq_right ht, zero_mul, zero_add]
      _ ≤ (B*(2*r))*(2/r)^2 + 16*B/(2*r) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hc _ (by linarith)) (sq_nonneg _)) hcut
      _ = _ := by field_simp; ring

lemma combine {m : ℕ} (w a v : Fin m → ℝ) (D l : ℝ) (hl : 1 ≤ l)
    (hd : 0 ≤ D) (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, 0 ≤ v i)
    (hsmall : ∀ i, v i ≤ l) (hg : ∀ i, 0 < |w i| → v i ≤ 2/|w i|)
    (hc : ∀ r : ℝ, 1/l ≤ r → r ≤ 1 →
      (∑ i, if |w i| ≤ r then a i else 0) ≤ D*r*∑ i, a i) :
    (∑ i, a i * (v i)^2) ≤ 17*(1+D)*l*∑ i, a i := by
  have hl' : 0 < l := by linarith
  let M := ∑ i, a i
  let B := (1+D)*M
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => ha i
  have hm' : M ≤ B := by unfold B; nlinarith
  have hb : 0 ≤ B := hm.trans hm'
  have he (r : ℝ) (hr : 1/l ≤ r) : (∑ i, if |w i| ≤ r then a i else 0) ≤ B*r := by
    have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
    by_cases hu : r ≤ 1
    · refine (hc _ hr hu).trans ?_
      change D*r*M ≤ (1+D)*M*r
      nlinarith
    · refine le_trans (b := M) ?_ (hm'.trans (le_mul_of_one_le_right hb (by linarith)))
      exact Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact ha i
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ i, |w i|)*l) (by norm_num : (1:ℝ) < 2)
  have hk' (i : Fin m) : |w i| ≤ 2^k * (1/l) := by
    refine le_trans (Finset.single_le_sum (f:=fun i => |w i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)) ?_
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hl']
    exact hk.le
  have hfar := far w a v B (1/l) hb ha hv (by positivity) hg he k hk'
  calc
    _ ≤ ∑ i, ((if |w i| ≤ 1/l then a i else 0)*l^2 +
        (if 1/l < |w i| then a i*(v i)^2 else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : |w i| ≤ 1/l
      · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv i) (hsmall i) 2) (ha i)
      · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_mul, zero_add]
    _ ≤ B*(1/l)*l^2 + 16*B/(1/l) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (he _ le_rfl) (sq_nonneg _)) hfar
    _ = _ := by unfold B M; field_simp; ring

end Freq57

open MeasureTheory Set

theorem Conjectures.TriangleLogSaving.Am57 : open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (w a : Fin m → ℝ) (l D : ℝ),
1 ≤ l → 0 ≤ D → (∀ i, 0 ≤ a i) →
let M := ∑ i, a i
(∀ r : ℝ, 1/l ≤ r → r ≤ 1 →
  (∑ i, if |w i| ≤ r then a i else 0) ≤ D*r*M) →
(∑ i, a i * ‖∫ t in Set.Icc (0:ℝ) l, e (w i*t)‖^2) ≤ C*(1+D)*l*M := by
  intro e
  refine ⟨17, by norm_num, ?_⟩
  intro m w a l D hl hd ha M hc
  have hl' : 0 ≤ l := by linarith
  refine Freq57.combine w a (fun i => ‖∫ t in Icc (0:ℝ) l, e (w i*t)‖) D l hl hd ha
    (fun _ => norm_nonneg _) ?_ ?_ hc
  · intro i
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl']
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t : ℝ => e (w i*t)) (a:=0) (b:=l) (C:=1)
      (fun _ _ => (Complex.norm_exp_I_mul_ofReal _).le)
    simpa only [one_mul, sub_zero, abs_of_nonneg hl'] using h
  · intro i hi
    have hn : Complex.I * (w i:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (abs_pos.mp hi))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl']
    dsimp [e]
    simp_rw [Complex.ofReal_mul, ← mul_assoc]
    rw [integral_exp_mul_complex hn, norm_div, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul]
    apply div_le_div_of_nonneg_right _ hi.le
    refine (norm_sub_le _ _).trans ?_
    simp only [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    norm_num
