import Conjectures.Goldbach.Anon03Single.AsIExpandDefs

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

/-- Change from a cofactor to the full integer in a bounded sum. -/
private lemma move_mul {d : ℕ} (hd : 0 < d) (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ Ioc 0 (X / d), f (d*m) m) =
    ∑ n ∈ Icc 1 X, if d ∣ n then f n (n/d) else 0 := by
  rw [← sum_filter]
  refine sum_nbij' (fun m => d*m) (fun n => n/d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩, dvd_mul_right d m⟩
  · intro n hn
    obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
    obtain ⟨hn,hu⟩ := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdiv) hd, Nat.div_le_div_right hu⟩
  · intro m _
    exact Nat.mul_div_cancel_left m hd
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m _
    simp only [Nat.mul_div_cancel_left _ hd]

private lemma rotate (T U V : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ T, ∑ s ∈ U, ∑ u ∈ V, ∑ v ∈ V, f n s u v) =
      ∑ s ∈ U, ∑ u ∈ V, ∑ v ∈ V, ∑ n ∈ T, f n s u v := by
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

private lemma combo_comm (z S W h X : ℕ) (F : ℕ → ℂ) :
    (combos z S W h X F).re =
      ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h, ∑ e ∈ smooth z S h,
        wt (s,e,d₁,d₂) * ∑ m ∈ Ioc 0 ((X-1) / scale (s,e,d₁,d₂)),
          (F (scale (s,e,d₁,d₂) * m - h)).re := by
  simp only [combos, box, sum_product, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d₁ _ => sum_comm

private lemma combo_fiber (z S h X s d₁ d₂ : ℕ) (F : ℕ → ℂ)
    (hd : 0 < s*d₁*d₂) :
    (∑ e ∈ smooth z S h,
        wt (s,e,d₁,d₂) * ∑ m ∈ Ioc 0 ((X-1) / scale (s,e,d₁,d₂)),
          (F (scale (s,e,d₁,d₂) * m - h)).re) =
      ∑ n ∈ Icc 1 (X-1), if s*d₁*d₂ ∣ n then
        (liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
          ((∑ e ∈ smooth z S h, if e ∣ n / (s*d₁*d₂) then (moebius e : ℝ) else 0) *
            (F (n-h)).re)
      else 0 := by
  trans ∑ e ∈ smooth z S h, ∑ n ∈ Icc 1 (X-1),
    wt (s,e,d₁,d₂) * (if s*d₁*d₂*e ∣ n then (F (n-h)).re else 0)
  · refine sum_congr rfl fun e he => ?_
    have he0 : 0 < e := (mem_Icc.mp (mem_filter.mp he).1).1
    have hscale : scale (s,e,d₁,d₂) = s*d₁*d₂*e := by simp only [scale]; ring
    simp only [hscale]
    rw [← mul_sum]
    exact congrArg (wt (s,e,d₁,d₂) * ·) (move_mul (Nat.mul_pos hd he0)
      (X-1) (fun n _ => (F (n-h)).re))
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hdn : s*d₁*d₂ ∣ n
  · rw [ite_eq_left hdn, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [Nat.dvd_div_iff_mul_dvd hdn]
    simp only [wt]
    split <;> ring
  · rw [ite_eq_right hdn]
    refine sum_eq_zero fun e _ => ?_
    rw [ite_eq_right (fun h' => hdn (dvd_trans (dvd_mul_right _ _) h')), mul_zero]

lemma first_sub_combos (z S W h X : ℕ) (F : ℕ → ℂ) :
    let P₁ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    first z S W h X F - (combos z S W h X F).re =
      ∑ n ∈ Icc 1 (X-1), ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h,
        if s*d₁*d₂ ∣ n then
          (liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
            ((if (n / (s*d₁*d₂)).Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ n / (s*d₁*d₂)) ∧
                  W < d₁*d₂*(n / (s*d₁*d₂)) then (F (n-h)).re else 0) -
              (∑ e ∈ smooth z S h,
                if e ∣ n / (s*d₁*d₂) then (moebius e : ℝ) else 0) * (F (n-h)).re)
        else 0 := by
  intro P₁
  rw [combo_comm, rotate]
  unfold first
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun s hs => sum_congr rfl fun d₁ h₁ => sum_congr rfl fun d₂ h₂ => ?_
  have hs0 : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
  have hd₁ : 0 < d₁ := (mem_Icc.mp (mem_filter.mp h₁).1).1
  have hd₂ : 0 < d₂ := (mem_Icc.mp (mem_filter.mp h₂).1).1
  have hd := Nat.mul_pos (Nat.mul_pos hs0 hd₁) hd₂
  rw [combo_fiber z S h X s d₁ d₂ F hd, move_mul hd (X-1)
      (fun n m => if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁*d₂*m then
        (F (n-h)).re else 0), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hdn : s*d₁*d₂ ∣ n
  · rw [ite_eq_left hdn, ite_eq_left hdn, ite_eq_left hdn, mul_sub]
  · rw [ite_eq_right hdn, ite_eq_right hdn, ite_eq_right hdn, mul_zero, sub_zero]

end ASingle.TI
