import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileLimit

/-! A pair of unit-height windows with fixed transverse overlap.
The use of signed moduli and the profile follow CrossEntry. -/

noncomputable section
open Finset MeasureTheory Dwork.Tau.Mean.Geom
open scoped Classical ComplexConjugate
namespace TDAP.Geo.Grid

def width : ℝ := 1 / 10^6

theorem width_pos : 0 < width := by norm_num [width]
theorem width_le : width ≤ 1 := by norm_num [width]

def win (a b : ℝ) : Beta := fun t =>
  if t.1 ∈ Set.Icc (1:ℝ) 2 ∧ t.2 ∈ Set.Icc a b then 1 else 0

private theorem win_mem {a b : ℝ} {t : ℝ × ℝ} (h : win a b t ≠ 0) :
    t.1 ∈ Set.Icc (1:ℝ) 2 ∧ t.2 ∈ Set.Icc a b := by
  by_contra he
  exact h (ite_eq_right he)

private theorem win_good {a b : ℝ} (h₁ : -10 ≤ a) (h₂ : b ≤ 10) : GoodBeta (win a b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact measurable_const.ite ((measurable_fst measurableSet_Icc).inter
      (measurable_snd measurableSet_Icc)) measurable_const
  · intro t
    unfold win
    split <;> simp
  · intro t ht
    obtain ⟨⟨hl,hu⟩,ha,hb⟩ := win_mem ht
    exact ⟨by linarith,by linarith, abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem win_inside : inside width (win (-10) 10) (win 0 width) := by
  refine ⟨win_good le_rfl le_rfl,win_good (by norm_num) (by linarith [width_le]),?_⟩
  intro t ht
  have h := (win_mem ht).2
  rw [abs_of_nonneg h.1]
  exact h.2

theorem win_chart (z : ℝ) (t : Domain) (ht : win (-10) 10 (t.1.1,t.2) ≠ 0)
    (ht' : win 0 width (t.1.2,t.2-z/(t.1.1*t.1.2)) ≠ 0) : chart z t ∈ region := by
  have h := win_mem ht
  have h' := win_mem ht'
  simp only [Set.mem_Icc] at h h'
  obtain ⟨⟨hu,hu'⟩,hy,hy'⟩ := h
  obtain ⟨⟨hv,hv'⟩,hw,hw'⟩ := h'
  intro i
  fin_cases i
  · change |t.1.1| ≤ 10
    rw [abs_of_nonneg (by linarith)]
    linarith
  · exact abs_le.mpr ⟨hy,hy'⟩
  · change |t.1.2| ≤ 10
    rw [abs_of_nonneg (by linarith)]
    linarith
  · change |t.2-z/(t.1.1*t.1.2)| ≤ 10
    rw [abs_of_nonneg hw]
    linarith [width_le]

private lemma win_y {z : ℝ} (hz : z ∈ Set.Icc (1/2:ℝ) 3)
    (u v : ℝ) :
    (∫ y : ℝ, win (-10) 10 (u,y) * conj (win 0 width (v,y-z/(u*v)))) =
      if u ∈ Set.Icc (1:ℝ) 2 ∧ v ∈ Set.Icc (1:ℝ) 2 then (width:ℂ) else 0 := by
  by_cases h : u ∈ Set.Icc (1:ℝ) 2 ∧ v ∈ Set.Icc (1:ℝ) 2
  · rw [ite_eq_left h]
    have hp : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le h.1.1 h.2.1
    have hq : 0 ≤ z/(u*v) := div_nonneg (by linarith [hz.1]) (by linarith)
    have hr : z/(u*v) ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith [hz.2])
    let I := Set.Icc (z/(u*v)) (z/(u*v)+width)
    have he : (fun y : ℝ => win (-10) 10 (u,y) * conj (win 0 width (v,y-z/(u*v)))) =
        I.indicator (fun _ => (1:ℂ)) := by
      funext y
      have hy : y-z/(u*v) ∈ Set.Icc 0 width ↔ y ∈ I := by
        simp only [I, Set.mem_Icc]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      by_cases hj : y ∈ I
      · have ha : y ∈ Set.Icc (-10:ℝ) 10 :=
          ⟨by linarith [show z/(u*v) ≤ y from hj.1],
           by linarith [show y ≤ z/(u*v)+width from hj.2,width_le]⟩
        simp [win,h.1,h.2,ha,hy,hj]
      · simp [win,h.1,h.2,hy,hj]
    rw [he,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
    simp [max_eq_left width_pos.le,Complex.real_smul]
  · rw [ite_eq_right h]
    push Not at h
    by_cases hu : u ∈ Set.Icc (1:ℝ) 2
    · simp [win,h hu]
    · simp [win,hu]

private lemma win_mass (z : ℝ) (hz : z ∈ Set.Icc (1/2:ℝ) 3) :
    profile (win (-10) 10) (win 0 width) 1 1 0 0 z = width := by
  have he : expo 0 = 1 := by simp [expo]
  have hue (u : ℝ) :
      (∫ v : ℝ, if u ∈ Set.Icc (1:ℝ) 2 ∧ v ∈ Set.Icc (1:ℝ) 2
        then (width:ℂ) else 0) = (Set.Icc (1:ℝ) 2).indicator (fun _ => (width:ℂ)) u := by
    by_cases h : u ∈ Set.Icc (1:ℝ) 2
    · simp only [h,true_and,Set.indicator_of_mem]
      have heq : (fun v : ℝ => if v ∈ Set.Icc (1:ℝ) 2 then (width:ℂ) else 0) =
          (Set.Icc (1:ℝ) 2).indicator (fun _ => (width:ℂ)) := by
        funext v
        by_cases hv : v ∈ Set.Icc (1:ℝ) 2 <;> simp [hv]
      rw [heq,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
      norm_num
    · simp [h]
  simp only [profile,Int.cast_zero,neg_zero,zero_mul,zero_div,sub_zero,he,mul_one]
  simp_rw [win_y hz,hue]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
  norm_num

def target (B : ℕ → ℝ → ℂ) (T Y : ℝ) (l σ : ℤ) : Family :=
  fun n => cancel (B n) ((l:ℝ)/T) (((σ*(n:ℤ):ℤ):ℝ)/Y)

private theorem win_cancel (B : ℕ → ℝ → ℂ) (T Y : ℝ) (l σ : ℤ) (n : ℕ)
    (z : ℝ) (t : Domain) :
    line T Y l σ (target B T Y l σ) (win (-10) 10) (win 0 width) n z t =
    B n z * weight (win (-10) 10) (win 0 width) 1 1 0 0 z t := by
  by_cases hx : win (-10) 10 (t.1.1,t.2) = 0
  · simp [line,weight,hx]
  by_cases hy : win 0 width (t.1.2,t.2-z/(t.1.1*t.1.2)) = 0
  · simp [line,weight,hy]
  have hu : 1 ≤ t.1.1 := (win_mem hx).1.1
  have hv : 1 ≤ t.1.2 := (win_mem hy).1.1
  have hvu : t.1.1*t.1.2 ≠ 0 := by
    have h := one_le_mul_of_one_le_of_one_le hu hv
    linarith
  have hz : t.1.1*t.1.2*(t.2 - (t.2 - z/(t.1.1*t.1.2))) = z := by
    rw [sub_sub_cancel,mul_div_cancel₀ _ hvu]
  have he : expo 0 = 1 := by simp [expo]
  simp only [line,target,cancel,show chart z t 0 = t.1.1 from rfl,
    show chart z t 1 = t.2 from rfl, show chart z t 2 = t.1.2 from rfl,
    show chart z t 3 = t.2-z/(t.1.1*t.1.2) from rfl,hz,weight,Int.cast_zero,neg_zero,zero_mul,zero_div,
    sub_zero,he,mul_one]
  rw [mul_assoc, mul_left_comm (expo _) _ (expo _), ← expo_add]
  have he' : (l:ℝ) / T * t.1.2 / (z*t.1.1) +
      ((σ * (n:ℤ) : ℤ):ℝ) / Y * t.1.1 / (z*t.1.2) +
      (-(l:ℝ) * t.1.2 / (T*z*t.1.1) - ((σ*(n:ℤ):ℤ):ℝ) * t.1.1 / (Y*z*t.1.2)) = 0 := by ring
  rw [he',he,mul_one]

theorem win_exact (B : ℕ → ℝ → ℂ) (T Y : ℝ) (l σ : ℤ) (n : ℕ)
    (hs : Function.support (B n) ⊆ Set.Icc (1/2:ℝ) 3) (z : ℝ) :
    (∫ t, line T Y l σ (target B T Y l σ) (win (-10) 10) (win 0 width) n z t) =
      B n z * (width:ℂ) := by
  simp_rw [win_cancel]
  rw [integral_const_mul]
  unfold weight
  rw [← profile_eq_integral win_inside.1 win_inside.2.1]
  by_cases h : z ∈ Set.Icc (1/2:ℝ) 3
  · rw [win_mass z h]
  · have he : B n z = 0 := by by_contra h'; exact h (hs h')
    rw [he,zero_mul,zero_mul]

end TDAP.Geo.Grid
end
