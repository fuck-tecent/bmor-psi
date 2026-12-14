import Conjectures.Goldbach.PcSingleStepFourierMoments.VectorCases
import Conjectures.Goldbach.PcSingleStepFourierMoments.ScalarCases

noncomputable section
open Real Finset
namespace PCMom

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {b m : ℕ}

theorem norm_bounds (m : ℕ) (u v : H) (x : ℝ) :
    ‖T m (pair u v) x‖ ≤ G m x*‖U u v‖ + G m (x+1/2)*‖V u v‖ ∧
    G m x*‖U u v‖ ≤ ‖T m (pair u v) x‖ + G m (x+1/2)*‖V u v‖ ∧
    G m (x+1/2)*‖V u v‖ ≤ ‖T m (pair u v) x‖ + G m x*‖U u v‖ := by
  rw [twoK,G,G,← norm_smul,← norm_smul]
  generalize K m x • U u v = A
  generalize K m (x+1/2) • V u v = B
  refine ⟨norm_add_le _ _,?_,?_⟩
  · simpa only [add_sub_cancel_right] using norm_sub_le (A+B) B
  · simpa only [add_sub_cancel_left] using norm_sub_le (A+B) A

theorem normalized {s : ℝ} (hs : 0 < s) (hm : Odd m) (u v : H)
    (he : s^2 = energy m (pair u v)) :
    Two m (‖U u v‖/s) (‖V u v‖/s) (fun x => ‖T m (pair u v) x‖/s) := by
  obtain ⟨h1,h2⟩ := uvBound hm u v
  rw [← he] at h1 h2
  refine ⟨by positivity,by positivity,?_,?_,fun _ => by positivity,?_,?_,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h2
  · rw [div_pow,div_pow,← add_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact h1
  · intro x k
    rw [twoK,twoK,Kper,add_right_comm x (k:ℝ),Kper]
  · intro x
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (norm_bounds m u v x).1 hs.le
  · intro x
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (norm_bounds m u v x).2.1 hs.le
  · intro x
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (norm_bounds m u v x).2.2 hs.le

theorem normal_sum {F : ℕ → H} {s : ℝ} (hs : 0 < s) (hmb : m ≤ b)
    (he : s^2 = energy m F) (t : ℝ) :
    samples b t (fun x => (‖T m F x‖/s)^2) = (b:ℝ)/m := by
  have h := parseval hmb F t
  unfold samples at *
  simp only [div_pow,← sum_div,h,← he,mul_div_cancel_right₀ _ (by positivity : s^2 ≠ 0)]

theorem normal_restore {F : ℕ → H} {s : ℝ} (hs : 0 < s)
    (he : s^2 = energy m F) (t : ℝ) :
    samples b t (fun x => P (‖T m F x‖/s)) * energy m F ^ (7/8:ℝ) =
      samples b t (fun x => P ‖T m F x‖) := by
  have h : energy m F ^ (7/8:ℝ) = P s := by
    rw [← he,← rpow_natCast_mul hs.le]
    norm_num [P]
  rw [h,samples,samples,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← pmul (by positivity) hs.le,div_mul_cancel₀ _ hs.ne']

theorem vectorAll (hm : Odd m) (hmb : m ≤ b) (h : Vector b m) (t : ℝ) (u v : H) :
    samples b t (fun x => P ‖T m (pair u v) x‖) ≤
      (b:ℝ)^(3/50:ℝ) * energy m (pair u v) ^ (7/8:ℝ) := by
  have hn : 0 ≤ energy m (pair u v) := by unfold energy; positivity
  rcases hn.eq_or_lt with he|he
  · have h0 := parseval hmb (pair u v) t
    rw [← he,mul_zero,samples] at h0
    have hx := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0
    rw [samples,sum_eq_zero]
    · positivity
    intro i hi
    have hz := sq_eq_zero_iff.mp (hx i hi)
    rw [hz,P,zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  · have hs := sqrt_pos.mpr he
    have hh := sq_sqrt hn
    have hc := h _ _ _ (normalized hs hm u v hh) t (normal_sum hs hmb hh t)
    rw [← normal_restore hs hh]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem scalarCases
    (h : (100 ≤ b ∧ (m = b-2 ∨ m = b-1 ∨ m = b)) ∨
      (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)) :
    0 < b ∧ Scalar b m := by
  rcases h with ⟨hb,hm⟩|⟨hb,_,_,hm,ht⟩
  · refine ⟨by omega,?_⟩
    rcases hm with hm|hm|hm
    · by_cases hh : b < 115
      · exact short hb hh hm
      · exact range_two (by omega) hm
    · exact range_one hb hm
    · exact range_eq hb hm
  · exact ⟨by omega,range_multi (by omega) (by omega)⟩

theorem vectorCases
    (h : (101 ≤ b ∧ Odd b ∧ (m = b-2 ∨ m = b)) ∨
      (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)) :
    Odd m ∧ m ≤ b ∧ Vector b m := by
  rcases h with ⟨hb,ho,hm⟩|⟨hb,ho,hm,hl,hu⟩
  · rcases hm with hm|hm
    · have hm' : Odd m := by
        obtain ⟨k,hk⟩ := ho
        exact ⟨k-1,by omega⟩
      exact ⟨hm',by omega,range_vo hb hm ho hm'⟩
    · subst m
      exact ⟨ho,le_rfl,range_ve hb rfl ho ho⟩
  · exact ⟨hm,hu,range_vm (by omega) (by omega) ho hm⟩

end PCMom
