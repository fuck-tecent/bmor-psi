import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperDifference

/-!
A single majorant for first differences, independent of the modulus,
dilation and phase. The three weighted sums match the lengths in
two successive applications of Abel summation.
-/
noncomputable section
namespace Dwork.FKM
open Finset

theorem twHat_vanish {Q T α : ℝ} {u : ℤ} (hu : 2*(Q/3) ≤ |(u:ℝ)|) :
    twHat Q T α u = 0 := by
  rw [twHat,chi_vanish hu,Complex.ofReal_zero,zero_mul]

theorem twHat_endpoint {Q T α : ℝ} {D : ℕ} {σ : ℤ} (hs : |σ|=1)
    (hQ : Q ≤ (D:ℝ)) : twHat Q T α (σ*(D+1)) = 0 := by
  refine twHat_vanish ?_
  have hs' : |(σ:ℝ)| = 1 := by exact_mod_cast hs
  push_cast
  rw [abs_mul,hs',one_mul,abs_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) D]

private theorem harmonic_sum_le {A : ℝ} (ha : 0 ≤ A) (D : ℕ) {w : ℕ → ℝ}
    (hw : ∀ j : ℕ, 1 ≤ j → j*w j ≤ A) :
    (∑ j ∈ Icc 1 D, w j) ≤ A*(1+Real.log D) := by
  have hh := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh ha)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hp := (mem_Icc.mp hj).1
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0<(j:ℝ)),mul_comm]
  exact hw j hp

private theorem sqrt_cost {a b j X Y : ℝ} (hx : 0<X) (hy : 0<Y) (hb : 1≤b)
    (ha : 0≤a) (hj : 0≤j) (h1 : j*a ≤ 10^6*b*Y) (h2 : j^2*a ≤ 10^6*b^2*X) :
    j*(Real.sqrt j*a) ≤ 10^6*b^2*Real.sqrt (X*Y) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (j*a)*(j^2*a) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hj]
      ring
    _ ≤ (10^6*b*Y)*(10^6*b^2*X) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (10^6*b^2*Y)*(10^6*b^2*X) := by
      have h : b ≤ b^2 := le_self_pow₀ hb (by decide)
      gcongr
    _ = _ := by
      rw [mul_pow (10^6*b^2) _,Real.sq_sqrt (by positivity : 0≤X*Y)]
      ring

theorem twHat_variation (D:ℕ) {X Y B:ℝ} (hX:0<X) (hY:0<Y) (hB:1≤B) :
    ∃ w:ℕ→ℝ, (∀ j,0≤w j) ∧
      (∀ {Q T α : ℝ} {σ : ℤ}, 0<Q → Q≤X → 1/2≤T → T≤Y → T≤Q →
        |α| *T≤B → |σ|=1 → ∀ j:ℕ, 1≤j →
        ‖twHat Q T α (σ*j) - twHat Q T α (σ*(j+1))‖ ≤ w j) ∧
      (∑ j∈Icc 1 D, w j) ≤ 10^6*B*Y*(1+Real.log D) ∧
      (∑ j∈Icc 1 D, (j:ℝ)*w j) ≤ 10^6*B^2*X*(1+Real.log D) ∧
      (∑ j∈Icc 1 D, Real.sqrt (j:ℝ)*w j) ≤ 10^6*B^2*Real.sqrt (X*Y)*(1+Real.log D) := by
  let w (j : ℕ) := min (10^6*B*Y/j) (10^6*B^2*X/(j:ℝ)^2)
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have hw₁ (j : ℕ) (hj : 1 ≤ j) : (j:ℝ)*w j ≤ 10^6*B*Y := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0<(j:ℝ))).mp (min_le_left _ _)
  have hw₂ (j : ℕ) (hj : 1 ≤ j) : (j:ℝ)^2*w j ≤ 10^6*B^2*X := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0<(j:ℝ)^2)).mp (min_le_right _ _)
  refine ⟨w,hw,?_,harmonic_sum_le (by positivity) D hw₁,?_,?_⟩
  · intro Q T α σ hQ hQX hT hTY hTQ hα hσ j hj
    have hσ' : |(σ:ℝ)|=1 := by exact_mod_cast hσ
    have hju : |(↑(σ*j : ℤ):ℝ)| = (j:ℝ) := by
      push_cast
      rw [abs_mul,hσ',one_mul,abs_of_nonneg (by positivity)]
    have hstep : |(↑(σ*j : ℤ):ℝ) - (↑(σ*(j+1) : ℤ):ℝ)|=1 := by
      push_cast
      rw [show (σ:ℝ)*j-σ*(j+1) = -σ by ring,abs_neg,hσ']
    have hd : |(↑(σ*(j+1) : ℤ):ℝ)| = |(↑(σ*j : ℤ):ℝ)| + 1 := by
      rw [hju]
      push_cast
      rw [abs_mul,hσ',one_mul,abs_of_nonneg (by positivity)]
    obtain ⟨ha,hb⟩ := Taper.twHat_diff hQ hT hTQ hB hα hd hstep
    rw [hju,mul_comm] at ha
    rw [hju,mul_comm] at hb
    exact le_min
      ((le_div_iff₀ (by positivity : 0<(j:ℝ))).mpr
        (ha.trans (mul_le_mul_of_nonneg_left hTY (by positivity))))
      ((le_div_iff₀ (by positivity : 0<(j:ℝ)^2)).mpr
        (hb.trans (mul_le_mul_of_nonneg_left hQX (by positivity))))
  · refine harmonic_sum_le (by positivity) D fun j hj => ?_
    rw [← mul_assoc, ← sq]
    exact hw₂ j hj
  · exact harmonic_sum_le (by positivity) D fun j hj =>
      sqrt_cost hX hY hB (hw j) (by positivity) (hw₁ j hj) (hw₂ j hj)

end Dwork.FKM
