import Mathlib

/- Apply a real-variable mean-value estimate to complex powers. On each dyadic block use the given second moment, then absorb two logarithms into half of the exponential decay before summing a geometric majorant. -/


open Real Finset

namespace D36

lemma mass (S : ℕ → ℝ) (A : ℝ)
    (hS : ∀ X : ℕ, 2 ≤ X →
      (∑ n ∈ Finset.Ico X (2*X), (S n)^2) ≤ A*(X:ℝ)^3*(Real.log X)^4)
    (X : ℕ) (hX : 2 ≤ X) :
    ∑ n ∈ Finset.Ico X (2*X), |S n| ≤ (A+1)*(X:ℝ)^2*(Real.log X)^2 := by
  let I := Finset.Ico X (2*X)
  have hXr : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X from hX)
  have hX0 : 0 < (X:ℝ) := by linarith
  have hlg : 0 < Real.log X := Real.log_pos hXr
  let D := (X:ℝ)*(Real.log X)^2
  have hD : 0 < D := by unfold D; positivity
  have hI : I.card = X := by unfold I; rw [Nat.card_Ico]; omega
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = ∑ n ∈ I, D*|S n| := mul_sum ..
    _ ≤ ∑ n ∈ I, ((S n)^2 + D^2) := by
      apply sum_le_sum
      intro n _
      nlinarith [sq_nonneg (|S n| - D), sq_abs (S n), sq_nonneg (S n), sq_nonneg D]
    _ = (∑ n ∈ I, (S n)^2) + (X:ℝ)*D^2 := by rw [sum_add_distrib, sum_const, hI, nsmul_eq_mul]
    _ ≤ A*(X:ℝ)^3*(Real.log X)^4 + (X:ℝ)*D^2 := add_le_add_left (hS X hX) _
    _ = _ := by unfold D; ring

lemma term (s : ℂ) (hs : 1 < s.re) (n X : ℕ) (hX : 0 < X) (hn : X ≤ n) :
    ‖(n:ℂ)^(-s)-((n:ℂ)+1)^(-s)‖ ≤ ‖s‖*(X:ℝ)^(-s.re-1) := by
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hX
  have hn' : (X:ℝ) ≤ n := by exact_mod_cast hn
  have hsn : -s ≠ 0 := by
    simp only [neg_ne_zero]
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  let I := Set.Icc (n:ℝ) (n+1)
  let f := fun x : ℝ => (x:ℂ)^(-s)
  let g := fun x : ℝ => (-s)*(x:ℂ)^(-s-1)
  have hd : ∀ x ∈ I, HasDerivWithinAt f (g x) I x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (hX'.trans_le (hn'.trans hx.1)).ne' hsn).hasDerivWithinAt
  have hb : ∀ x ∈ I, ‖g x‖ ≤ ‖s‖*(X:ℝ)^(-s.re-1) := by
    intro x hx
    have hXx := hn'.trans hx.1
    unfold g
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hX'.trans_le hXx),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX' hXx (by linarith))
      (norm_nonneg _)
  have h := (convex_Icc (n:ℝ) (n+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show (n:ℝ)+1 ∈ I from ⟨by linarith,le_rfl⟩)
    (show (n:ℝ) ∈ I from ⟨le_rfl,by linarith⟩)
  simpa [f] using h

end D36


open Real Finset

namespace D36

lemma discount (s : ℝ) (hs : 1 < s) (k : ℕ) :
    let X := (2:ℝ)^k
    X^2 * Real.log X^2 * X^(-s-1) ≤ (8/(s-1)^2) * Real.exp (-((s-1)*Real.log 2/2))^k := by
  intro X
  have hX : 0 < X := by dsimp [X]; positivity
  let t := (s-1)*Real.log X/2
  have hsp : 0 < s-1 := by linarith
  have ht : 0 ≤ t := by
    have hL : 0 ≤ Real.log X := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    unfold t
    positivity
  have haux := Real.pow_div_factorial_le_exp t ht 2
  norm_num at haux
  have hb : Real.log X^2 ≤ 8/(s-1)^2 * Real.exp t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (s-1)^2)]
    unfold t at haux ⊢
    linarith
  have er : Real.exp (-((s-1)*Real.log 2/2))^k = Real.exp (-t) := by
    rw [← Real.exp_nat_mul]
    unfold t X
    rw [Real.log_pow]
    congr 1
    ring
  rw [er]
  calc
    _ = Real.log X^2 * Real.exp (-(2*t)) := by
      rw [show X^2 = Real.exp (Real.log X * 2) by
            rw [mul_comm, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hX]]
      rw [Real.rpow_def_of_pos hX, mul_comm _ (Real.log X^2), mul_assoc, ← Real.exp_add]
      congr 2
      unfold t
      ring
    _ ≤ (8/(s-1)^2 * Real.exp t) * Real.exp (-(2*t)) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show t + -(2*t) = -t by ring]

lemma geo (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-(h*Real.log 2/2))^k ≤ 8/h := by
  let t := h*Real.log 2/2
  have h1 : h/4 ≤ t := by
    unfold t
    nlinarith [Real.log_two_gt_d9]
  have ht : 0 < t := by linarith
  have h2 : t ≤ 1 := by
    unfold t
    nlinarith [Real.log_two_lt_d9]
  have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have H := summable_geometric_of_lt_one (Real.exp_pos _).le hr
  refine (H.sum_le_tsum (Finset.range N) (fun i _ => by positivity)).trans ?_
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  have he : h ≤ 8*(1 - Real.exp (-t)) := by
    rw [Real.exp_neg]
    have h3 : (1+t) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h4 : (Real.exp t)⁻¹ ≤ (1+t)⁻¹ := by simpa using one_div_le_one_div_of_le (by positivity) h3
    have h5 : h ≤ 8*(1 - (1+t)⁻¹) := by
      rw [show 1 - (1+t)⁻¹ = t / (1+t) by field_simp; ring, ← mul_div_assoc,
        le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hr) hh]
  simpa using he

end D36


open Real Finset

namespace D36

noncomputable def coeff (S : ℕ → ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (S n:ℂ)*((n:ℂ)^(-s)-((n:ℂ)+1)^(-s))

theorem block (S : ℕ → ℝ) (h1 : S 1 = 0) (A : ℝ) (hA : 0 < A)
    (hS : ∀ X : ℕ, 2 ≤ X →
      (∑ n ∈ Finset.Ico X (2*X), (S n)^2) ≤ A*(X:ℝ)^3*(Real.log X)^4)
    (s : ℂ) (hs : 1 < s.re) (k : ℕ) :
    ∑ n ∈ Finset.Ico (2^k) (2*2^k), ‖coeff S s n‖ ≤
      (A+1)*‖s‖*(8/(s.re-1)^2)*Real.exp (-((s.re-1)*Real.log 2/2))^k := by
  by_cases hk : k = 0
  · subst k
    simp [coeff,h1]
    positivity
  let X : ℕ := 2^k
  have hX : 2 ≤ X := by
    simpa [X] using (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ k by omega))
  have hX₀ : 0 < X := by omega
  calc
    _ ≤ ∑ n ∈ Finset.Ico X (2*X), |S n| *(‖s‖*(X:ℝ)^(-s.re-1)) := by
      apply sum_le_sum
      intro n hn
      have hn' : X ≤ n := (Finset.mem_Ico.mp hn).1
      rw [coeff, ite_eq_right (by omega : n ≠ 0), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (term s hs n X hX₀ hn') (abs_nonneg _)
    _ ≤ ((A+1)*(X:ℝ)^2*(Real.log X)^2)*(‖s‖*(X:ℝ)^(-s.re-1)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (mass S A hS X hX) (by positivity)
    _ = (A+1)*‖s‖*((X:ℝ)^2 * Real.log (X:ℝ)^2 * (X:ℝ)^(-s.re-1)) := by ring
    _ ≤ _ := by
      rw [mul_assoc ((A+1)*‖s‖) (8/(s.re-1)^2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [X, Nat.cast_pow, Nat.cast_ofNat] using discount s.re hs k

theorem main (S : ℕ → ℝ) (h1 : S 1 = 0)
    (hS : ∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ n ∈ Finset.Ico X (2*X), (S n)^2) ≤ A*(X:ℝ)^3*(Real.log X)^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      Summable (coeff S s) ∧ ‖∑' n, coeff S s n‖ ≤ C*‖s‖/(s.re-1)^3 := by
  obtain ⟨A,hA,h⟩ := hS
  refine ⟨64*(A+1), by positivity, ?_⟩
  intro s hs hs'
  let F := fun n : ℕ => ‖coeff S s n‖
  let B := (A+1)*‖s‖*(8/(s.re-1)^2)
  let q := Real.exp (-((s.re-1)*Real.log 2/2))
  have hpos : 0 < s.re - 1 := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have hu (N : ℕ) : ∑ n ∈ Finset.range (2^N), F n ≤
      B * ∑ k ∈ Finset.range N, q^k := by
    induction N with
    | zero => simp [F, coeff]
    | succ N ih =>
      rw [pow_succ', ← Finset.sum_range_add_sum_Ico F
          (show 2^N ≤ 2*2^N by omega), Finset.sum_range_succ, mul_add]
      exact add_le_add ih (block S h1 A hA h s hs N)
  have hv (N : ℕ) : ∑ n ∈ Finset.range N, F n ≤ 64*(A+1)*‖s‖/(s.re-1)^3 := by
    calc
      _ ≤ ∑ n ∈ Finset.range (2^N), F n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
          (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hu N
      _ ≤ B * (8/(s.re-1)) := mul_le_mul_of_nonneg_left (geo _ hpos (by linarith) N) hb
      _ = _ := by unfold B; field_simp; ring
  have hh : Summable F := summable_of_sum_range_le (fun _ => norm_nonneg _) hv
  exact ⟨summable_norm_iff.mp hh, (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_of_sum_range_le hv)⟩

end D36

theorem Conjectures.TriangleLogSaving.Am36 : open MeasureTheory in
open scoped Classical in
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b

(∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 2 ≤ X →
 (∑ n ∈ Finset.Ico X (2*X), (S n)^2) ≤ A*(X:ℝ)^3*(Real.log X)^4) →
∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
let f := fun n : ℕ => if n = 0 then (0:ℂ) else
 (S n:ℂ)*((n:ℂ)^(-s)-((n:ℂ)+1)^(-s))
Summable f ∧ ‖∑' n, f n‖ ≤ C*‖s‖/(s.re-1)^3 := by
  intro z S h
  exact D36.main S (by simp [S]) h
