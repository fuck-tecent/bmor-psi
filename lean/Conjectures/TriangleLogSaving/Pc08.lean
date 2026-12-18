import Mathlib
import Conjectures.TriangleLogSaving.Z01c

namespace PcT

open MeasureTheory Finset Real

noncomputable section

private def win (t : ℝ) := (1 - Real.cos t) / t ^ 2
private def mass : ℝ := ∫ t : ℝ, win t
private def tri (d : ℝ) := max 0 (1 - |d|)
private def po (t : ℝ) := Real.exp (-2 * |t|)
private def rat (d : ℝ) := 4 / (4 + d ^ 2)
private def Q (n : ℕ) (y a : Fin n → ℝ) (w : ℝ → ℝ) (s : ℝ) :=
  ∑ i : Fin n, ∑ j : Fin n, a i * a j * w (y i - y j) * Real.cos ((y i - y j) * s)
private def sqF (n : ℕ) (y a : Fin n → ℝ) (s : ℝ) :=
  ∑ i : Fin n, ∑ j : Fin n, a i * a j * Real.cos ((y i - y j) * s)

private lemma winInt : Integrable win := by
  have hm : Measurable win := by
    unfold win
    fun_prop
  refine (integrable_inv_one_add_sq.const_mul (4:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  change ‖win t‖ ≤ (4:ℝ) * (1+t^2)⁻¹
  have hn : 0 ≤ win t := div_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (sq_nonneg t)
  rw [Real.norm_eq_abs, abs_of_nonneg hn, win, ← div_eq_mul_inv]
  by_cases ht : t = 0
  · subst t
    norm_num
  have h1 := Real.one_sub_sq_div_two_lt_cos ht
  have h2 := mul_le_mul_of_nonneg_right
    (show 1-Real.cos t ≤ 2 by linarith [Real.neg_one_le_cos t]) (sq_nonneg t)
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero ht) (by positivity)]
  linarith [sq_nonneg t]

private noncomputable def freqWin (a t : ℝ) := (1-Real.cos (a*t))/t^2

private lemma freqScale (a : ℝ) : freqWin a = fun t => a^2 * win (a*t) := by
  funext t
  by_cases ha : a = 0
  · simp [ha, freqWin]
  by_cases ht : t = 0
  · simp [ht, freqWin, win]
  unfold freqWin win
  rw [mul_pow]
  field_simp

private lemma freqInt (a : ℝ) : Integrable (freqWin a) := by
  rw [freqScale]
  by_cases ha : a = 0
  · simp [ha]
  exact (winInt.comp_mul_left' ha).const_mul _

private lemma freqMass (a : ℝ) : (∫ t : ℝ, freqWin a t) = mass * |a| := by
  rw [freqScale, integral_const_mul, Measure.integral_comp_mul_left win a,
    smul_eq_mul, abs_inv, mass]
  by_cases ha : a = 0
  · simp [ha]
  rw [← sq_abs]
  have h : |a| ≠ 0 := abs_ne_zero.mpr ha
  field_simp

private lemma tentCoef (d : ℝ) :
    (1/2:ℝ) * (|d+1|+|d-1|) - |d| = tri d := by
  unfold tri
  rcases le_total d (-1) with hlo | hlo
  · rw [abs_of_nonpos (show d+1 ≤ 0 by linarith),
      abs_of_nonpos (show d-1 ≤ 0 by linarith),
      abs_of_nonpos (show d ≤ 0 by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total 1 d with hhi | hhi
  · rw [abs_of_nonneg (show 0 ≤ d+1 by linarith),
      abs_of_nonneg (show 0 ≤ d-1 by linarith),
      abs_of_nonneg (show 0 ≤ d by linarith), max_eq_left (by linarith)]
    ring
  have hd : |d| ≤ 1 := abs_le.mpr ⟨hlo,hhi⟩
  rw [abs_of_nonneg (show 0 ≤ d+1 by linarith),
    abs_of_nonpos (show d-1 ≤ 0 by linarith), max_eq_right (by linarith)]
  ring

private lemma tent (d : ℝ) :
    (∫ t : ℝ, win t * Real.cos (d*t)) = mass * tri d := by
  have he : (fun t : ℝ => win t * Real.cos (d*t)) =
      fun t => (1/2:ℝ) * (freqWin (d+1) t + freqWin (d-1) t) - freqWin d t := by
    funext t
    unfold freqWin win
    rw [add_mul d 1, sub_mul d 1, one_mul, Real.cos_add, Real.cos_sub]
    ring
  have hsum : Integrable (fun t => (1/2:ℝ) * (freqWin (d+1) t + freqWin (d-1) t)) :=
    ((freqInt (d+1)).add (freqInt (d-1))).const_mul _
  rw [he, integral_sub hsum (freqInt d), integral_const_mul, integral_add (freqInt (d+1)) (freqInt (d-1)),
    freqMass, freqMass, freqMass, ← tentCoef]
  ring

private lemma winPos (t : ℝ) : 0 ≤ win t :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (sq_nonneg t)

private lemma winMul (t : ℝ) : win t * t^2 = 1 - Real.cos t := by
  by_cases h : t = 0
  · simp [h]
  · exact div_mul_cancel₀ _ (pow_ne_zero 2 h)

private lemma major (t : ℝ) :
    po t ≤ (1+Real.pi)^2 * (win t + win (t-Real.pi)) := by
  have he : |t| + Real.pi ≤ (1+Real.pi) * Real.exp |t| := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg t)) Real.pi_pos.le
    linarith [Real.add_one_le_exp |t|]
  have hmul (u : ℝ) (hu : |u| ≤ |t| + Real.pi) :
      1 - Real.cos u ≤ win u * ((1+Real.pi) * Real.exp |t|)^2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg u) (hu.trans he) 2
    rw [sq_abs] at hsq
    rw [← winMul u]
    exact mul_le_mul_of_nonneg_left hsq (winPos u)
  have h0 := hmul t (le_add_of_nonneg_right Real.pi_pos.le)
  have h1 := hmul (t-Real.pi) (by simpa only [abs_of_pos Real.pi_pos] using abs_sub t Real.pi)
  rw [Real.cos_sub_pi] at h1
  have h : 1 ≤ (win t + win (t-Real.pi)) * ((1+Real.pi) * Real.exp |t|)^2 := by
    rw [add_mul]
    linarith only [h0,h1]
  have hcancel : po t * (Real.exp |t|)^2 = 1 := by
    unfold po
    rw [sq, ← Real.exp_add, ← Real.exp_add,
      show -2*|t| + (|t| + |t|) = 0 by ring, Real.exp_zero]
  calc
    _ = po t * 1 := (mul_one _).symm
    _ ≤ po t * ((win t + win (t-Real.pi)) * ((1+Real.pi) * Real.exp |t|)^2) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = (1+Real.pi)^2 * (win t + win (t-Real.pi)) * (po t * (Real.exp |t|)^2) := by ring
    _ = _ := by rw [hcancel, mul_one]

private lemma ratFourier (d : ℝ) :
    (∫ t : ℝ, po t * Real.cos (d*t)) = 1 * rat d := by
  let f := fun t : ℝ => (po t : ℂ) * Complex.exp (Complex.I * (d:ℂ) * (t:ℂ))
  have hf : (∫ t : ℝ, f t) = (rat d : ℂ) :=
    Conjectures.TriangleLogSaving.Z01cAux.integral_exp_neg_two_abs_mul_exp d
  have hi : Integrable f := by
    apply Integrable.of_integral_ne_zero
    rw [hf, Complex.ofReal_ne_zero]
    exact ne_of_gt (by unfold rat; positivity)
  have hreal (t : ℝ) : (f t).re = po t * Real.cos (d*t) := by
    dsimp only [f]
    rw [show Complex.I * (d:ℂ) * (t:ℂ) = ((d*t:ℝ):ℂ) * Complex.I by push_cast; ring]
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp
  have hr := ContinuousLinearMap.integral_comp_comm Complex.reCLM hi
  simp only [Complex.reCLM_apply, hreal, hf, Complex.ofReal_re] at hr
  rw [one_mul]
  exact hr

private lemma massPos (hi : Integrable win) : 0 < mass := by
  have hpo : (∫ t : ℝ, po t) = 1 := by
    simpa [rat] using ratFourier 0
  have hi' := hi.comp_sub_right Real.pi
  have hip : Integrable po := Conjectures.TriangleLogSaving.Z01cAux.integrable_exp_neg_two_abs
  have h : (∫ t : ℝ, po t) ≤
      ∫ t : ℝ, (1+Real.pi)^2 * (win t + win (t-Real.pi)) :=
    integral_mono hip ((hi.add hi').const_mul _) major
  rw [hpo, integral_const_mul, integral_add hi hi', integral_sub_right_eq_self win Real.pi] at h
  change 1 ≤ (1+Real.pi)^2 * (mass + mass) at h
  by_contra! hn
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+Real.pi)) (add_nonpos hn hn)]

private lemma sqPos (n : ℕ) (y a : Fin n → ℝ) (s : ℝ) :
    0 ≤ sqF n y a s := by
  let X := fun i => a i * Real.cos (y i*s)
  let Y := fun i => a i * Real.sin (y i*s)
  have decomp : sqF n y a s = (∑ i, X i)^2 + (∑ i, Y i)^2 := by
    unfold sqF
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold X Y
    rw [sub_mul, Real.cos_sub]
    ring
  rw [decomp]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma represent (n : ℕ) (y a : Fin n → ℝ) (s : ℝ) (f w : ℝ → ℝ) (c : ℝ)
    (fi : Integrable f) (fe : ∀ t, f (-t) = f t)
    (ft : ∀ d : ℝ, (∫ t : ℝ, f t * Real.cos (d*t)) = c*w d) :
    Integrable (fun t => f t * sqF n y a (s+t)) ∧
    (∫ t : ℝ, f t * sqF n y a (s+t)) = c*Q n y a w s := by
  have shift (d : ℝ) :
      Integrable (fun t => f t * Real.cos (d*(s+t))) ∧
      (∫ t : ℝ, f t * Real.cos (d*(s+t))) = c*w d * Real.cos (d*s) := by
    have ic : Integrable (fun t => f t * Real.cos (d*t)) := by
      apply fi.mul_bdd (c := 1)
      · exact (show Continuous (fun t : ℝ => Real.cos (d*t)) by fun_prop).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun t => by
          simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (d*t)
    have is' : Integrable (fun t => f t * Real.sin (d*t)) := by
      apply fi.mul_bdd (c := 1)
      · exact (show Continuous (fun t : ℝ => Real.sin (d*t)) by fun_prop).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun t => by
          simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (d*t)
    have hz : (∫ t : ℝ, f t * Real.sin (d*t)) = 0 := by
      have e : (∫ t : ℝ, f (-t) * Real.sin (d * -t)) = ∫ t : ℝ, f t * Real.sin (d*t) :=
        MeasureTheory.integral_neg_eq_self (fun t : ℝ => f t * Real.sin (d*t)) volume
      have ho (t : ℝ) : f (-t) * Real.sin (d * -t) = -(f t * Real.sin (d*t)) := by
        rw [fe, mul_neg, Real.sin_neg, mul_neg]
      simp_rw [ho, MeasureTheory.integral_neg] at e
      linarith only [e]
    have ht (t : ℝ) : f t * Real.cos (d*(s+t)) =
        f t * Real.cos (d*t) * Real.cos (d*s) - f t * Real.sin (d*t) * Real.sin (d*s) := by
      rw [mul_add, Real.cos_add]
      ring
    simp_rw [ht]
    refine ⟨(ic.mul_const _).sub (is'.mul_const _), ?_⟩
    rw [integral_sub (ic.mul_const _) (is'.mul_const _), integral_mul_const,
      integral_mul_const, ft d, hz, zero_mul, sub_zero]
  let g (i j : Fin n) (t : ℝ) := f t * Real.cos ((y i-y j)*(s+t)) * (a i*a j)
  have hg (i j : Fin n) : Integrable (g i j) := (shift (y i-y j)).1.mul_const _
  have hg' (i : Fin n) : Integrable (fun t => ∑ j : Fin n, g i j t) :=
    integrable_finsetSum _ fun j _ => hg i j
  have he (t : ℝ) : f t * sqF n y a (s+t) = ∑ i : Fin n, ∑ j : Fin n, g i j t := by
    unfold sqF
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold g
    ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hg' i), ?_⟩
  unfold Q
  rw [integral_finsetSum _ (fun i _ => hg' i), Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hg i j), Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold g
  rw [integral_mul_const, (shift (y i-y j)).2]
  ring

private lemma cmp (n : ℕ) (y a : Fin n → ℝ) (s : ℝ) :
    0 ≤ Q n y a tri s ∧ 0 ≤ Q n y a rat s ∧
    Q n y a rat s ≤ ((1 + Real.pi)^2 * mass) *
      (Q n y a tri s + Q n y a tri (s + Real.pi)) := by
  have we : ∀ t, win (-t) = win t := by
    intro t
    simp only [win, Real.cos_neg, neg_sq]
  have pe : ∀ t, po (-t) = po t := by
    intro t
    simp only [po, abs_neg]
  have pi' : Integrable po :=
    Conjectures.TriangleLogSaving.Z01cAux.integrable_exp_neg_two_abs
  obtain ⟨ip, hp⟩ := represent n y a s po rat 1 pi' pe ratFourier
  obtain ⟨ib, hb⟩ := represent n y a s win tri mass winInt we tent
  obtain ⟨it, ht⟩ := represent n y a (s+Real.pi) win tri mass winInt we tent
  rw [one_mul] at hp
  refine ⟨?_, ?_, ?_⟩
  · have hn : 0 ≤ mass * Q n y a tri s := by
      rw [← hb]
      exact integral_nonneg (fun t => mul_nonneg (winPos t) (sqPos n y a (s+t)))
    exact nonneg_of_mul_nonneg_right hn (massPos winInt)
  · rw [← hp]
    exact integral_nonneg (fun t => mul_nonneg (Real.exp_pos _).le (sqPos n y a (s+t)))
  · let g : ℝ → ℝ := fun t => win t * sqF n y a (s+Real.pi+t)
    have ig : Integrable (fun t => g (t-Real.pi)) := it.comp_sub_right Real.pi
    have hg : (∫ t : ℝ, g (t-Real.pi)) = mass * Q n y a tri (s+Real.pi) :=
      (integral_sub_right_eq_self (μ := volume) g Real.pi).trans ht
    rw [← hp]
    calc
      _ ≤ ∫ t : ℝ, (1+Real.pi)^2 * (win t * sqF n y a (s+t) + g (t-Real.pi)) := by
        refine integral_mono ip ((ib.add ig).const_mul _) ?_
        intro t
        change po t * sqF n y a (s+t) ≤ (1+Real.pi)^2 *
          (win t * sqF n y a (s+t) + win (t-Real.pi) * sqF n y a (s+Real.pi+(t-Real.pi)))
        rw [show s+Real.pi+(t-Real.pi) = s+t by ring, ← add_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (major t) (sqPos n y a _)
      _ = _ := by
        rw [integral_const_mul, integral_add ib ig, hg, hb]
        ring

private lemma testPair (w : ℝ → ℝ) (w0 : w 0 = 1) (d : ℝ) (we : w (-d) = w d) :
    Q 2 ![0,d] ![1,-1] w 0 = 2 - 2 * w d := by
  simp [Q, Fin.sum_univ_two, w0, we]
  ring

private lemma separate (C : ℝ) (h : 0 < C) :
    ∃ y a : Fin 2 → ℝ, C * Q 2 y a rat 0 < Q 2 y a tri 0 := by
  let d : ℝ := 1 / (C+1)
  have hd : 0 < d := by unfold d; positivity
  have hu : d < 1 := (div_lt_one (by linarith : 0 < C + 1)).2 (by linarith)
  have hc : C*d < 1 := by
    unfold d
    rw [← mul_div_assoc, mul_one, div_lt_one (by linarith : 0 < C+1)]
    linarith
  refine ⟨![0,d], ![1,-1], ?_⟩
  rw [testPair rat (by norm_num [rat]) d (by simp [rat]),
    testPair tri (by norm_num [tri]) d (by simp [tri])]
  have he : tri d = 1-d := by
    rw [tri, abs_of_pos hd, max_eq_right (by linarith)]
  have hden : 0 < 4 + d ^ 2 := by positivity
  have hrat : 2 - 2 * rat d = 2*d^2 / (4+d^2) := by
    unfold rat
    field_simp
    ring
  rw [he, hrat, ← mul_div_assoc, div_lt_iff₀ hden]
  have hx : C*d < 4+d^2 := by linarith [sq_nonneg d]
  convert mul_lt_mul_of_pos_left hx (show 0 < 2*d by positivity) using 1 <;> ring

end

end PcT



theorem Conjectures.TriangleLogSaving.Pc08 : (
let Q := fun (n : ℕ) (y a : Fin n → ℝ) (w : ℝ → ℝ) (u : ℝ) =>
   ∑ i : Fin n, ∑ j : Fin n, a i * a j * w (y i-y j) * Real.cos ((y i-y j)*u)
let P := fun n y a => Q n y a (fun t => 4/(4+t^2))
let B := fun n y a => Q n y a (fun t => max 0 (1-|t|))
(∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (y a : Fin n → ℝ) (s : ℝ),
 0 ≤ B n y a s ∧ 0 ≤ P n y a s ∧
 P n y a s ≤ C*(B n y a s + B n y a (s+Real.pi))) ∧
(∀ C : ℝ, 0 < C → ∃ y a : Fin 2 → ℝ, C * P 2 y a 0 < B 2 y a 0)) := by
  intro Q P B
  constructor
  · refine ⟨(1 + Real.pi)^2 * PcT.mass, mul_pos (by positivity) (PcT.massPos PcT.winInt), ?_⟩
    exact PcT.cmp
  · exact PcT.separate
