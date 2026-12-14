import Conjectures.Tfc.RadiusTraceCertificateLow.KernelDefs
import Conjectures.Tfc.RadiusTraceCertificateLow.Physical

namespace LowKernel

lemma pLo : (piL : ℝ) ≤ Real.pi := by
  unfold piL
  push_cast
  linarith only [Real.pi_gt_d20]
lemma pHi : Real.pi ≤ (piH : ℝ) := by
  unfold piH
  push_cast
  linarith only [Real.pi_lt_d20]
lemma log_interval (a b : ℚ) (i : ℕ) (hi₀ : 1 ≤ normArg a b i) :
    (lo (normArg a b i) i : ℝ) ≤ Real.log (((b:ℝ)+a)/((b:ℝ)-a)) ∧
    Real.log (((b:ℝ)+a)/((b:ℝ)-a)) ≤ (hi (normArg a b i) i : ℝ) := by
  have h := CertBox.log_bound _ i hi₀
  have he : (2:ℝ)^i*(normArg a b i : ℝ) = ((b:ℝ)+a)/((b:ℝ)-a) := by
    unfold normArg ratio
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  rw [he] at h
  exact h

lemma log_nn (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    0 ≤ Real.log ((b+a)/(b-a)) := by
  apply Real.log_nonneg
  rw [one_le_div (sub_pos.mpr hab)]
  linarith

lemma gl_bound (a b : ℚ) (i : ℕ) (ha : 0 ≤ a) (hab : a < b)
    (hi₀ : 1 ≤ normArg a b i) :
    (gl a b i : ℝ) ≤ if (a:ℝ) = 0 then 1/(Real.pi*(b:ℝ)^2) else TfcLowPhysical.G a b := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast ha.trans_lt hab
  have hp := Real.pi_pos
  have hp' : 0 < (piH : ℝ) := hp.trans_le pHi
  by_cases ha₀ : a = 0
  · subst a
    simp only [gl, ite_true, Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_pow]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right pHi (sq_nonneg _))
  · have ha' : 0 < (a:ℝ) := by exact_mod_cast lt_of_le_of_ne ha (Ne.symm ha₀)
    rw [gl, ite_eq_right ha₀, ite_eq_right ha'.ne', TfcLowPhysical.G]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
    apply (div_le_div_of_nonneg_right (log_interval a b i hi₀).1 (by positivity)).trans
    exact div_le_div_of_nonneg_left (log_nn _ _ ha'.le (by exact_mod_cast hab)) (by positivity)
      (by gcongr; exact pHi)

lemma gh_bound (c : ℚ) (j : ℕ) (hc : 0 < c) (hc₁ : c < 1)
    (hj₀ : 1 ≤ normArg c 1 j) : TfcLowPhysical.G c 1 ≤ (gh c j : ℝ) := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have hpi : 0 < (piL:ℝ) := by norm_num [piL]
  have h := (log_interval c 1 j hj₀).2
  rw [Rat.cast_one] at h
  rw [TfcLowPhysical.G, gh]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one]
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity))
  exact div_le_div_of_nonneg_left (log_nn _ _ hc'.le (by exact_mod_cast hc₁)) (by positivity)
    (by gcongr; exact pLo)

theorem kBounds (a c bM L H kl kh : ℚ) (i j : ℕ)
    (ha : 0 ≤ a) (hac : a < c) (hc : c < 1) (hb : 1 ≤ bM) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (e : check a c bM L H kl kh i j = true) :
    (kl:ℝ) ≤ (L:ℝ)*(if (a:ℝ)=0 then 1/(Real.pi*(bM:ℝ)^2) else TfcLowPhysical.G a bM) ∧
    (H:ℝ)*TfcLowPhysical.G c 1 ≤ (kh:ℝ) := by
  unfold check at e
  obtain ⟨h₁,h₂,el,eh⟩ := of_decide_eq_true e
  have ll : (kl:ℝ) ≤ (L:ℝ)*(gl a bM i:ℝ) := by exact_mod_cast el
  have hh' : (H:ℝ)*(gh c j:ℝ) ≤ (kh:ℝ) := by exact_mod_cast eh
  exact ⟨ll.trans (mul_le_mul_of_nonneg_left (gl_bound a bM i ha
      ((hac.trans hc).trans_le hb) h₁) (by exact_mod_cast hl)),
    (mul_le_mul_of_nonneg_left (gh_bound c j (ha.trans_lt hac) hc h₂)
      (by exact_mod_cast hh : 0 ≤ (H:ℝ))).trans hh'⟩
end LowKernel
