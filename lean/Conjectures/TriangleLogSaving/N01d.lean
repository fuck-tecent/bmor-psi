import Mathlib

lemma n01dZero (f : ℂ → ℤ)
    (hf : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s.re ≠ 1/2 → f s = 0)
    (s : ℂ) (h1 : 0 < s.re) (h2 : s.re ≠ 1) (h3 : s.re ≠ 1/2) : f s = 0 := by
  apply hf s h1 _ h3
  intro h
  apply h2
  simpa only [h, Complex.one_re]

lemma n01dRight (f : ℂ → ℤ)
    (hf : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s.re ≠ 1/2 → f s = 0)
    (s : ℂ) (hs : 1 < s.re) : f s = 0 := by
  exact n01dZero f hf s (by linarith) (by linarith) (by linarith)

lemma n01dPole (f : ℂ → ℤ) (h1 : f 1 = 1)
    (hf : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s.re ≠ 1/2 → f s = 0)
    (t a : ℝ) :
    f ((1/2 : ℂ)+Complex.I*(t : ℂ)+(1/2 : ℂ)-Complex.I*(a : ℂ)) =
      if a = t then 1 else 0 := by
  have hr : ((1/2 : ℂ)+Complex.I*(t : ℂ)+(1/2 : ℂ)-Complex.I*(a : ℂ)).re = 1 := by
    simp <;> norm_num
  by_cases ha : a = t
  · rw [if_pos ha, ha]
    convert h1 using 1 <;> congr 1 <;> ring
  · rw [if_neg ha]
    apply hf _ (by rw [hr]; norm_num) _ (by rw [hr]; norm_num)
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.add_im, Complex.div_im, Complex.one_im,
      Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im] at hh
    norm_num at hh
    exact ha (by linarith)

lemma n01dOff (f : ℂ → ℤ)
    (hf : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s.re ≠ 1/2 → f s = 0)
    (s : ℂ) (a : ℝ) (hs : 0 < s.re) (hs' : s.re ≠ 1/2) :
    f (s+(1/2 : ℂ)-Complex.I*(a : ℂ)) = 0 ∧
    f (s+(1/2 : ℂ)+Complex.I*(a : ℂ)) = 0 ∧
    f (s+1-Complex.I*(a : ℂ)) = 0 ∧
    f (s+1+Complex.I*(a : ℂ)) = 0 ∧ f (s+1) = 0 := by
  have hminus : (s+(1/2 : ℂ)-Complex.I*(a : ℂ)).re = s.re+1/2 := by simp
  have hplus : (s+(1/2 : ℂ)+Complex.I*(a : ℂ)).re = s.re+1/2 := by simp
  refine ⟨n01dZero f hf _ ?_ ?_ ?_, n01dZero f hf _ ?_ ?_ ?_,
    n01dRight f hf _ ?_, n01dRight f hf _ ?_, n01dRight f hf _ ?_⟩
  all_goals simp only [hminus, hplus, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.one_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  all_goals first | linarith | (intro h; apply hs'; linarith)

theorem Conjectures.TriangleLogSaving.N01d : (∀ (mζ : ℂ → ℤ) (n : ℕ) (γ sval : Fin n → ℝ) (m : Fin n → ℕ),
  mζ 1 = 1 →
  (∀ s : ℂ, 0 < s.re → s ≠ 1 → s.re ≠ 1 / 2 → mζ s = 0) →
  let resD : ℂ → ℤ := fun s =>
    -(∑ j : Fin n, (m j : ℤ) *
        (mζ (s + (1 / 2 : ℂ) - Complex.I * (sval j : ℂ)) +
         mζ (s + (1 / 2 : ℂ) + Complex.I * (sval j : ℂ)) -
         mζ (s + (1 / 2 : ℂ) - Complex.I * (γ j : ℂ)) -
         mζ (s + (1 / 2 : ℂ) + Complex.I * (γ j : ℂ)))) +
    (∑ j : Fin n, ((m j : ℤ) ^ 2) *
        (2 * mζ (s + 1) -
         mζ (s + 1 - Complex.I * ((sval j - γ j : ℝ) : ℂ)) -
         mζ (s + 1 + Complex.I * ((sval j - γ j : ℝ) : ℂ))))
  let resW : ℂ → ℤ := fun s => mζ s + resD s
  resW 1 = 1 ∧
  (∀ s : ℂ, 0 < s.re → s ≠ 1 → s.re ≠ 1 / 2 → resW s = 0) ∧
  (∀ t : ℝ,
    resW ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
      mζ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => sval j = t), (m j : ℤ)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => -sval j = t), (m j : ℤ)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => γ j = t), (m j : ℤ)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => -γ j = t), (m j : ℤ)))) := by
  intro f n γ sval m h1 hf resD resW
  have ho (s : ℂ) (hs : 0 < s.re) (hs' : s.re ≠ 1/2) : resD s = 0 := by
    have hm (a : ℝ) := (n01dOff f hf s a hs hs').1
    have hp (a : ℝ) := (n01dOff f hf s a hs hs').2.1
    have hrm (a : ℝ) := (n01dOff f hf s a hs hs').2.2.1
    have hrp (a : ℝ) := (n01dOff f hf s a hs hs').2.2.2.1
    have hr := (n01dOff f hf s 0 hs hs').2.2.2.2
    simp only [resD,hm,hp,hrm,hrp,hr,mul_zero,add_zero,sub_zero,
      Finset.sum_const_zero,neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · change f 1+resD 1 = 1
    rw [ho 1 (by norm_num) (by norm_num),h1,add_zero]
  · intro s hs hs1 hs'
    change f s+resD s = 0
    rw [hf s hs hs1 hs',ho s hs hs',add_zero]
  · intro t
    let s : ℂ := (1/2 : ℂ)+Complex.I*(t : ℂ)
    have hsm (a : ℝ) : f (s+(1/2 : ℂ)-Complex.I*(a : ℂ)) = if a=t then 1 else 0 :=
      n01dPole f h1 hf t a
    have hsp (a : ℝ) : f (s+(1/2 : ℂ)+Complex.I*(a : ℂ)) = if -a=t then 1 else 0 := by
      simpa only [Complex.ofReal_neg,mul_neg,sub_neg_eq_add] using n01dPole f h1 hf t (-a)
    have hrm (a : ℝ) : f (s+1-Complex.I*(a : ℂ)) = 0 := by
      apply n01dRight f hf
      dsimp only [s]
      simp <;> norm_num
    have hrp (a : ℝ) : f (s+1+Complex.I*(a : ℂ)) = 0 := by
      apply n01dRight f hf
      dsimp only [s]
      simp <;> norm_num
    have hr : f (s+1) = 0 := by
      apply n01dRight f hf
      dsimp only [s]
      simp <;> norm_num
    change f s+resD s = _
    simp only [resD,hsm,hsp,hrm,hrp,hr,mul_zero,sub_zero,Finset.sum_const_zero,add_zero]
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_filter]
    ring
