import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem Conjectures.TriangleLogSaving.Z01a : (∀ (n : ℕ) (γ : Fin n → ℝ) (v : Fin n → ℂ) (Y : ℝ), 0 < Y →
  let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
  let phase : ℝ → ℝ → ℂ := fun u t =>
    Complex.exp (Complex.I * (t : ℂ) * (Real.log u : ℂ))
  (∫ u in Y..(2 * Y), ‖∑ j : Fin n, v j * phase u (γ j)‖ ^ 2 / u) ≤
    4 * (∑ j : Fin n, ∑ k : Fin n,
      (v j * starRingEnd ℂ (v k) *
        phase Y (γ j - γ k) * (w (γ j - γ k) : ℂ)).re)) := by
  intro n γ v Y hy w phase
  let E := fun (t d : ℝ) => Complex.exp (Complex.I * (d : ℂ) * (t : ℂ))
  let R := fun d : ℝ => (2 : ℂ) - Complex.I * (d : ℂ)
  let Z := fun (r : Fin n → ℝ) (t : ℝ) => ∑ j, v j * E t (r j)
  let H := fun (r : Fin n → ℝ) (t : ℝ) =>
    ∑ j, ∑ k, (v j * starRingEnd ℂ (v k) * E t (r j-r k) / R (r j-r k)).re
  have nz (d : ℝ) : R d ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [R] at this
  have unit (t d : ℝ) : ‖E t d‖ = 1 := by
    unfold E
    rw [Complex.norm_exp]
    simp
  have corr (r : Fin n → ℝ) (t : ℝ) :
      ‖Z r t‖^2 = ∑ j, ∑ k, (v j * starRingEnd ℂ (v k) * E t (r j-r k)).re := by
    have he (a b : ℝ) : E t a * starRingEnd ℂ (E t b) = E t (a-b) := by
      unfold E
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp
      ring
    have eq : Z r t * starRingEnd ℂ (Z r t) =
        ∑ j, ∑ k, v j * starRingEnd ℂ (v k) * E t (r j-r k) := by
      unfold Z
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, ← he]
      ring
    have ht := congrArg Complex.re eq
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at ht
    simpa only [Complex.re_sum] using ht
  -- This resolvent satisfies H' = 2H - |Z|².
  have derivTerm (c : ℂ) (d t : ℝ) :
      HasDerivAt (fun s : ℝ => (c * E s d / R d).re)
        (2 * (c * E t d / R d).re - (c * E t d).re) t := by
    have de := ((((hasDerivAt_id' (t : ℂ)).const_mul (Complex.I * d)).cexp).const_mul c).div_const (R d)
    have eq : c * (Complex.exp (Complex.I * d * (t : ℂ)) * (Complex.I * d * 1)) / R d =
        2 * (c * E t d / R d) - c * E t d := by
      have h := nz d
      field_simp
      unfold E R
      ring
    rw [eq] at de
    simpa only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] using de.real_of_complex
  have derivative (r : Fin n → ℝ) (t : ℝ) : HasDerivAt (H r) (2 * H r t - ‖Z r t‖^2) t := by
    rw [corr]
    unfold H
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro k _
    exact derivTerm _ _ _
  -- Boundedness rules out a negative value: exp(-2t) H(t) is decreasing.
  have positive (r : Fin n → ℝ) (t : ℝ) : 0 ≤ H r t := by
    let M := ∑ j, ∑ k, ‖v j * starRingEnd ℂ (v k)‖ / ‖R (r j-r k)‖
    have bound (s : ℝ) : -M ≤ H r s := by
      unfold M H
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro k _
      have he := (abs_le.mp (Complex.abs_re_le_norm
        (v j * starRingEnd ℂ (v k) * E s (r j-r k) / R (r j-r k)))).1
      rwa [norm_div, norm_mul, unit, mul_one] at he
    let G := fun s : ℝ => Real.exp (-(2*s)) * H r s
    have hg : Antitone G := by
      have der (s : ℝ) : HasDerivAt G (-(Real.exp (-(2*s)) * ‖Z r s‖^2)) s := by
        have h := (((hasDerivAt_id' s).const_mul 2).neg.exp).mul (derivative r s)
        convert h using 1
        simp only [Pi.neg_apply]
        ring
      exact antitone_of_hasDerivAt_nonpos der (fun s => neg_nonpos.mpr (by positivity))
    by_contra! bad
    have neg : G t < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) bad
    obtain ⟨s, hs⟩ := exists_gt (max t (M / (-G t)))
    have ht := hg (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hs))
    have hpos := neg_pos.mpr neg
    have hm := (div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hs)
    have he : s < Real.exp (2*s) := by
      rcases le_total 0 s with h | h
      · linarith only [Real.add_one_le_exp (2*s), h]
      · exact h.trans_lt (Real.exp_pos _)
    have hlarge := hm.trans (mul_lt_mul_of_pos_right he hpos)
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_pos (2*s)).le
    have cancel : Real.exp (2*s) * G s = H r s := by
      unfold G
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [cancel] at hmul
    linarith only [hmul, hlarge, bound s]
  -- Add the reflected resolvent. Both terms are nonnegative, and their
  -- denominators combine to the prescribed even kernel.
  have split (d : ℝ) (c : ℂ) :
      c / R d + c / R (-d) = c * (w d : ℂ) := by
    have h₁ := nz d
    have h₂ := nz (-d)
    have h₃ : (4 : ℂ) + (d : ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (4 : ℝ) + d^2 ≠ 0 by positivity)
    unfold w
    push_cast
    field_simp
    have he : R d * R (-d) = 4 + (d : ℂ)^2 := by
      unfold R
      rw [Complex.ofReal_neg]
      linear_combination -(d : ℂ)^2 * Complex.I_sq
    have hs : R d + R (-d) = 4 := by unfold R; rw [Complex.ofReal_neg]; ring
    linear_combination c * (4 + (d : ℂ)^2) * hs - 4*c * he
  have kernel :
      H γ (Real.log Y) + H (fun j => -γ j) (-Real.log Y) =
        ∑ j, ∑ k, (v j * starRingEnd ℂ (v k) * phase Y (γ j-γ k) * (w (γ j-γ k) : ℂ)).re := by
    unfold H
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have ep (d : ℝ) : E (-Real.log Y) (-d) = E (Real.log Y) d := by
      unfold E
      simp
    rw [show -γ j - -γ k = -(γ j-γ k) by ring, ep, ← Complex.add_re, split]
  let f := fun u : ℝ => ‖Z γ (Real.log u)‖^2 / u
  let G := fun u : ℝ => -(4*Y^2) * H γ (Real.log u) / u^2
  let g := fun u : ℝ => 4*Y^2 * ‖Z γ (Real.log u)‖^2 / u^3
  have dG (u : ℝ) (hu : 0 < u) : HasDerivAt G (g u) u := by
    have h := ((derivative γ (Real.log u)).comp u (Real.hasDerivAt_log hu.ne')).const_mul (-(4*Y^2))
    have q := h.div ((hasDerivAt_id' u).pow 2) (by simpa using (pow_pos hu 2).ne')
    convert q using 1
    · rfl
    unfold g
    simp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hle : Y ≤ 2*Y := by linarith
  have hcont : ContinuousOn f (Set.Icc Y (2*Y)) := by
    have hZ : Continuous (Z γ) := by
      unfold Z E
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    have hl : ContinuousOn Real.log (Set.Icc Y (2*Y)) :=
      fun u hu => (Real.continuousAt_log (hy.trans_le hu.1).ne').continuousWithinAt
    exact ((hZ.comp_continuousOn hl).norm.pow 2).div continuousOn_id
      (fun u hu => (hy.trans_le hu.1).ne')
  have comp : (∫ u in Y..2*Y, f u) ≤ G (2*Y) - G Y := by
    apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := g) hle
    · exact fun u hu => (dG u (hy.trans_le hu.1)).continuousAt.continuousWithinAt
    · exact fun u hu => (dG u (hy.trans hu.1)).hasDerivWithinAt
    · exact hcont.integrableOn_Icc
    · intro u hu
      have hpos := hy.trans hu.1
      have hs := pow_le_pow_left₀ hpos.le hu.2.le 2
      unfold f g
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖Z γ (Real.log u)‖)]
  have htop : G (2*Y) ≤ 0 := by
    unfold G
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (positive _ _)) (sq_nonneg _)
  have hbase : G Y = -4 * H γ (Real.log Y) := by unfold G; field_simp
  rw [hbase] at comp
  rw [← kernel]
  exact comp.trans (by linarith only [htop, positive (fun j => -γ j) (-Real.log Y)])
