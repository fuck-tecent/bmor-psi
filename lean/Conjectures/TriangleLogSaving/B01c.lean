import Mathlib

open MeasureTheory Complex Set
open scoped Real

private noncomputable def cp (s : ℂ) (x : ℝ) := Complex.exp (s * Real.log x)

private lemma cpEq {x : ℝ} (hx : 0 < x) (z : ℂ) : cp z x = (x:ℂ)^z := by
  rw [cp, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le, mul_comm]

private lemma cpInt {s : ℂ} (hs : 0 < s.re) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..x, cp (s-1) y) = (x:ℂ)^s/s := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  have he : (∫ y in (0:ℝ)..x, cp (s-1) y) = ∫ y in (0:ℝ)..x, (y:ℂ)^(s-1) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hx]
    exact Filter.Eventually.of_forall (fun _ h => cpEq h.1 _)
  rw [he, integral_cpow (Or.inl (by rw [sub_re, one_re]; linarith)),
    sub_add_cancel, ofReal_zero, zero_cpow hn, sub_zero]

private lemma betaTriangle (u v : ℂ) (N : ℝ) (hu : 0 < u.re) (hv : 0 < v.re) (hn : 0 < N) :
    (∫ x in (0:ℝ)..N, ∫ y in (0:ℝ)..(N-x), cp (u-1) x * cp (v-1) y) =
      (Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u+v+1)) * cp (u+v) N := by
  have vn : v ≠ 0 := by intro h; simp [h] at hv
  have hv' : 0 < (v+1).re := by simp only [add_re, one_re]; linarith
  let f := fun x : ℝ => ∫ y in (0:ℝ)..(N-x), cp (u-1) x * cp (v-1) y
  have hs := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f hn.ne'
  rw [mul_zero, mul_one, Complex.real_smul, ofReal_inv] at hs
  let C := ((N:ℂ)^(u-1) * (N:ℂ)^v) / v
  have he : (∫ x in (0:ℝ)..1, f (N*x)) = C * Complex.betaIntegral u (v+1) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le zero_le_one]
    apply Filter.Eventually.of_forall
    intro x hx
    have ht := hx.1
    have ht' := hx.2
    have hy : 0 ≤ N - N*x := by nlinarith
    unfold f
    rw [intervalIntegral.integral_const_mul, cpInt hv _ hy, cpEq (mul_pos hn ht),
      ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn.le ht.le,
      show N - N*x = N*(1-x) by ring, ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hn.le (sub_nonneg.mpr ht'),
      ofReal_sub, ofReal_one, add_sub_cancel_right]
    unfold C
    ring
  rw [hs, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv', Complex.Gamma_add_one v vn,
    ← add_assoc] at he
  have nz := ofReal_ne_zero.mpr hn.ne'
  have hc : (N:ℂ) * C * v = cp (u+v) N := by
    unfold C
    rw [cpEq hn, Complex.cpow_add _ _ nz, Complex.cpow_sub _ _ nz, Complex.cpow_one]
    field_simp
  change (∫ x in (0:ℝ)..N, f x) = _
  rw [← hc, ← mul_inv_cancel_left₀ nz (∫ x in (0:ℝ)..N, f x), he]
  ring

theorem Conjectures.TriangleLogSaving.B01c : ((∀ (ρ ρ' : ℂ) (N : ℝ),
  0 < ρ.re → 0 < ρ'.re → 0 < N →
  (∫ x in (0 : ℝ)..N, ∫ y in (0 : ℝ)..(N - x),
    Complex.exp ((ρ - 1) * (Real.log x : ℂ)) *
      Complex.exp ((ρ' - 1) * (Real.log y : ℂ))) =
    (Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)) *
      Complex.exp ((ρ + ρ') * (Real.log N : ℂ))) ∧
(∀ (N : ℝ) (k k' : ℤ),
  2 < N →
  let L : ℝ := Real.log (N / 2)
  let δ : ℝ := 2 * Real.pi / L
  let c : ℝ := 1 / 8
  let γ : ℝ := δ * ((k : ℝ) + c)
  let γ' : ℝ := δ * ((k' : ℝ) + c)
  let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ' : ℂ)
  Complex.exp ((ρ + ρ') * (Real.log N : ℂ)) =
    (N : ℂ) * Complex.I * Complex.exp (Complex.I * ((γ + γ' : ℝ) : ℂ) * (Real.log 2 : ℂ)))) := by
  refine ⟨betaTriangle, ?_⟩
  intro N k j hn L δ c γ η ρ σ
  have hp : 0 < N := by linarith
  have hl : 0 < L := Real.log_pos (by linarith)
  have hg : (γ+η)*L = ((k+j:ℤ):ℝ) * (2*π) + π/2 := by
    unfold γ η δ c
    rw [Int.cast_add]
    field_simp
    ring
  have hL : Real.log N = L + Real.log 2 := by
    unfold L
    rw [Real.log_div hp.ne' (by norm_num), sub_add_cancel]
  have hq : (ρ+σ)*(Real.log N:ℂ) =
      (Real.log N:ℂ) + (((k+j:ℤ):ℂ) * (2*π*I) + (π:ℂ)/2*I) +
        I * ((γ+η:ℝ):ℂ) * (Real.log 2:ℂ) := by
    have he := congrArg Complex.ofReal hg
    push_cast at he
    unfold ρ σ
    rw [hL]
    push_cast
    linear_combination I * he
  rw [hq, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_div_two_mul_I, one_mul,
    ← Complex.ofReal_exp, Real.exp_log hp]
