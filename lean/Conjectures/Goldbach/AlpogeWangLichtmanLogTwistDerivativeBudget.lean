import Mathlib

open MeasureTheory Finset

theorem Conjectures.Goldbach.AlpogeWangLichtmanLogTwistDerivativeBudget : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (k : ℕ) (ζ cutoffRate ε : ℝ), 0 < ζ → 0 ≤ cutoffRate → 0 < ε → ε < 1 → cutoffRate ≤ ζ*ε →
      ∀ (X x t : ℝ), 1 ≤ X → X^ζ ≤ x → |t| ≤ X^cutoffRate →
        ‖iteratedDeriv k (fun y : ℝ => e (t*Real.log y)) x‖ ≤
          (1+2*Real.pi+(k : ℝ))^k * x^(-((k : ℝ)*(1-ε)))) := by
  classical
  intro e k ζ rate ε hζ hr hε hε₁ hrate X x t hX hx ht
  have hXpos : 0 < X := by linarith
  have hx₁ : 1 ≤ x := (Real.one_le_rpow hX hζ.le).trans hx
  have hxpos : 0 < x := by linarith
  have hxp : 1 ≤ x^ε := Real.one_le_rpow hx₁ hε.le
  have ht' : |t| ≤ x^ε := by
    calc
      _ ≤ X^rate := ht
      _ ≤ X^(ζ*ε) := Real.rpow_le_rpow_of_exponent_le hX hrate
      _ = (X^ζ)^ε := Real.rpow_mul hXpos.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx hε.le
  let z : ℂ := ((2*Real.pi*t : ℝ):ℂ)*Complex.I
  let P (j : ℕ) := ∏ i ∈ range j, (z-(i:ℂ))
  have formula (j : ℕ) (y : ℝ) (hy : 0 < y) :
      iteratedDeriv j (fun u : ℝ => e (t*Real.log u)) y =
        P j * (y:ℂ)^(z-(j:ℂ)) := by
    induction j generalizing y with
    | zero =>
        simp only [iteratedDeriv_zero,P,prod_range_zero,Nat.cast_zero,sub_zero,one_mul]
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le]
        dsimp [e,z]; push_cast; congr 1; ring
    | succ j ih =>
        rw [iteratedDeriv_succ]
        have heq : iteratedDeriv j (fun u : ℝ => e (t*Real.log u)) =ᶠ[nhds y]
            (fun u : ℝ => P j*(u:ℂ)^(z-(j:ℂ))) := by
          filter_upwards [lt_mem_nhds hy] with u hu using ih u hu
        have hd : HasDerivAt (fun u : ℝ => (u:ℂ)^(z-(j:ℂ)))
            ((z-(j:ℂ))*(y:ℂ)^((z-(j:ℂ))-1)) y := by
          by_cases hz : z-(j:ℂ) = 0
          · simpa [hz] using (hasDerivAt_const (x := y) (c := (1:ℂ)))
          · exact hasDerivAt_ofReal_cpow_const hy.ne' hz
        rw [heq.deriv_eq, (hd.const_mul (P j)).deriv]
        simp only [P,prod_range_succ,Nat.cast_succ]
        rw [show z - (j:ℂ) - 1 = z - ((j:ℂ)+1) by ring]
        ring
  have hzn : ‖z‖ = 2*Real.pi*|t| := by
    simp [z,abs_of_pos Real.pi_pos]
  let C := 1+2*Real.pi+(k:ℝ)
  have hf (i : ℕ) (hi : i ∈ range k) : ‖z-(i:ℂ)‖ ≤ C*x^ε := by
    have hi' : (i:ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
    calc
      _ ≤ ‖z‖+‖(i:ℂ)‖ := norm_sub_le _ _
      _ = 2*Real.pi*|t|+i := by rw [hzn,Complex.norm_natCast]
      _ ≤ C*x^ε := by
        dsimp [C]
        nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (sub_nonneg.mpr ht'),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hxp)]
  have hp : ‖P k‖ ≤ (C*x^ε)^k := by
    dsimp [P]; rw [norm_prod]
    calc
      _ ≤ ∏ _i ∈ range k, (C*x^ε) := prod_le_prod₀ (fun i _ => norm_nonneg _) hf
      _ = _ := by simp
  have hpow : ‖(x:ℂ)^(z-(k:ℂ))‖ = x^(-(k:ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]; congr 1
    simp [z,Complex.mul_re]
  rw [formula k x hxpos,norm_mul,hpow]
  calc
    _ ≤ (C*x^ε)^k*x^(-(k:ℝ)) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.rpow_natCast (x^ε) k,
        ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
      congr 2 <;> ring
