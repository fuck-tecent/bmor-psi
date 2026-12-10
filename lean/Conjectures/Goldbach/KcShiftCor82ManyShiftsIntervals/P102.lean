import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P017
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P044
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P062
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P082
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P093

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41.
Source SHA256 0d84dbcf3a9999da3368c5e66e48b6523286b5ba738eb676c75c5a43e5ffa9df; Git blob 8e57704a0224026d5099417a542ef9c456b3a9d9.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Lemma 4.1 (paper p. 24 to 25): `Lem41Stmt`.  With `s = (log w + log w')/2`,
`d = log w - log w'` the function `K_λ(w, w')` is `k(s, d)`; `F(τ) = (4π²)⁻¹ k̂(M τ)` with
`M τ = ((τ₁ + τ₂)/(2π), (τ₁ - τ₂)/(4π))`, `|det M| = (4π²)⁻¹`; the decay of `k̂` in both
variables (eighth derivatives of the slices, parts B to E) gives the bound. -/

namespace KcShiftTII.L41

open Complex MeasureTheory FourierTransform

theorem lem41 : Lem41Stmt := by
  intro ψ ρ hψ hρ
  have hψcs : HasCompactSupport ψ := by
    refine (isCompact_Icc (a := (-5 : ℝ)) (b := 5)).of_isClosed_subset (isClosed_tsupport ψ)
      (closure_minimal (fun u hu => ?_) isClosed_Icc)
    by_contra hc
    apply hu
    apply hψ.2.2.1
    rw [Set.mem_Icc, ← abs_le] at hc
    linarith [not_le.mp hc]
  have hρcs : HasCompactSupport ρ := by
    refine (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 32)).of_isClosed_subset (isClosed_tsupport ρ)
      (closure_minimal (fun u hu => ?_) isClosed_Icc)
    by_contra hc
    apply hu
    apply hρ.2.2.2
    rw [Set.mem_Icc] at hc
    by_contra h2
    push Not at h2
    exact hc ⟨h2.1.le, h2.2.le⟩
  obtain ⟨Mψ, hMψ, hψb⟩ := hψcs.exists_bound_iteratedFDeriv hψ.1 8
  obtain ⟨Mρ, hMρ, hρb⟩ := hρcs.exists_bound_iteratedFDeriv hρ.1 8
  have hC := Cst_nonneg hMψ hMρ
  have hpi := Real.pi_pos
  set A1 := 100 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 110 ^ 8)) with hA1
  set A2 := 100 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 600 ^ 8)) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  refine ⟨2 ^ 8 * (100 + (2 * Real.pi) ^ 8 * A1 + (4 * Real.pi) ^ 8 * A2) / (4 * Real.pi ^ 2),
    by positivity, ?_⟩
  intro Ξ hΞ lamv
  have hΞ0 : 0 < |Ξ| := by linarith
  set a : ℝ := 1 / (2 * Real.pi) with ha
  set b : ℝ := 1 / (4 * Real.pi) with hb
  have hab : a * b ≠ 0 := by positivity
  have hMc : Continuous (Mlin a b) := LinearMap.continuous_of_finiteDimensional _
  have hPc := Phi_cont Ξ lamv hψ hρ hΞ
  refine ⟨fun τ => ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * Phi ψ ρ Ξ lamv (Mlin a b τ),
    continuous_const.mul (hPc.comp hMc),
    (integrable_comp_Mlin a b hab _ hPc
      (Phi_integrable Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ)).const_mul _, ?_, ?_⟩
  · intro w w' hw hw'
    set y := Real.log w with hy
    set y' := Real.log w' with hy'
    set G : ℝ × ℝ → ℂ := fun q => ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      (Complex.exp (↑(2 * Real.pi * (q.1 * ((y + y') / 2) + q.2 * (y - y'))) * I) *
        Phi ψ ρ Ξ lamv q) with hGdef
    have hGc : Continuous G := continuous_const.mul ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul hPc)
    have hfun : (fun p : ℝ × ℝ => ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        Phi ψ ρ Ξ lamv (Mlin a b p) * ((w : ℂ) ^ (I * (p.1 : ℂ))) * ((w' : ℂ) ^ (I * (p.2 : ℂ)))) =
        fun p => G (Mlin a b p) := by
      funext p
      have e1 : (w : ℂ) ^ (I * (p.1 : ℂ)) = Complex.exp ((y : ℂ) * (I * (p.1 : ℂ))) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'), hy,
          Complex.ofReal_log hw.le]
      have e2 : (w' : ℂ) ^ (I * (p.2 : ℂ)) = Complex.exp ((y' : ℂ) * (I * (p.2 : ℂ))) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw'.ne'), hy',
          Complex.ofReal_log hw'.le]
      have hexp : Complex.exp ((y : ℂ) * (I * (p.1 : ℂ))) * Complex.exp ((y' : ℂ) * (I * (p.2 : ℂ))) =
          Complex.exp (↑(2 * Real.pi * ((Mlin a b p).1 * ((y + y') / 2) +
            (Mlin a b p).2 * (y - y'))) * I) := by
        rw [← Complex.exp_add, Mlin_apply]
        congr 1
        rw [ha, hb]
        push_cast
        field_simp
        ring
      rw [hGdef, e1, e2]
      simp only
      rw [← hexp]
      ring
    symm
    show ∫ p : ℝ × ℝ, ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * Phi ψ ρ Ξ lamv (Mlin a b p) *
        ((w : ℂ) ^ (I * (p.1 : ℂ))) * ((w' : ℂ) ^ (I * (p.2 : ℂ))) = _
    rw [hfun, integral_comp_Mlin a b hab G hGc, hGdef]
    simp only
    rw [integral_const_mul, Phi_inversion Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ]
    have hk : kk ψ ρ Ξ lamv ((y + y') / 2, y - y') =
        ((ψ (Ξ * (w - w')) * ρ w * ρ w' : ℝ) : ℂ) * ee (lamv * Ξ * (w - w')) := by
      have f1 : Real.exp ((y + y') / 2 + (y - y') / 2) = w := by
        rw [show (y + y') / 2 + (y - y') / 2 = y by ring, hy, Real.exp_log hw]
      have f2 : Real.exp ((y + y') / 2 - (y - y') / 2) = w' := by
        rw [show (y + y') / 2 - (y - y') / 2 = y' by ring, hy', Real.exp_log hw']
      simp only [kk, slice]
      rw [f1, f2, mul_assoc lamv]
    rw [hk]
    have hdet : |(2 * a * b)⁻¹| = 4 * Real.pi ^ 2 := by
      rw [ha, hb, abs_of_pos (by positivity)]
      field_simp
    rw [hdet, ← mul_assoc, ← Complex.ofReal_mul,
      show 4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2)) = 1 by field_simp, Complex.ofReal_one, one_mul]
  · intro τ₁ τ₂
    set Λ := 1 + |lamv| with hΛ
    have hΛ1 : 1 ≤ Λ := by have := abs_nonneg lamv; linarith
    have hΛ0 : 0 < Λ := by linarith
    set p := Mlin a b (τ₁, τ₂) with hp
    have hp1 : τ₁ + τ₂ = 2 * Real.pi * p.1 := by
      rw [hp, Mlin_apply, ha]; field_simp
    have hp2 : τ₁ - τ₂ = 4 * Real.pi * p.2 := by
      rw [hp, Mlin_apply, hb]; field_simp
    set X := ‖Phi ψ ρ Ξ lamv p‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
    have b0 := Phi_bound0 Ξ lamv hψ hρ hΞ p
    have b1 := Phi_bound1 Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ p
    have b2 := Phi_bound2 Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ p
    have hL8 : 1 ≤ Λ ^ 8 := one_le_pow₀ hΛ1
    have hLX8 : 1 ≤ (Λ * |Ξ|) ^ 8 := one_le_pow₀ (by nlinarith)
    have hk : 0 ≤ ((2 * Real.pi) ^ 8)⁻¹ := by positivity
    have c1 : X * |p.1| ^ 8 ≤ A1 * Λ ^ 8 / |Ξ| := by
      have hq0 : 0 ≤ ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 110 ^ 8) := by positivity
      have eq1 : 20 / |Ξ| * (5 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * (110 * Λ) ^ 8))) =
          100 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 110 ^ 8) * Λ ^ 8) / |Ξ| := by
        rw [mul_pow]; ring
      have eq2 : A1 * Λ ^ 8 / |Ξ| =
          100 * ((1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 110 ^ 8)) * Λ ^ 8) / |Ξ| := by
        rw [hA1]; ring
      have e : 20 / |Ξ| * (5 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * (110 * Λ) ^ 8))) ≤
          A1 * Λ ^ 8 / |Ξ| := by
        rw [eq1, eq2]
        apply div_le_div_of_nonneg_right _ hΞ0.le
        have := mul_le_mul_of_nonneg_left hL8 hq0
        nlinarith
      have h3 : (1 + |p.1| ^ 8) * X = X + X * |p.1| ^ 8 := by ring
      linarith
    have c2 : X * |p.2| ^ 8 ≤ A2 * (Λ * |Ξ|) ^ 8 / |Ξ| := by
      have hq0 : 0 ≤ ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 600 ^ 8) := by positivity
      have eq1 : 5 * (20 / |Ξ| * (1 + ((2 * Real.pi) ^ 8)⁻¹ *
          (Cst Mψ Mρ * (600 * Λ * |Ξ|) ^ 8))) =
          100 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 600 ^ 8) * (Λ * |Ξ|) ^ 8) / |Ξ| := by
        rw [show 600 * Λ * |Ξ| = 600 * (Λ * |Ξ|) by ring, mul_pow]; ring
      have eq2 : A2 * (Λ * |Ξ|) ^ 8 / |Ξ| =
          100 * ((1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * 600 ^ 8)) * (Λ * |Ξ|) ^ 8) / |Ξ| := by
        rw [hA2]; ring
      have e : 5 * (20 / |Ξ| * (1 + ((2 * Real.pi) ^ 8)⁻¹ *
          (Cst Mψ Mρ * (600 * Λ * |Ξ|) ^ 8))) ≤ A2 * (Λ * |Ξ|) ^ 8 / |Ξ| := by
        rw [eq1, eq2]
        apply div_le_div_of_nonneg_right _ hΞ0.le
        have := mul_le_mul_of_nonneg_left hLX8 hq0
        nlinarith
      have h3 : (1 + |p.2| ^ 8) * X = X + X * |p.2| ^ 8 := by ring
      linarith
    set α := |τ₁ + τ₂| / Λ with hα
    set β := |τ₁ - τ₂| / (Λ * |Ξ|) with hβ
    have hα0 : 0 ≤ α := by positivity
    have hβ0 : 0 ≤ β := by positivity
    have d1 : X * α ^ 8 ≤ (2 * Real.pi) ^ 8 * A1 / |Ξ| := by
      have e : X * α ^ 8 = (2 * Real.pi) ^ 8 * (X * |p.1| ^ 8) / Λ ^ 8 := by
        rw [hα, hp1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 8)
      calc (2 * Real.pi) ^ 8 * (X * |p.1| ^ 8) ≤ (2 * Real.pi) ^ 8 * (A1 * Λ ^ 8 / |Ξ|) := this
        _ = (2 * Real.pi) ^ 8 * A1 / |Ξ| * Λ ^ 8 := by ring
    have d2 : X * β ^ 8 ≤ (4 * Real.pi) ^ 8 * A2 / |Ξ| := by
      have e : X * β ^ 8 = (4 * Real.pi) ^ 8 * (X * |p.2| ^ 8) / (Λ * |Ξ|) ^ 8 := by
        rw [hβ, hp2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ (4 * Real.pi) ^ 8)
      calc (4 * Real.pi) ^ 8 * (X * |p.2| ^ 8) ≤ (4 * Real.pi) ^ 8 * (A2 * (Λ * |Ξ|) ^ 8 / |Ξ|) :=
            this
        _ = (4 * Real.pi) ^ 8 * A2 / |Ξ| * (Λ * |Ξ|) ^ 8 := by ring
    have hpow := pow8_le α β hα0 hβ0
    have hnorm : ‖((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * Phi ψ ρ Ξ lamv p‖ = X / (4 * Real.pi ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hX]
      ring
    beta_reduce
    rw [← hp, hnorm]
    have hP1 : 0 < (1 + α) ^ 4 := by positivity
    have hP2 : 0 < (1 + β) ^ 4 := by positivity
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have key : X * ((1 + α) ^ 4 * (1 + β) ^ 4) ≤
        2 ^ 8 * (100 + (2 * Real.pi) ^ 8 * A1 + (4 * Real.pi) ^ 8 * A2) / |Ξ| := by
      have := mul_le_mul_of_nonneg_left hpow hX0
      have e : 2 ^ 8 * (100 + (2 * Real.pi) ^ 8 * A1 + (4 * Real.pi) ^ 8 * A2) / |Ξ| =
          2 ^ 8 * (100 / |Ξ| + (2 * Real.pi) ^ 8 * A1 / |Ξ| + (4 * Real.pi) ^ 8 * A2 / |Ξ|) := by
        ring
      rw [e]
      linarith [this, b0, d1, d2]
    have e2 : X / (4 * Real.pi ^ 2) * ((1 + α) ^ 4 * (1 + β) ^ 4) =
        X * ((1 + α) ^ 4 * (1 + β) ^ 4) / (4 * Real.pi ^ 2) := by ring
    rw [e2, show 2 ^ 8 * (100 + (2 * Real.pi) ^ 8 * A1 + (4 * Real.pi) ^ 8 * A2) /
      (4 * Real.pi ^ 2) / |Ξ| = 2 ^ 8 * (100 + (2 * Real.pi) ^ 8 * A1 + (4 * Real.pi) ^ 8 * A2) /
      |Ξ| / (4 * Real.pi ^ 2) by ring]
    exact div_le_div_of_nonneg_right key (by positivity)

end KcShiftTII.L41

end SourcePart001

