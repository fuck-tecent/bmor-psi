import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneContinuity

/- From DerivativeScale.lean -/
namespace I10Scale

noncomputable def sBeta (β : ℝ → ℝ) (q : ℝ) (z : ℝ) : ℝ :=
  (q ^ 2)⁻¹ * β (q * z)

noncomputable def phaseShaped (b : ℝ → ℝ) (X y : ℝ) : ℝ :=
  -y * Real.log ((3 / 2 : ℝ) * X) + X * b (y / X - 1 / 2)

noncomputable def scaledB (β : ℝ → ℝ) (q X : ℝ) : ℝ → ℝ :=
  phaseShaped (sBeta β q) X

lemma phaseShaped_smooth {b : ℝ → ℝ} {j : ℕ} (h : ContDiff ℝ j b) (X : ℝ) :
    ContDiff ℝ j (phaseShaped b X) :=
  (contDiff_id.neg.mul contDiff_const).add
    (contDiff_const.mul (h.comp ((contDiff_id.div_const X).sub contDiff_const)))

lemma sBeta_smooth {β : ℝ → ℝ} {j : ℕ} (h : ContDiff ℝ j β) (q : ℝ) :
    ContDiff ℝ j (sBeta β q) :=
  contDiff_const.mul (h.comp (contDiff_const.mul contDiff_id))

lemma scaledB_smooth {β : ℝ → ℝ} {j : ℕ} (h : ContDiff ℝ j β) (q X : ℝ) :
    ContDiff ℝ j (scaledB β q X) := phaseShaped_smooth (sBeta_smooth h q) X

lemma iterated_affine {b : ℝ → ℝ} {j : ℕ} (h : ContDiff ℝ j b) (a d y : ℝ) :
    iteratedDeriv j (fun x => b (a * x - d)) y =
    a ^ j * iteratedDeriv j b (a * y - d) := by
  have hshift : ContDiff ℝ j (fun x => b (x - d)) :=
    h.comp (contDiff_id.sub contDiff_const)
  calc
    _ = a ^ j * iteratedDeriv j (fun x => b (x - d)) (a * y) :=
      congrFun (iteratedDeriv_comp_const_mul hshift a) y
    _ = _ := by rw [iteratedDeriv_comp_sub_const]

lemma iterated_phaseShaped {b : ℝ → ℝ} {j : ℕ} (h : ContDiff ℝ j b)
    (hj : 2 ≤ j) (X y : ℝ) :
    iteratedDeriv j (phaseShaped b X) y =
    X * (X⁻¹ ^ j * iteratedDeriv j b (y / X - 1 / 2)) := by
  let L := Real.log ((3 / 2 : ℝ) * X)
  let l : ℝ → ℝ := fun z => z * (-L)
  let r : ℝ → ℝ := fun z => X * b (X⁻¹ * z - 1 / 2)
  have hl : ContDiff ℝ j l := contDiff_id.mul contDiff_const
  have hr : ContDiff ℝ j r :=
    contDiff_const.mul (h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have he : phaseShaped b X = l + r := by
    funext z
    simp only [phaseShaped, Pi.add_apply, l, r, L, div_eq_mul_inv]
    ring
  have hz : iteratedDeriv j l y = 0 := by
    change iteratedDeriv j (fun z : ℝ => id z * (-L)) y = 0
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_id]
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  rw [he, iteratedDeriv_add hl.contDiffAt hr.contDiffAt, hz, zero_add]
  change iteratedDeriv j (fun z => X * b (X⁻¹ * z - 1 / 2)) y = _
  rw [← show (fun z => X * b (X⁻¹ * z - 1 / 2)) =
       (X * (fun z => b (X⁻¹ * z - 1 / 2)) ·) by rfl,
      iteratedDeriv_const_mul_field, iterated_affine h]
  rw [show y / X = X⁻¹ * y by rw [div_eq_mul_inv, mul_comm]]

lemma iterated_sBeta {β : ℝ → ℝ} {j : ℕ} (h : ContDiff ℝ j β) (q z : ℝ) :
    iteratedDeriv j (sBeta β q) z = (q ^ 2)⁻¹ * (q ^ j * iteratedDeriv j β (q * z)) := by
  change iteratedDeriv j ((q ^ 2)⁻¹ * (fun x => β (q * x)) ·) z = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul h q]

lemma iterated_scaledB_coeff {β : ℝ → ℝ} {j : ℕ} (h : ContDiff ℝ j β)
    (hj : 2 ≤ j) (q X y : ℝ) :
    iteratedDeriv j (scaledB β q X) y =
      (X * (q ^ 2)⁻¹ * (q / X) ^ j) * iteratedDeriv j β (q * (y / X - 1 / 2)) := by
  rw [scaledB, iterated_phaseShaped (sBeta_smooth h q) hj, iterated_sBeta h]
  rw [div_pow, div_eq_mul_inv (q ^ j), inv_pow]
  ring

/-- The same positive family `D` majorizes every phase when `exp q ≤ X`.
The derivative loss is geometric in the order but `D` is independent of `q` and `X`. -/
theorem uniform_scaledB_bound (β : ℝ → ℝ) (M : ℕ → ℝ)
    (hβ : ∀ j : ℕ, ContDiff ℝ j β)
    (hM : ∀ j : ℕ, 2 ≤ j → ∀ z : ℝ, |iteratedDeriv j β z| ≤ M j)
    {q X : ℝ} (hq : 1 ≤ q) (hX : Real.exp q ≤ X) :
    ∀ j : ℕ, 2 ≤ j → ∀ y : ℝ, |iteratedDeriv j (scaledB β q X) y| ≤
      (1 + M j * ((j - 2).factorial : ℝ)) * X ^ ((2 : ℤ) - (j : ℤ)) := by
  intro j hj y
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 2 := ⟨j - 2, by omega⟩
  have hn : 2 ≤ n + 2 := by omega
  have hqpos : 0 < q := by linarith
  have hXpos : 0 < X := (Real.exp_pos q).trans_le hX
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hqfac : q ^ n / X ≤ (n.factorial : ℝ) := by
    apply (div_le_iff₀ hXpos).2
    have he := (Real.pow_div_factorial_le_exp q hqpos.le n).trans hX
    simpa [mul_comm] using (div_le_iff₀ hf).mp he
  have hcf : X * (q ^ 2)⁻¹ * (q / X) ^ (n + 2) =
      (q ^ n / X) * (X ^ n)⁻¹ := by
    rw [pow_add, div_pow, div_pow]
    field_simp [hqpos.ne', hXpos.ne', pow_ne_zero n hXpos.ne']
  have he : (2 : ℤ) - ((n + 2 : ℕ) : ℤ) = -(n : ℤ) := by push_cast; ring
  have hb := hM (n + 2) hn (q * (y / X - 1 / 2))
  have hm0 : 0 ≤ M (n + 2) := (abs_nonneg _).trans hb
  rw [iterated_scaledB_coeff (hβ _) hn, hcf, he, zpow_neg, zpow_natCast, Nat.add_sub_cancel]
  calc
    _ = (q ^ n / X) * (X ^ n)⁻¹ * |iteratedDeriv (n + 2) β (q * (y / X - 1 / 2))| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q ^ n / X * (X ^ n)⁻¹)]
    _ ≤ ((n.factorial : ℝ) * (X ^ n)⁻¹) * M (n + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hqfac (by positivity)) hb (abs_nonneg _) (by positivity)
    _ = (M (n + 2) * (n.factorial : ℝ)) * (X ^ n)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end I10Scale

/- From Scan.lean -/
namespace I10Scale

noncomputable def scan (b : ℝ → ℝ) (X y : ℝ) : ℝ :=
  Real.exp (-deriv (phaseShaped b X) y)

lemma phase_deriv {b : ℝ → ℝ} {X y : ℝ} (hX : X ≠ 0)
    (hb : DifferentiableAt ℝ b (y / X - 1 / 2)) :
    deriv (phaseShaped b X) y = -Real.log ((3 / 2 : ℝ) * X) + deriv b (y / X - 1 / 2) := by
  have hs : HasDerivAt (fun x : ℝ => x / X - 1 / 2) (1 / X) y :=
    ((hasDerivAt_id y).div_const X).sub_const (1 / 2)
  have hnl := (hb.hasDerivAt.comp y hs).const_mul X
  have hlin := ((hasDerivAt_id y).neg).mul_const (Real.log ((3 / 2 : ℝ) * X))
  have out := (hlin.add hnl).deriv
  change deriv (phaseShaped b X) y = _ at out
  rw [out]
  field_simp [hX]

lemma phase_deriv2 {b : ℝ → ℝ} {X y : ℝ} (hX : X ≠ 0) (hb : ContDiff ℝ 2 b) :
    iteratedDeriv 2 (phaseShaped b X) y = iteratedDeriv 2 b (y / X - 1 / 2) / X := by
  rw [iterated_phaseShaped hb (by norm_num), ← mul_assoc]
  have hc : X * X⁻¹ ^ 2 = X⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hX, one_mul]
  simp only [hc, div_eq_mul_inv]; ring

lemma scan_explicit {b : ℝ → ℝ} {X y : ℝ} (hX : 0 < X)
    (hb : DifferentiableAt ℝ b (y / X - 1 / 2)) :
    scan b X y = ((3 / 2 : ℝ) * X) * Real.exp (-deriv b (y / X - 1 / 2)) := by
  rw [scan, phase_deriv hX.ne' hb]
  rw [show -( -Real.log ((3 / 2 : ℝ) * X) + deriv b (y / X - 1 / 2)) =
    Real.log ((3 / 2 : ℝ) * X) + -deriv b (y / X - 1 / 2) by ring]
  rw [Real.exp_add, Real.exp_log (by positivity)]

lemma scan_deriv {b : ℝ → ℝ} {X y : ℝ} (hb : ContDiff ℝ 2 b) :
    deriv (scan b X) y = scan b X y * (-iteratedDeriv 2 (phaseShaped b X) y) := by
  let B := phaseShaped b X
  have hB : ContDiff ℝ (1 + 1) B := by
    change ContDiff ℝ 2 (phaseShaped b X)
    exact phaseShaped_smooth hb X
  have hD : ContDiff ℝ 1 (deriv B) := (contDiff_succ_iff_deriv.mp hB).2.2
  have hd := (((hD.differentiable (by norm_num) y).hasDerivAt).neg.exp).deriv
  change deriv (scan b X) y = scan b X y * (-deriv (deriv B) y) at hd
  simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one, B] using hd

lemma exp_box {u : ℝ} (hu : |u| ≤ 1 / 16) :
    15 / 16 ≤ Real.exp u ∧ Real.exp u ≤ 16 / 15 := by
  have hbox := abs_le.mp hu
  have h₁ := Real.add_one_le_exp u
  have h₂ := Real.add_one_le_exp (-u)
  have hlo : 15 / 16 ≤ Real.exp (-u) := by linarith
  have hp := Real.exp_pos u
  rw [Real.exp_neg] at hlo
  have hh := mul_le_mul_of_nonneg_right hlo hp.le
  rw [inv_mul_cancel₀ hp.ne'] at hh
  exact ⟨by linarith, by linarith⟩

theorem scan_window {b : ℝ → ℝ} {X : ℝ} (hX : 0 < X) (hb : ContDiff ℝ 2 b)
    (hsmall : ∀ z ∈ Set.Icc (-(1/2) : ℝ) (1/2), |deriv b z| ≤ 1 / 16)
    (hcurv : ∀ z ∈ Set.Icc (-(1/2) : ℝ) (1/2),
      (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ ≤ -iteratedDeriv 2 b z ∧
      -iteratedDeriv 2 b z ≤ (11 / 10 : ℝ) * (3 * Real.pi)⁻¹) :
    ∀ y ∈ Set.Icc 0 X,
      X ≤ scan b X y ∧ scan b X y ≤ 2 * X ∧
      5 / 7 ≤ 2 * Real.pi * deriv (scan b X) y ∧
      2 * Real.pi * deriv (scan b X) y ≤ 5 / 3 := by
  intro y hy
  let z := y / X - 1 / 2
  have hmem : z ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    have h₀ : 0 ≤ y / X := div_nonneg hy.1 hX.le
    have h₁ : y / X ≤ 1 := (div_le_iff₀ hX).2 (by simpa using hy.2)
    exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have he := exp_box (u := -deriv b z) (by simpa only [abs_neg] using hsmall z hmem)
  have hY : scan b X y = ((3 / 2 : ℝ) * X) * Real.exp (-deriv b z) :=
    scan_explicit hX (hb.differentiable (by norm_num) _)
  have hcur := hcurv z hmem
  have hp : 0 < 3 * Real.pi := by positivity
  have hcur' : (9 / 10 : ℝ) ≤ (3 * Real.pi) * (-iteratedDeriv 2 b z) ∧
      (3 * Real.pi) * (-iteratedDeriv 2 b z) ≤ 11 / 10 := by
    have h₁ := mul_le_mul_of_nonneg_left hcur.1 hp.le
    have h₂ := mul_le_mul_of_nonneg_left hcur.2 hp.le
    have heq (c : ℝ) : (3 * Real.pi) * (c * (3 * Real.pi)⁻¹) = c := by
      rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]
    rw [heq] at h₁
    rw [heq] at h₂
    exact ⟨h₁, h₂⟩
  have hsl : 2 * Real.pi * deriv (scan b X) y =
      ((3 * Real.pi) * (-iteratedDeriv 2 b z)) * Real.exp (-deriv b z) := by
    rw [scan_deriv hb, hY, phase_deriv2 hX.ne' hb]
    change 2 * Real.pi * (((3 / 2 : ℝ) * X) * Real.exp (-deriv b z) *
      (-(iteratedDeriv 2 b z / X))) = _
    field_simp [hX.ne']
  have hYlo := mul_le_mul_of_nonneg_left he.1 (by positivity : 0 ≤ (3 / 2 : ℝ) * X)
  have hYhi := mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ (3 / 2 : ℝ) * X)
  have hl := mul_le_mul hcur'.1 he.1 (by norm_num : 0 ≤ (15 / 16 : ℝ))
    (by linarith [hcur'.1] : 0 ≤ (3 * Real.pi) * (-iteratedDeriv 2 b z))
  have hu := mul_le_mul hcur'.2 he.2 (Real.exp_pos _).le (by norm_num : 0 ≤ (11 / 10 : ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hY]; linarith
  · rw [hY]; linarith
  · rw [hsl]; linarith
  · rw [hsl]; linarith

theorem phase_center {b : ℝ → ℝ} {X : ℝ} (hX : 0 < X) (hb : ContDiff ℝ 2 b)
    (h₁ : deriv b 0 = 0) (h₂ : iteratedDeriv 2 b 0 = -(3 * Real.pi)⁻¹) :
    scan b X (X / 2) = (3 / 2 : ℝ) * X ∧
    iteratedDeriv 2 (phaseShaped b X) (X / 2) = -(3 * Real.pi)⁻¹ / X := by
  have hiz : X / 2 / X = (1 / 2 : ℝ) := (div_eq_iff hX.ne').2 (by ring)
  have hz : X / 2 / X - 1 / 2 = 0 := sub_eq_zero.mpr hiz
  constructor
  · rw [scan_explicit hX (hb.differentiable (by norm_num) _), hz, h₁, neg_zero, Real.exp_zero, mul_one]
  · rw [phase_deriv2 hX.ne' hb, hz, h₂]

end I10Scale

/- From ScaleConstants.lean -/
namespace I10Scale

open scoped ContDiff

noncomputable def quad (a x : ℝ) : ℝ := -a * x ^ 2 / 2

lemma quad_contDiff (a : ℝ) (n : ℕ) : ContDiff ℝ n (quad a) :=
  (contDiff_const.mul (contDiff_id.pow 2)).div_const 2

lemma deriv_quad (a : ℝ) : deriv (quad a) = fun x => -a * x := by
  funext x
  have hd := (((hasDerivAt_pow 2 x).const_mul (-a)).div_const 2).deriv
  change deriv (quad a) x = _ at hd
  rw [hd]
  norm_num
  ring

lemma deriv_neg_lin (a : ℝ) : deriv (fun x : ℝ => -a * x) = fun _ : ℝ => -a := by
  funext x
  simpa only [id, mul_one] using ((hasDerivAt_id x).const_mul (-a)).deriv

lemma iterated_quad_bound (a : ℝ) {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    |iteratedDeriv j (quad a) x| ≤ |a| := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 2 := ⟨j - 2, by omega⟩
  have h : iteratedDeriv (n + 2) (quad a) = iteratedDeriv n (fun _ => -a) := by
    rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', deriv_quad,
      iteratedDeriv_succ', deriv_neg_lin]
  rw [h]
  by_cases hn : n = 0
  · simp [hn]
  · simp [iteratedDeriv_const, hn]

theorem exists_common_derivative_bounds (a : ℝ) (β : ℝ → ℝ)
    (hβ : ∀ n : ℕ, ContDiff ℝ n β)
    (htail : ∀ x : ℝ, (1 / 8 : ℝ) ≤ |x| → β x = -a * x ^ 2 / 2) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ j : ℕ, 2 ≤ j → ∀ x : ℝ,
        |iteratedDeriv j β x| ≤ M j ∧
        |iteratedDeriv j (fun z : ℝ => -a * z ^ 2 / 2) x| ≤ M j := by
  let g : ℝ → ℝ := fun x => β x - quad a x
  have hg (n : ℕ) : ContDiff ℝ n g := (hβ n).sub (quad_contDiff a n)
  have hginfty : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  have hcompact : HasCompactSupport g := by
    have hsub : Function.support g ⊆ Set.Icc (-(1 / 8) : ℝ) (1 / 8) := by
      intro x hx
      by_contra hnot
      have habs : (1 / 8 : ℝ) ≤ |x| := by
        by_contra! hlow
        exact hnot ⟨(abs_lt.mp hlow).1.le, (abs_lt.mp hlow).2.le⟩
      exact hx (by simp only [g, quad, htail x habs, sub_self])
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal hsub isClosed_Icc)
  have hb (j : ℕ) := hcompact.exists_bound_iteratedFDeriv hginfty j
  choose C hC using hb
  refine ⟨fun j => C j + |a|, ?_, ?_⟩
  · intro j
    exact add_nonneg (hC j).1 (abs_nonneg _)
  · intro j hj x
    have hG : |iteratedDeriv j g x| ≤ C j := by
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (hC j).2 j le_rfl x
    have hQ := iterated_quad_bound a hj x
    have hsum : β = g + quad a := by funext z; simp [g, Pi.add_apply]
    refine ⟨?_, hQ.trans (le_add_of_nonneg_left (hC j).1)⟩
    conv_lhs => rw [hsum, iteratedDeriv_add (hg j).contDiffAt (quad_contDiff a j).contDiffAt]
    exact (abs_add_le _ _).trans (add_le_add hG hQ)

end I10Scale

/- From ScaledScan.lean -/
namespace I10Scale

lemma sBeta_deriv2 {β : ℝ → ℝ} {q : ℝ} (hq : q ≠ 0) (hb : ContDiff ℝ 2 β) (z : ℝ) :
    iteratedDeriv 2 (sBeta β q) z = iteratedDeriv 2 β (q * z) := by
  rw [iterated_sBeta hb, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_mul]

lemma sBeta_deriv_zero {β : ℝ → ℝ} {q : ℝ} (hb : ContDiff ℝ 1 β) (h₁ : deriv β 0 = 0) :
    deriv (sBeta β q) 0 = 0 := by
  rw [← iteratedDeriv_one, iterated_sBeta hb, mul_zero, iteratedDeriv_one, h₁, mul_zero, mul_zero]

theorem scan_from_global_curvature {β : ℝ → ℝ} {q X : ℝ} (hq : q ≠ 0) (hX : 0 < X)
    (hb : ∀ j : ℕ, ContDiff ℝ j β) (h₁ : deriv β 0 = 0)
    (h₂ : iteratedDeriv 2 β 0 = -(3 * Real.pi)⁻¹)
    (hc : ∀ x : ℝ, (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ ≤ -iteratedDeriv 2 β x ∧
      -iteratedDeriv 2 β x ≤ (11 / 10 : ℝ) * (3 * Real.pi)⁻¹) :
    (∀ y ∈ Set.Icc 0 X,
      X ≤ scan (sBeta β q) X y ∧ scan (sBeta β q) X y ≤ 2 * X ∧
      5 / 7 ≤ 2 * Real.pi * deriv (scan (sBeta β q) X) y ∧
      2 * Real.pi * deriv (scan (sBeta β q) X) y ≤ 5 / 3) ∧
    (scan (sBeta β q) X (X / 2) = (3 / 2 : ℝ) * X ∧
      iteratedDeriv 2 (scaledB β q X) (X / 2) = -(3 * Real.pi)⁻¹ / X) := by
  let b := sBeta β q
  have hb2 : ContDiff ℝ 2 b := sBeta_smooth (hb 2) q
  have hb1 : ContDiff ℝ (1 + 1) b := hb2
  have hcd : ContDiff ℝ 1 (deriv b) := (contDiff_succ_iff_deriv.mp hb1).2.2
  have h0 : deriv b 0 = 0 := sBeta_deriv_zero (hb 1) h₁
  have h0' : iteratedDeriv 2 b 0 = -(3 * Real.pi)⁻¹ := by
    change iteratedDeriv 2 (sBeta β q) 0 = _
    rw [sBeta_deriv2 hq (hb 2), mul_zero, h₂]
  have hcurv (z : ℝ) : (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ ≤ -iteratedDeriv 2 b z ∧
      -iteratedDeriv 2 b z ≤ (11 / 10 : ℝ) * (3 * Real.pi)⁻¹ := by
    change (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ ≤ -iteratedDeriv 2 (sBeta β q) z ∧ _
    rw [sBeta_deriv2 hq (hb 2)]
    exact hc (q * z)
  have hbnd : ∀ z : ℝ, ‖deriv (deriv b) z‖ ≤ (11 / 10 : ℝ) * (3 * Real.pi)⁻¹ := by
    intro z
    have he : iteratedDeriv 2 b = deriv (deriv b) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← congrFun he z, Real.norm_eq_abs]
    have h0 : 0 ≤ (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ := by positivity
    rw [abs_of_nonpos (neg_nonneg.mp (h0.trans (hcurv z).1))]
    exact (hcurv z).2
  have hsmall : ∀ z ∈ Set.Icc (-(1/2) : ℝ) (1/2), |deriv b z| ≤ 1 / 16 := by
    intro z hz
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (s := (Set.univ : Set ℝ))
      (fun x _ => hcd.differentiable (by norm_num) x) (fun x _ => hbnd x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ z)
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hh
    have habs : |z| ≤ 1 / 2 := abs_le.mpr hz
    have hconst : (11 / 10 : ℝ) * (3 * Real.pi)⁻¹ * (1 / 2) ≤ 1 / 16 := by
      have hp : 0 < 3 * Real.pi := by positivity
      have he : (11 / 10 : ℝ) * (3 * Real.pi)⁻¹ * (1 / 2) = (11 / 20 : ℝ) / (3 * Real.pi) := by
        rw [div_eq_mul_inv]; ring
      rw [he]
      exact (div_le_iff₀ hp).2 (by linarith [Real.pi_gt_three])
    exact hh.trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans hconst)
  refine ⟨scan_window hX hb2 hsmall (fun z _ => hcurv z), ?_⟩
  exact phase_center hX hb2 h0 h0'

end I10Scale

/- From Parameters.lean -/
namespace I10Scale

lemma sBeta_quad (a : ℝ) {q : ℝ} (hq : q ≠ 0) : sBeta (quad a) q = quad a := by
  funext z
  unfold sBeta quad
  field_simp [hq]

/-- Choose a large scale with `X=2*n` and hence an integer center `k=3*n`. -/
theorem choose_even_scale (C X₀ q₀ c : ℝ) (hc : 0 < c) :
    ∃ q : ℝ, ∃ n : ℕ, 1 ≤ q ∧ q₀ ≤ q ∧ 4 * C < c * q ^ 2 ∧
      2 ≤ n ∧ Real.exp q ≤ 2 * (n : ℝ) ∧ X₀ ≤ 2 * (n : ℝ) := by
  let q := max 1 (max q₀ (4 * C / c + 1))
  have hq : 1 ≤ q := le_max_left _ _
  have hq₀ : q₀ ≤ q := (le_max_left q₀ (4 * C / c + 1)).trans (le_max_right _ _)
  have hlarge : 4 * C / c + 1 ≤ q := (le_max_right q₀ (4 * C / c + 1)).trans (le_max_right _ _)
  have hCL : 4 * C < q * c := (div_lt_iff₀ hc).mp (by linarith)
  have hqpos : 0 < q := by linarith
  have hq₂ : q ≤ q ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hqpos.le]
  have hC : 4 * C < c * q ^ 2 := by
    rw [mul_comm q c] at hCL
    exact hCL.trans_le (mul_le_mul_of_nonneg_left hq₂ hc.le)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 : ℝ) (max (Real.exp q / 2) (X₀ / 2)))
  have hn2 : (2 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnInt : 2 ≤ n := by exact_mod_cast hn2.le
  have hexp : Real.exp q / 2 < n :=
    ((le_max_left (Real.exp q / 2) (X₀ / 2)).trans (le_max_right _ _)).trans_lt hn
  have hX₀ : X₀ / 2 < n :=
    ((le_max_right (Real.exp q / 2) (X₀ / 2)).trans (le_max_right _ _)).trans_lt hn
  exact ⟨q, n, hq, hq₀, hC, hnInt, by linarith, by linarith⟩

/-- Increasing X for fixed q can also force the rescaled frequency X/q². -/
lemma choose_even_frequency (q X₀ L₀ : ℝ) (hq : 0 < q) :
    ∃ n : ℕ, 2 ≤ n ∧ Real.exp q ≤ 2 * (n : ℝ) ∧
      X₀ ≤ 2 * (n : ℝ) ∧ L₀ ≤ (2 * (n : ℝ)) / q ^ 2 := by
  let U := max (2 : ℝ) (max (Real.exp q / 2) (max (X₀ / 2) (L₀ * q ^ 2 / 2)))
  obtain ⟨n, hn⟩ := exists_nat_gt U
  have h2 : (2 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hrest : max (Real.exp q / 2) (max (X₀ / 2) (L₀ * q ^ 2 / 2)) < n :=
    (le_max_right _ _).trans_lt hn
  have he : Real.exp q / 2 < n := (le_max_left _ _).trans_lt hrest
  have hrest' : max (X₀ / 2) (L₀ * q ^ 2 / 2) < n := (le_max_right _ _).trans_lt hrest
  have hx : X₀ / 2 < n := (le_max_left _ _).trans_lt hrest'
  have hL : L₀ * q ^ 2 / 2 < n := (le_max_right _ _).trans_lt hrest'
  refine ⟨n, by exact_mod_cast h2.le, by linarith, by linarith, ?_⟩
  exact (le_div_iff₀ (pow_pos hq 2)).2 (by linarith)

lemma quad_exact_second (a x : ℝ) : iteratedDeriv 2 (quad a) x = -a := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_quad, deriv_neg_lin]

lemma window_integer_parameters {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ 2 * (n : ℝ) ∧
    4 * (2 * (n : ℝ)) ≤ ((8 * n : ℕ) : ℝ) ∧
    ((8 * n : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ (2 : ℝ) ∧
    (2 * (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / 4) ≤ 2 * (n : ℝ) ∧
    (3 * n : ℕ) ∈ Finset.Icc 1 (8 * n) ∧
    ((3 * n : ℕ) : ℝ) = (3 / 2 : ℝ) * (2 * (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by linarith, ?_, ?_, ?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  · push_cast; ring_nf; exact le_refl _
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (by linarith : 0 ≤ (n : ℝ))]
  · exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 / 2 : ℝ) + 1 / 4 ≤ 1 by norm_num)).trans (le_of_eq (Real.rpow_one _))
  · push_cast; ring

/-- The center has the same leading term for the two chosen phases. Their individual
claimed error bounds cannot coexist with a larger separation of their integrals. -/
theorem incompatible_pair_errors {iβ iQ leading : ℂ} {X C A L : ℝ}
    (hX : 0 < X) (hA : 0 < A) (hLC : 4 * C < L)
    (hβ : ‖iβ - leading‖ ≤ C * A * (X / X ^ 2 + 1 / X))
    (hQ : ‖iQ - leading‖ ≤ C * A * (X / X ^ 2 + 1 / X))
    (hsep : L * A / X ≤ ‖iβ - iQ‖) : False := by
  have hx : X / X ^ 2 + 1 / X = 2 / X := by
    field_simp [hX.ne']
    ring
  have htriangle : ‖iβ - iQ‖ ≤ ‖iβ - leading‖ + ‖iQ - leading‖ := by
    simpa only [dist_eq_norm, norm_sub_rev leading iQ] using (dist_triangle iβ leading iQ)
  have hh := hsep.trans (htriangle.trans (add_le_add hβ hQ))
  rw [hx] at hh
  have hu : L * A / X ≤ (4 * C) * A / X := by
    convert hh using 1; ring
  have hf : 0 < A / X := div_pos hA hX
  have hv := mul_lt_mul_of_pos_right hLC hf
  exact (not_lt_of_ge hu) (by simpa only [mul_div_assoc] using hv)

end I10Scale

/- From PairConditions.lean -/
namespace I10Scale

/-- Choose the D sequence before either q or X is selected, and use it for both phases. -/
theorem exists_paired_uniform_scale (a : ℝ) (β : ℝ → ℝ)
    (hβ : ∀ n : ℕ, ContDiff ℝ n β)
    (htail : ∀ x : ℝ, (1 / 8 : ℝ) ≤ |x| → β x = -a * x ^ 2 / 2) :
    ∃ D : ℕ → ℝ, (∀ j, 0 < D j) ∧
      ∀ (q X : ℝ), 1 ≤ q → Real.exp q ≤ X →
      ∀ j : ℕ, 2 ≤ j → ∀ y : ℝ,
        |iteratedDeriv j (scaledB β q X) y| ≤ D j * X ^ ((2 : ℤ) - (j : ℤ)) ∧
        |iteratedDeriv j (phaseShaped (quad a) X) y| ≤ D j * X ^ ((2 : ℤ) - (j : ℤ)) := by
  obtain ⟨M, hM₀, hM⟩ := exists_common_derivative_bounds a β hβ htail
  let D (j : ℕ) := 1 + M j * ((j - 2).factorial : ℝ)
  refine ⟨D, ?_, ?_⟩
  · intro j
    dsimp [D]
    have hn : 0 ≤ M j * ((j - 2).factorial : ℝ) := mul_nonneg (hM₀ j) (by positivity)
    linarith
  · intro q X hq hX j hj y
    have hq0 : q ≠ 0 := (show 0 < q by linarith).ne'
    have hbound := uniform_scaledB_bound β M hβ (fun i hi x => (hM i hi x).1) hq hX j hj y
    refine ⟨hbound, ?_⟩
    have hbound' := uniform_scaledB_bound (quad a) M (quad_contDiff a)
      (fun i hi x => (hM i hi x).2) hq hX j hj y
    rw [scaledB, sBeta_quad a hq0] at hbound'
    exact hbound'

end I10Scale

/- From CentralClaim.lean -/
namespace I10Scale

open MeasureTheory

/-- The frozen Goldbach S-I10-v2 statement, verbatim up to indentation. -/
noncomputable def Claim : Prop :=
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  ∀ P : ℝ, 1 < P →
  ∀ (w : ℝ → ℝ) (D : ℕ → ℝ), (∀ order : ℕ, ContDiff ℝ order w) → w (1/2) = 1 →
   (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
   MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
   (∀ j, 0 < D j) →
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
  ∀ (X u T : ℝ) (K : ℕ) (B : ℝ → ℝ), X₀ ≤ X → 4*X ≤ (K:ℝ) → (K:ℝ) ≤ X^P →
   X^((1/2:ℝ)+ε) ≤ T → T ≤ X →
  let J := Set.Icc u (u+T)
  let W : ℝ → ℝ := fun y => w ((y-u)/T)
  let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
  let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
  (∀ order : ℕ, ContDiff ℝ order B) → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
  (∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((2:ℤ)-(j:ℤ))) →
  X ≤ Y u → Y (u+T) ≤ 2*X →
  ∀ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y u) (Y (u+T)), τ x ∈ J ∧ Y (τ x) = x) →
  let Θ : ℕ → ℝ := fun k => B (τ k) + τ k*Real.log k
  let A : ℝ := ∫ u : ℝ, W u
  let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
  let inW : ℕ → Prop := fun k => Y u ≤ (k:ℝ) ∧ (k:ℝ) ≤ Y (u+T)
  letI : DecidablePred inW := Classical.decPred _
  let M : ℕ → ℝ := fun k => if inW k then W (τ k)*Real.sqrt (2*Real.pi/|iteratedDeriv 2 B (τ k)|) else 0
  let core := (Finset.Icc 1 K).filter (fun k : ℕ => inW k ∧ 1/4 ≤ W (τ k))
  (∀ k ∈ core, ‖I k-(M k:ℂ)*e (Θ k-Real.pi/4)‖ ≤ C*M k*(X/T^2+1/X)) ∧
  (∑ k ∈ (Finset.Icc 1 K).filter (fun k => k ∉ core), |‖I k‖-M k|/(Real.sqrt k*A)) ≤ C*(X/T^2+1/X)

noncomputable def centralIntegral (w b : ℝ → ℝ) (X : ℝ) : ℂ :=
  (X : ℂ) * ∫ z : ℝ, (w (z + 1 / 2) : ℂ) * Complex.exp (Complex.I * ((X * b z) : ℂ))

noncomputable def leadingMass (X : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * X / (3 * Real.pi)⁻¹)

lemma central_integral_change (w b : ℝ → ℝ) {X k : ℝ} (hX : 0 < X)
    (hk : k = (3 / 2 : ℝ) * X) :
    (∫ y : ℝ, (w (y / X) : ℂ) *
      Complex.exp (Complex.I * (((phaseShaped b X y + y * Real.log k) : ℝ) : ℂ))) =
      centralIntegral w b X := by
  let F : ℝ → ℂ := fun z => (w (z + 1 / 2) : ℂ) * Complex.exp (Complex.I * ((X * b z) : ℂ))
  have hfun : (fun y : ℝ => (w (y / X) : ℂ) *
      Complex.exp (Complex.I * (((phaseShaped b X y + y * Real.log k) : ℝ) : ℂ))) =
      fun y : ℝ => F (y / X - 1 / 2) := by
    funext y
    have hphase : phaseShaped b X y + y * Real.log k = X * b (y / X - 1 / 2) := by
      rw [hk, phaseShaped]
      ring
    rw [hphase]
    simp [F]
  rw [hfun, Measure.integral_comp_div (fun v => F (v - 1 / 2)) X, abs_of_pos hX]
  simp only [sub_eq_add_neg]
  rw [integral_add_right_eq_self F (-(1 / 2 : ℝ))]
  exact Complex.real_smul

lemma strict_scan_on_interval {b : ℝ → ℝ} {X : ℝ} (hb : ContDiff ℝ 2 b)
    (hs : ∀ y ∈ Set.Icc 0 X, 5 / 7 ≤ 2 * Real.pi * deriv (scan b X) y) :
    StrictMonoOn (scan b X) (Set.Icc 0 X) := by
  have hB : ContDiff ℝ (1 + 1) (phaseShaped b X) := phaseShaped_smooth hb X
  have hD : ContDiff ℝ 1 (deriv (phaseShaped b X)) :=
    (contDiff_succ_iff_deriv.mp hB).2.2
  have hcont : Continuous (scan b X) := Real.continuous_exp.comp hD.continuous.neg
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 X) hcont.continuousOn ?_
  intro y hy
  have hpos : 0 < 2 * Real.pi := by positivity
  have hh := hs y (interior_subset hy)
  exact (pos_of_mul_pos_right (by linarith : 0 < 2 * Real.pi * deriv (scan b X) y) hpos.le)

/-- The frozen claim needs only a right inverse on the scan interval, not a smooth one. -/
theorem exists_scan_rightInverse {b : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X) (hb : ContDiff ℝ 2 b) :
    ∃ τ : ℝ → ℝ, ∀ x ∈ Set.Icc (scan b X 0) (scan b X X),
      τ x ∈ Set.Icc 0 X ∧ scan b X (τ x) = x := by
  classical
  have hB : ContDiff ℝ (1 + 1) (phaseShaped b X) := phaseShaped_smooth hb X
  have hD : ContDiff ℝ 1 (deriv (phaseShaped b X)) := (contDiff_succ_iff_deriv.mp hB).2.2
  have hc : Continuous (scan b X) := Real.continuous_exp.comp hD.continuous.neg
  have hI := intermediate_value_Icc hX hc.continuousOn
  have hex (x : ℝ) : ∃ y : ℝ, x ∈ Set.Icc (scan b X 0) (scan b X X) →
      y ∈ Set.Icc 0 X ∧ scan b X y = x := by
    by_cases hx : x ∈ Set.Icc (scan b X 0) (scan b X X)
    · obtain ⟨y, hy, hy'⟩ := hI hx
      exact ⟨y, fun _ => ⟨hy, hy'⟩⟩
    · exact ⟨0, fun h => False.elim (hx h)⟩
  choose τ hτ using hex
  exact ⟨τ, hτ⟩

/-- Instantiate the exact frozen claim at P=2, epsilon=1/4, X=T=2*n, u=0 and
extract only its stationary leading estimate at k=3*n. -/
theorem central_estimate_of_claim (h : Claim) (w : ℝ → ℝ) (D : ℕ → ℝ)
    (hw : ∀ order : ℕ, ContDiff ℝ order w) (hw₁ : w (1 / 2) = 1)
    (hwp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w x)
    (hwz : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (hwm : MonotoneOn w (Set.Icc 0 (1 / 2)))
    (hwa : AntitoneOn w (Set.Icc (1 / 2) 1)) (hD : ∀ j, 0 < D j) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ n : ℕ, 2 ≤ n → X₀ ≤ 2 * (n : ℝ) →
      ∀ (b τ : ℝ → ℝ), let X : ℝ := 2 * (n : ℝ)
      (∀ order : ℕ, ContDiff ℝ order b) → b 0 = 0 → deriv b 0 = 0 →
      iteratedDeriv 2 b 0 = -(3 * Real.pi)⁻¹ →
      (∀ y ∈ Set.Icc 0 X, 5 / 7 ≤ 2 * Real.pi * deriv (scan b X) y ∧
        2 * Real.pi * deriv (scan b X) y ≤ 5 / 3) →
      (∀ j : ℕ, 2 ≤ j → ∀ y ∈ Set.Icc 0 X,
        |iteratedDeriv j (phaseShaped b X) y| ≤ D j * X ^ ((2 : ℤ) - (j : ℤ))) →
      X ≤ scan b X 0 → scan b X X ≤ 2 * X →
      (∀ x ∈ Set.Icc (scan b X 0) (scan b X X),
        τ x ∈ Set.Icc 0 X ∧ scan b X (τ x) = x) →
      ‖centralIntegral w b X - (leadingMass X : ℂ) * Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ))‖ ≤
        2 * C * leadingMass X / X := by
  obtain ⟨C, X₀, hC, hX₀, hall⟩ := h 2 (by norm_num) w D hw hw₁ hwp hwz hwm hwa hD
    (1 / 4) (by norm_num) (by norm_num)
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro n hn hXn b τ X hb hb₀ hb₁ hb₂ hscan hderiv hY₀ hYX hτ
  let K : ℕ := 8 * n
  let k : ℕ := 3 * n
  let B := phaseShaped b X
  let Y := scan b X
  obtain ⟨hX₂, hK₁, hK₂, hTX, hkset, hk_eq⟩ := window_integer_parameters hn
  have hX : 0 < X := by linarith
  have hbB (j : ℕ) : ContDiff ℝ j B := phaseShaped_smooth (hb j) X
  have hspec := hall X 0 X K B hXn hK₁ hK₂ hTX le_rfl hbB
    (by
      intro y hy
      change 5 / 7 ≤ 2 * Real.pi * deriv (scan b X) y ∧
        2 * Real.pi * deriv (scan b X) y ≤ 5 / 3
      exact hscan y (by simpa only [zero_add] using hy)) (by simpa [B] using hderiv)
    (by simpa [B, scan] using hY₀) (by simpa [B, scan] using hYX)
    τ (by simpa [B, scan] using hτ)
  have hm₀ : X / 2 ∈ Set.Icc 0 X := ⟨by positivity, by linarith⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 X := ⟨le_rfl, hX.le⟩
  have hright : X ∈ Set.Icc 0 X := ⟨hX.le, le_rfl⟩
  have hmono : StrictMonoOn Y (Set.Icc 0 X) := strict_scan_on_interval (hb 2) (fun y hy => (hscan y hy).1)
  have hcenter : Y (X / 2) = (k : ℝ) := (phase_center hX (hb 2) hb₁ hb₂).1.trans hk_eq.symm
  have hk_scan : (k : ℝ) ∈ Set.Icc (Y 0) (Y X) := by
    rw [← hcenter]
    exact ⟨hmono.monotoneOn hzero hm₀ hm₀.1, hmono.monotoneOn hm₀ hright hm₀.2⟩
  have ht := hτ k hk_scan
  have htcenter : τ k = X / 2 := hmono.injOn ht.1 hm₀ (ht.2.trans hcenter.symm)
  have hoff : X / 2 / X = (1 / 2 : ℝ) := (div_eq_iff hX.ne').2 (by ring)
  have hwk : w (τ k / X) = 1 := by rw [htcenter, hoff, hw₁]
  have hcore := hspec.1 k (by
    simp only [Finset.mem_filter, zero_add, sub_zero]
    refine ⟨hkset, ?_, ?_⟩
    · exact hk_scan
    · rw [hwk]; norm_num)
  have hθ : B (τ k) + τ k * Real.log k = 0 := by
    rw [htcenter, hk_eq]
    change phaseShaped b X (X / 2) + X / 2 * Real.log (3 / 2 * X) = 0
    rw [phaseShaped, hoff, sub_self, hb₀, mul_zero]
    ring
  have ha : 0 < (3 * Real.pi)⁻¹ := by positivity
  have hA : |iteratedDeriv 2 B (τ k)| = (3 * Real.pi)⁻¹ / X := by
    rw [htcenter, (phase_center hX (hb 2) hb₁ hb₂).2, neg_div, abs_neg,
      abs_of_pos (div_pos ha hX)]
  have hM : w (τ k / X) * Real.sqrt (2 * Real.pi / |iteratedDeriv 2 B (τ k)|) =
      leadingMass X := by
    rw [hwk, one_mul, hA, leadingMass]
    congr 1
    field_simp [hX.ne', ha.ne']
  have hIc : (∫ u : ℝ, (w (u / X) : ℂ) * Complex.exp (Complex.I *
      (((B u + u * Real.log (k : ℝ)) : ℝ) : ℂ))) = centralIntegral w b X :=
    central_integral_change w b hX hk_eq
  have hk_yes : Real.exp (-deriv B 0) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ Real.exp (-deriv B X) := hk_scan
  have hnorm : ‖centralIntegral w b X - (leadingMass X : ℂ) *
      Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ))‖ ≤ C * leadingMass X * (X / X ^ 2 + 1 / X) := by
    simpa only [zero_add, sub_zero, ite_eq_left hk_yes, hM, hθ, zero_sub, hIc] using hcore
  convert hnorm using 1
  field_simp [hX.ne']
  ring

end I10Scale

/- From ExactReduction.lean -/
namespace I10Scale

/-- The frozen statement is incompatible with a uniform lower comparison for the two
center integrals. The only analytic input here is `hgap`, stated independently of the
claim, scale constants, scan, stationary amplitude and window-core membership. -/
theorem not_claim_of_central_samples (w β : ℝ → ℝ)
    (hw : ∀ order : ℕ, ContDiff ℝ order w) (hw₁ : w (1 / 2) = 1)
    (hwp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w x)
    (hwz : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (hwm : MonotoneOn w (Set.Icc 0 (1 / 2)))
    (hwa : AntitoneOn w (Set.Icc (1 / 2) 1))
    (hβ : ∀ order : ℕ, ContDiff ℝ order β)
    (hβ₀ : β 0 = 0) (hβ₁ : deriv β 0 = 0)
    (hβ₂ : iteratedDeriv 2 β 0 = -(3 * Real.pi)⁻¹)
    (hcurv : ∀ x : ℝ, (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ ≤ -iteratedDeriv 2 β x ∧
      -iteratedDeriv 2 β x ≤ (11 / 10 : ℝ) * (3 * Real.pi)⁻¹)
    (htail : ∀ x : ℝ, (1 / 8 : ℝ) ≤ |x| → β x = quad (3 * Real.pi)⁻¹ x)
    (hgap : Claim → ∀ C X₀ : ℝ, 0 < C → 2 ≤ X₀ →
      ∃ (q : ℝ) (n : ℕ) (L : ℝ), 1 ≤ q ∧ 2 ≤ n ∧ Real.exp q ≤ 2 * (n : ℝ) ∧
        X₀ ≤ 2 * (n : ℝ) ∧ 4 * C < L ∧
        let X : ℝ := 2 * (n : ℝ)
        L * leadingMass X / X ≤
          ‖centralIntegral w (sBeta β q) X - centralIntegral w (quad (3 * Real.pi)⁻¹) X‖) :
    ¬Claim := by
  intro h
  let a : ℝ := (3 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨D, hD, hderiv⟩ := exists_paired_uniform_scale a β hβ htail
  obtain ⟨C, X₀, hC, hX₀, hcentral⟩ := central_estimate_of_claim h w D hw hw₁ hwp hwz hwm hwa hD
  obtain ⟨q, n, L, hq, hn, hExp, hXn, hqC, hsep⟩ := hgap h C X₀ hC hX₀
  have hqpos : 0 < q := by linarith
  let X : ℝ := 2 * (n : ℝ)
  have hX : 0 < X := (Real.exp_pos q).trans_le hExp
  let p := sBeta β q
  let Q := quad a
  have hp (j : ℕ) : ContDiff ℝ j p := sBeta_smooth (hβ j) q
  have hp₀ : p 0 = 0 := by simp [p, sBeta, hβ₀]
  have hp₁ : deriv p 0 = 0 := sBeta_deriv_zero (hβ 1) hβ₁
  have hp₂ : iteratedDeriv 2 p 0 = -a := by
    change iteratedDeriv 2 (sBeta β q) 0 = _
    rw [sBeta_deriv2 hqpos.ne' (hβ 2), mul_zero, hβ₂]
  have hQ₀ : Q 0 = 0 := by simp [Q, quad]
  have hQ₁ : deriv Q 0 = 0 := by
    change deriv (quad a) 0 = 0
    rw [deriv_quad]
    simp
  have hQ₂ (x : ℝ) : iteratedDeriv 2 Q x = -a := quad_exact_second a x
  have hQcurv (x : ℝ) : (9 / 10 : ℝ) * a ≤ -iteratedDeriv 2 Q x ∧
      -iteratedDeriv 2 Q x ≤ (11 / 10 : ℝ) * a := by rw [hQ₂]; constructor <;> linarith
  have hpWin := (scan_from_global_curvature hqpos.ne' hX hβ hβ₁ hβ₂ hcurv).1
  have hQWinRaw := (scan_from_global_curvature (q := 1) one_ne_zero hX
    (quad_contDiff a) hQ₁ (hQ₂ 0) hQcurv).1
  rw [sBeta_quad a one_ne_zero] at hQWinRaw
  obtain ⟨τp, hτp⟩ := exists_scan_rightInverse hX.le (hp 2)
  obtain ⟨τQ, hτQ⟩ := exists_scan_rightInverse hX.le (quad_contDiff a 2)
  have hzero : (0 : ℝ) ∈ Set.Icc 0 X := ⟨le_rfl, hX.le⟩
  have hright : X ∈ Set.Icc 0 X := ⟨hX.le, le_rfl⟩
  have herrp := hcentral n hn hXn p τp hp hp₀ hp₁ hp₂
    (fun y hy => (hpWin y hy).2.2)
    (fun j hj y _ => (hderiv q X hq hExp j hj y).1)
    (hpWin 0 hzero).1 (hpWin X hright).2.1 hτp
  have herrQ := hcentral n hn hXn Q τQ (quad_contDiff a) hQ₀ hQ₁ (hQ₂ 0)
    (fun y hy => (hQWinRaw y hy).2.2)
    (fun j hj y _ => (hderiv q X hq hExp j hj y).2)
    (hQWinRaw 0 hzero).1 (hQWinRaw X hright).2.1 hτQ
  have hA : 0 < leadingMass X := by unfold leadingMass; positivity
  have horiginalError : X / X ^ 2 + 1 / X = 2 / X := by field_simp [hX.ne']; ring
  have he1 : ‖centralIntegral w p X - (leadingMass X : ℂ) *
      Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ))‖ ≤
      C * leadingMass X * (X / X ^ 2 + 1 / X) := by
    rw [horiginalError]
    convert herrp using 1; ring
  have he2 : ‖centralIntegral w Q X - (leadingMass X : ℂ) *
      Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ))‖ ≤
      C * leadingMass X * (X / X ^ 2 + 1 / X) := by
    rw [horiginalError]
    convert herrQ using 1; ring
  exact incompatible_pair_errors hX hA hqC he1 he2 hsep

/-- A uniform all-real-parameter separation is one way to produce the bad samples. -/
theorem not_claim_of_central_separation (w β : ℝ → ℝ)
    (hw : ∀ order : ℕ, ContDiff ℝ order w) (hw₁ : w (1 / 2) = 1)
    (hwp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w x)
    (hwz : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (hwm : MonotoneOn w (Set.Icc 0 (1 / 2)))
    (hwa : AntitoneOn w (Set.Icc (1 / 2) 1))
    (hβ : ∀ order : ℕ, ContDiff ℝ order β)
    (hβ₀ : β 0 = 0) (hβ₁ : deriv β 0 = 0)
    (hβ₂ : iteratedDeriv 2 β 0 = -(3 * Real.pi)⁻¹)
    (hcurv : ∀ x : ℝ, (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ ≤ -iteratedDeriv 2 β x ∧
      -iteratedDeriv 2 β x ≤ (11 / 10 : ℝ) * (3 * Real.pi)⁻¹)
    (htail : ∀ x : ℝ, (1 / 8 : ℝ) ≤ |x| → β x = quad (3 * Real.pi)⁻¹ x)
    (hgap : Claim → ∃ c q₀ L₀ : ℝ, 0 < c ∧
      ∀ q : ℝ, 1 ≤ q → q₀ ≤ q → ∀ n : ℕ, 2 ≤ n →
      Real.exp q ≤ 2 * (n : ℝ) → L₀ ≤ (2 * (n : ℝ)) / q ^ 2 →
      let X : ℝ := 2 * (n : ℝ)
      c * q ^ 2 * leadingMass X / X ≤
        ‖centralIntegral w (sBeta β q) X - centralIntegral w (quad (3 * Real.pi)⁻¹) X‖) :
    ¬Claim := by
  apply not_claim_of_central_samples w β hw hw₁ hwp hwz hwm hwa hβ hβ₀ hβ₁ hβ₂ hcurv htail
  intro h C X₀ hC hX₀
  obtain ⟨c, q₀, L₀, hc, hsep⟩ := hgap h
  obtain ⟨q, _, hq, hq₀, hqC, _, _, _⟩ := choose_even_scale C X₀ q₀ c hc
  have hqpos : 0 < q := by linarith
  obtain ⟨n, hn, hExp, hXn, hfreq⟩ := choose_even_frequency q X₀ L₀ hqpos
  exact ⟨q, n, c * q ^ 2, hq, hn, hExp, hXn, hqC, hsep q hq hq₀ n hn hExp hfreq⟩

end I10Scale

/- From GridReduction.lean -/
namespace I10Scale

lemma leadingMass_sq_mul {q U : ℝ} (hq : 0 ≤ q) :
    leadingMass (q ^ 2 * U) = q * leadingMass U := by
  unfold leadingMass
  rw [show 2 * Real.pi * (q ^ 2 * U) / (3 * Real.pi)⁻¹ =
      q ^ 2 * (2 * Real.pi * U / (3 * Real.pi)⁻¹) by ring]
  rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]

/-- Integer q and the even frequency 2*m suffice: take X=2*q²*m. -/
theorem choose_even_grid (C X₀ q₀ L₀ c : ℝ) (hc : 0 < c) :
    ∃ q m : ℕ, 1 ≤ q ∧ q₀ ≤ (q : ℝ) ∧ 4 * C < c * (q : ℝ)^2 ∧
      2 ≤ m ∧ L₀ ≤ 2 * (m : ℝ) ∧
      let n : ℕ := q ^ 2 * m
      2 ≤ n ∧ Real.exp (q : ℝ) ≤ 2 * (n : ℝ) ∧ X₀ ≤ 2 * (n : ℝ) := by
  let V := max 1 (max q₀ (4 * C / c + 1))
  obtain ⟨q, hq⟩ := exists_nat_gt V
  have hq₁ : (1 : ℝ) ≤ q := ((le_max_left _ _).trans_lt hq).le
  have hq₁n : 1 ≤ q := by exact_mod_cast hq₁
  have hq₀ : q₀ ≤ (q : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans_lt hq).le)
  have hqC' : 4 * C / c + 1 ≤ (q : ℝ) := ((le_max_right _ _).trans ((le_max_right _ _).trans_lt hq).le)
  have hqCL : 4 * C < (q : ℝ) * c := (div_lt_iff₀ hc).mp (by linarith)
  have hqpos : 0 < (q:ℝ) := by linarith
  have hq₂ : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) hqpos.le]
  have hqC : 4 * C < c * (q:ℝ)^2 := by
    rw [mul_comm (q:ℝ) c] at hqCL
    exact hqCL.trans_le (mul_le_mul_of_nonneg_left hq₂ hc.le)
  let U : ℝ := max 2 (max (L₀ / 2) (max (Real.exp (q : ℝ) / 2) (X₀ / 2)))
  obtain ⟨m, hm⟩ := exists_nat_gt U
  have hm₂ : (2 : ℝ) ≤ (m : ℝ) := ((le_max_left _ _).trans_lt hm).le
  have hm₂n : 2 ≤ m := by exact_mod_cast hm₂
  have hrest : max (L₀ / 2) (max (Real.exp (q : ℝ) / 2) (X₀ / 2)) < (m : ℝ) :=
    (le_max_right _ _).trans_lt hm
  have hmL : L₀ / 2 < (m : ℝ) := (le_max_left _ _).trans_lt hrest
  have hrest' : max (Real.exp (q : ℝ) / 2) (X₀ / 2) < (m : ℝ) := (le_max_right _ _).trans_lt hrest
  have hmexp : Real.exp (q : ℝ) / 2 < (m : ℝ) := (le_max_left _ _).trans_lt hrest'
  have hmX : X₀ / 2 < (m : ℝ) := (le_max_right _ _).trans_lt hrest'
  have hN : (m : ℝ) ≤ ((q ^ 2 * m : ℕ) : ℝ) := by
    push_cast
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (hq₁.trans hq₂) (show (0 : ℝ) ≤ (m : ℝ) by positivity))
  have hNn : 2 ≤ q ^ 2 * m := by exact_mod_cast hm₂.trans hN
  exact ⟨q, m, hq₁n, hq₀, hqC, hm₂n, by linarith, hNn, by linarith, by linarith⟩

/-- It suffices to separate the two center integrals on the integer q,m grid. -/
theorem not_claim_of_grid_separation (w β : ℝ → ℝ)
    (hw : ∀ order : ℕ, ContDiff ℝ order w) (hw₁ : w (1 / 2) = 1)
    (hwp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w x)
    (hwz : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (hwm : MonotoneOn w (Set.Icc 0 (1 / 2)))
    (hwa : AntitoneOn w (Set.Icc (1 / 2) 1))
    (hβ : ∀ order : ℕ, ContDiff ℝ order β)
    (hβ₀ : β 0 = 0) (hβ₁ : deriv β 0 = 0)
    (hβ₂ : iteratedDeriv 2 β 0 = -(3 * Real.pi)⁻¹)
    (hcurv : ∀ x : ℝ, (9 / 10 : ℝ) * (3 * Real.pi)⁻¹ ≤ -iteratedDeriv 2 β x ∧
      -iteratedDeriv 2 β x ≤ (11 / 10 : ℝ) * (3 * Real.pi)⁻¹)
    (htail : ∀ x : ℝ, (1 / 8 : ℝ) ≤ |x| → β x = quad (3 * Real.pi)⁻¹ x)
    (hgap : Claim → ∃ c q₀ L₀ : ℝ, 0 < c ∧
      ∀ q m : ℕ, 1 ≤ q → q₀ ≤ (q : ℝ) → 2 ≤ m → L₀ ≤ 2 * (m : ℝ) →
      let X : ℝ := 2 * ((q ^ 2 * m : ℕ) : ℝ)
      Real.exp (q : ℝ) ≤ X → c * (q : ℝ) ^ 2 * leadingMass X / X ≤
        ‖centralIntegral w (sBeta β q) X - centralIntegral w (quad (3 * Real.pi)⁻¹) X‖) :
    ¬Claim := by
  apply not_claim_of_central_samples w β hw hw₁ hwp hwz hwm hwa hβ hβ₀ hβ₁ hβ₂ hcurv htail
  intro h C X₀ hC hX₀
  obtain ⟨c, q₀, L₀, hc, hsep⟩ := hgap h
  obtain ⟨q, m, hq, hq₀, hqC, hm, hmL, hN, hE, hX⟩ := choose_even_grid C X₀ q₀ L₀ c hc
  have hqReal : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact ⟨q, q ^ 2 * m, c * (q : ℝ) ^ 2, hqReal, hN, hE, hX, hqC,
    hsep q m hq hq₀ hm hmL hE⟩

end I10Scale

/- From QuadCenter.lean -/
namespace I10Scale

/-- The frozen claim by itself supplies the center estimate for a fixed legal window
and the unperturbed quadratic phase, at every sufficiently large even scale. -/
theorem quad_center_estimate_of_claim (h : Claim) (w : ℝ → ℝ)
    (hw : ∀ order : ℕ, ContDiff ℝ order w) (hw₁ : w (1 / 2) = 1)
    (hwp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w x)
    (hwz : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (hwm : MonotoneOn w (Set.Icc 0 (1 / 2)))
    (hwa : AntitoneOn w (Set.Icc (1 / 2) 1)) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ m : ℕ, 2 ≤ m → X₀ ≤ 2 * (m : ℝ) → let X : ℝ := 2 * (m : ℝ)
      ‖centralIntegral w (quad (3 * Real.pi)⁻¹) X -
        (leadingMass X : ℂ) * Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ))‖ ≤
        2 * C * leadingMass X / X := by
  let a : ℝ := (3 * Real.pi)⁻¹
  let Q := quad a
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨D, hD, hderiv⟩ := exists_paired_uniform_scale a Q (quad_contDiff a) (fun _ _ => rfl)
  obtain ⟨C, X₀, hC, hX₀, hcent⟩ := central_estimate_of_claim h w D hw hw₁ hwp hwz hwm hwa hD
  refine ⟨C, max X₀ (Real.exp 1), hC, hX₀.trans (le_max_left _ _), ?_⟩
  intro m hm hXm X
  have hX₀' : X₀ ≤ X := (le_max_left _ _).trans hXm
  have he : Real.exp 1 ≤ X := (le_max_right _ _).trans hXm
  have hX : 0 < X := (Real.exp_pos _).trans_le he
  have hQ₀ : Q 0 = 0 := by simp [Q, quad]
  have hQ₁ : deriv Q 0 = 0 := by change deriv (quad a) 0 = 0; rw [deriv_quad]; simp
  have hQ₂ (z : ℝ) : iteratedDeriv 2 Q z = -a := quad_exact_second a z
  have hcurv (z : ℝ) : (9 / 10 : ℝ) * a ≤ -iteratedDeriv 2 Q z ∧
      -iteratedDeriv 2 Q z ≤ (11 / 10 : ℝ) * a := by rw [hQ₂]; constructor <;> linarith
  have hwin := (scan_from_global_curvature (q := 1) one_ne_zero hX
    (quad_contDiff a) hQ₁ (hQ₂ 0) hcurv).1
  rw [sBeta_quad a one_ne_zero] at hwin
  obtain ⟨τ, hτ⟩ := exists_scan_rightInverse hX.le (quad_contDiff a 2)
  have hzero : (0 : ℝ) ∈ Set.Icc 0 X := ⟨le_rfl, hX.le⟩
  have hright : X ∈ Set.Icc 0 X := ⟨hX.le, le_rfl⟩
  exact hcent m hm hX₀' Q τ (quad_contDiff a) hQ₀ hQ₁ (hQ₂ 0)
    (fun y hy => (hwin y hy).2.2) (fun j hj y _ => (hderiv 1 X le_rfl he j hj y).2)
    (hwin 0 hzero).1 (hwin X hright).2.1 hτ

end I10Scale

/- From AnalyticBase.lean -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace SI10AnalyticBase

theorem smoothInverseIdOutside (r : ℝ) (f f' : ℝ → ℝ)
    (hsm : ∀ n : ℕ, ContDiff ℝ n f)
    (hfd : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 < f' x)
    (hid : ∀ x, r ≤ |x| → f x = x) :
    ∃ F : ℝ ≃ₜ ℝ, (F : ℝ → ℝ) = f ∧
      (∀ n : ℕ, ContDiff ℝ n (F.symm : ℝ → ℝ)) ∧
      (∀ x, HasDerivAt F.symm (f' (F.symm x))⁻¹ x) := by
  have hm := strictMono_of_hasDerivAt_pos hfd hpos
  have hsur : Function.Surjective f := by
    intro y
    let R : ℝ := |y| + |r| + 1
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hrR : r ≤ R := (le_abs_self r).trans (by dsimp [R]; linarith [abs_nonneg y])
    have hneg : f (-R) = -R := hid (-R) (by simpa [abs_of_nonneg hR0] using hrR)
    have hposR : f R = R := hid R (by simpa [abs_of_nonneg hR0] using hrR)
    have hy : y ∈ Icc (f (-R)) (f R) := by
      rw [hneg, hposR]
      exact abs_le.mp (by dsimp [R]; linarith [abs_nonneg r])
    have hh := intermediate_value_Icc (show -R ≤ R by linarith)
      ((hsm 0).continuous.continuousOn : ContinuousOn f (Icc (-R) R))
    obtain ⟨x, _, heq⟩ := hh hy
    exact ⟨x, heq⟩
  let F := (StrictMono.orderIsoOfSurjective f hm hsur).toHomeomorph
  refine ⟨F, rfl, ?_, ?_⟩
  · intro n
    exact F.contDiff_symm_deriv (fun x ↦ (hpos x).ne') hfd (hsm n)
  · intro x
    exact HasDerivAt.of_local_left_inverse F.symm.continuous.continuousAt
      (hfd _) (hpos _).ne' (Eventually.of_forall fun y ↦ F.apply_symm_apply y)

theorem changeWholeComplex (F : ℝ ≃ₜ ℝ) (F' : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hpos : ∀ x, 0 ≤ F' x)
    (g : ℝ → ℂ) :
    (∫ y : ℝ, g y) = ∫ x : ℝ, (F' x : ℂ) * g (F x) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ)
    MeasurableSet.univ (fun x _ ↦ (hF x).hasDerivWithinAt) F.injective.injOn g
  have hi : (F : ℝ → ℝ) '' univ = univ := image_univ.trans F.surjective.range_eq
  have ha (x : ℝ) : |F' x| • g (F x) = (F' x : ℂ) * g (F x) := by
    rw [abs_of_nonneg (hpos x), Complex.real_smul]
  simpa only [hi, Measure.restrict_univ, ha] using h

theorem compactIBPComplex (U U' E E' : ℝ → ℂ)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hE : ∀ x, HasDerivAt E (E' x) x)
    (hUc : HasCompactSupport U) (hU'c : HasCompactSupport U')
    (hU' : Continuous U') (hE' : Continuous E') :
    (∫ x : ℝ, U x * E' x) = - (∫ x : ℝ, U' x * E x) := by
  have hUC : Continuous U := continuous_iff_continuousAt.2 fun x ↦ (hU x).continuousAt
  have hEC : Continuous E := continuous_iff_continuousAt.2 fun x ↦ (hE x).continuousAt
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hU x) (fun x _ ↦ hE x)
    ((hUC.mul hE').integrable_of_hasCompactSupport hUc.mul_right)
    ((hU'.mul hEC).integrable_of_hasCompactSupport hU'c.mul_right)
    ((hUC.mul hEC).integrable_of_hasCompactSupport hUc.mul_right)


def chirp (c x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-(c*x^2/2) : ℝ) : ℂ))

theorem hasDerivAt_chirp (c x : ℝ) :
    HasDerivAt (chirp c) (-(Complex.I * (c : ℂ)) * (x : ℂ) * chirp c x) x := by
  have hr : HasDerivAt (fun t : ℝ ↦ -(c*t^2/2)) (-(c*x)) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul c).div_const 2).neg
    convert h using 1
    norm_num
    ring
  have h := (hr.ofReal_comp.const_mul Complex.I).cexp
  change HasDerivAt (chirp c) (chirp c x * (Complex.I * (↑(-(c*x)) : ℂ))) x at h
  have heq : Complex.I * (↑(-(c*x)) : ℂ) = -(Complex.I * (c : ℂ)) * (x : ℂ) := by
    push_cast
    ring
  rw [heq, mul_comm (chirp c x)] at h
  exact h

theorem quadraticMoment (c : ℝ) (hc : c ≠ 0) (b : ℝ → ℂ)
    (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b) :
    (∫ x : ℝ, (x : ℂ)^2 * b x * chirp c x) =
      (Complex.I * (c : ℂ))⁻¹ * ∫ x : ℝ, (b x + (x : ℂ) * deriv b x) * chirp c x := by
  let D : ℂ := Complex.I * (c : ℂ)
  let U : ℝ → ℂ := fun x ↦ (x : ℂ) * b x
  let U' : ℝ → ℂ := fun x ↦ b x + (x : ℂ) * deriv b x
  let E' : ℝ → ℂ := fun x ↦ -D * (x : ℂ) * chirp c x
  have hU (x : ℝ) : HasDerivAt U (U' x) x := by
    have hh := (hasDerivAt_id x).ofReal_comp.fun_mul
      ((hb.differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt :
        HasDerivAt b (deriv b x) x)
    simpa only [U, U', id_eq, Complex.ofReal_one, one_mul] using hh
  have hU' : Continuous U' := by
    exact hb.continuous.add (Complex.continuous_ofReal.mul hb.continuous_deriv_one)
  have hE' : Continuous E' := 
    (continuous_const.mul Complex.continuous_ofReal).mul
      (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_chirp c x).continuousAt)
  have hUc : HasCompactSupport U := hbc.mul_left
  have hU'c : HasCompactSupport U' := hbc.add hbc.deriv.mul_left
  have h := compactIBPComplex U U' (chirp c) E' hU (hasDerivAt_chirp c) hUc hU'c hU' hE'
  have heq : (fun x : ℝ ↦ U x * E' x) =
      (fun x : ℝ ↦ (-D) * ((x : ℂ)^2 * b x * chirp c x)) := by
    funext x
    dsimp [U,E']
    ring
  have hh : D * (∫ x : ℝ, (x : ℂ)^2 * b x * chirp c x) =
      ∫ x : ℝ, (b x + (x : ℂ) * deriv b x) * chirp c x := by
    rw [heq, integral_const_mul, neg_mul] at h
    exact neg_injective h
  have hD : D ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  change (∫ x : ℝ, (x : ℂ)^2 * b x * chirp c x) =
      D⁻¹ * ∫ x : ℝ, (b x + (x : ℂ) * deriv b x) * chirp c x
  rw [← hh, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

end SI10AnalyticBase

/- From FlatWindow.lean -/
open Set
open scoped ContDiff
noncomputable section
namespace SI10Proto

structure Window (w : ℝ → ℝ) : Prop where
  smooth : ∀ order : ℕ, ContDiff ℝ order w
  peak : w (1/2) = 1
  pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < w x
  support : ∀ x : ℝ, x ∉ Ioo (0:ℝ) 1 → w x = 0
  rise : MonotoneOn w (Icc 0 (1/2))
  fall : AntitoneOn w (Icc (1/2) 1)

def flat (x : ℝ) : ℝ :=
  Real.smoothTransition (4*x) * Real.smoothTransition (4*(1-x))

theorem flat_plateau {x : ℝ} (hx : x ∈ Icc (1/4:ℝ) (3/4)) : flat x = 1 := by
  rw [flat, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem flat_window : Window flat := by
  refine ⟨fun n ↦ ?_, flat_plateau (by constructor <;> norm_num), ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop :
        ContDiff ℝ n (fun x : ℝ ↦ 4*x))).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop :
        ContDiff ℝ n (fun x : ℝ ↦ 4*(1-x))))
  · intro x hx
    exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith [hx.1]))
      (Real.smoothTransition.pos_of_pos (by linarith [hx.2]))
  · intro x hx
    by_cases h : x ≤ 0
    · rw [flat, show Real.smoothTransition (4*x) = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · have hx' : 1 ≤ x := le_of_not_gt (fun hi ↦ hx ⟨lt_of_not_ge h, hi⟩)
      rw [flat, show Real.smoothTransition (4*(1-x)) = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · intro x hx y hy hxy
    have hxs : 1 ≤ 4*(1-x) := by linarith [hx.2]
    have hys : 1 ≤ 4*(1-y) := by linarith [hy.2]
    rw [flat, flat, Real.smoothTransition.one_of_one_le hxs,
      Real.smoothTransition.one_of_one_le hys, mul_one, mul_one]
    exact Real.smoothTransition.monotone (by linarith)
  · intro x hx y hy hxy
    have hxs : 1 ≤ 4*x := by linarith [hx.1]
    have hys : 1 ≤ 4*y := by linarith [hy.1]
    rw [flat, flat, Real.smoothTransition.one_of_one_le hxs,
      Real.smoothTransition.one_of_one_le hys, one_mul, one_mul]
    exact Real.smoothTransition.monotone (by linarith)

end SI10Proto

/- From Shapes.lean -/
open Set Function
open scoped ContDiff
noncomputable section
namespace SI10Shape

def phi (x : ℝ) : ℝ := Real.smoothTransition (1 - 64*x^2)

theorem phi_even (x : ℝ) : phi (-x) = phi x := by simp [phi]
theorem phi_zero : phi 0 = 1 := by simp [phi]
theorem phi_smooth (n : ℕ) : ContDiff ℝ n phi :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem phi_zero_far {x : ℝ} (hx : 1/8 ≤ |x|) : phi x = 0 := by
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) hx 2
  rw [sq_abs] at hs
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem phi_tsupport : tsupport phi ⊆ Icc (-(1/8 : ℝ)) (1/8) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h ↦ hx (phi_zero_far h.le))

theorem compact_of_tsupport {f : ℝ → ℝ}
    (h : tsupport f ⊆ Icc (-(1/8 : ℝ)) (1/8)) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h

theorem outside_support {f : ℝ → ℝ} (h : tsupport f ⊆ Icc (-(1/8 : ℝ)) (1/8))
    {x : ℝ} (hx : 1/8 < |x|) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hmem ↦ (not_le_of_gt hx) (abs_le.mpr (h hmem)))

theorem deriv_support_bound {f : ℝ → ℝ} (hf : tsupport f ⊆ Icc (-(1/8 : ℝ)) (1/8)) :
    tsupport (deriv f) ⊆ Icc (-(1/8 : ℝ)) (1/8) :=
  tsupport_deriv_subset.trans hf

theorem deriv_even_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have h := deriv_comp_neg f x
  rw [funext hf] at h
  linarith

theorem derivative_smooth {f : ℝ → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n f) :
    ∀ n : ℕ, ContDiff ℝ n (deriv f) := by
  intro n
  exact ContDiff.deriv' (by simpa using h (n+1))

def b (x : ℝ) : ℝ := 3*phi x + x*deriv phi x
def H (x : ℝ) : ℝ := b x + x*deriv b x
def g (x : ℝ) : ℝ := x^3*phi x

theorem b_even (x : ℝ) : b (-x) = b x := by
  simp [b, phi_even, deriv_even_odd phi_even]

theorem H_even (x : ℝ) : H (-x) = H x := by
  simp [H, b_even, deriv_even_odd b_even]

theorem H_zero : H 0 = 3 := by norm_num [H,b,phi_zero]

theorem b_smooth (n : ℕ) : ContDiff ℝ n b :=
  (contDiff_const.mul (phi_smooth n)).add
    (contDiff_id.mul (derivative_smooth phi_smooth n))

theorem H_smooth (n : ℕ) : ContDiff ℝ n H :=
  (b_smooth n).add (contDiff_id.mul (derivative_smooth b_smooth n))

theorem g_smooth (n : ℕ) : ContDiff ℝ n g :=
  (contDiff_id.pow 3).mul (phi_smooth n)

theorem b_tsupport : tsupport b ⊆ Icc (-(1/8 : ℝ)) (1/8) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hnon
  exact hx (by simp [b, image_eq_zero_of_notMem_tsupport (fun hy ↦ hnon (phi_tsupport hy)),
    image_eq_zero_of_notMem_tsupport (fun hy ↦ hnon (deriv_support_bound phi_tsupport hy))])

theorem H_tsupport : tsupport H ⊆ Icc (-(1/8 : ℝ)) (1/8) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hnon
  exact hx (by simp [H, image_eq_zero_of_notMem_tsupport (fun hy ↦ hnon (b_tsupport hy)),
    image_eq_zero_of_notMem_tsupport (fun hy ↦ hnon (deriv_support_bound b_tsupport hy))])

theorem g_tsupport : tsupport g ⊆ Icc (-(1/8 : ℝ)) (1/8) := by
  exact tsupport_mul_subset_right.trans phi_tsupport

theorem hasDerivAt_g (x : ℝ) : HasDerivAt g (x^2*b x) x := by
  have hd := (hasDerivAt_pow 3 x).fun_mul
    ((phi_smooth 1).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have Eq' : ((3 : ℕ) : ℝ) * x^(3-1 : ℕ) * phi x + x^3 * deriv phi x = x^2*b x := by
    norm_num [b]
    ring
  rw [Eq'] at hd
  exact hd

theorem compact_abs_bound {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |f x| ≤ A := by
  obtain ⟨x,hx⟩ := hf.abs.exists_forall_ge_of_hasCompactSupport hc.abs
  exact ⟨|f x|,abs_nonneg _,hx⟩

theorem exists_delta :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x, |δ*deriv g x| ≤ 1/100) ∧
      (∀ x, |δ*deriv (deriv g) x| ≤ 1/100) := by
  obtain ⟨A,hA,hAv⟩ := compact_abs_bound (derivative_smooth g_smooth 0).continuous
    (compact_of_tsupport (deriv_support_bound g_tsupport))
  obtain ⟨B,hB,hBv⟩ := compact_abs_bound
    (derivative_smooth (derivative_smooth g_smooth) 0).continuous
    (compact_of_tsupport (deriv_support_bound (deriv_support_bound g_tsupport)))
  let δ : ℝ := 1/(100*(1+A+B))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hden : 0 < 100*(1+A+B) := by positivity
  have hda : δ*A ≤ 1/100 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hden).2 (by linarith)
  have hdb : δ*B ≤ 1/100 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hden).2 (by linarith)
  refine ⟨δ, hd, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (hAv x) hd.le).trans hda
  · rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (hBv x) hd.le).trans hdb

end SI10Shape

/- From WarpGeometry.lean -/
noncomputable section
namespace SI10Geom

def beta (a : ℝ) (F : ℝ ≃ₜ ℝ) (z : ℝ) : ℝ :=
  -a*(F.symm z)^2/2

theorem inverseQuadratic_derivs (a : ℝ) (F : ℝ ≃ₜ ℝ) (D D' : ℝ → ℝ)
    (hG : ∀ z, HasDerivAt F.symm (D (F.symm z))⁻¹ z)
    (hD : ∀ v, HasDerivAt D (D' v) v)
    (hDne : ∀ v, D v ≠ 0) :
    (∀ v, deriv (beta a F) (F v) = -a*v/D v) ∧
      (∀ v, iteratedDeriv 2 (beta a F) (F v) =
        -a*(D v - v*D' v)/(D v)^3) := by
  let J : ℝ → ℝ := fun v ↦ -a*v/D v
  have hder (z : ℝ) : HasDerivAt (beta a F) (J (F.symm z)) z := by
    have hy := ((hG z).pow 2).const_mul (-a/2)
    convert hy using 1
    · funext x
      simp only [beta, Pi.pow_apply]
      ring
    · simp only [J, Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv]
      ring
  have hFn : deriv (beta a F) = J ∘ (F.symm : ℝ → ℝ) := funext fun z ↦ (hder z).deriv
  refine ⟨?_,?_⟩
  · intro v
    rw [hFn, Function.comp_apply, F.symm_apply_apply]
  · intro v
    have hj (x : ℝ) : HasDerivAt J
        ((-a * D x - (-a*x)*D' x)/(D x)^2) x := by
      simpa only [J, id_eq, mul_one] using
        ((hasDerivAt_id x).const_mul (-a)).fun_div (hD x) (hDne x)
    have hk := ((hj (F.symm (F v))).comp (F v) (hG (F v))).deriv
    simp only [F.symm_apply_apply] at hk
    rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hFn, hk]
    field_simp [hDne v]
    ring

end SI10Geom


open SI10Shape
noncomputable section
namespace SI10Geom

def warp (δ x : ℝ) : ℝ := x + δ*g x
def warpD (δ x : ℝ) : ℝ := 1 + δ*deriv g x
def warpDD (δ x : ℝ) : ℝ := δ*deriv (deriv g) x

theorem hasDerivAt_warp (δ x : ℝ) : HasDerivAt (warp δ) (warpD δ x) x :=
  (hasDerivAt_id x).add (((hasDerivAt_g x).deriv.symm ▸ hasDerivAt_g x).const_mul δ)

theorem hasDerivAt_warpD (δ x : ℝ) : HasDerivAt (warpD δ) (warpDD δ x) x := by
  have hg : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((derivative_smooth g_smooth 1).differentiable (by norm_num)).differentiableAt.hasDerivAt
  exact (hg.const_mul δ).const_add 1

theorem warp_id (δ : ℝ) {x : ℝ} (hx : 1/8 ≤ |x|) : warp δ x = x := by
  simp [warp,g,phi_zero_far hx]

theorem warp_map (δ : ℝ) (hm : StrictMono (warp δ)) {x : ℝ} (hx : |x| ≤ 1/8) :
    |warp δ x| ≤ 1/8 := by
  have ha : warp δ (-(1/8 : ℝ)) = -(1/8 : ℝ) := warp_id δ (by norm_num)
  have hb : warp δ (1/8 : ℝ) = (1/8 : ℝ) := warp_id δ (by norm_num)
  refine abs_le.mpr ⟨?_,?_⟩
  · simpa only [ha] using hm.monotone (abs_le.mp hx).1
  · simpa only [hb] using hm.monotone (abs_le.mp hx).2

theorem warp_smooth (δ : ℝ) (n : ℕ) : ContDiff ℝ n (warp δ) :=
  contDiff_id.add (contDiff_const.mul (g_smooth n))

theorem curv_bands (D E : ℝ) (hD0 : 99/100 ≤ D) (hD1 : D ≤ 101/100)
    (hE : |E| ≤ 1/800) :
    (9/10 : ℝ) ≤ (D-E)/D^3 ∧ (D-E)/D^3 ≤ 11/10 := by
  have hd : 0<D := by linarith
  have hpow : 0 < D^3 := pow_pos hd _
  have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100) hD0 3
  have hhi := pow_le_pow_left₀ hd.le hD1 3
  obtain ⟨hE0,hE1⟩ := abs_le.mp hE
  exact ⟨(le_div_iff₀ hpow).2 (by linarith), (div_le_iff₀ hpow).2 (by linarith)⟩

structure WarpData (a : ℝ) where
  delta : ℝ
  delta_pos : 0 < delta
  F : ℝ ≃ₜ ℝ
  mono : StrictMono F
  F_eq : ∀ x, F x = warp delta x
  diffF : ∀ x, HasDerivAt F (warpD delta x) x
  Dpos : ∀ x, 0 < warpD delta x
  smoothBeta : ∀ n : ℕ, ContDiff ℝ n (beta a F)
  tailBeta : ∀ z, (1/8:ℝ) ≤ |z| → beta a F z = -a*z^2/2
  ddBand : ∀ z, (9/10)*a ≤ -iteratedDeriv 2 (beta a F) z ∧
    -iteratedDeriv 2 (beta a F) z ≤ (11/10)*a
  beta0 : beta a F 0 = 0
  betaD0 : deriv (beta a F) 0 = 0
  betaDD0 : iteratedDeriv 2 (beta a F) 0 = -a

theorem exists_warp (a : ℝ) (ha : 0 < a) : Nonempty (WarpData a) := by
  obtain ⟨δ,hδ,hdb,hddb⟩ := exists_delta
  have Dlo (x : ℝ) : 99/100 ≤ warpD δ x := by
    have := (abs_le.mp (hdb x)).1
    unfold warpD
    linarith
  have Dhi (x : ℝ) : warpD δ x ≤ 101/100 := by
    have := (abs_le.mp (hdb x)).2
    unfold warpD
    linarith
  have Dpos (v : ℝ) : 0 < warpD δ v := by have := Dlo v; linarith
  have Ebd (v : ℝ) : |v*warpDD δ v| ≤ 1/800 := by
    by_cases hv : |v| ≤ 1/8
    · rw [abs_mul]
      calc
        |v| * |warpDD δ v| ≤ (1/8)* (1/100) :=
          mul_le_mul hv (hddb v) (abs_nonneg _) (by norm_num)
        _ = 1/800 := by norm_num
    · have hz := outside_support
          (deriv_support_bound (deriv_support_bound g_tsupport)) (lt_of_not_ge hv)
      norm_num [warpDD,hz]
  obtain ⟨F,hFeq,hGsm,hGder⟩ :=
    SI10AnalyticBase.smoothInverseIdOutside (1/8) (warp δ) (warpD δ)
      (warp_smooth δ) (hasDerivAt_warp δ) Dpos (fun x hx ↦ warp_id δ hx)
  have hFm : StrictMono F := by
    rw [show (F : ℝ → ℝ) = warp δ from hFeq]
    exact strictMono_of_deriv_pos fun x ↦ by rw [(hasDerivAt_warp δ x).deriv]; exact Dpos x
  have hFD (x : ℝ) : HasDerivAt F (warpD δ x) x := by
    rw [show (F : ℝ → ℝ) = warp δ from hFeq]
    exact hasDerivAt_warp δ x
  obtain ⟨hDer,hDDer⟩ := inverseQuadratic_derivs a F (warpD δ) (warpDD δ) hGder
    (hasDerivAt_warpD δ) (fun x ↦ (Dpos x).ne')
  have hF0 : F 0 = 0 := by rw [hFeq]; simp [warp,g]
  have hD0 : warpD δ 0 = 1 := by rw [warpD,(hasDerivAt_g 0).deriv]; simp
  have hG0 : F.symm 0 = 0 := by rw [← hF0, F.symm_apply_apply, hF0]
  refine ⟨⟨δ,hδ,F,hFm,congrFun hFeq,hFD,Dpos,?_,?_,?_,?_,?_,?_⟩⟩
  · intro n
    change ContDiff ℝ n (fun x ↦ -a*(F.symm x)^2/2)
    exact (contDiff_const.mul ((hGsm n).pow 2)).div_const 2
  · intro z hz
    have hFz : F z = z := (congrFun hFeq z).trans (warp_id δ hz)
    have hGz : F.symm z = z := by rw (occs := .pos [1]) [← hFz]; exact F.symm_apply_apply z
    simp [beta,hGz]
  · intro z
    let v := F.symm z
    have hv : F v = z := F.apply_symm_apply z
    obtain ⟨h0,h1⟩ := curv_bands (warpD δ v) (v*warpDD δ v) (Dlo v) (Dhi v) (Ebd v)
    rw [← hv,hDDer]
    constructor
    · have h := mul_le_mul_of_nonneg_right h0 ha.le
      convert h using 1; ring
    · have h := mul_le_mul_of_nonneg_right h1 ha.le
      convert h using 1; ring
  · simp [beta,hG0]
  · have h := hDer 0
    simpa [hF0] using h
  · have h := hDDer 0
    simpa [hF0,hD0] using h

end SI10Geom

/- From IntegralDiffGuard.lean -/
open Filter Set MeasureTheory
open SI10AnalyticBase SI10Shape SI10Geom
noncomputable section
namespace SI10Diff

def core (wb B : ℝ → ℝ) (X : ℝ) : ℂ :=
  (X : ℂ) * ∫ z : ℝ, (wb (z + 1 / 2) : ℂ) * Complex.exp (Complex.I * ((X * B z) : ℂ))

def beta0 (a z : ℝ) : ℝ := -a*z^2/2

def flatScale (q x : ℝ) : ℂ := (SI10Proto.flat (x/q+1/2) : ℂ)

theorem flatScale_eq (a : ℝ) (W : WarpData a) {q : ℝ} (hq : 1 ≤ q) (x : ℝ) :
    flatScale q (W.F x) = flatScale q x := by
  by_cases hx : |x| ≤ 1/8
  · have hxF : |W.F x| ≤ 1/8 := by
      rw [W.F_eq]
      exact warp_map W.delta (fun y z hy ↦ by rw [← W.F_eq, ← W.F_eq]; exact W.mono hy) hx
    have hp (v : ℝ) (hv : |v| ≤ 1/8) : v/q+1/2 ∈ Icc (1/4:ℝ) (3/4) := by
      have hq0 : 0<q := by linarith
      obtain ⟨hv0,hv1⟩ := abs_le.mp hv
      have h1 : -(1/8 : ℝ) ≤ v/q := (le_div_iff₀ hq0).2 (by linarith)
      have h2 : v/q ≤ (1/8 : ℝ) := (div_le_iff₀ hq0).2 (by linarith)
      exact ⟨by linarith, by linarith⟩
    simp only [flatScale, SI10Proto.flat_plateau (hp x hx), SI10Proto.flat_plateau (hp _ hxF)]
  · simp [W.F_eq, warp_id W.delta (le_of_not_ge hx)]

theorem flatScale_eq_one {q x : ℝ} (hq : 1 ≤ q) (hx : |x| ≤ 1/8) :
    flatScale q x = 1 := by
  have hq0 : 0<q := by linarith
  obtain ⟨hx0,hx1⟩ := abs_le.mp hx
  have h1 : -(1/8 : ℝ) ≤ x/q := (le_div_iff₀ hq0).2 (by linarith)
  have h2 : x/q ≤ (1/8 : ℝ) := (div_le_iff₀ hq0).2 (by linarith)
  simp only [flatScale, SI10Proto.flat_plateau (show x/q+1/2 ∈ Icc (1/4:ℝ) (3/4) from
    ⟨by linarith, by linarith⟩), Complex.ofReal_one]

theorem flatScale_compact {q : ℝ} (hq : 0 < q) : HasCompactSupport (flatScale q) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport (flatScale q))
    (s := Icc (-q/2) (q/2))
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hxw : x/q+1/2 ∈ Ioo (0:ℝ) 1 := by
    by_contra hh
    exact hx (by rw [flatScale, SI10Proto.flat_window.support _ hh,Complex.ofReal_zero])
  obtain ⟨h0,h1⟩ := hxw
  have hh0 : -(1/2:ℝ) < x/q := by linarith
  have hh1 : x/q < (1/2:ℝ) := by linarith
  exact ⟨by linarith [(lt_div_iff₀ hq).1 hh0], by linarith [(div_lt_iff₀ hq).1 hh1]⟩

theorem central_scaled (B : ℝ → ℝ) {q U : ℝ} (hq : 0 < q) :
    core SI10Proto.flat (I10Scale.sBeta B q) (q^2*U) =
      ((q*U : ℝ) : ℂ) * ∫ x : ℝ, flatScale q x *
        Complex.exp (Complex.I * ((U*B x : ℝ) : ℂ)) := by
  let f : ℝ → ℂ := fun x ↦ flatScale q x * Complex.exp (Complex.I * ((U*B x : ℝ) : ℂ))
  have heq : (fun z : ℝ ↦ (SI10Proto.flat (z + 1/2) : ℂ) *
      Complex.exp (Complex.I * (((q^2*U : ℝ) : ℂ) * (I10Scale.sBeta B q z : ℂ)))) =
      fun z ↦ f (q*z) := by
    funext z
    have hx : q*z/q = z := by field_simp
    have hp : q^2*U * I10Scale.sBeta B q z = U*B (q*z) := by
      unfold I10Scale.sBeta
      field_simp
    simp only [f, flatScale,hx, ← Complex.ofReal_mul,hp]
  rw [core,heq, Measure.integral_comp_mul_left f q, abs_of_pos (inv_pos.2 hq),
    Complex.real_smul]
  change ((q^2*U:ℝ):ℂ) * ((↑(q⁻¹):ℂ) * ∫ x : ℝ, f x) =
    ((q*U:ℝ):ℂ) * ∫ x : ℝ, f x
  push_cast
  have hqc : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  field_simp

set_option maxHeartbeats 400000 in
theorem central_warp_difference (a : ℝ) (W : WarpData a) {q U : ℝ}
    (hq : 1 ≤ q) (hU : 0 < U) (ha : 0 < a) :
    core SI10Proto.flat (I10Scale.sBeta (beta a W.F) q) (q^2*U) -
      core SI10Proto.flat (I10Scale.sBeta (beta0 a) q) (q^2*U) =
      (((W.delta*q : ℝ) : ℂ) * (Complex.I * ((a*U : ℝ) : ℂ))⁻¹) *
        ((U : ℂ) * ∫ x : ℝ, (H x : ℂ) * chirp (a*U) x) := by
  have hq0 : 0<q := by linarith
  let c := a*U
  let D := warpD W.delta
  let G : ℝ → ℂ := fun z ↦ flatScale q z * Complex.exp (Complex.I * ((U*beta a W.F z : ℝ) : ℂ))
  let V : ℝ → ℂ := fun x ↦ flatScale q x * chirp c x
  let Dv : ℝ → ℂ := fun x ↦ (D x : ℂ) * V x
  have base_eq : (fun x : ℝ ↦ flatScale q x * Complex.exp
      (Complex.I * ((U*beta0 a x : ℝ) : ℂ))) = V := by
    funext x
    have hh : U*beta0 a x = -(c*x^2/2) := by dsimp [c,beta0]; ring
    simp only [hh,V,chirp]
  have warp_eq : (fun x : ℝ ↦ (D x : ℂ) * G (W.F x)) = Dv := by
    funext x
    have hh : U*beta a W.F (W.F x) = -(c*x^2/2) := by
      simp only [beta, Homeomorph.symm_apply_apply]
      dsimp [c]
      ring
    simp only [Dv,V,G,hh,chirp, flatScale_eq a W hq x]
  have wchg : (∫ x : ℝ, G x) = ∫ x : ℝ, Dv x := by
    rw [changeWholeComplex W.F D W.diffF (fun x ↦ (W.Dpos x).le) G, warp_eq]
  have hflat : Continuous (flatScale q) :=
    Complex.continuous_ofReal.comp ((SI10Proto.flat_window.smooth 0).continuous.comp
      ((continuous_id.div_const q).add continuous_const))
  have hC : Continuous (chirp c) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_chirp c x).continuousAt
  have hV : Continuous V := hflat.mul hC
  have hcV : HasCompactSupport V := (flatScale_compact hq0).mul_right
  have hDv : Continuous Dv :=
    (Complex.continuous_ofReal.comp (continuous_const.add
      (continuous_const.mul (derivative_smooth g_smooth 0).continuous))).mul hV
  have hcDv : HasCompactSupport Dv := hcV.mul_left
  have integrand : (fun x : ℝ ↦ Dv x - V x) =
      fun x : ℝ ↦ (W.delta : ℂ) * ((x:ℂ)^2 * (b x : ℂ) * chirp c x) := by
    funext x
    have hD : D x = 1+W.delta*(x^2*b x) := by
      simp only [D,warpD,(hasDerivAt_g x).deriv]
    by_cases hx : |x| ≤ 1/8
    · simp only [Dv,V,hD,flatScale_eq_one hq hx, one_mul]
      push_cast
      ring
    · have hb0 := outside_support b_tsupport (lt_of_not_ge hx)
      simp [Dv,hD,hb0]
  have hb' : ContDiff ℝ 1 (fun x : ℝ ↦ (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (b_smooth 1)
  have hbc : HasCompactSupport (fun x : ℝ ↦ (b x : ℂ)) := by
    exact (compact_of_tsupport b_tsupport).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hcast (x : ℝ) : deriv (fun y : ℝ ↦ (b y : ℂ)) x = ((deriv b x : ℝ) : ℂ) := by
    have hh : HasDerivAt b (deriv b x) x :=
      ((b_smooth 1).differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact hh.ofReal_comp.deriv
  have hm := quadraticMoment c (mul_ne_zero ha.ne' hU.ne') _ hb' hbc
  simp only [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hm
  change (∫ x : ℝ, (x : ℂ)^2 * (b x : ℂ) * chirp c x) =
    (Complex.I * (c : ℂ))⁻¹ * ∫ x : ℝ, (H x : ℂ) * chirp c x at hm
  rw [central_scaled _ hq0, central_scaled _ hq0, base_eq]
  change ((q*U:ℝ):ℂ) * (∫ x : ℝ,G x) - ((q*U:ℝ):ℂ) * (∫ x : ℝ,V x) = _
  rw [wchg, ← mul_sub, ← integral_sub (hDv.integrable_of_hasCompactSupport hcDv)
    (hV.integrable_of_hasCompactSupport hcV), integrand, integral_const_mul,hm]
  let J : ℂ := ∫ x : ℝ, (H x : ℂ)*chirp c x
  let K : ℂ := (Complex.I * (c:ℂ))⁻¹
  change ((q*U:ℝ):ℂ) * ((W.delta:ℂ)*(K*J)) =
    ((W.delta*q:ℝ):ℂ)*K * ((U:ℂ)*J)
  simp only [Complex.ofReal_mul]
  ring

set_option maxHeartbeats 400000 in
theorem central_unwarped (a : ℝ) (w : ℝ → ℝ) (U : ℝ) :
    core w (beta0 a) U = (U : ℂ) * ∫ x : ℝ, (w (x+1/2) : ℂ)*chirp (a*U) x := by
  unfold core
  apply congrArg (fun z : ℂ ↦ (U : ℂ)*z)
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    have hx : U*beta0 a x = -((a*U)*x^2/2) := by unfold beta0; ring
    simp only [chirp,← Complex.ofReal_mul,hx]

end SI10Diff

/- From LegalWindows.lean -/
open Set SI10Shape
noncomputable section
namespace SI10Window

def bowl (x : ℝ) : ℝ := 1-(x-1/2)^2
def base (x : ℝ) : ℝ := bowl x * SI10Proto.flat x
def shiftH (x : ℝ) : ℝ := H (x-1/2)
def aux (t x : ℝ) : ℝ := base x + t*shiftH x
def pert (t x : ℝ) : ℝ := aux t x/(1+3*t)

theorem bowl_smooth (n : ℕ) : ContDiff ℝ n bowl := by unfold bowl; fun_prop
theorem base_smooth (n : ℕ) : ContDiff ℝ n base :=
  (bowl_smooth n).mul (SI10Proto.flat_window.smooth n)
theorem shiftH_smooth (n : ℕ) : ContDiff ℝ n shiftH :=
  (H_smooth n).comp (contDiff_id.sub contDiff_const)
theorem aux_smooth (t : ℝ) (n : ℕ) : ContDiff ℝ n (aux t) :=
  (base_smooth n).add (contDiff_const.mul (shiftH_smooth n))
theorem pert_smooth (t : ℝ) (n : ℕ) : ContDiff ℝ n (pert t) :=
  (aux_smooth t n).div_const _

theorem flat_symm (x : ℝ) : SI10Proto.flat (1-x) = SI10Proto.flat x := by
  unfold SI10Proto.flat
  rw [show 1-(1-x) = x by ring, mul_comm]

theorem bowl_symm (x : ℝ) : bowl (1-x) = bowl x := by unfold bowl; ring
theorem base_symm (x : ℝ) : base (1-x) = base x := by simp [base,bowl_symm,flat_symm]
theorem shiftH_symm (x : ℝ) : shiftH (1-x) = shiftH x := by
  unfold shiftH
  rw [show 1-x-1/2 = -(x-1/2) by ring, H_even]
theorem pert_symm (t x : ℝ) : pert t (1-x) = pert t x := by
  simp [pert,aux,base_symm,shiftH_symm]

theorem reflected_rise {f : ℝ → ℝ} (hs : ∀ x, f (1-x) = f x)
    (hf : AntitoneOn f (Icc (1/2:ℝ) 1)) : MonotoneOn f (Icc 0 (1/2)) := by
  intro x hx y hy hxy
  rw [← hs x, ← hs y]
  exact hf ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

theorem bowl_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < bowl x := by
  have h : |x-1/2| ≤ (1/2:ℝ) := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hp
  unfold bowl
  linarith

theorem base_positive {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < base x :=
  mul_pos (bowl_pos ⟨hx.1.le,hx.2.le⟩) (SI10Proto.flat_window.pos x hx)

theorem base_off {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : base x = 0 := by
  simp [base,SI10Proto.flat_window.support x hx]

theorem base_fall : AntitoneOn base (Icc (1/2:ℝ) 1) := by
  intro x hx y hy hxy
  have hf1 : 0 ≤ SI10Proto.flat y :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hp := pow_le_pow_left₀ (by linarith [hx.1] : 0 ≤ x-1/2)
    (show x-1/2 ≤ y-1/2 by linarith) 2
  have hb : bowl y ≤ bowl x := by unfold bowl; linarith
  exact mul_le_mul hb (SI10Proto.flat_window.fall hx hy hxy) hf1
    (bowl_pos ⟨by linarith [hx.1],hx.2⟩).le

theorem base_window : SI10Proto.Window base := by
  refine ⟨base_smooth, ?_, fun _ ↦ base_positive, fun _ ↦ base_off,
    reflected_rise base_symm base_fall,base_fall⟩
  rw [base,SI10Proto.flat_window.peak]
  norm_num [bowl]

theorem H_deriv_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, 0 ≤ x → deriv H x ≤ L*x := by
  have hd (n : ℕ) := derivative_smooth H_smooth n
  obtain ⟨L,hL,hLv⟩ := compact_abs_bound (derivative_smooth hd 0).continuous
    (compact_of_tsupport (deriv_support_bound (deriv_support_bound H_tsupport)))
  have h0 : deriv H 0 = 0 := by
    have h := deriv_even_odd H_even 0
    rw [neg_zero] at h
    linarith
  refine ⟨L,hL,fun x hx ↦ ?_⟩
  have h := image_sub_le_mul_sub_of_deriv_le
    ((hd 1).differentiable (by norm_num)) (fun y ↦ (le_abs_self _).trans (hLv y)) hx
  simpa [h0] using h

theorem base_eq_bowl {x : ℝ} (hx : x ∈ Icc (1/4:ℝ) (3/4)) :
    base x = bowl x := by simp [base,SI10Proto.flat_plateau hx]

theorem aux_fall (t L : ℝ) (ht : 0 ≤ t) (hLt : t*L ≤ 1)
    (hL : ∀ x : ℝ, 0 ≤ x → deriv H x ≤ L*x) :
    AntitoneOn (aux t) (Icc (1/2:ℝ) 1) := by
  let mid : ℝ → ℝ := fun x ↦ bowl x+t*shiftH x
  have hmd (x : ℝ) : HasDerivAt mid (-2*(x-1/2)+t*deriv H (x-1/2)) x := by
    have hshift := (hasDerivAt_id x).sub_const (1/2:ℝ)
    have h1 := ((hshift.pow 2).const_sub 1)
    have h2 := ((((H_smooth 1).differentiable (by norm_num)).differentiableAt.hasDerivAt :
      HasDerivAt H (deriv H (x-1/2)) (x-1/2)).comp x hshift).const_mul t
    convert h1.add h2 using 1
    · rfl
    · simp
  have hm : AntitoneOn mid (Icc (1/2:ℝ) (3/4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.2 fun x ↦ (hmd x).continuousAt).continuousOn
    · exact fun x _ ↦ (hmd x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (1/2:ℝ) (3/4) := interior_subset hx
      have hxp : 0 ≤ x-1/2 := by linarith [hx'.1]
      rw [(hmd x).deriv]
      have h1 := mul_le_mul_of_nonneg_left (hL _ hxp) ht
      have h2 := mul_le_mul_of_nonneg_right hLt hxp
      nlinarith only [h1,h2,hxp]
  have heqM (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/4)) : aux t x = mid x := by
    simp only [aux, mid, base_eq_bowl (show x ∈ Icc (1/4:ℝ) (3/4) from
      ⟨by linarith [hx.1],hx.2⟩)]
  have heqR (x : ℝ) (hx : x ∈ Icc (3/4:ℝ) 1) : aux t x = base x := by
    have h : 1/8 < |x-1/2| := (show (1/8:ℝ) < x-1/2 by linarith [hx.1]).trans_le (le_abs_self _)
    rw [aux,show shiftH x = 0 from outside_support H_tsupport h,mul_zero,add_zero]
  have hM : AntitoneOn (aux t) (Icc (1/2:ℝ) (3/4)) := by
    intro x hx y hy hxy
    rw [heqM x hx,heqM y hy]
    exact hm hx hy hxy
  have hR : AntitoneOn (aux t) (Icc (3/4:ℝ) 1) := by
    intro x hx y hy hxy
    rw [heqR x hx,heqR y hy]
    exact base_fall ⟨by linarith [hx.1],hx.2⟩ ⟨by linarith [hy.1],hy.2⟩ hxy
  intro x hx y hy hxy
  by_cases hyM : y ≤ 3/4
  · exact hM ⟨hx.1,hxy.trans hyM⟩ ⟨hy.1,hyM⟩ hxy
  by_cases hxR : 3/4 ≤ x
  · exact hR ⟨hxR,hx.2⟩ ⟨lt_of_not_ge hyM |>.le,hy.2⟩ hxy
  have hxm := hM ⟨hx.1,(lt_of_not_ge hxR).le⟩ (by constructor <;> norm_num)
    (lt_of_not_ge hxR).le
  have hym := hR (by constructor <;> norm_num) ⟨(lt_of_not_ge hyM).le,hy.2⟩
    (lt_of_not_ge hyM).le
  exact hym.trans hxm

theorem exists_perturbed : ∃ t : ℝ, 0 < t ∧ SI10Proto.Window (pert t) := by
  obtain ⟨A,hA,hAA⟩ := compact_abs_bound (H_smooth 0).continuous (compact_of_tsupport H_tsupport)
  obtain ⟨L,hL,hLL⟩ := H_deriv_bound
  let t : ℝ := 1/(4*(1+A+L))
  have ht : 0 < t := by dsimp [t]; positivity
  have hden : 0 < 4*(1+A+L) := by positivity
  have htA : t*A ≤ 1/4 := by dsimp [t]; rw [div_mul_eq_mul_div, one_mul]
                                             ; exact (div_le_iff₀ hden).2 (by linarith)
  have htL : t*L ≤ 1 := by dsimp [t]; rw [div_mul_eq_mul_div, one_mul]
                                           ; exact (div_le_iff₀ hden).2 (by linarith)
  have hnorm : 0 < 1+3*t := by linarith
  have hfall : AntitoneOn (pert t) (Icc (1/2:ℝ) 1) := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right (aux_fall t L ht.le htL hLL hx hy hxy) hnorm.le
  refine ⟨t,ht,pert_smooth t,?_,?_,?_, reflected_rise (pert_symm t) hfall,hfall⟩
  · rw [pert,aux,base_window.peak]
    have h : shiftH (1/2) = 3 := by simp [shiftH,H_zero]
    rw [h]
    convert div_self hnorm.ne' using 2
    ring
  · intro x hx
    refine div_pos ?_ hnorm
    by_cases hs : |x-1/2| ≤ 1/8
    · obtain ⟨hs0,hs1⟩ := abs_le.mp hs
      have hI : x ∈ Icc (1/4:ℝ) (3/4) := ⟨by linarith,by linarith⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs] at hsq
      have hH : -A ≤ shiftH x := (abs_le.mp (hAA _)).1
      have hmul := mul_le_mul_of_nonneg_left hH ht.le
      rw [aux,base_eq_bowl hI,bowl]
      nlinarith only [hsq,hmul,htA]
    · rw [aux,show shiftH x = 0 from outside_support H_tsupport (lt_of_not_ge hs)]
      simpa using base_positive hx
  · intro x hx
    have h : (1/8:ℝ) < |x-1/2| := by
      by_contra hn
      obtain ⟨hl,hr⟩ := abs_le.mp (le_of_not_gt hn)
      exact hx ⟨by linarith,by linarith⟩
    rw [pert,aux,base_off hx,show shiftH x = 0 from outside_support H_tsupport h,
      mul_zero,add_zero,zero_div]

theorem decomposition (t x : ℝ) (ht : 0 < t) :
    (1+3*t) * pert t (x+1/2) - base (x+1/2) = t*H x := by
  have hnorm : 1+3*t ≠ 0 := by linarith
  unfold pert aux shiftH
  rw [show x+1/2-1/2=x by ring]
  field_simp
  ring

end SI10Window

/- From LowerGuard.lean -/
open Set MeasureTheory
open SI10AnalyticBase SI10Shape SI10Window
noncomputable section
namespace SI10Lower

def a : ℝ := (3*Real.pi)⁻¹
def LH (U : ℝ) : ℂ := (U : ℂ) * ∫ x : ℝ, (H x : ℂ) * chirp (a*U) x

def E (U : ℝ) : ℂ :=
  (I10Scale.leadingMass U : ℂ) * Complex.exp (Complex.I * (-(Real.pi/4) : ℝ))

theorem a_pos : 0 < a := by unfold a; positivity

theorem norm_E {U : ℝ} : ‖E U‖ = I10Scale.leadingMass U := by
  rw [E,norm_mul,Complex.norm_real, Real.norm_of_nonneg (by unfold I10Scale.leadingMass; positivity),
    Complex.norm_exp]
  simp

theorem shifted_window_compact {w : ℝ → ℝ} (hw : SI10Proto.Window w) :
    HasCompactSupport fun x : ℝ ↦ (w (x+1/2) : ℂ) := by
  refine isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport (fun x : ℝ ↦ (w (x+1/2) : ℂ))) (s := Icc (-1/2) (1/2)) ?_
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hs : x+1/2 ∈ Ioo (0:ℝ) 1 := by
    by_contra hh
    exact hx (by change (w (x+1/2):ℂ) = 0; rw [hw.support _ hh, Complex.ofReal_zero])
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem window_integrable {w : ℝ → ℝ} (hw : SI10Proto.Window w) (U : ℝ) :
    Integrable fun x : ℝ ↦ (w (x+1/2) : ℂ)*chirp (a*U) x :=
  ((Complex.continuous_ofReal.comp ((hw.smooth 0).continuous.comp
    (continuous_id.add continuous_const))).mul
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_chirp _ x).continuousAt)
    ).integrable_of_hasCompactSupport (shifted_window_compact hw).mul_right

theorem LH_identity (t U : ℝ) (ht : 0 < t) (hw : SI10Proto.Window (pert t)) :
    (t : ℂ) * LH U =
      ((1+3*t : ℝ) : ℂ) * I10Scale.centralIntegral (pert t) (I10Scale.quad a) U -
        I10Scale.centralIntegral base (I10Scale.quad a) U := by
  change _ = ((1+3*t:ℝ):ℂ) * SI10Diff.core (pert t) (SI10Diff.beta0 a) U -
    SI10Diff.core base (SI10Diff.beta0 a) U
  rw [SI10Diff.central_unwarped,SI10Diff.central_unwarped,LH]
  let f : ℝ → ℂ := fun x ↦ (pert t (x+1/2) : ℂ)*chirp (a*U) x
  let g : ℝ → ℂ := fun x ↦ (base (x+1/2) : ℂ)*chirp (a*U) x
  let K : ℂ := ((1+3*t : ℝ) : ℂ)
  change (t : ℂ) * ((U:ℂ) * _) = K * ((U:ℂ) * (∫ x:ℝ, f x)) - (U:ℂ) * (∫ x:ℝ,g x)
  have hf : Integrable f := window_integrable hw U
  have hg : Integrable g := window_integrable base_window U
  have hh : (fun x : ℝ ↦ K*f x - g x) =
      fun x : ℝ ↦ (t:ℂ)*((H x:ℂ)*chirp (a*U) x) := by
    funext x
    have he : K * (pert t (x+1/2) : ℂ) - (base (x+1/2) : ℂ) =
        (t:ℂ)*(H x:ℂ) := by
      have h := congrArg Complex.ofReal (decomposition t x ht)
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, K] using h
    dsimp only [f,g]
    rw [← mul_assoc, ← sub_mul, he, mul_assoc]
  have hi := integral_sub (hf.const_mul K) hg
  change (∫ x : ℝ, K*f x-g x) = (∫ x : ℝ, K*f x) - (∫ x : ℝ, g x) at hi
  rw [hh, integral_const_mul, integral_const_mul] at hi
  rw [show K * ((U:ℂ) * (∫ x:ℝ, f x)) = (U:ℂ)*(K*∫ x:ℝ, f x) by ring,
    ← mul_sub, ← hi]
  ring

theorem LH_lower_of_errors {t U C0 C1 : ℝ} (ht : 0 < t) (hU : 0 < U)
    (hw : SI10Proto.Window (pert t))
    (he0 : ‖I10Scale.centralIntegral base (I10Scale.quad a) U-E U‖ ≤
      2*C0*I10Scale.leadingMass U/U)
    (he1 : ‖I10Scale.centralIntegral (pert t) (I10Scale.quad a) U-E U‖ ≤
      2*C1*I10Scale.leadingMass U/U)
    (hbig : 4*((1+3*t)*C1+C0) ≤ 3*t*U) :
    (3/2)*I10Scale.leadingMass U ≤ ‖LH U‖ := by
  let M := I10Scale.leadingMass U
  let J0 := I10Scale.centralIntegral base (I10Scale.quad a) U
  let J1 := I10Scale.centralIntegral (pert t) (I10Scale.quad a) U
  let K : ℝ := 1+3*t
  have hnK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M,I10Scale.leadingMass]; positivity
  have heq : ((3*t:ℝ):ℂ)*E U = (t:ℂ)*LH U - ((K:ℂ)*(J1-E U) - (J0-E U)) := by
    rw [LH_identity t U ht hw]
    change _ = (K:ℂ)*J1-J0-((K:ℂ)*(J1-E U)-(J0-E U))
    push_cast [K]
    ring
  have hErr : ‖(K:ℂ)*(J1-E U) - (J0-E U)‖ ≤
      ((K*C1+C0) * 2 * M)/U := calc
    _ ≤ ‖(K:ℂ)*(J1-E U)‖ + ‖J0-E U‖ := norm_sub_le _ _
    _ = K*‖J1-E U‖ + ‖J0-E U‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hnK]
    _ ≤ K*(2*C1*M/U) + (2*C0*M/U) := add_le_add (mul_le_mul_of_nonneg_left he1 hnK) he0
    _ = _ := by ring
  have hErr2 : ((K*C1+C0)*2*M)/U ≤ (3/2)*t*M := by
    apply (div_le_iff₀ hU).2
    have hmul := mul_le_mul_of_nonneg_right hbig hM
    dsimp [K]
    nlinarith only [hmul]
  have ht3 : 0 ≤ 3*t := by positivity
  have htExample : 3*t*M ≤ t*‖LH U‖ + (3/2)*t*M := calc
    _ = ‖((3*t:ℝ):ℂ)*E U‖ := by rw [norm_mul, norm_E, Complex.norm_real, Real.norm_of_nonneg ht3]
    _ ≤ ‖(t:ℂ)*LH U‖ + ‖(K:ℂ)*(J1-E U)-(J0-E U)‖ := by rw [heq]; exact norm_sub_le _ _
    _ ≤ _ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]; exact add_le_add_right (hErr.trans hErr2) _
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [htExample]

theorem leading_scaled {q U : ℝ} (hq : 0 ≤ q) :
    I10Scale.leadingMass (q^2*U) = q*I10Scale.leadingMass U := by
  unfold I10Scale.leadingMass
  rw [show 2*Real.pi*(q^2*U)/(3*Real.pi)⁻¹ = q^2*(2*Real.pi*U/(3*Real.pi)⁻¹) by ring,
    Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq]

theorem gap_from_LH (W : SI10Geom.WarpData a) {q U : ℝ} (hq : 1 ≤ q) (hU : 0 < U)
    (hLH : (3/2)*I10Scale.leadingMass U ≤ ‖LH U‖) :
    (3*W.delta/(2*a))*q^2*I10Scale.leadingMass (q^2*U)/(q^2*U) ≤
      ‖I10Scale.centralIntegral SI10Proto.flat (I10Scale.sBeta (SI10Geom.beta a W.F) q) (q^2*U) -
        I10Scale.centralIntegral SI10Proto.flat (I10Scale.quad a) (q^2*U)‖ := by
  have hq0 : 0<q := by linarith
  change _ ≤ ‖SI10Diff.core SI10Proto.flat (I10Scale.sBeta (SI10Geom.beta a W.F) q) (q^2*U) -
    SI10Diff.core SI10Proto.flat (SI10Diff.beta0 a) (q^2*U)‖
  have heq : I10Scale.sBeta (SI10Diff.beta0 a) q = SI10Diff.beta0 a :=
    I10Scale.sBeta_quad a hq0.ne'
  rw [← heq,SI10Diff.central_warp_difference a W hq hU a_pos]
  change _ ≤ ‖(((W.delta*q:ℝ):ℂ)*(Complex.I*((a*U:ℝ):ℂ))⁻¹) * LH U‖
  have h1 : 0 ≤ W.delta*q := mul_nonneg W.delta_pos.le hq0.le
  have h2 : 0 < a*U := mul_pos a_pos hU
  rw [norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real (a*U), Real.norm_of_nonneg h2.le, Complex.norm_real (W.delta*q),
    Real.norm_of_nonneg h1, leading_scaled hq0.le]
  calc
    _ = (W.delta*q*(a*U)⁻¹)*((3/2)*I10Scale.leadingMass U) := by
      field_simp [hq0.ne',hU.ne',a_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hLH (by positivity)

end SI10Lower

/- From Completion.lean -/
open SI10Proto SI10Geom SI10Lower
noncomputable section
namespace SI10Completion

theorem claim_implies_large_LH (h : I10Scale.Claim) :
    ∃ L : ℝ, ∀ m : ℕ, 2 ≤ m → L ≤ 2*(m : ℝ) →
      (3/2)*I10Scale.leadingMass (2*(m : ℝ)) ≤ ‖LH (2*(m : ℝ))‖ := by
  obtain ⟨t,ht,htw⟩ := SI10Window.exists_perturbed
  let w0 := SI10Window.base
  let w1 := SI10Window.pert t
  have hw0 := SI10Window.base_window
  obtain ⟨C0,X0,hC0,_,h0⟩ :=
    I10Scale.quad_center_estimate_of_claim h w0 hw0.smooth hw0.peak hw0.pos hw0.support hw0.rise hw0.fall
  obtain ⟨C1,X1,hC1,_,h1⟩ :=
    I10Scale.quad_center_estimate_of_claim h w1 htw.smooth htw.peak htw.pos htw.support htw.rise htw.fall
  let K : ℝ := 4*((1+3*t)*C1+C0)/(3*t)
  refine ⟨max (max X0 X1) K, ?_⟩
  intro m hm hL
  let U : ℝ := 2*(m:ℝ)
  have hX0 : X0 ≤ U := (le_max_left X0 X1).trans ((le_max_left _ K).trans hL)
  have hX1 : X1 ≤ U := (le_max_right X0 X1).trans ((le_max_left _ K).trans hL)
  have hK : K ≤ U := (le_max_right _ _).trans hL
  have hmR : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hU : 0 < U := by dsimp [U]; linarith
  have ht3 : 0 < 3*t := by linarith
  have hbig : 4*((1+3*t)*C1+C0) ≤ 3*t*U := by
    have hh := (div_le_iff₀ ht3).1 hK
    linarith
  exact LH_lower_of_errors ht hU htw (h0 m hm hX0) (h1 m hm hX1) hbig

theorem refute : ¬I10Scale.Claim := by
  obtain ⟨W⟩ := exists_warp a a_pos
  exact I10Scale.not_claim_of_grid_separation flat (beta a W.F)
    flat_window.smooth flat_window.peak flat_window.pos flat_window.support flat_window.rise flat_window.fall
    W.smoothBeta W.beta0 W.betaD0 W.betaDD0 W.ddBand W.tailBeta (by
      intro h
      obtain ⟨L,hL⟩ := claim_implies_large_LH h
      refine ⟨3*W.delta/(2*a), 1,L,by have := W.delta_pos; have := a_pos; positivity,?_⟩
      intro q m hq _ hm hLm X _
      let U : ℝ := 2*(m:ℝ)
      have hq' : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
      have hmp : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
      have hU : 0 < U := by dsimp [U]; linarith
      have heq : X = (q:ℝ)^2*U := by dsimp [X,U]; push_cast; ring
      rw [heq]
      exact gap_from_LH W hq' hU (hL m hm hLm))

end SI10Completion

/- From OfficialEntry.lean -/
theorem Conjectures.Cuts.Refutee4defe5c0fee3ca5d9893e98 : ¬ (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ P : ℝ, 1 < P →
∀ (w : ℝ → ℝ) (D : ℕ → ℝ), (∀ order : ℕ, ContDiff ℝ order w) → w (1/2) = 1 →
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
 MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
 (∀ j, 0 < D j) →
∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
∀ (X u T : ℝ) (K : ℕ) (B : ℝ → ℝ), X₀ ≤ X → 4*X ≤ (K:ℝ) → (K:ℝ) ≤ X^P →
 X^((1/2:ℝ)+ε) ≤ T → T ≤ X →
let J := Set.Icc u (u+T)
let W : ℝ → ℝ := fun y => w ((y-u)/T)
let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
(∀ order : ℕ, ContDiff ℝ order B) → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
(∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((2:ℤ)-(j:ℤ))) →
X ≤ Y u → Y (u+T) ≤ 2*X →
∀ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y u) (Y (u+T)), τ x ∈ J ∧ Y (τ x) = x) →
let Θ : ℕ → ℝ := fun k => B (τ k) + τ k*Real.log k
let A : ℝ := ∫ u : ℝ, W u
let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
let inW : ℕ → Prop := fun k => Y u ≤ (k:ℝ) ∧ (k:ℝ) ≤ Y (u+T)
letI : DecidablePred inW := Classical.decPred _
let M : ℕ → ℝ := fun k => if inW k then W (τ k)*Real.sqrt (2*Real.pi/|iteratedDeriv 2 B (τ k)|) else 0
let core := (Finset.Icc 1 K).filter (fun k : ℕ => inW k ∧ 1/4 ≤ W (τ k))
(∀ k ∈ core, ‖I k-(M k:ℂ)*e (Θ k-Real.pi/4)‖ ≤ C*M k*(X/T^2+1/X)) ∧
(∑ k ∈ (Finset.Icc 1 K).filter (fun k => k ∉ core), |‖I k‖-M k|/(Real.sqrt k*A)) ≤ C*(X/T^2+1/X)) := SI10Completion.refute
