import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfDiag
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfExact
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomKernel
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomGrid

/-! Removing the horizontal displacements. The grid bound is applied after
summing over a residue system and before taking absolute values of the integral. -/
noncomputable section
open Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

private theorem bumped_shift {M C z : ℝ} (hM : 32 ≤ M) (hC : 0 < C) (hz : 1 ≤ z)
    (a x : ℝ) (ha : |a| ≤ 64 * z / C) :
    |f M (x+a) - f M x| ≤ 68 * z / (1 + C / M) := by
  have h : 16 ≤ M := by linarith
  have hp : 0 < M := by linarith
  have h₁ := (abs_sub (f M (x+a)) (f M x)).trans
    (add_le_add (f_bound h _) (f_bound h _))
  have h₂ := f_lipschitz h (x+a) x
  rw [add_sub_cancel_left] at h₂
  have h₃ : |f M (x+a) - f M x| * (C / M) ≤ 64 * z := by
    calc
      _ ≤ (M * (64*z/C)) * (C/M) :=
        mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left ha hp.le)) (by positivity)
      _ = _ := by field_simp
  rw [le_div_iff₀ (by positivity),mul_add,mul_one]
  linarith

private theorem shifted_product {M C z : ℝ} (hM : 32 ≤ M) (hC : 0 < C) (hz : 1 ≤ z)
    (a b x y : ℝ) (ha : |a| ≤ 64 * z / C) (hb : |b| ≤ 64 * z / C) :
    |f M (x+a) * f M (y+b) - f M x * f M y| ≤
      (68 * z / (1+C/M)) * (|f M (y+b)| + |f M x|) := by
  calc
    _ = |(f M (x+a) - f M x) * f M (y+b) + (f M (y+b) - f M y) * f M x| := by
      congr 1
      ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (bumped_shift hM hC hz a x ha) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (bumped_shift hM hC hz b y hb) (abs_nonneg _))

theorem shifted_grid {M z : ℝ} (hM : 32 ≤ M) (hz : 1 ≤ z) {c : ℤ} (hc : c ≠ 0)
    (a b : ℝ) (ha : |a| ≤ 64 * z / |(c:ℝ)|) (hb : |b| ≤ 64 * z / |(c:ℝ)|) :
    ‖(∑ d ∈ units c.natAbs,
        fc M (-(d:ℝ) / c + a) * conj (fc M ((d.gcdA c.natAbs:ℝ) / c + b))) -
      (lam M c : ℂ)‖ ≤ 6800 * z := by
  have h : 16 ≤ M := by linarith
  have hp : 0 < M := by linarith
  have hz0 : 0 < z := by linarith
  have hc0 : 0 < |(c:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have he : 0 < 1 + |(c:ℝ)| / M := by positivity
  have hw := f_grid_neg h hc 0
  simp only [add_zero] at hw
  unfold lam fc
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun d _ => shifted_product hM hc0 hz a b _ _ ha hb)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (f_grid_inv h hc b) hw) (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  ring

private theorem height_shift {S S' T z : ℝ} (hS : 0 < S) (hS' : 0 < S')
    (hT : T = Real.sqrt S * Real.sqrt S') (hz : T / S ≤ z)
    {c : ℤ} {u u' : ℝ} (hu : 1/8 ≤ u) (hu' : 1/8 ≤ u') (hv' : u' ≤ 8) :
    |Real.sqrt S' * u' / (Real.sqrt S * (c:ℝ) * u)| ≤ 64 * z / |(c:ℝ)| := by
  have hu0 : 0 < u := by linarith
  have hu0' : 0 < u' := by linarith
  have h : Real.sqrt S' / Real.sqrt S ≤ z := by
    apply le_trans _ hz
    apply le_of_eq
    rw [hT]
    have hsq := Real.mul_self_sqrt hS.le
    field_simp
    nlinarith [congrArg (fun x : ℝ => Real.sqrt S' * x) hsq]
  have h2 : u'/u ≤ 64 := by rw [div_le_iff₀ hu0]; linarith
  have h3 := mul_le_mul h2 h (by positivity) (by norm_num)
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos hu0,abs_of_pos hu0',
    abs_of_pos (Real.sqrt_pos.mpr hS), abs_of_pos (Real.sqrt_pos.mpr hS')]
  calc
    _ = u'/u * (Real.sqrt S' / Real.sqrt S) / |(c:ℝ)| := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h3 (abs_nonneg _)

theorem plain_block_error {M T₁ T₂ T z : ℝ}
    (hM : 32 ≤ M) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    (hz : 1 ≤ z) (hz₁ : T/T₁ ≤ z) (hz₂ : T/T₂ ≤ z)
    {β₁ β₂ : Beta} (h₁ : GoodBeta β₁) (h₂ : GoodBeta β₂) {c : ℤ} (hc : c ≠ 0) :
    ‖plainBlock T₁ T₂ T β₁ β₂ (fc M) (fc M) c -
      (lam M c : ℂ) * J β₁ β₂ ((c:ℝ)/T)‖ ≤ 10^20 * z := by
  have h0 : 0 < z := by linarith
  refine le_trans (norm_mixed_sum_sub_le h₁ h₂ (units c.natAbs) (plain_fc_measurable M)
    (plain_fc_measurable M) ⟨2,fun x => ⟨plain_fc_bound hM x,plain_fc_bound hM x⟩⟩
    ((c:ℝ)/T) (plainX T₁ T₂ c) (plainY T₁ T₂ c)
    (by intro; unfold Function.uncurry plainX; fun_prop)
    (by intro; unfold Function.uncurry plainY; fun_prop)
    (lam M c : ℂ) (K := 6800*z) (by positivity) ?_) ?_
  · intro u u' hu hv hu' hv'
    unfold plainX plainY
    simp only [sub_eq_add_neg]
    have hx := height_shift hT₁ hT₂ hT hz₁ (c:=c) hu hu' hv'
    have hy := height_shift hT₂ hT₁ (hT.trans (mul_comm _ _)) hz₂ (c:=c) hu' hu hv
    simpa only [sub_eq_add_neg] using shifted_grid hM hz hc _ (-_) hx (by rwa [abs_neg])
  · linarith

end Dwork.Tau.Mean.Geom
