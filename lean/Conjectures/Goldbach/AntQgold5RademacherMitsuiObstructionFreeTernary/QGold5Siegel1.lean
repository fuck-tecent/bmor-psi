import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5HeckeL2
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Smooth

/-!
# Analytic Continuation to `Re(s) > 0` and Nonvanishing `qLFunction χ 0 1 ≠ 0`

For any nonprincipal character `χ : QChar d` with `qCharEval χ epsUnit = 1`, we prove:
1. `exists_qLFunction_analytic_pos_re`: `qLFunction χ 0` extends analytically to `Re(s) > 0`
   using the smooth cutoff kernel `qKernel` from `QGold5Smooth` and 2D lattice telescoping.
2. `qgold_primes_inv_sum_unbounded`: `∑_{p ∈ qPrimaryPrimes L} 1 / qnorm p` is unbounded.
3. `signedTaylorCoeff_exp_ge`: exponential Taylor-coefficient positivity transfer around `s = 2`.
4. `qLFunction_ne_zero_at_one_of_quadratic`: `qLFunction χ 0 1 ≠ 0` for nonprincipal quadratic `χ`
   with `χ(epsUnit) = 1`.
-/

namespace QGold5Mitsui

open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators

noncomputable section

/-!
### Section 1: Analytic Continuation of `qLFunction χ 0` to `Re(s) > 0`
-/

private lemma emb_linear_lower_bound {d : QGold} (hd : d ≠ 0) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∀ x y : ℝ,
      c_d * (1 + x ^ 2 + y ^ 2) ≤
        1 + (emb1 d * (x + y * phi)) ^ 2 + (emb2 d * (x + y * phiBar)) ^ 2 := by
  have he1d : emb1 d ≠ 0 := by
    intro h0
    have h1 : emb1 d * emb2 d = (d.norm : ℝ) := emb1_mul_emb2 d
    rw [h0, zero_mul] at h1
    have hnorm0 : d.norm = 0 := by exact_mod_cast h1.symm
    have : qnorm d = 0 := by unfold qnorm; rw [hnorm0]; rfl
    exact hd ((qnorm_eq_zero_iff d).mp this)
  have he2d : emb2 d ≠ 0 := by
    intro h0
    have h1 : emb1 d * emb2 d = (d.norm : ℝ) := emb1_mul_emb2 d
    rw [h0, mul_zero] at h1
    have hnorm0 : d.norm = 0 := by exact_mod_cast h1.symm
    have : qnorm d = 0 := by unfold qnorm; rw [hnorm0]; rfl
    exact hd ((qnorm_eq_zero_iff d).mp this)
  let A : ℝ := 1 / |emb1 d| + 1 / |emb2 d|
  have hA : 0 < A := by dsimp [A]; positivity
  let K : ℝ := max 1 (10 * A ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / K, by positivity, fun x y => ?_⟩
  set u := emb1 d * (x + y * phi)
  set v := emb2 d * (x + y * phiBar)
  have hu_eq : x + y * phi = u / emb1 d := by dsimp [u]; field_simp [he1d]
  have hv_eq : x + y * phiBar = v / emb2 d := by dsimp [v]; field_simp [he2d]
  have hy_eq : y = (u / emb1 d - v / emb2 d) / Real.sqrt 5 := by
    have h1 : y * (phi - phiBar) = u / emb1 d - v / emb2 d := by linarith only [hu_eq, hv_eq]
    rw [phi_sub_phiBar] at h1
    exact (eq_div_iff sqrt5_pos.ne').mpr h1
  have hsq5_ge2 : (2 : ℝ) ≤ Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 ≤ Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
    nlinarith only [this, sqrt5_pos]
  have hphi_le2 : phi ≤ 2 := by
    unfold phi
    have : Real.sqrt 5 ≤ 3 := by
      have h1 : Real.sqrt 5 ^ 2 ≤ 3 ^ 2 := by rw [sqrt5_sq]; norm_num
      nlinarith only [h1, sqrt5_pos]
    linarith only [this]
  have hy_abs : |y| ≤ (|u| / |emb1 d| + |v| / |emb2 d|) / 2 := by
    rw [hy_eq, abs_div, abs_of_pos sqrt5_pos]
    calc |u / emb1 d - v / emb2 d| / Real.sqrt 5
        ≤ (|u / emb1 d| + |v / emb2 d|) / Real.sqrt 5 :=
          div_le_div_of_nonneg_right (abs_sub _ _) sqrt5_pos.le
      _ ≤ (|u| / |emb1 d| + |v| / |emb2 d|) / 2 := by
          rw [abs_div, abs_div]
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq5_ge2
  have hx_abs : |x| ≤ 2 * (|u| / |emb1 d| + |v| / |emb2 d|) := by
    have hx_eq : x = u / emb1 d - y * phi := by linarith only [hu_eq]
    rw [hx_eq]
    have h1 : |u / emb1 d - y * phi| ≤ |u / emb1 d| + |y * phi| := abs_sub _ _
    have h2 : |u / emb1 d| = |u| / |emb1 d| := abs_div u (emb1 d)
    have h3 : |y * phi| = |y| * phi := by rw [abs_mul, abs_of_pos phi_pos]
    have h4 : |y| * phi ≤ ((|u| / |emb1 d| + |v| / |emb2 d|) / 2) * 2 :=
      mul_le_mul hy_abs hphi_le2 phi_pos.le (by positivity)
    have h5 : 0 ≤ |v| / |emb2 d| := by positivity
    linarith only [h1, h2, h3, h4, h5]
  have hsum_le : |u| / |emb1 d| + |v| / |emb2 d| ≤ A * Real.sqrt (u ^ 2 + v ^ 2) := by
    have hu_le : |u| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg v])
    have hv_le : |v| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg u])
    calc |u| / |emb1 d| + |v| / |emb2 d|
        ≤ Real.sqrt (u ^ 2 + v ^ 2) / |emb1 d| + Real.sqrt (u ^ 2 + v ^ 2) / |emb2 d| :=
          (add_le_add (div_le_div_of_nonneg_right hu_le (abs_nonneg _))
            (div_le_div_of_nonneg_right hv_le (abs_nonneg _)))
      _ = A * Real.sqrt (u ^ 2 + v ^ 2) := by dsimp [A]; ring
  have hxy_sq : x ^ 2 + y ^ 2 ≤ 10 * A ^ 2 * (u ^ 2 + v ^ 2) := by
    have hx2 : x ^ 2 ≤ 4 * (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg x)
        (hx_abs.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))) 2
      rw [sq_abs] at h1
      linarith only [h1, show (2 * (A * Real.sqrt (u ^ 2 + v ^ 2))) ^ 2 =
        4 * (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 by ring]
    have hy2 : y ^ 2 ≤ (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg y)
        (hy_abs.trans ((div_le_self (by positivity) (by norm_num)).trans hsum_le)) 2
      rwa [sq_abs] at h1
    have hsqA : (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 = A ^ 2 * (u ^ 2 + v ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsqA] at hx2 hy2
    have hnn : 0 ≤ A ^ 2 * (u ^ 2 + v ^ 2) := by positivity
    linarith only [hx2, hy2, hnn]
  rw [one_div, inv_mul_le_iff₀ hK]
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 10 * A ^ 2 ≤ K := le_max_right _ _
  have h2 : 10 * A ^ 2 * (u ^ 2 + v ^ 2) ≤ K * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right hK2 (by positivity)
  linarith only [hK1, hxy_sq, h2]

private lemma summable_qKernel_shift {d : QGold} {c_d : ℝ} (hc_d_pos : 0 < c_d)
    (hlin : ∀ x y : ℝ, c_d * (1 + x ^ 2 + y ^ 2) ≤
      1 + (emb1 d * (x + y * phi)) ^ 2 + (emb2 d * (x + y * phiBar)) ^ 2)
    {s : ℂ} (hs : 1 < s.re) (c1 c2 : ℝ) :
    Summable (fun ab : ℤ × ℤ =>
      qKernel s (emb1 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * phi))
        (emb2 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * phiBar))) := by
  have hs0 : 0 < s.re := by linarith only [hs]
  let M : ℝ := |c1| + |c2| + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg c1, abs_nonneg c2]
  have hs1 : 0 < s.re - 1 := by linarith only [hs]
  have hdom := (summable_int_pair_sq_rpow hs1).mul_left
    ((20 : ℝ) ^ s.re * (5 * M ^ 2 / c_d) ^ s.re)
  refine Summable.of_norm_bounded hdom fun ab => ?_
  set u := emb1 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * phi)
  set v := emb2 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * phiBar)
  by_cases h0 : qKernel s u v = 0
  · rw [h0, norm_zero]; positivity
  have hsupp := qKernel_support_bounds h0
  rcases hsupp with ⟨hu, hv, _huv, _, _, _, _, hQ20⟩
  have hnorm : ‖qKernel s u v‖ ≤ (u * v) ^ (-s.re) := by
    unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (qStep_nonneg _) (qEta_nonneg _)),
      Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hu hv), Complex.neg_re]
    have h1 : qStep (u * v - 1) * qEta (Real.log (u / v) / (4 * Real.log phi)) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (qStep_le_one _) (qEta_le_one _) (qEta_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_left (Real.rpow_nonneg (mul_pos hu hv).le _) h1
  have hga : (ab.1 : ℝ) ^ 2 ≤ 2 * ((ab.1 : ℝ) + c1) ^ 2 + 2 * M ^ 2 := by
    have h1 : |(ab.1 : ℝ)| ≤ |(ab.1 : ℝ) + c1| + M := by
      have habs := abs_sub_abs_le_abs_sub (ab.1 : ℝ) ((ab.1 : ℝ) + c1)
      rw [show (ab.1 : ℝ) - ((ab.1 : ℝ) + c1) = -c1 by ring, abs_neg] at habs
      have h2 : |c1| ≤ M := by dsimp [M]; linarith only [abs_nonneg c2]
      linarith only [habs, h2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith only [h2, sq_nonneg (|(ab.1 : ℝ) + c1| - M), sq_abs ((ab.1 : ℝ) + c1)]
  have hgb : (ab.2 : ℝ) ^ 2 ≤ 2 * ((ab.2 : ℝ) + c2) ^ 2 + 2 * M ^ 2 := by
    have h1 : |(ab.2 : ℝ)| ≤ |(ab.2 : ℝ) + c2| + M := by
      have habs := abs_sub_abs_le_abs_sub (ab.2 : ℝ) ((ab.2 : ℝ) + c2)
      rw [show (ab.2 : ℝ) - ((ab.2 : ℝ) + c2) = -c2 by ring, abs_neg] at habs
      have h2 : |c2| ≤ M := by dsimp [M]; linarith only [abs_nonneg c1]
      linarith only [habs, h2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith only [h2, sq_nonneg (|(ab.2 : ℝ) + c2| - M), sq_abs ((ab.2 : ℝ) + c2)]
  have hM2 : 1 ≤ M ^ 2 := by nlinarith only [hM1]
  have h12 : 1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 ≤
      5 * M ^ 2 * (1 + ((ab.1 : ℝ) + c1) ^ 2 + ((ab.2 : ℝ) + c2) ^ 2) := by
    have hx2 : 0 ≤ ((ab.1 : ℝ) + c1) ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ ((ab.2 : ℝ) + c2) ^ 2 := sq_nonneg _
    have h1 : 2 * ((ab.1 : ℝ) + c1) ^ 2 ≤ 5 * M ^ 2 * ((ab.1 : ℝ) + c1) ^ 2 := by nlinarith only [hM2, hx2]
    have h2 : 2 * ((ab.2 : ℝ) + c2) ^ 2 ≤ 5 * M ^ 2 * ((ab.2 : ℝ) + c2) ^ 2 := by nlinarith only [hM2, hy2]
    linarith only [hga, hgb, hM2, h1, h2]
  have hlin' := hlin ((ab.1 : ℝ) + c1) ((ab.2 : ℝ) + c2)
  have hlb : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / (20 * (5 * M ^ 2 / c_d)) ≤ u * v := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hlin' (by positivity : 0 ≤ 5 * M ^ 2)
    have h2 : 1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 ≤
        (5 * M ^ 2 / c_d) * (1 + u ^ 2 + v ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_d_pos]
      nlinarith only [h12, h1, hc_d_pos]
    have h3 := mul_le_mul_of_nonneg_left hQ20 (by positivity : 0 ≤ 5 * M ^ 2 / c_d)
    linarith only [h2, h3]
  calc ‖qKernel s u v‖
      ≤ (u * v) ^ (-s.re) := hnorm
    _ ≤ ((1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / (20 * (5 * M ^ 2 / c_d))) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlb (by linarith only [hs0])
    _ = (20 : ℝ) ^ s.re * (5 * M ^ 2 / c_d) ^ s.re *
          (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-((s.re - 1) + 1)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          Real.mul_rpow (by norm_num) (by positivity), show -((s.re - 1) + 1) = -s.re by ring]
        ring

set_option maxHeartbeats 800000 in
/-- **Analytic continuation to `Re(s) > 0`** for every nonprincipal character `χ` with `χ(epsUnit) = 1`. -/
theorem exists_qLFunction_analytic_pos_re {d : QGold} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → Lext s = qLFunction χ 0 s := by
  letI : Fintype (QMod d) := fintypeQMod hd
  choose rep hrep using fun r : QMod d => qModMk_surjective d r
  have he1d : emb1 d ≠ 0 := by
    intro h0
    have h1 : emb1 d * emb2 d = (d.norm : ℝ) := emb1_mul_emb2 d
    rw [h0, zero_mul] at h1
    have hnorm0 : d.norm = 0 := by exact_mod_cast h1.symm
    have : qnorm d = 0 := by unfold qnorm; rw [hnorm0]; rfl
    exact hd ((qnorm_eq_zero_iff d).mp this)
  have he2d : emb2 d ≠ 0 := by
    intro h0
    have h1 : emb1 d * emb2 d = (d.norm : ℝ) := emb1_mul_emb2 d
    rw [h0, mul_zero] at h1
    have hnorm0 : d.norm = 0 := by exact_mod_cast h1.symm
    have : qnorm d = 0 := by unfold qnorm; rw [hnorm0]; rfl
    exact hd ((qnorm_eq_zero_iff d).mp this)
  let α₂ : QMod d → ℝ := fun r => (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / Real.sqrt 5
  let α₁ : QMod d → ℝ := fun r => emb1 (rep r) / emb1 d - α₂ r * phi
  have hα_emb1 : ∀ r : QMod d, emb1 d * (α₁ r + α₂ r * phi) = emb1 (rep r) := fun r => by
    dsimp [α₁]; field_simp [he1d]; ring
  have hα_emb2 : ∀ r : QMod d, emb2 d * (α₁ r + α₂ r * phiBar) = emb2 (rep r) := fun r => by
    dsimp [α₁, α₂]
    have hsub : phi - phiBar = Real.sqrt 5 := phi_sub_phiBar
    have hsq5 : Real.sqrt 5 ≠ 0 := sqrt5_pos.ne'
    have hstep : emb1 (rep r) / emb1 d -
        (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / Real.sqrt 5 * phi +
        (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / Real.sqrt 5 * phiBar =
        emb2 (rep r) / emb2 d := by
      calc emb1 (rep r) / emb1 d -
            (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / Real.sqrt 5 * phi +
            (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / Real.sqrt 5 * phiBar
          = emb1 (rep r) / emb1 d -
            (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / Real.sqrt 5 * (phi - phiBar) := by ring
        _ = emb1 (rep r) / emb1 d - (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) := by
            rw [hsub, div_mul_cancel₀ _ hsq5]
        _ = emb2 (rep r) / emb2 d := by ring
    rw [hstep, mul_div_cancel₀ _ he2d]
  let H : ℂ → ℝ → ℝ → ℂ := fun s x y =>
    qKernel s (emb1 d * (x + y * phi)) (emb2 d * (x + y * phiBar))
  have hH_lattice : ∀ (s : ℂ) (a b : ℤ) (r : QMod d),
      H s ((a : ℝ) + α₁ r) ((b : ℝ) + α₂ r) =
        qKernel s (emb1 (d * ⟨a, b⟩ + rep r)) (emb2 (d * ⟨a, b⟩ + rep r)) := by
    intro s a b r
    dsimp [H]
    congr 1
    · rw [emb1_add, emb1_mul, ← hα_emb1 r]; simp only [emb1]; ring
    · rw [emb2_add, emb2_mul, ← hα_emb2 r]; simp only [emb2]; ring
  let Rterm : ℤ × ℤ → ℂ → ℂ := fun ab s =>
    ∑ r : QMod d, χ r *
      ((H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
        (α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) +
       (H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
        (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))))
  let Lext : ℂ → ℂ := fun s => 1 + ∑' ab : ℤ × ℤ, Rterm ab s
  obtain ⟨c_d, hc_d_pos, hlin⟩ := emb_linear_lower_bound hd
  let Mα : ℝ := 1 + ∑ r : QMod d, (|α₁ r| + |α₂ r|)
  have hMα_ge1 : 1 ≤ Mα := by
    have : 0 ≤ ∑ r : QMod d, (|α₁ r| + |α₂ r|) :=
      Finset.sum_nonneg fun r _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp [Mα]; linarith only [this]
  have hα_le : ∀ r : QMod d, |α₁ r| ≤ Mα ∧ |α₂ r| ≤ Mα := fun r => by
    have hle : |α₁ r| + |α₂ r| ≤ ∑ r' : QMod d, (|α₁ r'| + |α₂ r'|) :=
      Finset.single_le_sum (f := fun r' : QMod d => |α₁ r'| + |α₂ r'|)
        (fun r' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ r)
    constructor <;> dsimp [Mα] <;> linarith only [hle, abs_nonneg (α₁ r), abs_nonneg (α₂ r)]
  have hshift_geom : ∀ (a b : ℤ) (x y : ℝ), |x - (a : ℝ)| ≤ Mα + 1 → |y - (b : ℝ)| ≤ Mα + 1 →
      1 + (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 5 * (Mα + 1) ^ 2 * (1 + x ^ 2 + y ^ 2) := by
    intro a b x y hx hy
    have ha : (a : ℝ) ^ 2 ≤ 2 * x ^ 2 + 2 * (Mα + 1) ^ 2 := by
      have h1 : |(a : ℝ)| ≤ |x| + (Mα + 1) := by
        have := abs_sub_abs_le_abs_sub (a : ℝ) x
        rw [abs_sub_comm] at this
        linarith only [this, hx]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith only [h2, sq_nonneg (|x| - (Mα + 1)), sq_abs x]
    have hb : (b : ℝ) ^ 2 ≤ 2 * y ^ 2 + 2 * (Mα + 1) ^ 2 := by
      have h1 : |(b : ℝ)| ≤ |y| + (Mα + 1) := by
        have := abs_sub_abs_le_abs_sub (b : ℝ) y
        rw [abs_sub_comm] at this
        linarith only [this, hy]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith only [h2, sq_nonneg (|y| - (Mα + 1)), sq_abs y]
    have hM2 : 1 ≤ (Mα + 1) ^ 2 := by nlinarith only [hMα_ge1]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h1 : 2 * x ^ 2 ≤ 5 * (Mα + 1) ^ 2 * x ^ 2 := by nlinarith only [hM2, hx2]
    have h2 : 2 * y ^ 2 ≤ 5 * (Mα + 1) ^ 2 * y ^ 2 := by nlinarith only [hM2, hy2]
    linarith only [ha, hb, hM2, h1, h2]
  let Kgeo : ℝ := 5 * (Mα + 1) ^ 2 / c_d
  have hKgeo_pos : 0 < Kgeo := by dsimp [Kgeo]; positivity
  let Kvec : ℝ := (emb1 d) ^ 2 * (1 + phi ^ 2) + (emb2 d) ^ 2 * (1 + phiBar ^ 2)
  have hKvec_nn : 0 ≤ Kvec := by dsimp [Kvec]; positivity
  have hRterm_le : ∀ (ab : ℤ × ℤ) (s : ℂ), 0 < s.re →
      ‖Rterm ab s‖ ≤
        (Fintype.card (QMod d) : ℝ) * (2 * Mα * (Mα + 1)) *
          (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (20 : ℝ) ^ (s.re + 1) * Kvec) *
          Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1) := by
    intro ab s hs
    dsimp only [Rterm]
    calc ‖∑ r : QMod d, _‖
        ≤ ∑ r : QMod d, ‖χ r * _‖ := norm_sum_le _ _
      _ ≤ ∑ _r : QMod d, (2 * Mα * (Mα + 1)) *
            (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (20 : ℝ) ^ (s.re + 1) * Kvec) *
            (Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (norm_qChar_le_one hd χ r)).trans ?_
          set M_ab : ℝ := Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1)
          have hM_bound : ∀ x y : ℝ, |x - (ab.1 : ℝ)| ≤ Mα + 1 → |y - (ab.2 : ℝ)| ≤ Mα + 1 →
              (1 + (emb1 d * (x + y * phi)) ^ 2 + (emb2 d * (x + y * phiBar)) ^ 2) ^ (-s.re - 1) ≤ M_ab := by
            intro x y hx hy
            have h1 := hshift_geom ab.1 ab.2 x y hx hy
            have h2 := hlin x y
            have h3 : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / Kgeo ≤
                1 + (emb1 d * (x + y * phi)) ^ 2 + (emb2 d * (x + y * phiBar)) ^ 2 := by
              rw [div_le_iff₀ hKgeo_pos]
              dsimp [Kgeo]
              rw [mul_div_assoc', le_div_iff₀ hc_d_pos]
              have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 * (Mα + 1) ^ 2)
              have hcomm : 5 * (Mα + 1) ^ 2 * (c_d * (1 + x ^ 2 + y ^ 2)) =
                  c_d * (5 * (Mα + 1) ^ 2 * (1 + x ^ 2 + y ^ 2)) := by ring
              have h1c := mul_le_mul_of_nonneg_left h1 hc_d_pos.le
              linarith only [h1c, hmul, hcomm]
            have hbase_pos : 0 < (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / Kgeo := by positivity
            have h4 := Real.rpow_le_rpow_of_nonpos hbase_pos h3 (show -s.re - 1 ≤ 0 by linarith only [hs])
            refine h4.trans_eq ?_
            dsimp [M_ab]
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow hKgeo_pos.le, ← Real.rpow_neg hKgeo_pos.le,
              show -(-s.re - 1) = s.re + 1 by ring, mul_comm]
          have hy_diff := qKernel_line_second_diff hs
            (emb1 d * (((ab.1 : ℝ) + α₁ r) + (ab.2 : ℝ) * phi))
            (emb2 d * (((ab.1 : ℝ) + α₁ r) + (ab.2 : ℝ) * phiBar))
            (emb1 d * phi) (emb2 d * phiBar) (α₂ r)
          rcases hy_diff with ⟨Cy, _, hCy_eq, hy_bnd⟩
          have hy_norm : ‖H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
              (α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))‖ ≤
              Mα * (Mα + 1) * (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (20 : ℝ) ^ (s.re + 1) * Kvec) * M_ab := by
            have hby := hy_bnd M_ab fun t ht1 ht2 => by
              have ht_abs : |t| ≤ Mα + 1 := by
                have h1 : -(Mα + 1) ≤ min 0 (min 1 (α₂ r)) :=
                  le_min (by linarith only [hMα_ge1]) (le_min (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).2).1]))
                have h2 : max 0 (max 1 (α₂ r)) ≤ Mα + 1 :=
                  max_le (by linarith only [hMα_ge1]) (max_le (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).2).2]))
                rw [abs_le]; constructor <;> linarith only [h1, h2, ht1, ht2]
              convert hM_bound ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + t)
                (by rw [add_sub_cancel_left]; linarith only [(hα_le r).1])
                (by rw [add_sub_cancel_left]; exact ht_abs) using 2 <;> ring
            have hconv : ‖H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
                (α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))‖ ≤
                |α₂ r| * (|α₂ r| + 1) * Cy * M_ab := by
              convert hby using 3 <;> dsimp [H] <;> congr 1 <;> ring
            refine hconv.trans ?_
            rw [hCy_eq]
            have hkv : (emb1 d * phi) ^ 2 + (emb2 d * phiBar) ^ 2 ≤ Kvec := by
              dsimp [Kvec]; nlinarith only [sq_nonneg (emb1 d), sq_nonneg (emb2 d)]
            have ha2 : |α₂ r| * (|α₂ r| + 1) ≤ Mα * (Mα + 1) :=
              mul_le_mul (hα_le r).2 (by linarith only [(hα_le r).2]) (by positivity) (by linarith only [hMα_ge1])
            gcongr
          have hx_diff := qKernel_line_second_diff hs
            (emb1 d * ((ab.1 : ℝ) + (ab.2 : ℝ) * phi))
            (emb2 d * ((ab.1 : ℝ) + (ab.2 : ℝ) * phiBar))
            (emb1 d) (emb2 d) (α₁ r)
          rcases hx_diff with ⟨Cx, _, hCx_eq, hx_bnd⟩
          have hx_norm : ‖H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
              (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))‖ ≤
              Mα * (Mα + 1) * (10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (20 : ℝ) ^ (s.re + 1) * Kvec) * M_ab := by
            have hbx := hx_bnd M_ab fun t ht1 ht2 => by
              have ht_abs : |t| ≤ Mα + 1 := by
                have h1 : -(Mα + 1) ≤ min 0 (min 1 (α₁ r)) :=
                  le_min (by linarith only [hMα_ge1]) (le_min (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).1).1]))
                have h2 : max 0 (max 1 (α₁ r)) ≤ Mα + 1 :=
                  max_le (by linarith only [hMα_ge1]) (max_le (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).1).2]))
                rw [abs_le]; constructor <;> linarith only [h1, h2, ht1, ht2]
              convert hM_bound ((ab.1 : ℝ) + t) (ab.2 : ℝ)
                (by rw [add_sub_cancel_left]; exact ht_abs)
                (by rw [sub_self, abs_zero]; linarith only [hMα_ge1]) using 2 <;> ring
            have hconv : ‖H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
                (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))‖ ≤
                |α₁ r| * (|α₁ r| + 1) * Cx * M_ab := by
              convert hbx using 3 <;> dsimp [H] <;> congr 1 <;> ring
            refine hconv.trans ?_
            rw [hCx_eq]
            have hkv : emb1 d ^ 2 + emb2 d ^ 2 ≤ Kvec := by
              dsimp [Kvec]; nlinarith only [sq_nonneg (emb1 d * phi), sq_nonneg (emb2 d * phiBar)]
            have ha1 : |α₁ r| * (|α₁ r| + 1) ≤ Mα * (Mα + 1) :=
              mul_le_mul (hα_le r).1 (by linarith only [(hα_le r).1]) (by positivity) (by linarith only [hMα_ge1])
            gcongr
          exact (norm_add_le _ _).trans (by linarith only [hy_norm, hx_norm])
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Step 1: Lext is holomorphic on {s : ℂ | 0 < s.re}
  have hLext_diff : DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} := by
    have hK_diff : ∀ u v : ℝ, Differentiable ℂ (fun s : ℂ => qKernel s u v) := by
      intro u v
      unfold qKernel
      split_ifs with hp
      · have hpos : 0 < u * v := mul_pos hp.1 hp.2
        exact (differentiable_const _).mul
          (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
      · exact differentiable_const 0
    have hRterm_diff : ∀ ab : ℤ × ℤ, Differentiable ℂ (Rterm ab) := by
      intro ab; dsimp only [Rterm]
      refine Differentiable.fun_sum fun r _ => (differentiable_const _).mul ?_
      have hH_d : ∀ x y : ℝ, Differentiable ℂ (fun s => H s x y) := fun x y => hK_diff _ _
      exact (((hH_d _ _).sub (hH_d _ _)).sub ((differentiable_const _).mul ((hH_d _ _).sub (hH_d _ _)))).add
        (((hH_d _ _).sub (hH_d _ _)).sub ((differentiable_const _).mul ((hH_d _ _).sub (hH_d _ _))))
    have htail_diff : DifferentiableOn ℂ (fun s => ∑' ab : ℤ × ℤ, Rterm ab s) {s : ℂ | 0 < s.re} := by
      intro s₀ hs₀
      change 0 < s₀.re at hs₀
      set ρ : ℝ := s₀.re / 2
      have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hs₀]
      set R0 : ℝ := ‖s₀‖ + 1
      have hR0 : 0 < R0 := by dsimp [R0]; positivity
      let U : Set ℂ := {s : ℂ | ρ < s.re ∧ ‖s‖ < R0}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_norm continuous_const)
      have hs₀_U : s₀ ∈ U := ⟨by dsimp [ρ]; linarith only [hs₀], by dsimp [R0]; linarith only⟩
      let C_U : ℝ := (Fintype.card (QMod d) : ℝ) * (2 * Mα * (Mα + 1)) *
          (10 ^ 7 * (1 + R0 + R0 ^ 2) * (20 : ℝ) ^ (R0 + 1) * Kvec) *
          (max 1 Kgeo) ^ (R0 + 1)
      have hu_summ : Summable (fun ab : ℤ × ℤ =>
          C_U * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1))) :=
        (summable_int_pair_sq_rpow hρ).mul_left C_U
      have hterm_le : ∀ (ab : ℤ × ℤ) (s : ℂ), s ∈ U →
          ‖Rterm ab s‖ ≤ C_U * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1)) := by
        intro ab s ⟨hsρ, hsR⟩
        have hs0 : 0 < s.re := hρ.trans hsρ
        have hsre_le : s.re ≤ R0 := (Complex.re_le_norm s).trans hsR.le
        have hb := hRterm_le ab s hs0
        refine hb.trans ?_
        have h1 : 1 + ‖s‖ + ‖s‖ ^ 2 ≤ 1 + R0 + R0 ^ 2 := by
          have : ‖s‖ ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (norm_nonneg s) hsR.le 2
          linarith only [hsR, this]
        have h2 : (20 : ℝ) ^ (s.re + 1) ≤ (20 : ℝ) ^ (R0 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsre_le])
        have h3 : Kgeo ^ (s.re + 1) ≤ (max 1 Kgeo) ^ (R0 + 1) := by
          calc Kgeo ^ (s.re + 1) ≤ (max 1 Kgeo) ^ (s.re + 1) :=
                Real.rpow_le_rpow hKgeo_pos.le (le_max_right _ _) (by linarith only [hs0])
            _ ≤ (max 1 Kgeo) ^ (R0 + 1) :=
                Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith only [hsre_le])
        have h4 : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1) ≤
            (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [sq_nonneg (ab.1 : ℝ), sq_nonneg (ab.2 : ℝ)])
            (by linarith only [hsρ])
        dsimp only [C_U]
        gcongr
      have hdiffU := differentiableOn_tsum_of_summable_norm hu_summ
        (fun ab => (hRterm_diff ab).differentiableOn) hU_open hterm_le
      exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_U)).differentiableWithinAt
    exact (differentiableOn_const (1 : ℂ)).add htail_diff
  -- Step 2: Agreement of Lext and qLFunction χ 0 on Re(s) > 1
  have hLext_eq_gt1 : ∀ s : ℂ, 1 < s.re → Lext s = qLFunction χ 0 s := by
    intro s hs
    rw [qLFunction_eq_LSeries hd χ 0 hs]
    have hH_summ_shift : ∀ (c1 c2 : ℝ),
        Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c1) ((ab.2 : ℝ) + c2)) :=
      fun c1 c2 => summable_qKernel_shift hc_d_pos hlin hs c1 c2
    have htele : ∑' ab : ℤ × ℤ, Rterm ab s =
        ∑' ab : ℤ × ℤ, ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) := by
      have hsumm_r : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
          χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) := fun r =>
        (hH_summ_shift (α₁ r) (α₂ r)).mul_left (χ r)
      have hsumm_x1 : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
          χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) :=
        fun r => (((hH_summ_shift (α₁ r) 1).sub (by simpa using hH_summ_shift (α₁ r) 0)).mul_left _).mul_left _
      have hsumm_y1 : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
          χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) := fun r => by
        have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 1 0
        have h2 : Summable (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 0 0
        exact ((h1.sub h2).mul_left _).mul_left _
      have hshift_zero_b : ∀ (c : ℝ),
          ∑' ab : ℤ × ℤ, (H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + c) (ab.2 : ℝ)) = 0 := by
        intro c
        have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1)) := by
          simpa using hH_summ_shift c 1
        have h2 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift c 0
        rw [h1.tsum_sub h2]
        let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))
        have heq : ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1) =
            ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + c) (ab.2 : ℝ) := by
          have := e.tsum_eq (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) (ab.2 : ℝ))
          simpa [e, Int.cast_add, Int.cast_one] using this
        rw [heq, sub_self]
      have hshift_zero_a :
          ∑' ab : ℤ × ℤ, (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)) = 0 := by
        have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 1 0
        have h2 : Summable (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 0 0
        rw [h1.tsum_sub h2]
        let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
        have heq : ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) =
            ∑' ab : ℤ × ℤ, H s (ab.1 : ℝ) (ab.2 : ℝ) := by
          have := e.tsum_eq (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ))
          simpa [e, Int.cast_add, Int.cast_one] using this
        rw [heq, sub_self]
      have hRterm_simp : ∀ ab : ℤ × ℤ,
          Rterm ab s =
            (∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) -
            (∑ r : QMod d, χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
              H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) -
            (∑ r : QMod d, χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) -
              H s (ab.1 : ℝ) (ab.2 : ℝ)))) := by
        intro ab
        dsimp only [Rterm]
        have hsum0 : ∑ r : QMod d, χ r * H s (ab.1 : ℝ) (ab.2 : ℝ) = 0 := by
          rw [← Finset.sum_mul, sum_qChar_apply_eq_zero_of_ne_one hχ, zero_mul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        have hrew : ∑ r : QMod d, (χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
              χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) -
              χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) =
            (∑ r : QMod d, (χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
              χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) -
              χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))))) -
              ∑ r : QMod d, χ r * H s (ab.1 : ℝ) (ab.2 : ℝ) := by rw [hsum0, sub_zero]
        rw [hrew, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hRterm_simp]
      have hS1 : Summable (fun ab : ℤ × ℤ => ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) :=
        summable_sum fun r _ => hsumm_r r
      have hS2 : Summable (fun ab : ℤ × ℤ => ∑ r : QMod d,
          χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) :=
        summable_sum fun r _ => hsumm_x1 r
      have hS3 : Summable (fun ab : ℤ × ℤ => ∑ r : QMod d,
          χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) :=
        summable_sum fun r _ => hsumm_y1 r
      rw [(hS1.sub hS2).tsum_sub hS3, hS1.tsum_sub hS2]
      have hz2 : ∑' ab : ℤ × ℤ, ∑ r : QMod d,
          χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) = 0 := by
        rw [Summable.tsum_finsetSum fun r _ => hsumm_x1 r]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [tsum_mul_left, tsum_mul_left, hshift_zero_b (α₁ r), mul_zero, mul_zero]
      have hz3 : ∑' ab : ℤ × ℤ, ∑ r : QMod d,
          χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))) = 0 := by
        rw [Summable.tsum_finsetSum fun r _ => hsumm_y1 r]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [tsum_mul_left, tsum_mul_left, hshift_zero_a, mul_zero, mul_zero]
      rw [hz2, hz3, sub_zero, sub_zero]
    let Fz : QGold → ℂ := fun z => qCharEval χ z * qKernel s (emb1 z) (emb2 z)
    have hFz_eq : ∀ (ab : ℤ × ℤ) (r : QMod d),
        χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) = Fz (d * ⟨ab.1, ab.2⟩ + rep r) := by
      intro ab r
      dsimp only [Fz]
      rw [hH_lattice s ab.1 ab.2 r]
      congr 1
      unfold qCharEval
      have hmk : qModMk d (d * ⟨ab.1, ab.2⟩ + rep r) = r := by
        rw [map_add, map_mul, (qModMk_eq_zero_iff).mpr (dvd_refl d), zero_mul, zero_add, hrep r]
      rw [hmk]
    have hbij_surj : Function.Surjective (fun p : (ℤ × ℤ) × QMod d => d * ⟨p.1.1, p.1.2⟩ + rep p.2) := by
      intro z
      let r := qModMk d z
      have hdvd : d ∣ z - rep r := qModMk_eq_iff.mp (hrep r).symm
      rcases hdvd with ⟨w, hw⟩
      refine ⟨((w.re, w.im), r), ?_⟩
      dsimp only
      have hw' : (⟨w.re, w.im⟩ : QGold) = w := by ext <;> rfl
      rw [hw']; linear_combination -hw
    have hbij_inj : Function.Injective (fun p : (ℤ × ℤ) × QMod d => d * ⟨p.1.1, p.1.2⟩ + rep p.2) := by
      intro p1 p2 heq
      dsimp only at heq
      have hr : p1.2 = p2.2 := by
        have h1 := congrArg (qModMk d) heq
        simp only [map_add, map_mul, (qModMk_eq_zero_iff).mpr (dvd_refl d), zero_mul, zero_add, hrep] at h1
        exact h1
      have hw : (⟨p1.1.1, p1.1.2⟩ : QGold) = ⟨p2.1.1, p2.1.2⟩ := by
        rw [hr] at heq
        exact mul_left_cancel₀ hd (add_right_cancel heq)
      exact Prod.ext (Prod.ext (congrArg QuadraticAlgebra.re hw) (congrArg QuadraticAlgebra.im hw)) hr
    let eQ : (ℤ × ℤ) × QMod d ≃ QGold := Equiv.ofBijective _ ⟨hbij_inj, hbij_surj⟩
    have hsumm_r_norm : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ => ‖Fz (eQ (ab, r))‖) := fun r => by
      have h1 := ((hH_summ_shift (α₁ r) (α₂ r)).mul_left (χ r)).norm
      refine h1.congr fun ab => ?_
      dsimp only [eQ, Equiv.ofBijective_apply]
      rw [hFz_eq ab r]
      rfl
    have hsumm_prod_norm : Summable (fun p : (ℤ × ℤ) × QMod d => ‖Fz (eQ p)‖) := by
      have hcomm : Summable (fun p : QMod d × (ℤ × ℤ) => ‖Fz (eQ (Equiv.prodComm (QMod d) (ℤ × ℤ) p))‖) :=
        (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
          ⟨fun r => hsumm_r_norm r, (hasSum_fintype _).summable⟩
      exact ((Equiv.prodComm (QMod d) (ℤ × ℤ)).summable_iff (f := fun p => ‖Fz (eQ p)‖)).mp hcomm
    have hsumm_prod : Summable (fun p : (ℤ × ℤ) × QMod d => Fz (eQ p)) :=
      Summable.of_norm hsumm_prod_norm
    have hFz_summ : Summable Fz := (eQ.summable_iff).mp hsumm_prod
    have htail_eq_Fz : ∑' ab : ℤ × ℤ, Rterm ab s = ∑' z : QGold, Fz z := by
      rw [htele]
      have hcongr : ∑' ab : ℤ × ℤ, ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) =
          ∑' ab : ℤ × ℤ, ∑' r : QMod d, Fz (eQ (ab, r)) := by
        refine tsum_congr fun ab => ?_
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [eQ, Equiv.ofBijective_apply]
        exact hFz_eq ab r
      rw [hcongr, ← hsumm_prod.tsum_prod, eQ.tsum_eq Fz]
    have hFz_not_TP : ∀ z : QGold, ¬ IsTP z → Fz z = 0 := by
      intro z hntp
      dsimp only [Fz, qKernel]
      rw [ite_eq_right (fun h => hntp ((isTP_iff_emb z).mpr h)), mul_zero]
    have hFz_TP_eval : ∀ (y : QGold) (hy : IsPrimary y) (k : ℤ),
        Fz (epsZpow k * y) =
          ((qStep ((qnorm y : ℝ) - 1) * qEta (theta y + (k : ℝ)) : ℝ) : ℂ) *
            qCharEval χ y * (qnorm y : ℂ) ^ (-s) := by
      intro y hy k
      have htp : IsTP (epsZpow k * y) := (isTP_epsZpow k).mul hy.isTP
      have hemb := (isTP_iff_emb _).mp htp
      have hprod : emb1 (epsZpow k * y) * emb2 (epsZpow k * y) = (qnorm y : ℝ) := by
        rw [htp.norm_eq_qnorm.symm, qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow k), one_mul]
      have hth : Real.log (emb1 (epsZpow k * y) / emb2 (epsZpow k * y)) / (4 * Real.log phi) =
          theta y + (k : ℝ) := by
        change theta (epsZpow k * y) = theta y + (k : ℝ)
        rw [theta_epsZpow_mul k hy.isTP]; ring
      have hch : qCharEval χ (epsZpow k * y) = qCharEval χ y := by
        rw [qCharEval_mul]
        have hek : qCharEval χ (epsZpow k) = 1 := by
          have h1 := psiChar_epsZpow hd χ 0 k
          rw [psiChar_zero_of_eps_one hd heps (isTP_epsZpow k)] at h1
          exact h1
        rw [hek, one_mul]
      dsimp only [Fz, qKernel]
      rw [ite_eq_left hemb, hprod, hth, hch, Complex.ofReal_natCast]
      ring
    have hFz_tsum_eq : 1 + ∑' z : QGold, Fz z = LSeries (qDirCoeff χ 0) s := by
      have hsig : Summable (fun p : Σ n : ℕ, {z : QGold // qnorm z = n} => Fz p.2.1) :=
        (Equiv.sigmaFiberEquiv qnorm).summable_iff.mpr hFz_summ
      rw [← (Equiv.sigmaFiberEquiv qnorm).tsum_eq Fz]
      change 1 + ∑' p : Σ n : ℕ, {z : QGold // qnorm z = n}, Fz p.2.1 = _
      rw [hsig.tsum_sigma' (fun _ => hsig.comp_injective sigma_mk_injective)]
      have hfiber : ∀ n : ℕ, ∑' z : {z : QGold // qnorm z = n}, Fz z.1 =
          if n ≤ 1 then 0 else LSeries.term (qDirCoeff χ 0) s n := by
        intro n
        by_cases hn0 : n = 0
        · subst hn0; simp only [Nat.zero_le, ↓reduceIte]
          rw [tsum_congr (g := fun _ => (0 : ℂ)) fun ⟨z, hz⟩ => hFz_not_TP z fun htp =>
            htp.ne_zero ((qnorm_eq_zero_iff z).mp hz), tsum_zero]
        by_cases hn1 : n = 1
        · subst hn1; simp only [le_refl, ↓reduceIte]
          rw [tsum_congr (g := fun _ => (0 : ℂ)) fun ⟨z, hz⟩ => by
            by_cases htp : IsTP z
            · obtain ⟨k, hy, _⟩ := exists_unique_epsZpow_isPrimary htp
              set y := epsZpow k * z
              have hzeq : z = epsZpow (-k) * y := by
                dsimp [y]; rw [← mul_assoc, ← epsZpow_add, neg_add_cancel, epsZpow_zero, one_mul]
              have hny : qnorm y = 1 := by
                dsimp [y]; rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow k), one_mul, hz]
              calc Fz z = Fz (epsZpow (-k) * y) := congrArg Fz hzeq
                _ = 0 := by rw [hFz_TP_eval y hy (-k), hny]; norm_num [qStep]
            · exact hFz_not_TP z htp, tsum_zero]
        have hge2 : 2 ≤ n := by omega
        have hn_not : ¬ n ≤ 1 := by omega
        rw [ite_eq_right hn_not]
        let Kset : Finset ℤ := {-1, 0, 1}
        let img : Finset QGold := (qPrimaryNormSet n ×ˢ Kset).image (fun p => epsZpow p.2 * p.1)
        have hsupp : ∀ z : {z : QGold // qnorm z = n}, z.1 ∉ img → Fz z.1 = 0 := by
          intro ⟨z, hz⟩ hnot
          by_cases htp : IsTP z
          · obtain ⟨k0, hy, _⟩ := exists_unique_epsZpow_isPrimary htp
            set y := epsZpow k0 * z
            set k := -k0
            have hzeq : z = epsZpow k * y := by
              dsimp [y, k]; rw [← mul_assoc, ← epsZpow_add, neg_add_cancel, epsZpow_zero, one_mul]
            have hny : qnorm y = n := by
              dsimp [y]; rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow k0), one_mul, hz]
            have hk_not : k ∉ Kset := fun hk => hnot (Finset.mem_image.mpr
              ⟨(y, k), Finset.mem_product.mpr ⟨mem_qPrimaryNormSet.mpr ⟨hy, hny⟩, hk⟩, hzeq.symm⟩)
            have hk_out : k ≤ -2 ∨ 2 ≤ k := by
              dsimp [Kset] at hk_not; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
              omega
            obtain ⟨ht0, ht1⟩ := (isPrimary_iff_theta.mp hy).2
            have heta0 : qEta (theta y + (k : ℝ)) = 0 := by
              rcases hk_out with hk1 | hk2
              · have hkR : (k : ℝ) ≤ -2 := by exact_mod_cast hk1
                exact qEta_eq_zero_of_le (by linarith only [ht1, hkR])
              · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                exact qEta_eq_zero_of_ge (by linarith only [ht0, hkR])
            calc Fz z = Fz (epsZpow k * y) := congrArg Fz hzeq
              _ = 0 := by rw [hFz_TP_eval y hy k, heta0, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
          · exact hFz_not_TP z htp
        let S : Finset {z : QGold // qnorm z = n} :=
          (qPrimaryNormSet n ×ˢ Kset).attach.image fun p =>
            ⟨epsZpow p.1.2 * p.1.1, by
              have h1 := (mem_qPrimaryNormSet.mp (Finset.mem_product.mp p.2).1).2
              rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow _), one_mul, h1]⟩
        rw [tsum_eq_sum (s := S) fun z hz => hsupp z fun himg => hz (by
          rcases Finset.mem_image.mp himg with ⟨p, hp, hpz⟩
          exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, Subtype.ext hpz⟩)]
        have hinj : ∀ (p1 p2 : {p // p ∈ qPrimaryNormSet n ×ˢ Kset}),
            (⟨epsZpow p1.1.2 * p1.1.1, by
              have h1 := (mem_qPrimaryNormSet.mp (Finset.mem_product.mp p1.2).1).2
              rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow _), one_mul, h1]⟩ : {z : QGold // qnorm z = n}) =
            ⟨epsZpow p2.1.2 * p2.1.1, by
              have h1 := (mem_qPrimaryNormSet.mp (Finset.mem_product.mp p2.2).1).2
              rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow _), one_mul, h1]⟩ → p1 = p2 := by
          intro p1 p2 heq
          have hv : epsZpow p1.1.2 * p1.1.1 = epsZpow p2.1.2 * p2.1.1 := congrArg Subtype.val heq
          have hy1 := (mem_qPrimaryNormSet.mp (Finset.mem_product.mp p1.2).1).1
          have hy2 := (mem_qPrimaryNormSet.mp (Finset.mem_product.mp p2.2).1).1
          have htp := (isTP_epsZpow p1.1.2).mul hy1.isTP
          obtain ⟨k0, _, huniq⟩ := exists_unique_epsZpow_isPrimary htp
          have heq1 : epsZpow (-p1.1.2) * (epsZpow p1.1.2 * p1.1.1) = p1.1.1 := by
            rw [← mul_assoc, ← epsZpow_add, neg_add_cancel, epsZpow_zero, one_mul]
          have heq2 : epsZpow (-p2.1.2) * (epsZpow p1.1.2 * p1.1.1) = p2.1.1 := by
            rw [hv, ← mul_assoc, ← epsZpow_add, neg_add_cancel, epsZpow_zero, one_mul]
          have hk1 : -p1.1.2 = k0 := huniq (-p1.1.2) (by dsimp only; rw [heq1]; exact hy1)
          have hk2 : -p2.1.2 = k0 := huniq (-p2.1.2) (by dsimp only; rw [heq2]; exact hy2)
          have hkeq : p1.1.2 = p2.1.2 := by omega
          rw [hkeq] at hv
          have hyeq : p1.1.1 = p2.1.1 := mul_left_cancel₀ (isTP_epsZpow p2.1.2).ne_zero hv
          exact Subtype.ext (Prod.ext hyeq hkeq)
        dsimp only [S]
        rw [Finset.sum_image (fun a _ b _ h => hinj a b h),
          Finset.sum_attach (qPrimaryNormSet n ×ˢ Kset) (fun p => Fz (epsZpow p.2 * p.1)),
          Finset.sum_product]
        rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
        unfold qDirCoeff
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases mem_qPrimaryNormSet.mp hy with ⟨hy_prim, hyn⟩
        have hstep1 : qStep ((qnorm y : ℝ) - 1) = 1 := by
          have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge2
          exact qStep_of_one_le (by rw [hyn]; linarith only [h2r])
        have hsumK : ∑ k ∈ Kset, Fz (epsZpow k * y) = qCharEval χ y * (n : ℂ) ^ (-s) := by
          have hrew : ∀ k ∈ Kset, Fz (epsZpow k * y) =
              ((qEta (theta y + (k : ℝ)) : ℝ) : ℂ) * (qCharEval χ y * (n : ℂ) ^ (-s)) := fun k _ => by
            rw [hFz_TP_eval y hy_prim k, hstep1, one_mul, hyn]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Complex.ofReal_sum]
          have hKval : ∑ k ∈ Kset, qEta (theta y + (k : ℝ)) = 1 := by
            dsimp [Kset]
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
            obtain ⟨ht0, ht1⟩ := (isPrimary_iff_theta.mp hy_prim).2
            have h3 := qEta_sum_three ht0 ht1
            convert h3 using 1; push_cast; ring
          rw [hKval, Complex.ofReal_one, one_mul]
        rw [hsumK, psiChar_zero_of_eps_one hd heps hy_prim.isTP]
      simp_rw [hfiber]
      have hterm_summ : Summable (LSeries.term (qDirCoeff χ 0) s) := LSeriesSummable_qDirCoeff hd χ 0 hs
      rw [LSeries, ← Summable.sum_add_tsum_nat_add 2 hterm_summ]
      have hhead2 : ∑ i ∈ Finset.range 2, LSeries.term (qDirCoeff χ 0) s i = 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [LSeries.term, qDirCoeff_one]
      rw [hhead2]
      refine congrArg ((1 : ℂ) + ·) ?_
      have hsumm_if : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℂ) else LSeries.term (qDirCoeff χ 0) s n) :=
        hterm_summ.congr_cofinite (Filter.eventually_cofinite.mpr
          ((Set.finite_le_nat 1).subset fun n hn => by
            by_contra hgt
            have hgt' : ¬ n ≤ 1 := hgt
            exact hn (by simp [hgt'])))
      rw [← Summable.sum_add_tsum_nat_add 2 hsumm_if]
      have h02 : ∑ i ∈ Finset.range 2, (if i ≤ 1 then (0 : ℂ) else LSeries.term (qDirCoeff χ 0) s i) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
      rw [h02, zero_add]
      refine tsum_congr fun k => ?_
      have hnot : ¬ k + 2 ≤ 1 := by omega
      simp [hnot]
    dsimp only [Lext]
    rw [htail_eq_Fz, hFz_tsum_eq]
  -- Step 3: Identity principle on {1/2 < s.re}
  refine ⟨Lext, hLext_diff, fun s hs => ?_⟩
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have han1 : AnalyticOnNhd ℂ Lext {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    (hLext_diff.mono fun z hz => by change (1 / 2 : ℝ) < z.re at hz; change 0 < z.re; linarith only [hz]).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (qLFunction χ 0) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => qLFunction_analyticAt_half hd hχ heps hz
  have hev : Lext =ᶠ[𝓝 (2 : ℂ)] qLFunction χ 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with z hz
    exact hLext_eq_gt1 z hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn (by norm_num : (2 : ℂ) ∈ {z : ℂ | (1 / 2 : ℝ) < z.re}) hev hs

/-!
### Section 2: Divergence of `∑ 1 / qnorm p` and Nonvanishing `qLFunction χ 0 1 ≠ 0`
-/

/-- Unboundedness of `∑_{p ∈ qPrimaryPrimes L} 1 / qnorm p`, deduced from `qgold_prime_ideal_theorem`. -/
lemma qgold_primes_inv_sum_unbounded (B : ℝ) :
    ∃ L : ℕ, 2 ≤ L ∧ B ≤ ∑ p ∈ qPrimaryPrimes L, (1 : ℝ) / (qnorm p : ℝ) := by
  obtain ⟨C, hC_pos, hPIT⟩ := qgold_prime_ideal_theorem 2 (by norm_num)
  have hpow_le : ∀ X : ℕ, 2 ≤ X →
      (∑ x ∈ qPrimaryBall X, qLambda x) - (∑ p ∈ qPrimaryPrimes X, Real.log (qnorm p : ℝ)) ≤
        120 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsub : qPrimaryPrimes X ⊆ qPrimaryBall X := fun p hp =>
      mem_qPrimaryBall.mpr ⟨(mem_qPrimaryPrimes.mp hp).1, (mem_qPrimaryPrimes.mp hp).2.2⟩
    have hprim_eq : ∑ p ∈ qPrimaryPrimes X, Real.log (qnorm p : ℝ) =
        ∑ p ∈ qPrimaryPrimes X, qLambda p :=
      Finset.sum_congr rfl fun p hp => (qLambda_prime (mem_qPrimaryPrimes.mp hp).2.1).symm
    rw [hprim_eq, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    let S := (qPrimaryBall X \ qPrimaryPrimes X).filter (fun z => qLambda z ≠ 0)
    have hsumS : ∑ x ∈ qPrimaryBall X \ qPrimaryPrimes X, qLambda x = ∑ x ∈ S, qLambda x := by
      dsimp [S]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => by by_cases h : qLambda z = 0 <;> simp [h]
    rw [hsumS]
    let R : ℕ := ⌊Real.sqrt (X : ℝ)⌋₊
    let K : ℕ := Nat.log 2 X + 1
    let img : Finset QGold :=
      (qPrimaryBall R).biUnion fun p => (Finset.Icc 2 K).image fun k => toPrimary (p ^ k)
    have hS_sub : S ⊆ img := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_diff, hlam⟩
      rcases Finset.mem_sdiff.mp hz_diff with ⟨hzB, hz_notp⟩
      rcases mem_qPrimaryBall.mp hzB with ⟨hzp, hzn⟩
      have hex : ∃ (p : QGold) (k : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z := by
        by_contra hno; unfold qLambda at hlam; rw [dite_eq_right hno] at hlam; exact hlam rfl
      rcases hex with ⟨p, k, hp1, hp2, hk1, hass⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq : k = 1 := by omega
        subst hk_eq; rw [pow_one] at hass
        have hz_prime : Prime z := hass.prime_iff.mp hp2
        exact hz_notp (mem_qPrimaryPrimes.mpr ⟨hzp, hz_prime, hzn⟩)
      have hgn_pow : qnorm p ^ k = qnorm z := by rw [← qnorm_pow, qnorm_eq_of_associated hass]
      have h4 : 4 ≤ qnorm p := four_le_qnorm_of_prime hp2
      have hpn_le_R : qnorm p ≤ R := by
        have hsq : qnorm p ^ 2 ≤ X := by
          calc qnorm p ^ 2 ≤ qnorm p ^ k := Nat.pow_le_pow_right (by omega) hk2
            _ = qnorm z := hgn_pow
            _ ≤ X := hzn
        have hsqR : (qnorm p : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hsq
        have hle_sqrt : (qnorm p : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]; exact hsqR
        exact Nat.le_floor hle_sqrt
      have hk_le_K : k ≤ K := by
        have h2k : 2 ^ k ≤ X := by
          calc 2 ^ k ≤ qnorm p ^ k := Nat.pow_le_pow_left (by omega) k
            _ = qnorm z := hgn_pow
            _ ≤ X := hzn
        have := Nat.le_log_of_pow_le (by norm_num) h2k
        dsimp [K]; omega
      have hz_eq : toPrimary (p ^ k) = z :=
        (toPrimary_eq_iff_associated.mpr hass).trans (toPrimary_eq_of_isPrimary hzp)
      exact Finset.mem_biUnion.mpr ⟨p, mem_qPrimaryBall.mpr ⟨hp1, hpn_le_R⟩,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le_K⟩, hz_eq⟩⟩
    have hcard_img : (img.card : ℝ) ≤ 60 * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ) + 1) := by
      have h1 : img.card ≤ (qPrimaryBall R).card * K := by
        calc img.card ≤ ∑ p ∈ qPrimaryBall R, ((Finset.Icc 2 K).image fun k => toPrimary (p ^ k)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ qPrimaryBall R, (Finset.Icc 2 K).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _p ∈ qPrimaryBall R, K := Finset.sum_le_sum fun _ _ => by simp
          _ = (qPrimaryBall R).card * K := by simp
      have hcard_R : ((qPrimaryBall R).card : ℝ) ≤ 60 * Real.sqrt (X : ℝ) := by
        by_cases hR0 : R = 0
        · rw [hR0, qPrimaryBall_zero]; simp
        · calc ((qPrimaryBall R).card : ℝ) ≤ 60 * (R : ℝ) := card_qPrimaryBall_le_linear (Nat.pos_of_ne_zero hR0)
            _ ≤ 60 * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by norm_num)
      have hK_le : (K : ℝ) ≤ 2 * Real.log (X : ℝ) + 1 := by
        dsimp [K]; push_cast
        have h2log : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) h2log
        rw [Real.log_pow] at hlog
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.exp_one_lt_d9
          have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
          have hl := Real.log_le_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at hl
        nlinarith only [hlog, hlog2_ge, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
      have h1r : (img.card : ℝ) ≤ ((qPrimaryBall R).card : ℝ) * (K : ℝ) := by exact_mod_cast h1
      exact h1r.trans (mul_le_mul hcard_R hK_le (Nat.cast_nonneg _) (by positivity))
    calc ∑ x ∈ S, qLambda x
        ≤ ∑ _x ∈ S, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
          rcases mem_qPrimaryBall.mp hzB with ⟨hzp, hzn⟩
          have hgn_pos : (0 : ℝ) < (qnorm z : ℝ) := by exact_mod_cast (qnorm_pos_iff z).mpr hzp.ne_zero
          exact (qLambda_le_log_qnorm hzp.ne_zero).trans (Real.log_le_log hgn_pos (by exact_mod_cast hzn))
      _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
      _ ≤ (img.card : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS_sub) hlogX_pos.le
      _ ≤ (60 * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ) + 1)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_img hlogX_pos.le
      _ ≤ 120 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 := by
          have hnn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
          nlinarith only [hnn, hlogX_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev_log : ∀ᶠ x : ℝ in atTop,
      (Real.log x + 1) ^ 2 ≤ x ^ (1 / 4 : ℝ) ∧ C / (Real.log x) ^ 2 ≤ 1 / 16 ∧ 120 ≤ (1 / 16 : ℝ) * x ^ (1 / 4 : ℝ) := by
    have h2 : ∀ᶠ x : ℝ in atTop, C / (Real.log x) ^ 2 ≤ 1 / 16 := by
      filter_upwards [eventually_gt_atTop (Real.exp (Real.sqrt (16 * C) + 1))] with x hx
      have hlog : Real.sqrt (16 * C) + 1 < Real.log x := by
        have := Real.log_lt_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
      have hlog_pos : 0 < Real.log x := by linarith only [hlog, Real.sqrt_nonneg (16 * C)]
      have hsq : 16 * C ≤ (Real.log x) ^ 2 := by
        have h1 : Real.sqrt (16 * C) ^ 2 = 16 * C := Real.sq_sqrt (by positivity)
        have h2 : 0 ≤ Real.sqrt (16 * C) := Real.sqrt_nonneg _
        nlinarith only [h1, h2, hlog]
      rw [div_le_iff₀ (by positivity)]
      linarith only [hsq]
    have h3 : ∀ᶠ x : ℝ in atTop, 120 ≤ (1 / 16 : ℝ) * x ^ (1 / 4 : ℝ) := by
      filter_upwards [eventually_ge_atTop ((1920 : ℝ) ^ 4)] with x hx
      have h1 : (1920 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (1920 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this; exact this
      linarith only [h1]
    filter_upwards [OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_ge_atTop (Real.exp 3), h2, h3] with x hx1 hx2 hx3 hx4
    have hlog3 : 3 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 3) hx2; rwa [Real.log_exp] at this
    have hsq3 : (Real.log x + 1) ^ 2 ≤ (Real.log x) ^ 3 := by
      nlinarith only [hlog3]
    refine ⟨hsq3.trans (by simpa [Real.rpow_natCast] using hx1), hx3, hx4⟩
  rw [Filter.eventually_atTop] at hev_log
  obtain ⟨X₀, hX₀⟩ := hev_log
  let J₀ : ℕ := max 4 (Nat.log 2 (⌈max X₀ 2⌉₊ + 1) + 2)
  have hshell : ∀ j : ℕ, J₀ ≤ j →
      (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
        ∑ p ∈ qPrimaryPrimes (2 ^ (j + 1)) \ qPrimaryPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) := by
    intro j hj
    have hj4 : 4 ≤ j := le_trans (le_max_left _ _) hj
    have h2j_ge2 : 2 ≤ 2 ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2j1_ge2 : 2 ≤ 2 ^ (j + 1) := by omega
    have h2j_ge_X0 : X₀ ≤ ((2 ^ j : ℕ) : ℝ) := by
      have h1 : Nat.log 2 (⌈max X₀ 2⌉₊ + 1) + 1 < j := by
        have := le_trans (le_max_right _ _) hj; omega
      have h2 : ⌈max X₀ 2⌉₊ + 1 < 2 ^ j :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : (⌈max X₀ 2⌉₊ : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈max X₀ 2⌉₊ ≤ 2 ^ j)
      exact (le_max_left X₀ 2).trans ((Nat.le_ceil _).trans h3)
    have h2j1_ge_X0 : X₀ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
      refine h2j_ge_X0.trans ?_
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ j + 1))
    have hup : ∑ p ∈ qPrimaryPrimes (2 ^ j), Real.log (qnorm p : ℝ) ≤ (17 / 16 : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
      have hpit := (abs_le.mp (hPIT (2 ^ j) h2j_ge2)).2
      have hsub : qPrimaryPrimes (2 ^ j) ⊆ qPrimaryBall (2 ^ j) := fun p hp =>
        mem_qPrimaryBall.mpr ⟨(mem_qPrimaryPrimes.mp hp).1, (mem_qPrimaryPrimes.mp hp).2.2⟩
      have hprim_le : ∑ p ∈ qPrimaryPrimes (2 ^ j), Real.log (qnorm p : ℝ) ≤
          ∑ x ∈ qPrimaryBall (2 ^ j), qLambda x := by
        have h1 : ∑ p ∈ qPrimaryPrimes (2 ^ j), Real.log (qnorm p : ℝ) =
            ∑ p ∈ qPrimaryPrimes (2 ^ j), qLambda p :=
          Finset.sum_congr rfl fun p hp => (qLambda_prime (mem_qPrimaryPrimes.mp hp).2.1).symm
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => qLambda_nonneg x
      have hc := (hX₀ _ h2j_ge_X0).2.1
      have hdiv : C * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2 ≤ (1 / 16 : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
        rw [show C * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2 =
          (C / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2) * ((2 ^ j : ℕ) : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      rw [Real.rpow_two] at hpit
      linarith only [hprim_le, hpit, hdiv]
    have hlo : (7 / 8 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
        ∑ p ∈ qPrimaryPrimes (2 ^ (j + 1)), Real.log (qnorm p : ℝ) := by
      have hpit := (abs_le.mp (hPIT (2 ^ (j + 1)) h2j1_ge2)).1
      rw [Real.rpow_two] at hpit
      obtain ⟨hlog_le, hc, h120⟩ := hX₀ _ h2j1_ge_X0
      have hpos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hdiv : C * ((2 ^ (j + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 ≤
          (1 / 16 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
        rw [show C * ((2 ^ (j + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 =
          (C / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2) * ((2 ^ (j + 1) : ℕ) : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hc hpos.le
      have hpow := hpow_le (2 ^ (j + 1)) h2j1_ge2
      have hpow2 : 120 * Real.sqrt ((2 ^ (j + 1) : ℕ) : ℝ) * (Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1) ^ 2 ≤
          (1 / 16 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
        set y : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ)
        have hcomb : Real.sqrt y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) = y := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
          norm_num
        calc 120 * Real.sqrt y * (Real.log y + 1) ^ 2
            ≤ ((1 / 16 : ℝ) * y ^ (1 / 4 : ℝ)) * Real.sqrt y * y ^ (1 / 4 : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_right h120 (Real.sqrt_nonneg y)
              exact mul_le_mul h1 hlog_le (sq_nonneg _) (by positivity)
          _ = (1 / 16 : ℝ) * (Real.sqrt y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ))) := by ring
          _ = (1 / 16 : ℝ) * y := by rw [hcomb]
      linarith only [hpit, hdiv, hpow, hpow2]
    have hsub_p : qPrimaryPrimes (2 ^ j) ⊆ qPrimaryPrimes (2 ^ (j + 1)) := fun p hp =>
      mem_qPrimaryPrimes.mpr ⟨(mem_qPrimaryPrimes.mp hp).1, (mem_qPrimaryPrimes.mp hp).2.1,
        (mem_qPrimaryPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    have hdiff_sum : (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤
        ∑ p ∈ qPrimaryPrimes (2 ^ (j + 1)) \ qPrimaryPrimes (2 ^ j), Real.log (qnorm p : ℝ) := by
      have hadd := Finset.sum_sdiff hsub_p (f := fun p => Real.log (qnorm p : ℝ))
      have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      linarith only [hadd, hlo, hup, h2j1_eq]
    have hterm_le : ∀ p ∈ qPrimaryPrimes (2 ^ (j + 1)) \ qPrimaryPrimes (2 ^ j),
        Real.log (qnorm p : ℝ) ≤ (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) *
          ((1 : ℝ) / (qnorm p : ℝ)) := by
      intro p hp
      have hp1 := mem_qPrimaryPrimes.mp (Finset.mem_sdiff.mp hp).1
      have hgn_pos : (0 : ℝ) < (qnorm p : ℝ) := by exact_mod_cast (qnorm_pos_iff p).mpr hp1.1.ne_zero
      have hgn_le : (qnorm p : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hp1.2.2
      have hlog_le : Real.log (qnorm p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (qnorm p : ℝ) ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := Real.log_le_log hgn_pos hgn_le
          _ = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
      have h1_le : (1 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) / (qnorm p : ℝ) := (one_le_div hgn_pos).mpr hgn_le
      calc Real.log (qnorm p : ℝ)
          ≤ (((j + 1 : ℕ) : ℝ) * Real.log 2) * 1 := by linarith only [hlog_le]
        _ ≤ (((j + 1 : ℕ) : ℝ) * Real.log 2) * (((2 ^ (j + 1) : ℕ) : ℝ) / (qnorm p : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) * ((1 : ℝ) / (qnorm p : ℝ)) := by ring
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum_le
    have hcomb := hdiff_sum.trans hsum_le
    have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2) := by positivity
    have hcomb' : (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) /
        (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) ≤
        ∑ p ∈ qPrimaryPrimes (2 ^ (j + 1)) \ qPrimaryPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) :=
      (div_le_iff₀' hden_pos).mpr hcomb
    refine le_trans ?_ hcomb'
    rw [h2j1_eq]
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    field_simp [h2j_pos.ne', hj1_pos.ne', hlog2_pos.ne']
    linarith only
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at hdiv
  obtain ⟨N, hN⟩ := hdiv (4 * Real.log 2 * max B 0 + ∑ k ∈ Finset.range J₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  let M : ℕ := max N J₀
  refine ⟨2 ^ (M + 1), by
    have : 2 ^ 1 ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega, ?_⟩
  have hsum_shells : ∑ j ∈ Finset.Ico J₀ M,
      ∑ p ∈ qPrimaryPrimes (2 ^ (j + 1)) \ qPrimaryPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) ≤
      ∑ p ∈ qPrimaryPrimes (2 ^ (M + 1)), (1 : ℝ) / (qnorm p : ℝ) := by
    have htele : ∀ K : ℕ, J₀ ≤ K →
        ∑ j ∈ Finset.Ico J₀ K,
          ∑ p ∈ qPrimaryPrimes (2 ^ (j + 1)) \ qPrimaryPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) =
        (∑ p ∈ qPrimaryPrimes (2 ^ K), (1 : ℝ) / (qnorm p : ℝ)) -
          (∑ p ∈ qPrimaryPrimes (2 ^ J₀), (1 : ℝ) / (qnorm p : ℝ)) := by
      intro K hK
      induction K with
      | zero =>
        have h0 : J₀ = 0 := by omega
        rw [h0]; simp
      | succ k ih =>
        by_cases hjk : J₀ ≤ k
        · rw [Finset.sum_Ico_succ_top hjk, ih hjk]
          have hsub : qPrimaryPrimes (2 ^ k) ⊆ qPrimaryPrimes (2 ^ (k + 1)) := fun p hp =>
            mem_qPrimaryPrimes.mpr ⟨(mem_qPrimaryPrimes.mp hp).1, (mem_qPrimaryPrimes.mp hp).2.1,
              (mem_qPrimaryPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
          have hs := Finset.sum_sdiff hsub (f := fun p => (1 : ℝ) / (qnorm p : ℝ))
          linarith only [hs]
        · have heq : J₀ = k + 1 := by omega
          rw [heq]; simp
    rw [htele M (le_max_right _ _)]
    have hnn : 0 ≤ ∑ p ∈ qPrimaryPrimes (2 ^ J₀), (1 : ℝ) / (qnorm p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsubM : qPrimaryPrimes (2 ^ M) ⊆ qPrimaryPrimes (2 ^ (M + 1)) := fun p hp =>
      mem_qPrimaryPrimes.mpr ⟨(mem_qPrimaryPrimes.mp hp).1, (mem_qPrimaryPrimes.mp hp).2.1,
        (mem_qPrimaryPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsubM (f := fun p => (1 : ℝ) / (qnorm p : ℝ))
      fun _ _ _ => by positivity
    linarith only [hnn, hmono]
  have hharm : B ≤ ∑ j ∈ Finset.Ico J₀ M, (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range J₀, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ (le_max_right N J₀)).symm
    have hM_ge := hN M (le_max_left N J₀)
    have hM_ge' : 4 * Real.log 2 * max B 0 + ∑ k ∈ Finset.range J₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hM_ge
    have hIco_ge : 4 * Real.log 2 * max B 0 ≤ ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      linarith only [hM_ge', hsplit]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (1 / (4 * Real.log 2)) * (4 * Real.log 2 * max B 0) := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / (4 * Real.log 2)) * ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hIco_ge (by positivity)
  calc B ≤ ∑ j ∈ Finset.Ico J₀ M, (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) := hharm
    _ ≤ ∑ j ∈ Finset.Ico J₀ M,
          ∑ p ∈ qPrimaryPrimes (2 ^ (j + 1)) \ qPrimaryPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) :=
        Finset.sum_le_sum fun j hj => hshell j (Finset.mem_Ico.mp hj).1
    _ ≤ ∑ p ∈ qPrimaryPrimes (2 ^ (M + 1)), (1 : ℝ) / (qnorm p : ℝ) := hsum_shells

open scoped ComplexOrder in
/-- Exponential Taylor-coefficient positivity transfer around `s = 2`. -/
lemma signedTaylorCoeff_exp_ge {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 2)
    (hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n G 2) :
    (1 ≤ (Complex.exp (G 2)).re ∧ (Complex.exp (G 2)).im = 0) ∧
    (∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (fun s => Complex.exp (G s)) 2) ∧
    (∀ n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff G n ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (G s)) n) := by
  let F : ℂ → ℂ := fun s => Complex.exp (G s)
  have hG2_nn : 0 ≤ (G 2).re ∧ (G 2).im = 0 := by
    have h0 := hG_nn 0
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at h0
    have h0' := Complex.nonneg_iff.1 h0
    exact ⟨h0'.1, h0'.2.symm⟩
  have hF2 : 1 ≤ (F 2).re ∧ (F 2).im = 0 := by
    dsimp [F]
    rw [Complex.exp_re, Complex.exp_im, hG2_nn.2, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    exact ⟨Real.one_le_exp hG2_nn.1, rfl⟩
  have hderiv_ev : deriv F =ᶠ[𝓝 (2 : ℂ)] fun s => deriv G s * F s := by
    filter_upwards [hG.eventually_analyticAt] with s hs
    have hd : HasDerivAt F (Complex.exp (G s) * deriv G s) s :=
      hs.differentiableAt.hasDerivAt.cexp
    rw [hd.deriv]; dsimp [F]; ring
  have hF_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        simp only [pow_zero, one_mul, iteratedDeriv_zero]
        exact Complex.nonneg_iff.2 ⟨by linarith only [hF2.1], hF2.2.symm⟩
      | succ m =>
        rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
        have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
        have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
        change 0 ≤ (-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2
        rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum]
        refine Finset.sum_nonneg fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
          rw [← pow_add]; congr 1; omega
        have hterm : (-1 : ℂ) ^ (m + 1) *
            ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
            (m.choose i : ℂ) *
              ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
              ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
          rw [hpow, ← iteratedDeriv_succ']; ring
        rw [hterm]
        have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
          Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
        exact mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (ih (m - i) (by omega))
  refine ⟨hF2, hF_nn, fun n => ?_⟩
  cases n with
  | zero =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [Complex.exp_re, hG2_nn.2, Real.cos_zero, mul_one]
    linarith only [Real.add_one_le_exp (G 2).re]
  | succ m =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ)⁻¹ := by positivity
    have hre_eq : ∀ H : ℂ → ℂ,
        (((-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2)).re =
        (((m + 1).factorial : ℝ)⁻¹) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2).re := by
      intro H
      have : (-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2 =
          ((((m + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre_eq G, hre_eq F]
    refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
    have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
    have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
    change ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re ≤
      ((-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2).re
    rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum, Complex.re_sum]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    have hterm_nn : ∀ i ∈ Finset.range (m + 1),
        0 ≤ ((-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2)).re := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
        rw [← pow_add]; congr 1; omega
      have hterm : (-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
          (m.choose i : ℂ) *
            ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
            ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
        rw [hpow, ← iteratedDeriv_succ']; ring
      rw [hterm]
      have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
        Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
      exact (Complex.nonneg_iff.1 (mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (hF_nn (m - i)))).1
    have hsingle := Finset.single_le_sum hterm_nn hmem
    refine le_trans ?_ hsingle
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      ← iteratedDeriv_succ']
    have hreG : (0 : ℝ) ≤ ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).1
    have himG : ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).im = 0 :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).2.symm
    have hmul_eq : ((-1 : ℂ) ^ (m + 1) * (iteratedDeriv (m + 1) G 2 * F 2)).re =
        ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re * (F 2).re := by
      rw [← mul_assoc, Complex.mul_re, himG, hF2.2, mul_zero, sub_zero]
    rw [hmul_eq]
    nlinarith only [hreG, hF2.1]

open scoped ComplexOrder in
private lemma finite_sum_le_signedTaylorCoeff_LSeries {b : ℕ → ℂ}
    (hb : ∀ n, 0 ≤ b n) (hc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (m : ℕ) (S : Finset ℕ) (hS0 : 0 ∉ S) :
    ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2) ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m := by
  have hc2 : LSeries.abscissaOfAbsConv b < (2 : ℂ).re := by simpa using hc
  unfold OAI.LargePrimeGaps.signedTaylorCoeff
  rw [LSeries_iteratedDeriv m hc2]
  have hsign : (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2) =
      (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by
    have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[m] b) 2) := by ring
      _ = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by rw [h1, one_mul]; push_cast; ring
  rw [hsign, Complex.re_ofReal_mul]
  have hs_log : LSeriesSummable (LSeries.logMul^[m] b) 2 := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact hc2
  rw [LSeries, Complex.re_tsum hs_log]
  have hterm_re : ∀ n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re =
      if n = 0 then 0 else (b n).re * (Real.log (n : ℝ)) ^ m / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, ite_eq_right hn]
      have hiter : ∀ k : ℕ, (LSeries.logMul^[k] b) n = (((Real.log (n : ℝ)) ^ k : ℝ) : ℂ) * b n := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', LSeries.logMul, ih,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
          push_cast; ring
      have hb_im : (b n).im = 0 := (Complex.nonneg_iff.1 (hb n)).2.symm
      have hb_real : b n = ((b n).re : ℂ) := Complex.ext rfl (by simp [hb_im])
      have hpow2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hiter m, hb_real, hpow2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [Complex.ofReal_re]
      ring
  have hsum_le : ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re ≤
      ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
    refine (Complex.reCLM.hasSum hs_log.hasSum).summable.sum_le_tsum S fun n _ => ?_
    rw [hterm_re n]
    split_ifs with hn
    · exact le_rfl
    · have hb_re : 0 ≤ (b n).re := (Complex.nonneg_iff.1 (hb n)).1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
      positivity
  calc ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)
      = (m.factorial : ℝ)⁻¹ * ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := fun h => hS0 (h ▸ hn)
        rw [hterm_re n, ite_eq_right hn0]
        field_simp
    _ ≤ (m.factorial : ℝ)⁻¹ * ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M => ∑ i ∈ S, f i M) atTop (𝓝 (∑ i ∈ S, l i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma quadratic_LSeries_divergence_contradiction {d : QGold} (hd : d ≠ 0)
    {χ : QChar d} (heps : qCharEval χ epsUnit = 1) (hχ2 : χ ^ 2 = 1) (Mbound : ℝ)
    (hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (qLogCoeff (1 : QChar 1) 0 n + qLogCoeff χ 0 n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Mbound) :
    False := by
  let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) 0 n + qLogCoeff χ 0 n
  obtain ⟨L, _hL2, hL_ge⟩ := qgold_primes_inv_sum_unbounded (2 * |Mbound| + 10)
  let S : Finset ℕ := (qPrimaryPrimes L).image (fun p => (qnorm p) ^ 2)
  have hS0 : 0 ∉ S := by
    simp only [S, Finset.mem_image, not_exists, not_and]
    intro p hp h0
    have h4 : 4 ≤ qnorm p := four_le_qnorm_of_prime (mem_qPrimaryPrimes.mp hp).2.1
    nlinarith only [h4, h0]
  have hlower : (1 / 2 : ℝ) * ∑ p ∈ qPrimaryPrimes L, (1 : ℝ) / (qnorm p : ℝ) ≤
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := qPrimaryPrimes L) (t := S)
      (g := fun p => (qnorm p) ^ 2) (fun p hp => Finset.mem_image_of_mem _ hp)
      (f := fun p => (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)))
    rw [← hfib]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_image.mp hn with ⟨p0, hp0, rfl⟩
    have hp0_ge4 : 4 ≤ qnorm p0 := four_le_qnorm_of_prime (mem_qPrimaryPrimes.mp hp0).2.1
    have hn_not_le1 : ¬ (qnorm p0) ^ 2 ≤ 1 := by nlinarith only [hp0_ge4]
    have hgn_pos : (0 : ℝ) < qnorm p0 := by exact_mod_cast (by omega : 0 < qnorm p0)
    have hpow_half : (((qnorm p0) ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (1 : ℝ) / (qnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hgn_pos.le, one_div]
    rw [hpow_half]
    have hfib_eq : ∑ p ∈ (qPrimaryPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)) =
        (((qPrimaryPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2)).card : ℝ) *
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p0 : ℝ)) := by
      have hcongr : ∀ p ∈ (qPrimaryPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)) = (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p0 : ℝ)) := by
        intro p hp
        have hsq : (qnorm p) ^ 2 = (qnorm p0) ^ 2 := (Finset.mem_filter.mp hp).2
        have heq : qnorm p = qnorm p0 := by nlinarith only [hsq]
        rw [heq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hfib_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hlog_pos : 0 < Real.log (qnorm p0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < qnorm p0))
    have hlog_sq : Real.log (((qnorm p0) ^ 2 : ℕ) : ℝ) = 2 * Real.log (qnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hb_re_eq : (b ((qnorm p0) ^ 2)).re =
        (∑ z ∈ qPrimaryNormSet ((qnorm p0) ^ 2), qLambda z * (1 + (qCharEval χ z).re)) /
          (2 * Real.log (qnorm p0 : ℝ)) := by
      have hb_eq : b ((qnorm p0) ^ 2) =
          (qPrimeCoeff (1 : QChar 1) 0 ((qnorm p0) ^ 2) + qPrimeCoeff χ 0 ((qnorm p0) ^ 2)) /
            ((Real.log (((qnorm p0) ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        dsimp only [b, qLogCoeff]
        simp only [ite_eq_right hn_not_le1]
        rw [← add_div]
      rw [hb_eq]
      unfold qPrimeCoeff
      rw [← Finset.sum_add_distrib, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, Complex.re_sum, hlog_sq, ← div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have hztp := (mem_qPrimaryNormSet.mp hz).1.isTP
      have h1 : psiChar (1 : QChar 1) 0 z = 1 := by
        rw [psiChar_one_zero one_ne_zero hztp, ite_eq_left isCoprime_one_right]
      rw [h1, mul_one, psiChar_zero_of_eps_one hd heps hztp, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hb_re_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (qnorm p0 : ℝ))]
    let T := (qPrimaryPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2)
    let Timg := T.image (fun p => toPrimary (p ^ 2))
    have hTimg_sub : Timg ⊆ qPrimaryNormSet ((qnorm p0) ^ 2) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      have hpp := mem_qPrimaryPrimes.mp (Finset.mem_filter.mp hp).1
      refine mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary (pow_ne_zero 2 hpp.2.1.ne_zero), ?_⟩
      rw [qnorm_toPrimary, qnorm_pow, (Finset.mem_filter.mp hp).2]
    have hTimg_inj : Set.InjOn (fun p => toPrimary (p ^ 2)) (T : Set QGold) := by
      intro p1 hp1 p2 hp2 heq
      have hpp1 := mem_qPrimaryPrimes.mp (Finset.mem_filter.mp hp1).1
      have hpp2 := mem_qPrimaryPrimes.mp (Finset.mem_filter.mp hp2).1
      have hv1 : qVal (toPrimary (p1 ^ 2)) p1 = 2 := by
        rw [qVal_toPrimary (pow_ne_zero 2 hpp1.2.1.ne_zero) hpp1.2.1,
          qVal_pow hpp1.2.1.ne_zero hpp1.2.1, qVal_self_of_prime hpp1.2.1, mul_one]
      have hv2 : qVal (toPrimary (p2 ^ 2)) p1 = 2 := by dsimp only at heq; rw [← heq, hv1]
      by_contra hne
      rw [qVal_toPrimary (pow_ne_zero 2 hpp2.2.1.ne_zero) hpp1.2.1,
        qVal_pow hpp2.2.1.ne_zero hpp1.2.1,
        qVal_prime_of_ne hpp2.1 hpp2.2.1 hpp1.1 hpp1.2.1 (Ne.symm hne), mul_zero] at hv2
      omega
    have hterm_nn : ∀ z ∈ qPrimaryNormSet ((qnorm p0) ^ 2),
        0 ≤ qLambda z * (1 + (qCharEval χ z).re) := by
      intro z _
      have hre : 0 ≤ 1 + (qCharEval χ z).re := by
        unfold qCharEval
        rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (qModMk d z) with h | h | h <;> simp [h]
      exact mul_nonneg (qLambda_nonneg z) hre
    calc (T.card : ℝ) * (1 / 2 : ℝ) * (2 * Real.log (qnorm p0 : ℝ))
        = (T.card : ℝ) * Real.log (qnorm p0 : ℝ) := by ring
      _ = ∑ _p ∈ T, Real.log (qnorm p0 : ℝ) := by simp
      _ ≤ ∑ p ∈ T, qLambda (toPrimary (p ^ 2)) * (1 + (qCharEval χ (toPrimary (p ^ 2))).re) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := mem_qPrimaryPrimes.mp (Finset.mem_filter.mp hp).1
          have hsq : (qnorm p) ^ 2 = (qnorm p0) ^ 2 := (Finset.mem_filter.mp hp).2
          have hgn_eq : qnorm p = qnorm p0 := by nlinarith only [hsq]
          rw [qLambda_of_associated (toPrimary_associated _), qLambda_prime_pow hpp.2.1 (by norm_num), hgn_eq]
          have hval : 0 ≤ (qCharEval χ (toPrimary (p ^ 2))).re := by
            have htp : IsTP (p ^ 2) := by rw [sq]; exact hpp.1.isTP.mul hpp.1.isTP
            have h1 := psiChar_toPrimary_of_isTP hd χ 0 htp
            rw [psiChar_zero_of_eps_one hd heps (toPrimary_isPrimary (pow_ne_zero 2 hpp.2.1.ne_zero)).isTP,
              psiChar_zero_of_eps_one hd heps htp] at h1
            rw [h1, sq, qCharEval_mul]
            unfold qCharEval
            rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (qModMk d p) with h | h | h <;> simp [h]
          nlinarith only [hlog_pos, hval]
      _ = ∑ z ∈ Timg, qLambda z * (1 + (qCharEval χ z).re) := by
          dsimp only [Timg]
          exact (Finset.sum_image (f := fun z => qLambda z * (1 + (qCharEval χ z).re)) hTimg_inj).symm
      _ ≤ ∑ z ∈ qPrimaryNormSet ((qnorm p0) ^ 2), qLambda z * (1 + (qCharEval χ z).re) :=
          Finset.sum_le_sum_of_subset_of_nonneg hTimg_sub fun z hz _ => hterm_nn z hz
  have hfinal := hlower.trans (hS_bound S hS0)
  have habs_le : Mbound ≤ |Mbound| := le_abs_self _
  linarith only [hfinal, hL_ge, habs_le]

set_option maxHeartbeats 600000 in
/-- Nonvanishing at `s = 1` for every nonprincipal quadratic character `χ` with `χ(epsUnit) = 1`. -/
theorem qLFunction_ne_zero_at_one_of_quadratic {d : QGold} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) (hχ2 : χ ^ 2 = 1) :
    qLFunction χ 0 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext, hLext_diff, hLext_eq⟩ := exists_qLFunction_analytic_pos_re hd hχ heps
  have hLext1 : Lext 1 = 0 := by rw [hLext_eq 1 (by norm_num), hzero]
  let P : ℂ → ℂ := fun s => chi5.LFunction s * Lext s
  have hP_diff : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi5_ne_one).differentiableOn.mul hLext_diff
  have hP1 : P 1 = 0 := by simp [P, hLext1]
  let F : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct P
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} :=
    OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn hP_diff
  have hF_eq : ∀ s : ℂ, 1 < s.re → F s = qZeta s * qLFunction χ 0 s := by
    intro s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show F s = riemannZeta s * P s - P 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hP1, zero_div, sub_zero]
    dsimp [P, qZeta]
    rw [hLext_eq s (by linarith only [hs])]; ring
  let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) 0 n + qLogCoeff χ 0 n
  open scoped ComplexOrder in
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := by
    intro n
    dsimp [b, qLogCoeff]
    split_ifs with hn
    · simp
    · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [← add_div]
      unfold qPrimeCoeff
      rw [← Finset.sum_add_distrib]
      have hsum_nn : 0 ≤ ∑ z ∈ qPrimaryNormSet n,
          ((qLambda z : ℂ) * psiChar (1 : QChar 1) 0 z + (qLambda z : ℂ) * psiChar χ 0 z) := by
        refine Finset.sum_nonneg fun z hz => ?_
        have hztp := (mem_qPrimaryNormSet.mp hz).1.isTP
        have h1 : psiChar (1 : QChar 1) 0 z = 1 := by
          rw [psiChar_one_zero one_ne_zero hztp, ite_eq_left isCoprime_one_right]
        rw [h1, mul_one, psiChar_zero_of_eps_one hd heps hztp,
          show (qLambda z : ℂ) + (qLambda z : ℂ) * qCharEval χ z =
            (qLambda z : ℂ) * (1 + qCharEval χ z) by ring]
        have hval_re : 0 ≤ (1 + qCharEval χ z).re ∧ (1 + qCharEval χ z).im = 0 := by
          unfold qCharEval
          rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (qModMk d z) with h | h | h <;> simp [h]
        have hlam : 0 ≤ qLambda z := qLambda_nonneg z
        exact Complex.nonneg_iff.2 ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact mul_nonneg hlam hval_re.1,
          by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, hval_re.2, mul_zero, add_zero]⟩
      have hden_pos : 0 ≤ ((Real.log (n : ℝ) : ℂ)⁻¹) := by
        rw [← Complex.ofReal_inv]
        exact Complex.nonneg_iff.2 ⟨by rw [Complex.ofReal_re]; positivity,
          by rw [Complex.ofReal_im]⟩
      rw [div_eq_mul_inv]
      exact mul_nonneg hsum_nn hden_pos
  have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
    have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
      exact (LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) 0 (s := s) hs).add
        (LSeriesSummable_qLogCoeff hd χ 0 (s := s) hs)
    exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    rw [hF_eq s hs, ← LSeries_qRepCount_eq_qZeta hs,
      show (fun n => (qRepCount n : ℂ)) = qDirCoeff (1 : QChar 1) 0 from
        funext fun n => (qDirCoeff_one_zero_modOne n).symm,
      qLFunction_eq_LSeries hd χ 0 hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff one_ne_zero (1 : QChar 1) 0 hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff hd χ 0 hs, ← Complex.exp_add]
    congr 1
    exact (LSeries_add (LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) 0 hs)
      (LSeriesSummable_qLogCoeff hd χ 0 hs)).symm
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact quadratic_LSeries_divergence_contradiction hd heps hχ2 (F ((2 - 3 / 2 : ℝ) : ℂ)).re hS_bound

end

end QGold5Mitsui
