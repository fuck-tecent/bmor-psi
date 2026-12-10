import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Unfolding
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.PoincareL2

/-!
# Norm bounds for finite combinations of Poincare series (blueprint 3.17)

* bilinear_norms Theorem B.1 (S2): `norm_sq_comb_le`, `norm_sq_Ucomb_le`, `norm_sq_PL2comb_le`.
* assembly Lemma 3.3 (difference bound): `norm_sq_Udiff_explicit`, `norm_sq_Udiff_le`,
  `norm_sq_PL2diff_le`.

The coset majorant (B.1 step 6) is taken as the hypothesis
`cosetMajorantStatement κ (25 / κ)`. The proof avoids duality and division by the norm:
with `G` the combination itself, `‖G‖² = ⟪G, G⟫` is unfolded term by term, each term is
bounded by a weighted AM-GM inequality, Bessel and the refolding bound give
`‖G‖² ≤ (K/2) P + (1/2) ‖G‖²` with `K = 25/κ`, hence `‖G‖² ≤ K P`.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## Elementary real lemmas -/

theorem nr_exp (x : ℝ) : ‖((Real.exp x : ℝ) : ℂ)‖ = Real.exp x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le]

theorem rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

theorem rpow_sq_mul_sq {y : ℝ} (hy : 0 < y) (a : ℝ) : (y ^ a) ^ 2 * y ^ 2 = y ^ (2 * a + 2) := by
  rw [rpow_sq_eq hy.le, ← Real.rpow_two y, ← Real.rpow_add hy]

theorem exp_sq_eq (m y : ℝ) :
    Real.exp (-2 * Real.pi * m * y) ^ 2 = Real.exp (-(4 * Real.pi * m * y)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem rpow_div_wt_le {y : ℝ} (hy : 0 < y) {κ : ℝ} (p : ℝ) :
    y ^ p / min 1 y ^ (1 + κ) ≤ y ^ (p - (1 + κ)) + y ^ p := by
  rcases le_or_gt y 1 with h | h
  · rw [min_eq_right h, ← Real.rpow_sub hy]
    have : 0 ≤ y ^ p := by positivity
    linarith
  · rw [min_eq_left h.le, Real.one_rpow, div_one]
    have : 0 ≤ y ^ (p - (1 + κ)) := by positivity
    linarith

theorem amgm_w {K h c y w : ℝ} (hK : 0 < K) (hy : 0 < y) (hw : 0 < w) :
    h * c ≤ K / 2 * (h ^ 2 * y ^ 2 / w) + 1 / (2 * K) * (w / y ^ 2 * c ^ 2) := by
  have hy2 : 0 < y ^ 2 := by positivity
  have key : K / 2 * (h ^ 2 * y ^ 2 / w) + 1 / (2 * K) * (w / y ^ 2 * c ^ 2) - h * c =
      (K * h * y ^ 2 - w * c) ^ 2 / (2 * K * w * y ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (K * h * y ^ 2 - w * c) ^ 2 / (2 * K * w * y ^ 2) := by positivity
  linarith

theorem log_sq_le {v : ℝ} (hv : 0 < v) :
    Real.log v ^ 2 ≤ 64 * (v ^ (1 / 4 : ℝ) + v ^ (-(1 / 4) : ℝ)) := by
  have hq : ∀ x : ℝ, 0 < x → 1 ≤ x → Real.log x ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
    intro x hx hx1
    have h1 := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 8)
    have h0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h2 : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
      rw [rpow_sq_eq hx.le]
      norm_num
    calc Real.log x ^ 2 ≤ (x ^ (1 / 8 : ℝ) / (1 / 8)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 64 * x ^ (1 / 4 : ℝ) := by rw [div_pow, h2]; ring
  rcases le_or_gt 1 v with h | h
  · have h3 := hq v hv h
    have : 0 ≤ v ^ (-(1 / 4) : ℝ) := by positivity
    linarith
  · have hi : 1 ≤ v⁻¹ := (one_le_inv₀ hv).2 h.le
    have h3 := hq v⁻¹ (inv_pos.2 hv) hi
    rw [Real.log_inv, neg_sq, Real.inv_rpow hv.le, ← Real.rpow_neg hv.le] at h3
    have : 0 ≤ v ^ (1 / 4 : ℝ) := by positivity
    linarith

theorem phase_le {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ‖((v : ℂ) ^ ((t : ℂ) * Complex.I)) - 1‖ ≤ |t| * |Real.log v| := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hv.ne'), ← Complex.ofReal_log hv.le]
  have e : (Real.log v : ℂ) * ((t : ℂ) * Complex.I) = Complex.I * ((t * Real.log v : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul]

/-! ## Gamma values -/

theorem Gamma_le_max {lo hi x : ℝ} (hlo : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    Real.Gamma x ≤ max (Real.Gamma lo) (Real.Gamma hi) :=
  Real.convexOn_Gamma.le_on_segment (Set.mem_Ioi.2 hlo) (Set.mem_Ioi.2 (by linarith))
    (by rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩)

theorem Gamma_le_one_of {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have := Gamma_le_max one_pos h1 h2
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at this
  exact this

theorem Gamma_half_le : Real.Gamma (1 / 2) ≤ 2 := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  have h2 : Real.Gamma (1 / 2 + 1) ≤ 1 := Gamma_le_one_of (by norm_num) (by norm_num)
  linarith

theorem Gamma_quarter_le : Real.Gamma (1 / 4) ≤ 4 := by
  have h := Real.Gamma_add_one (s := (1 / 4 : ℝ)) (by norm_num)
  have h2 : Real.Gamma (1 / 4 + 1) ≤ 1 := Gamma_le_one_of (by norm_num) (by norm_num)
  linarith

theorem Gamma_five : Real.Gamma 5 = 24 := by
  rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem Gamma_six : Real.Gamma 6 = 120 := by
  rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem Gamma_seven : Real.Gamma 7 = 720 := by
  rw [show (7 : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem Gamma_le_24 {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 :=
  (Gamma_le_max (by norm_num) h1 h2).trans
    (max_le (by linarith [Gamma_half_le]) (le_of_eq Gamma_five))

theorem Gamma_le_120 {x : ℝ} (h1 : 2 ≤ x) (h2 : x ≤ 6) : Real.Gamma x ≤ 120 :=
  (Gamma_le_max (by norm_num) h1 h2).trans
    (max_le (by rw [Real.Gamma_two]; norm_num) (le_of_eq Gamma_six))

theorem Gamma_le_720 {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 7) : Real.Gamma x ≤ 720 :=
  (Gamma_le_max (by norm_num) h1 h2).trans
    (max_le (by linarith [Gamma_quarter_le]) (le_of_eq Gamma_seven))

/-! ## Gamma integrals -/

theorem gint_integrable {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ => y ^ (b - 1) * Real.exp (-(r * y))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := b - 1) (p := 1) (b := r)
    (by linarith) one_pos hr
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

theorem gint_eq {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) * Real.exp (-(4 * Real.pi * m * y)) =
      (1 / (4 * Real.pi)) ^ b * Real.Gamma b * (m : ℝ) ^ (-b) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hb (by positivity : (0 : ℝ) < 4 * Real.pi * m)]
  rw [show (1 : ℝ) / (4 * Real.pi * m) = (1 / (4 * Real.pi)) * (m : ℝ)⁻¹ by ring]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hm0.le,
    ← Real.rpow_neg hm0.le]
  ring

theorem quarter_pi_le_one : 1 / (4 * Real.pi) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [Real.pi_gt_three]

/-- The weighted integral of B.1 step 5 (first factor), for one `m`. -/
theorem main_Im {σ κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (hσ1 : 3 / 2 ≤ σ) (hσ2 : σ ≤ 7 / 2)
    {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun y : ℝ => y ^ ((2 * σ - 2 - κ) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
        y ^ ((2 * σ - 1) - 1) * Real.exp (-(4 * Real.pi * m * y))) (Set.Ioi 0) ∧
    ∫ y in Set.Ioi (0 : ℝ), (y ^ ((2 * σ - 2 - κ) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
        y ^ ((2 * σ - 1) - 1) * Real.exp (-(4 * Real.pi * m * y)))
      ≤ 25 * (m : ℝ) ^ (-(2 * σ - 2 - κ)) := by
  have hr : (0 : ℝ) < 4 * Real.pi * m := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    positivity
  have ha1 : 0 < 2 * σ - 2 - κ := by linarith
  have ha2 : 0 < 2 * σ - 1 := by linarith
  have i1 := gint_integrable ha1 hr
  have i2 := gint_integrable ha2 hr
  refine ⟨Integrable.add i1 i2, ?_⟩
  rw [integral_add i1 i2, gint_eq ha1 hm, gint_eq ha2 hm]
  have hq0 : 0 < 1 / (4 * Real.pi) := by positivity
  have hq1 := quarter_pi_le_one
  have g1 : Real.Gamma (2 * σ - 2 - κ) ≤ 24 := Gamma_le_24 (by linarith) (by linarith)
  have g2 : Real.Gamma (2 * σ - 1) ≤ 120 := Gamma_le_120 (by linarith) (by linarith)
  have p1 : (1 / (4 * Real.pi)) ^ (2 * σ - 2 - κ) ≤ 1 := Real.rpow_le_one hq0.le hq1 ha1.le
  have p2 : (1 / (4 * Real.pi)) ^ (2 * σ - 1) ≤ (1 / (4 * Real.pi)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
  have p2' : (1 / (4 * Real.pi)) ^ (2 : ℝ) * 120 ≤ 1 := by
    rw [Real.rpow_two, div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have m1 : (m : ℝ) ^ (-(2 * σ - 1)) ≤ (m : ℝ) ^ (-(2 * σ - 2 - κ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
  have G1 : 0 ≤ Real.Gamma (2 * σ - 2 - κ) := (Real.Gamma_pos_of_pos ha1).le
  have G2 : 0 ≤ Real.Gamma (2 * σ - 1) := (Real.Gamma_pos_of_pos ha2).le
  have M1 : 0 ≤ (m : ℝ) ^ (-(2 * σ - 2 - κ)) := by positivity
  have M2 : 0 ≤ (m : ℝ) ^ (-(2 * σ - 1)) := by positivity
  have t1 : (1 / (4 * Real.pi)) ^ (2 * σ - 2 - κ) * Real.Gamma (2 * σ - 2 - κ) *
      (m : ℝ) ^ (-(2 * σ - 2 - κ)) ≤ 24 * (m : ℝ) ^ (-(2 * σ - 2 - κ)) := by
    have : (1 / (4 * Real.pi)) ^ (2 * σ - 2 - κ) * Real.Gamma (2 * σ - 2 - κ) ≤ 1 * 24 :=
      mul_le_mul p1 g1 G1 zero_le_one
    calc _ ≤ (1 * 24) * (m : ℝ) ^ (-(2 * σ - 2 - κ)) := mul_le_mul_of_nonneg_right this M1
      _ = _ := by ring
  have t2 : (1 / (4 * Real.pi)) ^ (2 * σ - 1) * Real.Gamma (2 * σ - 1) *
      (m : ℝ) ^ (-(2 * σ - 1)) ≤ (m : ℝ) ^ (-(2 * σ - 2 - κ)) := by
    have : (1 / (4 * Real.pi)) ^ (2 * σ - 1) * Real.Gamma (2 * σ - 1) ≤ 1 :=
      calc _ ≤ (1 / (4 * Real.pi)) ^ (2 : ℝ) * 120 := mul_le_mul p2 g2 G2 (by positivity)
        _ ≤ 1 := p2'
    calc _ ≤ 1 * (m : ℝ) ^ (-(2 * σ - 1)) := mul_le_mul_of_nonneg_right this M2
      _ ≤ _ := by rw [one_mul]; exact m1
  linarith

/-- The weighted integral of assembly Lemma 3.3, for one `m` (log weight bounded by
`64 ((my)^(1/4) + (my)^(-1/4))`). -/
theorem diff_Im {σ κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (hσ1 : 3 / 2 ≤ σ) (hσ2 : σ ≤ 7 / 2)
    {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun y : ℝ => (((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ)) *
        (y ^ ((2 * σ - 2 - κ) - 1) + y ^ ((2 * σ - 1) - 1)) *
        Real.exp (-(4 * Real.pi * m * y))) (Set.Ioi 0) ∧
    ∫ y in Set.Ioi (0 : ℝ), (((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ)) *
        (y ^ ((2 * σ - 2 - κ) - 1) + y ^ ((2 * σ - 1) - 1)) *
        Real.exp (-(4 * Real.pi * m * y))
      ≤ 2880 * (m : ℝ) ^ (-(2 * σ - 2 - κ)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hr : (0 : ℝ) < 4 * Real.pi * m := by positivity
  set a1 := 2 * σ - 2 - κ with ha1
  set a2 := 2 * σ - 1 with ha2
  have hEq : Set.EqOn
      (fun y : ℝ => (((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ)) *
        (y ^ (a1 - 1) + y ^ (a2 - 1)) * Real.exp (-(4 * Real.pi * m * y)))
      (fun y : ℝ => (m : ℝ) ^ (1 / 4 : ℝ) *
          (y ^ ((a1 + 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
            y ^ ((a2 + 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y))) +
        (m : ℝ) ^ (-(1 / 4) : ℝ) *
          (y ^ ((a1 - 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
            y ^ ((a2 - 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)))) (Set.Ioi 0) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    have k1 : y ^ ((a1 + 1 / 4) - 1) = y ^ (1 / 4 : ℝ) * y ^ (a1 - 1) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    have k2 : y ^ ((a2 + 1 / 4) - 1) = y ^ (1 / 4 : ℝ) * y ^ (a2 - 1) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    have k3 : y ^ ((a1 - 1 / 4) - 1) = y ^ (-(1 / 4) : ℝ) * y ^ (a1 - 1) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    have k4 : y ^ ((a2 - 1 / 4) - 1) = y ^ (-(1 / 4) : ℝ) * y ^ (a2 - 1) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    beta_reduce
    rw [Real.mul_rpow hm0.le hy0.le, Real.mul_rpow hm0.le hy0.le, k1, k2, k3, k4]
    ring
  have i1 := gint_integrable (b := a1 + 1 / 4) (by linarith) hr
  have i2 := gint_integrable (b := a2 + 1 / 4) (by linarith) hr
  have i3 := gint_integrable (b := a1 - 1 / 4) (by linarith) hr
  have i4 := gint_integrable (b := a2 - 1 / 4) (by linarith) hr
  have hF : IntegrableOn (fun y : ℝ => (m : ℝ) ^ (1 / 4 : ℝ) *
          (y ^ ((a1 + 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
            y ^ ((a2 + 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y))) +
        (m : ℝ) ^ (-(1 / 4) : ℝ) *
          (y ^ ((a1 - 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
            y ^ ((a2 - 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)))) (Set.Ioi 0) :=
    Integrable.add (Integrable.const_mul (Integrable.add i1 i2) _)
      (Integrable.const_mul (Integrable.add i3 i4) _)
  have j1 : IntegrableOn (fun y : ℝ => (m : ℝ) ^ (1 / 4 : ℝ) *
      (y ^ ((a1 + 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
        y ^ ((a2 + 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.add i1 i2) _
  have j2 : IntegrableOn (fun y : ℝ => (m : ℝ) ^ (-(1 / 4) : ℝ) *
      (y ^ ((a1 - 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
        y ^ ((a2 - 1 / 4) - 1) * Real.exp (-(4 * Real.pi * m * y)))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.add i3 i4) _
  refine ⟨hF.congr_fun hEq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_add i1 i2, integral_add i3 i4, gint_eq (b := a1 + 1 / 4) (by linarith) hm,
    gint_eq (b := a2 + 1 / 4) (by linarith) hm, gint_eq (b := a1 - 1 / 4) (by linarith) hm,
    gint_eq (b := a2 - 1 / 4) (by linarith) hm]
  have hq0 : 0 < 1 / (4 * Real.pi) := by positivity
  have hq1 := quarter_pi_le_one
  have cb : ∀ b : ℝ, 1 / 4 ≤ b → b ≤ 7 →
      (1 / (4 * Real.pi)) ^ b * Real.Gamma b ≤ 720 ∧ 0 ≤ (1 / (4 * Real.pi)) ^ b * Real.Gamma b := by
    intro b hb1 hb2
    have hb0 : 0 < b := by linarith
    have p : (1 / (4 * Real.pi)) ^ b ≤ 1 := Real.rpow_le_one hq0.le hq1 hb0.le
    have G := Gamma_le_720 hb1 hb2
    have G0 := (Real.Gamma_pos_of_pos hb0).le
    have p0 : 0 ≤ (1 / (4 * Real.pi)) ^ b := by positivity
    refine ⟨?_, mul_nonneg p0 G0⟩
    calc _ ≤ 1 * 720 := mul_le_mul p G G0 zero_le_one
      _ = 720 := by norm_num
  obtain ⟨c1, c1'⟩ := cb (a1 + 1 / 4) (by linarith) (by linarith)
  obtain ⟨c2, c2'⟩ := cb (a2 + 1 / 4) (by linarith) (by linarith)
  obtain ⟨c3, c3'⟩ := cb (a1 - 1 / 4) (by linarith) (by linarith)
  obtain ⟨c4, c4'⟩ := cb (a2 - 1 / 4) (by linarith) (by linarith)
  have x1 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (-(a1 + 1 / 4)) = (m : ℝ) ^ (-a1) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  have x2 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (-(a2 + 1 / 4)) = (m : ℝ) ^ (-a2) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  have x3 : (m : ℝ) ^ (-(1 / 4) : ℝ) * (m : ℝ) ^ (-(a1 - 1 / 4)) = (m : ℝ) ^ (-a1) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  have x4 : (m : ℝ) ^ (-(1 / 4) : ℝ) * (m : ℝ) ^ (-(a2 - 1 / 4)) = (m : ℝ) ^ (-a2) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  have hX : 0 ≤ (m : ℝ) ^ (-a1) := by positivity
  have hY : 0 ≤ (m : ℝ) ^ (-a2) := by positivity
  have hYX : (m : ℝ) ^ (-a2) ≤ (m : ℝ) ^ (-a1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
  have e1 := mul_le_mul_of_nonneg_right c1 hX
  have e2 := mul_le_mul c2 hYX hY (by norm_num : (0 : ℝ) ≤ 720)
  have e3 := mul_le_mul_of_nonneg_right c3 hX
  have e4 := mul_le_mul c4 hYX hY (by norm_num : (0 : ℝ) ≤ 720)
  calc _ = (1 / (4 * Real.pi)) ^ (a1 + 1 / 4) * Real.Gamma (a1 + 1 / 4) *
          ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (-(a1 + 1 / 4))) +
        (1 / (4 * Real.pi)) ^ (a2 + 1 / 4) * Real.Gamma (a2 + 1 / 4) *
          ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (-(a2 + 1 / 4))) +
        (1 / (4 * Real.pi)) ^ (a1 - 1 / 4) * Real.Gamma (a1 - 1 / 4) *
          ((m : ℝ) ^ (-(1 / 4) : ℝ) * (m : ℝ) ^ (-(a1 - 1 / 4))) +
        (1 / (4 * Real.pi)) ^ (a2 - 1 / 4) * Real.Gamma (a2 - 1 / 4) *
          ((m : ℝ) ^ (-(1 / 4) : ℝ) * (m : ℝ) ^ (-(a2 - 1 / 4))) := by ring
    _ = (1 / (4 * Real.pi)) ^ (a1 + 1 / 4) * Real.Gamma (a1 + 1 / 4) * (m : ℝ) ^ (-a1) +
        (1 / (4 * Real.pi)) ^ (a2 + 1 / 4) * Real.Gamma (a2 + 1 / 4) * (m : ℝ) ^ (-a2) +
        (1 / (4 * Real.pi)) ^ (a1 - 1 / 4) * Real.Gamma (a1 - 1 / 4) * (m : ℝ) ^ (-a1) +
        (1 / (4 * Real.pi)) ^ (a2 - 1 / 4) * Real.Gamma (a2 - 1 / 4) * (m : ℝ) ^ (-a2) := by
      rw [x1, x2, x3, x4]
    _ ≤ 2880 * (m : ℝ) ^ (-a1) := by linarith

/-! ## Measurability and bounds on horizontal lines -/

theorem norm_fcoef_le {u : ℍ → ℂ} {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) (m : ℕ) (y : ℝ) :
    ‖fcoef m u y‖ ≤ B := by
  unfold fcoef
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun x : ℝ => u (upperHalfPlaneAt (x, y)) *
      Complex.exp (-(2 * Real.pi * Complex.I * m * x)))
    (fun x _ => by
      rw [norm_mul, Complex.norm_exp]
      have : (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))).re = 0 := by simp
      rw [this, Real.exp_zero, mul_one]
      exact hB _)
  simpa using h

theorem stronglyMeasurable_fcoef {u : ℍ → ℂ} (hum : StronglyMeasurable u) (m : ℕ) :
    StronglyMeasurable (fun y : ℝ => fcoef m u y) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * m * (p.1 : ℂ)))) := by fun_prop
  have hF : StronglyMeasurable (fun p : ℝ × ℝ =>
      u (upperHalfPlaneAt p) * Complex.exp (-(2 * Real.pi * Complex.I * m * (p.1 : ℂ)))) :=
    (hum.comp_measurable upper_half_plane_at_measurable).mul hc.stronglyMeasurable
  have h := hF.integral_prod_left' (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1))
  have he : (fun y : ℝ => fcoef m u y) = fun y => ∫ x, u (upperHalfPlaneAt (x, y)) *
      Complex.exp (-(2 * Real.pi * Complex.I * m * (x : ℂ)))
        ∂((volume : Measure ℝ).restrict (Set.Ioc 0 1)) := by
    funext y
    unfold fcoef
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [he]
  exact h

theorem stronglyMeasurable_lineL2 {u : ℍ → ℂ} (hum : StronglyMeasurable u) :
    StronglyMeasurable (fun y : ℝ => ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2) := by
  have hF : StronglyMeasurable (fun p : ℝ × ℝ => ‖u (upperHalfPlaneAt p)‖ ^ 2) :=
    ((hum.measurable.comp upper_half_plane_at_measurable).norm.pow_const 2).stronglyMeasurable
  have h := hF.integral_prod_left' (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1))
  have he : (fun y : ℝ => ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2) =
      fun y => ∫ x, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2
        ∂((volume : Measure ℝ).restrict (Set.Ioc 0 1)) := by
    funext y
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [he]
  exact h

theorem lineL2_bounds {u : ℍ → ℂ} {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) (y : ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2 ∧
      ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2 ≤ B ^ 2 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B ^ 2) (f := fun x : ℝ => ‖u (upperHalfPlaneAt (x, y))‖ ^ 2)
      (fun x _ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2)
    simp only [sub_zero, abs_one, mul_one] at h
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)

theorem integrableOn_wt {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun y : ℝ => min 1 y ^ (1 + κ) / y ^ 2) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun y : ℝ => y ^ (κ - 1)) (Set.Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := κ - 1)
        (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioc
    have hy0 : 0 < y := hy.1
    beta_reduce
    rw [min_eq_right hy.2, ← Real.rpow_two, ← Real.rpow_sub hy0]
    congr 1
    ring
  · have h2 : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy1 : (1 : ℝ) < y := hy
    beta_reduce
    rw [min_eq_left hy1.le, Real.one_rpow, Real.rpow_neg (by linarith), Real.rpow_two, one_div]

/-! ## The abstract estimate (B.1 steps 3-7) -/

/-- If `‖G‖²` is bounded by the unfolded pairings `∑_m |∫ g_m conj(Ĝ_m)|` and `|g_m| ≤ h_m`,
then `‖G‖² ≤ K ∑_m ∫ D_m` for any majorant `D_m ≥ h_m² y² / min(1,y)^(1+κ)`, where `K` is
the coset-majorant constant. -/
theorem core_bound {G : ℍ → ℂ} (hGm : StronglyMeasurable G) (hGi : IsModInv G) {B : ℝ}
    (hB : ∀ z, ‖G z‖ ≤ B) {κ K : ℝ} (hκ : 0 < κ) (hK : 0 < K)
    (hmaj : cosetMajorantStatement κ K)
    (S : Finset ℕ) (g : ℕ → ℝ → ℂ) (h D : ℕ → ℝ → ℝ)
    (h1 : ∫ z, ‖G z‖ ^ 2 ∂μF ≤ ∑ m ∈ S, ‖∫ y in Set.Ioi (0 : ℝ), g m y * conj (fcoef m G y)‖)
    (hg : ∀ m ∈ S, ∀ y : ℝ, 0 < y → ‖g m y‖ ≤ h m y)
    (hD : ∀ m ∈ S, ∀ y : ℝ, 0 < y → h m y ^ 2 * y ^ 2 / min 1 y ^ (1 + κ) ≤ D m y)
    (hDi : ∀ m ∈ S, IntegrableOn (D m) (Set.Ioi 0)) :
    ∫ z, ‖G z‖ ^ 2 ∂μF ≤ K * ∑ m ∈ S, ∫ y in Set.Ioi (0 : ℝ), D m y := by
  have hwi : IntegrableOn (fun y : ℝ => min 1 y ^ (1 + κ) / y ^ 2) (Set.Ioi 0) :=
    integrableOn_wt hκ
  have hwm : Measurable (fun y : ℝ => min 1 y ^ (1 + κ) / y ^ 2) :=
    by fun_prop
  have hw0 : ∀ y : ℝ, 0 < y → 0 ≤ min 1 y ^ (1 + κ) / y ^ 2 := fun y hy =>
    div_nonneg (Real.rpow_nonneg (le_min zero_le_one hy.le) _) (sq_nonneg _)
  have hci : ∀ m, IntegrableOn (fun y : ℝ => min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2)
      (Set.Ioi 0) := by
    intro m
    refine Integrable.mono' (Integrable.mul_const hwi (B ^ 2)) ?_ ?_
    · exact (hwm.mul ((stronglyMeasurable_fcoef hGm m).measurable.norm.pow_const 2)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy0 : (0 : ℝ) < y := hy
      have key : ‖min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2‖ ≤
          min 1 y ^ (1 + κ) / y ^ 2 * B ^ 2 := by
        rw [Real.norm_of_nonneg (mul_nonneg (hw0 y hy0) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_fcoef_le hB m y) 2) (hw0 y hy0)
      exact key
  have hUm : Measurable (fun y : ℝ => ∫ x in (0 : ℝ)..1, ‖G (upperHalfPlaneAt (x, y))‖ ^ 2) :=
    (stronglyMeasurable_lineL2 hGm).measurable
  have hwU : IntegrableOn (fun y : ℝ => min 1 y ^ (1 + κ) / y ^ 2 *
      ∫ x in (0 : ℝ)..1, ‖G (upperHalfPlaneAt (x, y))‖ ^ 2) (Set.Ioi 0) := by
    refine Integrable.mono' (Integrable.mul_const hwi (B ^ 2)) (hwm.mul hUm).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    have hU := lineL2_bounds hB y
    have key : ‖min 1 y ^ (1 + κ) / y ^ 2 *
        ∫ x in (0 : ℝ)..1, ‖G (upperHalfPlaneAt (x, y))‖ ^ 2‖ ≤
        min 1 y ^ (1 + κ) / y ^ 2 * B ^ 2 := by
      rw [Real.norm_of_nonneg (mul_nonneg (hw0 y hy0) hU.1)]
      exact mul_le_mul_of_nonneg_left hU.2 (hw0 y hy0)
    exact key
  -- each unfolded pairing, by weighted AM-GM
  have hA : ∀ m ∈ S, ‖∫ y in Set.Ioi (0 : ℝ), g m y * conj (fcoef m G y)‖ ≤
      K / 2 * (∫ y in Set.Ioi (0 : ℝ), D m y) +
        1 / (2 * K) * ∫ y in Set.Ioi (0 : ℝ), min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2 := by
    intro m hm
    have hi1 : Integrable (fun y => K / 2 * D m y) ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
      Integrable.const_mul (hDi m hm) _
    have hi2 : Integrable (fun y => 1 / (2 * K) * (min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2))
        ((volume : Measure ℝ).restrict (Set.Ioi 0)) := Integrable.const_mul (hci m) _
    have hsplit : ∫ y in Set.Ioi (0 : ℝ), (K / 2 * D m y +
        1 / (2 * K) * (min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2)) =
        K / 2 * (∫ y in Set.Ioi (0 : ℝ), D m y) +
          1 / (2 * K) * ∫ y in Set.Ioi (0 : ℝ), min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2 := by
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    rw [← hsplit]
    refine norm_integral_le_of_norm_le (hi1.add hi2) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    have hwpos : 0 < min 1 y ^ (1 + κ) := Real.rpow_pos_of_pos (lt_min one_pos hy0) _
    have e1 := amgm_w (h := h m y) (c := ‖fcoef m G y‖) hK hy0 hwpos
    have e2 : ‖g m y‖ * ‖fcoef m G y‖ ≤ h m y * ‖fcoef m G y‖ :=
      mul_le_mul_of_nonneg_right (hg m hm y hy0) (norm_nonneg _)
    have e3 : K / 2 * (h m y ^ 2 * y ^ 2 / min 1 y ^ (1 + κ)) ≤ K / 2 * D m y :=
      mul_le_mul_of_nonneg_left (hD m hm y hy0) (by positivity)
    have key : ‖g m y * conj (fcoef m G y)‖ ≤ K / 2 * D m y +
        1 / (2 * K) * (min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2) := by
      rw [norm_mul, Complex.norm_conj]
      linarith
    exact key
  -- Bessel and refolding
  have hsumc : ∑ m ∈ S, ∫ y in Set.Ioi (0 : ℝ), min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2
      ≤ K * ∫ z, ‖G z‖ ^ 2 ∂μF := by
    rw [← integral_finsetSum S
      (f := fun m y => min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2) (fun m _ => hci m)]
    refine le_trans ?_ (strip_weight_le_of_majorant hGm hGi hB hK.le hmaj)
    refine integral_mono_of_nonneg ?_ hwU ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have key : 0 ≤ ∑ m ∈ S, min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2 :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (hw0 y hy) (sq_nonneg _))
      exact key
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy0 : (0 : ℝ) < y := hy
      have key : ∑ m ∈ S, min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2 ≤
          min 1 y ^ (1 + κ) / y ^ 2 * ∫ x in (0 : ℝ)..1, ‖G (upperHalfPlaneAt (x, y))‖ ^ 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_norm_sq_fcoef_le hGm hB S hy0) (hw0 y hy0)
      exact key
  have hB2 : ∫ z, ‖G z‖ ^ 2 ∂μF ≤ ∑ m ∈ S, (K / 2 * (∫ y in Set.Ioi (0 : ℝ), D m y) +
        1 / (2 * K) * ∫ y in Set.Ioi (0 : ℝ), min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2) :=
    h1.trans (Finset.sum_le_sum hA)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hB2
  have h3 : 1 / (2 * K) * ∑ m ∈ S, ∫ y in Set.Ioi (0 : ℝ),
      min 1 y ^ (1 + κ) / y ^ 2 * ‖fcoef m G y‖ ^ 2 ≤
      1 / (2 * K) * (K * ∫ z, ‖G z‖ ^ 2 ∂μF) :=
    mul_le_mul_of_nonneg_left hsumc (by positivity)
  have hK2 : 1 / (2 * K) * (K * ∫ z, ‖G z‖ ^ 2 ∂μF) = (∫ z, ‖G z‖ ^ 2 ∂μF) / 2 := by
    have := hK.ne'
    field_simp
  linarith

/-! ## Combinations of Poincare series and the unfolded identity (B.1 step 2) -/

/-- `∑_{m ∈ S} (β_m P_m(s1) + γ_m P_m(s2))`. -/
noncomputable def comb2 (S : Finset ℕ) (β γ : ℕ → ℂ) (s1 s2 : ℂ) (z : ℍ) : ℂ :=
  ∑ m ∈ S, (β m * poinc m s1 z + γ m * poinc m s2 z)

theorem comb1_props {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (c : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) :
    StronglyMeasurable (fun z => ∑ m ∈ S, c m * poinc m s z) ∧
      ∃ B : ℝ, ∀ z, ‖∑ m ∈ S, c m * poinc m s z‖ ≤ B := by
  refine ⟨Finset.stronglyMeasurable_fun_sum S
    (fun m hm => (stronglyMeasurable_poinc (hS m hm) hs).const_mul (c m)), ?_⟩
  have hb : ∀ m ∈ S, ∃ Bm : ℝ, ∀ z, ‖poinc m s z‖ ≤ Bm := by
    intro m hm
    obtain ⟨Bm, hBm⟩ := poinc_bdd (hS m hm) (σ₀ := s.re) (σ₁ := s.re) hs
    exact ⟨Bm, fun z => (hBm s le_rfl le_rfl z).1⟩
  choose! Bm hBm using hb
  refine ⟨∑ m ∈ S, ‖c m‖ * Bm m, fun z => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hBm m hm z) (norm_nonneg _)

theorem comb2_eq (S : Finset ℕ) (β γ : ℕ → ℂ) (s1 s2 : ℂ) :
    comb2 S β γ s1 s2 =
      fun z => (∑ m ∈ S, β m * poinc m s1 z) + ∑ m ∈ S, γ m * poinc m s2 z := by
  funext z
  simp only [comb2, Finset.sum_add_distrib]

theorem comb2_props {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (β γ : ℕ → ℂ) {s1 s2 : ℂ}
    (hs1 : 1 < s1.re) (hs2 : 1 < s2.re) :
    StronglyMeasurable (comb2 S β γ s1 s2) ∧ IsModInv (comb2 S β γ s1 s2) ∧
      ∃ B : ℝ, ∀ z, ‖comb2 S β γ s1 s2 z‖ ≤ B := by
  obtain ⟨hm1, B1, hB1⟩ := comb1_props hS β hs1
  obtain ⟨hm2, B2, hB2⟩ := comb1_props hS γ hs2
  refine ⟨?_, ?_, B1 + B2, fun z => ?_⟩
  · rw [comb2_eq]
    exact hm1.add hm2
  · intro g z
    simp only [comb2, poinc_isModInv _ _ g z]
  · rw [comb2_eq]
    exact (norm_add_le _ _).trans (add_le_add (hB1 z) (hB2 z))

theorem memLp_comb2 {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (β γ : ℕ → ℂ) {s1 s2 : ℂ}
    (hs1 : 1 < s1.re) (hs2 : 1 < s2.re) : MemLp (comb2 S β γ s1 s2) 2 μF := by
  obtain ⟨hGm, -, B, hB⟩ := comb2_props hS β γ hs1 hs2
  exact memLp_of_bound hGm.aestronglyMeasurable (Filter.Eventually.of_forall hB)

theorem norm_toL2_comb2_sq {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (β γ : ℕ → ℂ) {s1 s2 : ℂ}
    (hs1 : 1 < s1.re) (hs2 : 1 < s2.re) :
    ‖toL2 (comb2 S β γ s1 s2)‖ ^ 2 = ∫ z, ‖comb2 S β γ s1 s2 z‖ ^ 2 ∂μF :=
  norm_toLpOr_sq (memLp_comb2 hS β γ hs1 hs2)

theorem toL2_comb2 {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (β γ : ℕ → ℂ) {s1 s2 : ℂ}
    (hs1 : 1 < s1.re) (hs2 : 1 < s2.re) :
    toL2 (comb2 S β γ s1 s2) = ∑ m ∈ S, (β m • PL2 m s1 + γ m • PL2 m s2) := by
  obtain ⟨hm1, B1, hB1⟩ := comb1_props hS β hs1
  obtain ⟨hm2, B2, hB2⟩ := comb1_props hS γ hs2
  have hf1 : MemLp (fun z => ∑ m ∈ S, β m * poinc m s1 z) 2 μF :=
    memLp_of_bound hm1.aestronglyMeasurable (Filter.Eventually.of_forall hB1)
  have hf2 : MemLp (fun z => ∑ m ∈ S, γ m * poinc m s2 z) 2 μF :=
    memLp_of_bound hm2.aestronglyMeasurable (Filter.Eventually.of_forall hB2)
  rw [comb2_eq, Finset.sum_add_distrib, ← toL2_sum_poinc hS β hs1, ← toL2_sum_poinc hS γ hs2]
  exact toLpOr_add hf1 hf2

theorem integrableOn_unfold_term {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {u : ℍ → ℂ}
    (hum : StronglyMeasurable u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 2) * (Real.exp (-2 * Real.pi * m * y) : ℂ) *
      conj (fcoef m u y)) (Set.Ioi 0) := by
  have hr : (0 : ℝ) < 2 * Real.pi * m := two_pi_m_pos hm
  have hb := gint_integrable (b := s.re - 1) (by linarith) hr
  refine Integrable.mono' (Integrable.mul_const hb B) ?_ ?_
  · have h1 : Measurable (fun y : ℝ => (y : ℂ) ^ (s - 2)) :=
      Complex.measurable_ofReal.pow_const (s - 2)
    have h2 : Measurable (fun y : ℝ => ((Real.exp (-2 * Real.pi * m * y) : ℝ) : ℂ)) := by
      fun_prop
    have h3 : Measurable (fun y : ℝ => conj (fcoef m u y)) :=
      Complex.continuous_conj.measurable.comp (stronglyMeasurable_fcoef hum m).measurable
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    have hre : (s - 2).re = s.re - 1 - 1 := by
      simp only [Complex.sub_re, Complex.re_ofNat]
      ring
    have he : Real.exp (-2 * Real.pi * m * y) = Real.exp (-(2 * Real.pi * m * y)) := by
      congr 1
      ring
    have key : ‖(y : ℂ) ^ (s - 2) * (Real.exp (-2 * Real.pi * m * y) : ℂ) * conj (fcoef m u y)‖ ≤
        y ^ (s.re - 1 - 1) * Real.exp (-(2 * Real.pi * m * y)) * B := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, nr_exp, Complex.norm_conj,
        hre, he]
      exact mul_le_mul_of_nonneg_left (norm_fcoef_le hB m y) (by positivity)
    exact key

/-- B.1 step 2 for a two-parameter combination: `‖G‖² ≤ ∑_m |∫ ...|`. -/
theorem comb2_unfold {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (β γ : ℕ → ℂ) {s1 s2 : ℂ}
    (hs1 : 1 < s1.re) (hs2 : 1 < s2.re) :
    ∫ z, ‖comb2 S β γ s1 s2 z‖ ^ 2 ∂μF ≤ ∑ m ∈ S, ‖∫ y in Set.Ioi (0 : ℝ),
      ((β m * (y : ℂ) ^ (s1 - 2) + γ m * (y : ℂ) ^ (s2 - 2)) *
        (Real.exp (-2 * Real.pi * m * y) : ℂ)) * conj (fcoef m (comb2 S β γ s1 s2) y)‖ := by
  obtain ⟨hGm, hGi, B, hB⟩ := comb2_props hS β γ hs1 hs2
  rw [← norm_toL2_comb2_sq hS β γ hs1 hs2]
  have hself : ‖toL2 (comb2 S β γ s1 s2)‖ ^ 2 =
      ‖⟪toL2 (comb2 S β γ s1 s2), toL2 (comb2 S β γ s1 s2)⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have e := toL2_comb2 hS β γ hs1 hs2
  have hin : ⟪toL2 (comb2 S β γ s1 s2), toL2 (comb2 S β γ s1 s2)⟫_ℂ = ∑ m ∈ S,
      ∫ y in Set.Ioi (0 : ℝ), ((β m * (y : ℂ) ^ (s1 - 2) + γ m * (y : ℂ) ^ (s2 - 2)) *
        (Real.exp (-2 * Real.pi * m * y) : ℂ)) * conj (fcoef m (comb2 S β γ s1 s2) y) := by
    calc ⟪toL2 (comb2 S β γ s1 s2), toL2 (comb2 S β γ s1 s2)⟫_ℂ
        = ⟪toL2 (comb2 S β γ s1 s2), ∑ m ∈ S, (β m • PL2 m s1 + γ m • PL2 m s2)⟫_ℂ :=
          congrArg _ e
      _ = ∑ m ∈ S, (β m * ⟪toL2 (comb2 S β γ s1 s2), PL2 m s1⟫_ℂ +
            γ m * ⟪toL2 (comb2 S β γ s1 s2), PL2 m s2⟫_ℂ) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = _ := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [inner_toL2_PL2 (hS m hm) hs1 hGm hGi hB, inner_toL2_PL2 (hS m hm) hs2 hGm hGi hB]
          have i1 := integrableOn_unfold_term (hS m hm) hs1 hGm hB
          have i2 := integrableOn_unfold_term (hS m hm) hs2 hGm hB
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (Integrable.const_mul i1 _) (Integrable.const_mul i2 _)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          beta_reduce
          ring
  rw [hself, hin]
  exact norm_sum_le _ _

/-! ## Exponent bookkeeping -/

theorem pow_combine {m : ℕ} (hm : 1 ≤ m) (σ κ q : ℝ) (hq : 2 * σ - 1 + q = 1 + κ) :
    ((m : ℝ) ^ (σ - 1 / 2)) ^ 2 * (m : ℝ) ^ q = (m : ℝ) ^ (1 + κ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  rw [rpow_sq_eq hm0.le, ← Real.rpow_add hm0, ← hq]
  congr 1
  ring

theorem coef_eq (a : ℂ) {m : ℕ} (hm : 1 ≤ m) (e : ℂ) {σ κ : ℝ} (he : e.re = σ - 1 / 2) :
    ‖a * (m : ℂ) ^ e‖ ^ 2 * (m : ℝ) ^ (2 + κ - 2 * σ) = ‖a‖ ^ 2 * (m : ℝ) ^ (1 + κ) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega) e, he, mul_pow, mul_assoc,
    pow_combine hm σ κ _ (by ring)]

theorem sum_weight_le {κ : ℝ} (hκ : 0 ≤ κ) (M : ℕ) (a : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 * (m : ℝ) ^ (1 + κ) ≤
      (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  have hmM := (Finset.mem_Icc.1 hm).2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmM) (by linarith)) (sq_nonneg _)

theorem mem_Icc_one {M m : ℕ} (hm : m ∈ Finset.Icc 1 M) : 1 ≤ m := (Finset.mem_Icc.1 hm).1

/-! ## Theorem B.1 -/

/-- bilinear_norms Theorem B.1, general coefficients (constant 625/κ = 25 · 25/κ). -/
theorem norm_sq_comb_le {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hmaj : cosetMajorantStatement κ (25 / κ)) {s : ℂ} (hσ1 : 3 / 2 ≤ s.re) (hσ2 : s.re ≤ 7 / 2)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m) (α : ℕ → ℂ) :
    ‖toL2 (fun z => ∑ m ∈ S, α m * poinc m s z)‖ ^ 2
      ≤ (625 / κ) * ∑ m ∈ S, ‖α m‖ ^ 2 * (m : ℝ) ^ (2 + κ - 2 * s.re) := by
  have hs : 1 < s.re := by linarith
  have e : (fun z => ∑ m ∈ S, α m * poinc m s z) = comb2 S α 0 s s := by
    funext z
    simp only [comb2, Pi.zero_apply, zero_mul, add_zero]
  rw [e, norm_toL2_comb2_sq hS α 0 hs hs]
  obtain ⟨hGm, hGi, B, hB⟩ := comb2_props hS α 0 hs hs
  have hK : (0 : ℝ) < 25 / κ := by positivity
  refine (core_bound hGm hGi hB hκ hK hmaj S
    (fun m y => ((α m * (y : ℂ) ^ (s - 2) + (0 : ℕ → ℂ) m * (y : ℂ) ^ (s - 2)) *
        (Real.exp (-2 * Real.pi * m * y) : ℂ)))
    (fun m y => ‖α m‖ * y ^ (s.re - 2) * Real.exp (-2 * Real.pi * m * y))
    (fun m y => ‖α m‖ ^ 2 * (y ^ ((2 * s.re - 2 - κ) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
        y ^ ((2 * s.re - 1) - 1) * Real.exp (-(4 * Real.pi * m * y))))
    (comb2_unfold hS α 0 hs hs) ?_ ?_ ?_).trans ?_
  · intro m _ y hy
    have hre : (s - 2).re = s.re - 2 := by simp
    have key : ‖(α m * (y : ℂ) ^ (s - 2) + (0 : ℕ → ℂ) m * (y : ℂ) ^ (s - 2)) *
        ((Real.exp (-2 * Real.pi * m * y) : ℝ) : ℂ)‖ =
        ‖α m‖ * y ^ (s.re - 2) * Real.exp (-2 * Real.pi * m * y) := by
      rw [Pi.zero_apply, zero_mul, add_zero, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hy, nr_exp, hre]
    exact key.le
  · intro m _ y hy
    have hω : 0 < min 1 y ^ (1 + κ) := Real.rpow_pos_of_pos (lt_min one_pos hy) _
    have E : (‖α m‖ * y ^ (s.re - 2) * Real.exp (-2 * Real.pi * m * y)) ^ 2 * y ^ 2 /
        min 1 y ^ (1 + κ) = ‖α m‖ ^ 2 * Real.exp (-(4 * Real.pi * m * y)) *
          (y ^ (2 * s.re - 2) / min 1 y ^ (1 + κ)) := by
      rw [show (‖α m‖ * y ^ (s.re - 2) * Real.exp (-2 * Real.pi * m * y)) ^ 2 * y ^ 2 =
          ‖α m‖ ^ 2 * ((y ^ (s.re - 2)) ^ 2 * y ^ 2) * Real.exp (-2 * Real.pi * m * y) ^ 2 by ring,
        rpow_sq_mul_sq hy, exp_sq_eq, show 2 * (s.re - 2) + 2 = 2 * s.re - 2 by ring]
      ring
    have W := rpow_div_wt_le hy (κ := κ) (2 * s.re - 2)
    have r1 : y ^ ((2 * s.re - 2) - (1 + κ)) = y ^ ((2 * s.re - 2 - κ) - 1) := by
      congr 1; ring
    have r2 : y ^ (2 * s.re - 2) = y ^ ((2 * s.re - 1) - 1) := by
      congr 1; ring
    have key : (‖α m‖ * y ^ (s.re - 2) * Real.exp (-2 * Real.pi * m * y)) ^ 2 * y ^ 2 /
        min 1 y ^ (1 + κ) ≤ ‖α m‖ ^ 2 * (y ^ ((2 * s.re - 2 - κ) - 1) *
          Real.exp (-(4 * Real.pi * m * y)) +
          y ^ ((2 * s.re - 1) - 1) * Real.exp (-(4 * Real.pi * m * y))) := by
      rw [E]
      calc ‖α m‖ ^ 2 * Real.exp (-(4 * Real.pi * m * y)) * (y ^ (2 * s.re - 2) / min 1 y ^ (1 + κ))
          ≤ ‖α m‖ ^ 2 * Real.exp (-(4 * Real.pi * m * y)) *
              (y ^ ((2 * s.re - 2) - (1 + κ)) + y ^ (2 * s.re - 2)) :=
            mul_le_mul_of_nonneg_left W (by positivity)
        _ = _ := by rw [r1, r2]; ring
    exact key
  · intro m hm
    exact Integrable.const_mul (main_Im hκ hκ' hσ1 hσ2 (hS m hm)).1 _
  · have hper : ∀ m ∈ S, ∫ y in Set.Ioi (0 : ℝ), ‖α m‖ ^ 2 *
        (y ^ ((2 * s.re - 2 - κ) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
          y ^ ((2 * s.re - 1) - 1) * Real.exp (-(4 * Real.pi * m * y))) ≤
        25 * (‖α m‖ ^ 2 * (m : ℝ) ^ (2 + κ - 2 * s.re)) := by
      intro m hm
      rw [integral_const_mul]
      have h := (main_Im hκ hκ' hσ1 hσ2 (hS m hm)).2
      have r : (m : ℝ) ^ (-(2 * s.re - 2 - κ)) = (m : ℝ) ^ (2 + κ - 2 * s.re) := by
        congr 1; ring
      rw [r] at h
      calc _ ≤ ‖α m‖ ^ 2 * (25 * (m : ℝ) ^ (2 + κ - 2 * s.re)) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    calc 25 / κ * ∑ m ∈ S, ∫ y in Set.Ioi (0 : ℝ), ‖α m‖ ^ 2 *
          (y ^ ((2 * s.re - 2 - κ) - 1) * Real.exp (-(4 * Real.pi * m * y)) +
            y ^ ((2 * s.re - 1) - 1) * Real.exp (-(4 * Real.pi * m * y)))
        ≤ 25 / κ * ∑ m ∈ S, 25 * (‖α m‖ ^ 2 * (m : ℝ) ^ (2 + κ - 2 * s.re)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) hK.le
      _ = _ := by rw [← Finset.mul_sum]; ring

/-- Blueprint form of B.1 (assembly vector `U` with `σ = 3/2 + δ`, or `H` with `σ = 5/2 + δ`). -/
theorem norm_sq_Ucomb_le {κ σ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hmaj : cosetMajorantStatement κ (25 / κ)) (hσ1 : 3 / 2 ≤ σ) (hσ2 : σ ≤ 7 / 2)
    (t : ℝ) (M : ℕ) (a : ℕ → ℂ) :
    ‖toL2 (fun z => ∑ m ∈ Finset.Icc 1 M,
        a m * (m : ℂ) ^ ((σ : ℂ) - 1 / 2 + t * Complex.I) * poinc m (σ + t * Complex.I) z)‖ ^ 2
      ≤ (625 / κ) * (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have hre : ((σ : ℂ) + t * Complex.I).re = σ := by simp
  have h := norm_sq_comb_le hκ hκ' hmaj (s := (σ : ℂ) + t * Complex.I)
    (by rw [hre]; exact hσ1) (by rw [hre]; exact hσ2) (Finset.Icc 1 M) (fun m hm => mem_Icc_one hm)
    (fun m => a m * (m : ℂ) ^ ((σ : ℂ) - 1 / 2 + t * Complex.I))
  refine h.trans ?_
  rw [hre, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs : ∀ m ∈ Finset.Icc 1 M, ‖a m * (m : ℂ) ^ ((σ : ℂ) - 1 / 2 + t * Complex.I)‖ ^ 2 *
      (m : ℝ) ^ (2 + κ - 2 * σ) = ‖a m‖ ^ 2 * (m : ℝ) ^ (1 + κ) :=
    fun m hm => coef_eq (a m) (mem_Icc_one hm) _ (by simp)
  rw [Finset.sum_congr rfl hs]
  exact sum_weight_le hκ.le M a

/-- L2F-vector form of B.1 with a complex parameter `w` (`U_s`: `w = s + 1`; `H_s`:
`w = conj s + 2`, coefficients `conj (b n)`). -/
theorem norm_sq_PL2comb_le {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hmaj : cosetMajorantStatement κ (25 / κ)) {w : ℂ} (hw1 : 3 / 2 ≤ w.re) (hw2 : w.re ≤ 7 / 2)
    (M : ℕ) (a : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Icc 1 M, (a m * (m : ℂ) ^ (w - 1 / 2)) • PL2 m w‖ ^ 2
      ≤ (625 / κ) * (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have hs : 1 < w.re := by linarith
  rw [← toL2_sum_poinc (fun m hm => mem_Icc_one hm) (fun m => a m * (m : ℂ) ^ (w - 1 / 2)) hs]
  refine (norm_sq_comb_le hκ hκ' hmaj hw1 hw2 (Finset.Icc 1 M) (fun m hm => mem_Icc_one hm)
    (fun m => a m * (m : ℂ) ^ (w - 1 / 2))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs' : ∀ m ∈ Finset.Icc 1 M, ‖a m * (m : ℂ) ^ (w - 1 / 2)‖ ^ 2 *
      (m : ℝ) ^ (2 + κ - 2 * w.re) = ‖a m‖ ^ 2 * (m : ℝ) ^ (1 + κ) :=
    fun m hm => coef_eq (a m) (mem_Icc_one hm) _ (by simp)
  rw [Finset.sum_congr rfl hs']
  exact sum_weight_le hκ.le M a

/-- Unsquared L2F-vector form of B.1. -/
theorem norm_PL2comb_le {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hmaj : cosetMajorantStatement κ (25 / κ)) {w : ℂ} (hw1 : 3 / 2 ≤ w.re) (hw2 : w.re ≤ 7 / 2)
    (M : ℕ) (a : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Icc 1 M, (a m * (m : ℂ) ^ (w - 1 / 2)) • PL2 m w‖
      ≤ Real.sqrt ((625 / κ) * (M : ℝ) ^ (1 + κ)) * l2n M a := by
  have h2 := norm_sq_PL2comb_le hκ hκ' hmaj hw1 hw2 M a
  calc _ ≤ |‖∑ m ∈ Finset.Icc 1 M, (a m * (m : ℂ) ^ (w - 1 / 2)) • PL2 m w‖| := le_abs_self _
    _ ≤ Real.sqrt ((625 / κ) * (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) :=
        Real.abs_le_sqrt h2
    _ = _ := by
        rw [Real.sqrt_mul (by positivity)]
        rfl

/-! ## Assembly Lemma 3.3 (difference bound) -/

/-- Difference bound for a complex parameter `w`; the shifted vector is at `w` and the frozen
one at `Re w`. -/
theorem norm_sq_diff_w {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hmaj : cosetMajorantStatement κ (25 / κ)) {w : ℂ} (hw1 : 3 / 2 ≤ w.re) (hw2 : w.re ≤ 7 / 2)
    (M : ℕ) (a : ℕ → ℂ) :
    ‖toL2 (comb2 (Finset.Icc 1 M) (fun m => a m * (m : ℂ) ^ (w - 1 / 2))
        (fun m => -(a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2))) w (w.re : ℂ))‖ ^ 2
      ≤ (4608000 / κ) * w.im ^ 2 * (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have hs1 : 1 < w.re := by linarith
  have hs2 : 1 < (w.re : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hS : ∀ m ∈ Finset.Icc 1 M, 1 ≤ m := fun m hm => mem_Icc_one hm
  rw [norm_toL2_comb2_sq hS _ _ hs1 hs2]
  obtain ⟨hGm, hGi, B, hB⟩ := comb2_props hS (fun m => a m * (m : ℂ) ^ (w - 1 / 2))
    (fun m => -(a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2))) hs1 hs2
  have hK : (0 : ℝ) < 25 / κ := by positivity
  refine (core_bound hGm hGi hB hκ hK hmaj (Finset.Icc 1 M)
    (fun m y => ((a m * (m : ℂ) ^ (w - 1 / 2) * (y : ℂ) ^ (w - 2) +
        -(a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2)) * (y : ℂ) ^ ((w.re : ℂ) - 2)) *
        (Real.exp (-2 * Real.pi * m * y) : ℂ)))
    (fun m y => ‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2) * (|w.im| * |Real.log (m * y)|) *
        y ^ (w.re - 2) * Real.exp (-2 * Real.pi * m * y))
    (fun m y => (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * 64 *
        ((((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ)) *
          (y ^ ((2 * w.re - 2 - κ) - 1) + y ^ ((2 * w.re - 1) - 1)) *
          Real.exp (-(4 * Real.pi * m * y))))
    (comb2_unfold hS _ _ hs1 hs2) ?_ ?_ ?_).trans ?_
  · intro m hm y hy
    have hm1 := mem_Icc_one hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have e1 : (m : ℂ) ^ (w - 1 / 2) =
        (m : ℂ) ^ ((w.re : ℂ) - 1 / 2) * (m : ℂ) ^ ((w.im : ℂ) * Complex.I) := by
      rw [← Complex.cpow_add _ _ hmC]
      congr 1
      apply Complex.ext <;> simp
    have e2 : (y : ℂ) ^ (w - 2) =
        (y : ℂ) ^ ((w.re : ℂ) - 2) * (y : ℂ) ^ ((w.im : ℂ) * Complex.I) := by
      rw [← Complex.cpow_add _ _ hyC]
      congr 1
      apply Complex.ext <;> simp
    have e3 : (m : ℂ) ^ ((w.im : ℂ) * Complex.I) * (y : ℂ) ^ ((w.im : ℂ) * Complex.I) =
        (((m : ℝ) * y : ℝ) : ℂ) ^ ((w.im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hm0.le hy.le, Complex.ofReal_natCast]
    have key0 : (a m * (m : ℂ) ^ (w - 1 / 2) * (y : ℂ) ^ (w - 2) +
        -(a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2)) * (y : ℂ) ^ ((w.re : ℂ) - 2)) *
        ((Real.exp (-2 * Real.pi * m * y) : ℝ) : ℂ) =
        (a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2) * (y : ℂ) ^ ((w.re : ℂ) - 2) *
          ((Real.exp (-2 * Real.pi * m * y) : ℝ) : ℂ)) *
        ((((m : ℝ) * y : ℝ) : ℂ) ^ ((w.im : ℂ) * Complex.I) - 1) := by
      rw [e1, e2, ← e3]
      ring
    have r1 : ((w.re : ℂ) - 1 / 2).re = w.re - 1 / 2 := by simp
    have r2 : ((w.re : ℂ) - 2).re = w.re - 2 := by simp
    have P := phase_le (mul_pos hm0 hy) w.im
    have key : ‖(a m * (m : ℂ) ^ (w - 1 / 2) * (y : ℂ) ^ (w - 2) +
        -(a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2)) * (y : ℂ) ^ ((w.re : ℂ) - 2)) *
        ((Real.exp (-2 * Real.pi * m * y) : ℝ) : ℂ)‖ ≤
        ‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2) * (|w.im| * |Real.log (m * y)|) *
          y ^ (w.re - 2) * Real.exp (-2 * Real.pi * m * y) := by
      rw [key0, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_cpow_eq_rpow_re_of_pos hy, nr_exp,
        r1, r2]
      calc ‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2) * y ^ (w.re - 2) * Real.exp (-2 * Real.pi * m * y) *
            ‖(((m : ℝ) * y : ℝ) : ℂ) ^ ((w.im : ℂ) * Complex.I) - 1‖
          ≤ ‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2) * y ^ (w.re - 2) * Real.exp (-2 * Real.pi * m * y) *
            (|w.im| * |Real.log (m * y)|) := mul_le_mul_of_nonneg_left P (by positivity)
        _ = _ := by ring
    exact key
  · intro m hm y hy
    have hm1 := mem_Icc_one hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hω : 0 < min 1 y ^ (1 + κ) := Real.rpow_pos_of_pos (lt_min one_pos hy) _
    have E : (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2) * (|w.im| * |Real.log (m * y)|) *
        y ^ (w.re - 2) * Real.exp (-2 * Real.pi * m * y)) ^ 2 * y ^ 2 / min 1 y ^ (1 + κ) =
        (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * Real.exp (-(4 * Real.pi * m * y)) *
          (Real.log (m * y) ^ 2 * (y ^ (2 * w.re - 2) / min 1 y ^ (1 + κ))) := by
      rw [show (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2) * (|w.im| * |Real.log (m * y)|) *
          y ^ (w.re - 2) * Real.exp (-2 * Real.pi * m * y)) ^ 2 * y ^ 2 =
          (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * (|w.im| ^ 2 * |Real.log (m * y)| ^ 2) *
            ((y ^ (w.re - 2)) ^ 2 * y ^ 2) * Real.exp (-2 * Real.pi * m * y) ^ 2 by ring,
        rpow_sq_mul_sq hy, exp_sq_eq, sq_abs, sq_abs,
        show 2 * (w.re - 2) + 2 = 2 * w.re - 2 by ring]
      ring
    have W := rpow_div_wt_le hy (κ := κ) (2 * w.re - 2)
    have Lb := log_sq_le (mul_pos hm0 hy)
    have hW0 : 0 ≤ y ^ (2 * w.re - 2) / min 1 y ^ (1 + κ) := by positivity
    have r1 : y ^ ((2 * w.re - 2) - (1 + κ)) = y ^ ((2 * w.re - 2 - κ) - 1) := by
      congr 1; ring
    have r2 : y ^ (2 * w.re - 2) = y ^ ((2 * w.re - 1) - 1) := by
      congr 1; ring
    have key : (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2) * (|w.im| * |Real.log (m * y)|) *
        y ^ (w.re - 2) * Real.exp (-2 * Real.pi * m * y)) ^ 2 * y ^ 2 / min 1 y ^ (1 + κ) ≤
        (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * 64 *
        ((((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ)) *
          (y ^ ((2 * w.re - 2 - κ) - 1) + y ^ ((2 * w.re - 1) - 1)) *
          Real.exp (-(4 * Real.pi * m * y))) := by
      rw [E]
      calc (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * Real.exp (-(4 * Real.pi * m * y)) *
            (Real.log (m * y) ^ 2 * (y ^ (2 * w.re - 2) / min 1 y ^ (1 + κ)))
          ≤ (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * Real.exp (-(4 * Real.pi * m * y)) *
            ((64 * (((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ))) *
              (y ^ ((2 * w.re - 2) - (1 + κ)) + y ^ (2 * w.re - 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul Lb W hW0 (by positivity)
        _ = _ := by rw [r1, r2]; ring
    exact key
  · intro m hm
    exact Integrable.const_mul (diff_Im hκ hκ' hw1 hw2 (mem_Icc_one hm)).1 _
  · have hper : ∀ m ∈ Finset.Icc 1 M, ∫ y in Set.Ioi (0 : ℝ),
        (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * 64 *
        ((((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ)) *
          (y ^ ((2 * w.re - 2 - κ) - 1) + y ^ ((2 * w.re - 1) - 1)) *
          Real.exp (-(4 * Real.pi * m * y))) ≤
        184320 * w.im ^ 2 * (‖a m‖ ^ 2 * (m : ℝ) ^ (1 + κ)) := by
      intro m hm
      rw [integral_const_mul]
      have h := (diff_Im hκ hκ' hw1 hw2 (mem_Icc_one hm)).2
      calc _ ≤ (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * 64 *
            (2880 * (m : ℝ) ^ (-(2 * w.re - 2 - κ))) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 184320 * w.im ^ 2 * (‖a m‖ ^ 2 *
            (((m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * (m : ℝ) ^ (-(2 * w.re - 2 - κ)))) := by ring
        _ = _ := by rw [pow_combine (mem_Icc_one hm) w.re κ _ (by ring)]
    calc 25 / κ * ∑ m ∈ Finset.Icc 1 M, ∫ y in Set.Ioi (0 : ℝ),
          (‖a m‖ * (m : ℝ) ^ (w.re - 1 / 2)) ^ 2 * w.im ^ 2 * 64 *
          ((((m : ℝ) * y) ^ (1 / 4 : ℝ) + ((m : ℝ) * y) ^ (-(1 / 4) : ℝ)) *
            (y ^ ((2 * w.re - 2 - κ) - 1) + y ^ ((2 * w.re - 1) - 1)) *
            Real.exp (-(4 * Real.pi * m * y)))
        ≤ 25 / κ * ∑ m ∈ Finset.Icc 1 M, 184320 * w.im ^ 2 * (‖a m‖ ^ 2 * (m : ℝ) ^ (1 + κ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) hK.le
      _ = 25 / κ * (184320 * w.im ^ 2) *
          ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 * (m : ℝ) ^ (1 + κ) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 25 / κ * (184320 * w.im ^ 2) *
          ((M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_weight_le hκ.le M a) (by positivity)
      _ = _ := by ring

/-- L2F-vector form of assembly Lemma 3.3: `‖U_t − U_0‖²` with `w = σ_U + i t`
(or `‖H_t − H_0‖²` with `w = σ_H − i t`). -/
theorem norm_sq_PL2diff_le {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hmaj : cosetMajorantStatement κ (25 / κ)) {w : ℂ} (hw1 : 3 / 2 ≤ w.re) (hw2 : w.re ≤ 7 / 2)
    (M : ℕ) (a : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Icc 1 M, ((a m * (m : ℂ) ^ (w - 1 / 2)) • PL2 m w -
        (a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2)) • PL2 m (w.re : ℂ))‖ ^ 2
      ≤ (4608000 / κ) * w.im ^ 2 * (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have hs1 : 1 < w.re := by linarith
  have hs2 : 1 < (w.re : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have e : ∑ m ∈ Finset.Icc 1 M, ((a m * (m : ℂ) ^ (w - 1 / 2)) • PL2 m w -
        (a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2)) • PL2 m (w.re : ℂ)) =
      toL2 (comb2 (Finset.Icc 1 M) (fun m => a m * (m : ℂ) ^ (w - 1 / 2))
        (fun m => -(a m * (m : ℂ) ^ ((w.re : ℂ) - 1 / 2))) w (w.re : ℂ)) := by
    rw [toL2_comb2 (fun m hm => mem_Icc_one hm) _ _ hs1 hs2]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [neg_smul, ← sub_eq_add_neg]
  rw [e]
  exact norm_sq_diff_w hκ hκ' hmaj hw1 hw2 M a

/-- assembly Lemma 3.3, explicit constant, blueprint form. -/
theorem norm_sq_Udiff_explicit {κ σ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hmaj : cosetMajorantStatement κ (25 / κ)) (hσ1 : 3 / 2 ≤ σ) (hσ2 : σ ≤ 7 / 2)
    (t : ℝ) (M : ℕ) (a : ℕ → ℂ) :
    ‖toL2 (fun z => ∑ m ∈ Finset.Icc 1 M, a m *
        ((m : ℂ) ^ ((σ : ℂ) - 1 / 2 + t * Complex.I) * poinc m (σ + t * Complex.I) z
          - (m : ℂ) ^ ((σ : ℂ) - 1 / 2) * poinc m σ z))‖ ^ 2
      ≤ (4608000 / κ) * t ^ 2 * (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have hre : ((σ : ℂ) + t * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + t * Complex.I).im = t := by simp
  have e : (fun z => ∑ m ∈ Finset.Icc 1 M, a m *
        ((m : ℂ) ^ ((σ : ℂ) - 1 / 2 + t * Complex.I) * poinc m (σ + t * Complex.I) z
          - (m : ℂ) ^ ((σ : ℂ) - 1 / 2) * poinc m σ z)) =
      comb2 (Finset.Icc 1 M) (fun m => a m * (m : ℂ) ^ ((σ : ℂ) + t * Complex.I - 1 / 2))
        (fun m => -(a m * (m : ℂ) ^ ((((σ : ℂ) + t * Complex.I).re : ℂ) - 1 / 2)))
        ((σ : ℂ) + t * Complex.I) ((((σ : ℂ) + t * Complex.I).re : ℂ)) := by
    funext z
    simp only [comb2]
    rw [hre, show (σ : ℂ) + t * Complex.I - 1 / 2 = (σ : ℂ) - 1 / 2 + t * Complex.I by ring]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  rw [e]
  have h := norm_sq_diff_w hκ hκ' hmaj (w := (σ : ℂ) + t * Complex.I)
    (by rw [hre]; exact hσ1) (by rw [hre]; exact hσ2) M a
  rw [him] at h
  exact h

/-- assembly Lemma 3.3 in the blueprint form (existential constant; `C = 4608000` works). -/
theorem norm_sq_Udiff_le : ∃ C : ℝ, 0 < C ∧ ∀ {κ σ : ℝ}, 0 < κ → κ ≤ 1 / 2 →
    cosetMajorantStatement κ (25 / κ) → 3 / 2 ≤ σ → σ ≤ 7 / 2 →
    ∀ (t : ℝ) (M : ℕ) (a : ℕ → ℂ),
    ‖toL2 (fun z => ∑ m ∈ Finset.Icc 1 M, a m *
        ((m : ℂ) ^ ((σ : ℂ) - 1 / 2 + t * Complex.I) * poinc m (σ + t * Complex.I) z
          - (m : ℂ) ^ ((σ : ℂ) - 1 / 2) * poinc m σ z))‖ ^ 2
      ≤ (C / κ) * t ^ 2 * (M : ℝ) ^ (1 + κ) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 :=
  ⟨4608000, by norm_num, fun hκ hκ' hmaj hσ1 hσ2 t M a =>
    norm_sq_Udiff_explicit hκ hκ' hmaj hσ1 hσ2 t M a⟩

end DISoft.SR
