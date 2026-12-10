import Mathlib
import Conjectures.Goldbach.Hardy1916CircleAndDivisorOmegaQuarter.LaplaceComparison

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Hardy1916Circle

private theorem gaussian_reciprocal (b : ℝ) (hb : 0 ≤ b) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 + (b / x) ^ 2))) =
      Real.sqrt Real.pi / 2 * Real.exp (-2 * b) := by
  rcases hb.eq_or_lt with rfl | hb
  · simpa using integral_gaussian_Ioi 1
  let g : ℝ → ℝ := fun x => Real.exp (-(x ^ 2))
  let φ : ℝ → ℝ := fun x => x - b / x
  let ψ : ℝ → ℝ := fun x => b / x
  let d : ℝ → ℝ := fun x => b / x ^ 2
  have hφ' (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt φ (1 + d x) (Ioi 0) x := by
    have hx' : x ≠ 0 := ne_of_gt hx
    have h := (hasDerivAt_id x).sub ((hasDerivAt_const x b).div (hasDerivAt_id x) hx')
    simpa [φ, d, neg_div, Pi.sub_def, Pi.div_def, id] using h.hasDerivWithinAt (s := Ioi 0)
  have hψ' (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt ψ (-d x) (Ioi 0) x := by
    have hx' : x ≠ 0 := ne_of_gt hx
    have h := (hasDerivAt_const x b).div (hasDerivAt_id x) hx'
    simpa [ψ, d, neg_div, Pi.div_def, id] using h.hasDerivWithinAt (s := Ioi 0)
  have hψpos {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : ψ x ∈ Ioi (0 : ℝ) := div_pos hb hx
  have hψψ {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : ψ (ψ x) = x := by
    simp [ψ, hb.ne']
  have hψinj : InjOn ψ (Ioi 0) := by
    intro x hx y hy h
    rw [← hψψ hx, ← hψψ hy, h]
  have hφinj : InjOn φ (Ioi 0) := by
    apply (show StrictMonoOn φ (Ioi 0) from ?_).injOn
    intro x hx y hy hxy
    have hh : ψ y ≤ ψ x := div_le_div_of_nonneg_left hb.le hx hxy.le
    change x - ψ x < y - ψ y
    linarith
  have hψimage : ψ '' Ioi 0 = Ioi 0 := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hψpos hy, fun hx => ⟨ψ x, hψpos hx, hψψ hx⟩⟩
  have hφimage : φ '' Ioi 0 = univ := by
    ext y
    simp only [mem_univ, iff_true]
    let z := Real.sqrt (y ^ 2 + 4 * b)
    have hz : z ^ 2 = y ^ 2 + 4 * b := Real.sq_sqrt (by positivity)
    have hzpos : 0 ≤ z := Real.sqrt_nonneg _
    have hzlt : -y < z := by
      by_contra! h
      have hh := sq_le_sq' (by linarith : -(-y) ≤ z) h
      nlinarith
    let x := (y + z) / 2
    have hx : 0 < x := by dsimp [x]; linarith
    refine ⟨x, hx, ?_⟩
    dsimp [φ]
    field_simp
    dsimp [x]
    nlinarith
  have hg : Integrable g := by
    simpa [g] using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hgg : IntegrableOn (fun x => g (φ x)) (Ioi 0) := by
    apply (hg.const_mul (Real.exp (2 * b))).integrableOn.mono'
    · dsimp [g, φ]
      exact (by fun_prop : Measurable (fun x : ℝ => Real.exp (-((x - b / x) ^ 2)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [g, φ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hx' : x ≠ 0 := ne_of_gt hx
      have hm : x * (b / x) = b := by field_simp
      nlinarith [sq_nonneg (b / x)]
  have hψfun (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : g (φ (ψ x)) = g (φ x) := by
    have h : φ (ψ x) = -φ x := by
      change ψ x - ψ (ψ x) = -(x - ψ x)
      rw [hψψ hx]
      ring
    simp [g, h]
  have hψint : (∫ x in Ioi 0, d x * g (φ x)) = ∫ x in Ioi 0, g (φ x) := by
    symm
    calc
      (∫ x in Ioi 0, g (φ x)) = ∫ x in ψ '' Ioi 0, g (φ x) := by rw [hψimage]
      _ = _ := by
        rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ' hψinj]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [hψfun x hx, abs_neg, abs_of_nonneg (div_nonneg hb.le (sq_nonneg x)), smul_eq_mul]
  have hψintegrable : IntegrableOn (fun x => d x * g (φ x)) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ' hψinj
      (fun x => g (φ x))).mp (by rw [hψimage]; exact hgg)
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hψfun x hx, abs_neg, abs_of_nonneg (div_nonneg hb.le (sq_nonneg x)), smul_eq_mul]
  have hφint : (∫ x, g x) = ∫ x in Ioi 0, (g (φ x) + d x * g (φ x)) := calc
    (∫ x, g x) = ∫ x in φ '' Ioi 0, g x := by rw [hφimage, setIntegral_univ]
    _ = _ := by
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ' hφinj]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_nonneg (by dsimp [d]; positivity), smul_eq_mul, add_mul, one_mul]
  rw [integral_add hgg hψintegrable, hψint, show (∫ x, g x) = Real.sqrt Real.pi by
    simpa [g] using integral_gaussian 1] at hφint
  calc
    (∫ x in Ioi 0, Real.exp (-(x ^ 2 + (b / x) ^ 2))) =
      ∫ x in Ioi 0, Real.exp (-2 * b) * g (φ x) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        dsimp [g, φ]
        rw [← Real.exp_add]
        congr 1
        have hx' : x ≠ 0 := ne_of_gt hx
        have hm : x * (b / x) = b := by field_simp
        nlinarith
    _ = _ := by
      rw [integral_const_mul, show (∫ x in Ioi 0, g (φ x)) = Real.sqrt Real.pi / 2 by linarith]
      ring

noncomputable def energy (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2

theorem energy_nonneg (p : ℤ × ℤ) : 0 ≤ energy p := by unfold energy; positivity

noncomputable def circleDualTerm (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  (s ^ 2 + (4 * (Real.pi : ℂ) ^ 2) * (energy p : ℂ)) ^ (-(3 / 2) : ℂ)

private theorem summable_prod_real {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ m, 0 ≤ f m) (hg0 : ∀ m, 0 ≤ g m) :
    Summable (fun p : ℤ × ℤ => f p.1 * g p.2) := by
  apply (summable_prod_of_nonneg (f := fun p : ℤ × ℤ => f p.1 * g p.2)
    (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))).2
  exact ⟨fun m => hg.mul_left (f m), by simpa only [tsum_mul_left] using hf.mul_right (∑' m, g m)⟩

private theorem summable_int_exp_abs {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-c * |(m : ℝ)|)) := by
  have h : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [← Real.exp_nat_mul] at h
  constructor <;> simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm] using h

theorem summable_radial_exp {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ => Real.exp (-c * Real.sqrt (energy p))) := by
  have hh := summable_int_exp_abs (c := c / 2) (by positivity)
  apply (summable_prod_real hh hh (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).of_nonneg_of_le
  · exact fun _ => (Real.exp_pos _).le
  · intro p
    have h₁ : |(p.1 : ℝ)| ≤ Real.sqrt (energy p) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      unfold energy
      linarith [sq_nonneg (p.2 : ℝ)]
    have h₂ : |(p.2 : ℝ)| ≤ Real.sqrt (energy p) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      unfold energy
      linarith [sq_nonneg (p.1 : ℝ)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h₁), mul_nonneg hc.le (sub_nonneg.mpr h₂)])

private theorem summable_int_inv_sq_rpow :
    Summable (fun m : ℤ => (1 + (m : ℝ) ^ 2) ^ (-(3 / 4) : ℝ)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  suffices h : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2) ^ (-(3 / 4) : ℝ)) by
    exact ⟨by simpa using h, by simpa using h⟩
  rw [← summable_nat_add_iff 1]
  have h := (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow.mpr (show (-(3 / 2) : ℝ) < -1 by norm_num))
  apply h.of_nonneg_of_le
  · intro n
    positivity
  intro n
  have h₁ : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [show (-(3 / 2) : ℝ) = (2 : ℝ) * (-(3 / 4) : ℝ) by norm_num,
    Real.rpow_mul h₁.le, Real.rpow_two]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos h₁) (by nlinarith) (by norm_num)

theorem summable_energy_rpow :
    Summable (fun p : ℤ × ℤ => (1 + energy p) ^ (-(3 / 2) : ℝ)) := by
  have hh := summable_int_inv_sq_rpow
  apply (summable_prod_real hh hh (fun _ => by positivity) (fun _ => by positivity)).of_nonneg_of_le
  · exact fun p => Real.rpow_nonneg (by linarith [energy_nonneg p]) _
  intro p
  rw [← Real.mul_rpow (by positivity) (by positivity),
    show (-(3 / 2) : ℝ) = (2 : ℝ) * (-(3 / 4) : ℝ) by norm_num,
    Real.rpow_mul (by linarith [energy_nonneg p]), Real.rpow_two]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  unfold energy
  nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ), mul_nonneg (sq_nonneg (p.1 : ℝ)) (sq_nonneg (p.2 : ℝ))]

theorem energy_ge_one {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ energy p := by
  have hh {m : ℤ} (hm : m ≠ 0) : 1 ≤ m ^ 2 := by
    rcases lt_or_gt_of_ne hm with h | h
    · have h' : m ≤ -1 := by omega
      nlinarith
    · have h' : 1 ≤ m := by omega
      nlinarith
  unfold energy
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hy => hp (Prod.ext hx hy)
    have h : (1 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by exact_mod_cast hh hy
    linarith [sq_nonneg (p.1 : ℝ)]
  · have h : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by exact_mod_cast hh hx
    linarith [sq_nonneg (p.2 : ℝ)]

theorem summable_energy_rpow_nonzero :
    Summable (fun p : {p : ℤ × ℤ // p ≠ 0} => energy p.1 ^ (-(3 / 2) : ℝ)) := by
  have h := summable_energy_rpow.subtype (fun p : ℤ × ℤ => p ≠ 0)
  apply (h.mul_left (2 ^ (3 / 2 : ℝ))).of_nonneg_of_le
  · intro p
    positivity [energy_nonneg p.1]
  · intro p
    have hp := energy_ge_one p.2
    change energy p.1 ^ (-(3 / 2) : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * (1 + energy p.1) ^ (-(3 / 2) : ℝ)
    rw [show (2 : ℝ) ^ (3 / 2 : ℝ) = (1 / 2 : ℝ) ^ (-(3 / 2) : ℝ) by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv],
      ← Real.mul_rpow (by norm_num) (by positivity [energy_nonneg p.1])]
    exact Real.rpow_le_rpow_of_nonpos (by positivity [energy_nonneg p.1]) (by linarith) (by norm_num)

private theorem integral_radial_weight {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-(s ^ 2 * x ^ 2 + q / (4 * x ^ 2)))) =
      Real.sqrt Real.pi / (2 * s) * Real.exp (-(s * Real.sqrt q)) := by
  let b := s * Real.sqrt q / 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h := integral_comp_mul_left_Ioi (fun x => Real.exp (-(x ^ 2 + (b / x) ^ 2))) 0 hs
  simp only [mul_zero, smul_eq_mul, gaussian_reciprocal b hb] at h
  calc
    _ = (∫ x in Ioi (0 : ℝ), Real.exp (-((s * x) ^ 2 + (b / (s * x)) ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : x ≠ 0 := ne_of_gt (mem_Ioi.mp hx)
      have hq' : (b / (s * x)) ^ 2 = q / (4 * x ^ 2) := by
        dsimp [b]
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hq]
        field_simp
        ring
      rw [hq', mul_pow]
    _ = _ := by
      rw [h, show -2 * b = -(s * Real.sqrt q) by dsimp [b]; ring]
      field_simp

private theorem integral_quadratic_gaussian {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2))) =
      Real.sqrt Real.pi / 4 * (1 / a) ^ (3 / 2 : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (3 / 2 : ℝ) by norm_num) ha
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) zero_lt_two] at h
  norm_num at h
  have hγ : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hγ] at h
  have hl : (∫ x in Ioi (0 : ℝ), (2 * x) *
      ((x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * Real.exp (-(a * x ^ 2)))) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_pos hx]
    ring
  rw [hl] at h
  rw [one_div]
  linear_combination h / 2

private theorem summable_int_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-a * (m : ℝ) ^ 2)) := by
  apply (summable_int_exp_abs ha).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro m
  apply Real.exp_le_exp.mpr
  have hm : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    have h : |m| ≤ m ^ 2 := by
      rcases le_or_gt 0 m with h | h
      · rw [abs_of_nonneg h]
        rcases h.eq_or_lt with rfl | h
        · norm_num
        · have h' : 1 ≤ m := by omega
          nlinarith [mul_nonneg (sub_nonneg.mpr h') (le_of_lt h)]
      · rw [abs_of_neg h]
        have h' : m ≤ -1 := by omega
        nlinarith [mul_nonneg (show 0 ≤ -(m + 1) by linarith) (neg_nonneg.mpr h.le)]
    exact_mod_cast h
  exact mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr ha.le)

private theorem heat_theta {a : ℝ} (ha : 0 < a) :
    (∑' p : ℤ × ℤ, Real.exp (-Real.pi * a * energy p)) =
      (∑' m : ℤ, Real.exp (-Real.pi * a * (m : ℝ) ^ 2)) ^ 2 := by
  let f : ℤ → ℝ := fun m => Real.exp (-Real.pi * a * (m : ℝ) ^ 2)
  have hf : Summable f := by
    simpa [f, neg_mul] using summable_int_gaussian (mul_pos Real.pi_pos ha)
  rw [pow_two]
  change _ = (∑' m, f m) * ∑' m, f m
  rw [hf.tsum_mul_tsum hf (summable_prod_real hf hf (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le))]
  apply tsum_congr
  intro p
  simp only [f, energy, mul_add, Real.exp_add]

private theorem heat_inversion {a : ℝ} (ha : 0 < a) :
    (∑' p : ℤ × ℤ, Real.exp (-Real.pi * a * energy p)) =
      a⁻¹ * ∑' p : ℤ × ℤ, Real.exp (-Real.pi * a⁻¹ * energy p) := by
  rw [heat_theta ha, heat_theta (inv_pos.mpr ha), Real.tsum_exp_neg_mul_int_sq ha]
  simp only [div_eq_mul_inv, one_mul, mul_pow]
  rw [← show Real.sqrt a = a ^ (2⁻¹ : ℝ) by rw [Real.sqrt_eq_rpow, one_div], inv_pow,
    Real.sq_sqrt ha.le]

private theorem heat_summable (s : ℝ) (hs : 0 < s) :
    Summable (fun p : ℤ × ℤ => (1 / (s ^ 2 + 4 * Real.pi ^ 2 * energy p)) ^ (3 / 2 : ℝ)) := by
  let m := min (s ^ 2) (4 * Real.pi ^ 2)
  have hm : 0 < m := lt_min (by positivity) (by positivity [Real.pi_pos])
  have hd (p : ℤ × ℤ) : m * (1 + energy p) ≤ s ^ 2 + 4 * Real.pi ^ 2 * energy p := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (s ^ 2) (4 * Real.pi ^ 2)) (energy_nonneg p)
    linarith [min_le_left (s ^ 2) (4 * Real.pi ^ 2)]
  apply (summable_energy_rpow.mul_left (m ^ (-(3 / 2) : ℝ))).of_nonneg_of_le
  · intro p
    positivity [energy_nonneg p, Real.pi_pos]
  · intro p
    rw [← Real.mul_rpow hm.le (by positivity [energy_nonneg p]), one_div,
      Real.inv_rpow (by positivity [energy_nonneg p, Real.pi_pos]),
      ← Real.rpow_neg (by positivity [energy_nonneg p, Real.pi_pos])]
    exact Real.rpow_le_rpow_of_nonpos (by positivity [energy_nonneg p]) (hd p) (by norm_num)

private theorem real_circle_transform {s : ℝ} (hs : 0 < s) :
    (∑' p : ℤ × ℤ, Real.exp (-s * Real.sqrt (energy p))) =
      2 * Real.pi * s *
        ∑' p : ℤ × ℤ, (1 / (s ^ 2 + 4 * Real.pi ^ 2 * energy p)) ^ (3 / 2 : ℝ) := by
  let F : (ℤ × ℤ) → ℝ → ℝ := fun p x =>
    Real.exp (-(s ^ 2 * x ^ 2 + energy p / (4 * x ^ 2)))
  let G : (ℤ × ℤ) → ℝ → ℝ := fun p x =>
    4 * Real.pi * (x ^ 2 * Real.exp (-((s ^ 2 + 4 * Real.pi ^ 2 * energy p) * x ^ 2)))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hFint (p : ℤ × ℤ) : Integrable (F p) μ := by
    apply (integrable_exp_neg_mul_sq (sq_pos_of_pos hs)).integrableOn.mono'
    · dsimp [F]
      exact (by fun_prop : Measurable (F p)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with x hx
      simp only [F, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      linarith [div_nonneg (energy_nonneg p) (by positivity : 0 ≤ 4 * x ^ 2)]
  have hGint (p : ℤ × ℤ) : Integrable (G p) μ := by
    dsimp [G, μ]
    apply Integrable.const_mul
    change IntegrableOn _ (Ioi (0 : ℝ))
    have ha : 0 < s ^ 2 + 4 * Real.pi ^ 2 * energy p := by positivity [energy_nonneg p]
    simpa only [Real.rpow_two, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := s ^ 2 + 4 * Real.pi ^ 2 * energy p)
        (s := 2) ha (by norm_num))
  have hFform (p : ℤ × ℤ) :
      (∫ x, F p x ∂μ) = (Real.sqrt Real.pi / (2 * s)) * Real.exp (-(s * Real.sqrt (energy p))) :=
    integral_radial_weight hs (energy_nonneg p)
  have hGform (p : ℤ × ℤ) :
      (∫ x, G p x ∂μ) = Real.pi * Real.sqrt Real.pi *
        (1 / (s ^ 2 + 4 * Real.pi ^ 2 * energy p)) ^ (3 / 2 : ℝ) := by
    rw [show G p = _ by rfl, integral_const_mul,
      integral_quadratic_gaussian (by positivity [energy_nonneg p])]
    ring
  have hFsum : Summable (fun p => ∫ x, ‖F p x‖ ∂μ) := by
    simp only [F, Real.norm_of_nonneg (Real.exp_pos _).le]
    change Summable (fun p => ∫ x, F p x ∂μ)
    simpa only [hFform, neg_mul] using
      (summable_radial_exp hs).mul_left (Real.sqrt Real.pi / (2 * s))
  have hGsum : Summable (fun p => ∫ x, ‖G p x‖ ∂μ) := by
    have hnorm (p : ℤ × ℤ) (x : ℝ) : ‖G p x‖ = G p x := by
      apply Real.norm_of_nonneg
      dsimp [G]
      positivity [Real.pi_pos]
    simp only [hnorm]
    simp_rw [hGform]
    exact (heat_summable s hs).mul_left _
  have hpoint (x : ℝ) (hx : x ∈ Ioi 0) : (∑' p, F p x) = ∑' p, G p x := by
    let a := (4 * Real.pi * x ^ 2)⁻¹
    have hapos : 0 < a := by dsimp [a]; positivity [mem_Ioi.mp hx, Real.pi_pos]
    have hax : a⁻¹ = 4 * Real.pi * x ^ 2 := inv_inv _
    have hp : Real.pi * a = (4 * x ^ 2)⁻¹ := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, ne_of_gt (mem_Ioi.mp hx)]
    have hF (p : ℤ × ℤ) : F p x =
        Real.exp (-(s ^ 2 * x ^ 2)) * Real.exp (-Real.pi * a * energy p) := by
      dsimp [F]
      rw [← Real.exp_add]
      congr 1
      rw [neg_mul, hp, div_eq_mul_inv]
      ring
    have hG (p : ℤ × ℤ) : G p x =
        Real.exp (-(s ^ 2 * x ^ 2)) * (a⁻¹ * Real.exp (-Real.pi * a⁻¹ * energy p)) := by
      dsimp [G]
      have he : -((s ^ 2 + 4 * Real.pi ^ 2 * energy p) * x ^ 2) =
          -(s ^ 2 * x ^ 2) + -Real.pi * a⁻¹ * energy p := by rw [hax]; ring
      rw [he, Real.exp_add, hax]
      ring
    simp_rw [hF, hG, tsum_mul_left]
    rw [heat_inversion hapos]
  have hmain : (∑' p, ∫ x, F p x ∂μ) = ∑' p, ∫ x, G p x ∂μ := by
    rw [integral_tsum_of_summable_integral_norm hFint hFsum,
      integral_tsum_of_summable_integral_norm hGint hGsum]
    exact setIntegral_congr_fun measurableSet_Ioi hpoint
  simp only [hFform, hGform, tsum_mul_left] at hmain
  field_simp [hs.ne'] at hmain
  convert hmain using 1
  · exact tsum_congr fun p => by rw [neg_mul]
  · rw [mul_assoc (2 : ℝ), mul_comm Real.pi s, ← mul_assoc]
    congr 1
    exact tsum_congr fun p => by ring_nf

private noncomputable def dualDen (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  s ^ 2 + (4 * (Real.pi : ℂ) ^ 2) * (energy p : ℂ)

private theorem dualDen_slitPlane {s : ℂ} (hs : 0 < s.re) (p : ℤ × ℤ) :
    dualDen s p ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [dualDen, pow_two, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, add_zero]
  by_cases hi : s.im = 0
  · left
    rw [hi, zero_mul, sub_zero]
    positivity [energy_nonneg p, Real.pi_pos]
  · right
    intro h
    have hm : s.re * s.im ≠ 0 := mul_ne_zero hs.ne' hi
    apply hm
    linarith

private theorem dualDen_norm_lb {s : ℂ} (hs : 0 ≤ s.re) (p : ℤ × ℤ) :
    s.re ^ 2 ≤ ‖dualDen s p‖ := by
  let b : ℝ := 2 * Real.pi * Real.sqrt (energy p)
  let z : ℂ := (b : ℂ) * Complex.I
  have hb : b ^ 2 = 4 * Real.pi ^ 2 * energy p := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (energy_nonneg p)]
    ring
  have hz : z ^ 2 = -((4 * Real.pi ^ 2 * energy p : ℝ) : ℂ) := by
    dsimp [z]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hb]
    ring
  have he : dualDen s p = (s + z) * (s - z) := by
    rw [dualDen, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← neg_neg ((4 * Real.pi ^ 2 * energy p : ℝ) : ℂ), ← hz]
    ring
  have hre : z.re = 0 := by simp [z]
  rw [he, norm_mul, pow_two]
  apply mul_le_mul _ _ hs (norm_nonneg _)
  · have h := Complex.re_le_norm (s + z)
    simpa [hre] using h
  · have h := Complex.re_le_norm (s - z)
    simpa [hre] using h

private theorem dualBound {d M : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : ℂ), d ≤ s.re → ‖s‖ ≤ M → ∀ p : ℤ × ℤ,
      ‖circleDualTerm s p‖ ≤ B * (1 + energy p) ^ (-(3 / 2) : ℝ) := by
  let K : ℝ := (d ^ 2)⁻¹ + (1 + M ^ 2 / d ^ 2) / (4 * Real.pi ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity [Real.pi_pos]
  refine ⟨(K⁻¹) ^ (-(3 / 2) : ℝ), by positivity, fun s hs hsM p => ?_⟩
  have hq : 0 ≤ energy p := energy_nonneg p
  have hD : d ^ 2 ≤ ‖dualDen s p‖ :=
    (pow_le_pow_left₀ hd.le hs 2).trans (dualDen_norm_lb (hd.le.trans hs) p)
  have hL : 1 ≤ (d ^ 2)⁻¹ * ‖dualDen s p‖ := by
    calc
      1 = (d ^ 2)⁻¹ * d ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have hR : 4 * Real.pi ^ 2 * energy p ≤ ‖dualDen s p‖ + M ^ 2 := by
    have he : ((4 * Real.pi ^ 2 * energy p : ℝ) : ℂ) = dualDen s p - s ^ 2 := by
      simp only [dualDen, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      ring
    calc
      _ = ‖((4 * Real.pi ^ 2 * energy p : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖dualDen s p‖ + ‖s ^ 2‖ := by rw [he]; exact norm_sub_le _ _
      _ ≤ _ := by rw [norm_pow]; gcongr
  have hMul : energy p ≤ ((1 + M ^ 2 / d ^ 2) / (4 * Real.pi ^ 2)) * ‖dualDen s p‖ := by
    have hh : M ^ 2 ≤ (M ^ 2 / d ^ 2) * ‖dualDen s p‖ := by
      calc
        M ^ 2 = (M ^ 2 / d ^ 2) * d ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity [Real.pi_pos])]
    nlinarith
  have htotal : K⁻¹ * (1 + energy p) ≤ ‖dualDen s p‖ := by
    rw [inv_mul_eq_div, div_le_iff₀ hK]
    dsimp [K]
    linarith
  change ‖dualDen s p ^ (-(3 / 2) : ℂ)‖ ≤ _
  rw [← show (((-(3 / 2) : ℝ) : ℂ)) = (-(3 / 2) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, ← Real.mul_rpow (inv_nonneg.mpr hK.le) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) htotal (by norm_num)

theorem summable_circleDualTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (fun p : ℤ × ℤ => circleDualTerm s p) := by
  obtain ⟨B, -, hB⟩ := dualBound (M := ‖s‖) hs
  exact (summable_energy_rpow.mul_left B).of_norm_bounded (hB s le_rfl le_rfl)

private theorem differentiable_radialSum :
    DifferentiableOn ℂ
      (fun s : ℂ => ∑' p : ℤ × ℤ, Complex.exp (-s * (Real.sqrt (energy p) : ℂ)))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let d := s.re / 2
  let U := {z : ℂ | d < z.re}
  have hd : 0 < d := by dsimp [d]; positivity
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsu : s ∈ U := by dsimp [U, d]; linarith
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm (U := U) (summable_radial_exp hd)
    (fun p => (by fun_prop : DifferentiableOn ℂ
      (fun z : ℂ => Complex.exp (-z * (Real.sqrt (energy p) : ℂ))) U)) hU
    (fun p z hz => by
      change d < z.re at hz
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.neg_re]
      apply Real.exp_le_exp.mpr
      gcongr)
  exact (hdiff.differentiableAt (hU.mem_nhds hsu)).differentiableWithinAt

private theorem differentiable_dualSum :
    DifferentiableOn ℂ (fun s : ℂ => ∑' p : ℤ × ℤ, circleDualTerm s p) {s : ℂ | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let d := s.re / 2
  let M := ‖s‖ + 1
  let U := {z : ℂ | d < z.re} ∩ {z : ℂ | ‖z‖ < M}
  have hd : 0 < d := by dsimp [d]; positivity
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsu : s ∈ U := ⟨by dsimp [d]; linarith, by dsimp [M]; linarith⟩
  obtain ⟨B, -, hB⟩ := dualBound (M := M) hd
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (summable_energy_rpow.mul_left B)
    (fun p => fun z hz => by
      change DifferentiableWithinAt ℂ (fun t => dualDen t p ^ (-(3 / 2) : ℂ)) U z
      have hD : DifferentiableAt ℂ (fun t => dualDen t p) z := by unfold dualDen; fun_prop
      exact (hD.cpow_const (dualDen_slitPlane (hd.trans hz.1) p)).differentiableWithinAt) hU
    (fun p z hz => hB z (le_of_lt hz.1) (le_of_lt hz.2) p)
  exact (hdiff.differentiableAt (hU.mem_nhds hsu)).differentiableWithinAt

private theorem circle_transform_ofReal {s : ℝ} (hs : 0 < s) :
    (∑' p : ℤ × ℤ, Complex.exp (-(s : ℂ) * (Real.sqrt (energy p) : ℂ))) =
      2 * (Real.pi : ℂ) * (s : ℂ) * ∑' p : ℤ × ℤ, circleDualTerm (s : ℂ) p := by
  have h := congrArg Complex.ofReal (real_circle_transform hs)
  simp only [Complex.ofReal_tsum, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat] at h
  convert h using 1
  congr 1
  apply tsum_congr
  intro p
  have hD : 0 ≤ s ^ 2 + 4 * Real.pi ^ 2 * energy p := by positivity [energy_nonneg p]
  rw [one_div, Real.inv_rpow hD, ← Real.rpow_neg hD, Complex.ofReal_cpow hD]
  push_cast
  rfl

theorem circle_transform_full {s : ℂ} (hs : 0 < s.re) :
    (∑' p : ℤ × ℤ, Complex.exp (-s * (Real.sqrt (energy p) : ℂ))) =
      2 * (Real.pi : ℂ) * s * ∑' p : ℤ × ℤ, circleDualTerm s p := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  let f : ℂ → ℂ := fun z => ∑' p : ℤ × ℤ, Complex.exp (-z * (Real.sqrt (energy p) : ℂ))
  let g : ℂ → ℂ := fun z => 2 * (Real.pi : ℂ) * z * ∑' p : ℤ × ℤ, circleDualTerm z p
  have hf : AnalyticOnNhd ℂ f U := differentiable_radialSum.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact (((differentiableOn_const (2 * (Real.pi : ℂ))).mul differentiableOn_id).mul differentiable_dualSum)
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hpre h1 _ hs
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro V hV hVo
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hV)
  have hε2 : 0 < 1 + ε / 2 := by positivity
  refine ⟨((1 + ε / 2 : ℝ) : ℂ), hball ?_, circle_transform_ofReal hε2, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, show 1 + ε / 2 - 1 = ε / 2 by ring,
      abs_of_pos (by positivity)]
    linarith
  · simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
    linarith

theorem circle_transform {s : ℂ} (hs : 0 < s.re) :
    (∑' p : ℤ × ℤ, Complex.exp (-s * (Real.sqrt (energy p) : ℂ))) - 2 * (Real.pi : ℂ) / s ^ 2 =
      2 * (Real.pi : ℂ) * s * ∑' p : {p : ℤ × ℤ // p ≠ 0}, circleDualTerm s p.1 := by
  classical
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  have hpow : (s ^ (2 : ℕ)) ^ (-(3 / 2) : ℂ) = (s ^ (3 : ℕ))⁻¹ := by
    rw [← Complex.cpow_ofNat_mul' (by linarith [harg.1] : -Real.pi < 2 * s.arg)
      (by linarith [harg.2] : 2 * s.arg ≤ Real.pi),
      show (2 : ℂ) * -(3 / 2) = -3 by ring, Complex.cpow_neg, Complex.cpow_ofNat]
  have h0 : circleDualTerm s 0 = (s ^ (3 : ℕ))⁻¹ := by
    simpa [circleDualTerm, energy] using hpow
  have hsum := (summable_circleDualTerm hs).sum_add_tsum_compl (s := {0})
  have hsplit : (∑' p : ℤ × ℤ, circleDualTerm s p) =
      circleDualTerm s 0 + ∑' p : {p : ℤ × ℤ // p ≠ 0}, circleDualTerm s p.1 := by
    rw [← hsum, Finset.sum_singleton, Finset.coe_singleton]
    congr 1
  rw [circle_transform_full hs, hsplit, h0]
  field_simp
  ring

private theorem energy_ge_two_of_ne_one(p : ℤ × ℤ) (hp : p ≠ 0)
    (h₁ : energy p ≠ 1) : 2 ≤ energy p := by
  have hzero : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro he
    apply hp
    have h1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
  have hone : p.1 ^ 2 + p.2 ^ 2 ≠ 1 := by
    intro he
    apply h₁
    unfold energy
    exact_mod_cast he
  have hp' : 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    have hnonneg := add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)
    omega
  unfold energy
  exact_mod_cast hp'

private theorem circleDenom_expand (δ e : ℝ) :
    ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (e : ℂ) =
      ((δ ^ 2 + 4 * Real.pi ^ 2 * (e - 1) : ℝ) : ℂ) +
        ((4 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
  push_cast
  rw [add_sq, mul_pow, Complex.I_sq]
  ring

private theorem circleDualTerm_norm (s : ℂ) (p : ℤ × ℤ) :
    ‖circleDualTerm s p‖ = ‖s ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (energy p : ℂ)‖ ^ (-(3 / 2) : ℝ) := by
  unfold circleDualTerm
  rw [show (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; norm_num,
    Complex.norm_cpow_real]

private theorem circleDualTerm_tail_norm (δ : ℝ) (p : ℤ × ℤ) (hp : 2 ≤ energy p) :
    ‖circleDualTerm ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) p‖ ≤
      (energy p) ^ (-(3 / 2) : ℝ) := by
  rw [circleDualTerm_norm, circleDenom_expand]
  apply Real.rpow_le_rpow_of_nonpos (by linarith)
  · have hpos : 0 ≤ energy p - 1 := by linarith
    have hpi : (2 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hp' : energy p ≤ δ ^ 2 + 4 * Real.pi ^ 2 * (energy p - 1) := by
      have hprod := mul_le_mul_of_nonneg_right hpi hpos
      linarith [sq_nonneg δ]
    let z : ℂ := ((δ ^ 2 + 4 * Real.pi ^ 2 * (energy p - 1) : ℝ) : ℂ) +
      ((4 * Real.pi * δ : ℝ) : ℂ) * Complex.I
    change energy p ≤ ‖z‖
    have hre : z.re = δ ^ 2 + 4 * Real.pi ^ 2 * (energy p - 1) := by
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
    exact (hp'.trans_eq hre.symm).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · norm_num

private theorem circleDualTerm_short_norm (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (p : ℤ × ℤ) (hp : energy p = 1) :
    (1 + 4 * Real.pi) ^ (-(3 / 2) : ℝ) / (δ * Real.sqrt δ) ≤
      ‖circleDualTerm ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) p‖ := by
  rw [circleDualTerm_norm, circleDenom_expand, hp, sub_self, mul_zero, add_zero]
  let z : ℂ := ((δ ^ 2 : ℝ) : ℂ) + ((4 * Real.pi * δ : ℝ) : ℂ) * Complex.I
  change _ ≤ ‖z‖ ^ (-(3 / 2) : ℝ)
  have hzpos : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hr := congrArg Complex.re hz
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, Complex.zero_re] at hr
    nlinarith
  have hm : ‖z‖ ≤ (1 + 4 * Real.pi) * δ := calc
    ‖z‖ ≤ ‖((δ ^ 2 : ℝ) : ℂ)‖ + ‖((4 * Real.pi * δ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = δ ^ 2 + 4 * Real.pi * δ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ),
        abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * δ)]
    _ ≤ (1 + 4 * Real.pi) * δ := by
      nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')]
  have hδpow : δ ^ (-(3 / 2) : ℝ) = (δ * Real.sqrt δ)⁻¹ := by
    rw [Real.rpow_neg hδ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hδ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    _ = ((1 + 4 * Real.pi) * δ) ^ (-(3 / 2) : ℝ) := by
      rw [Real.mul_rpow (by positivity) hδ.le, hδpow, div_eq_mul_inv]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hzpos hm (by norm_num)

set_option maxHeartbeats 1000000 in
theorem circleDual_singularity_lower
    (hS : Summable (fun p : {p : ℤ × ℤ // p ≠ 0} => (energy p.1) ^ (-(3 / 2) : ℝ))) :
    ∃ A B : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      A / (δ * Real.sqrt δ) - B ≤
        ‖∑' p : {p : ℤ × ℤ // p ≠ 0},
          circleDualTerm ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) p.1‖ := by
  classical
  let A := (1 + 4 * Real.pi) ^ (-(3 / 2) : ℝ)
  let P := {p : ℤ × ℤ // p ≠ 0}
  let g : P → ℝ := fun p => (energy p.1) ^ (-(3 / 2) : ℝ)
  have hg (p : P) : 0 ≤ g p := Real.rpow_nonneg (by unfold energy; positivity) _
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨A, ∑' p, g p, hA, ?_⟩
  intro δ hδ hδ'
  let s := (δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I
  let f : P → ℂ := fun p => circleDualTerm s p.1
  let shell : Set P := {p | energy p.1 = 1}
  let p₁ : P := ⟨(1, 0), by decide⟩
  have hp₁ : p₁ ∈ shell := by norm_num [p₁, shell, energy]
  let w := f p₁
  have hw : A / (δ * Real.sqrt δ) ≤ ‖w‖ := circleDualTerm_short_norm δ hδ hδ' p₁.1 hp₁
  have hwpos : 0 < ‖w‖ := (div_pos hA (by positivity)).trans_le hw
  have hshell (p : P) (hp : p ∈ shell) : f p = w := by
    change energy p.1 = 1 at hp
    change energy p₁.1 = 1 at hp₁
    simp [f, w, circleDualTerm, hp, hp₁]
  have htail (p : P) (hp : p ∉ shell) : ‖f p‖ ≤ g p :=
    circleDualTerm_tail_norm δ p.1 (energy_ge_two_of_ne_one p.1 p.2 hp)
  have hf : Summable f := by
    refine Summable.of_norm_bounded (hS.mul_left (max ‖w‖ 1)) fun p => ?_
    change ‖f p‖ ≤ max ‖w‖ 1 * g p
    by_cases hp : p ∈ shell
    · rw [hshell p hp, show g p = 1 by simp [g, show energy p.1 = 1 from hp], mul_one]
      exact le_max_left _ _
    · have hh := mul_le_mul_of_nonneg_right (le_max_right ‖w‖ (1 : ℝ)) (hg p)
      rw [one_mul] at hh
      exact (htail p hp).trans hh
  have hsmall : Summable (fun _ : shell => w) := by
    convert hf.subtype (· ∈ shell) using 1
    funext p
    exact (hshell p.1 p.2).symm
  have hcount_summable : Summable (fun _ : shell => (1 : ℝ)) := by
    have h := (summable_norm_iff.mpr hsmall).mul_left ‖w‖⁻¹
    simpa [hwpos.ne'] using h
  have hcount : 1 ≤ ∑' p : shell, (1 : ℝ) :=
    hcount_summable.le_tsum ⟨p₁, hp₁⟩ (fun _ _ => zero_le_one)
  have hshort : ‖w‖ ≤ ‖∑' p : shell, f p.1‖ := by
    have heqshell : (fun p : shell => f p.1) = (fun _ : shell => w) :=
      funext fun p => hshell p.1 p.2
    rw [heqshell]
    have hfactor : (∑' _ : shell, w) = Complex.ofReal (∑' _ : shell, (1 : ℝ)) * w := by
      rw [Complex.ofReal_tsum, ← tsum_mul_right]
      simp
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hcount)]
    simpa using mul_le_mul_of_nonneg_right hcount (norm_nonneg w)
  let rest : Set P := shellᶜ
  have hrest_summable : Summable (fun p : rest => ‖f p.1‖) :=
    summable_norm_iff.mpr (hf.subtype (· ∈ rest))
  have hrest : ‖∑' p : rest, f p.1‖ ≤ ∑' p, g p := calc
    _ ≤ ∑' p : rest, ‖f p.1‖ := norm_tsum_le_tsum_norm hrest_summable
    _ ≤ ∑' p, g p := by
      exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun p _ => hg p) (fun p => htail p.1 p.2) hrest_summable hS
  have hsplit : (∑' p : shell, f p.1) + (∑' p : rest, f p.1) = ∑' p, f p :=
    hf.tsum_subtype_add_tsum_subtype_compl shell
  have heq : (∑' p : shell, f p.1) = (∑' p, f p) - (∑' p : rest, f p.1) :=
    eq_sub_iff_add_eq.mpr hsplit
  have htri := norm_sub_le (∑' p, f p) (∑' p : rest, f p.1)
  rw [← heq] at htri
  change A / (δ * Real.sqrt δ) - (∑' p, g p) ≤ ‖∑' p, f p‖
  linarith

section

open Finset Hardy1916

def latticeSq (p : ℤ × ℤ) : ℕ := (p.1 ^ 2 + p.2 ^ 2).toNat

private lemma intCast_latticeSq (p : ℤ × ℤ) :
    (latticeSq p : ℤ) = p.1 ^ 2 + p.2 ^ 2 :=
  Int.toNat_of_nonneg (by positivity)

lemma realCast_latticeSq (p : ℤ × ℤ) : (latticeSq p : ℝ) = energy p := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (intCast_latticeSq p)
  push_cast at h
  exact h

private lemma latticeSq_le_iff (p : ℤ × ℤ) (N : ℕ) :
    latticeSq p ≤ N ↔ p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ) := by
  rw [← intCast_latticeSq]
  exact Int.ofNat_le.symm

def latticeBall (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    (fun p => latticeSq p ≤ N)

lemma mem_latticeBall (N : ℕ) (p : ℤ × ℤ) :
    p ∈ latticeBall N ↔ latticeSq p ≤ N := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hp
    have h := (latticeSq_le_iff p N).mp hp
    refine Finset.mem_filter.mpr ⟨mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, hp⟩
    · by_contra! hh
      have h₁ : p.1 ≤ -1 := by omega
      have h₂ : 0 ≤ p.1 * (p.1 + 1) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have h₃ : -p.1 > (N : ℤ) := by omega
      nlinarith only [h, sq_nonneg p.2, h₂, h₃]
    · by_contra! hh
      have h₁ : 1 ≤ p.1 := by omega
      have h₂ : 0 ≤ p.1 * (p.1 - 1) := mul_nonneg (by omega) (by omega)
      nlinarith only [h, sq_nonneg p.2, h₂, hh]
    · by_contra! hh
      have h₁ : p.2 ≤ -1 := by omega
      have h₂ : 0 ≤ p.2 * (p.2 + 1) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have h₃ : -p.2 > (N : ℤ) := by omega
      nlinarith only [h, sq_nonneg p.1, h₂, h₃]
    · by_contra! hh
      have h₁ : 1 ≤ p.2 := by omega
      have h₂ : 0 ≤ p.2 * (p.2 - 1) := mul_nonneg (by omega) (by omega)
      nlinarith only [h, sq_nonneg p.1, h₂, hh]

lemma latticeBall_card (N : ℕ) :
    (latticeBall N).card = Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} := by
  let e : (latticeBall N : Type) ≃ {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} :=
    Equiv.subtypeEquivRight fun p => (mem_latticeBall N p).trans (latticeSq_le_iff p N)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

def circleError (N : ℕ) : ℝ := ((latticeBall N).card : ℝ) - Real.pi * (N : ℝ)

private lemma norm_laplaceWeight (s : ℂ) (N : ℕ) :
    ‖laplaceWeight s N‖ = Real.exp (-s.re * Real.sqrt (N : ℝ)) := by
  simp only [laplaceWeight, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem circleLaplace_norm_le (c : ℝ) (hc : 0 ≤ c) (X : ℕ)
    (hX : ∀ n ≥ X, |circleError n| ≤ c * (n : ℝ) ^ ((1 : ℝ) / 4))
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re ≤ 1) :
    ‖(∑' p : ℤ × ℤ, Complex.exp (-s * (Real.sqrt (energy p) : ℂ))) -
      2 * (Real.pi : ℂ) / s ^ 2‖ ≤
        ‖s‖ * ((∑ n ∈ range X, |circleError n|) + 4 * c / (s.re * Real.sqrt s.re)) +
        Real.pi * (4 * ‖s‖ / s.re) := by
  have hEs := summable_laplaceError circleError c hc X hX s hs hs'
  have hS : Summable fun p => laplaceWeight s (latticeSq p) := by
    apply Summable.of_norm
    simpa only [norm_laplaceWeight, realCast_latticeSq] using summable_radial_exp hs
  have hzero : Tendsto (fun N : ℕ => ((latticeBall N).card : ℂ) * laplaceWeight s N)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hp := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_polynomial_mul_laplaceWeight s hs 1)
    have hlim := hp.const_mul (Real.pi + c)
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℕ)] with N hN h1
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      have h1' : 1 ≤ (N : ℝ) := by exact_mod_cast h1
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h1' (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hcard : ((latticeBall N).card : ℝ) ≤ (Real.pi + c) * (N : ℝ) := by
      have ha := (le_abs_self (circleError N)).trans ((hX N hN).trans
        (mul_le_mul_of_nonneg_left hpow hc))
      unfold circleError at ha
      linarith only [ha]
    simp only [norm_mul, Complex.norm_natCast, pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  obtain ⟨R, hR, hM⟩ := laplaceMain_limit s hs hs'
  have hC := cumulative_laplace_limit latticeSq latticeBall mem_latticeBall s hS hzero
  have hE := hEs.hasSum.tendsto_sum_nat
  have hsum (J : ℕ) :
      (∑ n ∈ range J, ((latticeBall n).card : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))) =
      (∑ n ∈ range J, (circleError n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))) +
        (Real.pi : ℂ) * ∑ n ∈ range J, (n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    unfold circleError
    push_cast
    ring
  have htotal := tendsto_nhds_unique hC
    ((hE.add (hM.const_mul (Real.pi : ℂ))).congr fun J => (hsum J).symm)
  rw [show (∑' p : ℤ × ℤ, Complex.exp (-s * (Real.sqrt (energy p) : ℂ))) =
      ∑' p : ℤ × ℤ, laplaceWeight s (latticeSq p) by simp only [laplaceWeight, realCast_latticeSq],
    htotal]
  have heq : (∑' n : ℕ, (circleError n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))) +
        (Real.pi : ℂ) * (R + 2 / s ^ 2) - 2 * (Real.pi : ℂ) / s ^ 2 =
      (∑' n : ℕ, (circleError n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))) +
        (Real.pi : ℂ) * R := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  gcongr
  · exact laplaceError_norm_le circleError c hc X hX s hs hs'

theorem circleOmega : ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
    c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤
      |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
        Real.pi * (N : ℝ)| := by
  obtain ⟨A, B, hA, hLower⟩ := circleDual_singularity_lower summable_energy_rpow_nonzero
  let c := Real.pi * A / 4
  have hc : 0 < c := by dsimp [c]; positivity [Real.pi_pos]
  refine ⟨c, hc, fun X => ?_⟩
  suffices h : ∃ N : ℕ, X ≤ N ∧ c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ |circleError N| by
    simpa [circleError, latticeBall_card] using h
  by_contra! hX
  let H := ∑ n ∈ range X, |circleError n|
  have hBig (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
      2 * Real.pi * A ≤ 4 * c + (H + 2 * Real.pi * B) * (δ * Real.sqrt δ) +
        4 * Real.pi * Real.sqrt δ := by
    let s := (δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I
    have hsre : s.re = δ := by simp [s, mul_assoc]
    have hs : 0 < s.re := by rwa [hsre]
    have hs' : s.re ≤ 1 := by rwa [hsre]
    have hs0 : 0 < ‖s‖ := hs.trans_le (Complex.re_le_norm s)
    let D := δ * Real.sqrt δ
    have hD : 0 < D := by dsimp [D]; positivity
    have hu := circleLaplace_norm_le c hc.le X (fun n hn => (hX n hn).le) s hs hs'
    rw [circle_transform hs, hsre] at hu
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hu
    have h2 : ‖(2 : ℂ)‖ = 2 := by exact_mod_cast (Complex.norm_natCast 2)
    rw [h2] at hu
    have hl := mul_le_mul_of_nonneg_left (hLower δ hδ hδ')
      (show 0 ≤ 2 * Real.pi * ‖s‖ by positivity [Real.pi_pos])
    have hcancel : 2 * Real.pi * (A / D - B) ≤ H + 4 * c / D + 4 * Real.pi / δ := by
      refine le_of_mul_le_mul_left ?_ hs0
      convert hl.trans hu using 1 <;> ring
    have hscaled : 2 * Real.pi * (A - B * D) ≤ H * D + 4 * c + 4 * Real.pi * Real.sqrt δ := calc
      _ = (2 * Real.pi * (A / D - B)) * D := by
        rw [mul_assoc (2 * Real.pi), sub_mul, div_mul_cancel₀ A hD.ne']
      _ ≤ (H + 4 * c / D + 4 * Real.pi / δ) * D :=
        mul_le_mul_of_nonneg_right hcancel hD.le
      _ = _ := by
        rw [add_mul, add_mul, div_mul_cancel₀ (4 * c) hD.ne']
        congr 1
        dsimp [D]
        rw [← mul_assoc, div_mul_cancel₀ (4 * Real.pi) hδ.ne']
    dsimp [D] at hscaled
    linarith
  have hlim : Tendsto (fun δ : ℝ => 4 * c + (H + 2 * Real.pi * B) * (δ * Real.sqrt δ) +
      4 * Real.pi * Real.sqrt δ) (𝓝[>] 0) (𝓝 (4 * c)) := by
    have hcont : ContinuousAt (fun δ : ℝ => 4 * c + (H + 2 * Real.pi * B) *
        (δ * Real.sqrt δ) + 4 * Real.pi * Real.sqrt δ) 0 := by fun_prop
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlimle : 2 * Real.pi * A ≤ 4 * c := by
    apply ge_of_tendsto hlim
    have hmem : Iic (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hmem] with δ hδ hδ'
    exact hBig δ hδ hδ'
  dsimp [c] at hlimle
  nlinarith [mul_pos Real.pi_pos hA]

end

end Hardy1916Circle
