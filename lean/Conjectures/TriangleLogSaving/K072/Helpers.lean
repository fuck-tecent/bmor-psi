import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Monoid
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace K072Proof

/-! ### Top-level parameter definitions -/

noncomputable def L_of (N : ℝ) : ℝ := Real.log (N / 2)
noncomputable def b_of (N : ℝ) : ℝ := Real.sqrt (N / 2) / L_of N
noncomputable def γ_of (N : ℝ) (i : ℕ) : ℝ := 2 * Real.pi * ((i : ℝ) + 1 / 8) / L_of N
noncomputable def ρ_of (N : ℝ) (u : ℝ) : ℝ := Real.log (u / (2 * Real.pi)) / L_of N
noncomputable def S_of (N : ℝ) : Finset ℕ :=
  (Finset.range (⌊b_of N * L_of N / (2 * Real.pi)⌋₊ + 2)).filter
    (fun i => 10 ≤ γ_of N i ∧ γ_of N i ≤ b_of N)

/-! ### Part 1: Beta-to-double-integral identity on D1 -/

def D1 : Set (ℝ × ℝ) := {p | Real.exp p.1 + Real.exp p.2 < 2}

def D2 (L : ℝ) : Set (ℝ × ℝ) := {p | p.1 + p.2 < 0 ∧ |p.1 - p.2| < L}

lemma measurableSet_D1 : MeasurableSet D1 :=
  measurableSet_lt ((Real.continuous_exp.comp continuous_fst).add
    (Real.continuous_exp.comp continuous_snd)).measurable measurable_const

lemma measurableSet_D2 (L : ℝ) : MeasurableSet (D2 L) :=
  (measurableSet_lt (continuous_fst.add continuous_snd).measurable measurable_const).inter
    (measurableSet_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable measurable_const)

lemma D1_subset_Iic_prod : D1 ⊆ Iic (Real.log 2) ×ˢ Iic (Real.log 2) := by
  rintro ⟨u, v⟩ huv
  change Real.exp u + Real.exp v < 2 at huv
  have hu : Real.exp u ≤ 2 := by linarith [Real.exp_pos v]
  have hv : Real.exp v ≤ 2 := by linarith [Real.exp_pos u]
  exact ⟨(Real.le_log_iff_exp_le (by norm_num)).mpr hu,
    (Real.le_log_iff_exp_le (by norm_num)).mpr hv⟩

lemma integral_comp_exp_Iio (g : ℝ → ℂ) (a : ℝ) :
    ∫ x in Iio a, Real.exp x • g (Real.exp x) = ∫ y in Ioo 0 (Real.exp a), g y := by
  have himg : Real.exp '' Iio a = Ioo 0 (Real.exp a) := by
    ext y
    simp only [mem_image, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨x, hxa, rfl⟩
      exact ⟨Real.exp_pos x, Real.exp_lt_exp.mpr hxa⟩
    · rintro ⟨hy0, hya⟩
      exact ⟨Real.log y, (Real.log_lt_iff_lt_exp hy0).mpr hya, Real.exp_log hy0⟩
  rw [← himg]
  simpa [abs_of_pos (Real.exp_pos _)] using
    (integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy => Real.exp_injective hxy) g).symm

lemma integrableOn_exp_pair_D1 (s b : ℂ) (hs : 0 < s.re) (hb : 0 < b.re) :
    IntegrableOn (fun p : ℝ × ℝ => Complex.exp (s * (p.1 : ℂ) + b * (p.2 : ℂ))) D1 := by
  have hprod : IntegrableOn (fun p : ℝ × ℝ => Real.exp (s.re * p.1) * Real.exp (b.re * p.2))
      (Iic (Real.log 2) ×ˢ Iic (Real.log 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_exp_mul_Iic hs (Real.log 2)).mul_prod
      (integrableOn_exp_mul_Iic hb (Real.log 2))
  have hsub : IntegrableOn (fun p : ℝ × ℝ => Real.exp (s.re * p.1) * Real.exp (b.re * p.2)) D1 :=
    hprod.mono_set D1_subset_Iic_prod
  refine hsub.mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
       (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).aestronglyMeasurable
  · rw [Complex.exp_add, norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, le_rfl]

lemma cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp (z * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le, mul_comm]

lemma beta_double_integral_D1 (γ₁ γ₂ : ℝ) :
    ∫ p in D1, Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) * (p.1 : ℂ) +
        ((1 / 2 : ℂ) + Complex.I * (γ₂ : ℂ)) * (p.2 : ℂ)) =
      (2 : ℂ) ^ ((1 : ℂ) + Complex.I * ((γ₁ + γ₂ : ℝ) : ℂ)) *
        (Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)) *
          Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ₂ : ℂ)) /
          Complex.Gamma ((2 : ℂ) + Complex.I * ((γ₁ + γ₂ : ℝ) : ℂ))) := by
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * (γ₁ : ℂ)
  set b : ℂ := (1 / 2 : ℂ) + Complex.I * (γ₂ : ℂ)
  have hs_re : 0 < s.re := by simp [s]
  have hb_re : 0 < b.re := by simp [b]
  have hb1_re : 0 < (b + 1).re := by simp [b]; norm_num
  have hb_ne : b ≠ 0 := fun h => by have := congrArg Complex.re h; simp [b] at this
  have hsb1_ne : Complex.Gamma (s + (b + 1)) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have hre := congrArg Complex.re hm
    simp [s, b] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hint_ind : Integrable (D1.indicator (fun p : ℝ × ℝ => Complex.exp (s * (p.1 : ℂ) + b * (p.2 : ℂ)))) :=
    (integrable_indicator_iff measurableSet_D1).mpr (integrableOn_exp_pair_D1 s b hs_re hb_re)
  rw [← integral_indicator measurableSet_D1, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_ind]
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, D1.indicator (fun p : ℝ × ℝ => Complex.exp (s * (p.1 : ℂ) + b * (p.2 : ℂ))) (u, v)) =
      (Iio (Real.log 2)).indicator
        (fun u => Real.exp u • ((1 / b) * ((Real.exp u : ℂ) ^ (s - 1) * ((2 : ℂ) - (Real.exp u : ℂ)) ^ b))) u := by
    intro u
    by_cases hu : u < Real.log 2
    · have hexp_lt : Real.exp u < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hu
      have hpos : 0 < 2 - Real.exp u := by linarith
      have hset : ∀ v : ℝ, D1.indicator (fun p : ℝ × ℝ => Complex.exp (s * (p.1 : ℂ) + b * (p.2 : ℂ))) (u, v) =
          (Iio (Real.log (2 - Real.exp u))).indicator (fun v => Complex.exp (s * (u : ℂ)) * Complex.exp (b * (v : ℂ))) v := by
        intro v
        have hiff : (u, v) ∈ D1 ↔ v ∈ Iio (Real.log (2 - Real.exp u)) := by
          change Real.exp u + Real.exp v < 2 ↔ v < Real.log (2 - Real.exp u)
          rw [Real.lt_log_iff_exp_lt hpos]
          constructor <;> intro h <;> linarith
        by_cases hv : v ∈ Iio (Real.log (2 - Real.exp u))
        · rw [indicator_of_mem (hiff.mpr hv), indicator_of_mem hv, Complex.exp_add]
        · rw [indicator_of_notMem (mt hiff.mp hv), indicator_of_notMem hv]
      simp_rw [hset]
      rw [integral_indicator measurableSet_Iio, integral_const_mul,
        setIntegral_congr_set Iio_ae_eq_Iic, integral_exp_mul_complex_Iic hb_re,
        indicator_of_mem hu]
      rw [Complex.real_smul, cpow_ofReal_pos (Real.exp_pos u), Real.log_exp]
      have h2sub : ((2 : ℂ) - (Real.exp u : ℂ)) ^ b = Complex.exp (b * (Real.log (2 - Real.exp u) : ℂ)) := by
        rw [show (2 : ℂ) - (Real.exp u : ℂ) = ((2 - Real.exp u : ℝ) : ℂ) by push_cast; rfl]
        exact cpow_ofReal_pos hpos b
      rw [h2sub]
      have hsu : (Real.exp u : ℂ) * Complex.exp ((s - 1) * (u : ℂ)) = Complex.exp (s * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
      calc Complex.exp (s * (u : ℂ)) * (Complex.exp (b * (Real.log (2 - Real.exp u) : ℂ)) / b)
          = (1 / b) * (Complex.exp (s * (u : ℂ)) * Complex.exp (b * (Real.log (2 - Real.exp u) : ℂ))) := by ring
        _ = (Real.exp u : ℂ) * ((1 / b) * (Complex.exp ((s - 1) * (u : ℂ)) * Complex.exp (b * (Real.log (2 - Real.exp u) : ℂ)))) := by
            rw [← hsu]; ring
    · have hexp_ge : 2 ≤ Real.exp u := by
        push Not at hu; exact (Real.log_le_iff_le_exp (by norm_num)).mp hu
      have hzero : ∀ v : ℝ, D1.indicator (fun p : ℝ × ℝ => Complex.exp (s * (p.1 : ℂ) + b * (p.2 : ℂ))) (u, v) = 0 := by
        intro v
        apply indicator_of_notMem
        change ¬ (Real.exp u + Real.exp v < 2)
        linarith [Real.exp_pos v]
      simp_rw [hzero]
      rw [integral_zero, indicator_of_notMem hu]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Iio,
    integral_comp_exp_Iio (fun x => (1 / b) * ((x : ℂ) ^ (s - 1) * ((2 : ℂ) - (x : ℂ)) ^ b)) (Real.log 2),
    Real.exp_log (by norm_num : (0 : ℝ) < 2),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hbeta := Complex.betaIntegral_scaled s (b + 1) (by norm_num : (0 : ℝ) < 2)
  simp only [Complex.ofReal_ofNat] at hbeta
  have hpow_eq : (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((2 : ℂ) - (x : ℂ)) ^ b) =
      (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((2 : ℂ) - (x : ℂ)) ^ ((b + 1) - 1)) := by
    ext x; simp
  rw [hpow_eq, hbeta]
  have hgb := Complex.Gamma_mul_Gamma_eq_betaIntegral hs_re hb1_re
  rw [Complex.Gamma_add_one b hb_ne] at hgb
  have hbeta_eq : Complex.betaIntegral s (b + 1) =
      b * (Complex.Gamma s * Complex.Gamma b / Complex.Gamma (s + (b + 1))) := by
    have hmul : Complex.Gamma (s + (b + 1)) * Complex.betaIntegral s (b + 1) =
        b * (Complex.Gamma s * Complex.Gamma b) := by
      rw [← hgb]; ring
    field_simp [hsb1_ne]
    linear_combination hmul
  rw [hbeta_eq]
  have hsb_eq : s + (b + 1) - 1 = (1 : ℂ) + Complex.I * ((γ₁ + γ₂ : ℝ) : ℂ) := by
    dsimp only [s, b]; push_cast; ring
  have hsb1_eq : s + (b + 1) = (2 : ℂ) + Complex.I * ((γ₁ + γ₂ : ℝ) : ℂ) := by
    dsimp only [s, b]; push_cast; ring
  rw [hsb_eq, hsb1_eq]
  field_simp [hb_ne]

lemma H_eq_D1_integral {N : ℝ} (hN : 2 < N) (i j : ℕ) :
    (Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ_of N i : ℂ)) *
      Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ_of N j : ℂ)) /
      Complex.Gamma ((2 : ℂ) + Complex.I * ((γ_of N i + γ_of N j : ℝ) : ℂ))) *
    Complex.exp (Complex.I * (((γ_of N i + γ_of N j) * Real.log N : ℝ) : ℂ)) =
    (Complex.I / 2) * ∫ p in D1,
      Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ_of N i : ℂ)) * (p.1 : ℂ) +
        ((1 / 2 : ℂ) + Complex.I * (γ_of N j : ℂ)) * (p.2 : ℂ)) := by
  have hL_pos : 0 < L_of N := Real.log_pos (by linarith)
  rw [beta_double_integral_D1 (γ_of N i) (γ_of N j)]
  have hphase_L : Complex.exp (Complex.I * (((γ_of N i + γ_of N j) * L_of N : ℝ) : ℂ)) = Complex.I := by
    have hmul : (γ_of N i + γ_of N j) * L_of N = 2 * Real.pi * ((i + j : ℕ) : ℝ) + Real.pi / 2 := by
      unfold γ_of; push_cast; field_simp [hL_pos.ne']; ring
    rw [hmul]; push_cast
    rw [mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((i : ℂ) + (j : ℂ)))) = 1 := by
      have : Complex.I * (2 * (Real.pi : ℂ) * ((i : ℂ) + (j : ℂ))) =
          ((i + j : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hper, one_mul, mul_comm, Complex.exp_pi_div_two_mul_I]
  have hlogN : Real.log N = Real.log 2 + L_of N := by
    unfold L_of
    rw [Real.log_div (by linarith) (by norm_num)]; ring
  have h2pow : (2 : ℂ) ^ ((1 : ℂ) + Complex.I * ((γ_of N i + γ_of N j : ℝ) : ℂ)) =
      2 * Complex.exp (Complex.I * (((γ_of N i + γ_of N j) * Real.log 2 : ℝ) : ℂ)) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, cpow_ofReal_pos (by norm_num : (0 : ℝ) < 2)]
    rw [add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    push_cast; congr 2; ring
  have hexpN : Complex.exp (Complex.I * (((γ_of N i + γ_of N j) * Real.log N : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((γ_of N i + γ_of N j) * Real.log 2 : ℝ) : ℂ)) * Complex.I := by
    rw [hlogN, mul_add]
    have harg : Complex.I * (((γ_of N i + γ_of N j) * Real.log 2 + (γ_of N i + γ_of N j) * L_of N : ℝ) : ℂ) =
        Complex.I * (((γ_of N i + γ_of N j) * Real.log 2 : ℝ) : ℂ) +
        Complex.I * (((γ_of N i + γ_of N j) * L_of N : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_add, hphase_L]
  rw [h2pow, hexpN]; ring

/-! ### Part 2: Exact Orthogonality Integral on D2 L -/

private lemma shear_mem_D2_iff (L u w : ℝ) :
    (u, w - u) ∈ D2 L ↔ w ∈ Iio (0 : ℝ) ∧ u ∈ Ioo ((w - L) / 2) ((w + L) / 2) := by
  change (u + (w - u) < 0 ∧ |u - (w - u)| < L) ↔ (w < 0 ∧ (w - L) / 2 < u ∧ u < (w + L) / 2)
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩

lemma integrableOn_exp_half_D2 {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun p : ℝ × ℝ => Real.exp ((p.1 + p.2) / 2)) (D2 L) := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    simpa [Measure.volume_eq_prod] using measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) :=
    (MeasurableEquiv.shearSubRight ℝ).measurableEmbedding
  rw [← integrable_indicator_iff (measurableSet_D2 L), ← hmp.integrable_comp_emb hemb]
  have hcomp_eq : (fun p : ℝ × ℝ => (D2 L).indicator (fun q : ℝ × ℝ => Real.exp ((q.1 + q.2) / 2)) (p.1, p.2 - p.1)) =
      (fun p : ℝ × ℝ => (Iio (0 : ℝ)).indicator
        (fun w => (Ioo ((w - L) / 2) ((w + L) / 2)).indicator (fun _ => Real.exp (w / 2)) p.1) p.2) := by
    ext ⟨u, w⟩
    by_cases h : (u, w - u) ∈ D2 L
    · have h' := (shear_mem_D2_iff L u w).mp h
      rw [indicator_of_mem h, indicator_of_mem h'.1, indicator_of_mem h'.2]
      congr 1; ring
    · rw [indicator_of_notMem h]
      by_cases hw : w ∈ Iio (0 : ℝ)
      · have hu : u ∉ Ioo ((w - L) / 2) ((w + L) / 2) := fun hu => h ((shear_mem_D2_iff L u w).mpr ⟨hw, hu⟩)
        rw [indicator_of_mem hw, indicator_of_notMem hu]
      · rw [indicator_of_notMem hw]
  dsimp only [Function.comp_def]
  rw [hcomp_eq, Measure.volume_eq_prod, integrable_prod_iff']
  · constructor
    · refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ Iio (0 : ℝ)
      · simp only [indicator_of_mem hw]
        exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
      · simp only [indicator_of_notMem hw]; exact integrable_zero _ _ _
    · have hnorm : (fun w : ℝ => ∫ u : ℝ, ‖(Iio (0 : ℝ)).indicator
          (fun w => (Ioo ((w - L) / 2) ((w + L) / 2)).indicator (fun _ => Real.exp (w / 2)) u) w‖) =
          (Iio (0 : ℝ)).indicator (fun w => L * Real.exp (w / 2)) := by
        ext w
        by_cases hw : w ∈ Iio (0 : ℝ)
        · simp only [indicator_of_mem hw, norm_indicator_eq_indicator_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioo_of_le (by linarith)]
          congr 1; ring
        · simp only [indicator_of_notMem hw, norm_zero, integral_zero]
      rw [hnorm, integrable_indicator_iff measurableSet_Iio, integrableOn_congr_set_ae Iio_ae_eq_Iic]
      have hrew : (fun w : ℝ => L * Real.exp (w / 2)) = (fun w : ℝ => L * Real.exp ((1 / 2) * w)) := by
        ext w; congr 2; ring
      rw [hrew]
      exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul L
  · have hmeas : Measurable (fun p : ℝ × ℝ => (D2 L).indicator (fun q : ℝ × ℝ => Real.exp ((q.1 + q.2) / 2)) (p.1, p.2 - p.1)) :=
      ((Real.continuous_exp.comp ((continuous_fst.add continuous_snd).div_const 2)).measurable.indicator
        (measurableSet_D2 L)).comp hemb.measurable
    rw [hcomp_eq] at hmeas
    exact hmeas.aestronglyMeasurable

lemma integral_D2_eq_iterated {L : ℝ} (_hL : 0 < L) {f : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f (D2 L)) :
    ∫ p in D2 L, f p =
      ∫ w in Iio (0 : ℝ), ∫ u in Ioo ((w - L) / 2) ((w + L) / 2), f (u, w - u) := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    simpa [Measure.volume_eq_prod] using measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) :=
    (MeasurableEquiv.shearSubRight ℝ).measurableEmbedding
  have hint_ind : Integrable ((D2 L).indicator f) :=
    (integrable_indicator_iff (measurableSet_D2 L)).mpr hf
  have hint_comp : Integrable (fun p : ℝ × ℝ => (D2 L).indicator f (p.1, p.2 - p.1)) :=
    (hmp.integrable_comp_emb hemb).mpr hint_ind
  rw [← integral_indicator (measurableSet_D2 L), ← hmp.integral_comp hemb ((D2 L).indicator f),
    Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_comp]
  have hrow : ∀ w : ℝ, (∫ u : ℝ, (D2 L).indicator f (u, w - u)) =
      (Iio (0 : ℝ)).indicator (fun w => ∫ u in Ioo ((w - L) / 2) ((w + L) / 2), f (u, w - u)) w := by
    intro w
    by_cases hw : w ∈ Iio (0 : ℝ)
    · rw [indicator_of_mem hw, ← integral_indicator measurableSet_Ioo]
      congr 1; ext u
      by_cases hu : u ∈ Ioo ((w - L) / 2) ((w + L) / 2)
      · rw [indicator_of_mem ((shear_mem_D2_iff L u w).mpr ⟨hw, hu⟩), indicator_of_mem hu]
      · rw [indicator_of_notMem (fun h => hu ((shear_mem_D2_iff L u w).mp h).2), indicator_of_notMem hu]
    · rw [indicator_of_notMem hw]
      have hzero : ∀ u : ℝ, (D2 L).indicator f (u, w - u) = 0 := fun u =>
        indicator_of_notMem (fun h => hw ((shear_mem_D2_iff L u w).mp h).1) f
      simp_rw [hzero]; exact integral_zero _ _
  simp_rw [hrow]
  exact integral_indicator measurableSet_Iio

lemma orthogonality_D2_pair {N : ℝ} (hN : 2 < N) (i j : ℕ) :
    ∫ p in D2 (L_of N), Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ_of N i : ℂ)) * (p.1 : ℂ) +
        ((1 / 2 : ℂ) + Complex.I * (γ_of N j : ℂ)) * (p.2 : ℂ)) =
      if i = j then (L_of N : ℂ) / ((1 / 2 : ℂ) + Complex.I * (γ_of N i : ℂ)) else 0 := by
  have hL : 0 < L_of N := Real.log_pos (by linarith)
  set L := L_of N
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * (γ_of N i : ℂ)
  set b : ℂ := (1 / 2 : ℂ) + Complex.I * (γ_of N j : ℂ)
  have hint : IntegrableOn (fun p : ℝ × ℝ => Complex.exp (s * (p.1 : ℂ) + b * (p.2 : ℂ))) (D2 L) := by
    refine (integrableOn_exp_half_D2 hL).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
         (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).aestronglyMeasurable
    · rw [Complex.norm_exp]
      have hre : (s * (p.1 : ℂ) + b * (p.2 : ℂ)).re = (p.1 + p.2) / 2 := by
        simp [s, b]; ring
      rw [hre]
  rw [integral_D2_eq_iterated hL hint]
  have hinner : ∀ w : ℝ,
      (∫ u in Ioo ((w - L) / 2) ((w + L) / 2), Complex.exp (s * (u : ℂ) + b * ((w - u : ℝ) : ℂ))) =
      if i = j then (L : ℂ) * Complex.exp (b * (w : ℂ)) else 0 := by
    intro w
    have hsplit : ∀ u : ℝ, Complex.exp (s * (u : ℂ) + b * ((w - u : ℝ) : ℂ)) =
        Complex.exp (b * (w : ℂ)) * Complex.exp ((s - b) * (u : ℂ)) := fun u => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hsplit]
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (w - L) / 2 ≤ (w + L) / 2)]
    by_cases hij : i = j
    · subst hij
      have hsb : s - b = 0 := by dsimp only [s, b]; ring
      simp only [hsb, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, ↓reduceIte]
      have hlen : (w + L) / 2 - (w - L) / 2 = L := by ring
      rw [hlen, Complex.real_smul, mul_one, mul_comm]
    · simp only [hij, ↓reduceIte]
      have hdiff_ne : γ_of N i - γ_of N j ≠ 0 := by
        unfold γ_of
        intro heq
        have hpi : (2 * Real.pi / L_of N : ℝ) ≠ 0 := by positivity
        have h1 : 2 * Real.pi / L_of N * (((i : ℝ) + 1 / 8) - ((j : ℝ) + 1 / 8)) = 0 := by
          linarith [show 2 * Real.pi * ((i : ℝ) + 1 / 8) / L_of N - 2 * Real.pi * ((j : ℝ) + 1 / 8) / L_of N =
            2 * Real.pi / L_of N * (((i : ℝ) + 1 / 8) - ((j : ℝ) + 1 / 8)) by ring]
        rcases mul_eq_zero.mp h1 with h0 | h0
        · exact absurd h0 hpi
        · exact hij (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))
      have hsb_ne : s - b ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp [s, b] at him
        exact hdiff_ne him
      rw [integral_exp_mul_complex hsb_ne]
      have hexp_eq : Complex.exp ((s - b) * (((w + L) / 2 : ℝ) : ℂ)) =
          Complex.exp ((s - b) * (((w - L) / 2 : ℝ) : ℂ)) := by
        have hmul : (s - b) * (L : ℂ) = (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          have hsb_val : s - b = Complex.I * (((γ_of N i - γ_of N j : ℝ) : ℂ)) := by
            dsimp only [s, b]; push_cast; ring
          rw [hsb_val]
          have hreal : (γ_of N i - γ_of N j) * L = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
            have hL' : L_of N ≠ 0 := hL.ne'
            dsimp only [L]; unfold γ_of; push_cast; field_simp [hL']; ring
          have hcast : (((γ_of N i - γ_of N j : ℝ) : ℂ)) * (L : ℂ) =
              (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by exact_mod_cast hreal
          calc Complex.I * (((γ_of N i - γ_of N j : ℝ) : ℂ)) * (L : ℂ)
              = Complex.I * ((((γ_of N i - γ_of N j : ℝ) : ℂ)) * (L : ℂ)) := by ring
            _ = Complex.I * ((((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ))) := by rw [hcast]
            _ = (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        have hstep : (s - b) * (((w + L) / 2 : ℝ) : ℂ) =
            (s - b) * (((w - L) / 2 : ℝ) : ℂ) + (s - b) * (L : ℂ) := by push_cast; ring
        rw [hstep, Complex.exp_add, hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
      rw [hexp_eq, sub_self, zero_div, mul_zero]
  simp_rw [hinner]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, integral_const_mul, setIntegral_congr_set Iio_ae_eq_Iic]
    have hb_re : 0 < b.re := by simp [b]
    rw [integral_exp_mul_complex_Iic hb_re 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · simp only [hij, ↓reduceIte, integral_zero]

/-! ### Part 3: Abel summation / Dirichlet kernel bound on G and L1 tail bounds -/

private lemma sum_Ico_sub_eq {α : Type*} [AddCommGroup α] (g : ℕ → α) {a m : ℕ} (ham : a ≤ m) :
    ∑ k ∈ Finset.Ico a m, (g (k + 1) - g k) = g m - g a := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      have hIco : Finset.Ico a (n + 1) = insert n (Finset.Ico a n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih]
      abel

lemma abel_sum_bound {a b : ℕ} (hab : a ≤ b) {c : ℕ → ℝ} {M : ℝ}
    (hc0 : ∀ k ∈ Finset.Icc a b, 0 ≤ c k)
    (hcM : ∀ k ∈ Finset.Icc a b, c k ≤ M)
    (hmono : ∀ k, a ≤ k → k < b → c k ≤ c (k + 1))
    {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) :
    ‖∑ k ∈ Finset.Icc a b, (c k : ℂ) * z ^ k‖ ≤ 4 * M / ‖z - 1‖ := by
  have hzn_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  let D : ℕ → ℂ := fun n => ∑ j ∈ Finset.Icc a n, z ^ j
  have hD_bd : ∀ n : ℕ, a ≤ n → ‖D n‖ ≤ 2 / ‖z - 1‖ := by
    intro n han
    have hgeom : (z - 1) * D n = z ^ (n + 1) - z ^ a := by
      dsimp only [D]
      have hsub : ∀ j ∈ Finset.Icc a n, (z - 1) * z ^ j = z ^ (j + 1) - z ^ j := fun j _ => by
        rw [pow_succ]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hsub,
        show Finset.Icc a n = Finset.Ico a (n + 1) from by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
      exact sum_Ico_sub_eq (fun j => z ^ j) (by omega)
    have hnorm_mul : ‖z - 1‖ * ‖D n‖ = ‖z ^ (n + 1) - z ^ a‖ := by
      rw [← norm_mul, hgeom]
    have htri : ‖z ^ (n + 1) - z ^ a‖ ≤ 2 := by
      calc ‖z ^ (n + 1) - z ^ a‖ ≤ ‖z ^ (n + 1)‖ + ‖z ^ a‖ := norm_sub_le _ _
        _ = ‖z‖ ^ (n + 1) + ‖z‖ ^ a := by rw [norm_pow, norm_pow]
        _ = 2 := by rw [hz1, one_pow, one_pow]; norm_num
    rw [le_div_iff₀ hzn_pos, mul_comm]; linarith
  have habel : ∀ n : ℕ, a ≤ n →
      ∑ k ∈ Finset.Icc a n, (c k : ℂ) * z ^ k =
        (c n : ℂ) * D n - ∑ k ∈ Finset.Ico a n, ((c (k + 1) - c k : ℝ) : ℂ) * D k := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => simp [D]
    | succ m hm ih =>
        have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hD_step : D (m + 1) = D m + z ^ (m + 1) := by
          dsimp only [D]; rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), hD_step]
        push_cast; ring
  rw [habel b hab]
  have hterm1 : ‖(c b : ℂ) * D b‖ ≤ 2 * M / ‖z - 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))]
    have h1 := hD_bd b hab
    have hc_le := hcM b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    calc c b * ‖D b‖ ≤ M * (2 / ‖z - 1‖) :=
          mul_le_mul hc_le h1 (norm_nonneg _) (le_trans (hc0 b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) hc_le)
      _ = 2 * M / ‖z - 1‖ := by ring
  have hterm2 : ‖∑ k ∈ Finset.Ico a b, ((c (k + 1) - c k : ℝ) : ℂ) * D k‖ ≤ 2 * M / ‖z - 1‖ := by
    have htele : ∑ k ∈ Finset.Ico a b, (c (k + 1) - c k) = c b - c a := sum_Ico_sub_eq c hab
    calc ‖∑ k ∈ Finset.Ico a b, ((c (k + 1) - c k : ℝ) : ℂ) * D k‖
        ≤ ∑ k ∈ Finset.Ico a b, ‖((c (k + 1) - c k : ℝ) : ℂ) * D k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico a b, (c (k + 1) - c k) * (2 / ‖z - 1‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_Ico.mp hk
          have hdiff_nn : 0 ≤ c (k + 1) - c k := sub_nonneg.mpr (hmono k hk'.1 hk'.2)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hD_bd k hk'.1) hdiff_nn
      _ = (∑ k ∈ Finset.Ico a b, (c (k + 1) - c k)) * (2 / ‖z - 1‖) := by rw [← Finset.sum_mul]
      _ = (c b - c a) * (2 / ‖z - 1‖) := by rw [htele]
      _ ≤ M * (2 / ‖z - 1‖) := by
          have hca := hc0 a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
          have hcb := hcM b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * M / ‖z - 1‖ := by ring
  calc ‖(c b : ℂ) * D b - ∑ k ∈ Finset.Ico a b, ((c (k + 1) - c k : ℝ) : ℂ) * D k‖
      ≤ ‖(c b : ℂ) * D b‖ + ‖∑ k ∈ Finset.Ico a b, ((c (k + 1) - c k : ℝ) : ℂ) * D k‖ := norm_sub_le _ _
    _ ≤ 2 * M / ‖z - 1‖ + 2 * M / ‖z - 1‖ := add_le_add hterm1 hterm2
    _ = 4 * M / ‖z - 1‖ := by ring

lemma norm_cexp_sub_one_ge {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi) * |θ| ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
  have hnorm_eq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have hfac : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2; push_cast; ring
    have hsin : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
        2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ) := by
      rw [mul_comm Complex.I ((θ / 2 : ℝ) : ℂ), Complex.exp_mul_I,
        show -(((θ / 2 : ℝ) : ℂ) * Complex.I) = (-((θ / 2 : ℝ) : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [Complex.ofReal_sin]
      ring
    rw [hfac, hsin, norm_mul, norm_mul, norm_mul]
    have h1 : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have hhalf : |θ / 2| ≤ Real.pi / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsin_ge : (2 / Real.pi) * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    by_cases h0 : 0 ≤ θ / 2
    · rw [abs_of_nonneg h0]
      exact (Real.mul_le_sin h0 (by rwa [abs_of_nonneg h0] at hhalf)).trans (le_abs_self _)
    · push Not at h0
      have hneg : 0 ≤ -(θ / 2) := by linarith
      rw [abs_of_neg h0, ← abs_neg (Real.sin (θ / 2)), ← Real.sin_neg]
      exact (Real.mul_le_sin hneg (by rwa [abs_of_neg h0] at hhalf)).trans (le_abs_self _)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_ge
  linarith

noncomputable def Gfun (N : ℝ) (u : ℝ) : ℂ :=
  ∑ k ∈ S_of N, ((ρ_of N (γ_of N k) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((γ_of N k * u : ℝ) : ℂ))

lemma Gfun_continuous (N : ℝ) : Continuous (Gfun N) := by
  unfold Gfun
  fun_prop

lemma Gfun_norm_periodic {N : ℝ} (hN : 2 < N) (u : ℝ) (m : ℤ) :
    ‖Gfun N (u + (m : ℝ) * L_of N)‖ = ‖Gfun N u‖ := by
  have hL : 0 < L_of N := Real.log_pos (by linarith)
  have hfac : Gfun N (u + (m : ℝ) * L_of N) =
      Complex.exp (Complex.I * ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ)) * Gfun N u := by
    unfold Gfun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : γ_of N k * (u + (m : ℝ) * L_of N) =
        γ_of N k * u + (Real.pi / 4 * (m : ℝ)) + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold γ_of; push_cast; field_simp [hL.ne']; ring
    have hcexp : Complex.exp (Complex.I * ((γ_of N k * (u + (m : ℝ) * L_of N) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((γ_of N k * u : ℝ) : ℂ)) := by
      rw [harg]
      have hsplit : Complex.I * ((γ_of N k * u + Real.pi / 4 * (m : ℝ) + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * ((γ_of N k * u : ℝ) : ℂ) +
          Complex.I * ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ) +
          (((k : ℤ) * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
      ring
    rw [hcexp]; ring
  rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma S_eq_Icc_and_bounds {N : ℝ} (hN : Real.exp 20 ≤ N) :
    19 ≤ L_of N ∧ 12 ≤ b_of N ∧ ((S_of N).card : ℝ) ≤ Real.exp (L_of N / 2) ∧
    (∃ i0 i1 : ℕ, i0 ≤ i1 ∧ S_of N = Finset.Icc i0 i1) ∧
    (∀ k ∈ S_of N, 0 ≤ ρ_of N (γ_of N k) ∧ ρ_of N (γ_of N k) ≤ 1 / 2) := by
  have hNpos : 0 < N := (Real.exp_pos 20).trans_le hN
  have hL19 : 19 ≤ L_of N := by
    unfold L_of
    rw [Real.log_div hNpos.ne' (by norm_num)]
    linarith [(Real.le_log_iff_exp_le hNpos).mpr hN, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLpos : 0 < L_of N := by linarith
  have hexpL : Real.exp (L_of N) = N / 2 := Real.exp_log (by positivity)
  have hb12 : 12 ≤ b_of N := by
    unfold b_of
    rw [le_div_iff₀ hLpos]
    apply (Real.le_sqrt (by positivity) (by positivity : 0 ≤ N / 2)).mpr
    have he := Real.pow_div_factorial_le_exp (L_of N) hLpos.le 6
    rw [hexpL] at he
    norm_num [Nat.factorial] at he
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19) hL19 4
    nlinarith [he, mul_le_mul_of_nonneg_right ht (sq_nonneg (L_of N)), sq_nonneg (L_of N)]
  have hS_ne : (S_of N).Nonempty := by
    let k0 : ℕ := ⌈10 * L_of N / (2 * Real.pi)⌉₊
    refine ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩⟩
    · have hk0_le : (k0 : ℝ) ≤ 10 * L_of N / (2 * Real.pi) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h10b : 10 * L_of N / (2 * Real.pi) ≤ b_of N * L_of N / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hLpos.le) (by positivity)
      have hfl : b_of N * L_of N / (2 * Real.pi) < (⌊b_of N * L_of N / (2 * Real.pi)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hlt : (k0 : ℝ) < ((⌊b_of N * L_of N / (2 * Real.pi)⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hlt
    · have hk0_ge : 10 * L_of N / (2 * Real.pi) ≤ (k0 : ℝ) := Nat.le_ceil _
      unfold γ_of
      have hpi : 0 < 2 * Real.pi := by positivity
      rw [le_div_iff₀ hLpos]
      have : 10 * L_of N ≤ 2 * Real.pi * (k0 : ℝ) := by
        have := (div_le_iff₀ hpi).mp hk0_ge; linarith
      nlinarith [Real.pi_pos]
    · have hk0_le : (k0 : ℝ) ≤ 10 * L_of N / (2 * Real.pi) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      unfold γ_of
      rw [div_le_iff₀ hLpos]
      have hpi_lt : Real.pi < 4 := Real.pi_lt_four
      have hmul : 2 * Real.pi * (10 * L_of N / (2 * Real.pi)) = 10 * L_of N := by field_simp [Real.pi_pos.ne']
      have h1 : 2 * Real.pi * ((k0 : ℝ) + 1 / 8) ≤ 10 * L_of N + 2 * Real.pi * (9 / 8) := by
        nlinarith [Real.pi_pos]
      nlinarith
  have hS_Icc : ∃ i0 i1 : ℕ, i0 ≤ i1 ∧ S_of N = Finset.Icc i0 i1 := by
    refine ⟨(S_of N).min' hS_ne, (S_of N).max' hS_ne, (S_of N).min'_le _ ((S_of N).max'_mem hS_ne), ?_⟩
    ext k
    simp only [Finset.mem_Icc]
    constructor
    · intro hk; exact ⟨(S_of N).min'_le k hk, (S_of N).le_max' k hk⟩
    · rintro ⟨hk0, hk1⟩
      have hmin := Finset.mem_filter.mp ((S_of N).min'_mem hS_ne)
      have hmax := Finset.mem_filter.mp ((S_of N).max'_mem hS_ne)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
      · exact lt_of_le_of_lt hk1 (Finset.mem_range.mp hmax.1)
      · have hcast : (((S_of N).min' hS_ne : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        have : γ_of N ((S_of N).min' hS_ne) ≤ γ_of N k := by
          unfold γ_of
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLpos.le
        exact hmin.2.1.trans this
      · have hcast : (k : ℝ) ≤ (((S_of N).max' hS_ne : ℕ) : ℝ) := by exact_mod_cast hk1
        have : γ_of N k ≤ γ_of N ((S_of N).max' hS_ne) := by
          unfold γ_of
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLpos.le
        exact this.trans hmax.2.2
  have hcard : ((S_of N).card : ℝ) ≤ Real.exp (L_of N / 2) := by
    have hsub : S_of N ⊆ Finset.range (⌊b_of N * L_of N / (2 * Real.pi)⌋₊ + 2) := Finset.filter_subset _ _
    have hcle : ((S_of N).card : ℝ) ≤ (⌊b_of N * L_of N / (2 * Real.pi)⌋₊ : ℝ) + 2 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hfl : (⌊b_of N * L_of N / (2 * Real.pi)⌋₊ : ℝ) ≤ b_of N * L_of N / (2 * Real.pi) :=
      Nat.floor_le (by positivity)
    have hbL : b_of N * L_of N = Real.exp (L_of N / 2) := by
      unfold b_of
      rw [div_mul_cancel₀ _ hLpos.ne', ← hexpL, Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1; ring
    have hexp_ge : 100 ≤ Real.exp (L_of N / 2) := by
      have h3 := Real.pow_div_factorial_le_exp (L_of N / 2) (by linarith) 3
      norm_num [Nat.factorial] at h3
      have hpow : (19 / 2 : ℝ) ^ 3 ≤ (L_of N / 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (19 / 2 : ℝ) ^ 3 / 6 ≥ 100 by norm_num]
    have hdiv_le : Real.exp (L_of N / 2) / (2 * Real.pi) ≤ Real.exp (L_of N / 2) / 6 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [Real.pi_gt_three])
    rw [hbL] at hcle hfl
    linarith
  have hrho : ∀ k ∈ S_of N, 0 ≤ ρ_of N (γ_of N k) ∧ ρ_of N (γ_of N k) ≤ 1 / 2 := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have h1 : 1 ≤ γ_of N k / (2 * Real.pi) := by
      rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]
    have h2 : γ_of N k / (2 * Real.pi) ≤ Real.exp (L_of N / 2) := by
      have hb_le : b_of N ≤ Real.exp (L_of N / 2) := by
        unfold b_of
        rw [div_le_iff₀ hLpos, ← hexpL, Real.sqrt_eq_rpow, ← Real.exp_mul]
        rw [show L_of N * (1 / 2) = L_of N / 2 by ring]
        nlinarith [Real.exp_pos (L_of N / 2)]
      have : γ_of N k / (2 * Real.pi) ≤ γ_of N k :=
        div_le_self (by linarith) (by linarith [Real.pi_gt_three])
      linarith
    unfold ρ_of
    refine ⟨div_nonneg (Real.log_nonneg h1) hLpos.le, ?_⟩
    rw [div_le_iff₀ hLpos]
    calc Real.log (γ_of N k / (2 * Real.pi)) ≤ Real.log (Real.exp (L_of N / 2)) :=
          Real.log_le_log (by linarith) h2
      _ = L_of N / 2 := Real.log_exp _
      _ = 1 / 2 * L_of N := by ring
  exact ⟨hL19, hb12, hcard, hS_Icc, hrho⟩

lemma Gfun_norm_le_div {N : ℝ} (hN : Real.exp 20 ≤ N) {u : ℝ} (hu0 : u ≠ 0)
    (huL : |u| ≤ L_of N / 2) :
    ‖Gfun N u‖ ≤ L_of N / (2 * |u|) := by
  obtain ⟨hL19, _, _, ⟨i0, i1, hi01, hSIcc⟩, hrho⟩ := S_eq_Icc_and_bounds hN
  have hLpos : 0 < L_of N := by linarith
  set θ : ℝ := 2 * Real.pi * u / L_of N
  have hθ_abs : |θ| ≤ Real.pi := by
    dsimp only [θ]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hLpos, div_le_iff₀ hLpos]
    nlinarith [Real.pi_pos]
  have hθ_ne : θ ≠ 0 := by
    dsimp only [θ]
    intro h0
    have h1 := (div_eq_zero_iff.mp h0).resolve_right hLpos.ne'
    exact hu0 ((mul_eq_zero.mp h1).resolve_left (by positivity))
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz1 : ‖z‖ = 1 := by dsimp only [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hzne : z ≠ 1 := by
    intro h1
    have hge := norm_cexp_sub_one_ge hθ_abs
    rw [show Complex.exp (Complex.I * (θ : ℂ)) = z from rfl, h1, sub_self, norm_zero] at hge
    have : 0 < (2 / Real.pi) * |θ| := mul_pos (by positivity) (abs_pos.mpr hθ_ne)
    linarith
  have hG_fac : Gfun N u =
      Complex.exp (Complex.I * ((θ / 8 : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Icc i0 i1, ((ρ_of N (γ_of N k) : ℝ) : ℂ) * z ^ k := by
    unfold Gfun
    rw [hSIcc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hzk : z ^ k = Complex.exp (Complex.I * (((k : ℝ) * θ : ℝ) : ℂ)) := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hzk]
    have harg : γ_of N k * u = θ / 8 + (k : ℝ) * θ := by
      dsimp only [θ]; unfold γ_of; ring
    rw [harg]; push_cast; rw [mul_add, Complex.exp_add]; ring
  rw [hG_fac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have habel := abel_sum_bound hi01
    (c := fun k => ρ_of N (γ_of N k)) (M := 1 / 2)
    (fun k hk => (hrho k (by rw [hSIcc]; exact hk)).1)
    (fun k hk => (hrho k (by rw [hSIcc]; exact hk)).2)
    (fun k hka hkb => by
      unfold ρ_of
      apply div_le_div_of_nonneg_right _ hLpos.le
      apply Real.log_le_log
      · have hkS : k ∈ S_of N := by rw [hSIcc]; exact Finset.mem_Icc.mpr ⟨hka, hkb.le⟩
        have hk10 : 10 ≤ γ_of N k := (Finset.mem_filter.mp hkS).2.1
        positivity
      · apply div_le_div_of_nonneg_right _ (by positivity)
        unfold γ_of
        apply div_le_div_of_nonneg_right _ hLpos.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        push_cast; linarith)
    hz1 hzne
  have hge := norm_cexp_sub_one_ge hθ_abs
  have hθ_lb : 4 * |u| / L_of N ≤ ‖z - 1‖ := by
    have hθ_eq : (2 / Real.pi) * |θ| = 4 * |u| / L_of N := by
      dsimp only [θ]
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hLpos]
      field_simp [Real.pi_pos.ne', hLpos.ne']; ring
    linarith
  have habs_pos : 0 < |u| := abs_pos.mpr hu0
  calc ‖∑ k ∈ Finset.Icc i0 i1, ((ρ_of N (γ_of N k) : ℝ) : ℂ) * z ^ k‖
      ≤ 4 * (1 / 2) / ‖z - 1‖ := habel
    _ ≤ 4 * (1 / 2) / (4 * |u| / L_of N) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hθ_lb
    _ = L_of N / (2 * |u|) := by field_simp [hLpos.ne', habs_pos.ne']

lemma Gfun_norm_le_exp_half {N : ℝ} (hN : Real.exp 20 ≤ N) (u : ℝ) :
    ‖Gfun N u‖ ≤ Real.exp (L_of N / 2) := by
  obtain ⟨_, _, hcard, _, hrho⟩ := S_eq_Icc_and_bounds hN
  unfold Gfun
  calc ‖∑ k ∈ S_of N, ((ρ_of N (γ_of N k) : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ_of N k * u : ℝ) : ℂ))‖
      ≤ ∑ k ∈ S_of N, ‖((ρ_of N (γ_of N k) : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ_of N k * u : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ S_of N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrho k hk).1,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith [(hrho k hk).2]
    _ = ((S_of N).card : ℝ) := by simp
    _ ≤ Real.exp (L_of N / 2) := hcard

lemma Gfun_L1_period_le {N : ℝ} (hN : Real.exp 20 ≤ N) :
    ∫ u in Icc (-L_of N / 2) (L_of N / 2), ‖Gfun N u‖ ≤ (L_of N) ^ 2 := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  set L := L_of N
  have hLpos : 0 < L := by linarith
  set δ : ℝ := L * Real.exp (-L / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < L / 2 := by
    dsimp only [δ]
    have he : 2 < Real.exp (L / 2) := by have := Real.add_one_le_exp (L / 2); linarith
    have he2 : Real.exp (-L / 2) < 1 / 2 := by
      rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    nlinarith
  have hcont : Continuous (fun u => ‖Gfun N u‖) := (Gfun_continuous N).norm
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
  have hsp1 : ∫ u in (-L / 2)..(L / 2), ‖Gfun N u‖ =
      (∫ u in (-L / 2)..(-δ), ‖Gfun N u‖) + (∫ u in (-δ)..(L / 2), ‖Gfun N u‖) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsp2 : ∫ u in (-δ)..(L / 2), ‖Gfun N u‖ =
      (∫ u in (-δ)..δ, ‖Gfun N u‖) + (∫ u in δ..(L / 2), ‖Gfun N u‖) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsp1, hsp2]
  have hmid : ∫ u in (-δ)..δ, ‖Gfun N u‖ ≤ 2 * L := by
    calc ∫ u in (-δ)..δ, ‖Gfun N u‖
        ≤ ∫ _u in (-δ)..δ, Real.exp (L / 2) :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ => Gfun_norm_le_exp_half hN u)
      _ = (δ - (-δ)) * Real.exp (L / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = 2 * L := by
          dsimp only [δ]
          have : Real.exp (-L / 2) * Real.exp (L / 2) = 1 := by
            rw [← Real.exp_add, show -L / 2 + L / 2 = 0 by ring, Real.exp_zero]
          calc (L * Real.exp (-L / 2) - -(L * Real.exp (-L / 2))) * Real.exp (L / 2)
              = 2 * L * (Real.exp (-L / 2) * Real.exp (L / 2)) := by ring
            _ = 2 * L := by rw [this, mul_one]
  have hlog_eval : ∫ u in δ..(L / 2), L / (2 * u) = (L / 2) * (Real.log (L / 2) - Real.log δ) := by
    have h1 : ∀ u, L / (2 * u) = (L / 2) * u⁻¹ := fun u => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos (by linarith),
      Real.log_div (by linarith) hδ_pos.ne']
  have hlog_bd : (L / 2) * (Real.log (L / 2) - Real.log δ) ≤ L ^ 2 / 4 := by
    have hrew : Real.log (L / 2) - Real.log δ = L / 2 - Real.log 2 := by
      dsimp only [δ]
      rw [Real.log_div hLpos.ne' (by norm_num), Real.log_mul hLpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hrew]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hright : ∫ u in δ..(L / 2), ‖Gfun N u‖ ≤ L ^ 2 / 4 := by
    have hint_rhs : IntervalIntegrable (fun u => L / (2 * u)) volume δ (L / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hδ_lt.le]
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    calc ∫ u in δ..(L / 2), ‖Gfun N u‖
        ≤ ∫ u in δ..(L / 2), L / (2 * u) := by
          refine intervalIntegral.integral_mono_on hδ_lt.le (hcont.intervalIntegrable _ _) hint_rhs fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
          simpa [abs_of_pos hu_pos] using Gfun_norm_le_div hN hu_pos.ne' (by rw [abs_of_pos hu_pos]; exact hu.2)
      _ = (L / 2) * (Real.log (L / 2) - Real.log δ) := hlog_eval
      _ ≤ L ^ 2 / 4 := hlog_bd
  have hleft : ∫ u in (-L / 2)..(-δ), ‖Gfun N u‖ ≤ L ^ 2 / 4 := by
    have hlog_neg : ∫ u in (-L / 2)..(-δ), L / (2 * (-u)) = (L / 2) * (Real.log (L / 2) - Real.log δ) := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun v => L / (2 * v)) (a := -L / 2) (b := -δ)
      have hlim1 : -(-δ) = δ := neg_neg δ
      have hlim2 : -(-L / 2) = L / 2 := by ring
      rw [hlim1, hlim2] at hsub
      exact hsub.trans hlog_eval
    have hint_rhs : IntervalIntegrable (fun u => L / (2 * (-u))) volume (-L / 2) (-δ) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith : -L / 2 ≤ -δ)]
      intro u hu
      have hne : 2 * (-u) ≠ 0 := by linarith [hu.2]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hne))
    calc ∫ u in (-L / 2)..(-δ), ‖Gfun N u‖
        ≤ ∫ u in (-L / 2)..(-δ), L / (2 * (-u)) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _) hint_rhs fun u hu => ?_
          have hu_neg : u < 0 := lt_of_le_of_lt hu.2 (by linarith)
          have habs : |u| = -u := abs_of_neg hu_neg
          simpa [habs] using Gfun_norm_le_div hN hu_neg.ne (by rw [habs]; linarith [hu.1])
      _ = (L / 2) * (Real.log (L / 2) - Real.log δ) := hlog_neg
      _ ≤ L ^ 2 / 4 := hlog_bd
  nlinarith

lemma Gfun_L1_any_period_le {N : ℝ} (hN : Real.exp 20 ≤ N) (a : ℝ) :
    ∫ u in Ioc a (a + L_of N), ‖Gfun N u‖ ≤ (L_of N) ^ 2 := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  have hN2 : 2 < N := by
    have : (2 : ℝ) < Real.exp 20 := by have := Real.add_one_le_exp (20 : ℝ); linarith
    linarith
  have hLpos : 0 < L_of N := by linarith
  have hper : Function.Periodic (fun u => ‖Gfun N u‖) (L_of N) := fun u => by
    simpa using Gfun_norm_periodic hN2 u 1
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + L_of N),
    hper.intervalIntegral_add_eq a (-L_of N / 2)]
  have hsum : -L_of N / 2 + L_of N = L_of N / 2 := by ring
  rw [hsum, intervalIntegral.integral_of_le (by linarith : -L_of N / 2 ≤ L_of N / 2),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  exact Gfun_L1_period_le hN

lemma Gfun_tail_exp_le {N : ℝ} (hN : Real.exp 20 ≤ N) (a : ℝ) :
    ∫ u in Iic a, ‖Gfun N u‖ * Real.exp (u / 2) ≤ 2 * Real.exp (a / 2) * (L_of N) ^ 2 := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  set L := L_of N
  have hLpos : 0 < L := by linarith
  let s : ℕ → Set ℝ := fun m => Ioc (a - ((m + 1 : ℕ) : ℝ) * L) (a - (m : ℝ) * L)
  have hUnion : (⋃ m : ℕ, s m) = Iic a := by
    ext u
    simp only [mem_iUnion, mem_Iic, s, mem_Ioc]
    constructor
    · rintro ⟨m, _, h2⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · intro hu
      let m : ℕ := ⌊(a - u) / L⌋₊
      have hm1 : (m : ℝ) ≤ (a - u) / L := Nat.floor_le (div_nonneg (by linarith) hLpos.le)
      have hm2 : (a - u) / L < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨m, ?_, ?_⟩
      · have := (div_lt_iff₀ hLpos).mp hm2; push_cast; linarith
      · have := (le_div_iff₀ hLpos).mp hm1; linarith
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro u hm hn
    simp only [s, mem_Ioc] at hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hle : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hint : IntegrableOn (fun u => ‖Gfun N u‖ * Real.exp (u / 2)) (Iic a) := by
    have hdom : IntegrableOn (fun u => Real.exp (L / 2) * Real.exp (u / 2)) (Iic a) := by
      have hrew : (fun u => Real.exp (L / 2) * Real.exp (u / 2)) =
          (fun u => Real.exp (L / 2) * Real.exp ((1 / 2) * u)) := by ext u; congr 2; ring
      rw [hrew]
      exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) a).const_mul (Real.exp (L / 2))
    refine hdom.mono' ((Gfun_continuous N).norm.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Gfun_norm_le_exp_half hN u) (Real.exp_pos _).le
  rw [← hUnion, MeasureTheory.integral_iUnion (fun m => measurableSet_Ioc) hdisj (by rwa [hUnion])]
  have hterm : ∀ m : ℕ, ∫ u in s m, ‖Gfun N u‖ * Real.exp (u / 2) ≤
      (Real.exp (a / 2) * L ^ 2) * (Real.exp (-L / 2)) ^ m := by
    intro m
    have hint_m : IntegrableOn (fun u => ‖Gfun N u‖ * Real.exp (u / 2)) (s m) :=
      hint.mono_set (by rw [← hUnion]; exact subset_iUnion s m)
    have hdom_m : IntegrableOn (fun u => ‖Gfun N u‖ * Real.exp ((a - (m : ℝ) * L) / 2)) (s m) :=
      ((Gfun_continuous N).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _
    have h1 : ∫ u in s m, ‖Gfun N u‖ * Real.exp (u / 2) ≤
        ∫ u in s m, ‖Gfun N u‖ * Real.exp ((a - (m : ℝ) * L) / 2) := by
      refine setIntegral_mono_on hint_m hdom_m measurableSet_Ioc fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2])) (norm_nonneg _)
    rw [integral_mul_const] at h1
    have hsm_eq : s m = Ioc (a - ((m + 1 : ℕ) : ℝ) * L) ((a - ((m + 1 : ℕ) : ℝ) * L) + L) := by
      dsimp only [s]; congr 1; push_cast; ring
    have hper_le : ∫ u in s m, ‖Gfun N u‖ ≤ L ^ 2 := by
      rw [hsm_eq]; exact Gfun_L1_any_period_le hN (a - ((m + 1 : ℕ) : ℝ) * L)
    have hexp_eq : Real.exp ((a - (m : ℝ) * L) / 2) = Real.exp (a / 2) * (Real.exp (-L / 2)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc ∫ u in s m, ‖Gfun N u‖ * Real.exp (u / 2)
        ≤ (∫ u in s m, ‖Gfun N u‖) * Real.exp ((a - (m : ℝ) * L) / 2) := h1
      _ ≤ L ^ 2 * Real.exp ((a - (m : ℝ) * L) / 2) := mul_le_mul_of_nonneg_right hper_le (Real.exp_pos _).le
      _ = (Real.exp (a / 2) * L ^ 2) * (Real.exp (-L / 2)) ^ m := by rw [hexp_eq]; ring
  have hgeom_lt : Real.exp (-L / 2) < 1 / 2 := by
    have he : 2 < Real.exp (L / 2) := by have := Real.add_one_le_exp (L / 2); linarith
    rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hsum_lhs : Summable (fun m : ℕ => ∫ u in s m, ‖Gfun N u‖ * Real.exp (u / 2)) :=
    (hasSum_integral_iUnion (fun m => measurableSet_Ioc) hdisj (by rwa [hUnion])).summable
  have hsum_rhs : Summable (fun m : ℕ => (Real.exp (a / 2) * L ^ 2) * (Real.exp (-L / 2)) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
  calc ∑' m : ℕ, ∫ u in s m, ‖Gfun N u‖ * Real.exp (u / 2)
      ≤ ∑' m : ℕ, (Real.exp (a / 2) * L ^ 2) * (Real.exp (-L / 2)) ^ m :=
        hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = (Real.exp (a / 2) * L ^ 2) * (1 - Real.exp (-L / 2))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
    _ ≤ (Real.exp (a / 2) * L ^ 2) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    _ = 2 * Real.exp (a / 2) * L ^ 2 := by ring

/-! ### Part 4: Symmetric difference bounds on D1 \ D2 and D2 \ D1 -/

lemma sum_neg_of_mem_D1 {p : ℝ × ℝ} (hp : p ∈ D1) : p.1 + p.2 < 0 := by
  change Real.exp p.1 + Real.exp p.2 < 2 at hp
  have hamgm : 2 * Real.exp ((p.1 + p.2) / 2) ≤ Real.exp p.1 + Real.exp p.2 := by
    have hsq : 0 ≤ (Real.exp (p.1 / 2) - Real.exp (p.2 / 2)) ^ 2 := sq_nonneg _
    have h1 : Real.exp (p.1 / 2) ^ 2 = Real.exp p.1 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (p.2 / 2) ^ 2 = Real.exp p.2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (p.1 / 2) * Real.exp (p.2 / 2) = Real.exp ((p.1 + p.2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have hexp_lt : Real.exp ((p.1 + p.2) / 2) < 1 := by linarith
  have hlt : (p.1 + p.2) / 2 < 0 := by rwa [← Real.exp_zero, Real.exp_lt_exp] at hexp_lt
  linarith

lemma err_D1_sdiff_D2_le {N : ℝ} (hN : Real.exp 20 ≤ N) :
    ∫ p in D1 \ D2 (L_of N), ‖Gfun N p.1‖ * ‖Gfun N p.2‖ * Real.exp ((p.1 + p.2) / 2) ≤ 2 * (L_of N) ^ 2 := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  set L := L_of N
  have hLpos : 0 < L := by linarith
  let A : Set (ℝ × ℝ) := Iic (Real.log 2) ×ˢ Iic (Real.log 2 - L)
  let B : Set (ℝ × ℝ) := Iic (Real.log 2 - L) ×ˢ Iic (Real.log 2)
  have hsub : D1 \ D2 L ⊆ A ∪ B := by
    rintro ⟨u, v⟩ ⟨h1, h2⟩
    have huv_neg := sum_neg_of_mem_D1 h1
    have h1' := D1_subset_Iic_prod h1
    have hge : L ≤ |u - v| := by
      change ¬ (u + v < 0 ∧ |u - v| < L) at h2
      rw [not_and_or, not_lt] at h2
      exact not_lt.mp (h2.resolve_left (not_le.mpr huv_neg))
    rcases le_abs.mp hge with hpos | hneg
    · left; exact ⟨h1'.1, by have := h1'.1; simp only [mem_Iic] at this ⊢; linarith⟩
    · right; exact ⟨by have := h1'.2; simp only [mem_Iic] at this ⊢; linarith, h1'.2⟩
  let f : ℝ × ℝ → ℝ := fun p => ‖Gfun N p.1‖ * ‖Gfun N p.2‖ * Real.exp ((p.1 + p.2) / 2)
  have hf_eq : ∀ p : ℝ × ℝ, f p = (‖Gfun N p.1‖ * Real.exp (p.1 / 2)) * (‖Gfun N p.2‖ * Real.exp (p.2 / 2)) := by
    intro p; dsimp only [f]; rw [add_div, Real.exp_add]; ring
  have hint_g : ∀ c : ℝ, IntegrableOn (fun u => ‖Gfun N u‖ * Real.exp (u / 2)) (Iic c) := fun c => by
    have hdom : IntegrableOn (fun u => Real.exp (L / 2) * Real.exp (u / 2)) (Iic c) := by
      have hrew : (fun u => Real.exp (L / 2) * Real.exp (u / 2)) =
          (fun u => Real.exp (L / 2) * Real.exp ((1 / 2) * u)) := by ext u; congr 2; ring
      rw [hrew]
      exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) c).const_mul (Real.exp (L / 2))
    refine hdom.mono' ((Gfun_continuous N).norm.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Gfun_norm_le_exp_half hN u) (Real.exp_pos _).le
  have hint_A : IntegrableOn f A := by
    have hfe : f = fun p : ℝ × ℝ => (‖Gfun N p.1‖ * Real.exp (p.1 / 2)) * (‖Gfun N p.2‖ * Real.exp (p.2 / 2)) := funext hf_eq
    rw [hfe, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hint_g (Real.log 2)).mul_prod (hint_g (Real.log 2 - L))
  have hint_B : IntegrableOn f B := by
    have hfe : f = fun p : ℝ × ℝ => (‖Gfun N p.1‖ * Real.exp (p.1 / 2)) * (‖Gfun N p.2‖ * Real.exp (p.2 / 2)) := funext hf_eq
    rw [hfe, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hint_g (Real.log 2 - L)).mul_prod (hint_g (Real.log 2))
  have hint_AB : IntegrableOn f (A ∪ B) := hint_A.union hint_B
  have hmono1 : ∫ p in D1 \ D2 L, f p ≤ ∫ p in A ∪ B, f p :=
    setIntegral_mono_set hint_AB (ae_of_all _ fun p => by dsimp only [f]; positivity) (ae_of_all _ hsub)
  have hunion_le : ∫ p in A ∪ B, f p ≤ (∫ p in A, f p) + (∫ p in B, f p) := by
    have hBm : MeasurableSet (B \ A) := (measurableSet_Iic.prod measurableSet_Iic).diff (measurableSet_Iic.prod measurableSet_Iic)
    rw [show A ∪ B = A ∪ (B \ A) from union_sdiff_self.symm,
      setIntegral_union disjoint_sdiff_self_right hBm hint_A (hint_B.mono_set sdiff_subset)]
    have hle : ∫ p in B \ A, f p ≤ ∫ p in B, f p :=
      setIntegral_mono_set hint_B (ae_of_all _ fun p => by dsimp only [f]; positivity) (ae_of_all _ sdiff_subset)
    linarith
  have hval_A : ∫ p in A, f p ≤ 8 * Real.exp (-L / 2) * L ^ 4 := by
    have hfe : f = fun p : ℝ × ℝ => (‖Gfun N p.1‖ * Real.exp (p.1 / 2)) * (‖Gfun N p.2‖ * Real.exp (p.2 / 2)) := funext hf_eq
    rw [hfe, Measure.volume_eq_prod, ← Measure.prod_restrict]
    dsimp only
    rw [integral_prod_mul (f := fun u => ‖Gfun N u‖ * Real.exp (u / 2)) (g := fun v => ‖Gfun N v‖ * Real.exp (v / 2))]
    have h1 := Gfun_tail_exp_le hN (Real.log 2)
    have h2 := Gfun_tail_exp_le hN (Real.log 2 - L)
    have hnn2 : 0 ≤ ∫ v in Iic (Real.log 2 - L), ‖Gfun N v‖ * Real.exp (v / 2) :=
      setIntegral_nonneg measurableSet_Iic fun v _ => by positivity
    have hprod_exp : Real.exp (Real.log 2 / 2) * Real.exp ((Real.log 2 - L) / 2) = 2 * Real.exp (-L / 2) := by
      rw [← Real.exp_add, show Real.log 2 / 2 + (Real.log 2 - L) / 2 = Real.log 2 + (-L / 2) by ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    calc (∫ u in Iic (Real.log 2), ‖Gfun N u‖ * Real.exp (u / 2)) *
            (∫ v in Iic (Real.log 2 - L), ‖Gfun N v‖ * Real.exp (v / 2))
        ≤ (2 * Real.exp (Real.log 2 / 2) * L ^ 2) * (2 * Real.exp ((Real.log 2 - L) / 2) * L ^ 2) :=
          mul_le_mul h1 h2 hnn2 (by positivity)
      _ = 4 * (Real.exp (Real.log 2 / 2) * Real.exp ((Real.log 2 - L) / 2)) * L ^ 4 := by ring
      _ = 8 * Real.exp (-L / 2) * L ^ 4 := by rw [hprod_exp]; ring
  have hval_B : ∫ p in B, f p ≤ 8 * Real.exp (-L / 2) * L ^ 4 := by
    have hfe : f = fun p : ℝ × ℝ => (‖Gfun N p.1‖ * Real.exp (p.1 / 2)) * (‖Gfun N p.2‖ * Real.exp (p.2 / 2)) := funext hf_eq
    rw [hfe, Measure.volume_eq_prod, ← Measure.prod_restrict]
    dsimp only
    rw [integral_prod_mul (f := fun u => ‖Gfun N u‖ * Real.exp (u / 2)) (g := fun v => ‖Gfun N v‖ * Real.exp (v / 2))]
    have h1 := Gfun_tail_exp_le hN (Real.log 2 - L)
    have h2 := Gfun_tail_exp_le hN (Real.log 2)
    have hnn2 : 0 ≤ ∫ v in Iic (Real.log 2), ‖Gfun N v‖ * Real.exp (v / 2) :=
      setIntegral_nonneg measurableSet_Iic fun v _ => by positivity
    have hprod_exp : Real.exp ((Real.log 2 - L) / 2) * Real.exp (Real.log 2 / 2) = 2 * Real.exp (-L / 2) := by
      rw [← Real.exp_add, show (Real.log 2 - L) / 2 + Real.log 2 / 2 = Real.log 2 + (-L / 2) by ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    calc (∫ u in Iic (Real.log 2 - L), ‖Gfun N u‖ * Real.exp (u / 2)) *
            (∫ v in Iic (Real.log 2), ‖Gfun N v‖ * Real.exp (v / 2))
        ≤ (2 * Real.exp ((Real.log 2 - L) / 2) * L ^ 2) * (2 * Real.exp (Real.log 2 / 2) * L ^ 2) :=
          mul_le_mul h1 h2 hnn2 (by positivity)
      _ = 4 * (Real.exp ((Real.log 2 - L) / 2) * Real.exp (Real.log 2 / 2)) * L ^ 4 := by ring
      _ = 8 * Real.exp (-L / 2) * L ^ 4 := by rw [hprod_exp]; ring
  have hdec : 8 * Real.exp (-L / 2) * L ^ 4 ≤ L ^ 2 := by
    have hL2_le : 8 * L ^ 2 ≤ Real.exp (L / 2) := by
      set z : ℝ := L / 6
      have hz : 19 / 6 ≤ z := by dsimp only [z]; linarith
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ z) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hsum
      norm_num at hsum
      have hz_lin : (9 / 2) * z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
        nlinarith [sq_nonneg (z - 19 / 6)]
      have hexpz : (3 / 4) * L ≤ Real.exp z := by
        have : (3 / 4) * L = (9 / 2) * z := by dsimp only [z]; ring
        linarith
      have hcube : ((3 / 4) * L) ^ 3 ≤ Real.exp (L / 2) := by
        have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ (3 / 4) * L) hexpz 3
        have h2 : (Real.exp z) ^ 3 = Real.exp (L / 2) := by
          rw [← Real.exp_nat_mul]; dsimp only [z]; congr 1; ring
        linarith
      nlinarith [sq_nonneg L]
    have hpos_e : 0 < Real.exp (L / 2) := Real.exp_pos _
    rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg]
    have h1 : 8 * (Real.exp (L / 2))⁻¹ * L ^ 4 = (8 * L ^ 2 / Real.exp (L / 2)) * L ^ 2 := by
      field_simp [hpos_e.ne']
    rw [h1]
    have hdiv : 8 * L ^ 2 / Real.exp (L / 2) ≤ 1 := (div_le_one hpos_e).mpr hL2_le
    nlinarith [sq_nonneg L]
  linarith

lemma exp_add_exp_neg_sub_two_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u + Real.exp (-u) - 2 ≤ 2 * u ^ 2 := by
  have h1 : Real.exp u ≤ 1 + u + u ^ 2 := by
    have hq := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hq
    rw [abs_of_nonneg hu0, abs_le] at hq
    nlinarith [sq_nonneg u]
  have h2 : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
    have hq := Real.exp_bound (x := -u) (n := 2) (by rw [abs_neg, abs_of_nonneg hu0]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hq
    rw [abs_neg, abs_of_nonneg hu0, abs_le] at hq
    nlinarith [sq_nonneg u]
  linarith

lemma two_sub_exp_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ 2 - Real.exp u := by
  have h1 : Real.exp u ≤ 1 + u + u ^ 2 := by
    have hq := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hq
    rw [abs_of_nonneg hu0, abs_le] at hq
    nlinarith [sq_nonneg u]
  nlinarith

lemma err_D2_sdiff_D1_half_le {N : ℝ} (hN : Real.exp 20 ≤ N) :
    ∫ p in (D2 (L_of N) \ D1) ∩ {p : ℝ × ℝ | 0 < p.1},
      ‖Gfun N p.1‖ * ‖Gfun N p.2‖ * Real.exp ((p.1 + p.2) / 2) ≤ 3 * (L_of N) ^ 2 := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  have hN2 : 2 < N := by
    have : (2 : ℝ) < Real.exp 20 := by have := Real.add_one_le_exp (20 : ℝ); linarith
    linarith
  set L := L_of N
  have hLpos : 0 < L := by linarith
  let f : ℝ × ℝ → ℝ := fun p => ‖Gfun N p.1‖ * ‖Gfun N p.2‖ * Real.exp ((p.1 + p.2) / 2)
  have hf_cont : Continuous f :=
    (((Gfun_continuous N).norm.comp continuous_fst).mul
      ((Gfun_continuous N).norm.comp continuous_snd)).mul
      (Real.continuous_exp.comp ((continuous_fst.add continuous_snd).div_const 2))
  let E : Set (ℝ × ℝ) := (D2 L \ D1) ∩ {p : ℝ × ℝ | 0 < p.1}
  have hE_meas : MeasurableSet E :=
    ((measurableSet_D2 L).diff measurableSet_D1).inter (measurableSet_lt measurable_const continuous_fst.measurable)
  have hint_D2 : IntegrableOn f (D2 L) := by
    refine ((integrableOn_exp_half_D2 hLpos).const_mul (Real.exp (L / 2) * Real.exp (L / 2))).mono'
      hf_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Gfun_norm_le_exp_half hN p.1) (Gfun_norm_le_exp_half hN p.2) (norm_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have hint_E : Integrable (E.indicator f) :=
    (integrable_indicator_iff hE_meas).mpr (hint_D2.mono_set (inter_subset_left.trans sdiff_subset))
  rw [← integral_indicator hE_meas, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_E]
  have hrow_zero : ∀ u : ℝ, u ∉ Ioo 0 (L / 2) → (∫ v : ℝ, E.indicator f (u, v)) = 0 := by
    intro u hu
    have hz : ∀ v : ℝ, E.indicator f (u, v) = 0 := fun v => by
      apply indicator_of_notMem
      rintro ⟨⟨⟨hsum, habs⟩, _⟩, hu0⟩
      have hult : u < L / 2 := by have := (abs_lt.mp habs).2; linarith
      exact hu ⟨hu0, hult⟩
    simp_rw [hz]; exact integral_zero _ _
  have hrow_ind : (fun u : ℝ => ∫ v : ℝ, E.indicator f (u, v)) =
      (Ioo 0 (L / 2)).indicator (fun u => ∫ v : ℝ, E.indicator f (u, v)) := by
    ext u
    by_cases hu : u ∈ Ioo 0 (L / 2)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, hrow_zero u hu]
  rw [hrow_ind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ L / 2)]
  have hint_row : IntegrableOn (fun u : ℝ => ∫ v : ℝ, E.indicator f (u, v)) (Ioo 0 (L / 2)) :=
    hint_E.integral_prod_left.integrableOn
  have hsp : (∫ u in (0 : ℝ)..(L / 2), ∫ v : ℝ, E.indicator f (u, v)) =
      (∫ u in (0 : ℝ)..(1 / 2), ∫ v : ℝ, E.indicator f (u, v)) +
      (∫ u in (1 / 2 : ℝ)..(L / 2), ∫ v : ℝ, E.indicator f (u, v)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact hint_row.mono_set (Ioo_subset_Ioo le_rfl (by linarith))
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      exact hint_row.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl)
  rw [hsp]
  -- Subcase A: 0 < u < 1/2
  have hpartA : ∫ u in (0 : ℝ)..(1 / 2), ∫ v : ℝ, E.indicator f (u, v) ≤ L ^ 2 := by
    have hpt : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ∫ v : ℝ, E.indicator f (u, v) ≤ 2 * L ^ 2 := by
      intro u hu
      have hu_pos : 0 < u := hu.1
      have h2e : (1 / 4 : ℝ) ≤ 2 - Real.exp u := two_sub_exp_ge hu_pos.le hu.2.le
      have hpos2e : 0 < 2 - Real.exp u := by linarith
      let v0 : ℝ := Real.log (2 - Real.exp u)
      have hv0_le : v0 ≤ -u := by
        dsimp only [v0]
        rw [Real.log_le_iff_le_exp hpos2e]
        have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 := sq_nonneg _
        have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-u / 2) ^ 2 = Real.exp (-u) := by rw [sq, ← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
          rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
        nlinarith
      have hv0_gt : -L / 2 < v0 := by
        dsimp only [v0]
        have h1 : Real.exp (-L / 2) < 1 / 4 := by
          have he := Real.add_one_le_exp (L / 2)
          rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        exact (Real.lt_log_iff_exp_lt hpos2e).mpr (lt_of_lt_of_le h1 h2e)
      have hlen : (-u) - v0 ≤ 8 * u ^ 2 := by
        dsimp only [v0]
        have hrew : (-u) - Real.log (2 - Real.exp u) = Real.log (Real.exp (-u) / (2 - Real.exp u)) := by
          rw [Real.log_div (Real.exp_pos _).ne' hpos2e.ne', Real.log_exp]
        rw [hrew]
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-u)) hpos2e)
        have hnum : Real.exp (-u) / (2 - Real.exp u) - 1 = (Real.exp u + Real.exp (-u) - 2) / (2 - Real.exp u) := by
          field_simp [hpos2e.ne']; ring
        have hle_num := exp_add_exp_neg_sub_two_le hu_pos.le hu.2.le
        calc Real.log (Real.exp (-u) / (2 - Real.exp u))
            ≤ (Real.exp u + Real.exp (-u) - 2) / (2 - Real.exp u) := by linarith
          _ ≤ (2 * u ^ 2) / (1 / 4) := div_le_div₀ (by positivity) hle_num (by norm_num) h2e
          _ = 8 * u ^ 2 := by ring
      have hdom_v : ∀ v : ℝ, E.indicator f (u, v) ≤ (Icc v0 (-u)).indicator (fun _ => (L / (2 * u)) ^ 2) v := by
        intro v
        by_cases hmem : (u, v) ∈ E
        · have hv_mem : v ∈ Icc v0 (-u) := by
            rcases hmem with ⟨⟨⟨hsum, _⟩, hnotD1⟩, _⟩
            change ¬ (Real.exp u + Real.exp v < 2) at hnotD1
            exact ⟨(Real.log_le_iff_le_exp hpos2e).mpr (by linarith), by linarith⟩
          rw [indicator_of_mem hmem, indicator_of_mem hv_mem]
          have hGu : ‖Gfun N u‖ ≤ L / (2 * u) := by
            simpa [abs_of_pos hu_pos] using Gfun_norm_le_div hN hu_pos.ne' (by rw [abs_of_pos hu_pos]; linarith)
          have hv_neg : v < 0 := by linarith [hv_mem.2]
          have hv_abs : |v| = -v := abs_of_neg hv_neg
          have hGv : ‖Gfun N v‖ ≤ L / (2 * u) := by
            have h1 := Gfun_norm_le_div hN hv_neg.ne (by rw [hv_abs]; linarith [hv_mem.1])
            rw [hv_abs] at h1
            exact h1.trans (div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith [hv_mem.2]))
          have hexp1 : Real.exp ((u + v) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv_mem.2])
          dsimp only [f]
          calc ‖Gfun N u‖ * ‖Gfun N v‖ * Real.exp ((u + v) / 2)
              ≤ (L / (2 * u)) * (L / (2 * u)) * 1 :=
                mul_le_mul (mul_le_mul hGu hGv (norm_nonneg _) (by positivity)) hexp1 (Real.exp_pos _).le (by positivity)
            _ = (L / (2 * u)) ^ 2 := by ring
        · rw [indicator_of_notMem hmem]
          exact indicator_nonneg (fun _ _ => sq_nonneg _) v
      have hint_rhs : Integrable ((Icc v0 (-u)).indicator (fun _ => (L / (2 * u)) ^ 2)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hint_v : Integrable (fun v => E.indicator f (u, v)) := by
        refine hint_rhs.mono' ?_ (ae_of_all _ fun v => ?_)
        · have hm : Measurable (fun v : ℝ => E.indicator f (u, v)) :=
            (hf_cont.comp (continuous_const.prodMk continuous_id)).measurable.indicator (measurable_prodMk_left hE_meas)
          exact hm.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => by dsimp only [f]; positivity) _)]
          exact hdom_v v
      calc ∫ v : ℝ, E.indicator f (u, v)
          ≤ ∫ v : ℝ, (Icc v0 (-u)).indicator (fun _ => (L / (2 * u)) ^ 2) v :=
            integral_mono hint_v hint_rhs hdom_v
        _ = ((-u) - v0) * (L / (2 * u)) ^ 2 := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le hv0_le]
        _ ≤ (8 * u ^ 2) * (L / (2 * u)) ^ 2 := mul_le_mul_of_nonneg_right hlen (sq_nonneg _)
        _ = 2 * L ^ 2 := by field_simp [hu_pos.ne']; ring
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    calc ∫ u in Ioo (0 : ℝ) (1 / 2), ∫ v : ℝ, E.indicator f (u, v)
        ≤ ∫ _u in Ioo (0 : ℝ) (1 / 2), (2 * L ^ 2) :=
          setIntegral_mono_on (hint_row.mono_set (Ioo_subset_Ioo le_rfl (by linarith)))
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt
      _ = (1 / 2) * (2 * L ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]; ring
      _ = L ^ 2 := by ring
  -- Subcase B: 1/2 < u < L/2
  have hpartB : ∫ u in (1 / 2 : ℝ)..(L / 2), ∫ v : ℝ, E.indicator f (u, v) ≤ 2 * L ^ 2 := by
    have hpt : ∀ u ∈ Ioo (1 / 2 : ℝ) (L / 2), ∫ v : ℝ, E.indicator f (u, v) ≤ L ^ 2 / (2 * u ^ 2) := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hGu : ‖Gfun N u‖ ≤ L / (2 * u) := by
        simpa [abs_of_pos hu_pos] using Gfun_norm_le_div hN hu_pos.ne' (by rw [abs_of_pos hu_pos]; exact hu.2.le)
      have hdom_v : ∀ v : ℝ, E.indicator f (u, v) ≤
          (Iic (-u)).indicator (fun v => (L / (2 * u)) ^ 2 * Real.exp ((u + v) / 2)) v := by
        intro v
        by_cases hmem : (u, v) ∈ E
        · have hsum : u + v < 0 := hmem.1.1.1
          have habs : |u - v| < L := hmem.1.1.2
          have hv_mem : v ∈ Iic (-u) := by simp only [mem_Iic]; linarith
          rw [indicator_of_mem hmem, indicator_of_mem hv_mem]
          have hGv : ‖Gfun N v‖ ≤ L / (2 * u) := by
            by_cases hv_ge : -L / 2 ≤ v
            · have hv_neg : v < 0 := by linarith
              have hv_abs : |v| = -v := abs_of_neg hv_neg
              have h1 := Gfun_norm_le_div hN hv_neg.ne (by rw [hv_abs]; linarith)
              rw [hv_abs] at h1
              exact h1.trans (div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith))
            · push Not at hv_ge
              have hw_gt : u < v + L := by have := (abs_lt.mp habs).2; linarith
              have hw_lt : v + L < L / 2 := by linarith
              have hw_pos : 0 < v + L := by linarith
              have hper : ‖Gfun N v‖ = ‖Gfun N (v + L)‖ := by
                simpa using (Gfun_norm_periodic hN2 v 1).symm
              rw [hper]
              have h1 := Gfun_norm_le_div hN hw_pos.ne' (by rw [abs_of_pos hw_pos]; exact hw_lt.le)
              rw [abs_of_pos hw_pos] at h1
              exact h1.trans (div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith))
          dsimp only [f]
          calc ‖Gfun N u‖ * ‖Gfun N v‖ * Real.exp ((u + v) / 2)
              ≤ (L / (2 * u)) * (L / (2 * u)) * Real.exp ((u + v) / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hGu hGv (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
            _ = (L / (2 * u)) ^ 2 * Real.exp ((u + v) / 2) := by ring
        · rw [indicator_of_notMem hmem]
          exact indicator_nonneg (fun _ _ => by positivity) v
      have hint_rhs : Integrable ((Iic (-u)).indicator (fun v => (L / (2 * u)) ^ 2 * Real.exp ((u + v) / 2))) := by
        rw [integrable_indicator_iff measurableSet_Iic]
        have hrew : (fun v : ℝ => (L / (2 * u)) ^ 2 * Real.exp ((u + v) / 2)) =
            (fun v : ℝ => ((L / (2 * u)) ^ 2 * Real.exp (u / 2)) * Real.exp ((1 / 2) * v)) := by
          ext v; rw [add_div, Real.exp_add, show v / 2 = (1 / 2) * v by ring]; ring
        rw [hrew]
        exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) (-u)).const_mul _
      have hint_v : Integrable (fun v => E.indicator f (u, v)) := by
        refine hint_rhs.mono' ?_ (ae_of_all _ fun v => ?_)
        · have hm : Measurable (fun v : ℝ => E.indicator f (u, v)) :=
            (hf_cont.comp (continuous_const.prodMk continuous_id)).measurable.indicator (measurable_prodMk_left hE_meas)
          exact hm.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => by dsimp only [f]; positivity) _)]
          exact hdom_v v
      have heval : ∫ v : ℝ, (Iic (-u)).indicator (fun v => (L / (2 * u)) ^ 2 * Real.exp ((u + v) / 2)) v =
          L ^ 2 / (2 * u ^ 2) := by
        rw [integral_indicator measurableSet_Iic]
        have hrew : (fun v : ℝ => (L / (2 * u)) ^ 2 * Real.exp ((u + v) / 2)) =
            (fun v : ℝ => ((L / (2 * u)) ^ 2 * Real.exp (u / 2)) * Real.exp ((1 / 2) * v)) := by
          ext v; rw [add_div, Real.exp_add, show v / 2 = (1 / 2) * v by ring]; ring
        rw [hrew, integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) (-u)]
        have hexp0 : Real.exp (u / 2) * Real.exp ((1 / 2) * (-u)) = 1 := by
          rw [← Real.exp_add, show u / 2 + 1 / 2 * -u = 0 by ring, Real.exp_zero]
        calc (L / (2 * u)) ^ 2 * Real.exp (u / 2) * (Real.exp ((1 / 2) * (-u)) / (1 / 2))
            = 2 * (L / (2 * u)) ^ 2 * (Real.exp (u / 2) * Real.exp ((1 / 2) * (-u))) := by ring
          _ = 2 * (L / (2 * u)) ^ 2 := by rw [hexp0, mul_one]
          _ = L ^ 2 / (2 * u ^ 2) := by field_simp [hu_pos.ne']
      exact (integral_mono hint_v hint_rhs hdom_v).trans_eq heval
    have hint_rhs : IntegrableOn (fun u : ℝ => L ^ 2 / (2 * u ^ 2)) (Ioo (1 / 2) (L / 2)) := by
      have hc : ContinuousOn (fun u : ℝ => L ^ 2 / (2 * u ^ 2)) (Icc (1 / 2) (L / 2)) := fun u hu => by
        have hu_pos : 0 < u := by linarith [hu.1]
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have heval_B : ∫ u in (1 / 2 : ℝ)..(L / 2), L ^ 2 / (2 * u ^ 2) ≤ L ^ 2 := by
      have hderiv : ∀ u ∈ uIcc (1 / 2 : ℝ) (L / 2),
          HasDerivAt (fun t : ℝ => -(L ^ 2 / (2 * t))) (L ^ 2 / (2 * u ^ 2)) u := by
        intro u hu
        rw [uIcc_of_le (by linarith)] at hu
        have hu_ne : u ≠ 0 := by linarith [hu.1]
        have hd := (hasDerivAt_inv hu_ne).const_mul (-(L ^ 2 / 2))
        have hfun : (fun t : ℝ => -(L ^ 2 / (2 * t))) = (fun t : ℝ => -(L ^ 2 / 2) * t⁻¹) := by
          ext t; ring
        rw [hfun]
        convert hd using 1
        field_simp [hu_ne]
      have hint_iv : IntervalIntegrable (fun u : ℝ => L ^ 2 / (2 * u ^ 2)) volume (1 / 2) (L / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]; exact hint_rhs
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
      have hpos_t : 0 ≤ L ^ 2 / (2 * (L / 2)) := by positivity
      have hhalf : L ^ 2 / (2 * (1 / 2 : ℝ)) = L ^ 2 := by ring
      linarith
    rw [intervalIntegral.integral_of_le (by linarith : (1 / 2 : ℝ) ≤ L / 2), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    calc ∫ u in Ioo (1 / 2 : ℝ) (L / 2), ∫ v : ℝ, E.indicator f (u, v)
        ≤ ∫ u in Ioo (1 / 2 : ℝ) (L / 2), L ^ 2 / (2 * u ^ 2) :=
          setIntegral_mono_on (hint_row.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl))
            hint_rhs measurableSet_Ioo hpt
      _ = ∫ u in (1 / 2 : ℝ)..(L / 2), L ^ 2 / (2 * u ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith : (1 / 2 : ℝ) ≤ L / 2), setIntegral_congr_set Ioo_ae_eq_Ioc]
      _ ≤ L ^ 2 := heval_B
      _ ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg L]
  linarith

lemma err_D2_sdiff_D1_le {N : ℝ} (hN : Real.exp 20 ≤ N) :
    ∫ p in D2 (L_of N) \ D1, ‖Gfun N p.1‖ * ‖Gfun N p.2‖ * Real.exp ((p.1 + p.2) / 2) ≤ 6 * (L_of N) ^ 2 := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  set L := L_of N
  have hLpos : 0 < L := by linarith
  let f : ℝ × ℝ → ℝ := fun p => ‖Gfun N p.1‖ * ‖Gfun N p.2‖ * Real.exp ((p.1 + p.2) / 2)
  let E1 : Set (ℝ × ℝ) := (D2 L \ D1) ∩ {p : ℝ × ℝ | 0 < p.1}
  let E2 : Set (ℝ × ℝ) := (D2 L \ D1) ∩ {p : ℝ × ℝ | 0 < p.2}
  have hsub : D2 L \ D1 ⊆ E1 ∪ E2 := by
    rintro ⟨u, v⟩ ⟨⟨hsum, habs⟩, hnotD1⟩
    change ¬ (Real.exp u + Real.exp v < 2) at hnotD1
    by_cases hu : 0 < u
    · exact Or.inl ⟨⟨⟨hsum, habs⟩, hnotD1⟩, hu⟩
    · right
      refine ⟨⟨⟨hsum, habs⟩, hnotD1⟩, ?_⟩
      by_contra hv
      have hu' : u ≤ 0 := not_lt.mp hu
      have hv' : v ≤ 0 := not_lt.mp hv
      have heu : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu'
      have hev : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv'
      have hstrict : u < 0 ∨ v < 0 := by by_contra h; push Not at h; linarith
      rcases hstrict with hlt | hlt
      · exact hnotD1 (by linarith [Real.exp_lt_one_iff.mpr hlt])
      · exact hnotD1 (by linarith [Real.exp_lt_one_iff.mpr hlt])
  have hint_D2 : IntegrableOn f (D2 L) := by
    refine ((integrableOn_exp_half_D2 hLpos).const_mul (Real.exp (L / 2) * Real.exp (L / 2))).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((Gfun_continuous N).norm.comp continuous_fst).mul
        ((Gfun_continuous N).norm.comp continuous_snd)).mul
        (Real.continuous_exp.comp ((continuous_fst.add continuous_snd).div_const 2)) |>.aestronglyMeasurable
    · dsimp only [f]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (Gfun_norm_le_exp_half hN p.1) (Gfun_norm_le_exp_half hN p.2) (norm_nonneg _) (Real.exp_pos _).le)
        (Real.exp_pos _).le
  have hint_E1 : IntegrableOn f E1 := hint_D2.mono_set (inter_subset_left.trans sdiff_subset)
  have hint_E2 : IntegrableOn f E2 := hint_D2.mono_set (inter_subset_left.trans sdiff_subset)
  have hsym : ∫ p in E2, f p = ∫ p in E1, f p := by
    have hE1_meas : MeasurableSet E1 :=
      ((measurableSet_D2 L).diff measurableSet_D1).inter (measurableSet_lt measurable_const continuous_fst.measurable)
    have hE2_meas : MeasurableSet E2 :=
      ((measurableSet_D2 L).diff measurableSet_D1).inter (measurableSet_lt measurable_const continuous_snd.measurable)
    rw [← integral_indicator hE2_meas, ← integral_indicator hE1_meas]
    rw [Measure.volume_eq_prod, ← MeasureTheory.integral_prod_swap (E1.indicator f)]
    congr 1; ext ⟨u, v⟩
    simp only [Prod.swap_prod_mk]
    have hiff : (u, v) ∈ E2 ↔ (v, u) ∈ E1 := by
      change ((u + v < 0 ∧ |u - v| < L) ∧ ¬ (Real.exp u + Real.exp v < 2)) ∧ 0 < v ↔
             ((v + u < 0 ∧ |v - u| < L) ∧ ¬ (Real.exp v + Real.exp u < 2)) ∧ 0 < v
      rw [add_comm v u, add_comm (Real.exp v) (Real.exp u), abs_sub_comm v u]
    by_cases h : (u, v) ∈ E2
    · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]
      dsimp only [f]; rw [add_comm u v]; ring
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
  have h1 : ∫ p in D2 L \ D1, f p ≤ ∫ p in E1 ∪ E2, f p :=
    setIntegral_mono_set (hint_E1.union hint_E2) (ae_of_all _ fun p => by dsimp only [f]; positivity) (ae_of_all _ hsub)
  have h2 : ∫ p in E1 ∪ E2, f p ≤ (∫ p in E1, f p) + (∫ p in E2, f p) := by
    have hE1m : MeasurableSet E1 :=
      ((measurableSet_D2 L).diff measurableSet_D1).inter (measurableSet_lt measurable_const continuous_fst.measurable)
    have hE2m : MeasurableSet E2 :=
      ((measurableSet_D2 L).diff measurableSet_D1).inter (measurableSet_lt measurable_const continuous_snd.measurable)
    rw [show E1 ∪ E2 = E1 ∪ (E2 \ E1) from union_sdiff_self.symm,
      setIntegral_union disjoint_sdiff_self_right (hE2m.diff hE1m) hint_E1 (hint_E2.mono_set sdiff_subset)]
    have hle : ∫ p in E2 \ E1, f p ≤ ∫ p in E2, f p :=
      setIntegral_mono_set hint_E2 (ae_of_all _ fun p => by dsimp only [f]; positivity) (ae_of_all _ sdiff_subset)
    linarith
  have hhalf := err_D2_sdiff_D1_half_le hN
  linarith

/-! ### Part 5: Riemann sum comparison J0 vs integral -/

lemma J0_vs_riemann_le {N : ℝ} (hN : Real.exp 20 ≤ N) :
    |L_of N * (∑ k ∈ S_of N, (ρ_of N (γ_of N k)) ^ 2 * (4 * γ_of N k / (1 + 4 * (γ_of N k) ^ 2))) -
      L_of N * (∑ k ∈ S_of N, (ρ_of N (γ_of N k)) ^ 2 / γ_of N k)| ≤ (L_of N) ^ 2 := by
  obtain ⟨hL19, _, _, ⟨i0, i1, hi01, hSIcc⟩, hrho⟩ := S_eq_Icc_and_bounds hN
  set L := L_of N
  have hLpos : 0 < L := by linarith
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hLpos]
  have hterm : ∀ k ∈ S_of N,
      |(ρ_of N (γ_of N k)) ^ 2 * (4 * γ_of N k / (1 + 4 * (γ_of N k) ^ 2)) - (ρ_of N (γ_of N k)) ^ 2 / γ_of N k| ≤
      1 / (4 * (γ_of N k) ^ 3) := by
    intro k hk
    have hk10 : 10 ≤ γ_of N k := (Finset.mem_filter.mp hk).2.1
    have hgk_pos : 0 < γ_of N k := by linarith
    have hid : (ρ_of N (γ_of N k)) ^ 2 * (4 * γ_of N k / (1 + 4 * (γ_of N k) ^ 2)) - (ρ_of N (γ_of N k)) ^ 2 / γ_of N k =
        -((ρ_of N (γ_of N k)) ^ 2 / (γ_of N k * (1 + 4 * (γ_of N k) ^ 2))) := by
      field_simp [hgk_pos.ne', (show 1 + 4 * (γ_of N k) ^ 2 ≠ 0 by positivity)]; ring
    rw [hid, abs_neg, abs_of_nonneg (by positivity)]
    have hr_sq : (ρ_of N (γ_of N k)) ^ 2 ≤ 1 := by nlinarith [(hrho k hk).1, (hrho k hk).2]
    calc (ρ_of N (γ_of N k)) ^ 2 / (γ_of N k * (1 + 4 * (γ_of N k) ^ 2))
        ≤ 1 / (γ_of N k * (1 + 4 * (γ_of N k) ^ 2)) := div_le_div_of_nonneg_right hr_sq (by positivity)
      _ ≤ 1 / (4 * (γ_of N k) ^ 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hsum_le : ∑ k ∈ S_of N, 1 / (4 * (γ_of N k) ^ 3) ≤ L := by
    let Δ : ℝ := 2 * Real.pi / L
    have hΔ_pos : 0 < Δ := by positivity
    have hΔ_lt : Δ < 1 := by dsimp only [Δ]; rw [div_lt_one hLpos]; linarith [Real.pi_lt_four]
    have hγ_mono : ∀ a b : ℕ, a ≤ b → γ_of N a ≤ γ_of N b := fun a b hab => by
      have hcast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      unfold γ_of
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLpos.le
    have hstep : ∀ k ∈ S_of N, Δ / (4 * (γ_of N k) ^ 3) ≤ ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / (4 * u ^ 3) := by
      intro k hk
      have hk10 : 10 ≤ γ_of N k := (Finset.mem_filter.mp hk).2.1
      have hint : IntervalIntegrable (fun u : ℝ => 1 / (4 * u ^ 3)) volume (γ_of N k - Δ) (γ_of N k) := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (by linarith)]
        intro u hu
        have hu_pos : 0 < u := by linarith [hu.1]
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
      calc Δ / (4 * (γ_of N k) ^ 3) = ∫ _u in (γ_of N k - Δ)..(γ_of N k), 1 / (4 * (γ_of N k) ^ 3) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / (4 * u ^ 3) := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint fun u hu => ?_
            have hu_pos : 0 < u := by linarith [hu.1]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu.2 3) (by norm_num))
    have hi0_mem : i0 ∈ S_of N := by rw [hSIcc]; exact Finset.mem_Icc.mpr ⟨le_rfl, hi01⟩
    have hi0_10 : 10 ≤ γ_of N i0 := (Finset.mem_filter.mp hi0_mem).2.1
    have htele : ∑ k ∈ Finset.Icc i0 i1, ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / (4 * u ^ 3) =
        ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), 1 / (4 * u ^ 3) := by
      suffices ∀ m : ℕ, i0 ≤ m →
          ∑ k ∈ Finset.Icc i0 m, ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / (4 * u ^ 3) =
          ∫ u in (γ_of N i0 - Δ)..(γ_of N m), 1 / (4 * u ^ 3) from this i1 hi01
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          have hIcc : Finset.Icc i0 (m + 1) = insert (m + 1) (Finset.Icc i0 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hgm_eq : γ_of N (m + 1) - Δ = γ_of N m := by
            dsimp only [Δ, L]; unfold γ_of; push_cast; field_simp [hLpos.ne']; ring
          have hgi0_m : γ_of N i0 ≤ γ_of N m := hγ_mono i0 m hm
          have hint1 : IntervalIntegrable (fun u : ℝ => 1 / (4 * u ^ 3)) volume (γ_of N i0 - Δ) (γ_of N m) := by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le (by linarith)]
            intro u hu
            have hu_pos : 0 < u := by linarith [hu.1]
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
          have hint2 : IntervalIntegrable (fun u : ℝ => 1 / (4 * u ^ 3)) volume (γ_of N m) (γ_of N (m + 1)) := by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le (by linarith [hgm_eq])]
            intro u hu
            have hu_pos : 0 < u := by linarith [hu.1]
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hgm_eq, add_comm,
            intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hgi_le : γ_of N i0 - Δ ≤ γ_of N i1 := by linarith [hγ_mono i0 i1 hi01]
    have hint_eval : ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), 1 / (4 * u ^ 3) ≤ 1 := by
      have hder : ∀ u ∈ uIcc (γ_of N i0 - Δ) (γ_of N i1),
          HasDerivAt (fun t : ℝ => -(1 / (8 * t ^ 2))) (1 / (4 * u ^ 3)) u := by
        intro u hu
        rw [uIcc_of_le hgi_le] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        have hd := (((hasDerivAt_id' u).mul (hasDerivAt_id' u)).inv (mul_ne_zero hu_pos.ne' hu_pos.ne')).const_mul (-(1 / 8 : ℝ))
        have hfun : (fun t : ℝ => -(1 / (8 * t ^ 2))) = (fun t : ℝ => -(1 / 8 : ℝ) * (t * t)⁻¹) := by
          ext t; ring
        rw [hfun]
        convert hd using 1
        simp only [Pi.mul_apply]
        field_simp [hu_pos.ne']; ring
      have hint_iv : IntervalIntegrable (fun u : ℝ => 1 / (4 * u ^ 3)) volume (γ_of N i0 - Δ) (γ_of N i1) := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hgi_le]
        intro u hu
        have hu_pos : 0 < u := by linarith [hu.1]
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_iv]
      have h1 : 0 ≤ 1 / (8 * (γ_of N i1) ^ 2) := by positivity
      have h2 : 1 / (8 * (γ_of N i0 - Δ) ^ 2) ≤ 1 := by
        rw [div_le_one (by nlinarith)]; nlinarith
      linarith
    have hΔ_sum : Δ * ∑ k ∈ S_of N, 1 / (4 * (γ_of N k) ^ 3) ≤ 1 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ S_of N, Δ * (1 / (4 * (γ_of N k) ^ 3))
          = ∑ k ∈ S_of N, Δ / (4 * (γ_of N k) ^ 3) := Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ S_of N, ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / (4 * u ^ 3) := Finset.sum_le_sum hstep
        _ = ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), 1 / (4 * u ^ 3) := by rw [hSIcc, htele]
        _ ≤ 1 := hint_eval
    have h1 : ∑ k ∈ S_of N, 1 / (4 * (γ_of N k) ^ 3) ≤ 1 / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
    have h2 : 1 / Δ ≤ L := by
      dsimp only [Δ]; rw [one_div_div]
      exact div_le_self hLpos.le (by linarith [Real.pi_gt_three])
    linarith
  have hnorm : |∑ k ∈ S_of N, ((ρ_of N (γ_of N k)) ^ 2 * (4 * γ_of N k / (1 + 4 * (γ_of N k) ^ 2)) -
      (ρ_of N (γ_of N k)) ^ 2 / γ_of N k)| ≤ L :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans hsum_le)
  nlinarith

private lemma intervalIntegrable_const_div_sq {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => c / u ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact continuousOn_const.div (continuousOn_pow 2) (fun u hu => pow_ne_zero 2 (by linarith [hu.1]))

private lemma riemann_h_props {N : ℝ} (hN : Real.exp 20 ≤ N) :
    ContinuousOn (fun u => (ρ_of N u) ^ 2 / u) (Icc (9 : ℝ) (b_of N)) ∧
    (∀ u ∈ Icc (9 : ℝ) (b_of N),
      HasDerivAt (fun t => (ρ_of N t) ^ 2 / t) ((2 * ρ_of N u / L_of N - (ρ_of N u) ^ 2) / u ^ 2) u) ∧
    (∀ u ∈ Icc (9 : ℝ) (b_of N), 0 ≤ ρ_of N u ∧ ρ_of N u ≤ 1 / 2) ∧
    (∀ u ∈ Icc (9 : ℝ) (b_of N), |2 * ρ_of N u / L_of N - (ρ_of N u) ^ 2| / u ^ 2 ≤ 1 / u ^ 2) := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  set L := L_of N
  set b := b_of N
  have hLpos : 0 < L := by linarith
  have hcont : ContinuousOn (fun u => (ρ_of N u) ^ 2 / u) (Icc (9 : ℝ) b) := fun u hu => by
    have hu_pos : 0 < u := by linarith [hu.1]
    have h1 : ContinuousAt (fun t => Real.log (t / (2 * Real.pi)) / L) u :=
      ((continuousAt_id.div_const (2 * Real.pi)).log (by simp only [id_eq]; positivity)).div_const L
    exact ((h1.pow 2).div continuousAt_id hu_pos.ne').continuousWithinAt
  have hderiv : ∀ u ∈ Icc (9 : ℝ) b,
      HasDerivAt (fun t => (ρ_of N t) ^ 2 / t) ((2 * ρ_of N u / L - (ρ_of N u) ^ 2) / u ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hd_rho : HasDerivAt (ρ_of N) (1 / (L * u)) u := by
      unfold ρ_of
      have hd1 := ((hasDerivAt_id' u).div_const (2 * Real.pi)).log (by positivity)
      convert hd1.div_const L using 1
      field_simp [hu_pos.ne', Real.pi_pos.ne', hLpos.ne']
    have hd_sq : HasDerivAt (fun t => (ρ_of N t) ^ 2) (2 * ρ_of N u * (1 / (L * u))) u := by
      have hsq_eq : (fun t => (ρ_of N t) ^ 2) = fun t => ρ_of N t * ρ_of N t := by ext t; ring
      rw [hsq_eq]
      convert hd_rho.mul hd_rho using 1
      ring
    convert hd_sq.div (hasDerivAt_id' u) hu_pos.ne' using 1
    field_simp [hu_pos.ne', hLpos.ne']
  have hrho_bd : ∀ u ∈ Icc (9 : ℝ) b, 0 ≤ ρ_of N u ∧ ρ_of N u ≤ 1 / 2 := by
    intro u hu
    have h1 : 1 ≤ u / (2 * Real.pi) := by rw [one_le_div (by positivity)]; linarith [hu.1, Real.pi_lt_four]
    have hNpos : 0 < N := (Real.exp_pos 20).trans_le hN
    have hexpL : Real.exp L = N / 2 := Real.exp_log (by positivity)
    have hb_le : b ≤ Real.exp (L / 2) := by
      dsimp only [b]; unfold b_of
      rw [div_le_iff₀ hLpos, ← hexpL, Real.sqrt_eq_rpow, ← Real.exp_mul]
      rw [show L * (1 / 2) = L / 2 by ring]
      nlinarith [Real.exp_pos (L / 2)]
    have h2 : u / (2 * Real.pi) ≤ Real.exp (L / 2) := by
      have : u / (2 * Real.pi) ≤ u := div_le_self (by linarith [hu.1]) (by linarith [Real.pi_gt_three])
      linarith [hu.2]
    unfold ρ_of
    refine ⟨div_nonneg (Real.log_nonneg h1) hLpos.le, ?_⟩
    rw [div_le_iff₀ hLpos]
    calc Real.log (u / (2 * Real.pi)) ≤ Real.log (Real.exp (L / 2)) := Real.log_le_log (by linarith) h2
      _ = 1 / 2 * L := by rw [Real.log_exp]; ring
  have hderiv_bd : ∀ u ∈ Icc (9 : ℝ) b, |2 * ρ_of N u / L - (ρ_of N u) ^ 2| / u ^ 2 ≤ 1 / u ^ 2 := by
    intro u hu
    have hr := hrho_bd u hu
    have hr1 : 0 ≤ ρ_of N u := hr.1
    have hr2 : ρ_of N u ≤ 1 / 2 := hr.2
    have hnum : |2 * ρ_of N u / L - (ρ_of N u) ^ 2| ≤ 1 := by
      rw [abs_le]
      have h1 : 0 ≤ 2 * ρ_of N u / L := by positivity
      have h2 : 2 * ρ_of N u / L ≤ 1 / 19 := by
        calc 2 * ρ_of N u / L ≤ 2 * (1 / 2) / 19 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hL19
          _ = 1 / 19 := by ring
      have h3 : 0 ≤ (ρ_of N u) ^ 2 := sq_nonneg _
      have h4 : (ρ_of N u) ^ 2 ≤ 1 / 4 := by nlinarith
      constructor <;> linarith
    exact div_le_div_of_nonneg_right hnum (sq_nonneg u)
  exact ⟨hcont, hderiv, hrho_bd, hderiv_bd⟩

private lemma riemann_step_err_le {N : ℝ} (hN : Real.exp 20 ≤ N) {i0 i1 : ℕ}
    (hi01 : i0 ≤ i1) (hSIcc : S_of N = Finset.Icc i0 i1) :
    |(∑ k ∈ S_of N, (2 * Real.pi / L_of N) * ((ρ_of N (γ_of N k)) ^ 2 / γ_of N k)) -
      ∫ u in (γ_of N i0 - 2 * Real.pi / L_of N)..(γ_of N i1), (ρ_of N u) ^ 2 / u| ≤
      2 * Real.pi / L_of N := by
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  obtain ⟨hcont, hderiv, _, hderiv_bd⟩ := riemann_h_props hN
  set L := L_of N
  set b := b_of N
  set Δ : ℝ := 2 * Real.pi / L
  let h : ℝ → ℝ := fun u => (ρ_of N u) ^ 2 / u
  have hLpos : 0 < L := by linarith
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_lt : Δ < 1 := by dsimp only [Δ]; rw [div_lt_one hLpos]; linarith [Real.pi_lt_four]
  have hγ_mono : ∀ a c : ℕ, a ≤ c → γ_of N a ≤ γ_of N c := fun a c hac => by
    have hcast : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
    unfold γ_of
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLpos.le
  have hi0_mem : i0 ∈ S_of N := by rw [hSIcc]; exact Finset.mem_Icc.mpr ⟨le_rfl, hi01⟩
  have hi1_mem : i1 ∈ S_of N := by rw [hSIcc]; exact Finset.mem_Icc.mpr ⟨hi01, le_rfl⟩
  have hi0_10 : 10 ≤ γ_of N i0 := (Finset.mem_filter.mp hi0_mem).2.1
  have hi1_b : γ_of N i1 ≤ b := (Finset.mem_filter.mp hi1_mem).2.2
  have hgi0_le_i1 : γ_of N i0 ≤ γ_of N i1 := hγ_mono i0 i1 hi01
  have htele : ∑ k ∈ Finset.Icc i0 i1, ∫ u in (γ_of N k - Δ)..(γ_of N k), h u =
      ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), h u := by
    have hi1_le_b : ∀ m : ℕ, m ≤ i1 → γ_of N m ≤ b := fun m hm => (hγ_mono m i1 hm).trans hi1_b
    suffices ∀ m : ℕ, i0 ≤ m → m ≤ i1 →
        ∑ k ∈ Finset.Icc i0 m, ∫ u in (γ_of N k - Δ)..(γ_of N k), h u =
        ∫ u in (γ_of N i0 - Δ)..(γ_of N m), h u from this i1 hi01 le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; simp
    | succ m hm ih =>
        intro hm1
        have hIcc : Finset.Icc i0 (m + 1) = insert (m + 1) (Finset.Icc i0 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hgm_eq : γ_of N (m + 1) - Δ = γ_of N m := by
          dsimp only [Δ, L]; unfold γ_of; push_cast; field_simp [hLpos.ne']; ring
        have hgi0_le_m : γ_of N i0 ≤ γ_of N m := hγ_mono i0 m hm
        have hint1 : IntervalIntegrable h volume (γ_of N i0 - Δ) (γ_of N m) :=
          (hcont.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) (hi1_le_b m (by omega)))).intervalIntegrable
        have hint2 : IntervalIntegrable h volume (γ_of N m) (γ_of N (m + 1)) :=
          (hcont.mono (by rw [uIcc_of_le (by linarith [hgm_eq])]; exact Icc_subset_Icc (by linarith) (hi1_le_b (m + 1) hm1))).intervalIntegrable
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega), hgm_eq, add_comm,
          intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hstep_err : ∀ k ∈ S_of N, |Δ * h (γ_of N k) - ∫ u in (γ_of N k - Δ)..(γ_of N k), h u| ≤
      Δ * ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / u ^ 2 := by
    intro k hk
    have hk10 : 10 ≤ γ_of N k := (Finset.mem_filter.mp hk).2.1
    have hkb : γ_of N k ≤ b := (Finset.mem_filter.mp hk).2.2
    have hsub_cc : Icc (γ_of N k - Δ) (γ_of N k) ⊆ Icc (9 : ℝ) b := Icc_subset_Icc (by linarith) hkb
    have hint_h : IntervalIntegrable h volume (γ_of N k - Δ) (γ_of N k) :=
      (hcont.mono (by rw [uIcc_of_le (by linarith)]; exact hsub_cc)).intervalIntegrable
    have hconst_eq : Δ * h (γ_of N k) = ∫ _u in (γ_of N k - Δ)..(γ_of N k), h (γ_of N k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst_eq, ← intervalIntegral.integral_sub intervalIntegrable_const hint_h]
    have hpt : ∀ u ∈ Icc (γ_of N k - Δ) (γ_of N k), |h (γ_of N k) - h u| ≤ Δ / u ^ 2 := by
      intro u hu
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := h) (s := Icc u (γ_of N k)) (C := 1 / u ^ 2)
        (fun t ht => (hderiv t (hsub_cc ⟨hu.1.trans ht.1, ht.2⟩)).hasDerivWithinAt)
        (fun t ht => by
          have ht_pos : 0 < t := by linarith [hu.1, ht.1, hk10, hΔ_lt]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
          have h1 := hderiv_bd t (hsub_cc ⟨hu.1.trans ht.1, ht.2⟩)
          have h2 : 1 / t ^ 2 ≤ 1 / u ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith [hu.1, hk10, hΔ_lt]))
              (pow_le_pow_left₀ (by linarith [hu.1, hk10, hΔ_lt]) ht.1 2)
          exact h1.trans h2)
        (convex_Icc u (γ_of N k)) (left_mem_Icc.mpr hu.2) (right_mem_Icc.mpr hu.2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hlip
      calc |h (γ_of N k) - h u| ≤ (1 / u ^ 2) * (γ_of N k - u) := hlip
        _ ≤ (1 / u ^ 2) * Δ := mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity)
        _ = Δ / u ^ 2 := by ring
    have hint_inv2 : IntervalIntegrable (fun u : ℝ => Δ / u ^ 2) volume (γ_of N k - Δ) (γ_of N k) :=
      intervalIntegrable_const_div_sq (by linarith) (by linarith)
    calc |∫ u in (γ_of N k - Δ)..(γ_of N k), (h (γ_of N k) - h u)|
        ≤ ∫ u in (γ_of N k - Δ)..(γ_of N k), |h (γ_of N k) - h u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ u in (γ_of N k - Δ)..(γ_of N k), Δ / u ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const.sub hint_h).abs hint_inv2 hpt
      _ = Δ * ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / u ^ 2 := by
          have hrew : (fun u : ℝ => Δ / u ^ 2) = (fun u : ℝ => Δ * (1 / u ^ 2)) := by ext u; ring
          rw [hrew]; exact intervalIntegral.integral_const_mul _ _
  have htele_inv2 : ∑ k ∈ Finset.Icc i0 i1, ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / u ^ 2 =
      ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), 1 / u ^ 2 := by
    suffices ∀ m : ℕ, i0 ≤ m →
        ∑ k ∈ Finset.Icc i0 m, ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / u ^ 2 =
        ∫ u in (γ_of N i0 - Δ)..(γ_of N m), 1 / u ^ 2 from this i1 hi01
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        have hIcc : Finset.Icc i0 (m + 1) = insert (m + 1) (Finset.Icc i0 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hgm_eq : γ_of N (m + 1) - Δ = γ_of N m := by
          dsimp only [Δ, L]; unfold γ_of; push_cast; field_simp [hLpos.ne']; ring
        have hgi0_le_m : γ_of N i0 ≤ γ_of N m := hγ_mono i0 m hm
        have hint1 : IntervalIntegrable (fun u : ℝ => 1 / u ^ 2) volume (γ_of N i0 - Δ) (γ_of N m) :=
          intervalIntegrable_const_div_sq (by linarith) (by linarith)
        have hint2 : IntervalIntegrable (fun u : ℝ => 1 / u ^ 2) volume (γ_of N m) (γ_of N (m + 1)) :=
          intervalIntegrable_const_div_sq (by linarith) (by linarith [hgm_eq])
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hgm_eq, add_comm,
          intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hinv2_bd : ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), 1 / u ^ 2 ≤ 1 := by
    have hder : ∀ u ∈ uIcc (γ_of N i0 - Δ) (γ_of N i1), HasDerivAt (fun t : ℝ => -(1 / t)) (1 / u ^ 2) u := by
      intro u hu; rw [uIcc_of_le (by linarith)] at hu
      have hu_ne : u ≠ 0 := by linarith [hu.1]
      have hfun : (fun t : ℝ => -(1 / t)) = (fun t : ℝ => -t⁻¹) := by ext t; ring
      rw [hfun]
      convert (hasDerivAt_inv hu_ne).neg using 1
      field_simp [hu_ne]
    have hint_iv : IntervalIntegrable (fun u : ℝ => 1 / u ^ 2) volume (γ_of N i0 - Δ) (γ_of N i1) :=
      intervalIntegrable_const_div_sq (by linarith) (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_iv]
    have hgi1_pos : 0 < γ_of N i1 := by linarith
    have h1 : 0 ≤ 1 / γ_of N i1 := by positivity
    have h2 : 1 / (γ_of N i0 - Δ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  change |(∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), h u| ≤ Δ
  rw [← htele, ← hSIcc, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ S_of N, (Δ * h (γ_of N k) - ∫ u in (γ_of N k - Δ)..(γ_of N k), h u)|
      ≤ ∑ k ∈ S_of N, |Δ * h (γ_of N k) - ∫ u in (γ_of N k - Δ)..(γ_of N k), h u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S_of N, Δ * ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / u ^ 2 := Finset.sum_le_sum hstep_err
    _ = Δ * ∑ k ∈ Finset.Icc i0 i1, ∫ u in (γ_of N k - Δ)..(γ_of N k), 1 / u ^ 2 := by rw [← Finset.mul_sum, hSIcc]
    _ = Δ * ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), 1 / u ^ 2 := by rw [htele_inv2]
    _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left hinv2_bd hΔ_pos.le
    _ = Δ := mul_one Δ

lemma riemann_vs_integral_le {N : ℝ} (hN : Real.exp 20 ≤ N) :
    |L_of N * (∑ k ∈ S_of N, (ρ_of N (γ_of N k)) ^ 2 / γ_of N k) -
      ((L_of N) ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) (b_of N), (ρ_of N u) ^ 2 / u)| ≤ 5 * (L_of N) ^ 2 := by
  obtain ⟨hL19, hb12, _, ⟨i0, i1, hi01, hSIcc⟩, _⟩ := S_eq_Icc_and_bounds hN
  obtain ⟨hcont, _, hrho_bd, _⟩ := riemann_h_props hN
  set L := L_of N
  set b := b_of N
  set Δ : ℝ := 2 * Real.pi / L
  let h : ℝ → ℝ := fun u => (ρ_of N u) ^ 2 / u
  have hLpos : 0 < L := by linarith
  have hb10 : 10 ≤ b := by linarith
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_lt : Δ < 1 := by dsimp only [Δ]; rw [div_lt_one hLpos]; linarith [Real.pi_lt_four]
  have hγ_mono : ∀ a c : ℕ, a ≤ c → γ_of N a ≤ γ_of N c := fun a c hac => by
    have hcast : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
    unfold γ_of
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLpos.le
  have hfactor : L * (∑ k ∈ S_of N, h (γ_of N k)) - (L ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) b, h u) =
      (L ^ 2 / (2 * Real.pi)) * ((∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (10 : ℝ)..b, h u) := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hb10, ← Finset.mul_sum]
    dsimp only [Δ]
    field_simp [Real.pi_pos.ne', hLpos.ne']
  rw [show L * (∑ k ∈ S_of N, (ρ_of N (γ_of N k)) ^ 2 / γ_of N k) -
      (L ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) b, (ρ_of N u) ^ 2 / u) =
      (L ^ 2 / (2 * Real.pi)) * ((∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (10 : ℝ)..b, h u) from hfactor,
    abs_mul, abs_of_pos (by positivity : 0 < L ^ 2 / (2 * Real.pi))]
  have hi0_mem : i0 ∈ S_of N := by rw [hSIcc]; exact Finset.mem_Icc.mpr ⟨le_rfl, hi01⟩
  have hi1_mem : i1 ∈ S_of N := by rw [hSIcc]; exact Finset.mem_Icc.mpr ⟨hi01, le_rfl⟩
  have hi0_10 : 10 ≤ γ_of N i0 := (Finset.mem_filter.mp hi0_mem).2.1
  have hi1_b : γ_of N i1 ≤ b := (Finset.mem_filter.mp hi1_mem).2.2
  have hgi0_le_i1 : γ_of N i0 ≤ γ_of N i1 := hγ_mono i0 i1 hi01
  have hgi0_lt : γ_of N i0 - Δ < 10 := by
    by_cases hi0z : i0 = 0
    · subst hi0z; dsimp only [Δ, L]; unfold γ_of; simp only [Nat.cast_zero, zero_add]
      have h1 : 2 * Real.pi * (1 / 8) / L_of N - 2 * Real.pi / L_of N < 0 := by
        have : 0 < 2 * Real.pi / L_of N := by positivity
        linarith [show 2 * Real.pi * (1 / 8) / L_of N = (1 / 8) * (2 * Real.pi / L_of N) by ring]
      linarith
    · have hprev_not : i0 - 1 ∉ S_of N := fun h => by
        rw [hSIcc] at h; have := Finset.mem_Icc.mp h; omega
      have hgm_eq : γ_of N (i0 - 1) = γ_of N i0 - Δ := by
        dsimp only [Δ, L]; unfold γ_of
        have : ((i0 - 1 : ℕ) : ℝ) = (i0 : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [this]; field_simp [hLpos.ne']; ring
      have hle_b : γ_of N (i0 - 1) ≤ b := by linarith
      have hlt_range : i0 - 1 < ⌊b * L / (2 * Real.pi)⌋₊ + 2 :=
        lt_of_le_of_lt (Nat.sub_le i0 1) (Finset.mem_range.mp (Finset.mem_filter.mp hi0_mem).1)
      by_contra hge
      push Not at hge
      exact hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_range, by linarith, hle_b⟩)
  have hgi1_gt : b - Δ < γ_of N i1 := by
    have hnext_not : i1 + 1 ∉ S_of N := fun h => by
      rw [hSIcc] at h; have := Finset.mem_Icc.mp h; omega
    have hgp_eq : γ_of N (i1 + 1) = γ_of N i1 + Δ := by
      dsimp only [Δ, L]; unfold γ_of; push_cast; field_simp [hLpos.ne']; ring
    have hge10 : 10 ≤ γ_of N (i1 + 1) := by linarith
    by_contra hle
    push Not at hle
    have hlt_b : γ_of N (i1 + 1) ≤ b := by linarith
    have hlt_range : i1 + 1 < ⌊b * L / (2 * Real.pi)⌋₊ + 2 := by
      have h1 : ((i1 + 1 : ℕ) : ℝ) + 1 / 8 ≤ b * L / (2 * Real.pi) := by
        unfold γ_of at hlt_b
        have := (div_le_iff₀ hLpos).mp hlt_b
        exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by linarith)
      have h2 : b * L / (2 * Real.pi) < (⌊b * L / (2 * Real.pi)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((i1 + 1 : ℕ) : ℝ) < ((⌊b * L / (2 * Real.pi)⌋₊ + 2 : ℕ) : ℝ) := by
        push_cast at h1 ⊢; linarith
      exact_mod_cast h3
    exact hnext_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_range, hge10, hlt_b⟩)
  have herr_sum : |(∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), h u| ≤ Δ :=
    riemann_step_err_le hN hi01 hSIcc
  have hbd_diff : (∫ u in (γ_of N i0 - Δ)..(γ_of N i1), h u) - (∫ u in (10 : ℝ)..b, h u) =
      (∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u) - (∫ u in (γ_of N i1)..b, h u) := by
    have hi1 : IntervalIntegrable h volume (γ_of N i0 - Δ) 10 :=
      (hcont.mono (by rw [uIcc_of_le hgi0_lt.le]; exact Icc_subset_Icc (by linarith) hb10)).intervalIntegrable
    have hi2 : IntervalIntegrable h volume 10 (γ_of N i1) :=
      (hcont.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by norm_num) hi1_b)).intervalIntegrable
    have hi3 : IntervalIntegrable h volume (γ_of N i1) b :=
      (hcont.mono (by rw [uIcc_of_le hi1_b]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
    have hA := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hB := intervalIntegral.integral_add_adjacent_intervals hi2 hi3
    linarith
  have hh_le_one : ∀ u ∈ Icc (9 : ℝ) b, 0 ≤ h u ∧ h u ≤ 1 := by
    intro u hu
    have hr := hrho_bd u hu
    have hr1 : 0 ≤ ρ_of N u := hr.1
    have hr2 : ρ_of N u ≤ 1 / 2 := hr.2
    have hu_pos : 0 < u := by linarith [hu.1]
    refine ⟨by dsimp only [h]; positivity, ?_⟩
    dsimp only [h]
    rw [div_le_one hu_pos]
    nlinarith [hu.1]
  have hbd1 : |∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u| ≤ Δ := by
    have hi : IntervalIntegrable h volume (γ_of N i0 - Δ) 10 :=
      (hcont.mono (by rw [uIcc_of_le hgi0_lt.le]; exact Icc_subset_Icc (by linarith) hb10)).intervalIntegrable
    have hnn : 0 ≤ ∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u :=
      intervalIntegral.integral_nonneg hgi0_lt.le fun u hu => (hh_le_one u ⟨by linarith [hu.1], hu.2.trans hb10⟩).1
    rw [abs_of_nonneg hnn]
    calc ∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u
        ≤ ∫ _u in (γ_of N i0 - Δ)..(10 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on hgi0_lt.le hi intervalIntegrable_const
            fun u hu => (hh_le_one u ⟨by linarith [hu.1], hu.2.trans hb10⟩).2
      _ = 10 - (γ_of N i0 - Δ) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      _ ≤ Δ := by linarith
  have hbd2 : |∫ u in (γ_of N i1)..b, h u| ≤ Δ := by
    have hi : IntervalIntegrable h volume (γ_of N i1) b :=
      (hcont.mono (by rw [uIcc_of_le hi1_b]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
    have hnn : 0 ≤ ∫ u in (γ_of N i1)..b, h u :=
      intervalIntegral.integral_nonneg hi1_b fun u hu => (hh_le_one u ⟨by linarith [hu.1], hu.2⟩).1
    rw [abs_of_nonneg hnn]
    calc ∫ u in (γ_of N i1)..b, h u
        ≤ ∫ _u in (γ_of N i1)..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hi1_b hi intervalIntegrable_const
            fun u hu => (hh_le_one u ⟨by linarith [hu.1], hu.2⟩).2
      _ = b - γ_of N i1 := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      _ ≤ Δ := by linarith
  have htot : |(∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (10 : ℝ)..b, h u| ≤ 3 * Δ := by
    have hsplit : (∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (10 : ℝ)..b, h u =
        ((∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), h u) +
        ((∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u) - ∫ u in (γ_of N i1)..b, h u) := by linarith
    rw [hsplit]
    calc |((∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), h u) +
            ((∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u) - ∫ u in (γ_of N i1)..b, h u)|
        ≤ |(∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (γ_of N i0 - Δ)..(γ_of N i1), h u| +
          |(∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u) - ∫ u in (γ_of N i1)..b, h u| := abs_add_le _ _
      _ ≤ Δ + (|∫ u in (γ_of N i0 - Δ)..(10 : ℝ), h u| + |∫ u in (γ_of N i1)..b, h u|) :=
          by exact add_le_add herr_sum (abs_sub _ _)
      _ ≤ 3 * Δ := by linarith
  calc (L ^ 2 / (2 * Real.pi)) * |(∑ k ∈ S_of N, Δ * h (γ_of N k)) - ∫ u in (10 : ℝ)..b, h u|
      ≤ (L ^ 2 / (2 * Real.pi)) * (3 * Δ) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = 3 * L := by dsimp only [Δ]; field_simp [Real.pi_pos.ne', hLpos.ne']
    _ ≤ 5 * L ^ 2 := by nlinarith

end K072Proof
