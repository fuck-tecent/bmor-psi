import Conjectures.Tfc.Remark11ExplicitStationary
import Conjectures.Tfc.V2H1
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Arithmetic

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TfcRemark11NewtonAux

/-
The three radial integral lemmas below are adapted from the Apache 2.0
Remark11ExplicitStationary proof by nero-oss, commit 24076caa9.
The last lemma also exposes the value of the radial moment integral.
-/
private lemma lintegral_gamma_scaled {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * u) * t ^ (γ - 1)) =
      ENNReal.ofReal (Real.Gamma γ * u ^ (-γ)) := by
  have hint_g : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hγ
  have hgam : Real.Gamma γ = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (γ - 1) :=
    Real.Gamma_eq_integral hγ
  have hcomp : ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * (u * t) ^ (γ - 1) =
      u⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (γ - 1) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (0 : ℝ) hu
    simpa [mul_zero] using h1
  have hfun : EqOn (fun t : ℝ => Real.exp (-t * u) * t ^ (γ - 1))
      (fun t : ℝ => u ^ (1 - γ) * (Real.exp (-(u * t)) * (u * t) ^ (γ - 1))) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    rw [Real.mul_rpow hu.le ht0.le]
    have hmul : -t * u = -(u * t) := by ring
    rw [hmul]
    have hpow : u ^ (1 - γ) * u ^ (γ - 1) = 1 := by
      rw [← Real.rpow_add hu]
      simp
    calc
      Real.exp (-(u * t)) * t ^ (γ - 1)
          = (u ^ (1 - γ) * u ^ (γ - 1)) * (Real.exp (-(u * t)) * t ^ (γ - 1)) := by
            rw [hpow, one_mul]
      _ = u ^ (1 - γ) * (Real.exp (-(u * t)) * (u ^ (γ - 1) * t ^ (γ - 1))) := by ring
  have hscale : ∫ t in Ioi (0 : ℝ), Real.exp (-t * u) * t ^ (γ - 1) =
      Real.Gamma γ * u ^ (-γ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, hcomp, ← hgam]
    have hu1 : u ^ (1 - γ) * u⁻¹ = u ^ (-γ) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]
      congr 1
      ring
    calc
      u ^ (1 - γ) * (u⁻¹ * Real.Gamma γ) = (u ^ (1 - γ) * u⁻¹) * Real.Gamma γ := by ring
      _ = Real.Gamma γ * u ^ (-γ) := by rw [hu1, mul_comm]
  have hint_t : IntegrableOn (fun t : ℝ => Real.exp (-t * u) * t ^ (γ - 1)) (Ioi 0) volume := by
    have hind : Integrable (fun t : ℝ => (Ioi (0 : ℝ)).indicator
        (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (u * t)) volume :=
      (hint_g.integrable_indicator measurableSet_Ioi).comp_mul_left' hu.ne'
    have hind_eq : (fun t : ℝ => (Ioi (0 : ℝ)).indicator
        (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (u * t)) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-(u * t)) * (u * t) ^ (γ - 1)) := by
      funext t
      by_cases ht : 0 < t
      · have hut : 0 < u * t := mul_pos hu ht
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hut), Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      · have hut : ¬ (0 < u * t) := fun h => ht ((mul_pos_iff_of_pos_left hu).mp h)
        rw [Set.indicator_of_notMem (show u * t ∉ Ioi (0 : ℝ) from hut),
            Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    rw [hind_eq, integrable_indicator_iff measurableSet_Ioi] at hind
    have hind_mul : IntegrableOn (fun t : ℝ => u ^ (1 - γ) * (Real.exp (-(u * t)) * (u * t) ^ (γ - 1)))
        (Ioi 0) volume := hind.const_mul (u ^ (1 - γ))
    exact hind_mul.congr_fun hfun.symm measurableSet_Ioi
  rw [← hscale, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  positivity

private lemma lintegral_gaussian_euclidean {N : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.sqrt (Real.pi / b)) ^ N) := by
  have hvp : MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) volume volume :=
    PiLp.volume_preserving_toLp (Fin N)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin N) =>
      ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (continuous_norm.measurable.pow_const 2)))
  have htrans : ∫⁻ x : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) ∂volume =
      ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (Real.exp (-b * ∑ i : Fin N, (y i) ^ 2)) ∂volume := by
    rw [← hvp.lintegral_comp hmeas]
    congr 1
    funext y
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [htrans]
  have hprod_eq : (fun y : Fin N → ℝ => Real.exp (-b * ∑ i : Fin N, (y i) ^ 2)) =
      (fun y : Fin N → ℝ => ∏ i : Fin N, Real.exp (-b * (y i) ^ 2)) := by
    funext y
    rw [Finset.mul_sum, Real.exp_sum]
  have hint_pi : Integrable (fun y : Fin N → ℝ => Real.exp (-b * ∑ i : Fin N, (y i) ^ 2)) volume := by
    rw [hprod_eq]
    exact Integrable.fintype_prod (E := ℝ) (ι := Fin N)
      (μ := fun _ : Fin N => (volume : Measure ℝ))
      (f := fun _ r => Real.exp (-b * r ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hb)
  have hint_val : ∫ y : Fin N → ℝ, Real.exp (-b * ∑ i : Fin N, (y i) ^ 2) ∂volume =
      (Real.sqrt (Real.pi / b)) ^ N := by
    rw [hprod_eq,
        MeasureTheory.integral_fintype_prod_volume_eq_pow (f := fun r : ℝ => Real.exp (-b * r ^ 2)),
        Fintype.card_fin, integral_gaussian b]
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_pi]
  exact Filter.Eventually.of_forall fun y => (Real.exp_pos _).le

private lemma bubble_moment {N : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : (N : ℝ) / 2 < γ) :
    let f := fun x : EuclideanSpace ℝ (Fin N) => (1 + ‖x‖ ^ 2 / a ^ 2) ^ (-γ)
    Integrable f volume ∧
      (∫ x, f x) = a ^ N * Real.pi ^ ((N : ℝ) / 2) *
        Real.Gamma (γ - (N : ℝ) / 2) / Real.Gamma γ := by
  let X := EuclideanSpace ℝ (Fin N)
  let f : X → ℝ := fun x => (1 + ‖x‖ ^ 2 / a ^ 2) ^ (-γ)
  have hγ_pos : 0 < γ := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hγN_pos : 0 < γ - (N : ℝ) / 2 := by linarith
  have hGam_pos : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
  have hf_nonneg : ∀ x : X, 0 ≤ f x := fun x => by dsimp only [f]; positivity
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine Continuous.rpow_const ?_ (fun x => Or.inl (by positivity : 1 + ‖x‖ ^ 2 / a ^ 2 ≠ 0))
    exact continuous_const.add ((continuous_norm.pow 2).div_const _)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : X → ℝ → ENNReal := fun x t =>
    ENNReal.ofReal (Real.exp (-t * (1 + ‖x‖ ^ 2 / a ^ 2)) *
      (if 0 < t then Real.exp (Real.log t * (γ - 1)) else 0))
  have hK_meas : Measurable (Function.uncurry K) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun z : X × ℝ => Real.exp (-z.2 * (1 + ‖z.1‖ ^ 2 / a ^ 2))) :=
      Real.continuous_exp.measurable.comp
        ((measurable_snd.neg).mul (measurable_const.add
          (((continuous_norm.measurable.comp measurable_fst).pow_const 2).div_const _)))
    have h2 : Measurable (fun z : X × ℝ =>
        if 0 < z.2 then Real.exp (Real.log z.2 * (γ - 1)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp measurable_snd
    exact h1.mul h2
  have hswap : ∫⁻ x : X, ∫⁻ t : ℝ, K x t ∂ν ∂volume = ∫⁻ t : ℝ, ∫⁻ x : X, K x t ∂volume ∂ν :=
    MeasureTheory.lintegral_lintegral_swap hK_meas.aemeasurable
  have hlhs : ∫⁻ x : X, ∫⁻ t : ℝ, K x t ∂ν ∂volume =
      ENNReal.ofReal (Real.Gamma γ) * ∫⁻ x : X, ENNReal.ofReal (f x) ∂volume := by
    have hinner : ∀ x : X, ∫⁻ t : ℝ, K x t ∂ν =
        ENNReal.ofReal (Real.Gamma γ) * ENNReal.ofReal (f x) := by
      intro x
      have hu : 0 < 1 + ‖x‖ ^ 2 / a ^ 2 := by positivity
      have hcongr : ∫⁻ t : ℝ, K x t ∂ν =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * (1 + ‖x‖ ^ 2 / a ^ 2)) * t ^ (γ - 1)) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        dsimp only [K]
        simp only [ht0, ↓reduceIte]
        rw [← Real.rpow_def_of_pos ht0]
      rw [hcongr, lintegral_gamma_scaled hu hγ_pos, ENNReal.ofReal_mul hGam_pos.le]
    simp_rw [hinner]
    exact MeasureTheory.lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hf_cont.measurable)
  have hrhs : ∫⁻ t : ℝ, ∫⁻ x : X, K x t ∂volume ∂ν =
      ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (γ - (N : ℝ) / 2)) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x : X, K x t ∂volume =
        ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp (-t * 1) * t ^ ((γ - (N : ℝ) / 2) - 1)) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hb : 0 < t / a ^ 2 := by positivity
      have hsplit : ∀ x : X, K x t =
          ENNReal.ofReal (Real.exp (-t) * t ^ (γ - 1)) *
            ENNReal.ofReal (Real.exp (-(t / a ^ 2) * ‖x‖ ^ 2)) := by
        intro x
        dsimp only [K]
        simp only [ht0, ↓reduceIte]
        rw [← Real.rpow_def_of_pos ht0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-t * (1 + ‖x‖ ^ 2 / a ^ 2)) =
            Real.exp (-t) * Real.exp (-(t / a ^ 2) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      simp_rw [hsplit]
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gaussian_euclidean hb, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsqrt : (Real.sqrt (Real.pi / (t / a ^ 2))) ^ N =
          a ^ N * Real.pi ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2) := by
        have hsq : Real.sqrt (Real.pi / (t / a ^ 2)) = a * Real.sqrt Real.pi * (Real.sqrt t)⁻¹ := by
          have hrew : Real.pi / (t / a ^ 2) = a ^ 2 * Real.pi / t := by field_simp [ha.ne', ht0.ne']
          rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, div_eq_mul_inv]
        rw [hsq, mul_pow, mul_pow, inv_pow]
        have hpi_pow : (Real.sqrt Real.pi) ^ N = Real.pi ^ ((N : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
          congr 1
          ring
        have ht_pow : ((Real.sqrt t) ^ N)⁻¹ = t ^ (-(N : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le]
          congr 1
          ring
        rw [hpi_pow, ht_pow]
      rw [hsqrt]
      have ht_comb : t ^ (γ - 1) * t ^ (-(N : ℝ) / 2) = t ^ ((γ - (N : ℝ) / 2) - 1) := by
        rw [← Real.rpow_add ht0]
        congr 1
        ring
      calc
        Real.exp (-t) * t ^ (γ - 1) * (a ^ N * Real.pi ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2))
            = a ^ N * Real.pi ^ ((N : ℝ) / 2) * (Real.exp (-t) * (t ^ (γ - 1) * t ^ (-(N : ℝ) / 2))) := by ring
        _ = a ^ N * Real.pi ^ ((N : ℝ) / 2) * (Real.exp (-t * 1) * t ^ ((γ - (N : ℝ) / 2) - 1)) := by
            rw [ht_comb, mul_one]
    change ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : X, K x t ∂volume = _
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gamma_scaled one_pos hγN_pos, Real.one_rpow, mul_one,
        ← ENNReal.ofReal_mul (by positivity)]
  have hmain_lin : ∫⁻ x : X, ENNReal.ofReal (f x) ∂volume =
      ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (γ - (N : ℝ) / 2) / Real.Gamma γ) := by
    have heq : ENNReal.ofReal (Real.Gamma γ) * ∫⁻ x : X, ENNReal.ofReal (f x) ∂volume =
        ENNReal.ofReal (Real.Gamma γ) *
          ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (γ - (N : ℝ) / 2) / Real.Gamma γ) := by
      rw [← hlhs, hswap, hrhs, ← ENNReal.ofReal_mul hGam_pos.le, mul_div_cancel₀ _ hGam_pos.ne']
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hGam_pos).ne' ENNReal.ofReal_ne_top).mp heq
  have hfi : Integrable f volume := by
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg), hmain_lin]
    exact ENNReal.ofReal_lt_top
  change Integrable f volume ∧ _
  refine ⟨hfi, ?_⟩
  have hnonneg : 0 ≤ (∫ x, f x) := integral_nonneg hf_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf_nonneg)] at hmain_lin
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg (by positivity)).mp hmain_lin

private theorem abs_rpow_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    {p t q : ℝ} (hp : 0 < p) (ht : 0 < t) (hpt : 2 ≤ p*t) (htq : p*t ≤ q)
    (h₂ : MemLp w 2 μ) (hq : Integrable (fun x => |w x|^q) μ) :
    MemLp (fun x => |w x|^p) (ENNReal.ofReal t) μ := by
  have hsq : Integrable (fun x => |w x| ^ (2:ℝ)) μ := by
    simpa only [Real.rpow_two, Real.norm_eq_abs] using h₂.norm.integrable_sq
  have hpow : Integrable (fun x => |w x|^(p*t)) μ := by
    refine (hsq.add hq).mono' ?_ ?_
    · simpa only [Real.norm_eq_abs] using (h₂.aemeasurable.norm.pow_const (p*t)).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    change |w x|^(p*t) ≤ |w x|^(2:ℝ) + |w x|^q
    by_cases h : 1 ≤ |w x|
    · exact (Real.rpow_le_rpow_of_exponent_le h htq).trans (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (le_of_not_ge h) (by norm_num) hpt).trans
        (le_add_of_nonneg_right (by positivity))
  have hs : 0 < p*t := mul_pos hp ht
  have hptm : MemLp w (ENNReal.ofReal (p*t)) μ := by
    refine (integrable_norm_rpow_iff h₂.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mp ?_
    simpa only [ENNReal.toReal_ofReal hs.le, Real.norm_eq_abs] using hpow
  have hm := hptm.norm_rpow_div (ENNReal.ofReal p)
  rwa [ENNReal.toReal_ofReal hp.le, ← ENNReal.ofReal_div_of_pos hp,
    mul_comm p t, mul_div_cancel_right₀ _ hp.ne'] at hm

private theorem positive_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    {a : ℝ} (ha : 0 < a) (h : Integrable (fun x => |w x|^a) μ) (hw : ¬ w =ᵐ[μ] fun _ => 0) :
    0 < ∫ x, |w x|^a ∂μ := by
  have hnonneg (x : X) : 0 ≤ |w x|^a := Real.rpow_nonneg (abs_nonneg _) _
  refine lt_of_le_of_ne (integral_nonneg hnonneg) ?_
  intro he
  apply hw
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg h).mp he.symm] with x hx
  simpa [Real.rpow_eq_zero (abs_nonneg _) ha.ne'] using hx

private theorem of_real_fatou {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : ℕ → Y → ℝ) (g : Y → ℝ) (b : ℕ → ℝ) (B : ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hnf : ∀ j y, 0 ≤ f j y) (hng : ∀ y, 0 ≤ g y)
    (hl : ∀ y, Tendsto (fun j => f j y) atTop (𝓝 (g y)))
    (hb : Tendsto b atTop (𝓝 B)) (hle : ∀ j, (∫ y, f j y ∂μ) ≤ b j)
    (hB : 0 ≤ B) : (∫ y, g y ∂μ) ≤ B := by
  have h := lintegral_liminf_le' (u := (atTop : Filter ℕ))
    (f := fun j y => ENNReal.ofReal (f j y))
    (fun j => (hf j).aemeasurable.ennreal_ofReal)
  have he (y : Y) :
      liminf (fun j => ENNReal.ofReal (f j y)) atTop = ENNReal.ofReal (g y) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hl y)).liminf_eq
  simp_rw [he] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hng)] at h
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  apply h.trans
  have hlim : liminf (fun j => ENNReal.ofReal (b j)) atTop = ENNReal.ofReal B :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb).liminf_eq
  rw [← hlim]
  refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hf j) (Eventually.of_forall (hnf j))]
  exact ENNReal.ofReal_le_ofReal (hle j)

end TfcRemark11NewtonAux

open TfcRemark11NewtonAux

theorem Conjectures.Tfc.Remark11NewtonEndpoint : (by
    classical
    exact
    ∀ (N : ℕ), 0 < N →
    let n : ℝ := N
    let X := EuclideanSpace ℝ (Fin N)
    let p := fun α : ℝ => (n+α+2)/(n+1)
    let q := 2*(n+2)/(n+1)
    let K := fun (α : ℝ) (z : X) => if z = 0 then 0 else
      Real.Gamma ((n-α)/2)/(Real.pi^(n/2)*(2:ℝ)^α*Real.Gamma (α/2))*‖z‖^(α-n)
    let Q : ℝ → (X → ℝ) → ℝ := fun α w =>
      (∫ x : X, (∫ y : X, K α (x-y)*|w y|^(p α))*|w x|^(p α)) /
        ((∫ x : X, |w x|^(2:ℕ))^(2*α/n) * (∫ x : X, |w x|^q)^((n-α)/n))
    let admissible : (X → ℝ) → Prop := fun w =>
      MeasureTheory.MemLp w 2 MeasureTheory.volume ∧ MeasureTheory.MemLp w (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (w =ᵐ[MeasureTheory.volume] (fun _ => 0))
    let v : X → ℝ := fun x => (1+‖x‖^(2:ℕ))^(-(n+1)/2)
    let bound : ℝ → ℝ := fun α => n*(n+α+2)/(Real.pi^(α/2)*(2:ℝ)^(α+1)*(n+2)) *
      (Real.Gamma ((n-α)/2)/Real.Gamma ((n+α)/2+1)) *
      ((n+2)/(2*(n+1))*(Real.Gamma (n+1)/Real.Gamma (n/2+1)))^(α/n)
    (∀ α : ℝ, 0 < α → α < n → Q α v = bound α) ∧ admissible v ∧
    (2 < N → (∀ α : ℝ, 0 < α → α < 2 →
      ∀ w : X → ℝ, admissible w → Q α w ≤ Q α v) →
      ∀ w : X → ℝ, admissible w → Q 2 w ≤ Q 2 v)) := by
  intro N hN n X p q K Q admissible v bound
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN
  let R : X → ℝ := fun x => 1 + ‖x‖^2
  have hR (x : X) : 0 < R x := by dsimp [R]; positivity
  have hv (x : X) : 0 < v x := Real.rpow_pos_of_pos (hR x) _
  have hcw : Continuous v := by
    refine Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) ?_
    exact fun x => Or.inl (hR x).ne'
  have hq : 0 < q := by dsimp [q]; positivity
  let P := Real.pi^(n/2)
  let G := Real.Gamma (n/2+1)/Real.Gamma (n+1)
  let L := (n+2)/(2*(n+1))
  let J := P*G
  have hP : 0 < P := by dsimp [P]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hJ : 0 < J := mul_pos hP hG
  have hJ' : 0 < L*J := mul_pos hL hJ
  have moment (γ : ℝ) (hγ : n/2 < γ) :
      Integrable (fun x => R x^(-γ)) volume ∧
      (∫ x, R x^(-γ)) = P*Real.Gamma (γ-n/2)/Real.Gamma γ := by
    simpa [P,n,R] using (bubble_moment (N := N) (a := 1) (γ := γ) one_pos hγ)
  obtain ⟨hM, hA⟩ := moment (n+1) (by linarith)
  obtain ⟨hM', hB⟩ := moment (n+2) (by linarith)
  have ha (x : X) : |v x|^(2:ℕ) = R x^(-(n+1)) := by
    rw [abs_of_pos (hv x), ← Real.rpow_natCast]
    change (R x^(-(n+1)/2))^(2:ℝ) = _
    rw [← Real.rpow_mul (hR x).le]
    ring_nf
  have hb (x : X) : |v x|^q = R x^(-(n+2)) := by
    rw [abs_of_pos (hv x)]
    change (R x^(-(n+1)/2))^q = _
    rw [← Real.rpow_mul (hR x).le]
    congr 1
    dsimp [q]
    field_simp
  have hA' : (∫ x, |v x|^(2:ℕ)) = J := by
    simp_rw [ha]
    rw [hA]
    dsimp [J,G]
    rw [show n+1-n/2 = n/2+1 by ring]
    ring
  have hB' : (∫ x, |v x|^q) = L*J := by
    simp_rw [hb]
    rw [hB, show n+2-n/2 = n/2+1+1 by ring, show n+2=n+1+1 by ring,
      Real.Gamma_add_one (by positivity : n/2+1 ≠ 0), Real.Gamma_add_one (by positivity : n+1 ≠ 0)]
    dsimp [L,J,G]
    field_simp
  have hvAdm : admissible v := by
    refine ⟨?_, ?_, ?_⟩
    · apply (integrable_norm_rpow_iff hcw.aestronglyMeasurable (by norm_num) ENNReal.ofNat_ne_top).mp
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, ha] using hM
    · apply (integrable_norm_rpow_iff hcw.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq).ne'
        ENNReal.ofReal_ne_top).mp
      simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, hb] using hM'
    · intro hz
      have he : (∫ x, |v x|^(2:ℕ)) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hz] with x hx
        simp [hx]
      linarith [hA']
  have hexact (α : ℝ) (hα : 0 < α) (hαn : α < n) : Q α v = bound α := by
    let c := (2:ℝ)^(-α) * Real.Gamma ((n-α)/2) / Real.Gamma ((n+α)/2)
    let D := c * n*(n+α+2)/((n+α)*(n+2))
    have hD : 0 < D := by dsimp [D,c]; positivity
    have hs0 := (Conjectures.Tfc.Remark11ExplicitStationary N α hN hα hαn).1
    have hs (x : X) : (∫ y, K α (x-y)*|v y|^(p α)) =
        c/(n+α) * (R x)^(-(n-α+2)/2) * (n+α*‖x‖^2) := by
      convert hs0 x using 2
    have hp (x : X) : |v x|^(p α) = R x^(-(n+α+2)/2) := by
      rw [abs_of_pos (hv x)]
      change (R x^(-(n+1)/2))^(p α) = _
      rw [← Real.rpow_mul (hR x).le]
      congr 1
      dsimp [p]
      field_simp
    have hval : (∫ x, (∫ y, K α (x-y)*|v y|^(p α))*|v x|^(p α)) = D*(L*J) := by
      have hpoint (x : X) :
          (∫ y, K α (x-y)*|v y|^(p α))*|v x|^(p α) =
          (c/(n+α))*((n-α)*(R x)^(-(n+2)) + α*(R x)^(-(n+1))) := by
        rw [hs, hp]
        have hm : (R x)^(-(n-α+2)/2) * (R x)^(-(n+α+2)/2) = (R x)^(-(n+2)) := by
          rw [← Real.rpow_add (hR x)]
          congr 1
          ring
        have hr : (R x)^(-(n+2))*R x = (R x)^(-(n+1)) := by
          rw [← Real.rpow_add_one (hR x).ne']
          congr 1
          ring
        change _ = _
        calc
          _ = c/(n+α)*((n-α)*(R x)^(-(n+2)) + α*((R x)^(-(n+2))*R x)) := by
            rw [show c/(n+α)*(R x)^(-(n-α+2)/2)*(n+α*‖x‖^2)*
                (R x)^(-(n+α+2)/2) =
                c/(n+α)*(n+α*‖x‖^2)*((R x)^(-(n-α+2)/2)*(R x)^(-(n+α+2)/2)) by ring, hm]
            dsimp [R]
            ring
          _ = _ := by rw [hr]
      simp_rw [hpoint]
      rw [integral_const_mul, integral_add (hM'.const_mul _) (hM.const_mul _),
        integral_const_mul, integral_const_mul]
      have hrA : (∫ x, R x^(-(n+1))) = J := by simpa only [ha] using hA'
      have hrB : (∫ x, R x^(-(n+2))) = L*J := by simpa only [hb] using hB'
      rw [hrA, hrB]
      dsimp [D,L]
      field_simp
      <;> ring
    have hshift : (n-α)/n = 1-α/n := by field_simp
    have hpowA : J^(2*α/n) = (J^2)^(α/n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]
      congr 1
      ring
    have hpowB : (L*J)^((n-α)/n) = (L*J)/(L*J)^(α/n) := by
      rw [hshift, Real.rpow_sub hJ', Real.rpow_one]
    have hR' : L*J/(J^2) = (L/G)/P := by
      dsimp [J]
      field_simp
    have hPP : P^(α/n) = Real.pi^(α/2) := by
      dsimp [P]
      rw [← Real.rpow_mul Real.pi_pos.le]
      congr 1
      field_simp
    have hfirst : Q α v = D*(L/G)^(α/n)/Real.pi^(α/2) := by
      calc
        Q α v = D*(L*J/(J^2))^(α/n) := by
          dsimp only [Q]
          rw [hA', hB', hval, hpowA, hpowB, Real.div_rpow hJ'.le (sq_nonneg J)]
          field_simp
        _ = _ := by
          rw [hR', Real.div_rpow (by positivity) hP.le, hPP]
          ring
    rw [hfirst]
    have hGG : L/G = (n+2)/(2*(n+1))*(Real.Gamma (n+1)/Real.Gamma (n/2+1)) := by
      dsimp [L,G]
      rw [div_div_eq_mul_div]
      ring
    rw [hGG]
    dsimp [D,c,bound]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),
      Real.Gamma_add_one (by positivity : (n+α)/2 ≠ 0)]
    field_simp
  refine ⟨hexact, hvAdm, ?_⟩
  intro hn2 hopt w hw
  have h2n : (2:ℝ) < n := by dsimp [n]; exact_mod_cast hn2
  have hi₂ : Integrable (fun x => |w x|^(2:ℝ)) volume := by
    simpa only [Real.rpow_two, Real.norm_eq_abs] using hw.1.norm.integrable_sq
  have hiq : Integrable (fun x => |w x|^q) volume := by
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
      hw.2.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  let A := ∫ x, |w x|^(2:ℕ)
  let B := ∫ x, |w x|^q
  have hA0 : 0 < A := by
    simpa only [A, Real.rpow_two] using positive_moment (by norm_num : (0:ℝ)<2) hi₂ hw.2.2
  have hB0 : 0 < B := positive_moment hq hiq hw.2.2
  let d : ℝ → ℝ := fun α => A^(2*α/n) * B^((n-α)/n)
  have hd (α) : 0 < d α := by dsimp [d]; positivity
  let f : ℝ → X × X → ℝ := fun α z => K α (z.1-z.2)*(|w z.1|^(p α)*|w z.2|^(p α))
  let μ := (volume : Measure X).prod (volume : Measure X)
  have hf (α : ℝ) (hα : 0 < α) (han : α < n) : Integrable (f α) μ := by
    let t := 2*n/(n+α)
    have hpα : 0 < p α := by dsimp [p]; positivity
    have ht : 0 < t := by dsimp [t]; positivity
    have hpt : 2 ≤ p α*t := by
      dsimp [p,t]
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
    have hqt : p α*t ≤ q := by
      dsimp [p,t,q]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hn.le hα.le]
    have hwt := abs_rpow_memLp hpα ht hpt hqt hw.1 hiq
    obtain ⟨C, -, hhh⟩ := Conjectures.Tfc.V2H1 N α hN hα han
    exact (hhh _ _ hwt hwt).1
  have hnn (α : ℝ) (hα : 0 < α) (han : α < n) (z : X × X) : 0 ≤ f α z := by
    dsimp only [f,K]
    split_ifs <;> positivity
  have hrepr (α : ℝ) (hα : 0 < α) (han : α < n) : Q α w = (∫ z, f α z ∂μ)/d α := by
    dsimp only [Q,d,A,B]
    rw [integral_prod _ (hf α hα han)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (∫ y, K α (x-y)*|w y|^(p α))*|w x|^(p α) = ∫ y, f α (x,y)
      rw [← integral_mul_const]
      congr 1
      ext y
      dsimp [f]
      ring
  let a : ℕ → ℝ := fun j => 2 - ((j:ℝ)+1)⁻¹
  have hae (j) : 0 < a j ∧ a j < 2 := by
    have hx : (1:ℝ) ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hy := inv_le_one_of_one_le₀ hx
    dsimp [a]
    constructor <;> linarith [inv_pos.mpr (show (0:ℝ) < (j:ℝ)+1 by positivity)]
  have hal : Tendsto a atTop (𝓝 2) := by
    have hnat : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num))
        (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)
    simpa [a] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hnat)
  have gcurve {g : ℝ → ℝ} (hg : ContinuousAt g 2) (h : 0 < g 2) :
      ContinuousAt (fun a => Real.Gamma (g a)) 2 :=
    (Real.hasDerivAt_Gamma_of_pos h).continuousAt.comp hg
  have hck (z : X) : ContinuousAt (fun α => K α z) 2 := by
    by_cases hz : z=0
    · simpa [K,hz] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 2)
    · simp only [K, ite_eq_right hz]
      have hgam : ContinuousAt (fun α : ℝ => Real.Gamma (α/2)) 2 :=
        gcurve (by fun_prop) (by norm_num)
      have hgam' : ContinuousAt (fun α : ℝ => Real.Gamma ((n-α)/2)) 2 :=
        gcurve (by fun_prop) (by linarith)
      have h2 : ContinuousAt (fun α : ℝ => (2:ℝ)^α) 2 :=
        continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num))
      have hden : Real.pi^(n/2) * (2:ℝ)^(2:ℝ) * Real.Gamma (2/2) ≠ 0 := by
        rw [show (2:ℝ)/2=1 by norm_num, Real.Gamma_one]
        positivity
      exact (hgam'.div ((continuousAt_const.mul h2).mul hgam) hden).mul
        (continuousAt_const.rpow (by fun_prop) (Or.inl (norm_ne_zero_iff.mpr hz)))
  have hcf (z : X × X) : ContinuousAt (fun α => f α z) 2 := by
    refine (hck _).mul (ContinuousAt.mul ?_ ?_)
    all_goals exact continuousAt_const.rpow (by dsimp [p]; fun_prop) (Or.inr (by dsimp [p]; positivity))
  have hcD : ContinuousAt d 2 := by
    refine ContinuousAt.mul (continuousAt_const.rpow (by fun_prop) (Or.inl hA0.ne'))
      (continuousAt_const.rpow (by fun_prop) (Or.inl hB0.ne'))
  have hG1 : 0 < Real.Gamma ((n-2)/2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma ((n+2)/2+1) := Real.Gamma_pos_of_pos (by linarith)
  have hbase : 0 < (n+2)/(2*(n+1))*(Real.Gamma (n+1)/Real.Gamma (n/2+1)) := by
    have H1 := Real.Gamma_pos_of_pos (show 0 < n+1 by positivity)
    have H2 := Real.Gamma_pos_of_pos (show 0 < n/2+1 by positivity)
    positivity
  have hcB : ContinuousAt bound 2 := by
    dsimp only [bound]
    have hnum : ContinuousAt (fun α : ℝ => n*(n+α+2)) 2 := by fun_prop
    have hpi : ContinuousAt (fun α : ℝ => Real.pi^(α/2)) 2 :=
      continuousAt_const.rpow (by fun_prop) (Or.inl Real.pi_ne_zero)
    have htwo : ContinuousAt (fun α : ℝ => (2:ℝ)^(α+1)) 2 :=
      continuousAt_const.rpow (by fun_prop) (Or.inl (by norm_num))
    have hden : Real.pi^((2:ℝ)/2)*(2:ℝ)^(2+1:ℝ)*(n+2) ≠ 0 := by positivity
    have hg1 : ContinuousAt (fun α : ℝ => Real.Gamma ((n-α)/2)) 2 :=
      gcurve (by fun_prop) (by linarith)
    have hg2 : ContinuousAt (fun α : ℝ => Real.Gamma ((n+α)/2+1)) 2 :=
      gcurve (by fun_prop) (by positivity)
    exact ((hnum.div ((hpi.mul htwo).mul continuousAt_const) hden).mul (hg1.div hg2 hG2.ne')).mul
      (continuousAt_const.rpow (by fun_prop) (Or.inl hbase.ne'))
  have hle (j : ℕ) : (∫ z, f (a j) z ∂μ) ≤ bound (a j) * d (a j) := by
    have hpos := (hae j).1
    have hlt : a j < n := (hae j).2.trans h2n
    have hu := hopt (a j) hpos (hae j).2 w hw
    rw [hexact _ hpos hlt, hrepr _ hpos hlt] at hu
    exact (div_le_iff₀ (hd _)).mp hu
  have hlfin := of_real_fatou (μ := μ) (fun j => f (a j)) (f 2) (fun j => bound (a j)*d (a j))
    (bound 2*d 2) (fun j => hf _ (hae j).1 ((hae j).2.trans h2n)) (hf 2 (by norm_num) h2n)
    (fun j => hnn _ (hae j).1 ((hae j).2.trans h2n)) (hnn 2 (by norm_num) h2n)
    (fun z => (hcf z).tendsto.comp hal) ((hcB.mul hcD).tendsto.comp hal) hle (by dsimp [bound]; positivity)
  rw [hexact 2 (by norm_num) h2n, hrepr 2 (by norm_num) h2n]
  exact (div_le_iff₀ (hd _)).mpr hlfin
