import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace P053Window

def mw (W : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in (1:ℝ)..2, W x * (x : ℂ)^(z-1)

def supported (W : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, x ∉ Icc (1:ℝ) 2 → W x = 0

theorem mw_eq_mellin {W : ℝ → ℂ} (hW : supported W) (z : ℂ) :
    mw W z = mellin W z := by
  rw [mw, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc, mellin]
  simp only [smul_eq_mul]
  have hh : (fun x : ℝ => (x:ℂ)^(z-1)*W x) = fun x => W x * (x:ℂ)^(z-1) :=
    funext (fun _ => mul_comm _ _)
  rw [hh]
  have h₁ : ∀ x : ℝ, x ∉ Icc (1:ℝ) 2 → W x * (x:ℂ)^(z-1) = 0 := by
    intro x hx
    simp [hW x hx]
  have h₂ : ∀ x : ℝ, x ∉ Ioi (0:ℝ) → W x * (x:ℂ)^(z-1) = 0 := by
    intro x hx
    exact h₁ x (fun hx' => hx (mem_Ioi.mpr ((by norm_num : (0:ℝ) < 1).trans_le hx'.1)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]

open Asymptotics in
theorem tails {W : ℝ → ℂ} (hW : supported W) (a b : ℝ) :
    (W =O[atTop] (· ^ (-a))) ∧ (W =O[𝓝[>] (0:ℝ)] (· ^ (-b))) := by
  constructor
  · have h₀ : W =ᶠ[atTop] (0 : ℝ → ℂ) := by
      filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
      exact hW x (fun hx' => (not_le_of_gt hx) hx'.2)
    exact h₀.trans_isBigO (isBigO_zero _ _)
  · have h₀ : W =ᶠ[𝓝[>] (0:ℝ)] (0 : ℝ → ℂ) := by
      have hm : Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [hm] with x hx
      exact hW x (fun hx' => (not_le_of_gt hx) hx'.1)
    exact h₀.trans_isBigO (isBigO_zero _ _)

theorem mellin_convergent {W : ℝ → ℂ} (hc : Continuous W) (hs : supported W) (z : ℂ) :
    MellinConvergent W z := by
  obtain ⟨ht,hb⟩ := tails hs (z.re+1) (z.re-1)
  exact mellinConvergent_of_isBigO_rpow (hc.locallyIntegrable.locallyIntegrableOn _)
    ht (by linarith) hb (by linarith)

theorem mw_analytic {W : ℝ → ℂ} (hc : Continuous W) (hs : supported W) (z : ℂ) :
    AnalyticAt ℂ (mw W) z := by
  have he : mw W = mellin W := funext (mw_eq_mellin hs)
  rw [he]
  refine Differentiable.analyticAt (fun s => ?_) z
  obtain ⟨ht,hb⟩ := tails hs (s.re+1) (s.re-1)
  exact (mellin_hasDerivAt_of_isBigO_rpow (hc.locallyIntegrable.locallyIntegrableOn _)
    ht (by linarith) hb (by linarith)).2.differentiableAt

def step (W : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * deriv W x

def stepN (W : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => W
  | n+1 => step (stepN W n)

theorem step_supported {W : ℝ → ℂ} (hs : supported W) : supported (step W) := by
  intro x hx
  have h : W =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
    have hmem := isClosed_Icc.isOpen_compl.mem_nhds hx
    filter_upwards [hmem] with y hy
    exact hs y hy
  simp [step, h.deriv_eq]

theorem stepN_properties {W : ℝ → ℂ} (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hS : supported W) (N : ℕ) :
    (∀ n : ℕ, ContDiff ℝ n (stepN W N)) ∧ supported (stepN W N) := by
  induction N with
  | zero => exact ⟨hW,hS⟩
  | succ N ih =>
    constructor
    · intro n
      have hd : ContDiff ℝ n (deriv (stepN W N)) :=
        ContDiff.deriv' (by simpa using ih.1 (n+1))
      exact (Complex.ofRealCLM.contDiff).mul hd
    · exact step_supported ih.2

theorem endpoints_zero {W : ℝ → ℂ} (hc : Continuous W) (hs : supported W) :
    W 1 = 0 ∧ W 2 = 0 := by
  have hclosed : IsClosed (W ⁻¹' ({0} : Set ℂ)) := isClosed_singleton.preimage hc
  have hlo : Iio (1:ℝ) ⊆ W ⁻¹' ({0} : Set ℂ) := by
    intro x hx
    exact hs x (fun ht => (not_le_of_gt hx) ht.1)
  have hhi : Ioi (2:ℝ) ⊆ W ⁻¹' ({0} : Set ℂ) := by
    intro x hx
    exact hs x (fun ht => (not_le_of_gt hx) ht.2)
  refine ⟨closure_minimal hlo hclosed ?_, closure_minimal hhi hclosed ?_⟩
  · rw [closure_Iio]
    exact self_mem_Iic
  · rw [closure_Ioi]
    exact self_mem_Ici

theorem mw_step {W : ℝ → ℂ} (hW : ContDiff ℝ 1 W) (hS : supported W)
    {z : ℂ} (hz : z ≠ 0) :
    z * mw W z = -mw (step W) z := by
  let p : ℝ → ℂ := fun x => (x:ℂ)^z
  let dp : ℝ → ℂ := fun x => z * (x:ℂ)^(z-1)
  have hInt : uIcc (1:ℝ) 2 = Icc 1 2 := uIcc_of_le (by norm_num)
  have hp : ContinuousOn p (uIcc (1:ℝ) 2) := by
    intro x hx
    rw [hInt] at hx
    exact (Complex.continuousAt_ofReal_cpow_const x z (Or.inr (by linarith [hx.1]))).continuousWithinAt
  have hdp : ContinuousOn dp (uIcc (1:ℝ) 2) := by
    refine continuousOn_const.mul ?_
    intro x hx
    rw [hInt] at hx
    exact (Complex.continuousAt_ofReal_cpow_const x (z-1) (Or.inr (by linarith [hx.1]))).continuousWithinAt
  have hder : Continuous (deriv W) := hW.continuous_deriv (by norm_num)
  have hpb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := W) (u' := deriv W) (v := p) (v' := dp) hW.continuous.continuousOn hp
    (fun x _ => (hW.differentiable (by norm_num) x).hasDerivAt)
    (fun x hx => by
      have hpos : (0:ℝ) < x := by
        have hmin : min (1:ℝ) 2 = 1 := by norm_num
        linarith [hmin, hx.1]
      exact hasDerivAt_ofReal_cpow_const hpos.ne' hz)
    (hder.intervalIntegrable 1 2) hdp.intervalIntegrable
  obtain ⟨hW1,hW2⟩ := endpoints_zero hW.continuous hS
  have hh : (∫ x in (1:ℝ)..2, deriv W x * p x) = mw (step W) z := by
    unfold mw
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [hInt] at hx
    have hx0 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
    unfold step p
    have hmul : (x:ℂ)^z = (x:ℂ) * (x:ℂ)^(z-1) := by
      calc
        (x:ℂ)^z = (x:ℂ)^((1:ℂ)+(z-1)) := by congr 1; ring
        _ = _ := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
    rw [hmul]
    ring
  rw [mw, ← intervalIntegral.integral_const_mul]
  calc
    (∫ x in (1:ℝ)..2, z * (W x * (x:ℂ)^(z-1))) =
        ∫ x in (1:ℝ)..2, W x * dp x := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      unfold dp
      ring
    _ = _ := by
      rw [hpb, hh, hW1, hW2]
      simp

theorem mw_iterate {W : ℝ → ℂ} (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hS : supported W) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z^N * mw W z = (-1:ℂ)^N * mw (stepN W N) z := by
  induction N with
  | zero => simp [stepN]
  | succ N ih =>
    obtain ⟨hcont,hs⟩ := stepN_properties hW hS N
    calc
      _ = z * (z^N * mw W z) := by rw [pow_succ]; ring
      _ = (-1:ℂ)^N * (z * mw (stepN W N) z) := by rw [ih]; ring
      _ = _ := by rw [mw_step (hcont 1) hs hz, pow_succ, stepN]; ring

theorem mw_bounded {U : ℝ → ℂ} (hc : Continuous U) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, z.re ≤ 2 → ‖mw U z‖ ≤ K := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (α := ℝ) (a := 1) (b := 2)).bddAbove_image hc.norm.continuousOn
  have hM' : ∀ x ∈ Icc (1:ℝ) 2, ‖U x‖ ≤ M := fun x hx => hM ⟨x,hx,rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg (U 1)).trans (hM' _ ⟨le_rfl, by norm_num⟩)
  refine ⟨2*(M+1), by linarith, fun z hz => ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 1) (b := 2) (C := 2*M) (f := fun x : ℝ => U x * (x:ℂ)^(z-1)) (fun x hx => by
      rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
      have hx0 : (0:ℝ) < x := by linarith [hx.1]
      have hp : x ^ (z.re-1) ≤ 2 := by
        calc
          _ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx.1.le (by linarith)
          _ ≤ _ := by simpa using hx.2
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re]
      simpa [mul_comm] using mul_le_mul (hM' x (Ioc_subset_Icc_self hx)) hp (by positivity) hM0)
  have hnorm : |(2:ℝ)-1| = 1 := by norm_num
  rw [hnorm, mul_one] at h
  exact h.trans (by linarith)

theorem mw_decay {W : ℝ → ℂ} {σ : ℝ} (hσ : 0 < σ) (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hS : supported W) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 →
      ‖mw W z‖ ≤ C/(1+|z.im|)^N := by
  obtain ⟨hcont,_⟩ := stepN_properties hW hS N
  obtain ⟨K,hK,hB⟩ := mw_bounded (hcont 0).continuous
  refine ⟨(1+σ⁻¹)^N*K, by positivity, ?_⟩
  intro z hz hz2
  have hzN : σ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hnz : z ≠ 0 := norm_pos_iff.mp (hσ.trans_le hzN)
  have hi : 1+|z.im| ≤ (1+σ⁻¹)*‖z‖ := by
    rw [add_mul, one_mul, mul_comm σ⁻¹, ← div_eq_mul_inv]
    linarith [Complex.abs_im_le_norm z, (le_div_iff₀ hσ).mpr (by simpa using hzN : (1:ℝ) * σ ≤ ‖z‖)]
  have hM : ‖z‖^N * ‖mw W z‖ ≤ K := by
    have hnorm := congrArg norm (mw_iterate hW hS N hnz)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
    exact hnorm.trans_le (hB z hz2)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ‖mw W z‖*((1+σ⁻¹)*‖z‖)^N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) (norm_nonneg _)
    _ = (1+σ⁻¹)^N*(‖z‖^N*‖mw W z‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

end P053Window

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace P053Right

def line (r t : ℝ) : ℂ := (r:ℂ) + Complex.I * (t:ℂ)

theorem line_re (r t : ℝ) : (line r t).re = r := by
  simp [line, Complex.add_re, Complex.mul_re]

theorem line_im (r t : ℝ) : (line r t).im = t := by
  simp [line, Complex.add_im, Complex.mul_im]

theorem line_continuous (r : ℝ) : Continuous (line r) :=
  continuous_const.add (continuous_const.mul Complex.continuous_ofReal)

theorem window_vertical_integrable {W : ℝ → ℂ} (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hS : P053Window.supported W) :
    Integrable (fun t : ℝ => P053Window.mw W (line 2 t)) := by
  obtain ⟨B,hB,h⟩ := P053Window.mw_decay (σ := 2) (by norm_num) hW hS 2
  have bint : Integrable (fun t : ℝ => B/(1+|t|)^2) := by
    have hint : Integrable (fun t : ℝ => (1+‖t‖) ^ (-(2:ℝ))) :=
      integrable_one_add_norm (by simp)
    have he : (fun t : ℝ => (1+‖t‖) ^ (-(2:ℝ))) =
        fun t => ((1+|t|)^2)⁻¹ := by
      funext t
      rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [he] at hint
    simpa only [div_eq_mul_inv] using hint.const_mul B
  have hc : Continuous (P053Window.mw W) :=
    continuous_iff_continuousAt.mpr (fun z =>
      (P053Window.mw_analytic (hW 0).continuous hS z).continuousAt)
  refine bint.mono' (hc.comp (line_continuous 2)).aestronglyMeasurable (.of_forall (fun t => ?_))
  simpa only [line_im] using h (line 2 t)
    (by rw [line_re]) (by rw [line_re])

theorem window_inversion {W : ℝ → ℂ} (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hS : P053Window.supported W) {x : ℝ} (hx : 0 < x) :
    W x = (∫ t : ℝ, (x:ℂ)^(-(line 2 t)) * P053Window.mw W (line 2 t)) /
      (2*(Real.pi:ℂ)) := by
  have hvert : Complex.VerticalIntegrable (mellin W) 2 := by
    unfold Complex.VerticalIntegrable
    simpa only [line, mul_comm Complex.I, P053Window.mw_eq_mellin hS]
      using window_vertical_integrable hW hS
  have hc := (hW 0).continuous
  have he := (mellinInv_mellin_eq 2 W hx (P053Window.mellin_convergent hc hS 2)
    hvert hc.continuousAt).symm
  unfold mellinInv at he
  simp only [line, Complex.real_smul, smul_eq_mul, mul_comm Complex.I,
    P053Window.mw_eq_mellin hS, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, div_eq_mul_inv, one_mul] at he ⊢
  exact he.trans (mul_comm _ _)

def seq (a : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  a (n+1) * ((n+1:ℕ):ℂ)^(-(line 2 t))

def coeff (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖a (n+1)‖ / (((n+1:ℕ):ℝ)^2)

theorem norm_seq (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖seq a n t‖ = coeff a n := by
  unfold seq coeff
  have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn,
    Complex.neg_re, line_re, Real.rpow_neg hn.le, Real.rpow_two, div_eq_mul_inv]

theorem norm_scale {X : ℝ} (hX : 1 ≤ X) (t : ℝ) :
    ‖(X:ℂ)^(line 2 t)‖ = X^2 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), line_re, Real.rpow_two]

theorem cpow_ratio {a X : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (z : ℂ) :
    ((a / X : ℝ) : ℂ)^(-z) = (a:ℂ)^(-z) * (X:ℂ)^z := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg ha hX, Complex.cpow_neg (X:ℂ) z,
    div_inv_eq_mul]

theorem right_hasSum (a : ℕ → ℂ) (D : ℂ → ℂ) (W : ℝ → ℂ)
    (ha : Summable (coeff a))
    (hD : ∀ z : ℂ, z.re = 2 → D z = ∑' n : ℕ, a (n+1) * ((n+1:ℕ):ℂ)^(-z))
    (hW : ∀ j : ℕ, ContDiff ℝ j W) (hS : P053Window.supported W)
    (X : ℝ) (hX : 1 ≤ X) :
    HasSum (fun n : ℕ => a (n+1)*W (((n+1:ℕ):ℝ)/X))
      ((∫ t : ℝ, let z := line 2 t; D z * P053Window.mw W z * (X:ℂ)^z) /
        (2*(Real.pi:ℂ))) := by
  let amp : ℝ → ℂ := fun t => P053Window.mw W (line 2 t) * (X:ℂ)^(line 2 t)
  let maj : ℝ → ℝ := fun t => X^2 * ‖P053Window.mw W (line 2 t)‖
  let term : ℕ → ℝ → ℂ := fun n t => seq a n t * amp t
  have hmaj : Integrable maj := (window_vertical_integrable hW hS).norm.const_mul _
  have hcn : Continuous (P053Window.mw W) :=
    continuous_iff_continuousAt.mpr (fun z =>
      (P053Window.mw_analytic (hW 0).continuous hS z).continuousAt)
  have hct (n : ℕ) : Continuous (term n) := by
    apply Continuous.mul
    · refine continuous_const.mul ?_
      exact (line_continuous 2).neg.const_cpow (.inl (by
        exact_mod_cast (show n+1 ≠ 0 by omega)))
    · refine (hcn.comp (line_continuous 2)).mul ?_
      exact (line_continuous 2).const_cpow (.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
  have hbound : ∀ n t, ‖term n t‖ = coeff a n * maj t := by
    intro n t
    unfold term amp maj
    rw [norm_mul, norm_seq, norm_mul, norm_scale hX]
    ring
  have hsum : ∀ t : ℝ,
      HasSum (fun n => term n t)
        (D (line 2 t) * P053Window.mw W (line 2 t) * (X:ℂ)^(line 2 t)) := by
    intro t
    have hseq : Summable (fun n : ℕ => seq a n t) :=
      (show Summable (fun n : ℕ => ‖seq a n t‖) by simpa only [norm_seq] using ha).of_norm
    have hh : HasSum (fun n : ℕ => seq a n t) (D (line 2 t)) := by
      rw [hD _ (line_re 2 t)]
      exact hseq.hasSum
    simpa only [term, amp, mul_assoc] using hh.mul_right (amp t)
  have hswap := hasSum_integral_of_dominated_convergence
    (fun n t => coeff a n * maj t)
    (fun n => (hct n).aestronglyMeasurable)
    (fun n => .of_forall (fun t => (hbound n t).le))
    (.of_forall (fun t => ha.mul_right (maj t)))
    (by simp_rw [tsum_mul_right]; exact hmaj.const_mul _)
    (.of_forall hsum)
  have hcol (n : ℕ) :
      (∫ t : ℝ, term n t) / (2*(Real.pi:ℂ)) = a (n+1)*W (((n+1:ℕ):ℝ)/X) := by
    have hpos : 0 < (n+1:ℕ) := by omega
    have hn : 0 < ((n+1:ℕ):ℝ) := by exact_mod_cast hpos
    have hX0 : 0 < X := by linarith
    have he : term n = fun t => a (n+1) *
        (((((n+1:ℕ):ℝ)/X : ℝ):ℂ)^(-(line 2 t)) * P053Window.mw W (line 2 t)) := by
      funext t
      unfold term amp seq
      rw [cpow_ratio hn.le hX0.le, Complex.ofReal_natCast]
      ring
    rw [he, integral_const_mul, mul_div_assoc, ← window_inversion hW hS (div_pos hn hX0)]
  simpa only [hcol] using hswap.div_const (2*(Real.pi:ℂ))

end P053Right

open MeasureTheory Filter Set
open scoped Topology
namespace P053Contour

/-- A direct comparison weight, proved integrable without an extra dependency. -/
theorem weight_integrable : Integrable (fun t : ℝ => ((1+|t|)^2)⁻¹) := by
  have h : IntegrableOn (fun t : ℝ => ((1+|t|)^2)⁻¹) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t => -(1+t)⁻¹) (l := 0) ?_ ?_ ?_
    · intro x hx
      have hpos : 0 < 1 + x := add_pos_of_pos_of_nonneg one_pos hx
      simpa [abs_of_nonneg (show 0 ≤ x from hx), Pi.inv_def, Pi.neg_def, neg_div] using
        (((hasDerivAt_id' x).const_add (1 : ℝ)).inv hpos.ne').neg
    · intro x _
      positivity
    · simpa using ((tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).inv_tendsto_atTop).neg
  have h' := ((Measure.measurePreserving_neg _).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).2 h
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨by simpa [Function.comp_def] using h', h⟩

theorem vertical_integrable {r C : ℝ} {F : ℂ → ℂ}
    (ha : ∀ z : ℂ, z.re = r → AnalyticAt ℂ F z)
    (hb : ∀ z : ℂ, z.re = r → ‖F z‖ ≤ C/(1+|z.im|)^2) :
    Integrable (fun t : ℝ => F ((r:ℂ)+Complex.I*(t:ℂ))) := by
  have hc : Continuous (fun t : ℝ => F ((r:ℂ)+Complex.I*(t:ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (ha _ (by simp)).continuousAt.comp
      (f := fun u : ℝ => (r:ℂ)+Complex.I*(u:ℂ)) (by fun_prop)
  refine (weight_integrable.const_mul C).mono' hc.aestronglyMeasurable <|
    Eventually.of_forall fun t => ?_
  simpa [div_eq_mul_inv] using hb ((r:ℂ)+Complex.I*(t:ℂ)) (by simp)

theorem shift {σ b C : ℝ} {F : ℂ → ℂ} (hσ : σ ≤ b)
    (ha : ∀ z : ℂ, σ ≤ z.re → z.re ≤ b → AnalyticAt ℂ F z)
    (hb : ∀ z : ℂ, σ ≤ z.re → z.re ≤ b → ‖F z‖ ≤ C/(1+|z.im|)^2) :
    (∫ t : ℝ, F ((σ:ℂ)+Complex.I*(t:ℂ))) =
      ∫ t : ℝ, F ((b:ℂ)+Complex.I*(t:ℂ)) := by
  let H (s : ℝ) := ∫ x : ℝ in σ..b, F ((x:ℂ)+(s:ℂ)*Complex.I)
  let V (r T : ℝ) := ∫ t : ℝ in -T..T, F ((r:ℂ)+Complex.I*(t:ℂ))
  let L (r : ℝ) := ∫ t : ℝ, F ((r:ℂ)+Complex.I*(t:ℂ))
  have hV (r : ℝ) (h₁ : σ ≤ r) (h₂ : r ≤ b) : Tendsto (V r) atTop (𝓝 (L r)) := by
    have hi : Integrable (fun t : ℝ => F ((r:ℂ)+Complex.I*(t:ℂ))) :=
      vertical_integrable (C := C)
        (fun z hz => ha z (by rwa [hz]) (by rwa [hz]))
        (fun z hz => hb z (by rwa [hz]) (by rwa [hz]))
    exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hH (s : ℝ → ℝ) (hs : ∀ t, |s t| = |t|) :
      Tendsto (fun t => H (s t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => C/(1+|t|)^2 * |b-σ|) (fun t => ?_) ?_
    · refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro x hx
      rw [uIoc_of_le hσ] at hx
      simpa [hs] using hb ((x:ℂ)+(s t:ℂ)*Complex.I)
        (by simpa using hx.1.le) (by simpa using hx.2)
    · have hden : Tendsto (fun t : ℝ => (1+|t|)^2) atTop atTop :=
        (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
          (tendsto_atTop_add_const_left atTop 1 tendsto_abs_atTop_atTop)
      simpa using ((tendsto_const_nhds (x := C)).div_atTop hden).mul_const |b-σ|
  have hrect (T : ℝ) :
      H (-T) - H T + Complex.I * V b T - Complex.I * V σ T = 0 := by
    have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (⟨σ, -T⟩ : ℂ) (⟨b,T⟩ : ℂ) (by
        intro z hz
        have hx : z.re ∈ uIcc σ b := (Complex.mem_reProdIm.mp hz).1
        rw [uIcc_of_le hσ] at hx
        exact (ha z hx.1 hx.2).differentiableAt.differentiableWithinAt)
    simpa only [H, V, smul_eq_mul, mul_comm Complex.I] using hr
  have hl := (((hH Neg.neg abs_neg).sub (hH id (fun _ => rfl))).add
    ((hV b hσ le_rfl).const_mul Complex.I)).sub ((hV σ le_rfl hσ).const_mul Complex.I)
  have h := tendsto_nhds_unique_of_eventuallyEq hl (tendsto_const_nhds (x := (0:ℂ)))
    (Eventually.of_forall hrect)
  rw [sub_self, zero_add, sub_eq_zero] at h
  exact (mul_left_cancel₀ Complex.I_ne_zero h).symm

end P053Contour

namespace P053Contour

/-- The norm estimate does not need analyticity. -/
theorem vertical_bound {r C : ℝ} {F : ℂ → ℂ}
    (hb : ∀ z : ℂ, z.re = r → ‖F z‖ ≤ C/(1+|z.im|)^2) :
    ‖∫ t : ℝ, F ((r:ℂ)+Complex.I*(t:ℂ))‖ ≤ C * ∫ t : ℝ, ((1+|t|)^2)⁻¹ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (weight_integrable.const_mul C) <|
    Eventually.of_forall fun t => ?_
  simpa [div_eq_mul_inv] using hb ((r:ℂ)+Complex.I*(t:ℂ)) (by simp)

/-- The power in the smooth transform absorbs both the polynomial growth
and an integrable reserve of order two. -/
theorem product_bound {A B C X : ℝ} {N : ℕ} {D M : ℂ → ℂ} {z : ℂ}
    (hB : 0 ≤ B) (hC : 0 < C) (hX : 0 < X) (hN : A + 2 ≤ (N:ℝ))
    (hD : ‖D z‖ ≤ B*(1+|z.im|)^A) (hM : ‖M z‖ ≤ C/(1+|z.im|)^N) :
    ‖D z * M z * (X:ℂ)^z‖ ≤ B*C*X^z.re / (1+|z.im|)^2 := by
  let q := 1 + |z.im|
  have hq : 1 ≤ q := le_add_of_nonneg_right (abs_nonneg _)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp : 0 < q^A := Real.rpow_pos_of_pos hq0 A
  have hqn : q^A * q^2 ≤ q^N := by
    simpa only [Real.rpow_natCast, Real.rpow_add hq0, Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hq hN
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  calc
    _ ≤ (B*q^A) * (C/(q^A*q^2)) * X^z.re := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hD (hM.trans (div_le_div_of_nonneg_left hC.le (by positivity) hqn))
          (norm_nonneg _) (mul_nonneg hB hp.le)) (Real.rpow_nonneg hX.le _)
    _ = B*C*X^z.re/q^2 := by field_simp

theorem power_analytic {X : ℝ} (hX : 0 < X) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => (X:ℂ)^w) z := by
  have hX0 : (X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hX0]
  exact (analyticAt_const.fun_mul analyticAt_id).cexp

/-- Transfer the right line to the left. The strip bound needs only fixed-X
uniformity, whereas the final left-line constant is chosen before X. -/
theorem transfer {σ A B : ℝ} {D M : ℂ → ℂ}
    (hσ : σ ≤ 2) (hB : 0 ≤ B)
    (hD : ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → AnalyticAt ℂ D z ∧ ‖D z‖ ≤ B*(1+|z.im|)^A)
    (ha : ∀ z : ℂ, AnalyticAt ℂ M z)
    (hd : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → ‖M z‖ ≤ C/(1+|z.im|)^N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      let G := fun (r t : ℝ) =>
        let z := (r:ℂ)+Complex.I*(t:ℂ)
        D z * M z * (X:ℂ)^z
      Integrable (G σ) ∧ (∫ t, G σ t) = (∫ t, G 2 t) ∧
        ‖(∫ t, G σ t)/(2*(Real.pi:ℂ))‖ ≤ C*X^σ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (A + 2)
  obtain ⟨C,hC,hm⟩ := hd N
  let J := ∫ t : ℝ, ((1+|t|)^2)⁻¹
  let K := B*C*J / ‖2*(Real.pi:ℂ)‖
  refine ⟨|K|+1, by positivity, ?_⟩
  intro X hX
  have hx : 0 < X := zero_lt_one.trans_le hX
  let F := fun z : ℂ => D z * M z * (X:ℂ)^z
  have hFa (z : ℂ) (hz : σ ≤ z.re) (hz' : z.re ≤ 2) : AnalyticAt ℂ F z :=
    (((hD z hz hz').1).fun_mul (ha z)).fun_mul (power_analytic hx z)
  have hFb (z : ℂ) (hz : σ ≤ z.re) (hz' : z.re ≤ 2) :
      ‖F z‖ ≤ B*C*X^z.re/(1+|z.im|)^2 :=
    product_bound (D:=D) (M:=M) (z:=z) hB hC hx hN.le (hD z hz hz').2 (hm z hz hz')
  have hleft (z : ℂ) (hz : z.re = σ) : ‖F z‖ ≤ B*C*X^σ/(1+|z.im|)^2 := by
    simpa only [hz] using hFb z hz.symm.le (hz.le.trans hσ)
  have hstrip (z : ℂ) (hz : σ ≤ z.re) (hz' : z.re ≤ 2) :
      ‖F z‖ ≤ B*C*X^(2:ℝ)/(1+|z.im|)^2 := by
    exact (hFb z hz hz').trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hz')
        (mul_nonneg hB hC.le)) (sq_nonneg _)
  refine ⟨vertical_integrable (F:=F) (r:=σ) (C:=B*C*X^σ) (fun z hz => hFa z hz.symm.le (hz.le.trans hσ)) hleft,
    shift (F:=F) hσ hFa hstrip, ?_⟩
  rw [norm_div]
  calc
    _ ≤ B*C*X^σ*J / ‖2*(Real.pi:ℂ)‖ :=
      div_le_div_of_nonneg_right (vertical_bound (F:=F) (r:=σ) hleft) (norm_nonneg _)
    _ = K*X^σ := by unfold K; rw [div_mul_eq_mul_div, mul_right_comm (B*C) J]
    _ ≤ (|K|+1)*X^σ := mul_le_mul_of_nonneg_right
      ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) (Real.rpow_nonneg hx.le σ)

theorem conclude {σ A B : ℝ} {a : ℕ → ℂ} {D M : ℂ → ℂ} {W : ℝ → ℂ}
    (hσ : σ ≤ 2) (hB : 0 ≤ B)
    (hD : ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → AnalyticAt ℂ D z ∧ ‖D z‖ ≤ B*(1+|z.im|)^A)
    (ha : ∀ z : ℂ, AnalyticAt ℂ M z)
    (hd : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → ‖M z‖ ≤ C/(1+|z.im|)^N)
    (hR : ∀ X : ℝ, 1 ≤ X →
      let g := fun t : ℝ =>
        let z := (2:ℂ)+Complex.I*(t:ℂ)
        D z * M z * (X:ℂ)^z
      let f : ℕ → ℂ := fun n => a (n+1)*W (((n+1:ℕ):ℝ)/X)
      Summable f ∧ (∑' n, f n) = (∫ t : ℝ, g t)/(2*(Real.pi:ℂ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      let g : ℝ → ℂ := fun t =>
        let z := (σ:ℂ)+Complex.I*(t:ℂ)
        D z * M z * (X:ℂ)^z
      let f : ℕ → ℂ := fun n => a (n+1)*W (((n+1:ℕ):ℝ)/X)
      Integrable g ∧ Summable f ∧
        (∑' n, f n) = (∫ t : ℝ, g t)/(2*(Real.pi:ℂ)) ∧ ‖∑' n, f n‖ ≤ C*X^σ := by
  obtain ⟨C,hC,h⟩ := transfer hσ hB hD ha hd
  refine ⟨C,hC,?_⟩
  intro X hX
  obtain ⟨hi,he,hb⟩ := h X hX
  obtain ⟨hs,hr⟩ := hR X hX
  norm_num only [Complex.ofReal_ofNat] at he
  have hsum := hr.trans (congrArg (fun u : ℂ => u/(2*(Real.pi:ℂ))) he.symm)
  exact ⟨hi, hs, hsum, (congrArg norm hsum).le.trans hb⟩

end P053Contour

theorem Conjectures.TriangleLogSaving.P053V2 : ∀ (σ A B : ℝ) (a : ℕ → ℂ) (D : ℂ → ℂ) (W : ℝ → ℂ),
  0 < σ → σ < 1/2 → 0 ≤ A → 0 ≤ B →
  Summable (fun n : ℕ => ‖a (n+1)‖ / (((n+1:ℕ):ℝ)^2)) →
  (∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → AnalyticAt ℂ D z ∧ ‖D z‖ ≤ B*(1+|z.im|)^A) →
  (∀ z : ℂ, z.re = 2 → D z = ∑' n : ℕ, a (n+1) * ((n+1:ℕ):ℂ)^(-z)) →
  (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, x ∉ Set.Icc (1:ℝ) 2 → W x = 0) →
  let MW : ℂ → ℂ := fun z => ∫ x in (1:ℝ)..2, W x * (x:ℂ)^(z-1)
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    let g : ℝ → ℂ := fun t =>
      let z := (σ:ℂ)+Complex.I*(t:ℂ)
      D z * MW z * (X:ℂ)^z
    let f : ℕ → ℂ := fun n => a (n+1)*W (((n+1:ℕ):ℝ)/X)
    MeasureTheory.Integrable g ∧ Summable f ∧
      (∑' n, f n) = (∫ t : ℝ, g t)/(2*(Real.pi:ℂ)) ∧ ‖∑' n, f n‖ ≤ C*X^σ := by
  intro σ A B a D W hσ hσhalf _hA hB hCoeff hD hSeries hW hS
  dsimp only
  refine P053Contour.conclude (a := a) (W := W) (M := P053Window.mw W)
    (by linarith) hB hD
    (P053Window.mw_analytic (hW 0).continuous hS) (P053Window.mw_decay hσ hW hS) ?_
  intro X hX
  have hs := P053Right.right_hasSum a D W hCoeff hSeries hW hS X hX
  exact ⟨hs.summable, hs.tsum_eq⟩
