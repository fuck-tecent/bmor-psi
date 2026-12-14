import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Arith/Prime/Tauberian.lean -/
section

/- # A Tauberian lemma by Fourier testing

We will already have a Chebyshev bound, so use an elementary version
for bounded functions `f`. If the Laplace transform extends continuously
to the closed right half-plane, convolutions against kernels with compact
Fourier support (and some regularity) tend to zero. Use a nonnegative
kernel and the slow decrease hypothesis to conclude. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

open Filter MeasureTheory FourierTransform
open scoped Topology ComplexConjugate SchwartzMap

/- ### Kernel -/

structure Pair where
  K : ℝ → ℝ
  g : ℝ → ℂ
  nn (t) : 0 ≤ K t
  int : Integrable K
  pos : 0 < ∫ t, K t
  cts : Continuous g
  cpt : HasCompactSupport g
  fourier (t) : 𝓕 g t = K t

theorem kernel : Nonempty Pair := by
  obtain ⟨b, _, bp, bc, br, b0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0 : ℝ)) univ_mem
  have cp := bp.comp_left Complex.ofReal_zero
  let h := cp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bc)
  have hp : HasCompactSupport (⇑h) := cp
  have hh (x) : h x = b x := rfl
  let j := fun x => h (-x)
  have jp : HasCompactSupport j := hp.comp_homeomorph (Homeomorph.neg ℝ)
  have jc : Continuous j := h.continuous.comp continuous_neg
  have ji : Integrable j := jc.integrable_of_hasCompactSupport jp
  have fj (t) : 𝓕 j t = conj (𝓕 (⇑h) t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self, ← integral_conj]
    simp [j, hh, smul_eq_mul, ← Complex.exp_conj, map_ofNat]
  let K (t) := ‖(𝓕 h) t‖ ^ 2
  have nn t : 0 ≤ K t := sq_nonneg _
  have hi : Integrable K := ((𝓕 h).memLp _ volume).integrable_norm_pow (by norm_num)

  refine ⟨K, convolution (⇑h) j (ContinuousLinearMap.mul ℂ ℂ) volume, nn, hi, ?_,
    jp.continuous_convolution_right _ h.integrable.locallyIntegrable jc,
    hp.convolution _ jp, ?_⟩
  · apply integral_pos_of_integrable_nonneg_nonzero ((𝓕 h).continuous.norm.pow 2) hi nn (x := 0)
    have hb : 0 < ∫ t, b t := integral_pos_of_integrable_nonneg_nonzero bc.continuous
      (bc.continuous.integrable_of_hasCompactSupport bp)
      (fun t => (br ⟨t, rfl⟩).1) (x := 0) (by rw [b0]; simp)
    have : (𝓕 h) 0 = ((∫ t, b t : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp [hh, integral_complex_ofReal]
    simp [K, this, hb.ne']
  · intro t
    rw [Real.fourier_mul_convolution_eq h.integrable ji, fj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl

/- ### Abel limit -/

theorem swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ y, f y * 𝓕 g y := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg)

structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  cts : ContinuousOn L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re →
    L s = ∫ t : ℝ, Complex.exp (-s * t) * f t

variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)

def damp (f : ℝ → ℝ) (ε t : ℝ) := Complex.exp (-(ε:ℂ) * t) * f t

def z (ε c y : ℝ) : ℂ := ε + 2 * Real.pi * Complex.I * (y / c : ℝ)

theorem z_cts (c : ℝ) : Continuous (fun p : ℝ × ℝ => z p.1 c p.2) := by
  unfold z
  fun_prop

theorem z_re (ε c y) : (z ε c y).re = ε := by simp [z, Complex.div_re]

namespace Data
include d

theorem Bnn : 0 ≤ B := (abs_nonneg _).trans (d.bound 0)

theorem damp_norm {ε} (h : 0 ≤ ε) (t : ℝ) : ‖damp f ε t‖ ≤ B := by
  by_cases ht : t < 0
  · simpa [damp, d.neg t ht] using d.Bnn
  rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (d.bound t)
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (not_lt.mp ht)

theorem damp_meas (ε) : Measurable (damp f ε) := by
  unfold damp
  have := d.meas
  fun_prop

theorem damp_int {ε} (h : 0 < ε) : Integrable (damp f ε) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) (-1)).integrable_indicator
    measurableSet_Ioi
  apply (hi.mul_const B).mono' (d.damp_meas _).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : -1 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (d.bound t) (Real.exp_pos (-ε*t)).le
  · simp [damp, d.neg t (by linarith), ht]

set_option maxHeartbeats 1600000 in
theorem transformed {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x y : ℝ) :
    𝓕 (fun t => damp f ε (x + c * t)) y =
    Complex.exp ((↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I) *
      ((|c⁻¹|:ℝ) • L (z ε c y)) := by
  rw [d.laplace _ (by rwa [z_re]), ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_mul_left, ← integral_const_mul,
    Real.fourier_real_eq_integral_exp_smul]
  congr with t
  rw [damp, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  suffices (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I + -(ε:ℂ) * ↑(x+c*t) =
      (↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I + -z ε c y * ↑(x+c*t) by rw [this]
  unfold z
  push_cast
  have : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

variable (p : Pair)

theorem prelimit {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x : ℝ) :
    ∫ t, (p.K t : ℂ) * damp f ε (x + c*t) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [← p.fourier]
  rw [swap (p.cts.integrable_of_hasCompactSupport p.cpt)
    (((d.damp_int h).comp_add_left x).comp_mul_left' hc)]
  congr with y
  rw [d.transformed h hc, smul_eq_mul, mul_left_comm]

theorem limit {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z 0 c y))) (-(x/c)) := by
  have hl : Tendsto (fun ε => ∫ t, (p.K t : ℂ) * damp f ε (x + c*t))
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => p.K t * B)
    · exact Eventually.of_forall fun ε => (p.int.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        ((d.damp_meas ε).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε h
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left (d.damp_norm (le_of_lt h) _) (p.nn t)
    · exact p.int.mul_const B
    · filter_upwards with t
      have : ContinuousWithinAt (fun ε => (p.K t : ℂ) * damp f ε (x+c*t)) (Set.Ioi 0) 0 := by
        unfold damp
        fun_prop
      simpa [ContinuousWithinAt, damp] using this

  have hr : ContinuousOn
      (fun ε => 𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c))) (Set.Ici 0) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    apply continuousOn_integral_of_compact_support p.cpt
    · have hc' : ContinuousOn (fun w : ℝ × ℝ => L (z w.1 c w.2))
          (Set.Ici 0 ×ˢ Set.univ) := d.cts.comp' (z_cts c).continuousOn fun _ hw =>
            Set.mem_ofPred.mpr (by rw [z_re]; exact hw.1)
      have ce : Continuous (fun w : ℝ × ℝ =>
          Complex.exp ((↑(-2 * Real.pi * w.2 * (-(x/c))) : ℂ) * Complex.I)) := by fun_prop
      exact ce.continuousOn.smul ((p.cts.comp continuous_snd).continuousOn.mul
        ((continuousOn_const (c := |c⁻¹|)).smul hc'))
    · intro ε t _ ht
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, smul_zero]
  apply tendsto_nhds_unique hl
  apply ((hr 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (d.prelimit p h hc x).symm

def test (p : Pair) (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t, p.K t * f (x + c*t)

theorem tendsto_test {c : ℝ} (hc : 0 < c) :
    Tendsto (test p f c) atTop (𝓝 0) := by
  have : Tendsto (fun x => (test p f c x : ℂ)) atTop (𝓝 0) := by
    simp_rw [test, d.limit p hc.ne']
    exact (Real.zero_at_infty_fourier _).comp <| Tendsto.mono_right
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc)) atBot_le_cocompact
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp this

theorem int_test (c x : ℝ) :
    Integrable (fun t => p.K t * f (x + c*t)) := by
  refine (p.int.mul_const B).mono'
    (p.int.aestronglyMeasurable.mul (d.meas.comp (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
  exact mul_le_mul_of_nonneg_left (d.bound _) (p.nn t)

/- ### Unsmoothing -/

theorem visits {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : ℝ) (hs : |s| = 1) :
    ∀ᶠ x in atTop, ∃ y : ℝ, |y - x| < δ ∧ s * f y < ε := by
  obtain ⟨p⟩ := kernel
  let w (c t : ℝ) := if |c*t| < δ then ε else -B
  have wm c : Measurable (w c) := by
    unfold w
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hm c : AEStronglyMeasurable (fun t => p.K t * w c t) volume :=
    p.int.aestronglyMeasurable.mul (wm c).aestronglyMeasurable
  have hb c t : ‖p.K t * w c t‖ ≤ p.K t * (ε + B) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
    apply mul_le_mul_of_nonneg_left _ (p.nn t)
    unfold w
    rw [abs_le]
    split <;> constructor <;> linarith [d.Bnn]
  have ht : Tendsto (fun c => ∫ t, p.K t * w c t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t) * ε)) := by
    rw [← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hm)
      (Eventually.of_forall fun c => Eventually.of_forall (hb c))
      (p.int.mul_const _)

    filter_upwards with t
    have hw : Tendsto (fun c => |c*t|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have tt : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tt.mul_const t).abs
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (gt_mem_nhds hδ)] with c (hc : |c*t| < δ)
    simp only [w, ite_eq_left hc]
  obtain ⟨c,hpos,hc⟩ := ((ht.eventually (lt_mem_nhds (mul_pos p.pos hε))).and self_mem_nhdsWithin).exists
  have htt : Tendsto (fun x => s * test p f c x) atTop (𝓝 0) := by
    simpa using (d.tendsto_test p hc).const_mul s
  filter_upwards [htt.eventually (gt_mem_nhds hpos)] with x hx
  by_contra! h
  apply not_le.mpr hx
  rw [test, ← integral_const_mul]
  apply integral_mono
    ((p.int.mul_const _).mono' (hm c) (Eventually.of_forall (hb c)))
    ((d.int_test p c x).const_mul _)
  intro t
  dsimp only
  rw [mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ (p.nn t)
  unfold w
  split
  · exact h _ (by rwa [add_sub_cancel_left])
  · apply (abs_le.mp ?_).1
    simpa [abs_mul, hs] using d.bound (x+c*t)

end Data

theorem tendsto_of_slowDecrease
    (meas : Measurable f)
    (bound : ∀ t, |f t| ≤ B)
    (neg : ∀ t, t < 0 → f t = 0)
    (cts : ContinuousOn L {s | 0 ≤ s.re})
    (laplace : ∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t)
    (slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε) :
    Tendsto f atTop (𝓝 0) := by
  have d : Data f B L := ⟨meas, bound, neg, cts, laplace⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := slow _ (half_pos hε)
  have v := d.visits (half_pos hδ) (half_pos hε)
  filter_upwards [eventually_ge_atTop δ,
    (tendsto_atTop_add_const_right atTop (δ/2) tendsto_id).eventually (v 1 (by simp)),
    (tendsto_atTop_add_const_right atTop (-(δ/2)) tendsto_id).eventually (v (-1) (by simp))]
    with x hx h₁ h₂
  obtain ⟨y,hxy,hy⟩ := h₁
  obtain ⟨z,hxz,hz⟩ := h₂
  simp only [id_eq, abs_lt] at hxy hxz
  rw [Real.dist_0_eq_abs, abs_lt]
  constructor
  · linarith [h z x (by linarith) (by linarith) (by linarith)]
  · linarith [h x y (by linarith) (by linarith) (by linarith)]

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter MeasureTheory
open scoped Topology
open Real (log exp)

def primes (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype _

theorem mem_primes {p : Nat.Primes} {n} : p ∈ primes n ↔ p.val ≤ n := by
  rw [primes]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

/- The boundary hypothesis for bounded weight `m`. -/
def Boundary (m : Nat.Primes → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun p : Nat.Primes =>
      (m p * log p.val : ℝ) * Complex.exp (-s * log p.val)) (F s + 1 / (s - 1))

namespace Tauberian

theorem val_primes (n : ℕ) :
    (primes n).map (Function.Embedding.subtype _) = n.primesLE := by
  ext p
  erw [Nat.mem_primesLE, Finset.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mem_primes.mp hq, q.prop⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨⟨p,hp'⟩,mem_primes.mpr hp,rfl⟩

theorem cheb_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primes ⌊x⌋₊, log p.val := by
  erw [Chebyshev.theta_eq_sum_primesLE, ← val_primes, Finset.sum_map]
  rfl

theorem card_primes (n : ℕ) : (primes n).card = n.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← val_primes]
  exact (Finset.card_map _).symm

theorem log_nn (p : Nat.Primes) : 0 ≤ log p.val := Real.log_nonneg (by
  exact_mod_cast p.prop.pos)

def theta (m : Nat.Primes → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ primes ⌊x⌋₊, m p * log p.val

structure Weight (m : Nat.Primes → ℝ) (C : ℝ) : Prop where
  nn (p) : 0 ≤ m p
  bound (p) : m p ≤ C
  c : 0 ≤ C

namespace Weight
variable {m : Nat.Primes → ℝ} {C : ℝ} (w : Weight m C)
include w

theorem summand_nn (p) : 0 ≤ m p * log p.val := mul_nonneg (w.nn p) (log_nn p)

theorem theta_nn (x) : 0 ≤ theta m x := Finset.sum_nonneg fun _ _ => w.summand_nn _

theorem theta_mono : Monotone (theta m) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans (Nat.floor_mono hxy)))
    (fun _ _ _ => w.summand_nn _)

theorem theta_le {x} (hx : 0 ≤ x) : theta m x ≤ C * log 4 * x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx) w.c)
  rw [cheb_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (w.bound _) (log_nn _)

def g (m : Nat.Primes → ℝ) (t : ℝ) := theta m (exp t) * exp (-t)
def error (m : Nat.Primes → ℝ) (t : ℝ) :=
  g m t - (Set.Ici (0:ℝ)).indicator (fun _ => 1) t

omit w in
theorem cutoff {p : Nat.Primes} {t} : p ∈ primes ⌊exp t⌋₊ ↔ log p.val ≤ t := by
  rw [mem_primes, Nat.le_floor_iff (Real.exp_pos t).le,
    Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.prop.pos)]

omit w in
theorem negative {t} (ht : t < 0) : error m t = 0 := by
  have h : theta m (exp t) = 0 := Finset.sum_eq_zero fun p hp =>
    (not_le.mpr ht ((log_nn p).trans (cutoff.mp hp))).elim
  simp [error, g, h, ht.not_ge]

theorem g_nn (t) : 0 ≤ g m t := mul_nonneg (w.theta_nn _) (Real.exp_pos _).le

theorem g_le (t) : g m t ≤ C * log 4 := by
  rw [g, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact w.theta_le (Real.exp_pos _).le

theorem upper_nn : 0 ≤ C * log 4 := (w.g_nn 0).trans (w.g_le 0)

theorem error_bound (t) : |error m t| ≤ C * log 4 + 1 := by
  rw [error, Set.indicator, abs_le]
  split <;> constructor <;> linarith [w.g_nn t, w.g_le t]

theorem error_meas : Measurable (error m) :=
  ((w.theta_mono.measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_id.neg)).sub
      (measurable_const.indicator measurableSet_Ici)

theorem slow (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ x + δ → error m x ≤ error m y + ε := by
  have : ContinuousWithinAt (fun δ => C * log 4 * (exp δ - 1)) (Set.Ioi 0) 0 := by fun_prop
  obtain ⟨δ,hδ,hh⟩ := ((eventually_mem_nhdsWithin).and (this.tendsto.eventually
    (gt_mem_nhds (show C * log 4 * (exp 0 - 1) < ε by simpa)))).exists
  change C * log 4 * (exp δ - 1) < ε at hh
  refine ⟨δ,hδ,fun x y hx hxy hyd => ?_⟩
  have hb : g m x ≤ g m y * exp δ := by
    rw [g, g, mul_assoc, ← Real.exp_add]
    exact mul_le_mul (w.theta_mono (Real.exp_le_exp.mpr hxy)) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (w.theta_nn _)
  simp [error, hx, hx.trans hxy]
  have h := mul_le_mul_of_nonneg_right (w.g_le y)
    (sub_nonneg.mpr (Real.one_le_exp (show 0 < δ from hδ).le))
  linarith

def cut (m : Nat.Primes → ℝ) (S : Finset Nat.Primes) := (S : Set Nat.Primes).indicator m

theorem cut_weight (S) : Weight (cut m S) C := by
  refine ⟨fun p => ?_, fun p => ?_, w.c⟩
  · rw [cut, Set.indicator]; split
    · exact w.nn p
    · exact le_rfl
  rw [cut, Set.indicator]; split
  · exact w.bound p
  · exact w.c

def ray (s : ℂ) (a : ℝ) : ℝ → ℂ :=
  (Set.Ici a).indicator (fun t => Complex.exp (-s * t))

omit w in
theorem ray_int {s : ℂ} (hs : 0 < s.re) (a) : Integrable (ray s a) :=
  IntegrableOn.integrable_indicator
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) a)) measurableSet_Ici

omit w in
theorem integral_ray {s : ℂ} (hs : 0 < s.re) (a) :
    ∫ t, ray s a t = Complex.exp (-s * a) / s := by
  rw [ray, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa), neg_div_neg_eq]

omit w in
theorem cut_theta (S) (t) :
    theta (cut m S) (exp t) =
    ∑ p ∈ S, if log p.val ≤ t then m p * log p.val else 0 := by

  simp only [theta, cut, Set.indicator, Finset.mem_coe, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext
  simp [cutoff, and_comm]

omit w in
theorem cut_error (S) (s : ℂ) (t : ℝ) :
    Complex.exp (-s * t) * error (cut m S) t =
    ∑ p ∈ S, (m p * log p.val : ℝ) * ray (s+1) (log p.val) t - ray s 0 t := by
  rw [error, g, cut_theta, Complex.ofReal_sub, mul_sub]
  congr 1
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : log p.val ≤ t
    · rw [ite_eq_left h, ray, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      rw [show -(s+1) * (t:ℂ) = -s*t + ↑(-t) by push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
      ring
    · simp [h, ray]
  · by_cases h : 0 ≤ t <;> simp [ray,h]

omit w in
theorem cut_integral (S) {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t =
    (∑ p ∈ S, (m p * log p.val : ℝ) * Complex.exp (-(s+1) * log p.val)) / (s+1) - 1 / s := by
  have hp : 0 < (s+1).re := by simp; linarith
  simp_rw [cut_error]
  rw [integral_sub _ (ray_int hs _), integral_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)]
  · simp_rw [integral_const_mul, integral_ray hp, integral_ray hs, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp
  · exact integrable_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)

theorem integral_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun S => ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t)
      atTop (𝓝 (∫ t : ℝ, Complex.exp (-s * t) * error m t)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖ray s 0 t‖ * (C * log 4 + 1))
  · filter_upwards with S
    apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp (w.cut_weight S).error_meas)
  · filter_upwards with S
    filter_upwards with t
    by_cases h : 0 ≤ t
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ray,
        Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      exact mul_le_mul_of_nonneg_left ((w.cut_weight S).error_bound _) (norm_nonneg _)
    · simp [negative (lt_of_not_ge h), ray, h]
  · exact (ray_int hs _).norm.mul_const _
  · filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (primes ⌊exp t⌋₊)] with S hS
    have : theta (cut m S) (exp t) = theta m (exp t) :=
      Finset.sum_congr rfl fun p hp => by
        rw [cut, Set.indicator_of_mem (show p ∈ (S : Set Nat.Primes) from hS hp)]
    simp [error, g, this]

theorem error_tendsto (h : Boundary m) : Tendsto (error m) atTop (𝓝 0) := by
  obtain ⟨F,hF,hS⟩ := h
  have hr {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ (s+1).re := by simpa
  have hn {s : ℂ} (hs : 0 ≤ s.re) : s+1 ≠ 0 := by
    have := hr hs
    intro e
    norm_num [e] at this
  let L (s : ℂ) := (F (s+1) - 1) / (s+1)
  refine tendsto_of_slowDecrease (L := L) w.error_meas w.error_bound (fun _ => negative)
    ?_ ?_ w.slow
  · exact ((hF.comp' (continuousOn_id.add continuousOn_const)
      (fun _ hs => hr hs)).sub continuousOn_const).div
        (continuousOn_id.add continuousOn_const) (fun _ hs => hn hs)
  intro s hs
  have hl := w.integral_limit hs
  simp_rw [cut_integral _ hs] at hl
  refine tendsto_nhds_unique ?_ hl
  have nz := hn hs.le
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  rw [show L s = (F (s+1) + 1/(s+1-1))/(s+1) - 1/s by
    unfold L; rw [add_sub_cancel_right]; field_simp; ring]
  exact (Tendsto.div_const (hS (s+1) (by simpa)) _).sub_const _

theorem theta_tendsto (h : Boundary m) :
    Tendsto (fun x => theta m x / x) atTop (𝓝 1) := by
  have hl := ((w.error_tendsto h).comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [error, g, div_eq_mul_inv, Real.log_nonneg hx,
    Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hx)]

def diff (m : Nat.Primes → ℝ) (x : ℝ) :=
  (∑ p ∈ primes ⌊x⌋₊, m p) * log x - theta m x

omit w in
theorem diff_unit :
    Tendsto (fun x => diff (fun _ => 1) x / x) atTop (𝓝 0) := by
  apply Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hp : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  simp [diff, theta, card_primes, ← cheb_eq]
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp
  ring

theorem diff_tendsto :
    Tendsto (fun x => diff m x / x) atTop (𝓝 0) := by
  have he (m' : Nat.Primes → ℝ) x :
      diff m' x = ∑ p ∈ primes ⌊x⌋₊, m' p * (log x - log p.val) := by
    simp [diff, theta, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hp {x : ℝ} (hx : 0 ≤ x) {p} (hp : p ∈ primes ⌊x⌋₊) :
      0 ≤ log x - log p.val :=
    sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr p.prop.pos)
      ((Nat.le_floor_iff hx).mp (mem_primes.mp hp)))
  have h := diff_unit.const_mul C
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he]
    exact div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (w.nn _) (hp hx h)) hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he, he, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hx
    apply Finset.sum_le_sum
    intro p h
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (w.bound _) (hp hx h)

end Tauberian.Weight

/- Normalization chosen so no prior rational prime number theorem needed. -/
def HasMean (m : Nat.Primes → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log n / n * ∑ p ∈ primes n, m p) atTop (𝓝 a)

/- Tauberian criterion for bounded nonnegative rational-prime weights. -/
theorem Boundary.hasMean {m : Nat.Primes → ℝ} {C : ℝ} (h : Boundary m)
    (nn : ∀ p, 0 ≤ m p) (bound : ∀ p, m p ≤ C) :
    HasMean m 1 := by
  have w : Tauberian.Weight m C := ⟨nn, bound, (nn ⟨2,Nat.prime_two⟩).trans (bound _)⟩
  have hl := ((w.theta_tendsto h).add w.diff_tendsto).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Tauberian.Weight.diff, Nat.floor_natCast]
  ring

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT

end

end

/- OAI/NumberTheory/Transcendence/Arith/Prime/Summable.lean -/
section

/- # Convergence over prime ideals -/

section
open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)

end OAI.NumberTheory.Transcendence.Arith

end

end

/- OAI/NumberTheory/Transcendence/Arith/Prime/Density.lean -/
section

/- # Dirichlet density for finite families of Hecke characters

Using `Thesis.LTheory` (meromorphic continuation; order at 1), we compute
Dirichlet densities of primes (= finite places) with prescribed values of
a finite subgroup of Hecke characters. Used for the upper bound on norm
index (CFT) and topological density of Frobenius elements.

* `HasMean`: Dirichlet mean over primes of a number field.
* `hasMean_euler`: the mean of a Hecke character is zero unless trivial.
* `orthogonality`: the density theorem.
* One can freely delete the primes of absolute local degree > 1
  (`HasMean.degreeOne`). -/

section
noncomputable section

open Filter Topology Set NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith.PrimeDensity

open CFT

universe u
variable {K : Type u} [Field K] [NumberField K]

/- Weight in Dirichlet sums. -/
def weight (s : ℝ) (v : FinPlace K) : ℝ :=
  (v.asIdeal.absNorm : ℝ) ^ (-s)

/- Dirichlet mean value over primes. -/
structure HasMean (f : FinPlace K → ℂ) (x : ℂ) : Prop where
  summable {s : ℝ} : 1 < s → Summable (fun v => f v * weight s v)
  tendsto : Tendsto (fun s => (∑' v, f v * weight s v) / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 x)

lemma summable_weight {s : ℝ} (hs : 1 < s) :
    Summable (weight (K := K) s) :=
  FinPlace.summable_absNorm K hs

private lemma q_ge (v : FinPlace K) : 2 ≤ (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v : 1 < v.asIdeal.absNorm)

private lemma q_pos (v : FinPlace K) : 0 < (v.asIdeal.absNorm : ℝ) :=
  lt_of_lt_of_le (by norm_num) (q_ge v)

lemma weight_pos (s : ℝ) (v : FinPlace K) : 0 < weight s v :=
  Real.rpow_pos_of_pos (q_pos v) _

lemma weight_anti (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    weight s v ≤ weight t v :=
  Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v)) (neg_le_neg h)

private lemma weight_cont (v : FinPlace K) :
    Continuous (weight · v) :=
  continuous_const.rpow continuous_id'.neg (fun _ => Or.inl (q_pos v).ne')

namespace HasMean

variable {f g : FinPlace K → ℂ} {x y : ℂ}

lemma unique (hf : HasMean f x) (hg : HasMean f y) : x = y :=
  tendsto_nhds_unique hf.tendsto hg.tendsto

lemma zero : HasMean (fun _ : FinPlace K => (0 : ℂ)) 0 := by
  constructor
  · simp
  · simp

lemma add (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun v => f v + g v) (x + y) := by
  constructor
  · intro s hs
    simp_rw [add_mul]
    exact (hf.summable hs).add (hg.summable hs)
  · refine (hf.tendsto.add hg.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp_rw [add_mul, (hf.summable hs).tsum_add (hg.summable hs), add_div]

lemma const_mul (hf : HasMean f x) (c : ℂ) :
    HasMean (fun v => c * f v) (c * x) := by
  constructor
  · intro s hs
    simp_rw [mul_assoc]
    exact (hf.summable hs).mul_left _
  · simpa only [mul_assoc, tsum_mul_left, mul_div_assoc] using hf.tendsto.const_mul c

lemma sum {ι : Type*} (t : Finset ι)
    {F : ι → FinPlace K → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ t, HasMean (F i) (L i)) :
    HasMean (fun v => ∑ i ∈ t, F i v) (∑ i ∈ t, L i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (zero (K := K))
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end HasMean

private lemma approach_one : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma scale_tendsto : Tendsto (fun s : ℝ => - Real.log (s - 1)) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using approach_one.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (sub_pos.mpr (show 1 < s from hs) : 0 < s - 1)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)

private lemma div_scale {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero,
    mul_zero] using h.mul (tendsto_inv_atTop_zero.comp scale_tendsto).ofReal

private lemma weight_bound (z : ℂ) (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖z * weight s v‖ ≤ ‖z * weight t v‖ := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ v).le]
  exact mul_le_mul_of_nonneg_left (weight_anti _ h) (norm_nonneg _)

/- No mean contribution from a series absolutely convergent at 1. -/
lemma hasMean_zero {f : FinPlace K → ℂ}
    (h : Summable (fun v => f v * weight 1 v)) :
    HasMean f 0 := by
  constructor
  · intro s hs
    exact h.norm.of_norm_bounded fun v => weight_bound _ _ hs.le
  · refine div_scale (c := ∑' v, f v * weight 1 v) ?_
    refine tendsto_tsum_of_dominated_convergence h.norm (fun v => ?_) ?_
    · exact tendsto_const_nhds.mul (((weight_cont v).tendsto 1).comp approach_one).ofReal
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun _ => weight_bound _ _ (le_of_lt hs)

lemma HasMean.of_sub {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : Summable (fun v => (g v - f v) * weight 1 v)) :
    HasMean g x := by
  simpa using (hasMean_zero (f := fun v => g v - f v) h').add h

lemma HasMean.congr {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : f =ᶠ[cofinite] g) :
    HasMean g x := by
  apply h.of_sub
  apply summable_zero.of_norm_bounded_eventually
  filter_upwards [h'] with _ hv
  simp [hv]

lemma HasMean.frequently {f : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x) (hx : x ≠ 0) :
    ∃ᶠ v in cofinite, f v ≠ 0 := by
  by_contra! hf
  exact hx ((h.congr hf).unique HasMean.zero)

/- ### Passing up an extension; primes of higher degree -/

/- Pullback increases the sum of a nonnegative function on primes by at most the field degree. -/
lemma pullback_bound (L : Type*) [Field L] [NumberField L] [Algebra K L]
    {f : FinPlace K → ℝ} (hn : ∀ v, 0 ≤ f v) (hf : Summable f) :
    let g := f ∘ FinPlace.comap (algebraMap K L)
    Summable g ∧ ∑' w, g w ≤ Module.finrank K L * ∑' v, f v := by
  intro g
  let i := algebraMap K L
  let e := Equiv.sigmaFiberEquiv (FinPlace.comap i)
  let F v := ∑' w : FinPlace.Above i v, g w
  have h (v : FinPlace K) : F v ≤ Module.finrank K L * f v := by
    unfold F
    simp_rw [show ∀ w : FinPlace.Above i v, g w = f v from fun w => congrArg f w.prop]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    rw [Nat.cast_le, Fintype.card_congr (FinPlace.aboveEquiv i v),
      ← Place.sum_relDeg K L (Place.fin v), ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Place.relDeg_pos ..
  have hs : Summable F :=
    (hf.mul_left _).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hn _) h
  have hg : Summable (fun x => g (e x)) :=
    (summable_sigma_of_nonneg (fun _ => hn _)).mpr ⟨fun _ => (hasSum_fintype _).summable, hs⟩
  refine ⟨e.summable_iff.mp hg, ?_⟩
  rw [← e.tsum_eq g, hg.tsum_sigma, ← tsum_mul_left]
  exact hs.tsum_le_tsum h (hf.mul_left _)

/- One can omit primes of absolute local degree > 1 when taking
Dirichlet means of bounded (here by 1) functions. -/
lemma HasMean.degreeOne {f : FinPlace K → ℂ} {x : ℂ}
    (h : HasMean f x) (hb : ∀ w, ‖f w‖ ≤ 1) :
    HasMean (fun w => if w.deg = 1 then f w else 0) x := by
  let i := algebraMap ℚ K
  apply h.of_sub
  refine (pullback_bound K (K := ℚ) (fun v => (weight_pos 2 v).le)
    (summable_weight (by norm_num))).1.of_norm_bounded_eventually ?_
  filter_upwards [FinPlace.eventually_relE i] with w he
  let v := w.comap i
  change _ ≤ weight 2 v
  split_ifs with hd
  · simpa using (weight_pos 2 v).le
  rw [zero_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  refine le_trans (mul_le_of_le_one_left (weight_pos _ _).le (hb _)) ?_
  have hdeg : w.deg = w.relF i := by
    change (Place.fin w).deg = _
    rw [Place.deg_eq (FinPlace.over (i := i) rfl), Place.rat_deg, one_mul,
      FinPlace.relDeg_fin, he, one_mul]
  have hl : 2 ≤ w.relF i := by
    rw [← hdeg]
    exact lt_of_le_of_ne (show 1 ≤ w.deg from w.deg_pos) (Ne.symm hd)
  rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl), Nat.cast_pow,
    ← Real.rpow_natCast_mul (q_pos v).le, mul_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v))
    (neg_le_neg (by exact_mod_cast hl))

/- ### The analytic input -/

open Complex in
/- A continuous logarithm converges at an endpoint if its exponential has
a nonzero limit there. -/
private lemma log_limit {F : ℝ → ℂ} {a : ℝ} (hc : ContinuousOn F (Ioi a)) {z : ℂ}
    (hz : z ≠ 0) (h : Tendsto (fun s => exp (F s)) (𝓝[>] a) (𝓝 z)) :
    ∃ c, Tendsto F (𝓝[>] a) (𝓝 c) := by
  let u s := exp (F s) / z
  have h1 : Tendsto u (𝓝[>] a) (𝓝 1) := by simpa [hz] using h.div_const z
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h1 (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  let g s := F s - log (u s)
  have cg : ContinuousOn g (Ioo a b) :=
    let fc := hc.mono (Ioo_subset_Ioi_self : Ioo a b ⊆ _)
    fc.sub ((fc.cexp.div_const _).clog fun _ hs => hb hs)
  have sub : g '' Ioo a b ⊆ exp ⁻¹' {z} := by
    rintro _ ⟨s, -, rfl⟩
    change exp (F s - log (exp (F s) / z)) = z
    rw [exp_sub, exp_log (div_ne_zero (exp_ne_zero _) hz), div_div_cancel₀ (exp_ne_zero _)]
  have singleton := (countable_singleton z).preimage_cexp.isTotallyDisconnected _
    sub (isPreconnected_Ioo.image _ cg)
  change a < b at hab
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.mpr hab
  refine ⟨_, ((h1.clog one_mem_slitPlane).add_const (g s₀)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  rw [singleton (mem_image_of_mem _ hs₀) (mem_image_of_mem _ hs)]
  simp [g]

open Complex in
/- Extract the limit of a (continuous) logarithm divided by the negative
log-scale from meromorphic order; `E` is an allowed correction. -/
private lemma log_order_limit {F E : ℝ → ℂ} (hc : ContinuousOn F (Ioi 1))
    {c : ℂ} (he : Tendsto E (𝓝[>] 1) (𝓝 c)) {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = ↑(-m))
    (h : ∀ s : ℝ, 1 < s → exp (F s) = L s * exp (E s)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 m) := by
  obtain ⟨g, cg, nz, hg⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  let G s := F s + m * (Real.log (s - 1) : ℂ)
  have cG : ContinuousOn G (Ioi 1) :=
    hc.add (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn ((continuousOn_id.sub continuousOn_const).log
        fun _ hs => (sub_pos.mpr hs).ne')))
  have hG : Tendsto (fun s => exp (G s)) (𝓝[>] 1) (𝓝 (g 1 * exp c)) := by
    have t : Tendsto (ofReal) (𝓝[>] 1) (𝓝 1) := by simpa using approach_one.ofReal
    have u : Tendsto (ofReal) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨t, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa using hs.ne'
    refine ((cg.continuousAt.tendsto.comp t).mul he.cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin, u.eventually hg] with s (hs : 1 < s) hgs
    dsimp [G]
    rw [exp_add, h s hs, hgs, smul_eq_mul, exp_int_mul,
      ← ofReal_exp, Real.exp_log (sub_pos.mpr hs), ofReal_sub, ofReal_one, zpow_neg]
    have nzs : ((s : ℂ) - 1) ^ m ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (sub_pos.mpr hs).ne')
    field_simp
  obtain ⟨_, lim⟩ := log_limit cG (mul_ne_zero nz (exp_ne_zero _)) hG
  rw [← zero_add (m : ℂ)]
  refine ((div_scale lim).add_const _).congr' ?_
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with s hs
  have nne : ((- Real.log (s - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [div_add' _ _ _ nne, ofReal_neg]
  unfold G
  ring

section

open Complex
variable (ψ : Hecke K)

private def term (s : ℝ) (v : FinPlace K) : ℂ :=
  (ψ.euler v : ℂ) * weight s v

private def error (s : ℝ) (v : FinPlace K) : ℂ :=
  log (1 - term ψ s v) + term ψ s v

private lemma term_bound (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖term ψ s v‖ ≤ weight t v := by
  rw [term, norm_mul, norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  exact (mul_le_of_le_one_left (weight_pos _ _).le (ψ.norm_euler_le v)).trans (weight_anti _ h)

private lemma term_bound_half (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖term ψ s v‖ ≤ 1 / 2 := by
  refine (term_bound ψ v hs).trans ?_
  rw [weight, Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (q_ge v)

private lemma term_cont (v : FinPlace K) : Continuous (term ψ · v) :=
  continuous_const.mul (continuous_ofReal.comp (weight_cont v))

private lemma sum_term_cont : ContinuousOn (fun s => ∑' v, term ψ s v) (Ioi 1) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_between (show 1 < s from hs)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  exact tendsto_tsum_of_dominated_convergence (summable_weight ht)
    (fun v => (term_cont ψ v).tendsto s)
    ((eventually_ge_nhds hts).mono fun _ h v => term_bound ψ v h)

private lemma error_bound (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖error ψ s v‖ ≤ weight 2 v := by
  have h := term_bound_half ψ v hs
  have hlog := norm_log_one_add_sub_self_le (z := -(term ψ s v)) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add] at hlog
  calc
    _ ≤ _ := hlog
    _ ≤ weight 1 v ^ 2 * (1 / 2 : ℝ)⁻¹ / 2 := by
      have h1 := term_bound ψ v hs
      have hw := weight_pos 1 v
      have h2 : (1 / 2 : ℝ) ≤ 1 - ‖term ψ s v‖ := by linarith
      gcongr
    _ = _ := by
      rw [weight, weight, ← Real.rpow_mul_natCast (q_pos v).le]
      norm_num

private lemma slit (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    1 - term ψ s v ∈ slitPlane := by
  left
  simp only [sub_re, one_re, sub_pos]
  exact lt_of_le_of_lt ((re_le_norm _).trans (term_bound_half ψ v hs)) (by norm_num)

private lemma sum_error_tendsto :
    Tendsto (fun s => ∑' v, error ψ s v) (𝓝[>] 1) (𝓝 (∑' v, error ψ 1 v)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_weight (show (1 : ℝ) < 2 by norm_num))
    (fun v => ?_) ?_
  · have h := ((term_cont ψ v).tendsto 1).comp approach_one
    exact ((tendsto_const_nhds.sub h).clog (slit ψ v le_rfl)).add h
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) v using error_bound ψ v hs.le

variable [Thesis.LTheory.{u}]

/- Dirichlet mean value of a Hecke character (Euler values). -/
lemma hasMean_euler :
    HasMean (fun v => (ψ.euler v : ℂ)) (if ψ = 1 then 1 else 0) := by
  have ht {s : ℝ} (hs : 1 < s) : Summable (term ψ s) :=
    (summable_weight hs).of_norm_bounded fun v => term_bound ψ v le_rfl
  refine ⟨ht, ?_⟩
  let m : ℤ := if ψ = 1 then 1 else 0
  have hm : meromorphicOrderAt (ψ.L ∅) 1 = ↑(-m) := by
    rw [ψ.L_order_one]; unfold m; split <;> simp
  rw [show (if ψ = 1 then (1 : ℂ) else 0) = m by simp [m]]
  refine log_order_limit (sum_term_cont ψ) (sum_error_tendsto ψ)
    (ψ.L_meromorphicAt _ _) hm ?_
  intro s hs
  have he : Summable (error ψ s) :=
    (summable_weight (show (1 : ℝ) < 2 by norm_num)).of_norm_bounded fun v =>
      error_bound ψ v hs.le
  refine (ht hs).hasSum.cexp.unique ?_
  have euler := ψ.L_empty_hasProd (show 1 < (s : ℂ).re from hs)
  convert! euler.mul he.hasSum.cexp using 1
  funext v
  simp only [Function.comp_apply, error]
  have heq : ψ.eulerDen v s = 1 - term ψ s v := by
    rw [Hecke.eulerDen, term, weight, ofReal_cpow (q_pos v).le,
      ofReal_natCast, ofReal_neg]
  have hn := slitPlane_ne_zero (slit ψ v hs.le)
  rw [heq, exp_add, exp_log hn, inv_mul_cancel_left₀ hn]

end

/- ### Orthogonality -/

private lemma avg_char {A : Type*} [Group A] [Fintype A] (t u : A →* qbar) :
    (Fintype.card A : qbar)⁻¹ * ∑ a, (t a)⁻¹ * u a =
      if ∀ a, u a = t a then 1 else 0 := by
  have hn (a : A) : t a ≠ 0 := (t.toHomUnits a).ne_zero
  split_ifs with h
  · simp [h, hn]
  obtain ⟨b, hb⟩ := not_forall.mp h
  suffices ∑ a, (t a)⁻¹ * u a = 0 by rw [this, mul_zero]
  by_contra hne
  have eq : (t b)⁻¹ * u b = 1 := by
    refine mul_right_cancel₀ hne ?_
    rw [one_mul, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft b) (fun a => (t a)⁻¹ * u a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, mul_inv_rev]
    ring
  exact hb ((inv_mul_eq_one₀ (hn b)).mp eq).symm

/- A uniformizer, viewed as an idèle. -/
def varpi (v : FinPlace K) : Idele K :=
  Idele.single (Place.fin v) v.uniformizer

variable [Thesis.LTheory.{u}]

lemma hasMean_one : HasMean (fun _ : FinPlace K => 1) 1 := by
  simpa [Hecke.euler_one] using hasMean_euler (1 : Hecke K)

lemma hasMean_varpi (ψ : Hecke K) :
    HasMean (fun v => (ψ (varpi v) : ℂ)) (if ψ = 1 then 1 else 0) := by
  apply (hasMean_euler ψ).congr
  filter_upwards [ψ.eventually_unramified] with _ hv
  rw [hv.euler_eq]
  rfl

/- If `A` injects into the group of Hecke characters, primes inducing any
given character of `A` have Dirichlet density `1/#A`. -/
theorem orthogonality {A : Type*} [Group A] [Finite A] (ψ : A →* Hecke K)
    (hinj : Function.Injective ψ) (t : A →* qbar) :
    HasMean (fun v => if ∀ a, ψ a (varpi v) = t a then 1 else 0)
      (Nat.card A : ℂ)⁻¹ := by
  let := Fintype.ofFinite A
  have hone (a : A) : ψ a = 1 ↔ a = 1 := by rw [← map_one ψ, hinj.eq_iff]
  have hm := HasMean.sum Finset.univ (fun a _ =>
    (hasMean_varpi (ψ a)).const_mul (t a : ℂ)⁻¹)
  simp only [hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_one, IntermediateField.coe_one, inv_one] at hm
  rw [Nat.card_eq_fintype_card, ← mul_one ((Fintype.card A : ℂ)⁻¹)]
  refine (hm.const_mul _).congr (Eventually.of_forall fun v => ?_)
  have h := congrArg (fun z : qbar => (z : ℂ)) (avg_char t ((Hecke.eval (varpi v)).comp ψ))
  by_cases hh : ∀ a, ψ a (varpi v) = t a <;> simpa [hh] using h

end OAI.NumberTheory.Transcendence.Arith.PrimeDensity

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Prime/Chebotarev.lean -/
section

/- # Upper norm inequality and (topological) Chebotarev

Assembly steps:

* `CFT.UpperNorm` (assuming `Thesis.LTheory`). For the Hecke characters of
  the norm quotient, impose value 1.
  `PrimeDensity.orthogonality` computes the Dirichlet density. On the other hand
  the resulting set includes all primes below degree-one primes of L, giving
  the upper norm inequality.
* `Local.FrobeniusDensity` (assuming `Thesis.LTheory` and `CFT.Reciprocity`).
  This topological version of Chebotarev is an existence/density-of-elements
  statement, not an asymptotic. Reduce to an abelian extension with prescribed
  values of Galois characters on Frobenius elements of degree-one primes.
  Reciprocity converts this to prescribing values of Hecke characters, then
  the analytic existence argument applies. -/

noncomputable section

open Filter Topology Set NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith
open PrimeDensity

/- ### Upper bound on norm index -/

namespace CFT

/- A mean can increase by at most the field degree if pulling back
a nonnegative function (or taking a minorant). -/
private lemma le_pullback {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {f : FinPlace K → ℂ} {g : FinPlace L → ℂ} {x y : ℂ}
    (hf : HasMean f x) (hg : HasMean g y) (hn : ∀ v, 0 ≤ (f v).re)
    (h : ∀ w, (g w).re ≤ (f (w.comap (algebraMap K L))).re) :
    y.re ≤ Module.finrank K L * x.re := by
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp hg.tendsto)
    (((Complex.continuous_re.tendsto _).comp hf.tendsto).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,
    scale_tendsto.eventually (eventually_ge_atTop 0)] with s (hs : 1 < s) hscale
  dsimp
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, ← mul_div_assoc,
    Complex.re_tsum (hg.summable hs), Complex.re_tsum (hf.summable hs)]
  apply div_le_div_of_nonneg_right _ hscale
  obtain ⟨sum, le⟩ := pullback_bound L (f := fun v => (f v * weight s v).re)
    (by
      intro v
      simpa [Complex.mul_re] using mul_nonneg (hn v) (weight_pos s v).le)
    ((hf.summable hs).map Complex.reCLM Complex.reCLM.continuous)
  refine le_trans (Summable.tsum_le_tsum ?_ ?_ sum) le
  · intro w
    let i := algebraMap K L
    let v := w.comap i
    change _ ≤ (_ * weight s v : ℂ).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul (h w) ?_ (weight_pos s w).le (hn _)
    rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl)]
    have hz := HeightOneSpectrum.one_lt_absNorm v
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (zero_lt_one.trans hz))
      (by exact_mod_cast Nat.le_self_pow (FinPlace.relF_pos i w).ne' _)
      (neg_nonpos.mpr (zero_lt_one.trans hs).le)
  · exact (hg.summable hs).map Complex.reCLM Complex.reCLM.continuous

theorem UpperNorm.assemblyStep [Thesis.LTheory.{0}] : UpperNorm := by
  intro K L _ _ _ _ _ _ hopen
  let i := algebraMap K L
  let U := Idele.diag.range ⊔ (Idele.normMap i).range
  change U.index ≤ _
  have hd : Idele.diag.range ≤ U := le_sup_left
  have hu : IsOpen (U : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hopen
  have := Idele.finiteIndex hu hd

  -- Density of the primes where all characters take value 1.
  let A := Hecke.ann U
  have hcard : Nat.card A = U.index := Hecke.card_ann hu hd
  have hpos : 0 < U.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  have : Finite A := (Nat.card_pos_iff.mp (hcard.symm ▸ hpos)).2
  have hf := orthogonality A.subtype A.subtype_injective 1

  -- These include the contractions of all primes of absolute local degree one.
  have hg := (hasMean_one (K := L)).degreeOne (by simp)
  suffices (1 : ℝ) ≤ Module.finrank K L * (U.index : ℝ)⁻¹ by
    rw [← div_eq_mul_inv, one_le_div (by exact_mod_cast hpos)] at this
    exact_mod_cast this
  suffices (1 : ℂ).re ≤ Module.finrank K L * ((Nat.card A : ℂ)⁻¹).re by
    rwa [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.one_re] at this
  refine le_pullback hf hg (by intro; split <;> simp) ?_
  intro w
  by_cases hw : w.deg = 1
  swap
  · rw [ite_eq_right hw]; split <;> simp

  -- At local degree one every element is a norm.
  let v := w.comap i
  have hcv : (Place.fin w).comap i = Place.fin v := FinPlace.over rfl
  have hr : (Place.fin w).relDeg i = 1 :=
    Nat.eq_one_of_mul_eq_one_left ((Place.deg_eq hcv).symm.trans hw)
  have hm : varpi v ∈ U := by
    apply (show (Idele.normMap i).range ≤ U from le_sup_right)
    refine ⟨Idele.single _ (Place.mapUnits hcv v.uniformizer), ?_⟩
    rw [Idele.normMap_single hcv, Place.normMap_mapUnits, hr, pow_one]
    rfl
  rw [ite_eq_left hw, ite_eq_left]
  intro a
  exact Hecke.mem_ann.mp a.prop hm

end CFT

/- ### Density of Frobenius elements -/

open CFT

namespace Local

variable [Thesis.LTheory.{0}] [Reciprocity]

/- Abelian case: prescribe Frobenius in a finite abelian quotient of
the Galois group, using reciprocity + Dirichlet density. -/
private lemma exists_abelian {K : IntermediateField ℚ ℂ} [NumberField K]
    (σ : GK K) (U : Subgroup (GK K)) [U.Normal] [IsMulCommutative (GK K ⧸ U)]
    (hu : IsOpen (U : Set (GK K))) {P : Nat.Primes → Prop} (hP : ∀ᶠ p in cofinite, P p) :
    ∃ p, P p ∧ ∃ (ι : qbar →+* Qpbar p), localField K ι = ⊥ ∧ ∃ g,
      IsGeoFrobK K ι g ∧ σ⁻¹ * g ∈ U := by
  let A := Char.ann U
  have := QuotientGroup.discreteTopology_iff.mpr hu
  have : Finite (GK K ⧸ U) := finite_of_compact_of_discrete
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card A ≠ 0 := by
    rw [Char.card_ann hu]
    exact Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)).2

  -- The target is evaluation at σ⁻¹: reciprocity uses arithmetic Frobenius.
  let ψ : A →* Hecke K := heckeHom.comp A.subtype
  let t := (Char.eval σ⁻¹).comp A.subtype
  have hinj : Function.Injective ψ := GalChar.injective_hecke.comp A.subtype_injective
  have freq := ((orthogonality ψ hinj t).degreeOne
    (by intro; split <;> simp)).frequently (inv_ne_zero (by exact_mod_cast hcard))
  have hall : ∀ a : A, Match a.val (ψ a) := fun a => GalChar.match_hecke a.val
  unfold Match at hall

  by_contra no
  apply freq
  rw [eventually_finPlace]
  filter_upwards [hP, eventually_all.mpr hall] with p hp hm ι
  simp only [not_not]
  split_ifs with hd ht
  any_goals rfl
  -- At a prime inducing the target and satisfying the eventual conditions,
  -- take any Frobenius and check its image by characters.
  obtain ⟨g, hg⟩ := exists_geoFrobK K ι
  exfalso
  apply no
  refine ⟨p, hp, ι, (localField_eq_bot_iff ..).mpr hd, g, hg, ?_⟩
  by_contra hne
  obtain ⟨χ, hχ, hsep⟩ := Char.separates hu hne
  let a : A := ⟨χ, hχ⟩
  have eq : χ g⁻¹ = χ σ⁻¹ := (hm a ι g⁻¹ (by simpa using hg)
    _ (finPlace K ι).ord_uniformizer).trans (ht a)
  exact hsep (by rw [map_mul, ← eq, ← map_mul, inv_mul_cancel, map_one])

theorem FrobeniusDensity.assemblyStep : FrobeniusDensity := by
  constructor
  intro K _ P hP σ
  apply mem_closure_iff_nhds.mpr
  intro W hW
  rw [nhds_subtype] at hW
  obtain ⟨s, hs, hsub⟩ := hW

  -- Choose a small enough normal neighborhood in GQ.
  have ht : Tendsto (fun x => (σ : GQ) * x) (𝓝 1) (𝓝 (σ : GQ)) := by
    have cont : Continuous (fun x => (σ : GQ) * x) := continuous_const.mul continuous_id'
    simpa using cont.tendsto 1
  obtain ⟨L, _, _, hk, hsmall⟩ := exists_galois_GK_subset K (ht hs)

  -- Cut down to the preimage of the cyclic group generated by σ
  -- modulo GK L; write the fixed field as F.
  let q := QuotientGroup.mk' (GK L)
  let C := Subgroup.zpowers (q σ)
  let H := GK K ⊓ C.comap q
  have σH : (σ : GQ) ∈ H := ⟨σ.prop, Subgroup.mem_zpowers _⟩
  have hopen : IsOpen (H : Set GQ) := by
    refine Subgroup.isOpen_mono (le_inf (GK_antitone hk) ?_) (isOpen_GK L)
    intro g hg
    have : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [Subgroup.mem_comap, this]
    exact C.one_mem
  obtain ⟨F, _, hF⟩ := exists_GK_eq H hopen
  have sub : GK F ≤ H := hF.le
  have subK : GK F ≤ GK K := sub.trans inf_le_left
  have kf : K ≤ F := (GK_le_iff ..).mp subK
  let σF : GK F := ⟨σ, hF.ge σH⟩

  -- The resulting quotient over F is abelian.
  let φ := q.comp (GK F).subtype
  have ker (x : GK F) : x ∈ φ.ker ↔ (x : GQ) ∈ GK L :=
    QuotientGroup.eq_one_iff _
  have ho : IsOpen (φ.ker : Set (GK F)) := by
    rw [show (φ.ker : Set (GK F)) = Subtype.val ⁻¹' (GK L : Set GQ) from Set.ext ker]
    exact (isOpen_GK L).preimage continuous_subtype_val
  have r : φ.range ≤ C := by
    rintro _ ⟨x, rfl⟩
    exact (sub x.prop).2
  have : IsCyclic (GK F ⧸ φ.ker) :=
    let e := QuotientGroup.quotientKerEquivRange φ
    isCyclic_of_injective ((Subgroup.inclusion r).comp e.toMonoidHom)
      ((Subgroup.inclusion_injective r).comp e.injective)
  obtain ⟨p, hp, ι, hι, g, hg, hmem⟩ := exists_abelian σF φ.ker ho hP

  -- Still degree one over K; thus still Frobenius.
  have hι' : localField K ι = ⊥ :=
    le_bot_iff.mp ((localField_monotone ι kf).trans hι.le)
  refine ⟨Subgroup.inclusion subK g, ?_, p, hp, ι, hι', ?_⟩
  · apply hsub
    change (g : GQ) ∈ s
    have hs' : (σ : GQ) * ((σ : GQ)⁻¹ * g) ∈ s :=
      hsmall ((ker _).mp hmem)
    rwa [mul_inv_cancel_left] at hs'
  · obtain ⟨t, ⟨tm, tf⟩, te⟩ := hg
    refine ⟨t, ⟨localGal_antitone ι kf tm, ?_⟩, te⟩
    simpa [resCard, hι, hι'] using tf

end Local

end OAI.NumberTheory.Transcendence.Arith

end

end

/- OAI/NumberTheory/Transcendence/Arith/Prime/PrimeIdeal.lean -/
section

/- # Prime ideal theorem

Here in the form counting primes of degree 1. We need the Dedekind
zeta function (`Thesis.LTheory`) with simple pole. Use the classical
3-4-1 trick for nonvanishing on the edge. See `Tauberian` for the last
step to the natural mean. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter
open scoped Topology Classical

universe u

variable (K : Type u) [Field K] [NumberField K]

def ones (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => v.f = 1)

namespace Analytic

def L : ℂ → ℂ := (1 : CFT.Hecke K).L ∅

variable {K}

def normReal (v : FinPlace K) : ℝ := v.asIdeal.absNorm

theorem norm_eq (v : FinPlace K) :
    normReal v = (v.resPrime.val : ℝ) ^ v.f := by
  rw [normReal, v.absNorm_eq, Nat.cast_pow]

theorem norm_two (v : FinPlace K) : 2 ≤ normReal v := by
  unfold normReal
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem norm_pos (v : FinPlace K) : 0 < normReal v :=
  lt_of_lt_of_le (by norm_num) (norm_two v)

def x (v : FinPlace K) (s : ℂ) := Complex.exp (-s * Real.log (normReal v))

def d (v : FinPlace K) (s : ℂ) := 1 + -x v s

theorem d_eq (v : FinPlace K) (s : ℂ) :
    d v s = (1 : CFT.Hecke K).eulerDen v s := by
  rw [CFT.Hecke.eulerDen, CFT.Hecke.euler_one, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]

theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x v s‖ ≤ normReal v ^ (-r) := by
  rw [x, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos v), Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re]
  rw [mul_comm]
  gcongr
  exact Real.log_nonneg (by linarith [norm_two v])

theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound v hs

theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d v s‖ := by
  have hx := (x_small v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d v s) (x v s)
  rw [show d v s + x v s = 1 by simp [d], norm_one] at h
  linarith

theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound v hs))

variable (K) in
theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d v) s) (logDeriv (L K)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d (K := K)) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L K z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d (K := K)) (L K)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d v z)⁻¹) (L K z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_fun_prod (f := d (K := K)) (fun v _ => d_ne v hs.le)
    (fun _ _ => by unfold d x; fun_prop)

/- ### Higher powers -/

def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x v s else 0

def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d v s

theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d v) s - error v s = main v s := by
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne v hs]; unfold d; ring
  · ring

set_option maxHeartbeats 12800000 in
theorem error_cts (v : FinPlace K) :
    ContinuousOn (error v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne v)

def R (p : Nat.Primes) := 8 * (p.val : ℝ) ^ (-(3/2 : ℝ))

theorem R_sum : Summable R :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).subtype _).mul_left 8

theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound v hs
      · exact d_bound v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith

def fiberEquiv (K : Type u) [Field K] [NumberField K] :
    ((p : Nat.Primes) × ↥(pPlaces K p.val)) ≃ FinPlace K :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    mem_pPlaces.trans Subtype.ext_iff.symm).trans (Equiv.sigmaFiberEquiv FinPlace.resPrime)

theorem fiberSum {f : FinPlace K → ℂ} {z} (h : HasSum f z) :
    HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces K p.val, f v) z := by
  refine ((fiberEquiv K).hasSum_iff.mpr h).sigma fun p => ?_
  rw [← Finset.sum_attach]
  exact hasSum_fintype _

variable (K)

theorem card_bound (p : Nat.Primes) :
    ((pPlaces K p.val).card : ℝ) ≤ Module.finrank ℚ K := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  exact_mod_cast card_pPlaces_le K p.val

def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error v s

theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term K p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)

def E (s : ℂ) := ∑' p, term K p s

theorem E_cts : ContinuousOn (E K) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts _))
    (R_sum.mul_left _) (term_bound K)

def F (s : ℂ) := logDeriv (L K)⁻¹ s - E K s

def w (p : Nat.Primes) : ℝ := (ones K p).card

def summand (p : Nat.Primes) (s : ℂ) :=
  (w K p * Real.log p.val : ℝ) * Complex.exp (-s * Real.log p.val)

variable [Thesis.LTheory.{u}]

theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand K p s) (F K s) := by
  have he : Summable (fun p => term K p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound K p s hs.le)
  refine ((fiberSum (logDerivative K hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, w, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    ones, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]

/- ### Residues -/

omit [Thesis.LTheory.{u}] in
theorem expansion {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicAt f s)
    {m : ℤ} (hm : meromorphicOrderAt f s = (m : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv f z = m / (z-s) + g z := by
  obtain ⟨a, ha, hn, he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hm
  change f =ᶠ[𝓝[≠] s] (fun z => (z-s) ^ m * a z) at he
  refine ⟨logDeriv a, (ha.deriv.div ha hn).continuousAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 he,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with z hz he hd hn
  have hz' : z - s ≠ 0 := sub_ne_zero.mpr hz
  have he' : f =ᶠ[𝓝 z] (fun t => (t-s)^m * a t) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
  rw [logDeriv_apply, he'.deriv_eq, he'.self_of_nhds, ← logDeriv_apply,
    logDeriv_fun_mul (f := fun t => (t-s)^m) z (zpow_ne_zero _ hz') hn _ hd.differentiableAt,
    logDeriv_fun_zpow (by fun_prop)]
  · simp [logDeriv_apply, div_eq_mul_inv]
  · fun_prop (disch := exact Or.inl hz')

theorem order_one : meromorphicOrderAt (L K) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  simpa [L] using (1 : CFT.Hecke K).L_order_one ∅

def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L K) s).untop₀

theorem res_one : res K 1 = 1 := by simp [res, order_one]

theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L K) s = ((-res K s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L K) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; simp)

theorem res_nonpos {s} (h : s ≠ 1) : res K s ≤ 0 := by
  have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp

theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L K)⁻¹ z = res K s / (z-s) + g z := by
  have hm : MeromorphicAt (L K) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp

theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F K (s+r)).re) (𝓝[>] 0) (𝓝 (res K s)) := by
  obtain ⟨g, hg, he⟩ := pole K s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts K s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res K s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

/- ### Nonvanishing -/

theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F K (1+r)).re + 4 * (F K (s+r)).re + (F K ((2*s-1)+r)).re := by
  let h (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum K
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 rfl).mul_left 3).add ((h s hs).mul_left 4) |>.add
    (h (2*s-1) (by simp [hs]; norm_num)))
  intro p
  have hw : 0 ≤ w K p := by unfold w; positivity
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have hs' : 0 ≤ w K p * Real.log p.val * Real.exp (-((1+r)*Real.log p.val)) *
      (2 * (1 + Real.cos (s.im * Real.log p.val)) ^ 2) := by positivity
  simp only [summand]
  generalize Real.log (p.val : ℝ) = x at hs' ⊢
  simp [Complex.exp_re, hs]
  rw [mul_assoc 2, Real.cos_two_mul]
  refine hs'.trans_eq ?_
  ring_nf

theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res K s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res K 1 + 4 * res K s + res K (2*s-1) := by
    refine ge_of_tendsto (((limit K le_rfl).const_mul 3).add
      ((limit K hs.ge).const_mul 4) |>.add (limit K ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo K hs hr)).trans_eq ?_
    ring
  rw [res_one] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos K hn
  have := res_nonpos K ht'
  omega

theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L K s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L K) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge K hs.symm hn]

set_option maxHeartbeats 1600000 in
theorem boundary : Boundary (w K) := by
  obtain ⟨g, hg, he⟩ := pole K 1
  let f (s : ℂ) := logDeriv (L K)⁻¹ s - 1/(s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h, res_one]
    have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing K hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E K s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts K), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E K s + 1/(s-1) = F K s by
    simp only [F, G, ite_eq_right hn, f]; ring]
  exact F_sum K hs

end Analytic

/- Prime ideal theorem (degree-one form). -/
theorem hasMean_ones [Thesis.LTheory.{u}] :
    HasMean (fun p => ((ones K p).card : ℝ)) 1 :=
  (Analytic.boundary K).hasMean (fun _ => Nat.cast_nonneg _)
    (fun p => le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Analytic.card_bound K p))

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT

end

end

/- OAI/NumberTheory/Transcendence/Arith/Prime/CyclicTests.lean -/
section

/- # Natural Chebotarev for cyclic tests on rational primes

Use tests on a finite Galois image invariant under conjugacy and
under replacing an element with another generator of its cyclic subgroup.
For this version, prime ideal theorems suffice; no need here for L-functions
of nontrivial characters. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter Topology Local

def CyclicChebotarev : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (q : GQ →* G)
    (_ : IsLocallyConstant q)
    (Q : GQ → Prop)
    (_ : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
    (_ : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
    (P : Nat.Primes → Prop),
    (∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GQp p),
      IsGeoFrob g p.val → (P p ↔ Q (resQ ι g))) →
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / ((Set.range q).ncard : ℝ)))

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT

end

end

/- OAI/NumberTheory/Transcendence/Arith/Prime/CyclicDensity.lean -/
section

/- # Natural Chebotarev for cyclic tests

Real weights on the subgroups, summed on generated cyclic subgroups.
Reduce to indicators of membership in a subgroup. Symmetrize the
Frobenius data under conjugation; then for subgroup indicators, counting
uses degree-one places. Apply the prime ideal theorem. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Local Filter
open scoped Topology Classical

namespace HasMean

theorem const_mul {m : Nat.Primes → ℝ} {z} (h : HasMean m z) (r : ℝ) :
    HasMean (fun p => r * m p) (r * z) :=
  (Tendsto.const_mul r h).congr fun n => by rw [← Finset.mul_sum, mul_left_comm]

theorem sum {I : Type} [Fintype I] {m : I → Nat.Primes → ℝ} {z : I → ℝ}
    (h : ∀ i, HasMean (m i) (z i)) :
    HasMean (fun p => ∑ i, m i p) (∑ i, z i) :=
  (tendsto_finsetSum _ (fun i _ => h i)).congr fun n => by
    rw [← Finset.mul_sum, Finset.sum_comm]

theorem congr {m m' : Nat.Primes → ℝ} {z} (h : HasMean m z)
    (he : m =ᶠ[cofinite] m') : HasMean m' z := by
  have hf : {p | m p ≠ m' p}.Finite := he
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h' := Tendsto.add h (hl.mul_const (∑ p ∈ hf.toFinset, (m' p - m p)))
  rw [zero_mul, add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (hf.toFinset.sup Subtype.val)] with n hn
  have hsub : hf.toFinset ⊆ primes n := fun _ hp =>
    mem_primes.mpr ((Finset.le_sup hp).trans hn)
  rw [Finset.sum_subset hsub, Finset.sum_sub_distrib]
  · ring
  · intro p _ hp
    simpa [sub_eq_zero, eq_comm] using hp

end HasMean

namespace Cyclic

/- Decompose a function on a finite poset. -/
theorem expand {S : Type} [PartialOrder S] [Fintype S] (w : S → ℝ) :
    ∃ c : S → ℝ, ∀ s, ∑ t, (if s ≤ t then c t else 0) = w s := by
  let U (s : S) := Finset.univ.filter (s ≤ ·)
  let f : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun c s => ∑ t ∈ U s, c t
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero f]
    intro c h
    ext s
    induction s using WellFoundedGT.induction with
    | ind s ih =>
      have he : ∑ t ∈ U s, c t = 0 := congrFun h s
      rwa [Finset.sum_eq_single_of_mem s (by simp) (fun t ht hts =>
        ih t (lt_of_le_of_ne (Finset.mem_filter.mp ht).2 (Ne.symm hts)))] at he
  obtain ⟨c,hc⟩ := f.surjective_of_injective hi w
  exact ⟨c, fun s => by rw [← Finset.sum_filter]; exact congrFun hc s⟩

variable {G : Type} [Group G]

def emb (p : Nat.Primes) := Classical.ofNonempty (α := (qbar →+* Qpbar p))

def g (p : Nat.Primes) := (exists_geoFrob p.val).choose

def F (p : Nat.Primes) := resQ (emb p) (g p)

def twist (q : GQ →* G) (p : Nat.Primes) (x : G) := x⁻¹ * q (F p) * x

section

variable (K : IntermediateField ℚ ℂ) [NumberField K]

def embAt (p : Nat.Primes) (σ : GQ) := (emb p).comp σ.toRingHom

def v (p : Nat.Primes) (σ : GQ) := finPlace K (embAt p σ)

lemma mem (p : Nat.Primes) (σ : GQ) :
    v K p σ ∈ ones K p ↔ (v K p σ).f = 1 := by
  simp [ones, v]

lemma onto (p : Nat.Primes) (w : FinPlace K) (hw : w ∈ ones K p) :
    ∃ σ, v K p σ = w := by
  obtain ⟨ι,h⟩ := pPlace_surjective K p.val ⟨w,mem_pPlaces.mp (Finset.mem_filter.mp hw).1⟩
  obtain ⟨σ,rfl⟩ := exists_gq_comp (emb p) ι
  exact ⟨σ,congrArg Subtype.val h⟩

variable {K} {q : GQ →* G} {H : Subgroup G} (hK : GK K = H.comap q)
  {p : Nat.Primes} (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal K ι)
include hK hu

lemma criterion (σ : GQ) :
    v K p σ ∈ ones K p ↔ twist q p (q σ) ∈ H := by
  have hg : IsGeoFrob (g p) p.val := (exists_geoFrob p.val).choose_spec
  have he := hg.pow_mem_iff (hu (embAt p σ)) 1
  rw [pow_one, Nat.dvd_one, resDeg_eq_f] at he
  rw [mem, v, ← he, mem_localGal, hK, Subgroup.mem_comap, embAt, resQ_pre,
    map_mul, map_mul, map_inv]
  rfl

lemma fiber (σ τ : GQ) (hs : v K p σ ∈ ones K p) :
    v K p σ = v K p τ ↔ (q σ)⁻¹ * q τ ∈ H := by
  have htop : localGal K (embAt p σ) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg]
    rw [(inertia_le_localGal_iff ..).mp (hu _), one_mul]
    exact (mem ..).mp hs
  rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, ← hK, mem_GK, v, v, finPlace_eq_iff]
  constructor
  · intro h x hx
    obtain ⟨g,hg⟩ := h.exists_post_eq
    have hg' : g ∈ localGal K (embAt p σ) := htop ▸ trivial
    have he := hg x hx
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at he
    change σ.symm (τ x) = x
    rw [← show σ x = τ x from (emb p).injective he, σ.symm_apply_apply]
  · intro h x hx
    change ‖emb p (σ x)‖ = ‖emb p (τ x)‖
    rw [← σ.apply_symm_apply (τ x), show σ.symm (τ x) = x from h x hx]

lemma sym_membership [Fintype G] (sur : Function.Surjective q) (a : ℝ) :
    (∑ x, if twist q p x ∈ H then a else 0) =
      (∑ x : G, if x ∈ H then a else 0) * (ones K p).card := by
  choose f hf using sur
  have ht x :
      (if twist q p x ∈ H then a else 0) =
        ∑ w ∈ ones K p, if w = v K p (f x) then a else 0 := by
    have h := criterion hK hu (f x)
    rw [hf] at h
    simp [h]
  simp_rw [ht]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨σ,rfl⟩ := onto K p w hw
  simp_rw [fun x => fiber hK hu σ (f x) hw, hf]
  exact Equiv.sum_comp (Equiv.mulLeft (q σ)⁻¹) (fun x => if x ∈ H then a else 0)

end

variable [Fintype G] (q : GQ →* G)

def Good (f : G → ℝ) :=
  HasMean (fun p => ∑ x, f (twist q p x)) (∑ x, f x)

lemma good_sum {I : Type} [Fintype I] (f : I → G → ℝ) (h : ∀ i, Good q (f i)) :
    Good q (fun x => ∑ i, f i x) := by
  unfold Good
  rw [Finset.sum_comm]
  exact (HasMean.sum h).congr (Eventually.of_forall fun _ => Finset.sum_comm)

variable [Thesis.LTheory.{0}] (sur : Function.Surjective q) (lc : IsLocallyConstant q)
include sur lc

theorem good_subgroup (H : Subgroup G) (a : ℝ) :
    Good q (fun x => if x ∈ H then a else 0) := by
  obtain ⟨K,_,hK⟩ := exists_GK_eq (H.comap q) (lc H)
  have h := (hasMean_ones K).const_mul (∑ x : G, if x ∈ H then a else 0)
  rw [mul_one] at h
  refine h.congr ?_
  filter_upwards [eventually_inertia_le K] with p hu
  exact (sym_membership hK hu sur a).symm

theorem good_generated (w : Subgroup G → ℝ) :
    Good q (fun x => w (Subgroup.zpowers x)) := by
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨c,hc⟩ := expand w
  simp_rw [← hc, Subgroup.zpowers_le]
  exact good_sum _ _ (fun H => good_subgroup q sur lc H _)

theorem total :
    HasMean (fun _ => Fintype.card G) (Fintype.card G) := by
  simpa [Good] using good_generated q sur lc (fun _ => 1)

variable (Q : GQ → Prop)
  (hc : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
  (hw : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
include hc hw

theorem passing :
    HasMean (fun p => if Q (F p) then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) := by
  let W (H : Subgroup G) := ∃ σ, Q σ ∧ Subgroup.zpowers (q σ) = H
  let w (H) : ℝ := if W H then 1 else 0
  let f (x : G) := w (Subgroup.zpowers x)
  have resp (σ τ) (he : Subgroup.zpowers (q σ) = Subgroup.zpowers (q τ)) : Q σ ↔ Q τ := by
    obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.le)
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.ge)
    exact hw σ τ m n hm.symm hn.symm
  have mf σ : f (q σ) = if Q σ then 1 else 0 := by
    have : W (Subgroup.zpowers (q σ)) ↔ Q σ :=
      ⟨by rintro ⟨_,h,e⟩; exact (resp _ _ e).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    simp [f, w, this]
  have mx x : f x = if x ∈ q '' {σ | Q σ} then 1 else 0 := by
    obtain ⟨σ,rfl⟩ := sur x
    have : q σ ∈ q '' {σ | Q σ} ↔ Q σ :=
      ⟨by rintro ⟨τ,h,e⟩; exact (resp τ σ (by rw [e])).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    rw [mf, this]
  have eq : ∑ x, f x = (q '' {σ | Q σ}).ncard := by
    simp_rw [mx]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card]
    congr 2
    ext
    simp
  have mt (p x) : f (twist q p x) = if Q (F p) then 1 else 0 := by
    obtain ⟨τ,rfl⟩ := sur x
    rw [show twist q p (q τ) = q (τ⁻¹ * F p * τ⁻¹⁻¹) by simp [twist],
      mf, hc]
  rw [← eq]
  refine HasMean.congr (good_generated q sur lc w) (Eventually.of_forall fun p => ?_)
  change ∑ x, f (twist q p x) = _
  simp_rw [mt]
  split <;> simp

theorem equidistribution (P : Nat.Primes → Prop)
    (hp : ∀ᶠ p : Nat.Primes in cofinite, P p ↔ Q (F p)) :
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / (Fintype.card G : ℝ))) := by
  have hp' : HasMean (fun p => if P p then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) :=
    (passing q sur lc Q hc hw).congr (hp.mono (by intro p he; simp only [he]))
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  refine (Tendsto.div hp' (total q sur lc) hn).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn'
  have hp : (1 : ℝ) < n := by exact_mod_cast hn'
  have hl : Real.log n / n ≠ 0 :=
    div_ne_zero (Real.log_pos hp).ne' (zero_lt_one.trans hp).ne'
  rw [show {p : Nat.Primes | p.val ≤ n} = primes n by ext; simp [mem_primes],
    show {p : Nat.Primes | p.val ≤ n ∧ P p} = (primes n).filter P by ext; simp [mem_primes],
    Set.ncard_coe_finset, Set.ncard_coe_finset, Pi.div_apply, mul_div_mul_left _ _ hl,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_mul_right _ _ hn]

end Cyclic

theorem CyclicChebotarev.of_hypotheses : Thesis.LTheory.{0} → CyclicChebotarev := by
  intro _ G _ _ q lc Q hc hw P hp
  let := Fintype.ofFinite q.range
  have den : (Set.range q).ncard = Fintype.card q.range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  have num : (q '' {σ | Q σ}).ncard = (q.rangeRestrict '' {σ | Q σ}).ncard := by
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ q.range)),
      Set.image_image]
    rfl
  rw [num, den]
  refine Cyclic.equidistribution q.rangeRestrict q.rangeRestrict_surjective ?_ Q hc ?_ P ?_
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    obtain ⟨U, ho, hσ, hf⟩ := (IsLocallyConstant.iff_exists_open _).mp lc σ
    exact ⟨U, ho, hσ, fun τ ht => Subtype.ext (hf τ ht)⟩
  · intro σ τ m n hm hn
    exact hw σ τ m n (congrArg Subtype.val hm) (congrArg Subtype.val hn)
  · exact hp.mono fun p h =>
      h (Cyclic.emb p) (Cyclic.g p) (exists_geoFrob p.val).choose_spec

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT

end

end
