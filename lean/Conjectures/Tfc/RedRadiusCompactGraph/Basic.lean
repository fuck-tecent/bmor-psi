import Conjectures.Tfc.V2H1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RedRadius

abbrev X := EuclideanSpace ℝ (Fin 3)

abbrev μ : Measure X := volume

def I : Set ℝ := Set.Icc (19 / 2 : ℝ) (21 / 2 : ℝ)

def Aconst : ℝ :=
  Real.Gamma (((3 : ℕ) : ℝ) - 1) / 2

def cK : ℝ :=
  Real.Gamma ((((3 : ℕ) : ℝ) - (1 : ℝ)) / 2) /
    (Real.pi ^ (((3 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) * Real.Gamma ((1 : ℝ) / 2))

def K (z : X) : ℝ :=
  if z = 0 then 0 else cK * ‖z‖ ^ ((1 : ℝ) - ((3 : ℕ) : ℝ))

def pot (u : X → ℝ) (x : X) : ℝ :=
  ∫ y : X, K (x - y) * |u y| ^ (6 : ℝ)

def D (u : X → ℝ) : ℝ :=
  ∫ x : X, pot u x * |u x| ^ (6 : ℝ)

def mass2 (u : X → ℝ) : ℝ :=
  ∫ x : X, |u x| ^ (2 : ℕ)

def massQ (q : ℝ) (u : X → ℝ) : ℝ :=
  ∫ x : X, |u x| ^ q

def C (q : ℝ) (u : X → ℝ) : ℝ :=
  mass2 u / 2 + massQ q u / q

def E (q : ℝ) (u : X → ℝ) : ℝ :=
  C q u - D u / (2 * (6 : ℝ))

def P (q : ℝ) (u : X → ℝ) : ℝ :=
  ((3 : ℕ) : ℝ) * C q u - (((3 : ℕ) : ℝ) + (1 : ℝ)) * D u / (2 * (6 : ℝ))

def admissible (q : ℝ) (u : X → ℝ) : Prop :=
  MemLp u 2 μ ∧ MemLp u (ENNReal.ofReal q) μ ∧ ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ))) ∧ P q u = 0

def ground (q : ℝ) (u : X → ℝ) : Prop :=
  admissible q u ∧ (∀ᵐ x ∂μ, 0 ≤ u x) ∧
    (∀ᵐ x ∂μ, u x + (u x) ^ (q - 1) = pot u x * (u x) ^ ((6 : ℝ) - 1)) ∧
    (∀ w, admissible q w → E q u ≤ E q w)

def V (u : X → ℝ) : ℝ :=
  ∫ x : X, min (1 : ℝ) ((u x) ^ 2)

def J (q : ℝ) (u : X → ℝ) : ℝ :=
  (729 / 4 : ℝ) * (C q u) ^ 4 / (D u) ^ 3

def dilate (t : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  u (t⁻¹ • x)

def tHLS : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + (1 : ℝ)))

def normT (f : X → ℝ) : ℝ :=
  (eLpNorm f tHLS μ).toReal

def pair (f g : X → ℝ) : ℝ :=
  ∫ x : X, f x * ∫ y : X, K (x - y) * g y

lemma tHLS_eq : tHLS = ENNReal.ofReal (3 / 2 : ℝ) := by
  unfold tHLS
  norm_num

lemma tHLS_ne_zero : tHLS ≠ 0 := by
  rw [tHLS_eq]
  norm_num

lemma tHLS_ne_top : tHLS ≠ ∞ := by
  rw [tHLS_eq]
  exact ENNReal.ofReal_ne_top

lemma tHLS_toReal : tHLS.toReal = 3 / 2 := by
  rw [tHLS_eq, ENNReal.toReal_ofReal (by norm_num)]

lemma cK_pos : 0 < cK := by
  unfold cK
  have h1 : 0 < Real.Gamma ((((3 : ℕ) : ℝ) - (1 : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < Real.Gamma ((1 : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < Real.pi ^ (((3 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : (0 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by positivity
  positivity

lemma K_nonneg (z : X) : 0 ≤ K z := by
  unfold K
  split_ifs with hz
  · exact le_rfl
  · exact mul_nonneg cK_pos.le (Real.rpow_nonneg (norm_nonneg z) _)

lemma K_pos {z : X} (hz : z ≠ 0) : 0 < K z := by
  unfold K
  rw [ite_eq_right_iff.mpr fun h => (hz h).elim]
  exact mul_pos cK_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)

lemma K_symm (z : X) : K (-z) = K z := by
  unfold K
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [hnz, hz, ite_false, norm_neg]

lemma K_smul {t : ℝ} (ht : 0 < t) (z : X) : K (t • z) = t ^ (-2 : ℝ) * K z := by
  unfold K
  by_cases hz : z = 0
  · simp [hz]
  · have htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz
    simp only [htz, hz, ite_false, norm_smul, Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_nonneg z)]
    have hexp : (1 : ℝ) - ((3 : ℕ) : ℝ) = -2 := by norm_num
    rw [hexp]
    ring

lemma q_bounds {q : ℝ} (hq : q ∈ I) : (19 / 2 : ℝ) ≤ q ∧ q ≤ 21 / 2 := hq

lemma q_pos {q : ℝ} (hq : q ∈ I) : 0 < q := by
  have := hq.1; linarith

lemma q_gt_nine {q : ℝ} (hq : q ∈ I) : (9 : ℝ) < q := by
  have := hq.1; linarith

lemma q_gt_two {q : ℝ} (hq : q ∈ I) : (2 : ℝ) < q := by
  have := hq.1; linarith

lemma rpow_le_sq_add_rpow {x r q : ℝ} (hx : 0 ≤ x) (hr1 : 2 ≤ r) (hr2 : r ≤ q) :
    x ^ r ≤ x ^ (2 : ℕ) + x ^ q := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ r ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hx hx1 (by positivity) hr1
    rw [Real.rpow_two] at h1
    linarith [Real.rpow_nonneg hx q]
  · have h2 : x ^ r ≤ x ^ q := Real.rpow_le_rpow_of_exponent_le hx1.le hr2
    linarith [sq_nonneg x]

lemma integrable_sq_of_memLp {u : X → ℝ} (hu : MemLp u 2 μ) :
    Integrable (fun x => |u x| ^ (2 : ℕ)) μ := by
  simpa only [Real.norm_eq_abs] using hu.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)

lemma integrable_rpow_of_memLp {u : X → ℝ} {q : ℝ} (hq : 0 < q)
    (hu : MemLp u (ENNReal.ofReal q) μ) :
    Integrable (fun x => |u x| ^ q) μ := by
  have h := hu.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using h

lemma memLp_of_integrable_rpow {u : X → ℝ} {r : ℝ} (hr : 0 < r)
    (hmeas : AEStronglyMeasurable u μ) (hint : Integrable (fun x => |u x| ^ r) μ) :
    MemLp u (ENNReal.ofReal r) μ := by
  apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).1
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using hint

lemma integrable_rpow_between {u : X → ℝ} {r q : ℝ} (hr1 : 2 ≤ r) (hr2 : r ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ) :
    Integrable (fun x => |u x| ^ r) μ := by
  have hq : 0 < q := by linarith
  have hdom : Integrable (fun x => |u x| ^ (2 : ℕ) + |u x| ^ q) μ :=
    (integrable_sq_of_memLp hu2).add (integrable_rpow_of_memLp hq huq)
  refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((continuous_abs.comp_aestronglyMeasurable hu2.aestronglyMeasurable).aemeasurable.pow_const r).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact rpow_le_sq_add_rpow (abs_nonneg _) hr1 hr2

lemma memLp_rpow_between {u : X → ℝ} {r q : ℝ} (hr1 : 2 ≤ r) (hr2 : r ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ) :
    MemLp u (ENNReal.ofReal r) μ :=
  memLp_of_integrable_rpow (by linarith) hu2.aestronglyMeasurable
    (integrable_rpow_between hr1 hr2 hu2 huq)

lemma memLp_abs_pow_six {u : X → ℝ} {q : ℝ} (hq : 9 ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ) :
    MemLp (fun x => |u x| ^ (6 : ℝ)) tHLS μ := by
  rw [tHLS_eq]
  have hint9 : Integrable (fun x => |u x| ^ (9 : ℝ)) μ :=
    integrable_rpow_between (by norm_num) hq hu2 huq
  have hmeas : AEStronglyMeasurable (fun x => |u x| ^ (6 : ℝ)) μ :=
    ((continuous_abs.comp_aestronglyMeasurable hu2.aestronglyMeasurable).aemeasurable.pow_const 6).aestronglyMeasurable
  refine memLp_of_integrable_rpow (by norm_num) hmeas ?_
  refine hint9.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
  norm_num

lemma normT_eq_integral {f : X → ℝ} (hf : MemLp f tHLS μ) :
    normT f = (∫ x : X, |f x| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  unfold normT
  rw [eLpNorm_eq_eLpNorm' tHLS_ne_zero tHLS_ne_top]
  unfold eLpNorm'
  rw [tHLS_toReal]
  have hint : Integrable (fun x => |f x| ^ (3 / 2 : ℝ)) μ := by
    have h := hf.integrable_norm_rpow tHLS_ne_zero tHLS_ne_top
    simpa only [Real.norm_eq_abs, tHLS_toReal] using h
  have hlint : (∫⁻ x : X, ‖f x‖ₑ ^ (3 / 2 : ℝ) ∂μ) =
      ENNReal.ofReal (∫ x : X, |f x| ^ (3 / 2 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  rw [hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  norm_num
  exact hf.aestronglyMeasurable

lemma normT_abs_pow_six {u : X → ℝ} {q : ℝ} (hq : 9 ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ) :
    normT (fun x => |u x| ^ (6 : ℝ)) = (∫ x : X, |u x| ^ (9 : ℝ)) ^ (2 / 3 : ℝ) := by
  rw [normT_eq_integral (memLp_abs_pow_six hq hu2 huq)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
  norm_num

lemma exists_hls_const :
    ∃ CHLS : ℝ, 0 < CHLS ∧
      ∀ f g : X → ℝ, MemLp f tHLS μ → MemLp g tHLS μ →
        Integrable (fun z : X × X => K (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) ∧
        |pair f g| ≤ CHLS * normT f * normT g ∧
        |pair f f - pair g g| ≤ CHLS * normT (fun x => f x - g x) * (normT f + normT g) := by
  simpa [X, μ, cK, K, pair, tHLS, normT] using
    Conjectures.Tfc.V2H1 3 1 (by norm_num) (by norm_num) (by norm_num)

def CHLS : ℝ := exists_hls_const.choose

lemma CHLS_pos : 0 < CHLS := exists_hls_const.choose_spec.1

lemma hls_spec {f g : X → ℝ} (hf : MemLp f tHLS μ) (hg : MemLp g tHLS μ) :
    Integrable (fun z : X × X => K (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) ∧
    |pair f g| ≤ CHLS * normT f * normT g ∧
    |pair f f - pair g g| ≤ CHLS * normT (fun x => f x - g x) * (normT f + normT g) :=
  exists_hls_const.choose_spec.2 f g hf hg

lemma D_eq_pair (u : X → ℝ) :
    D u = pair (fun x => |u x| ^ (6 : ℝ)) (fun x => |u x| ^ (6 : ℝ)) := by
  unfold D pair pot
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

lemma pair_eq_prod {f g : X → ℝ} (hf : MemLp f tHLS μ) (hg : MemLp g tHLS μ) :
    pair f g = ∫ z : X × X, K (z.1 - z.2) * (f z.1 * g z.2) ∂(μ.prod μ) := by
  have hint := (hls_spec hf hg).1
  rw [integral_prod _ hint]
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

lemma D_eq_prod {u : X → ℝ} {q : ℝ} (hq : 9 ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ) :
    D u = ∫ z : X × X, K (z.1 - z.2) * (|u z.1| ^ (6 : ℝ) * |u z.2| ^ (6 : ℝ)) ∂(μ.prod μ) := by
  rw [D_eq_pair]
  exact pair_eq_prod (memLp_abs_pow_six hq hu2 huq) (memLp_abs_pow_six hq hu2 huq)

lemma D_nonneg {u : X → ℝ} {q : ℝ} (hq : 9 ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ) :
    0 ≤ D u := by
  rw [D_eq_prod hq hu2 huq]
  exact integral_nonneg fun z =>
    mul_nonneg (K_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

lemma D_pos {u : X → ℝ} {q : ℝ} (hq : 9 ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) :
    0 < D u := by
  have hnonneg : ∀ z : X × X,
      0 ≤ K (z.1 - z.2) * (|u z.1| ^ (6 : ℝ) * |u z.2| ^ (6 : ℝ)) := fun z =>
    mul_nonneg (K_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hD0 : 0 ≤ D u := D_nonneg hq hu2 huq
  refine lt_of_le_of_ne hD0 (Ne.symm fun hzero => ?_)
  have hint := (hls_spec (memLp_abs_pow_six hq hu2 huq) (memLp_abs_pow_six hq hu2 huq)).1
  have hae0 : (fun z : X × X => K (z.1 - z.2) * (|u z.1| ^ (6 : ℝ) * |u z.2| ^ (6 : ℝ)))
      =ᵐ[μ.prod μ] 0 := by
    rw [D_eq_prod hq hu2 huq] at hzero
    exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hint).1 hzero
  have hrows := Measure.ae_ae_of_ae_prod hae0
  apply hnz
  filter_upwards [hrows] with x hx
  by_contra hux
  have hxpos : 0 < |u x| ^ (6 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hux) _
  apply hnz
  have hne : ∀ᵐ y ∂μ, y ≠ x := (volume : Measure X).ae_ne x
  filter_upwards [hx, hne] with y hxy hyx
  by_contra huy
  have hypos : 0 < |u y| ^ (6 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr huy) _
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
  have hprod_pos : 0 < K (x - y) * (|u x| ^ (6 : ℝ) * |u y| ^ (6 : ℝ)) :=
    mul_pos (K_pos hdiff) (mul_pos hxpos hypos)
  exact hprod_pos.ne' hxy

lemma D_le_hls {u : X → ℝ} {q : ℝ} (hq : 9 ≤ q)
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ) :
    D u ≤ CHLS * (∫ x : X, |u x| ^ (9 : ℝ)) ^ (4 / 3 : ℝ) := by
  have hf := memLp_abs_pow_six hq hu2 huq
  have h := (hls_spec hf hf).2.1
  rw [← D_eq_pair] at h
  have h1 : D u ≤ CHLS * normT (fun x => |u x| ^ (6 : ℝ)) * normT (fun x => |u x| ^ (6 : ℝ)) :=
    (le_abs_self _).trans h
  rw [normT_abs_pow_six hq hu2 huq] at h1
  have hI0 : 0 ≤ ∫ x : X, |u x| ^ (9 : ℝ) :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hpow : ((∫ x : X, |u x| ^ (9 : ℝ)) ^ (2 / 3 : ℝ)) *
      ((∫ x : X, |u x| ^ (9 : ℝ)) ^ (2 / 3 : ℝ)) =
      (∫ x : X, |u x| ^ (9 : ℝ)) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add' hI0 (by norm_num)]
    norm_num
  linarith [show CHLS * (∫ x : X, |u x| ^ (9 : ℝ)) ^ (2 / 3 : ℝ) *
      (∫ x : X, |u x| ^ (9 : ℝ)) ^ (2 / 3 : ℝ) =
      CHLS * (∫ x : X, |u x| ^ (9 : ℝ)) ^ (4 / 3 : ℝ) by rw [mul_assoc, hpow]]

lemma abs_D_sub_le {u v : X → ℝ}
    (hu : MemLp (fun x => |u x| ^ (6 : ℝ)) tHLS μ)
    (hv : MemLp (fun x => |v x| ^ (6 : ℝ)) tHLS μ) :
    |D u - D v| ≤ CHLS * normT (fun x => |u x| ^ (6 : ℝ) - |v x| ^ (6 : ℝ)) *
      (normT (fun x => |u x| ^ (6 : ℝ)) + normT (fun x => |v x| ^ (6 : ℝ))) := by
  rw [D_eq_pair u, D_eq_pair v]
  exact (hls_spec hu hv).2.2

lemma mass2_nonneg (u : X → ℝ) : 0 ≤ mass2 u :=
  integral_nonneg fun _ => sq_nonneg _

lemma massQ_nonneg (q : ℝ) (u : X → ℝ) : 0 ≤ massQ q u :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

lemma mass2_pos {u : X → ℝ} (hu2 : MemLp u 2 μ) (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) :
    0 < mass2 u := by
  refine lt_of_le_of_ne (mass2_nonneg u) (Ne.symm fun h0 => ?_)
  have hae : (fun x => |u x| ^ (2 : ℕ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_sq_of_memLp hu2)).1 h0
  apply hnz
  filter_upwards [hae] with x hx
  have hsq : |u x| ^ (2 : ℕ) = 0 := hx
  exact abs_eq_zero.mp (sq_eq_zero_iff.mp hsq)

lemma C_pos {q : ℝ} (hq : q ∈ I) {u : X → ℝ} (hu2 : MemLp u 2 μ)
    (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) :
    0 < C q u := by
  unfold C
  have h2 := mass2_pos hu2 hnz
  have hq0 := massQ_nonneg q u
  have hqp := q_pos hq
  have : 0 ≤ massQ q u / q := div_nonneg hq0 hqp.le
  linarith

lemma C_nonneg {q : ℝ} (hq : q ∈ I) (u : X → ℝ) : 0 ≤ C q u := by
  unfold C
  exact add_nonneg (div_nonneg (mass2_nonneg u) (by norm_num))
    (div_nonneg (massQ_nonneg q u) (q_pos hq).le)

lemma D_eq_nine_C_of_P_zero {q : ℝ} {u : X → ℝ} (hP : P q u = 0) :
    D u = 9 * C q u := by
  unfold P at hP
  norm_num at hP
  linarith

lemma P_zero_iff {q : ℝ} {u : X → ℝ} : P q u = 0 ↔ D u = 9 * C q u := by
  unfold P
  norm_num
  constructor <;> intro h <;> linarith

lemma E_eq_quarter_C_of_P_zero {q : ℝ} {u : X → ℝ} (hP : P q u = 0) :
    E q u = C q u / 4 := by
  have hD := D_eq_nine_C_of_P_zero hP
  unfold E
  linarith

lemma E_eq_J_of_P_zero {q : ℝ} {u : X → ℝ} (hC : 0 < C q u) (hP : P q u = 0) :
    E q u = J q u := by
  have hD := D_eq_nine_C_of_P_zero hP
  rw [E_eq_quarter_C_of_P_zero hP]
  unfold J
  rw [hD]
  have hCne : C q u ≠ 0 := hC.ne'
  field_simp [hCne]
  ring

lemma integral_dilate (f : X → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : X, f (t⁻¹ • x) = t ^ (3 : ℕ) * ∫ x : X, f x := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure X)) f t⁻¹
  rw [finrank_euclideanSpace_fin] at h
  simp only [inv_pow, inv_inv, smul_eq_mul, abs_of_pos (pow_pos ht 3)] at h
  exact h

lemma mass2_dilate (u : X → ℝ) {t : ℝ} (ht : 0 < t) :
    mass2 (dilate t u) = t ^ (3 : ℕ) * mass2 u := by
  simpa only [mass2, dilate] using integral_dilate (fun x => |u x| ^ (2 : ℕ)) ht

lemma massQ_dilate (q : ℝ) (u : X → ℝ) {t : ℝ} (ht : 0 < t) :
    massQ q (dilate t u) = t ^ (3 : ℕ) * massQ q u := by
  simpa only [massQ, dilate] using integral_dilate (fun x => |u x| ^ q) ht

lemma C_dilate (q : ℝ) (u : X → ℝ) {t : ℝ} (ht : 0 < t) :
    C q (dilate t u) = t ^ (3 : ℕ) * C q u := by
  unfold C
  rw [mass2_dilate u ht, massQ_dilate q u ht]
  ring

lemma pot_dilate (u : X → ℝ) {t : ℝ} (ht : 0 < t) (x : X) :
    pot (dilate t u) x = t * pot u (t⁻¹ • x) := by
  unfold pot dilate
  have h1 : ∀ y : X, K (x - y) * |u (t⁻¹ • y)| ^ (6 : ℝ) =
      t ^ (-2 : ℝ) * (K (t⁻¹ • x - t⁻¹ • y) * |u (t⁻¹ • y)| ^ (6 : ℝ)) := by
    intro y
    have hxy : x - y = t • (t⁻¹ • x - t⁻¹ • y) := by
      rw [smul_sub, smul_inv_smul₀ ht.ne', smul_inv_smul₀ ht.ne']
    conv_lhs => rw [hxy, K_smul ht]
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  have h2 := integral_dilate (fun y => K (t⁻¹ • x - y) * |u y| ^ (6 : ℝ)) ht
  rw [h2]
  have hpow : t ^ (-2 : ℝ) * t ^ (3 : ℕ) = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    norm_num
  rw [← mul_assoc, hpow]

lemma D_dilate (u : X → ℝ) {t : ℝ} (ht : 0 < t) :
    D (dilate t u) = t ^ (4 : ℕ) * D u := by
  unfold D
  simp_rw [pot_dilate u ht, dilate]
  have h1 : ∀ x : X, t * pot u (t⁻¹ • x) * |u (t⁻¹ • x)| ^ (6 : ℝ) =
      t * (pot u (t⁻¹ • x) * |u (t⁻¹ • x)| ^ (6 : ℝ)) := fun x => by ring
  simp_rw [h1]
  rw [integral_const_mul, integral_dilate (fun x => pot u x * |u x| ^ (6 : ℝ)) ht]
  ring

lemma memLp_dilate {u : X → ℝ} {r : ℝ≥0∞} (hu : MemLp u r μ) {t : ℝ} (ht : 0 < t) :
    MemLp (dilate t u) r μ := by
  have hmap : MemLp u r (Measure.map (fun x : X => t⁻¹ • x) μ) := by
    rw [show μ = volume from rfl, Measure.map_addHaar_smul _ (inv_ne_zero ht.ne')]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map (continuous_const_smul t⁻¹).aemeasurable

lemma nonzero_dilate {u : X → ℝ} (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) {t : ℝ} (ht : 0 < t) :
    ¬ (dilate t u =ᵐ[μ] (fun _ => (0 : ℝ))) := by
  intro hz
  apply hnz
  have hcomp := (Measure.quasiMeasurePreserving_smul (volume : Measure X) ht.ne').ae hz
  filter_upwards [hcomp] with x hx
  simpa only [dilate, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hx

def restoreScale (q : ℝ) (u : X → ℝ) : ℝ :=
  9 * C q u / D u

lemma restoreScale_pos {q : ℝ} (hq : q ∈ I) {u : X → ℝ}
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) :
    0 < restoreScale q u :=
  div_pos (mul_pos (by norm_num) (C_pos hq hu2 hnz))
    (D_pos (q_gt_nine hq).le hu2 huq hnz)

lemma admissible_restore {q : ℝ} (hq : q ∈ I) {u : X → ℝ}
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) :
    admissible q (dilate (restoreScale q u) u) := by
  have ht := restoreScale_pos hq hu2 huq hnz
  refine ⟨memLp_dilate hu2 ht, memLp_dilate huq ht, nonzero_dilate hnz ht, ?_⟩
  rw [P_zero_iff, D_dilate u ht, C_dilate q u ht]
  have hDne : D u ≠ 0 := (D_pos (q_gt_nine hq).le hu2 huq hnz).ne'
  unfold restoreScale
  field_simp [hDne]

lemma E_restore_eq_J {q : ℝ} (hq : q ∈ I) {u : X → ℝ}
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) :
    E q (dilate (restoreScale q u) u) = J q u := by
  have ht := restoreScale_pos hq hu2 huq hnz
  have hP := (admissible_restore hq hu2 huq hnz).2.2.2
  rw [E_eq_quarter_C_of_P_zero hP, C_dilate q u ht]
  unfold restoreScale J
  have hDne : D u ≠ 0 := (D_pos (q_gt_nine hq).le hu2 huq hnz).ne'
  field_simp [hDne]
  ring

def cMin : ℝ := (9 / (CHLS * (13 : ℝ) ^ (4 / 3 : ℝ))) ^ (3 : ℕ)

lemma cMin_pos : 0 < cMin := by
  unfold cMin
  have := CHLS_pos
  positivity

lemma C_ge_cMin {q : ℝ} (hq : q ∈ I) {u : X → ℝ} (hu : admissible q u) :
    cMin ≤ C q u := by
  have hCpos : 0 < C q u := C_pos hq hu.1 hu.2.2.1
  have hD9 : D u = 9 * C q u := D_eq_nine_C_of_P_zero hu.2.2.2
  have hint9 : Integrable (fun x => |u x| ^ (9 : ℝ)) μ :=
    integrable_rpow_between (by norm_num) (q_gt_nine hq).le hu.1 hu.2.1
  have hint2 := integrable_sq_of_memLp hu.1
  have hintq := integrable_rpow_of_memLp (q_pos hq) hu.2.1
  have hle9 : ∫ x : X, |u x| ^ (9 : ℝ) ≤ mass2 u + massQ q u := by
    unfold mass2 massQ
    rw [← integral_add hint2 hintq]
    exact integral_mono hint9 (hint2.add hintq) fun x =>
      rpow_le_sq_add_rpow (abs_nonneg _) (by norm_num) (q_gt_nine hq).le
  have hle13 : mass2 u + massQ q u ≤ 13 * C q u := by
    unfold C
    have h2 : 0 ≤ mass2 u := mass2_nonneg u
    have hq0 : 0 ≤ massQ q u := massQ_nonneg q u
    have hqle : q ≤ 21 / 2 := hq.2
    have hqp : 0 < q := q_pos hq
    have hmq : massQ q u ≤ (21 / 2) * (massQ q u / q) := by
      rw [mul_div_assoc', le_div_iff₀ hqp]
      nlinarith
    linarith
  have hI9 : ∫ x : X, |u x| ^ (9 : ℝ) ≤ 13 * C q u := hle9.trans hle13
  have hI90 : 0 ≤ ∫ x : X, |u x| ^ (9 : ℝ) :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hDhls : D u ≤ CHLS * (13 * C q u) ^ (4 / 3 : ℝ) := by
    calc D u ≤ CHLS * (∫ x : X, |u x| ^ (9 : ℝ)) ^ (4 / 3 : ℝ) :=
          D_le_hls (q_gt_nine hq).le hu.1 hu.2.1
      _ ≤ CHLS * (13 * C q u) ^ (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hI90 hI9 (by norm_num)) CHLS_pos.le
  rw [hD9, Real.mul_rpow (by norm_num) hCpos.le] at hDhls
  have hC43 : (C q u) ^ (4 / 3 : ℝ) = C q u * (C q u) ^ (1 / 3 : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one (C q u)]
    rw [← Real.rpow_add hCpos]
    norm_num
  rw [hC43] at hDhls
  have hstep : 9 ≤ CHLS * (13 : ℝ) ^ (4 / 3 : ℝ) * (C q u) ^ (1 / 3 : ℝ) := by
    have : C q u * 9 ≤ C q u * (CHLS * (13 : ℝ) ^ (4 / 3 : ℝ) * (C q u) ^ (1 / 3 : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left this hCpos
  have hpos_den : 0 < CHLS * (13 : ℝ) ^ (4 / 3 : ℝ) := by
    have := CHLS_pos; positivity
  have hbase : 9 / (CHLS * (13 : ℝ) ^ (4 / 3 : ℝ)) ≤ (C q u) ^ (1 / 3 : ℝ) := by
    rwa [div_le_iff₀ hpos_den, mul_comm]
  have hcube : (9 / (CHLS * (13 : ℝ) ^ (4 / 3 : ℝ))) ^ (3 : ℕ) ≤
      ((C q u) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hbase 3
  have hcr : ((C q u) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = C q u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le]
    norm_num
  simpa only [cMin, hcr] using hcube

lemma E_ge_cMin_quarter {q : ℝ} (hq : q ∈ I) {u : X → ℝ} (hu : admissible q u) :
    cMin / 4 ≤ E q u := by
  rw [E_eq_quarter_C_of_P_zero hu.2.2.2]
  linarith [C_ge_cMin hq hu]

def unitBallInd : X → ℝ :=
  Set.indicator (Metric.ball (0 : X) 1) (fun _ => (1 : ℝ))

lemma unitBallInd_memLp (r : ℝ≥0∞) : MemLp unitBallInd r μ := by
  have hmeas : MeasurableSet (Metric.ball (0 : X) 1) := Metric.isOpen_ball.measurableSet
  have hfin : μ (Metric.ball (0 : X) 1) < ∞ := measure_ball_lt_top
  exact memLp_indicator_const r hmeas.nullMeasurableSet (1 : ℝ) (Or.inr hfin.ne)

lemma unitBallInd_nonzero : ¬ (unitBallInd =ᵐ[μ] (fun _ => (0 : ℝ))) := by
  intro hz
  have hpos : 0 < μ (Metric.ball (0 : X) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hzero : μ (Metric.ball (0 : X) 1) = 0 := by
    have hsub : Metric.ball (0 : X) 1 ⊆ {x : X | unitBallInd x ≠ 0} := by
      intro x hx
      simp [unitBallInd]
      exact mem_ball_zero_iff.mp hx
    have hnull : μ {x : X | unitBallInd x ≠ 0} = 0 := by
      simpa only [Filter.EventuallyEq, ae_iff] using hz
    exact measure_mono_null hsub hnull
  exact hpos.ne' hzero

lemma unitBallInd_mass2 : mass2 unitBallInd = (μ (Metric.ball (0 : X) 1)).toReal := by
  unfold mass2 unitBallInd
  have h : ∀ x : X, |Set.indicator (Metric.ball (0 : X) 1) (fun _ => (1 : ℝ)) x| ^ (2 : ℕ) =
      Set.indicator (Metric.ball (0 : X) 1) (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : X) 1 <;> simp [hx]
  simp_rw [h]
  rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one]
  rfl

lemma unitBallInd_massQ {q : ℝ} (hq : 0 < q) :
    massQ q unitBallInd = (μ (Metric.ball (0 : X) 1)).toReal := by
  unfold massQ unitBallInd
  have h : ∀ x : X, |Set.indicator (Metric.ball (0 : X) 1) (fun _ => (1 : ℝ)) x| ^ q =
      Set.indicator (Metric.ball (0 : X) 1) (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : X) 1
    · simp [hx]
    · simp [hx, Real.zero_rpow hq.ne']
  simp_rw [h]
  rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one]
  rfl

lemma unitBallInd_D_pos : 0 < D unitBallInd :=
  D_pos (q := 10) (by norm_num) (unitBallInd_memLp 2) (unitBallInd_memLp (ENNReal.ofReal 10))
    unitBallInd_nonzero

def MMax : ℝ :=
  (729 / 4 : ℝ) * ((μ (Metric.ball (0 : X) 1)).toReal) ^ 4 / (D unitBallInd) ^ 3

lemma MMax_pos : 0 < MMax := by
  unfold MMax
  have hvol : 0 < (μ (Metric.ball (0 : X) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hD := unitBallInd_D_pos
  positivity

lemma exists_admissible_le_MMax {q : ℝ} (hq : q ∈ I) :
    ∃ u : X → ℝ, admissible q u ∧ E q u ≤ MMax := by
  have hu2 := unitBallInd_memLp 2
  have huq := unitBallInd_memLp (ENNReal.ofReal q)
  have hnz := unitBallInd_nonzero
  refine ⟨dilate (restoreScale q unitBallInd) unitBallInd,
    admissible_restore hq hu2 huq hnz, ?_⟩
  rw [E_restore_eq_J hq hu2 huq hnz]
  unfold J MMax C
  rw [unitBallInd_mass2, unitBallInd_massQ (q_pos hq)]
  have hvol : 0 ≤ (μ (Metric.ball (0 : X) 1)).toReal := ENNReal.toReal_nonneg
  have hC_le : (μ (Metric.ball (0 : X) 1)).toReal / 2 +
      (μ (Metric.ball (0 : X) 1)).toReal / q ≤ (μ (Metric.ball (0 : X) 1)).toReal := by
    have hq2 : (2 : ℝ) ≤ q := (q_gt_two hq).le
    have hdiv : (μ (Metric.ball (0 : X) 1)).toReal / q ≤
        (μ (Metric.ball (0 : X) 1)).toReal / 2 :=
      div_le_div_of_nonneg_left hvol (by norm_num) hq2
    linarith
  have hDpos := unitBallInd_D_pos
  have hC0 : 0 ≤ (μ (Metric.ball (0 : X) 1)).toReal / 2 +
      (μ (Metric.ball (0 : X) 1)).toReal / q := by
    exact add_nonneg (div_nonneg hvol (by norm_num)) (div_nonneg hvol (q_pos hq).le)
  have hpow : ((μ (Metric.ball (0 : X) 1)).toReal / 2 +
      (μ (Metric.ball (0 : X) 1)).toReal / q) ^ 4 ≤
      ((μ (Metric.ball (0 : X) 1)).toReal) ^ 4 :=
    pow_le_pow_left₀ hC0 hC_le 4
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by norm_num)) (pow_pos hDpos 3).le

def mInf (q : ℝ) : ℝ :=
  sInf (E q '' {w | admissible q w})

lemma bddBelow_E_image {q : ℝ} (hq : q ∈ I) :
    BddBelow (E q '' {w | admissible q w}) := by
  refine ⟨cMin / 4, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact E_ge_cMin_quarter hq hw

lemma nonempty_E_image {q : ℝ} (hq : q ∈ I) :
    (E q '' {w | admissible q w}).Nonempty := by
  obtain ⟨u, hu, _⟩ := exists_admissible_le_MMax hq
  exact ⟨E q u, u, hu, rfl⟩

lemma mInf_le_E {q : ℝ} (hq : q ∈ I) {u : X → ℝ} (hu : admissible q u) :
    mInf q ≤ E q u :=
  csInf_le (bddBelow_E_image hq) ⟨u, hu, rfl⟩

lemma mInf_le_J {q : ℝ} (hq : q ∈ I) {u : X → ℝ}
    (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hnz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ)))) :
    mInf q ≤ J q u := by
  rw [← E_restore_eq_J hq hu2 huq hnz]
  exact mInf_le_E hq (admissible_restore hq hu2 huq hnz)

lemma mInf_ge_cMin_quarter {q : ℝ} (hq : q ∈ I) :
    cMin / 4 ≤ mInf q := by
  refine le_csInf (nonempty_E_image hq) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact E_ge_cMin_quarter hq hw

lemma mInf_le_MMax {q : ℝ} (hq : q ∈ I) :
    mInf q ≤ MMax := by
  obtain ⟨u, hu, hle⟩ := exists_admissible_le_MMax hq
  exact (mInf_le_E hq hu).trans hle

lemma mInf_pos {q : ℝ} (hq : q ∈ I) : 0 < mInf q :=
  lt_of_lt_of_le (by linarith [cMin_pos]) (mInf_ge_cMin_quarter hq)

lemma mass2_congr_ae {u v : X → ℝ} (h : u =ᵐ[μ] v) : mass2 u = mass2 v :=
  integral_congr_ae (h.mono fun _ hx => by dsimp only; rw [hx])

lemma massQ_congr_ae {q : ℝ} {u v : X → ℝ} (h : u =ᵐ[μ] v) : massQ q u = massQ q v :=
  integral_congr_ae (h.mono fun _ hx => by dsimp only; rw [hx])

lemma C_congr_ae {q : ℝ} {u v : X → ℝ} (h : u =ᵐ[μ] v) : C q u = C q v := by
  unfold C; rw [mass2_congr_ae h, massQ_congr_ae h]

lemma pot_congr_ae {u v : X → ℝ} (h : u =ᵐ[μ] v) (x : X) : pot u x = pot v x :=
  integral_congr_ae (h.mono fun _ hy => by dsimp only; rw [hy])

lemma D_congr_ae {u v : X → ℝ} (h : u =ᵐ[μ] v) : D u = D v :=
  integral_congr_ae (h.mono fun x hx => by dsimp only; rw [pot_congr_ae h x, hx])

lemma E_congr_ae {q : ℝ} {u v : X → ℝ} (h : u =ᵐ[μ] v) : E q u = E q v := by
  unfold E; rw [C_congr_ae h, D_congr_ae h]

lemma P_congr_ae {q : ℝ} {u v : X → ℝ} (h : u =ᵐ[μ] v) : P q u = P q v := by
  unfold P; rw [C_congr_ae h, D_congr_ae h]

lemma V_congr_ae {u v : X → ℝ} (h : u =ᵐ[μ] v) : V u = V v :=
  integral_congr_ae (h.mono fun _ hx => by dsimp only; rw [hx])

lemma admissible_congr_ae {q : ℝ} {u v : X → ℝ} (h : u =ᵐ[μ] v) :
    admissible q u ↔ admissible q v := by
  unfold admissible
  rw [memLp_congr_ae h, memLp_congr_ae h, P_congr_ae h]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun hv0 => h3 (h.trans hv0), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun hu0 => h3 (h.symm.trans hu0), h4⟩

lemma mass2_abs (u : X → ℝ) : mass2 (fun x => |u x|) = mass2 u := by
  unfold mass2; simp only [abs_abs]

lemma massQ_abs (q : ℝ) (u : X → ℝ) : massQ q (fun x => |u x|) = massQ q u := by
  unfold massQ; simp only [abs_abs]

lemma C_abs (q : ℝ) (u : X → ℝ) : C q (fun x => |u x|) = C q u := by
  unfold C; rw [mass2_abs, massQ_abs]

lemma D_abs (u : X → ℝ) : D (fun x => |u x|) = D u := by
  unfold D pot; simp only [abs_abs]

lemma V_abs (u : X → ℝ) : V (fun x => |u x|) = V u := by
  unfold V; simp only [sq_abs]

lemma abs_min_one_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
  · rw [min_eq_right ha, min_eq_left hb]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_right hb]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

lemma abs_V_sub_le {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |V u - V v| ≤ ∫ x : X, |(u x) ^ 2 - (v x) ^ 2| := by
  have hint_u : Integrable (fun x => min (1 : ℝ) ((u x) ^ 2)) μ := by
    have hsq := integrable_sq_of_memLp hu
    refine hsq.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (continuous_const.min (continuous_pow 2)).comp_aestronglyMeasurable hu.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _)), sq_abs]
      exact min_le_right _ _
  have hint_v : Integrable (fun x => min (1 : ℝ) ((v x) ^ 2)) μ := by
    have hsq := integrable_sq_of_memLp hv
    refine hsq.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (continuous_const.min (continuous_pow 2)).comp_aestronglyMeasurable hv.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _)), sq_abs]
      exact min_le_right _ _
  have hsub : Integrable (fun x => |(u x) ^ 2 - (v x) ^ 2|) μ := by
    have hu2 : Integrable (fun x => (u x) ^ 2) μ := by simpa only [sq_abs] using integrable_sq_of_memLp hu
    have hv2 : Integrable (fun x => (v x) ^ 2) μ := by simpa only [sq_abs] using integrable_sq_of_memLp hv
    exact (hu2.sub hv2).abs
  unfold V
  rw [← integral_sub hint_u hint_v]
  calc |∫ x : X, (min (1 : ℝ) ((u x) ^ 2) - min (1 : ℝ) ((v x) ^ 2))|
      ≤ ∫ x : X, |min (1 : ℝ) ((u x) ^ 2) - min (1 : ℝ) ((v x) ^ 2)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : X => min (1 : ℝ) ((u x) ^ 2) - min (1 : ℝ) ((v x) ^ 2))
    _ ≤ ∫ x : X, |(u x) ^ 2 - (v x) ^ 2| :=
        integral_mono (hint_u.sub hint_v).abs hsub fun x => abs_min_one_sub_le _ _

end RedRadius
