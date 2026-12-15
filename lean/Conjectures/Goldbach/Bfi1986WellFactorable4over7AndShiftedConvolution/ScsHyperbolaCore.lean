import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMainTerm

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Dirichlet hyperbola, smooth telescoping dyadic partition, `(g, j)` reduction,
and trivial tail bounds (`ScsHyperbola`).

Reduces `|∑_{n ≤ x} τ₃(n) d(n + h) - ∑_{q ≤ Q} (2 * scsMainAP x q h - scsMainAP (q * Q) q h)|`
to `O_ε(x^(8/9 + ε))` plus `O((log x)^4)` smooth symmetric dyadic boxes `scsBoxErr`
satisfying `g * j < x^(1/9)`, `j ≤ g^2`, `1 ≤ A ≤ B ≤ C`, and `A * B * Q₀ > x^(8/9)`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology ContDiff

/-! ### 1. Smooth dyadic partition & smooth cutoff via `Real.smoothTransition` -/

/-- Smooth step function: `0` on `(-∞, 1/2]`, `1` on `[1, ∞)`, `ContDiff ℝ ∞`. -/
def scsDyadStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

/-- Smooth dyadic bump: `0` outside `(1/2, 2)`, `∈ [0, 1]`, telescopes to `1` on `[1, 2^K]`. -/
def scsDyadW0 (t : ℝ) : ℝ := scsDyadStep t - scsDyadStep (t / 2)

/-- Smooth upper cutoff at `1` with transition width `1 / P`: `1` on `(-∞, 1 - 1/P]`, `0` on `[1, ∞)`. -/
def scsCutP (P t : ℝ) : ℝ := 1 - Real.smoothTransition (P * (t - 1) + 1)

/-- Smooth top-shell `q'` weight: `scsDyadStep t * scsCutP P (t / θ)` (`1 ≤ θ ≤ 2`). -/
def scsTopW (P θ t : ℝ) : ℝ := scsDyadStep t * scsCutP P (t / θ)

theorem scsDyadStep_contDiff : ContDiff ℝ ∞ scsDyadStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem scsDyadW0_contDiff : ContDiff ℝ ∞ scsDyadW0 :=
  scsDyadStep_contDiff.sub (scsDyadStep_contDiff.comp (contDiff_id.div_const 2))

theorem scsCutP_contDiff (P : ℝ) : ContDiff ℝ ∞ (scsCutP P) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))

theorem scsTopW_contDiff (P θ : ℝ) : ContDiff ℝ ∞ (scsTopW P θ) :=
  scsDyadStep_contDiff.mul ((scsCutP_contDiff P).comp (contDiff_id.div_const θ))

theorem scsDyadStep_zero_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : scsDyadStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem scsDyadStep_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : scsDyadStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem scsDyadStep_nonneg (t : ℝ) : 0 ≤ scsDyadStep t :=
  Real.smoothTransition.nonneg _

theorem scsDyadStep_le_one (t : ℝ) : scsDyadStep t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem scsDyadW0_nonneg (t : ℝ) : 0 ≤ scsDyadW0 t := by
  unfold scsDyadW0 scsDyadStep
  by_cases ht : t ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · push Not at ht
    exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem scsDyadW0_le_one (t : ℝ) : scsDyadW0 t ≤ 1 := by
  unfold scsDyadW0
  linarith [scsDyadStep_le_one t, scsDyadStep_nonneg (t / 2)]

theorem scsDyadW0_zero_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : scsDyadW0 t = 0 := by
  unfold scsDyadW0
  rw [scsDyadStep_zero_of_le_half ht, scsDyadStep_zero_of_le_half (by linarith), sub_self]

theorem scsDyadW0_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : scsDyadW0 t = 0 := by
  unfold scsDyadW0
  rw [scsDyadStep_one_of_one_le (by linarith), scsDyadStep_one_of_one_le (by linarith), sub_self]

theorem scsCutP_nonneg (P t : ℝ) : 0 ≤ scsCutP P t := by
  unfold scsCutP; linarith [Real.smoothTransition.le_one (x := P * (t - 1) + 1)]

theorem scsCutP_le_one (P t : ℝ) : scsCutP P t ≤ 1 := by
  unfold scsCutP; linarith [Real.smoothTransition.nonneg (x := P * (t - 1) + 1)]

theorem scsCutP_one_of_le {P t : ℝ} (hP : 0 < P) (ht : t ≤ 1 - 1 / P) : scsCutP P t = 1 := by
  unfold scsCutP
  have h1 : P * (t - 1) + 1 ≤ 0 := by
    have hmul : P * (t - 1) ≤ P * (-(1 / P)) := mul_le_mul_of_nonneg_left (by linarith) hP.le
    have hcan : P * (-(1 / P)) = -1 := by field_simp [hP.ne']
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h1, sub_zero]

theorem scsCutP_zero_of_one_le {P t : ℝ} (hP : 0 < P) (ht : 1 ≤ t) : scsCutP P t = 0 := by
  unfold scsCutP
  have h1 : 1 ≤ P * (t - 1) + 1 := by nlinarith
  rw [Real.smoothTransition.one_of_one_le h1, sub_self]

theorem scsTopW_nonneg (P θ t : ℝ) : 0 ≤ scsTopW P θ t :=
  mul_nonneg (scsDyadStep_nonneg t) (scsCutP_nonneg P (t / θ))

theorem scsTopW_le_one (P θ t : ℝ) : scsTopW P θ t ≤ 1 :=
  mul_le_one₀ (scsDyadStep_le_one t) (scsCutP_nonneg P (t / θ)) (scsCutP_le_one P (t / θ))

theorem scsTopW_zero_of_le_half {P θ t : ℝ} (ht : t ≤ 1 / 2) : scsTopW P θ t = 0 := by
  unfold scsTopW; rw [scsDyadStep_zero_of_le_half ht, zero_mul]

theorem scsTopW_zero_of_ge_theta {P θ t : ℝ} (hP : 0 < P) (hθ : 0 < θ) (ht : θ ≤ t) :
    scsTopW P θ t = 0 := by
  unfold scsTopW
  rw [scsCutP_zero_of_one_le hP ((one_le_div hθ).mpr ht), mul_zero]

/-- Exact telescoping identity for `scsDyadW0`:
`∑ k ∈ range K, scsDyadW0 (t / 2^k) = scsDyadStep t - scsDyadStep (t / 2^K)`. -/
theorem sum_scsDyadW0_range (K : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range K, scsDyadW0 (t / (2 : ℝ) ^ k)) =
      scsDyadStep t - scsDyadStep (t / (2 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold scsDyadW0
    have hdiv : t / (2 : ℝ) ^ K / 2 = t / (2 : ℝ) ^ (K + 1) := by
      rw [pow_succ, div_div]
    rw [hdiv]; ring

/-- For `1 ≤ t ≤ 2^K`, the `K + 1` dyadic bumps `scsDyadW0 (t / 2^k)` sum to `1`. -/
theorem sum_scsDyadW0_eq_one {K : ℕ} {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ (2 : ℝ) ^ K) :
    (∑ k ∈ Finset.range (K + 1), scsDyadW0 (t / (2 : ℝ) ^ k)) = 1 := by
  rw [sum_scsDyadW0_range, scsDyadStep_one_of_one_le ht1, scsDyadStep_zero_of_le_half]
  · ring
  · rw [div_le_iff₀ (by positivity)]
    rw [pow_succ]; linarith

/-- Exact smooth partition of `[1, Q_top]` with top cutoff `scsTopW`:
for `1 ≤ t`, `2^K ≤ Q_top`, `θ = Q_top / 2^K`, the sum
`∑_{k < K} scsDyadW0 (t / 2^k) + scsTopW P θ (t / 2^K)` lies in `[0, 1]`, equals `1` on
`[1, Q_top * (1 - 1/P)]`, and equals `0` on `[Q_top, ∞)`. -/
theorem scs_top_partition_props {K : ℕ} {P Q_top : ℝ} (hP : 0 < P) (hQ : (2 : ℝ) ^ K ≤ Q_top) :
    let θ := Q_top / (2 : ℝ) ^ K
    let W := fun t : ℝ => (∑ k ∈ Finset.range K, scsDyadW0 (t / (2 : ℝ) ^ k)) + scsTopW P θ (t / (2 : ℝ) ^ K)
    (∀ t, 1 ≤ t → 0 ≤ W t ∧ W t ≤ 1) ∧
    (∀ t, 1 ≤ t → t ≤ Q_top * (1 - 1 / P) → W t = 1) ∧
    (∀ t, Q_top ≤ t → W t = 0) := by
  intro θ W
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hθ_ge1 : 1 ≤ θ := (one_le_div h2K).mpr hQ
  have hθ_pos : 0 < θ := by linarith
  have hW_eq : ∀ t, 1 ≤ t → W t = 1 - scsDyadStep (t / (2 : ℝ) ^ K) * (1 - scsCutP P (t / Q_top)) := fun t ht1 => by
    dsimp only [W, scsTopW]
    rw [sum_scsDyadW0_range, scsDyadStep_one_of_one_le ht1]
    have hdiv : t / (2 : ℝ) ^ K / θ = t / Q_top := by
      dsimp only [θ]; field_simp [h2K.ne', (h2K.trans_le hQ).ne']
    rw [hdiv]; ring
  refine ⟨fun t ht1 => ?_, fun t ht1 ht2 => ?_, fun t ht => ?_⟩
  · rw [hW_eq t ht1]
    have h1 := scsDyadStep_nonneg (t / (2 : ℝ) ^ K)
    have h2 := scsDyadStep_le_one (t / (2 : ℝ) ^ K)
    have h3 := scsCutP_nonneg P (t / Q_top)
    have h4 := scsCutP_le_one P (t / Q_top)
    constructor <;> nlinarith
  · rw [hW_eq t ht1, scsCutP_one_of_le hP ((div_le_iff₀ (h2K.trans_le hQ)).mpr (by linarith))]
    ring
  · have ht1 : 1 ≤ t := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (hQ.trans ht)
    rw [hW_eq t ht1, scsDyadStep_one_of_one_le ((one_le_div h2K).mpr (hQ.trans ht)),
      scsCutP_zero_of_one_le hP ((one_le_div (h2K.trans_le hQ)).mpr ht)]
    ring

/-- Uniform `C^r` derivative bounds for `scsDyadStep`, `scsDyadW0`, and `scsCutP P`. -/
theorem scs_smooth_iteratedDeriv_bounds (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧
      (∀ t : ℝ, |iteratedDeriv r scsDyadStep t| ≤ C_r) ∧
      (∀ t : ℝ, |iteratedDeriv r scsDyadW0 t| ≤ C_r) ∧
      (∀ P : ℝ, 0 < P → ∀ t : ℝ, |iteratedDeriv r (scsCutP P) t| ≤ C_r * P ^ r) := by
  have hst_cont : Continuous (iteratedDeriv r Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_iteratedDeriv r (WithTop.coe_le_coe.mpr le_top)
  have hconst_deriv : ∀ (k : ℕ) (c x : ℝ), k ≠ 0 → iteratedDeriv k (fun _ : ℝ => c) x = 0 := by
    intro k c x hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
    rw [h0]; clear h0 hk
    induction m generalizing x with
    | zero => simp
    | succ m ih => rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
  have hst_bd : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hst_cont.continuousOn
    refine ⟨max M₀ 1 + 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 2
    · exact (hM₀ x hx).trans (by linarith [le_max_left M₀ 1])
    · have hzero : iteratedDeriv r Real.smoothTransition x = if r = 0 then Real.smoothTransition x else 0 := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · rw [ite_eq_right hr0]
          have hlt_or_gt : x < -1 ∨ 2 < x := by
            simp only [Set.mem_Icc] at hx
            rcases lt_or_ge x (-1) with h | h
            · exact Or.inl h
            · exact Or.inr (lt_of_not_ge fun h2 => hx ⟨h, h2⟩)
          rcases hlt_or_gt with hlt | hgt
          · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [Iio_mem_nhds (by linarith : x < 0)] with y hy
              exact Real.smoothTransition.zero_of_nonpos hy.le
            rw [hev.iteratedDeriv_eq, hconst_deriv r 0 x hr0]
          · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
              filter_upwards [Ioi_mem_nhds (by linarith : 1 < x)] with y hy
              exact Real.smoothTransition.one_of_one_le hy.le
            rw [hev.iteratedDeriv_eq, hconst_deriv r 1 x hr0]
      rw [hzero]
      split_ifs
      · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        linarith [Real.smoothTransition.le_one (x := x), le_max_right M₀ 1]
      · rw [abs_zero]; positivity
  obtain ⟨M, hM_pos, hM⟩ := hst_bd
  have hcomp_aff : ∀ (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) (t : ℝ),
      iteratedDeriv k (fun u => f (a * u + b)) t = a ^ k * iteratedDeriv k f (a * t + b) := by
    intro f k
    induction k with
    | zero => intro a b t; simp
    | succ k ih =>
      intro a b t
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun u => f (a * u + b)) =
          fun u => a ^ k * iteratedDeriv k f (a * u + b) := funext fun u => ih a b u
      rw [hfun, deriv_const_mul_field]
      have hcomp : deriv (fun u => iteratedDeriv k f (a * u + b)) t =
          deriv (iteratedDeriv k f) (a * t + b) * a := by
        let g : ℝ → ℝ := fun v => iteratedDeriv k f (v + b)
        change deriv (fun u => g (a * u)) t = _
        rw [deriv_comp_mul_left]; dsimp only [g]; rw [deriv_comp_add_const]; ring
      rw [hcomp]; ring
  have hr_le_inf : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  refine ⟨2 * (2 : ℝ) ^ r * M + 2, by positivity, fun t => ?_, fun t => ?_, fun P hP t => ?_⟩
  · have h1 : scsDyadStep = fun u => Real.smoothTransition (2 * u + (-1)) := by
      funext u; unfold scsDyadStep; ring_nf
    rw [h1, hcomp_aff, abs_mul, abs_of_pos (by positivity)]
    have hbd := mul_le_mul_of_nonneg_left (hM (2 * t + -1)) (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity)
    have h2r : (0 : ℝ) ≤ (2 : ℝ) ^ r * M := by positivity
    linarith
  · have h1 : scsDyadW0 = scsDyadStep - fun u => scsDyadStep ((1 / 2) * u + 0) := by
      funext u; unfold scsDyadW0; simp only [Pi.sub_apply]; ring_nf
    have h2 : scsDyadStep = fun u => Real.smoothTransition (2 * u + (-1)) := by
      funext u; unfold scsDyadStep; ring_nf
    have hdiff1 : ContDiff ℝ r scsDyadStep := scsDyadStep_contDiff.of_le hr_le_inf
    have hdiff2 : ContDiff ℝ r (fun u => scsDyadStep ((1 / 2) * u + 0)) :=
      hdiff1.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    rw [h1, iteratedDeriv_sub (hdiff1.contDiffAt) (hdiff2.contDiffAt), hcomp_aff]
    refine (abs_sub _ _).trans ?_
    rw [h2, hcomp_aff, hcomp_aff, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r),
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ r)]
    have hb1 : (2 : ℝ) ^ r * |iteratedDeriv r Real.smoothTransition (2 * t + -1)| ≤ (2 : ℝ) ^ r * M :=
      mul_le_mul_of_nonneg_left (hM (2 * t + -1)) (by positivity)
    have hb2 : (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ r * |iteratedDeriv r Real.smoothTransition (2 * (1 / 2 * t + 0) + -1)|) ≤ M := by
      have hc : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
      rw [← mul_assoc, hc, one_mul]; exact hM (2 * (1 / 2 * t + 0) + -1)
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  · have h1 : scsCutP P = (fun _ : ℝ => (1 : ℝ)) - fun u => Real.smoothTransition (P * u + (1 - P)) := by
      funext u; unfold scsCutP; simp only [Pi.sub_apply]; ring_nf
    have hdiff_s : ContDiff ℝ r (fun u => Real.smoothTransition (P * u + (1 - P))) :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).of_le hr_le_inf
    rw [h1, iteratedDeriv_sub contDiffAt_const hdiff_s.contDiffAt, hcomp_aff]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [iteratedDeriv_zero, pow_zero, one_mul]
      have h0 := scsCutP_nonneg P t; have h1' := scsCutP_le_one P t
      unfold scsCutP at h0 h1'
      have heq : 1 - Real.smoothTransition (P * t + (1 - P)) = 1 - Real.smoothTransition (P * (t - 1) + 1) := by ring_nf
      rw [heq, abs_of_nonneg h0]; linarith
    · rw [hconst_deriv r 1 t hr0, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity)]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hb := mul_le_mul_of_nonneg_left (hM (P * t + (1 - P))) (show (0 : ℝ) ≤ P ^ r by positivity)
      have hMle : M ≤ 2 * (2 : ℝ) ^ r * M + 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right hMle (show (0 : ℝ) ≤ P ^ r by positivity)
      linarith

/-! ### 2. Divisor, `τ₃`, totient, and `scsShiftCoeff` `n^δ` bounds -/

/-- `d(n) ≤ C_δ * n^δ` for all `n ≥ 1`. -/
theorem card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C_d * (n : ℝ) ^ δ := by
  set P₀ : ℕ := max 2 ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  have hprime_pow : ∀ (p e : ℕ), p.Prime → 1 ≤ e →
      ((e + 1 : ℕ) : ℝ) ≤ (if p < P₀ then (2 / δ + 2) else 1) * ((p ^ e : ℕ) : ℝ) ^ δ := by
    intro p e hp he
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos e
    have hlog : (e : ℝ) * (δ * Real.log (p : ℝ)) ≤ ((p ^ e : ℕ) : ℝ) ^ δ := by
      have h1 := Real.add_one_le_exp ((e : ℝ) * (δ * Real.log (p : ℝ)))
      have h2 : Real.exp ((e : ℝ) * (δ * Real.log (p : ℝ))) = ((p ^ e : ℕ) : ℝ) ^ δ := by
        rw [Real.rpow_def_of_pos hpe_pos, Nat.cast_pow, Real.log_pow]; congr 1; ring
      linarith
    by_cases hlt : p < P₀
    · rw [ite_eq_left hlt]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        exact h1.trans (Real.log_le_log (by norm_num) hp2)
      have hpe_ge1 : (1 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ δ :=
        Real.one_le_rpow (by exact_mod_cast pow_pos hp.pos e) hδ.le
      have hmul : (e : ℝ) * (δ / 2) ≤ ((p ^ e : ℕ) : ℝ) ^ δ := by
        have hstep : (e : ℝ) * (δ / 2) ≤ (e : ℝ) * (δ * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg e)
        linarith
      have he_le : (e : ℝ) ≤ (2 / δ) * ((p ^ e : ℕ) : ℝ) ^ δ := by
        have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 / δ by positivity)
        have hcan : (2 / δ) * ((e : ℝ) * (δ / 2)) = (e : ℝ) := by field_simp [hδ.ne']
        linarith
      calc ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; rfl
        _ ≤ (2 / δ) * ((p ^ e : ℕ) : ℝ) ^ δ + ((p ^ e : ℕ) : ℝ) ^ δ := by linarith
        _ ≤ (2 / δ + 2) * ((p ^ e : ℕ) : ℝ) ^ δ := by
            have hpe_nn : (0 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ δ := by positivity
            linarith
    · rw [ite_eq_right hlt, one_mul]
      have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans (by omega : P₀ ≤ p))
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h2eq : (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp [hδ.ne']; norm_num
        rw [h2eq]; exact Real.rpow_le_rpow (by positivity) hp_ge hδ.le
      have h2pow : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        clear hlog he hpe_pos
        induction e with
        | zero => norm_num
        | succ k ih =>
          have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          calc ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            _ ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k := by linarith
            _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      calc ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := h2pow
        _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) h2le e
        _ = ((p ^ e : ℕ) : ℝ) ^ δ := by
            rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ δ) e, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity)]; congr 1; ring
  refine ⟨(2 / δ + 2) ^ P₀, by positivity, fun n hn => ?_⟩
  have hprod_d : ((n.divisors.card : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors (by omega : n ≠ 0)
    exact_mod_cast hnat
  rw [hprod_d]
  calc (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ ∏ p ∈ n.primeFactors, ((if p < P₀ then (2 / δ + 2) else 1) * ((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        exact hprime_pow p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)))
    _ = (∏ p ∈ n.primeFactors, if p < P₀ then (2 / δ + 2) else 1) *
        (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := Finset.prod_mul_distrib
    _ ≤ (2 / δ + 2) ^ P₀ * (n : ℝ) ^ δ := by
        have hl : (∏ p ∈ n.primeFactors, if p < P₀ then (2 / δ + 2) else 1) ≤ (2 / δ + 2) ^ P₀ := by
          rw [← Finset.prod_filter, Finset.prod_const]
          exact pow_le_pow_right₀ (by linarith [show (0 : ℝ) < 2 / δ by positivity])
            ((Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq
              (Finset.card_range P₀))
        have hprod_rpow : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ S, 0 ≤ f i) →
            (∏ i ∈ S, (f i) ^ δ) = (∏ i ∈ S, f i) ^ δ := by
          intro S f hnn
          induction S using Finset.cons_induction with
          | empty => simp [Real.one_rpow]
          | cons a s has ih =>
            rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hnn a (Finset.mem_cons_self a s))
              (Finset.prod_nonneg fun i hi => hnn i (Finset.mem_cons_of_mem hi)),
              ih (fun i hi => hnn i (Finset.mem_cons_of_mem hi))]
        have hr : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ δ) = (n : ℝ) ^ δ := by
          have hnat_prod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
            Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
          rw [hprod_rpow _ _ (fun _ _ => Nat.cast_nonneg _), ← Nat.cast_prod, hnat_prod]
        rw [hr]; exact mul_le_mul_of_nonneg_right hl (by positivity)

/-- `τ₃(n) ≤ d(n)^2 ≤ C_δ * n^δ` for all `n ≥ 1`. -/
theorem scsTau3_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ n : ℕ, 1 ≤ n → scsTau3 n ≤ C_t * (n : ℝ) ^ δ := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ / 2) (by positivity)
  refine ⟨C_d ^ 2, by positivity, fun n hn => ?_⟩
  have h1 : scsTau3 n ≤ ((n.divisors.card : ℕ) : ℝ) ^ 2 := by
    unfold scsTau3
    calc (∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ))
        ≤ ∑ _d ∈ n.divisors, ((n.divisors.card : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      _ = ((n.divisors.card : ℕ) : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, sq]
  calc scsTau3 n ≤ ((n.divisors.card : ℕ) : ℝ) ^ 2 := h1
    _ ≤ (C_d * (n : ℝ) ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hCd n hn) 2
    _ = C_d ^ 2 * (n : ℝ) ^ δ := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2; push_cast; ring

/-- `n / φ(n) ≤ d(n) ≤ C_δ * n^δ` for all `n ≥ 1`. -/
theorem div_totient_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_φ : ℝ, 0 < C_φ ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) / ((Nat.totient n : ℕ) : ℝ) ≤ C_φ * (n : ℝ) ^ δ := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow hδ
  refine ⟨C_d, hCd_pos, fun n hn => ?_⟩
  have hle : (n : ℝ) / ((Nat.totient n : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
    have hphi_pos : (0 : ℝ) < ((Nat.totient n : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
    rw [div_le_iff₀ hphi_pos]
    have hprod_phi : ((Nat.totient n : ℕ) : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hq := Nat.totient_eq_mul_prod_factors n
      have hcast : (((Nat.totient n : ℚ) : ℝ)) =
          (((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by exact_mod_cast hq
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
        Rat.cast_inv, one_div] using hcast
    have hprod_d : ((n.divisors.card : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
      have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
        Nat.card_divisors (by omega : n ≠ 0)
      exact_mod_cast hnat
    have hrew : ((n.divisors.card : ℕ) : ℝ) * ((Nat.totient n : ℕ) : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) * (1 - (1 : ℝ) / (p : ℝ))) := by
      rw [hprod_d, hprod_phi, Finset.prod_mul_distrib]; ring
    rw [hrew]
    refine le_mul_of_one_le_right (Nat.cast_nonneg n) ?_
    have hone_prod : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ S, 1 ≤ f p) → 1 ≤ ∏ p ∈ S, f p := by
      intro S f h1
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (h1 a (Finset.mem_cons_self a s))
          (ih fun p hp => h1 p (Finset.mem_cons_of_mem hp))
    refine hone_prod _ _ fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    have h2 : (2 : ℝ) ≤ ((n.factorization p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n.factorization p + 1)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp_pr.two_le)
      linarith
    nlinarith
  exact hle.trans (hCd n hn)

/-- Every divisor `j` of `scsRadSq g` satisfies `j ≤ g ^ 2`. -/
theorem dvd_scsRadSq_le_sq {g j : ℕ} (hg : 1 ≤ g) (hj : j ∣ scsRadSq g) : j ≤ g ^ 2 := by
  have hrad_dvd : (∏ p ∈ g.primeFactors, p) ∣ g := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : g ≠ 0)]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have he1 : 1 ≤ g.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization g ▸ hp))
    exact dvd_pow_self p (by omega)
  have hsq : scsRadSq g ∣ g ^ 2 := by
    unfold scsRadSq; rw [Finset.prod_pow]; exact pow_dvd_pow_of_dvd hrad_dvd 2
  exact Nat.le_of_dvd (pow_pos hg 2) (hj.trans hsq)

/-- Sum of `|scsShiftCoeff g j|` over all `g ∣ h` and `j ∣ rad(g)^2` is `O_δ(h^δ)`. -/
theorem sum_abs_scsShiftCoeff_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ h : ℕ, 1 ≤ h →
      (∑ g ∈ h.divisors, ∑ j ∈ (scsRadSq g).divisors, |scsShiftCoeff g j|) ≤ C_s * (h : ℝ) ^ δ := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ / 4) (by positivity)
  -- Pointwise: for each `g ≥ 1`, `∑_{j ∣ rad(g)^2} |scsShiftCoeff g j| ≤ ∏_{p ∣ g} 7 * (v_p(g) + 1)^2 ≤ d(g)^3`?
  -- Even cleaner: `7 (e + 1)^2 ≤ 7 * (e + 1)^2`, and `7 ≤ (e + 1)^3` for `e ≥ 1` (`7 ≤ 8`)!!
  -- So `7 (e + 1)^2 ≤ (e + 1)^5` for EVERY `e ≥ 1`!!
  -- Hence `∑_{j ∣ rad(g)^2} |scsShiftCoeff g j| ≤ d(g)^5`!!
  have hper_g : ∀ g : ℕ, 1 ≤ g →
      (∑ j ∈ (scsRadSq g).divisors, |scsShiftCoeff g j|) ≤ ((g.divisors.card : ℕ) : ℝ) ^ 5 := by
    intro g hg
    suffices h : ∀ (n g : ℕ), g.primeFactors.card = n → 1 ≤ g →
        (∑ j ∈ (scsRadSq g).divisors, |scsShiftCoeff g j|) ≤
          ∏ p ∈ g.primeFactors, (((g.factorization p + 1 : ℕ) : ℝ) ^ 5) by
      have h1 := h g.primeFactors.card g rfl hg
      have hprod_d : ((g.divisors.card : ℕ) : ℝ) = ∏ p ∈ g.primeFactors, ((g.factorization p + 1 : ℕ) : ℝ) := by
        have hnat : g.divisors.card = ∏ p ∈ g.primeFactors, (g.factorization p + 1) :=
          Nat.card_divisors (by omega : g ≠ 0)
        exact_mod_cast hnat
      rw [hprod_d, ← Finset.prod_pow]; exact h1
    intro n
    induction n with
    | zero =>
      intro g hcard hg1
      have hg_eq1 : g = 1 := by
        by_contra hne; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have := Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpg, by omega⟩⟩; omega
      subst hg_eq1
      simp [scsRadSq, scsShiftCoeff]
    | succ n ih =>
      intro g hcard hg1
      obtain ⟨p, hpm⟩ := Finset.card_pos.mp (by omega : 0 < g.primeFactors.card)
      have hp := Nat.prime_of_mem_primeFactors hpm
      set e := g.factorization p
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization g ▸ hpm))
      set g' := ordCompl[p] g
      have hg_eq : p ^ e * g' = g := Nat.ordProj_mul_ordCompl_eq_self g p
      have hg'1 : 1 ≤ g' := Nat.pos_of_ne_zero (Nat.ordCompl_pos p (by omega)).ne'
      have hp_not_g' : ¬ p ∣ g' := Nat.not_dvd_ordCompl hp (by omega)
      have hpf : g.primeFactors = insert p g'.primeFactors := by
        rw [← hg_eq, Nat.primeFactors_mul (pow_pos hp.pos e).ne' (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors]; ext q; simp
      have hp_notin : p ∉ g'.primeFactors := fun h => hp_not_g' (Nat.dvd_of_mem_primeFactors h)
      have hcard' : g'.primeFactors.card = n := by rw [hpf, Finset.card_insert_of_notMem hp_notin] at hcard; omega
      have hrad : scsRadSq g = p ^ 2 * scsRadSq g' := by
        unfold scsRadSq; rw [hpf, Finset.prod_insert hp_notin]
      have hcop_rad : (p ^ 2).Coprime (scsRadSq g') := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left 2
        unfold scsRadSq
        have hnot : ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ p) → ¬ p ∣ ∏ q ∈ S, q ^ 2 := by
          intro S; induction S using Finset.cons_induction with
          | empty => intro _; simp [hp.not_dvd_one]
          | cons q S _ ihS =>
            intro hAll hdvd; rw [Finset.prod_cons] at hdvd
            have ⟨hq, hqne⟩ := hAll q (Finset.mem_cons_self q S)
            rcases hp.dvd_mul.mp hdvd with h1 | h2
            · exact hqne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1)).symm
            · exact ihS (fun r hr => hAll r (Finset.mem_cons_of_mem hr)) h2
        exact hnot g'.primeFactors (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, fun h => hp_notin (h ▸ hq)⟩)
      rw [hrad, divisors_mul_eq_image_product hcop_rad,
        Finset.sum_image (fun x hx y hy h => divisors_mul_injOn hcop_rad hx hy h), Finset.sum_product]
      have hfac : ∀ d₁ ∈ (p ^ 2).divisors, ∀ d₂ ∈ (scsRadSq g').divisors,
          |scsShiftCoeff g (d₁ * d₂)| = |scsShiftLocal e (d₁.factorization p)| * |scsShiftCoeff g' d₂| := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁_dvd : d₁ ∣ p ^ 2 := Nat.dvd_of_mem_divisors hd₁
        have hd₂_dvd : d₂ ∣ scsRadSq g' := Nat.dvd_of_mem_divisors hd₂
        have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
        have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
        have hd_dvd : d₁ * d₂ ∣ scsRadSq g := hrad ▸ mul_dvd_mul hd₁_dvd hd₂_dvd
        unfold scsShiftCoeff
        rw [ite_eq_left hd_dvd, ite_eq_left hd₂_dvd, hpf, Finset.prod_insert hp_notin, abs_mul]
        congr 1
        · have hp_d₂ : d₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
            have : p ∣ 1 := hcop_rad.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by decide)) (h.trans hd₂_dvd)
            exact hp.not_dvd_one this
          rw [Nat.factorization_mul hd₁_pos.ne' hd₂_pos.ne', Finsupp.coe_add, Pi.add_apply, hp_d₂, add_zero]
        · congr 1; refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun h => hp_notin (h ▸ hq)
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hq_d₁ : d₁.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
            exact hqp ((Nat.prime_dvd_prime_iff_eq hq_pr hp).mp (hq_pr.dvd_of_dvd_pow (h.trans hd₁_dvd)))
          have hvk : g.factorization q = g'.factorization q := by
            rw [← hg_eq, Nat.factorization_mul (pow_pos hp.pos e).ne' (by omega), Finsupp.coe_add, Pi.add_apply,
              hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
          rw [hvk, Nat.factorization_mul hd₁_pos.ne' hd₂_pos.ne', Finsupp.coe_add, Pi.add_apply, hq_d₁, zero_add]
      have hrew : (∑ d₁ ∈ (p ^ 2).divisors, ∑ d₂ ∈ (scsRadSq g').divisors, |scsShiftCoeff g (d₁ * d₂)|) =
          (∑ d₁ ∈ (p ^ 2).divisors, |scsShiftLocal e (d₁.factorization p)|) *
          (∑ d₂ ∈ (scsRadSq g').divisors, |scsShiftCoeff g' d₂|) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ => hfac d₁ hd₁ d₂ hd₂
      rw [hrew, hpf, Finset.prod_insert hp_notin]
      have hloc : (∑ d₁ ∈ (p ^ 2).divisors, |scsShiftLocal e (d₁.factorization p)|) ≤ ((e + 1 : ℕ) : ℝ) ^ 5 := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, hp.factorization_pow, Finsupp.single_eq_same]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [scsShiftLocal]
        rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
        have hpow_le : (2 : ℝ) * ((e : ℝ) + 1) ^ 2 ≤ ((e : ℝ) + 1) ^ 5 := by
          have h2 : (2 : ℝ) ≤ (e : ℝ) + 1 := by linarith
          have hsq1 : (1 : ℝ) ≤ ((e : ℝ) + 1) ^ 2 := by nlinarith
          have hcube : (2 : ℝ) ≤ ((e : ℝ) + 1) ^ 3 := by
            calc (2 : ℝ) ≤ (e : ℝ) + 1 := h2
              _ = ((e : ℝ) + 1) * 1 := (mul_one _).symm
              _ ≤ ((e : ℝ) + 1) * ((e : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq1 (by linarith)
              _ = ((e : ℝ) + 1) ^ 3 := by ring
          calc (2 : ℝ) * ((e : ℝ) + 1) ^ 2 ≤ ((e : ℝ) + 1) ^ 3 * ((e : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_right hcube (sq_nonneg _)
            _ = ((e : ℝ) + 1) ^ 5 := by ring
        push_cast; linarith [hpow_le, sq_nonneg (e : ℝ)]
      have hprod_eq : (∏ q ∈ g'.primeFactors, (((g.factorization q + 1 : ℕ) : ℝ) ^ 5)) =
          ∏ q ∈ g'.primeFactors, (((g'.factorization q + 1 : ℕ) : ℝ) ^ 5) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := fun h => hp_notin (h ▸ hq)
        have hvk : g.factorization q = g'.factorization q := by
          rw [← hg_eq, Nat.factorization_mul (pow_pos hp.pos e).ne' (by omega), Finsupp.coe_add, Pi.add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
        rw [hvk]
      rw [hprod_eq]
      exact mul_le_mul hloc (ih g' hcard' hg'1) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  -- Now `∑_{g ∣ h} d(g)^5 ≤ d(h) * d(h)^5 = d(h)^6 ≤ C_d^6 * h^(3δ/2)`? Use `δ / 6`!
  obtain ⟨C_d6, hCd6_pos, hCd6⟩ := card_divisors_le_rpow (δ := δ / 6) (by positivity)
  refine ⟨C_d6 ^ 6, by positivity, fun h hh => ?_⟩
  have hstep : (∑ g ∈ h.divisors, ∑ j ∈ (scsRadSq g).divisors, |scsShiftCoeff g j|) ≤
      ((h.divisors.card : ℕ) : ℝ) ^ 6 := by
    calc _ ≤ ∑ g ∈ h.divisors, ((g.divisors.card : ℕ) : ℝ) ^ 5 :=
          Finset.sum_le_sum fun g hg => hper_g g (Nat.pos_of_mem_divisors hg)
      _ ≤ ∑ _g ∈ h.divisors, ((h.divisors.card : ℕ) : ℝ) ^ 5 := by
          refine Finset.sum_le_sum fun g hg => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 5
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg))
      _ = ((h.divisors.card : ℕ) : ℝ) ^ 6 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc _ ≤ ((h.divisors.card : ℕ) : ℝ) ^ 6 := hstep
    _ ≤ (C_d6 * (h : ℝ) ^ (δ / 6)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hCd6 h hh) 6
    _ = C_d6 ^ 6 * (h : ℝ) ^ δ := by
        rw [mul_pow, ← Real.rpow_natCast ((h : ℝ) ^ (δ / 6)) 6, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2; push_cast; ring

/-! ### 3. Exact Dirichlet hyperbola reduction for `∑_{n ≤ x} τ₃(n) d(n + h)` -/

/-- Exact arithmetic-progression count for `τ₃(n)` in `n ≡ -h (mod q)` up to `Y`. -/
def scsAP (Y : ℝ) (q h : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => q ∣ n + h), scsTau3 n

/-- Pointwise Dirichlet hyperbola identity for `d(m)` at cutoff `Q`. -/
private theorem card_divisors_hyperbola (m Q : ℕ) :
    ((m.divisors.card : ℕ) : ℝ) =
      2 * (((m.divisors.filter (fun q => q ≤ Q)).card : ℕ) : ℝ) -
      (((m.divisors.filter (fun q => q ≤ Q ∧ m / q ≤ Q)).card : ℕ) : ℝ) +
      (((m.divisors.filter (fun q => Q < q ∧ Q < m / q)).card : ℕ) : ℝ) := by
  have hbij : (m.divisors.filter (fun q => m / q ≤ Q)).card = (m.divisors.filter (fun q => q ≤ Q)).card := by
    refine Finset.card_bij (fun q _ => m / q) (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ heq => ?_) (fun d hd => ?_)
    · obtain ⟨hqm, hle⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hqm), (Nat.mem_divisors.mp hqm).2⟩, hle⟩
    · have hm0 : m ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq₁).1).2
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq₁).1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq₂).1)
      have hpos : 0 < m / q₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq₁).1))
        (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hq₁).1)
      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h1, heq, h2])
    · obtain ⟨hdm, hdle⟩ := Finset.mem_filter.mp hd
      have hm0 : m ≠ 0 := (Nat.mem_divisors.mp hdm).2
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hdm
      have hdiv_div : m / (m / d) = d := by
        refine (Nat.div_eq_iff_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hdm)) hdpos)
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hdm))).mpr ?_
        exact (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdm)).symm
      exact ⟨m / d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hdm), hm0⟩,
        by rw [hdiv_div]; exact hdle⟩, hdiv_div⟩
  have hpart : ∀ q ∈ m.divisors,
      (1 : ℝ) = (if q ≤ Q then 1 else 0) + (if m / q ≤ Q then 1 else 0) -
        (if q ≤ Q ∧ m / q ≤ Q then 1 else 0) + (if Q < q ∧ Q < m / q then 1 else 0) := fun q _ => by
    by_cases h1 : q ≤ Q <;> by_cases h2 : m / q ≤ Q
    · simp [h1, h2, not_lt.mpr h1]
    · simp [h1, h2, not_lt.mpr h1]
    · simp [h1, h2, not_lt.mpr h2]
    · have h1' : Q < q := not_le.mp h1; have h2' : Q < m / q := not_le.mp h2
      simp [h1, h2, h1', h2']
  have hsum : ((m.divisors.card : ℕ) : ℝ) = ∑ q ∈ m.divisors, (1 : ℝ) := by simp
  rw [hsum, Finset.sum_congr rfl hpart]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, hbij]
  ring

/-- Hyperbola reduction of `∑_{n ≤ x} τ₃(n) d(n + h)` to `2 * ∑ scsAP x - ∑ scsAP (q*Q)`
with error `O_δ(x^(2/3 + δ))`. -/
theorem scs_hyperbola_to_ap {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ (x : ℝ) (h : ℕ), 2 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
      let Q : ℕ := ⌊Real.sqrt x⌋₊
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) -
        ∑ q ∈ Finset.Icc 1 Q, (2 * scsAP x q h - scsAP ((q * Q : ℕ) : ℝ) q h)| ≤
        C_h * x ^ ((2 : ℝ) / 3 + δ) := by
  obtain ⟨C_t, hCt_pos, hCt⟩ := scsTau3_le_rpow (δ := δ / 3) (by positivity)
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ / 3) (by positivity)
  have hlog_bd : ∃ C_l : ℝ, 0 < C_l ∧ ∀ x : ℝ, 2 ≤ x → 1 + Real.log x ≤ C_l * x ^ (δ / 3) := by
    refine ⟨1 + 3 / δ, by positivity, fun x hx => ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (δ / 3) by positivity)
    rw [Real.log_rpow (by linarith)] at h1
    have h2 : (1 : ℝ) ≤ x ^ (δ / 3) := Real.one_le_rpow (by linarith) (by positivity)
    have h3 : Real.log x ≤ (3 / δ) * x ^ (δ / 3) := by
      have h0 : (0 : ℝ) ≤ 3 / δ := by positivity
      have := mul_le_mul_of_nonneg_left h1 h0
      have hcan : (3 / δ) * (δ / 3 * Real.log x) = Real.log x := by field_simp [hδ.ne']
      nlinarith
    nlinarith
  obtain ⟨C_l, hCl_pos, hCl⟩ := hlog_bd
  refine ⟨100 * (C_t * C_d * 2 ^ δ + C_t * C_l + 1), by positivity, fun x h hx2 hh hhx => ?_⟩
  intro Q
  have hxpos : 0 < x := by linarith
  have hQ1 : 1 ≤ Q := Nat.le_floor (by rw [Nat.cast_one, Real.one_le_sqrt]; linarith)
  have hQ_le : (Q : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hQ2_le : Q * Q ≤ ⌊x⌋₊ := Nat.le_floor (by
    have hsq : (Q : ℝ) ^ 2 ≤ x := by
      calc (Q : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = x := Real.sq_sqrt hxpos.le
    simpa [sq] using hsq)
  have hQ1_sq : x < ((Q + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : Real.sqrt x < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg x) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt hxpos.le] at h2; exact_mod_cast h2
  -- Expand LHS using `card_divisors_hyperbola`
  have hlhs_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) =
      2 * (∑ q ∈ Finset.Icc 1 Q, scsAP x q h) -
      (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => q ∣ n + h ∧ n + h ≤ q * Q), scsTau3 n) +
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ)) := by
    have h1 : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ) =
        2 * (∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h then scsTau3 n else 0) -
        (∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h ∧ n + h ≤ q * Q then scsTau3 n else 0) +
        scsTau3 n * ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ) := fun n hn => by
      rw [card_divisors_hyperbola (n + h) Q]
      have hnh_pos : 0 < n + h := by omega
      have hc1 : ((((n + h).divisors.filter (fun q => q ≤ Q)).card : ℕ) : ℝ) =
          ∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext q; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, hle⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hnh_pos, hle⟩, hd⟩
        · rintro ⟨⟨hq1, hle⟩, hd⟩; exact ⟨⟨hd, hnh_pos.ne'⟩, hle⟩
      have hc2 : ((((n + h).divisors.filter (fun q => q ≤ Q ∧ (n + h) / q ≤ Q)).card : ℕ) : ℝ) =
          ∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h ∧ n + h ≤ q * Q then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext q; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, hle, hdiv⟩
          have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hd hnh_pos
          refine ⟨⟨hq1, hle⟩, hd, ?_⟩
          calc n + h = q * ((n + h) / q) := (Nat.mul_div_cancel' hd).symm
            _ ≤ q * Q := Nat.mul_le_mul_left q hdiv
        · rintro ⟨⟨hq1, hle⟩, hd, hmul⟩
          refine ⟨⟨hd, hnh_pos.ne'⟩, hle, ?_⟩
          exact Nat.div_le_of_le_mul hmul
      rw [hc1, hc2, mul_add, mul_sub]
      have hs1 : scsTau3 n * (2 * ∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h then (1 : ℝ) else 0) =
          2 * ∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h then scsTau3 n else 0 := by
        rw [← mul_assoc, mul_comm (scsTau3 n) 2, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      have hs2 : scsTau3 n * (∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h ∧ n + h ≤ q * Q then (1 : ℝ) else 0) =
          ∑ q ∈ Finset.Icc 1 Q, if q ∣ n + h ∧ n + h ≤ q * Q then scsTau3 n else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [hs1, hs2]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by
        unfold scsAP; rw [Finset.sum_filter]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_filter]
  -- Subtract `∑ q ∈ Icc 1 Q, (2 * scsAP x q h - scsAP (q*Q) q h)`:
  -- Only two nonnegative error terms remain:
  -- E1 = ∑_{q ≤ Q} ∑_{n ∈ Icc 1 (q*Q), q ∣ n + h ∧ q*Q < n + h} τ₃(n)
  -- E2 = ∑_{n ≤ ⌊x⌋} τ₃(n) * #{q ∣ n+h : q > Q ∧ (n+h)/q > Q}
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) -
      (∑ q ∈ Finset.Icc 1 Q, (2 * scsAP x q h - scsAP ((q * Q : ℕ) : ℝ) q h)) =
      (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h), scsTau3 n) +
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ)) := by
    rw [hlhs_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmid : (∑ q ∈ Finset.Icc 1 Q, scsAP ((q * Q : ℕ) : ℝ) q h) -
        (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => q ∣ n + h ∧ n + h ≤ q * Q), scsTau3 n) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h), scsTau3 n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqQ_le : q * Q ≤ ⌊x⌋₊ := (Nat.mul_le_mul_right Q (Finset.mem_Icc.mp hq).2).trans hQ2_le
      unfold scsAP; rw [Nat.floor_natCast]
      have hsub_eq : (Finset.Icc 1 ⌊x⌋₊).filter (fun n => q ∣ n + h ∧ n + h ≤ q * Q) =
          (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ n + h ≤ q * Q) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hsub_eq]
      have hpart := Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h)) (fun n => n + h ≤ q * Q) scsTau3
      have hf1 : ((Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h)).filter (fun n => n + h ≤ q * Q) =
          (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ n + h ≤ q * Q) := by
        ext n; simp only [Finset.mem_filter]; tauto
      have hf2 : ((Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h)).filter (fun n => ¬ n + h ≤ q * Q) =
          (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h) := by
        ext n; simp only [Finset.mem_filter, not_le]; tauto
      rw [hf1, hf2] at hpart; linarith
    linarith
  rw [hdiff]
  -- Bound E1 ≤ C_t * x^(δ/3) * h * (1 + log x) ≤ C_t * C_l * x^(2/3 + δ)
  have hE1 : (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h), scsTau3 n) ≤
      2 * C_t * C_l * x ^ ((2 : ℝ) / 3 + δ) := by
    have hper_q : ∀ q ∈ Finset.Icc 1 Q,
        (∑ n ∈ (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h), scsTau3 n) ≤
        C_t * x ^ (δ / 3) * ((h : ℝ) / (q : ℝ)) := fun q hq => by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqQ_le : q * Q ≤ ⌊x⌋₊ := (Nat.mul_le_mul_right Q (Finset.mem_Icc.mp hq).2).trans hQ2_le
      set F := (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h)
      have hcard : (F.card : ℝ) ≤ (h : ℝ) / (q : ℝ) := by
        have hinj : Set.InjOn (fun n => (n + h) / q) (F : Set ℕ) := by
          intro n₁ hn₁ n₂ hn₂ heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2.1
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2.1
          have : n₁ + h = n₂ + h := by rw [← h1, heq, h2]
          omega
        have hsub : F.image (fun n => (n + h) / q) ⊆ Finset.Icc (Q + 1) (Q + h / q) := by
          intro r hr
          obtain ⟨n, hnF, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨hnI, hdvd, hgt⟩ := Finset.mem_filter.mp hnF
          have hmul := Nat.mul_div_cancel' hdvd
          have hr_gt : Q < (n + h) / q := by
            by_contra hle; push Not at hle
            have : n + h ≤ q * Q := hmul ▸ Nat.mul_le_mul_left q hle
            omega
          have hr_le : (n + h) / q ≤ Q + h / q := by
            have hn_le := (Finset.mem_Icc.mp hnI).2
            have : q * ((n + h) / q) ≤ q * Q + h := by omega
            have hsub' : (n + h) / q - Q ≤ h / q := by
              refine (Nat.le_div_iff_mul_le hq1).mpr ?_
              have hmul' : ((n + h) / q - Q) * q = q * ((n + h) / q) - q * Q := by
                rw [Nat.sub_mul, mul_comm _ q, mul_comm Q q]
              omega
            omega
          exact Finset.mem_Icc.mpr ⟨hr_gt, hr_le⟩
        have hcle : F.card ≤ h / q := by
          calc F.card = (F.image (fun n => (n + h) / q)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc (Q + 1) (Q + h / q)).card := Finset.card_le_card hsub
            _ = h / q := by
                rw [Nat.card_Icc]
                have hrew : Q + h / q + 1 = h / q + (Q + 1) := by ring
                rw [hrew, Nat.add_sub_cancel]
        calc (F.card : ℝ) ≤ ((h / q : ℕ) : ℝ) := by exact_mod_cast hcle
          _ ≤ (h : ℝ) / (q : ℝ) := Nat.cast_div_le
      calc (∑ n ∈ F, scsTau3 n) ≤ ∑ _n ∈ F, (C_t * x ^ (δ / 3)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnI := (Finset.mem_filter.mp hn).1
            have hn_le : (n : ℝ) ≤ x := ((by exact_mod_cast (Finset.mem_Icc.mp hnI).2 : (n : ℝ) ≤ (q * Q : ℕ)).trans
              (by exact_mod_cast hqQ_le)).trans (Nat.floor_le hxpos.le)
            exact (hCt n (Finset.mem_Icc.mp hnI).1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)) hCt_pos.le)
        _ = (F.card : ℝ) * (C_t * x ^ (δ / 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((h : ℝ) / (q : ℝ)) * (C_t * x ^ (δ / 3)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    have hharm : (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) ≤ 1 + Real.log x := by
      have hharmQ : ∀ M : ℕ, 1 ≤ M → (∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk
          · simp
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
            have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
              have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) by positivity)
              rw [Real.log_div (by positivity) (by positivity)] at h1
              have hinv : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
                have hk0 : (k : ℝ) ≠ 0 := by positivity
                have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                push_cast at hk10 ⊢; field_simp [hk0, hk10]; ring
              linarith
            linarith [ih hk1]
      have h1 := hharmQ Q hQ1
      have hlogQ : Real.log (Q : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hQ1)
          (hQ_le.trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩))
      linarith
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h), scsTau3 n)
        ≤ ∑ q ∈ Finset.Icc 1 Q, (C_t * x ^ (δ / 3) * ((h : ℝ) / (q : ℝ))) := Finset.sum_le_sum hper_q
      _ = C_t * x ^ (δ / 3) * (h : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ C_t * x ^ (δ / 3) * x ^ ((2 : ℝ) / 3) * (C_l * x ^ (δ / 3)) := by
          have hmul1 : C_t * x ^ (δ / 3) * (h : ℝ) ≤ C_t * x ^ (δ / 3) * x ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hhx (by positivity)
          exact mul_le_mul hmul1 (hharm.trans (hCl x hx2)) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = C_t * C_l * x ^ ((2 : ℝ) / 3 + 2 * δ / 3) := by
          have hpow : x ^ (δ / 3) * x ^ ((2 : ℝ) / 3) * x ^ (δ / 3) = x ^ ((2 : ℝ) / 3 + 2 * δ / 3) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
          calc C_t * x ^ (δ / 3) * x ^ ((2 : ℝ) / 3) * (C_l * x ^ (δ / 3))
              = C_t * C_l * (x ^ (δ / 3) * x ^ ((2 : ℝ) / 3) * x ^ (δ / 3)) := by ring
            _ = _ := by rw [hpow]
      _ ≤ 2 * C_t * C_l * x ^ ((2 : ℝ) / 3 + δ) := by
          have hxp : x ^ ((2 : ℝ) / 3 + 2 * δ / 3) ≤ x ^ ((2 : ℝ) / 3 + δ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          nlinarith [show 0 < C_t * C_l by positivity, show (0 : ℝ) < x ^ ((2 : ℝ) / 3 + δ) by positivity]
  -- Bound E2: only `n ∈ Icc 1 ⌊x⌋₊` with `n + h ≥ (Q + 1)^2 > x` survive, so at most `h` values of `n`!
  have hE2 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      scsTau3 n * ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ)) ≤
      2 * C_t * C_d * 2 ^ δ * x ^ ((2 : ℝ) / 3 + δ) := by
    set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => (Q + 1) * (Q + 1) ≤ n + h)
    have hzero : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ S →
        scsTau3 n * ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ) = 0 := by
      intro n hn hnot
      have hlt : n + h < (Q + 1) * (Q + 1) := not_le.mp fun hle => hnot (Finset.mem_filter.mpr ⟨hn, hle⟩)
      have hemp : (n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨hqd, hq1, hq2⟩ := Finset.mem_filter.mp hq
        have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hqd)
        have hge : (Q + 1) * (Q + 1) ≤ q * ((n + h) / q) := Nat.mul_le_mul hq1 hq2
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    have hScard : (S.card : ℝ) ≤ (h : ℝ) := by
      have hsub : S ⊆ Finset.Icc (⌊x⌋₊ + 1 - h) ⌊x⌋₊ := by
        intro n hn
        obtain ⟨hnI, hge⟩ := Finset.mem_filter.mp hn
        have hx_lt : ⌊x⌋₊ < (Q + 1) * (Q + 1) := by
          have : (⌊x⌋₊ : ℝ) < ((Q + 1 : ℕ) : ℝ) ^ 2 := (Nat.floor_le hxpos.le).trans_lt hQ1_sq
          rw [sq, ← Nat.cast_mul] at this; exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hnI).2⟩
      have hcle : S.card ≤ h := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hcle
    have hnh_le : ∀ n ∈ S, ((n + h : ℕ) : ℝ) ≤ 2 * x := fun n hn => by
      have hn_le : (n : ℝ) ≤ x :=
        (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
          (Nat.floor_le hxpos.le)
      have hh_le : (h : ℝ) ≤ x := hhx.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num) |>.trans_eq (Real.rpow_one x))
      push_cast; linarith
    calc (∑ n ∈ S, scsTau3 n * ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ))
        ≤ ∑ _n ∈ S, (C_t * x ^ (δ / 3)) * (C_d * (2 * x) ^ (δ / 3)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnI := (Finset.mem_filter.mp hn).1
          have hn_le : (n : ℝ) ≤ x :=
            (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hnI).2).trans (Nat.floor_le hxpos.le)
          have ht := (hCt n (Finset.mem_Icc.mp hnI).1).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)) hCt_pos.le)
          have hd_f : ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ) ≤
              (((n + h).divisors.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          have hd := hd_f.trans ((hCd (n + h) (by omega)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hnh_le n hn) (by positivity)) hCd_pos.le))
          exact mul_le_mul ht hd (Nat.cast_nonneg _) (by positivity)
      _ = (S.card : ℝ) * ((C_t * x ^ (δ / 3)) * (C_d * (2 * x) ^ (δ / 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x ^ ((2 : ℝ) / 3) * ((C_t * x ^ (δ / 3)) * (C_d * (2 ^ (δ / 3) * x ^ (δ / 3)))) := by
          rw [Real.mul_rpow (by norm_num) hxpos.le]
          exact mul_le_mul_of_nonneg_right (hScard.trans hhx) (by positivity)
      _ = C_t * C_d * 2 ^ (δ / 3) * x ^ ((2 : ℝ) / 3 + 2 * δ / 3) := by
          have hpow : x ^ ((2 : ℝ) / 3) * x ^ (δ / 3) * x ^ (δ / 3) = x ^ ((2 : ℝ) / 3 + 2 * δ / 3) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
          calc x ^ ((2 : ℝ) / 3) * (C_t * x ^ (δ / 3) * (C_d * (2 ^ (δ / 3) * x ^ (δ / 3))))
              = C_t * C_d * 2 ^ (δ / 3) * (x ^ ((2 : ℝ) / 3) * x ^ (δ / 3) * x ^ (δ / 3)) := by ring
            _ = _ := by rw [hpow]
      _ ≤ 2 * C_t * C_d * 2 ^ δ * x ^ ((2 : ℝ) / 3 + δ) := by
          have h2p : (2 : ℝ) ^ (δ / 3) ≤ (2 : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hxp : x ^ ((2 : ℝ) / 3 + 2 * δ / 3) ≤ x ^ ((2 : ℝ) / 3 + δ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hm := mul_le_mul h2p hxp (by positivity) (by positivity)
          nlinarith [show 0 < C_t * C_d by positivity, show (0 : ℝ) < (2 : ℝ) ^ δ * x ^ ((2 : ℝ) / 3 + δ) by positivity]
  have hE1_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q,
      ∑ n ∈ (Finset.Icc 1 (q * Q)).filter (fun n => q ∣ n + h ∧ q * Q < n + h), scsTau3 n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hE2_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      scsTau3 n * ((((n + h).divisors.filter (fun q => Q < q ∧ Q < (n + h) / q)).card : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg (add_nonneg hE1_nn hE2_nn)]
  nlinarith [show (0 : ℝ) < x ^ ((2 : ℝ) / 3 + δ) by positivity]

/-! ### 4. Exact `(g, j)` reduction of `scsAP Y q h - scsMainAP Y q h` -/

/-- Reduced coprime AP minus Main-Term discrepancy for `τ₃(u)` up to `Z` (`q' ∣ j*u + h₁`, `(q', h₁*j)=1`). -/
def scsRedDisc (Z : ℝ) (q' h₁ j : ℕ) : ℝ :=
  (∑ u ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun u => q' ∣ j * u + h₁), scsTau3 u) -
  (1 / ((Nat.totient q' : ℕ) : ℝ)) *
    ∑ u ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun u => u.Coprime q'), scsTau3 u

/-- Exact `(g, j)` identity for `scsAP Y q h - scsMainAP Y q h`:
with `g = gcd(h, q)`, `q' = q / g`, `h₁ = h / g`,
`scsAP Y q h - scsMainAP Y q h = ∑_{j ∣ rad(g)^2, (q', j)=1} scsShiftCoeff g j * scsRedDisc (Y / (g*j)) q' h₁ j`. -/
theorem scsAP_sub_scsMainAP_eq {Y : ℝ} (hY : 0 ≤ Y) {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    let g := Nat.gcd h q
    let q' := q / g
    let h₁ := h / g
    scsAP Y q h - scsMainAP Y q h =
      ∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j),
        scsShiftCoeff g j * scsRedDisc (Y / ((g * j : ℕ) : ℝ)) q' h₁ j := by
  intro g q' h₁
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q hh
  have hgq : g ∣ q := Nat.gcd_dvd_right h q
  have hgh : g ∣ h := Nat.gcd_dvd_left h q
  have hq'1 : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq hgq) hg1
  have hcop_hq : h₁.Coprime q' := Nat.coprime_div_gcd_div_gcd hg1
  -- Step 1: Reindex `n = g * m` on BOTH `scsAP` and `scsMainAP`
  have hap1 : scsAP Y q h =
      ∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => q' ∣ m + h₁), scsTau3 (g * m) := by
    unfold scsAP
    refine Finset.sum_bij (fun n _ => n / g) (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ heq => ?_)
      (fun m hm => ?_) (fun n hn => ?_)
    · obtain ⟨hnI, hqnh⟩ := Finset.mem_filter.mp hn
      have hgn : g ∣ n := (Nat.dvd_add_left hgh).mp (hgq.trans hqnh)
      have hdiv_dvd : q' ∣ n / g + h₁ := by
        obtain ⟨k, hk⟩ := hqnh
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hg1
        calc g * (n / g + h₁) = g * (n / g) + g * h₁ := by ring
          _ = n + h := by rw [Nat.mul_div_cancel' hgn, Nat.mul_div_cancel' hgh]
          _ = q * k := hk
          _ = (g * q') * k := by rw [Nat.mul_div_cancel' hgq]
          _ = g * (q' * k) := by ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hgn) hg1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, hdiv_dvd⟩
    · have h1 : g ∣ n₁ := (Nat.dvd_add_left hgh).mp (hgq.trans (Finset.mem_filter.mp hn₁).2)
      have h2 : g ∣ n₂ := (Nat.dvd_add_left hgh).mp (hgq.trans (Finset.mem_filter.mp hn₂).2)
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · obtain ⟨hmI, hq'm⟩ := Finset.mem_filter.mp hm
      have hgm_le : g * m ≤ ⌊Y⌋₊ := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg1).mp (Finset.mem_Icc.mp hmI).2
      have hqd : q ∣ g * m + h := by
        obtain ⟨k, hk⟩ := hq'm
        refine ⟨k, ?_⟩
        calc g * m + h = g * m + g * h₁ := by rw [Nat.mul_div_cancel' hgh]
          _ = g * (m + h₁) := by ring
          _ = g * (q' * k) := by rw [hk]
          _ = (g * q') * k := by ring
          _ = q * k := by rw [Nat.mul_div_cancel' hgq]
      exact ⟨g * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (Finset.mem_Icc.mp hmI).1, hgm_le⟩, hqd⟩,
        Nat.mul_div_cancel_left m hg1⟩
    · have hgn : g ∣ n := (Nat.dvd_add_left hgh).mp (hgq.trans (Finset.mem_filter.mp hn).2)
      rw [Nat.mul_div_cancel' hgn]
  have hmain1 : scsMainAP Y q h =
      (1 / ((Nat.totient q' : ℕ) : ℝ)) *
        ∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => m.Coprime q'), scsTau3 (g * m) := by
    unfold scsMainAP; rw [ite_eq_right (by omega)]
    congr 1
    refine Finset.sum_bij (fun n _ => n / g) (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ heq => ?_)
      (fun m hm => ?_) (fun n hn => ?_)
    · obtain ⟨hnI, hng⟩ := Finset.mem_filter.mp hn
      have hgn : g ∣ n := by dsimp only [g]; rw [← hng]; exact Nat.gcd_dvd_left n q
      have hcop : (n / g).Coprime q' := by
        have := Nat.coprime_div_gcd_div_gcd (m := n) (n := q) (hng.symm ▸ hg1)
        rwa [hng] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hgn) hg1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, hcop⟩
    · have h1 : g ∣ n₁ := by dsimp only [g]; rw [← (Finset.mem_filter.mp hn₁).2]; exact Nat.gcd_dvd_left n₁ q
      have h2 : g ∣ n₂ := by dsimp only [g]; rw [← (Finset.mem_filter.mp hn₂).2]; exact Nat.gcd_dvd_left n₂ q
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · obtain ⟨hmI, hmcop⟩ := Finset.mem_filter.mp hm
      have hgm_le : g * m ≤ ⌊Y⌋₊ := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg1).mp (Finset.mem_Icc.mp hmI).2
      have hgcd : Nat.gcd (g * m) q = g := by
        rw [← Nat.mul_div_cancel' hgq, Nat.gcd_mul_left, hmcop.gcd_eq_one, mul_one]
      exact ⟨g * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (Finset.mem_Icc.mp hmI).1, hgm_le⟩, hgcd⟩,
        Nat.mul_div_cancel_left m hg1⟩
    · have hgn : g ∣ n := by dsimp only [g]; rw [← (Finset.mem_filter.mp hn).2]; exact Nat.gcd_dvd_left n q
      rw [Nat.mul_div_cancel' hgn]
  -- Step 2: Apply `scsTau3_mul_eq_conv` to `g * m` and swap sums!
  have hap2 : scsAP Y q h =
      ∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j), scsShiftCoeff g j *
        ∑ u ∈ (Finset.Icc 1 ⌊Y / ((g * j : ℕ) : ℝ)⌋₊).filter (fun u => q' ∣ j * u + h₁), scsTau3 u := by
    rw [hap1]
    have hconv : (∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => q' ∣ m + h₁), scsTau3 (g * m)) =
        ∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => q' ∣ m + h₁),
          ∑ j ∈ (scsRadSq g).divisors, if j ∣ m then scsShiftCoeff g j * scsTau3 (m / j) else 0 :=
      Finset.sum_congr rfl fun m hm => scsTau3_mul_eq_conv hg1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [hconv, Finset.sum_comm]
    have hzero_ncop : ∀ j ∈ (scsRadSq g).divisors, j ∉ (scsRadSq g).divisors.filter (fun j => q'.Coprime j) →
        (∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => q' ∣ m + h₁),
          if j ∣ m then scsShiftCoeff g j * scsTau3 (m / j) else 0) = 0 := by
      intro j hj hnot
      have hnc : ¬ q'.Coprime j := fun hc => hnot (Finset.mem_filter.mpr ⟨hj, hc⟩)
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right]; intro hjm
      apply hnc
      have hq'm : q' ∣ m + h₁ := (Finset.mem_filter.mp hm).2
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd q' j ∣ h₁ := (Nat.dvd_add_right ((Nat.gcd_dvd_right q' j).trans hjm)).mp
        ((Nat.gcd_dvd_left q' j).trans hq'm)
      have hd2 : Nat.gcd q' j ∣ Nat.gcd h₁ q' := Nat.dvd_gcd hd1 (Nat.gcd_dvd_left q' j)
      rw [hcop_hq.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_ncop]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hj).1
    rw [← Finset.sum_filter, ← Finset.mul_sum, floor_div_nat_eq_div hY (Nat.mul_pos hg1 hj1)]
    congr 1
    refine Finset.sum_bij (fun m _ => m / j) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ heq => ?_)
      (fun u hu => ?_) (fun _ _ => rfl)
    · obtain ⟨hm1, hjm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmI, hq'm⟩ := Finset.mem_filter.mp hm1
      rw [← Nat.div_div_eq_div_mul]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hjm) hj1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, by rwa [Nat.mul_div_cancel' hjm]⟩
    · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, heq]
    · obtain ⟨huI, hq'u⟩ := Finset.mem_filter.mp hu
      have hju_le : j * u ≤ ⌊Y⌋₊ / g := by
        rw [← Nat.div_div_eq_div_mul] at huI
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj1).mp (Finset.mem_Icc.mp huI).2
      exact ⟨j * u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 (Finset.mem_Icc.mp huI).1, hju_le⟩, hq'u⟩, dvd_mul_right j u⟩,
        Nat.mul_div_cancel_left u hj1⟩
  have hmain2 : scsMainAP Y q h =
      ∑ j ∈ (scsRadSq g).divisors.filter (fun j => q'.Coprime j), scsShiftCoeff g j *
        ((1 / ((Nat.totient q' : ℕ) : ℝ)) *
          ∑ u ∈ (Finset.Icc 1 ⌊Y / ((g * j : ℕ) : ℝ)⌋₊).filter (fun u => u.Coprime q'), scsTau3 u) := by
    rw [hmain1]
    have hconv : (∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => m.Coprime q'), scsTau3 (g * m)) =
        ∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => m.Coprime q'),
          ∑ j ∈ (scsRadSq g).divisors, if j ∣ m then scsShiftCoeff g j * scsTau3 (m / j) else 0 :=
      Finset.sum_congr rfl fun m hm => scsTau3_mul_eq_conv hg1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [hconv, Finset.sum_comm, Finset.mul_sum]
    have hzero_ncop : ∀ j ∈ (scsRadSq g).divisors, j ∉ (scsRadSq g).divisors.filter (fun j => q'.Coprime j) →
        (1 / ((Nat.totient q' : ℕ) : ℝ)) *
          (∑ m ∈ (Finset.Icc 1 (⌊Y⌋₊ / g)).filter (fun m => m.Coprime q'),
            if j ∣ m then scsShiftCoeff g j * scsTau3 (m / j) else 0) = 0 := by
      intro j hj hnot
      have hnc : ¬ q'.Coprime j := fun hc => hnot (Finset.mem_filter.mpr ⟨hj, hc⟩)
      rw [Finset.sum_eq_zero, mul_zero]
      intro m hm; rw [ite_eq_right]; intro hjm
      exact hnc ((Finset.mem_filter.mp hm).2.symm.coprime_dvd_right hjm)
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_ncop]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hj).1
    have hcop_qj : q'.Coprime j := (Finset.mem_filter.mp hj).2
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc, mul_comm (1 / _), mul_assoc,
      floor_div_nat_eq_div hY (Nat.mul_pos hg1 hj1)]
    congr 2
    refine Finset.sum_bij (fun m _ => m / j) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ heq => ?_)
      (fun u hu => ?_) (fun _ _ => rfl)
    · obtain ⟨hm1, hjm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmI, hmcop⟩ := Finset.mem_filter.mp hm1
      rw [← Nat.div_div_eq_div_mul]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hjm) hj1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, hmcop.coprime_dvd_left (Nat.div_dvd_of_dvd hjm)⟩
    · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, heq]
    · obtain ⟨huI, hucop⟩ := Finset.mem_filter.mp hu
      have hju_le : j * u ≤ ⌊Y⌋₊ / g := by
        rw [← Nat.div_div_eq_div_mul] at huI
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj1).mp (Finset.mem_Icc.mp huI).2
      exact ⟨j * u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 (Finset.mem_Icc.mp huI).1, hju_le⟩,
          hcop_qj.symm.mul_left hucop⟩, dvd_mul_right j u⟩, Nat.mul_div_cancel_left u hj1⟩
  rw [hap2, hmain2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by unfold scsRedDisc; ring

/-! ### 5. Exact smooth dyadic box definition & trivial bounds -/

/-- Smooth symmetric dyadic box error for a fixed `(h₁, j, isSum2, Z₀, P, A, B, C, Q₀, W_q)`:
`Z(q') = if isSum2 then q' * Z₀ else Z₀`. -/
def scsBoxErr (h₁ j : ℕ) (isSum2 : Bool) (Z₀ P A B C Q₀ : ℝ) (W_q : ℝ → ℝ) : ℝ :=
  ∑ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
    W_q ((q' : ℝ) / Q₀) *
      ∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
        scsDyadW0 ((a : ℝ) / A) *
          ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
              scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))

/-- Exact `scsTau3 u` triple-counting representation. -/
theorem scsTau3_eq_sum_triples (u : ℕ) (hu : 1 ≤ u) :
    scsTau3 u = ∑ a ∈ Finset.Icc 1 u, ∑ b ∈ Finset.Icc 1 u, ∑ c ∈ Finset.Icc 1 u,
      if a * b * c = u then (1 : ℝ) else 0 := by
  unfold scsTau3
  have h1 : ∀ d ∈ u.divisors, (((u / d).divisors.card : ℕ) : ℝ) =
      ∑ b ∈ Finset.Icc 1 u, ∑ c ∈ Finset.Icc 1 u, if d * b * c = u then (1 : ℝ) else 0 := fun d hd => by
    have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hcard : (((u / d).divisors.card : ℕ) : ℝ) = ∑ b ∈ (u / d).divisors, (1 : ℝ) := by simp
    rw [hcard]
    have hinner : ∀ b ∈ Finset.Icc 1 u,
        (∑ c ∈ Finset.Icc 1 u, if d * b * c = u then (1 : ℝ) else 0) = if b ∈ (u / d).divisors then 1 else 0 := fun b hb => by
      have hb1 := (Finset.mem_Icc.mp hb).1
      by_cases hbd : b ∈ (u / d).divisors
      · rw [ite_eq_left hbd]
        have hbd_dvd : b ∣ u / d := Nat.dvd_of_mem_divisors hbd
        set c₀ := (u / d) / b
        have hc₀_mul : d * b * c₀ = u := by
          calc d * b * c₀ = d * (b * ((u / d) / b)) := by ring
            _ = d * (u / d) := by rw [Nat.mul_div_cancel' hbd_dvd]
            _ = u := Nat.mul_div_cancel' hd_dvd
        have hc₀_mem : c₀ ∈ Finset.Icc 1 u := Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hu hd_dvd) hd1) hbd_dvd) hb1,
            by nlinarith [Nat.mul_pos hd1 hb1]⟩
        rw [Finset.sum_eq_single c₀]
        · rw [ite_eq_left hc₀_mul]
        · intro c _ hne; rw [ite_eq_right]; intro heq; exact hne (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd1 hb1) (heq.trans hc₀_mul.symm))
        · intro hnot; exact False.elim (hnot hc₀_mem)
      · rw [ite_eq_right hbd]; refine Finset.sum_eq_zero fun c _ => ?_
        rw [ite_eq_right]; intro heq; apply hbd
        refine Nat.mem_divisors.mpr ⟨⟨c, ?_⟩, (Nat.div_pos (Nat.le_of_dvd hu hd_dvd) hd1).ne'⟩
        exact Nat.eq_of_mul_eq_mul_left hd1 (by rw [Nat.mul_div_cancel' hd_dvd, ← mul_assoc, heq])
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hbd, hne⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hbd (Nat.pos_of_ne_zero hne),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hbd).trans (Nat.div_le_self u d)⟩, hbd, hne⟩
    · rintro ⟨_, hbd, hne⟩; exact ⟨hbd, hne⟩
  rw [Finset.sum_congr rfl h1]
  have hsub : u.divisors ⊆ Finset.Icc 1 u := fun d hd =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hu (Nat.dvd_of_mem_divisors hd)⟩
  rw [Finset.sum_subset hsub]
  intro a ha hnot
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  rw [ite_eq_right]; intro heq; apply hnot
  exact Nat.mem_divisors.mpr ⟨⟨b * c, by rw [← mul_assoc, heq]⟩, by omega⟩

/-- Symmetry of `scsBoxErr` under permuting `(A, B, C)`: every box `(A, B, C)` equals a sorted box `A' ≤ B' ≤ C'`. -/
theorem scsBoxErr_perm_sort (h₁ j : ℕ) (isSum2 : Bool) (Z₀ P A B C Q₀ : ℝ) (W_q : ℝ → ℝ) :
    ∃ A' B' C' : ℝ, A' ≤ B' ∧ B' ≤ C' ∧
      ({A', B', C'} : Multiset ℝ) = {A, B, C} ∧
      scsBoxErr h₁ j isSum2 Z₀ P A B C Q₀ W_q = scsBoxErr h₁ j isSum2 Z₀ P A' B' C' Q₀ W_q := by
  -- First show `scsBoxErr` is symmetric in `(A, B)` and in `(B, C)`!
  have hsym_BC : ∀ X Y Z : ℝ, scsBoxErr h₁ j isSum2 Z₀ P X Y Z Q₀ W_q = scsBoxErr h₁ j isSum2 Z₀ P X Z Y Q₀ W_q := by
    intro X Y Z; unfold scsBoxErr
    refine Finset.sum_congr rfl fun q' _ => congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    have hmul : a * b * c = a * c * b := by ring
    have hbc : b * c = c * b := mul_comm b c
    rw [hmul, hbc]; ring
  have hsym_AB : ∀ X Y Z : ℝ, scsBoxErr h₁ j isSum2 Z₀ P X Y Z Q₀ W_q = scsBoxErr h₁ j isSum2 Z₀ P Y X Z Q₀ W_q := by
    intro X Y Z; unfold scsBoxErr
    refine Finset.sum_congr rfl fun q' hq' => congrArg _ ?_
    have hcop_hq : q'.Coprime h₁ := (Finset.mem_filter.mp hq').2.1
    -- Pull `a.Coprime q'` inside as `if a.Coprime q'` and notice `(a * b * c).Coprime q' ↔ a.Coprime q' ∧ (b * c).Coprime q'`
    -- AND `q' ∣ j * (a * b * c) + h₁ → a.Coprime q' ∧ b.Coprime q'`!
    have hrew : ∀ (U V : ℝ),
        (∑ a ∈ (Finset.Icc 1 ⌊2 * U⌋₊).filter (fun a => a.Coprime q'),
          scsDyadW0 ((a : ℝ) / U) *
            ∑ b ∈ Finset.Icc 1 ⌊2 * V⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * Z⌋₊,
              scsDyadW0 ((b : ℝ) / V) * scsDyadW0 ((c : ℝ) / Z) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
        ∑ a ∈ Finset.Icc 1 ⌊2 * U⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * V⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * Z⌋₊,
          scsDyadW0 ((a : ℝ) / U) * scsDyadW0 ((b : ℝ) / V) * scsDyadW0 ((c : ℝ) / Z) *
            scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (a * b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := fun U V => by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.Coprime q'
      · rw [ite_eq_left ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        have hcop_iff : (a * b * c).Coprime q' ↔ (b * c).Coprime q' := by
          rw [mul_assoc]; exact ⟨fun h => h.coprime_dvd_left (dvd_mul_left (b * c) a), fun h => ha.mul_left h⟩
        simp only [hcop_iff]; ring
      · rw [ite_eq_right ha]; symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        have hndvd : ¬ q' ∣ j * (a * b * c) + h₁ := by
          intro hdvd; apply ha; rw [Nat.coprime_iff_gcd_eq_one]
          have hd1 : Nat.gcd a q' ∣ h₁ := (Nat.dvd_add_right
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a q') b) c) j)).mp
            ((Nat.gcd_dvd_right a q').trans hdvd)
          have hd2 : Nat.gcd a q' ∣ Nat.gcd q' h₁ := Nat.dvd_gcd (Nat.gcd_dvd_right a q') hd1
          rw [hcop_hq.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2
        have hncop : ¬ (a * b * c).Coprime q' := fun h => ha (h.coprime_dvd_left ⟨b * c, by ring⟩)
        simp [hndvd, hncop]
    rw [hrew X Y, hrew Y X, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hmul : a * b * c = b * a * c := by ring
    rw [hmul]; ring
  -- Sort `(A, B, C)` into `(A', B', C')` with `A' ≤ B' ≤ C'` by ≤ 3 swaps!
  by_cases hAB : A ≤ B
  · by_cases hBC : B ≤ C
    · exact ⟨A, B, C, hAB, hBC, rfl, rfl⟩
    · have hCB : C ≤ B := le_of_not_ge hBC
      by_cases hAC : A ≤ C
      · refine ⟨A, C, B, hAC, hCB, ?_, hsym_BC A B C⟩
        ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
      · have hCA : C ≤ A := le_of_not_ge hAC
        refine ⟨C, A, B, hCA, hAB, ?_, (hsym_BC A B C).trans (hsym_AB A C B)⟩
        ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
  · have hBA : B ≤ A := le_of_not_ge hAB
    by_cases hAC : A ≤ C
    · refine ⟨B, A, C, hBA, hAC, ?_, hsym_AB A B C⟩
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    · have hCA : C ≤ A := le_of_not_ge hAC
      by_cases hBC : B ≤ C
      · refine ⟨B, C, A, hBC, hCA, ?_, (hsym_AB A B C).trans (hsym_BC B A C)⟩
        ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
      · have hCB : C ≤ B := le_of_not_ge hBC
        refine ⟨C, B, A, hCB, hBA, ?_, (hsym_AB A B C).trans ((hsym_BC B A C).trans (hsym_AB B C A))⟩
        ext x; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring

end Bfi47Scs
