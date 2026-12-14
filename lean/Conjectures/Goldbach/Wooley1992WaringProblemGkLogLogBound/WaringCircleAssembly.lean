import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleSingular
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleSingularPos
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleIntegral
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMajorArcs

/-!
# Hardy-Littlewood Circle Method Assembly for Wooley (1992)

Assembles the full Hardy-Littlewood circle method for Waring's problem using:
- Major-arc convolution lower bound (`WaringCircleMajorArcs.exists_majorArc_smooth_lower_bound`),
- Smooth number positive density (`SmoothDensityHyp`),
- Smooth Weyl sum mean-value bounds (`PermissibleExponentHyp`),
- Minor-arc `L^∞` saving (`MinorArcLinfHyp`, matching `WaringCircleMinorArcs.minorArc_smoothWeylSum_bound_of_delta`),
- Orthogonality and positivity (`WaringCircleCore.exists_sum_pow_of_integral_pos`).

Main results:
1. `exists_waring_repr_of_circle_hyp`: whenever `Δ < u_extra * σ`, every sufficiently large `N`
   is a sum of `4 * k + 2 * s + u_extra` `k`-th powers.
2. `wooley_waring_gk_bound_of_hyp`: combining `Δ(k, s) ≤ 1 / log k` for
   `2 * s ≥ k * (log k + log log k + 4)` with a minor-arc saving `σ = 1 / (C_min * k * log k)`
   yields `G(k) ≤ k * (log k + log log k + C)` for all `k ≥ 3`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 1: Basic Analytic Properties of Weyl Sums and Minor Arcs -/

/-- Continuity of the smooth Weyl sum `α ↦ smoothWeylSum k P R α`. -/
lemma continuous_smoothWeylSum (k P R : ℕ) : Continuous (smoothWeylSum k P R) := by
  unfold smoothWeylSum
  induction (smoothSet P R) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (continuous_eAdd_mul ((a ^ k : ℕ) : ℝ)).add ih

/-- Trivial triangle bound `‖weylSum k P α‖ ≤ P`. -/
lemma norm_weylSum_le (k P : ℕ) (α : ℝ) : ‖weylSum k P α‖ ≤ (P : ℝ) := by
  unfold weylSum
  calc
    ‖∑ x ∈ Finset.Icc 1 P, eAdd (α * ((x ^ k : ℕ) : ℝ))‖
        ≤ ∑ x ∈ Finset.Icc 1 P, ‖eAdd (α * ((x ^ k : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _x ∈ Finset.Icc 1 P, (1 : ℝ) := by simp_rw [norm_eAdd]
    _ = (P : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : P + 1 - 1 = P := by omega
      rw [this]

/-- 1-periodicity of `weylSum k P`. -/
lemma weylSum_periodic (k P : ℕ) (α : ℝ) : weylSum k P (α + 1) = weylSum k P α := by
  unfold weylSum
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [add_mul, one_mul]
  exact_mod_cast eAdd_add_int (α * ((x ^ k : ℕ) : ℝ)) (x ^ k : ℤ)

/-- 1-periodicity of `smoothWeylSum k P R`. -/
lemma smoothWeylSum_periodic (k P R : ℕ) (α : ℝ) :
    smoothWeylSum k P R (α + 1) = smoothWeylSum k P R α := by
  unfold smoothWeylSum
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [add_mul, one_mul]
  exact_mod_cast eAdd_add_int (α * ((x ^ k : ℕ) : ℝ)) (x ^ k : ℤ)

/-- 1-periodicity of the circle-method integrand `f(α)^m * g(α)^l * e(-α N)`. -/
lemma circleIntegrand_periodic (k m l P P₁ R N : ℕ) (α : ℝ) :
    weylSum k P (α + 1) ^ m * smoothWeylSum k P₁ R (α + 1) ^ l * eAdd (-(α + 1) * (N : ℝ)) =
      weylSum k P α ^ m * smoothWeylSum k P₁ R α ^ l * eAdd (-α * (N : ℝ)) := by
  rw [weylSum_periodic, smoothWeylSum_periodic]
  congr 1
  have hrew : -(α + 1) * (N : ℝ) = (-α * (N : ℝ)) + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hrew, eAdd_add_int]

/-- Continuity of the circle-method integrand `f(α)^m * g(α)^l * e(-α N)`. -/
lemma continuous_circleIntegrand (k m l P P₁ R N : ℕ) :
    Continuous (fun α : ℝ =>
      weylSum k P α ^ m * smoothWeylSum k P₁ R α ^ l * eAdd (-α * (N : ℝ))) := by
  have he : Continuous (fun α : ℝ => eAdd (-α * (N : ℝ))) := by
    have : (fun α : ℝ => eAdd (-α * (N : ℝ))) = fun α => eAdd (α * (-(N : ℝ))) :=
      funext (fun α => by congr 1; ring)
    rw [this]
    exact continuous_eAdd_mul _
  exact (((continuous_weylSum k P).pow m).mul ((continuous_smoothWeylSum k P₁ R).pow l)).mul he

/-- Minor arcs on the shifted unit interval `(Q / P^k, 1 + Q / P^k]`. -/
noncomputable def minorArcs (k P Q : ℕ) : Set ℝ :=
  Set.Ioc ((Q : ℝ) / (P : ℝ) ^ k) (1 + (Q : ℝ) / (P : ℝ) ^ k) \ majorArcs k P Q

/-- `minorArcs k P Q` is measurable. -/
lemma measurableSet_minorArcs (k P Q : ℕ) : MeasurableSet (minorArcs k P Q) :=
  measurableSet_Ioc.diff (measurableSet_majorArcs k P Q)

/-- Every `α ∈ minorArcs k P Q` satisfies `Q / P^k < |q * α - a|` for all `1 ≤ q ≤ Q`
and coprime `a : ℤ`. -/
lemma minorArc_diophantine_lb {k P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hQ2 : 2 * (Q : ℝ) ^ 2 < (P : ℝ) ^ k)
    {α : ℝ} (hα : α ∈ minorArcs k P Q)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) {a : ℤ} (hcop : Nat.Coprime a.natAbs q) :
    (Q : ℝ) / (P : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)| := by
  have hcop_int : Int.gcd a q = 1 := hcop
  have hlt := minorArc_not_close_to_rat hP hQ hQ2 hα.1 hα.2 hq1 hqQ hcop_int
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hmul : |(q : ℝ) * α - (a : ℝ)| = (q : ℝ) * |α - (a : ℝ) / (q : ℝ)| := by
    have h1 : (q : ℝ) * α - (a : ℝ) = (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) := by
      field_simp [hq_pos.ne']
    rw [h1, abs_mul, abs_of_pos hq_pos]
  rw [hmul]
  calc
    (Q : ℝ) / (P : ℝ) ^ k < |α - (a : ℝ) / (q : ℝ)| := hlt
    _ = 1 * |α - (a : ℝ) / (q : ℝ)| := (one_mul _).symm
    _ ≤ (q : ℝ) * |α - (a : ℝ) / (q : ℝ)| := mul_le_mul_of_nonneg_right hq_ge1 (abs_nonneg _)

/-- Splitting the unit-interval integral of a continuous 1-periodic function into major and minor arcs. -/
lemma integral_unit_eq_major_add_minor {k P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hQ3 : 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k) {F : ℝ → ℂ} (hF : Continuous F)
    (hper : ∀ x : ℝ, F (x + 1) = F x) :
    (∫ α in (0 : ℝ)..1, F α) =
      (∫ α in majorArcs k P Q, F α) + (∫ α in minorArcs k P Q, F α) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQ2 : 2 * (Q : ℝ) ^ 2 < (P : ℝ) ^ k := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    nlinarith
  set δ : ℝ := (Q : ℝ) / (P : ℝ) ^ k
  have hsub : majorArcs k P Q ⊆ Set.Ioc δ (1 + δ) := by
    intro α hα
    unfold majorArcs at hα
    rcases Set.mem_iUnion₂.mp hα with ⟨q, hq, hα'⟩
    rcases Set.mem_iUnion₂.mp hα' with ⟨a, ha, hα''⟩
    exact majorArc_subset_Ioc hP hQ hQ2 hq ha hα''
  rw [intervalIntegral_shift_one_periodic hF hper δ,
    intervalIntegral.integral_of_le (by linarith : δ ≤ 1 + δ)]
  have hunion : Set.Ioc δ (1 + δ) = majorArcs k P Q ∪ minorArcs k P Q :=
    (Set.union_sdiff_cancel hsub).symm
  have hdisj : Disjoint (majorArcs k P Q) (minorArcs k P Q) := disjoint_sdiff_self_right
  have hint_Ioc : IntegrableOn F (Set.Ioc δ (1 + δ)) :=
    hF.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_maj : IntegrableOn F (majorArcs k P Q) := hint_Ioc.mono_set hsub
  have hint_min : IntegrableOn F (minorArcs k P Q) := hint_Ioc.mono_set Set.sdiff_subset
  rw [hunion, MeasureTheory.setIntegral_union hdisj (measurableSet_minorArcs k P Q) hint_maj hint_min]

/-- Real-valued shift invariance for `smoothMeanValue`: integrating `‖g(α)‖^(2s)` over
`(δ, 1 + δ]` gives `smoothMeanValue k s P₁ R`. -/
lemma setIntegral_Ioc_smooth_norm_pow_eq (k s P₁ R : ℕ) (δ : ℝ) :
    (∫ α in Set.Ioc δ (1 + δ), ‖smoothWeylSum k P₁ R α‖ ^ (2 * s)) =
      smoothMeanValue k s P₁ R := by
  unfold smoothMeanValue
  rw [← intervalIntegral.integral_of_le (by linarith : δ ≤ 1 + δ)]
  have hper : Function.Periodic (fun α : ℝ => ‖smoothWeylSum k P₁ R α‖ ^ (2 * s)) 1 := by
    intro x
    simp only [smoothWeylSum_periodic]
  have h1 := hper.intervalIntegral_add_eq δ 0
  simp only [zero_add] at h1
  rw [add_comm (1 : ℝ) δ]
  exact h1

/-- Minor-arc integral bound from a uniform `L^∞` bound `B_inf` on `minorArcs k P Q`. -/
lemma norm_setIntegral_minorArcs_le {k s u_extra P P₁ Q R N : ℕ} {B_inf : ℝ}
    (hB_nonneg : 0 ≤ B_inf)
    (hinf : ∀ α ∈ minorArcs k P Q, ‖smoothWeylSum k P₁ R α‖ ≤ B_inf) :
    ‖∫ α in minorArcs k P Q,
        weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
          eAdd (-α * (N : ℝ))‖ ≤
      (P : ℝ) ^ (4 * k) * B_inf ^ u_extra * smoothMeanValue k s P₁ R := by
  set δ : ℝ := (Q : ℝ) / (P : ℝ) ^ k
  set F : ℝ → ℂ := fun α =>
    weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) * eAdd (-α * (N : ℝ))
  set G : ℝ → ℝ := fun α =>
    (P : ℝ) ^ (4 * k) * B_inf ^ u_extra * ‖smoothWeylSum k P₁ R α‖ ^ (2 * s)
  have hF_cont : Continuous F := continuous_circleIntegrand k (4 * k) (2 * s + u_extra) P P₁ R N
  have hG_cont : Continuous G :=
    continuous_const.mul ((continuous_smoothWeylSum k P₁ R).norm.pow (2 * s))
  have hF_norm_int : IntegrableOn (fun α => ‖F α‖) (minorArcs k P Q) :=
    (hF_cont.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set
      Set.sdiff_subset
  have hG_Ioc_int : IntegrableOn G (Set.Ioc δ (1 + δ)) :=
    hG_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hG_min_int : IntegrableOn G (minorArcs k P Q) := hG_Ioc_int.mono_set Set.sdiff_subset
  have hpt : ∀ α ∈ minorArcs k P Q, ‖F α‖ ≤ G α := by
    intro α hα
    dsimp only [F, G]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_eAdd, mul_one, pow_add]
    have hf : ‖weylSum k P α‖ ^ (4 * k) ≤ (P : ℝ) ^ (4 * k) :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_weylSum_le k P α) _
    have hg : ‖smoothWeylSum k P₁ R α‖ ^ u_extra ≤ B_inf ^ u_extra :=
      pow_le_pow_left₀ (norm_nonneg _) (hinf α hα) _
    calc
      ‖weylSum k P α‖ ^ (4 * k) *
          (‖smoothWeylSum k P₁ R α‖ ^ (2 * s) * ‖smoothWeylSum k P₁ R α‖ ^ u_extra)
          = (‖weylSum k P α‖ ^ (4 * k) * ‖smoothWeylSum k P₁ R α‖ ^ u_extra) *
              ‖smoothWeylSum k P₁ R α‖ ^ (2 * s) := by ring
      _ ≤ ((P : ℝ) ^ (4 * k) * B_inf ^ u_extra) * ‖smoothWeylSum k P₁ R α‖ ^ (2 * s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hf hg (by positivity) (by positivity)) (by positivity)
  calc
    ‖∫ α in minorArcs k P Q, F α‖
        ≤ ∫ α in minorArcs k P Q, ‖F α‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorArcs k P Q, G α :=
      MeasureTheory.setIntegral_mono_on hF_norm_int hG_min_int (measurableSet_minorArcs k P Q) hpt
    _ ≤ ∫ α in Set.Ioc δ (1 + δ), G α :=
      MeasureTheory.setIntegral_mono_set hG_Ioc_int
        (ae_of_all _ (fun α => by dsimp only [G]; positivity))
        (Filter.Eventually.of_forall Set.sdiff_subset)
    _ = (P : ℝ) ^ (4 * k) * B_inf ^ u_extra *
          ∫ α in Set.Ioc δ (1 + δ), ‖smoothWeylSum k P₁ R α‖ ^ (2 * s) := by
      dsimp only [G]
      exact MeasureTheory.integral_const_mul _ _
    _ = (P : ℝ) ^ (4 * k) * B_inf ^ u_extra * smoothMeanValue k s P₁ R := by
      rw [setIntegral_Ioc_smooth_norm_pow_eq]

/-! ## Section 2: Minor-Arc Hypothesis and Circle Method Assembly -/

/-- Minor-arc `L^∞` saving hypothesis for smooth Weyl sums, matching the exact signature of
`WaringCircleMinorArcs.minorArc_smoothWeylSum_bound_of_delta`. -/
def MinorArcLinfHyp (k : ℕ) (c_scale σ : ℝ) : Prop :=
  ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
    ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
        ∀ (P P₁ Q : ℕ) (α : ℝ),
          P₀ ≤ P →
          c_scale * (P : ℝ) ≤ (P₁ : ℝ) → P₁ ≤ P →
          ((P : ℝ) ^ ((1 : ℝ) / 4)) / 2 ≤ (Q : ℝ) →
          (∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℤ, Nat.Coprime a.natAbs q →
            (Q : ℝ) / (P : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)|) →
          ‖smoothWeylSum k P₁ (Nat.floor ((P₁ : ℝ) ^ η)) α‖ ≤
            C * (P₁ : ℝ) ^ ((1 : ℝ) - σ)

/-- Helper: for any `k ≥ 3`, `l ≥ 3`, and lower threshold `P_min_real ≥ 16`, there exists `N₀`
such that for all `N ≥ N₀`, the circle-method parameters
`P = ⌊(N/2)^(1/k)⌋`, `P₁ = ⌊(N/(4l))^(1/k)⌋`, `Q = ⌊P^(1/4)⌋` satisfy all required size,
scaling, and residual inequalities. -/
private lemma circle_params_spec {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    {P_min_real : ℝ} (hP_min_ge16 : 16 ≤ P_min_real) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ P P₁ Q : ℕ,
        P_min_real ≤ (P₁ : ℝ) ∧
        P₁ ≤ P ∧
        ((1 : ℝ) / (8 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) * (P : ℝ) ≤ (P₁ : ℝ) ∧
        (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 4) ∧
        ((P : ℝ) ^ ((1 : ℝ) / 4)) / 2 ≤ (Q : ℝ) ∧
        (P : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Q : ℝ) ∧
        2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k ∧
        ∀ (R : ℕ) (y : Fin l → ℕ), (∀ i, y i ∈ smoothSet P₁ R) →
          ∑ i, (y i) ^ k ≤ N ∧
          (P : ℝ) ^ k ≤ ((N - ∑ i, (y i) ^ k : ℕ) : ℝ) ∧
          ((N - ∑ i, (y i) ^ k : ℕ) : ℝ) ≤ 3 * (P : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  set c_scale : ℝ := ((1 : ℝ) / (8 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ))
  have hc_scale_pos : 0 < c_scale := by
    dsimp only [c_scale]; exact Real.rpow_pos_of_pos (by positivity) _
  set ratio_P : ℝ := ((1 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - ((1 / 3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
  have hratio_P_pos : 0 < ratio_P := by
    dsimp only [ratio_P]
    have hlt : (1 / 3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) < (1 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by positivity)
    linarith
  set ratio_P1 : ℝ :=
    ((1 / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) - ((1 / (8 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)))
  have hratio_P1_pos : 0 < ratio_P1 := by
    dsimp only [ratio_P1]
    have hlt : (1 / (8 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) <
        (1 / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) := by
      refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  set N_thresh : ℝ :=
    max (max (4 * (l : ℝ) * (P_min_real + 1) ^ k) ((1 / ratio_P) ^ k + 1))
      ((1 / ratio_P1) ^ k + 1)
  refine ⟨Nat.ceil N_thresh + 1, fun N hN => ?_⟩
  set P : ℕ := Nat.floor (((N : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)))
  set P₁ : ℕ := Nat.floor (((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)))
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 4))
  refine ⟨P, P₁, Q, ?_⟩
  have hN_ge_thresh : N_thresh ≤ (N : ℝ) := by
    have h1 : (Nat.ceil N_thresh : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil N_thresh ≤ N)
    exact (Nat.le_ceil N_thresh).trans h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 : (4 * (l : ℝ) * (P_min_real + 1) ^ k) ≤ N_thresh :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (0 : ℝ) < 4 * (l : ℝ) * (P_min_real + 1) ^ k := by
      have : (0 : ℝ) < P_min_real + 1 := by linarith
      positivity
    linarith
  have hP1_ge_min : P_min_real ≤ (P₁ : ℝ) := by
    have h1 : 4 * (l : ℝ) * (P_min_real + 1) ^ k ≤ (N : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge_thresh
    have h2 : (P_min_real + 1) ^ k ≤ (N : ℝ) / (4 * (l : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : P_min_real + 1 ≤ ((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hpos : (0 : ℝ) ≤ P_min_real + 1 := by linarith
      calc
        P_min_real + 1 = ((P_min_real + 1) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_mul hpos, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
        _ = ((P_min_real + 1) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ ((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
    have hfl := Nat.sub_one_lt_floor (((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)))
    linarith
  have hP1_le_P : P₁ ≤ P := by
    refine Nat.floor_mono (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hP_ge16 : (16 : ℝ) ≤ (P : ℝ) :=
    hP_min_ge16.trans (hP1_ge_min.trans (by exact_mod_cast hP1_le_P))
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hP_qtr_ge2 : (2 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = ((16 : ℝ)) ^ ((1 : ℝ) / 4) := by norm_num
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hP_ge16 (by norm_num)
  have hQ_ge_half : ((P : ℝ) ^ ((1 : ℝ) / 4)) / 2 ≤ (Q : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((P : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  have hQ3 : 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k := by
    have hQ3_le : (Q : ℝ) ^ 3 ≤ (P : ℝ) ^ ((3 : ℝ) / 4) := by
      calc
        (Q : ℝ) ^ 3 ≤ ((P : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := pow_le_pow_left₀ (by positivity) hQ_le 3
        _ = (P : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; norm_num
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
    have hlt1 : 2 * (P : ℝ) ^ ((3 : ℝ) / 4) < (P : ℝ) ^ (3 : ℝ) := by
      have hP2_gt : (2 : ℝ) < (P : ℝ) ^ ((9 : ℝ) / 4) := by
        calc
          (2 : ℝ) < 16 := by norm_num
          _ ≤ (P : ℝ) := hP_ge16
          _ = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (P : ℝ) ^ ((9 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      calc
        2 * (P : ℝ) ^ ((3 : ℝ) / 4) < (P : ℝ) ^ ((9 : ℝ) / 4) * (P : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_lt_mul_of_pos_right hP2_gt (Real.rpow_pos_of_pos hP_pos _)
        _ = (P : ℝ) ^ (3 : ℝ) := by rw [← Real.rpow_add hP_pos]; norm_num
    have hle2 : (P : ℝ) ^ (3 : ℝ) ≤ (P : ℝ) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hP1 hk_ge3
    linarith
  have hP1_ge_cscale : c_scale * (P : ℝ) ≤ (P₁ : ℝ) := by
    have hN_ge_r1 : (1 / ratio_P1) ^ k ≤ (N : ℝ) := by
      have h1 : (1 / ratio_P1) ^ k + 1 ≤ N_thresh := le_max_right _ _
      linarith
    have hN1k : 1 / ratio_P1 ≤ (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      calc
        1 / ratio_P1 = ((1 / ratio_P1) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
        _ = ((1 / ratio_P1) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hN_ge_r1 (by positivity)
    have h1_le_diff : (1 : ℝ) ≤ ratio_P1 * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rwa [one_div, inv_le_iff_one_le_mul₀' hratio_P1_pos] at hN1k
    have hfl := Nat.sub_one_lt_floor (((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)))
    have hP_le : (P : ℝ) ≤ ((N : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)) := Nat.floor_le (by positivity)
    have hN4l : ((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) =
        ((1 / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [show (N : ℝ) / (4 * (l : ℝ)) = (1 / (4 * (l : ℝ))) * (N : ℝ) by ring,
        Real.mul_rpow (by positivity) hN_pos.le]
    have hP_le_N : (P : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      hP_le.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    have hmul_c : c_scale * (P : ℝ) ≤
        ((1 / (8 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hP_le_N hc_scale_pos.le
    dsimp only [ratio_P1] at h1_le_diff
    linarith
  have hres : ∀ (R : ℕ) (y : Fin l → ℕ), (∀ i, y i ∈ smoothSet P₁ R) →
      ∑ i, (y i) ^ k ≤ N ∧
      (P : ℝ) ^ k ≤ ((N - ∑ i, (y i) ^ k : ℕ) : ℝ) ∧
      ((N - ∑ i, (y i) ^ k : ℕ) : ℝ) ≤ 3 * (P : ℝ) ^ k := by
    have hP1k_le : (P₁ : ℝ) ^ k ≤ (N : ℝ) / (4 * (l : ℝ)) := by
      have h1 : (P₁ : ℝ) ≤ ((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) :=
        Nat.floor_le (by positivity)
      calc
        (P₁ : ℝ) ^ k ≤ (((N : ℝ) / (4 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
        _ = (N : ℝ) / (4 * (l : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    have hPk_le : (P : ℝ) ^ k ≤ (N : ℝ) / 2 := by
      have h1 : (P : ℝ) ≤ ((N : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)) := Nat.floor_le (by positivity)
      calc
        (P : ℝ) ^ k ≤ (((N : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
        _ = (N : ℝ) / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    have hN_le_3Pk : (N : ℝ) ≤ 3 * (P : ℝ) ^ k := by
      have hN_ge_rP : (1 / ratio_P) ^ k ≤ (N : ℝ) := by
        have h1 : (1 / ratio_P) ^ k + 1 ≤ N_thresh := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have hN1k : 1 / ratio_P ≤ (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        calc
          1 / ratio_P = ((1 / ratio_P) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
          _ = ((1 / ratio_P) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hN_ge_rP (by positivity)
      have h1_le_diff : (1 : ℝ) ≤ ratio_P * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        rwa [one_div, inv_le_iff_one_le_mul₀' hratio_P_pos] at hN1k
      have hfl := Nat.sub_one_lt_floor (((N : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)))
      have hN2 : ((N : ℝ) / 2) ^ ((1 : ℝ) / (k : ℝ)) =
          ((1 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [show (N : ℝ) / 2 = (1 / 2 : ℝ) * (N : ℝ) by ring,
          Real.mul_rpow (by norm_num) hN_pos.le]
      have hN3 : ((N : ℝ) / 3) ^ ((1 : ℝ) / (k : ℝ)) =
          ((1 / 3 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [show (N : ℝ) / 3 = (1 / 3 : ℝ) * (N : ℝ) by ring,
          Real.mul_rpow (by norm_num) hN_pos.le]
      have hP_ge_N3 : ((N : ℝ) / 3) ^ ((1 : ℝ) / (k : ℝ)) ≤ (P : ℝ) := by
        dsimp only [ratio_P] at h1_le_diff
        linarith
      have hpow : (N : ℝ) / 3 ≤ (P : ℝ) ^ k := by
        calc
          (N : ℝ) / 3 = (((N : ℝ) / 3) ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              one_div_mul_cancel hk_pos.ne', Real.rpow_one]
          _ ≤ (P : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hP_ge_N3 k
      linarith
    intro R y hy
    have hsum_le : ((∑ i : Fin l, (y i) ^ k : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
      calc
        ((∑ i : Fin l, (y i) ^ k : ℕ) : ℝ) = ∑ i : Fin l, ((y i : ℝ) ^ k) := by
          rw [Nat.cast_sum]; simp only [Nat.cast_pow]
        _ ≤ ∑ _i : Fin l, (P₁ : ℝ) ^ k := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hyi : y i ≤ P₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hy i)).1).2
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hyi) k
        _ = (l : ℝ) * (P₁ : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (l : ℝ) * ((N : ℝ) / (4 * (l : ℝ))) := mul_le_mul_of_nonneg_left hP1k_le hl_pos.le
        _ = (N : ℝ) / 4 := by field_simp [hl_pos.ne']
    have hsum_le_N : ∑ i : Fin l, (y i) ^ k ≤ N := by
      exact_mod_cast (by linarith : ((∑ i : Fin l, (y i) ^ k : ℕ) : ℝ) ≤ (N : ℝ))
    refine ⟨hsum_le_N, ?_, ?_⟩
    · rw [Nat.cast_sub hsum_le_N]; linarith
    · rw [Nat.cast_sub hsum_le_N]
      have h0 : (0 : ℝ) ≤ ((∑ i : Fin l, (y i) ^ k : ℕ) : ℝ) := by positivity
      linarith
  have hQ_fl : (P : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Q : ℝ) :=
    Nat.sub_one_lt_floor ((P : ℝ) ^ ((1 : ℝ) / 4))
  exact ⟨hP1_ge_min, hP1_le_P, hP1_ge_cscale, hQ_le, hQ_ge_half, hQ_fl, hQ3, hres⟩

/-- Helper: combine major-arc lower bound and minor-arc upper bound for fixed parameters
`P, P₁, Q, R, N` to conclude that the unit-interval circle integral has positive real part. -/
private lemma circle_integral_pos_of_bounds
    {k s u_extra P P₁ Q R N : ℕ} {Δ_val σ ε c_scale c_maj c_sm C_mv C_inf : ℝ}
    (hP_ge1 : 1 ≤ P) (hP1_ge1 : 1 ≤ P₁) (hQ_ge1 : 1 ≤ Q)
    (hQ3 : 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k)
    (hc_scale_pos : 0 < c_scale) (hc_maj_pos : 0 < c_maj) (hc_sm_pos : 0 < c_sm)
    (hC_mv_pos : 0 < C_mv) (hC_inf_pos : 0 < C_inf)
    (hε_eq : ε = ((u_extra : ℝ) * σ - Δ_val) / 2)
    (hP1_ge_cscale : c_scale * (P : ℝ) ≤ (P₁ : ℝ))
    (hmaj_card : c_maj * ((smoothSet P₁ R).card : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k) ≤
      (∫ α in majorArcs k P Q,
        weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
          eAdd (-α * (N : ℝ))).re)
    (hsm_card : c_sm * (P₁ : ℝ) ≤ ((smoothSet P₁ R).card : ℝ))
    (hinf_on : ∀ α ∈ minorArcs k P Q,
      ‖smoothWeylSum k P₁ R α‖ ≤ C_inf * (P₁ : ℝ) ^ ((1 : ℝ) - σ))
    (hmv_val : smoothMeanValue k s P₁ R ≤
      C_mv * (P₁ : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) + Δ_val + ε))
    (hK_gt : 2 * C_inf ^ u_extra * C_mv /
      (c_maj * c_sm ^ (2 * s + u_extra) * c_scale ^ k) < (P₁ : ℝ) ^ ε) :
    0 < (∫ α in (0 : ℝ)..1,
      weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
        eAdd (-α * (N : ℝ))).re := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_ge1
  have hP1_pos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast hP1_ge1
  have hmaj_lb : c_maj * c_sm ^ (2 * s + u_extra) * (P₁ : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k) ≤
      (∫ α in majorArcs k P Q,
        weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
          eAdd (-α * (N : ℝ))).re := by
    have h3 : c_sm ^ (2 * s + u_extra) * (P₁ : ℝ) ^ (2 * s + u_extra) ≤
        ((smoothSet P₁ R).card : ℝ) ^ (2 * s + u_extra) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hsm_card _
    have h4 : c_maj * c_sm ^ (2 * s + u_extra) * (P₁ : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k) ≤
        c_maj * ((smoothSet P₁ R).card : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc_maj_pos.le)
        (show (0 : ℝ) ≤ (P : ℝ) ^ (3 * k) by positivity)
      linarith
    exact h4.trans hmaj_card
  have hmin_ub :
      ‖∫ α in minorArcs k P Q,
        weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
          eAdd (-α * (N : ℝ))‖ ≤
      (C_inf ^ u_extra * C_mv / c_scale ^ k) * (P₁ : ℝ) ^ (-ε) *
        ((P₁ : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k)) := by
    have h1 := norm_setIntegral_minorArcs_le (k := k) (s := s) (u_extra := u_extra)
      (P := P) (P₁ := P₁) (Q := Q) (R := R) (N := N) (by positivity) hinf_on
    have hPk_le_P1k : (P : ℝ) ^ k ≤ (P₁ : ℝ) ^ k / c_scale ^ k := by
      rw [le_div_iff₀ (pow_pos hc_scale_pos k), mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hP1_ge_cscale k
    have hP4k : (P : ℝ) ^ (4 * k) ≤ (P : ℝ) ^ (3 * k) * ((P₁ : ℝ) ^ k / c_scale ^ k) := by
      have heq : (P : ℝ) ^ (4 * k) = (P : ℝ) ^ (3 * k) * (P : ℝ) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [heq]
      exact mul_le_mul_of_nonneg_left hPk_le_P1k (by positivity)
    have hpow_comb :
        (P₁ : ℝ) ^ k * ((P₁ : ℝ) ^ ((1 : ℝ) - σ)) ^ u_extra *
          (P₁ : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) + Δ_val + ε) =
        (P₁ : ℝ) ^ (-ε) * (P₁ : ℝ) ^ (2 * s + u_extra) := by
      rw [← Real.rpow_natCast (P₁ : ℝ) k, ← Real.rpow_natCast ((P₁ : ℝ) ^ _) u_extra,
        ← Real.rpow_mul hP1_pos.le, ← Real.rpow_add hP1_pos, ← Real.rpow_add hP1_pos,
        ← Real.rpow_natCast (P₁ : ℝ) (2 * s + u_extra), ← Real.rpow_add hP1_pos]
      congr 1
      rw [hε_eq]
      push_cast
      ring
    calc
      ‖∫ α in minorArcs k P Q,
          weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
            eAdd (-α * (N : ℝ))‖
          ≤ (P : ℝ) ^ (4 * k) * (C_inf * (P₁ : ℝ) ^ ((1 : ℝ) - σ)) ^ u_extra *
              smoothMeanValue k s P₁ R := h1
      _ ≤ ((P : ℝ) ^ (3 * k) * ((P₁ : ℝ) ^ k / c_scale ^ k)) *
            (C_inf ^ u_extra * ((P₁ : ℝ) ^ ((1 : ℝ) - σ)) ^ u_extra) *
            (C_mv * (P₁ : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) + Δ_val + ε)) := by
        rw [mul_pow]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hP4k (by positivity))
          hmv_val (by
            unfold smoothMeanValue
            exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity))
          (by positivity)
      _ = (C_inf ^ u_extra * C_mv / c_scale ^ k) * (P : ℝ) ^ (3 * k) *
            ((P₁ : ℝ) ^ k * ((P₁ : ℝ) ^ ((1 : ℝ) - σ)) ^ u_extra *
              (P₁ : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) + Δ_val + ε)) := by ring
      _ = (C_inf ^ u_extra * C_mv / c_scale ^ k) * (P : ℝ) ^ (3 * k) *
            ((P₁ : ℝ) ^ (-ε) * (P₁ : ℝ) ^ (2 * s + u_extra)) := by rw [hpow_comb]
      _ = (C_inf ^ u_extra * C_mv / c_scale ^ k) * (P₁ : ℝ) ^ (-ε) *
            ((P₁ : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k)) := by ring
  have hmin_lt_half :
      (C_inf ^ u_extra * C_mv / c_scale ^ k) * (P₁ : ℝ) ^ (-ε) <
        (c_maj * c_sm ^ (2 * s + u_extra)) / 2 := by
    rw [Real.rpow_neg hP1_pos.le, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos hP1_pos _)]
    have hmul := mul_lt_mul_of_pos_left hK_gt
      (show 0 < (c_maj * c_sm ^ (2 * s + u_extra)) / 2 by positivity)
    have hsimp : (c_maj * c_sm ^ (2 * s + u_extra)) / 2 *
        (2 * C_inf ^ u_extra * C_mv / (c_maj * c_sm ^ (2 * s + u_extra) * c_scale ^ k)) =
        C_inf ^ u_extra * C_mv / c_scale ^ k := by
      field_simp [hc_maj_pos.ne', (pow_pos hc_sm_pos (2 * s + u_extra)).ne',
        (pow_pos hc_scale_pos k).ne']
    linarith
  rw [integral_unit_eq_major_add_minor hP_ge1 hQ_ge1 hQ3
    (continuous_circleIntegrand k (4 * k) (2 * s + u_extra) P P₁ R N)
    (circleIntegrand_periodic k (4 * k) (2 * s + u_extra) P P₁ R N),
    Complex.add_re]
  have hmin_re_ge :
      -‖∫ α in minorArcs k P Q,
          weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
            eAdd (-α * (N : ℝ))‖ ≤
        (∫ α in minorArcs k P Q,
          weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ (2 * s + u_extra) *
            eAdd (-α * (N : ℝ))).re :=
    neg_le_of_neg_le ((Complex.re_le_norm _).trans_eq (norm_neg _))
  have hstrict :
      (C_inf ^ u_extra * C_mv / c_scale ^ k) * (P₁ : ℝ) ^ (-ε) *
        ((P₁ : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k)) <
      ((c_maj * c_sm ^ (2 * s + u_extra)) / 2) *
        ((P₁ : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k)) :=
    mul_lt_mul_of_pos_right hmin_lt_half (by positivity)
  have hpos_half : 0 < ((c_maj * c_sm ^ (2 * s + u_extra)) / 2) *
      ((P₁ : ℝ) ^ (2 * s + u_extra) * (P : ℝ) ^ (3 * k)) := by positivity
  linarith

/-- Helper: package all lower-threshold requirements on `P, P₁, Q` into a single real threshold
`P_min_real ≥ 16`. -/
private lemma circle_thresholds_extract
    {P₀_maj P₀_inf P₀_sm Q₀_maj : ℕ} (hQ₀_maj : 1 ≤ Q₀_maj)
    {K_ratio ε : ℝ} (hK_ratio_pos : 0 < K_ratio) (hε_pos : 0 < ε) :
    ∃ P_min_real : ℝ, (16 : ℝ) ≤ P_min_real ∧
      ∀ P P₁ Q : ℕ,
        P_min_real ≤ (P₁ : ℝ) →
        P₁ ≤ P →
        (P : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Q : ℝ) →
        1 ≤ P ∧ 1 ≤ P₁ ∧ P₀_maj ≤ P ∧ P₀_inf ≤ P ∧ P₀_sm ≤ P₁ ∧
          Q₀_maj ≤ Q ∧ 1 ≤ Q ∧ K_ratio < (P₁ : ℝ) ^ ε := by
  let M_nat : ℕ := max P₀_maj (max P₀_inf (max P₀_sm 16))
  let P_min_real : ℝ :=
    max (max (M_nat : ℝ) (((Q₀_maj + 1 : ℕ) : ℝ) ^ (4 : ℕ))) (K_ratio ^ (1 / ε) + 1)
  have h16_le_M : 16 ≤ M_nat :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_le : (M_nat : ℝ) ≤ P_min_real :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hP_min_ge16 : (16 : ℝ) ≤ P_min_real :=
    le_trans (by exact_mod_cast h16_le_M) hM_le
  refine ⟨P_min_real, hP_min_ge16, fun P P₁ Q hP1_ge_min hP1_le_P hQ_fl => ?_⟩
  have hP_ge_min : P_min_real ≤ (P : ℝ) := hP1_ge_min.trans (by exact_mod_cast hP1_le_P)
  have hM_le_P1 : M_nat ≤ P₁ := by exact_mod_cast (hM_le.trans hP1_ge_min)
  have hM_le_P : M_nat ≤ P := le_trans hM_le_P1 hP1_le_P
  have hP1_ge1 : 1 ≤ P₁ := le_trans (by omega : 1 ≤ 16) (le_trans h16_le_M hM_le_P1)
  have hP_ge1 : 1 ≤ P := le_trans hP1_ge1 hP1_le_P
  have hP_ge_maj : P₀_maj ≤ P := le_trans (le_max_left P₀_maj _) hM_le_P
  have hP_ge_inf : P₀_inf ≤ P :=
    le_trans (le_trans (le_max_left P₀_inf _) (le_max_right P₀_maj _)) hM_le_P
  have hP1_ge_sm : P₀_sm ≤ P₁ :=
    le_trans (le_trans (le_max_left P₀_sm 16)
      (le_trans (le_max_right P₀_inf _) (le_max_right P₀_maj _))) hM_le_P1
  have hQ_ge_maj : Q₀_maj ≤ Q := by
    have h1 : ((Q₀_maj + 1 : ℕ) : ℝ) ^ (4 : ℕ) ≤ (P : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP_ge_min
    have h2 : ((Q₀_maj + 1 : ℕ) : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := by
      calc
        ((Q₀_maj + 1 : ℕ) : ℝ)
            = (((Q₀_maj + 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Q₀_maj : ℝ) < (Q : ℝ) := by push_cast at h2; linarith only [h2, hQ_fl]
    exact_mod_cast h3.le
  have hQ_ge1 : 1 ≤ Q := le_trans hQ₀_maj hQ_ge_maj
  have hP1_eps_gt : K_ratio < (P₁ : ℝ) ^ ε := by
    have h1 : K_ratio ^ (1 / ε) < (P₁ : ℝ) := by
      have h2 : K_ratio ^ (1 / ε) + 1 ≤ P_min_real := le_max_right _ _
      linarith only [h2, hP1_ge_min]
    calc
      K_ratio = (K_ratio ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul hK_ratio_pos.le, one_div_mul_cancel hε_pos.ne', Real.rpow_one]
      _ < (P₁ : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) h1 hε_pos
  exact ⟨hP_ge1, hP1_ge1, hP_ge_maj, hP_ge_inf, hP1_ge_sm, hQ_ge_maj, hQ_ge1, hP1_eps_gt⟩

/-- Core Hardy-Littlewood circle method assembly: given smooth density, a permissible exponent
`Δ_val` at half-order `s`, and a minor-arc `L^∞` saving `σ > 0` with `Δ_val < u_extra * σ`,
every sufficiently large natural number `N` is a sum of `4 * k + 2 * s + u_extra` `k`-th powers. -/
theorem exists_waring_repr_of_circle_hyp
    {k s u_extra : ℕ} {Δ_val σ : ℝ}
    (hk : 3 ≤ k) (hs : 1 ≤ s) (hu : 1 ≤ u_extra)
    (_hσ_pos : 0 < σ)
    (hbeat : Δ_val < (u_extra : ℝ) * σ)
    (hdens : SmoothDensityHyp)
    (hperm : ∀ ε : ℝ, 0 < ε →
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
          ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
            smoothMeanValue k s P (Nat.floor ((P : ℝ) ^ η)) ≤
              C * (P : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) + Δ_val + ε))
    (hminor : MinorArcLinfHyp k
      (((1 : ℝ) / (8 * ((2 * s + u_extra : ℕ) : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) σ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ x : Fin (4 * k + (2 * s + u_extra)) → ℕ, ∑ i, (x i) ^ k = N := by
  have hl_ge3 : 3 ≤ 2 * s + u_extra := by omega
  obtain ⟨c_scale, hc_scale_def⟩ :
      ∃ c_scale : ℝ, c_scale = ((1 : ℝ) / (8 * ((2 * s + u_extra : ℕ) : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) :=
    ⟨_, rfl⟩
  have hc_scale_pos : 0 < c_scale := by
    rw [hc_scale_def]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = ((u_extra : ℝ) * σ - Δ_val) / 2 := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by linarith only [hε_def, hbeat]
  obtain ⟨η₀, hη₀_pos, hη₀_le, hη₀_spec⟩ := hperm ε hε_pos
  obtain ⟨η₁, hη₁_pos, hη₁_le, hη₁_spec⟩ := hminor
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min η₀ η₁ := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; exact lt_min hη₀_pos hη₁_pos
  have hη_le0 : η ≤ η₀ := by rw [hη_def]; exact min_le_left _ _
  have hη_le1' : η ≤ η₁ := by rw [hη_def]; exact min_le_right _ _
  have hη_le1 : η ≤ 1 := hη_le0.trans hη₀_le
  obtain ⟨c_maj, hc_maj_pos, Q₀_maj, P₀_maj, hQ₀_maj, _, hmaj⟩ :=
    exists_majorArc_smooth_lower_bound (by omega : 2 ≤ k)
  obtain ⟨c_sm, hc_sm_pos, P₀_sm, _, hsm⟩ := hdens η hη_pos hη_le1
  obtain ⟨C_mv, hC_mv_pos, hmv⟩ := hη₀_spec η hη_pos hη_le0
  obtain ⟨C_inf, hC_inf_pos, P₀_inf, _, hinf⟩ := hη₁_spec η hη_pos hη_le1'
  obtain ⟨K_ratio, hK_def⟩ :
      ∃ K_ratio : ℝ, K_ratio =
        (2 * C_inf ^ u_extra * C_mv / (c_maj * c_sm ^ (2 * s + u_extra) * c_scale ^ k)) + 1 :=
    ⟨_, rfl⟩
  have hK_ratio_pos : 0 < K_ratio := by rw [hK_def]; positivity
  obtain ⟨P_min_real, hP_min_ge16, hthresh⟩ :=
    circle_thresholds_extract (P₀_maj := P₀_maj) (P₀_inf := P₀_inf) (P₀_sm := P₀_sm)
      hQ₀_maj hK_ratio_pos hε_pos
  obtain ⟨N₀, hparams⟩ := circle_params_spec hk hl_ge3 hP_min_ge16
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨P, P₁, Q, hP1_ge_min, hP1_le_P, hP1_ge_cscale_raw, hQ_le, hQ_ge_half, hQ_fl, hQ3, hres_all⟩ :=
    hparams N hN
  obtain ⟨hP_ge1, hP1_ge1, hP_ge_maj, hP_ge_inf, hP1_ge_sm, hQ_ge_maj, hQ_ge1, hP1_eps_gt⟩ :=
    hthresh P P₁ Q hP1_ge_min hP1_le_P hQ_fl
  have hP1_ge_cscale : c_scale * (P : ℝ) ≤ (P₁ : ℝ) := by
    rw [hc_scale_def]; exact hP1_ge_cscale_raw
  have hQ2 : 2 * (Q : ℝ) ^ 2 < (P : ℝ) ^ k := by
    have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ_ge1
    nlinarith only [hQ3, hQ1r]
  have hK_gt : 2 * C_inf ^ u_extra * C_mv /
      (c_maj * c_sm ^ (2 * s + u_extra) * c_scale ^ k) < (P₁ : ℝ) ^ ε := by
    linarith only [hK_def, hP1_eps_gt]
  have htot_pos := circle_integral_pos_of_bounds
    (k := k) (s := s) (u_extra := u_extra) (P := P) (P₁ := P₁) (Q := Q)
    (R := Nat.floor ((P₁ : ℝ) ^ η)) (N := N)
    (Δ_val := Δ_val) (σ := σ) (ε := ε) (c_scale := c_scale) (c_maj := c_maj)
    (c_sm := c_sm) (C_mv := C_mv) (C_inf := C_inf)
    hP_ge1 hP1_ge1 hQ_ge1 hQ3 hc_scale_pos hc_maj_pos hc_sm_pos hC_mv_pos hC_inf_pos hε_def
    hP1_ge_cscale
    (hmaj P Q (2 * s + u_extra) P₁ (Nat.floor ((P₁ : ℝ) ^ η)) N hP_ge_maj hQ_ge_maj hQ_le hQ3
      (hres_all (Nat.floor ((P₁ : ℝ) ^ η))))
    (hsm P₁ hP1_ge_sm)
    (fun α hα => hinf P P₁ Q α hP_ge_inf hP1_ge_cscale_raw hP1_le_P hQ_ge_half
      (fun q hq1 hqQ a hcop => minorArc_diophantine_lb hP_ge1 hQ_ge1 hQ2 hα hq1 hqQ hcop))
    (hmv P₁ hP1_ge1)
    hK_gt
  have htot_pos' : 0 < (∫ α in (0 : ℝ)..1,
      (weylSum k P α) ^ (4 * k) *
        (smoothWeylSum k P₁ (Nat.floor ((P₁ : ℝ) ^ η)) α) ^ (2 * s + u_extra) *
        eAdd (-(α * (N : ℝ)))).re := by
    convert htot_pos using 2
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    rw [neg_mul]
  exact exists_sum_pow_of_integral_pos htot_pos'

/-! ## Section 3: Wooley (1992) `G(k) ≤ k (log k + log log k + C)` Wrapper -/

/-- Full Wooley (1992) `G(k)` bound assembled from:
- smooth number density (`SmoothDensityHyp`),
- permissible exponents `Δ(k, s)` satisfying `Δ(k, s) ≤ 1 / log k` for
  `2 * s ≥ k * (log k + log log k + 4)`,
- a minor-arc `L^∞` saving `σ(k) = 1 / (C_min * k * log k)` for all `k ≥ 3`. -/
theorem wooley_waring_gk_bound_of_hyp
    {Δ : ℕ → ℕ → ℝ} {C_min : ℝ} (hC_min_pos : 0 < C_min)
    (hdens : SmoothDensityHyp)
    (hperm : PermissibleExponentHyp Δ)
    (hΔ_inv_log : ∀ (k s : ℕ), 3 ≤ k →
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) ≤ 2 * (s : ℝ) →
      Δ k s ≤ 1 / Real.log (k : ℝ))
    (hminor : ∀ (k : ℕ), 3 ≤ k → ∀ c_scale : ℝ, 0 < c_scale → c_scale ≤ 1 →
      MinorArcLinfHyp k c_scale (1 / (C_min * (k : ℝ) * Real.log (k : ℝ)))) :
    ∃ C : ℝ, ∀ k : ℕ, 3 ≤ k →
      ∃ s : ℕ, (s : ℝ) ≤ (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + C) ∧
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ x : Fin s → ℕ, ∑ i, (x i) ^ k = N := by
  refine ⟨11 + (Nat.ceil C_min : ℝ), fun k hk => ?_⟩
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  set s : ℕ := Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2) + 1
  set u_extra : ℕ := Nat.ceil C_min * k + 1
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; omega
  have hu_ge1 : 1 ≤ u_extra := by dsimp only [u_extra]; omega
  have h2s_ge : (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) ≤ 2 * (s : ℝ) := by
    have h1 : (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2 ≤
        (Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2) : ℝ) :=
      Nat.le_ceil _
    have hs_r : (s : ℝ) =
        (Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2) : ℝ) + 1 := by
      dsimp only [s]; push_cast; rfl
    linarith
  have hΔ_le : Δ k s ≤ 1 / Real.log (k : ℝ) := hΔ_inv_log k s hk h2s_ge
  set σ : ℝ := 1 / (C_min * (k : ℝ) * Real.log (k : ℝ))
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hbeat : Δ k s < (u_extra : ℝ) * σ := by
    have hu_gt : C_min * (k : ℝ) < (u_extra : ℝ) := by
      have hceil : C_min ≤ (Nat.ceil C_min : ℝ) := Nat.le_ceil C_min
      have hmul : C_min * (k : ℝ) ≤ (Nat.ceil C_min : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hceil hk_pos.le
      have hu_r : (u_extra : ℝ) = (Nat.ceil C_min : ℝ) * (k : ℝ) + 1 := by
        dsimp only [u_extra]; push_cast; rfl
      linarith
    have h1 : 1 / Real.log (k : ℝ) < (u_extra : ℝ) * σ := by
      dsimp only [σ]
      rw [mul_one_div, div_lt_div_iff₀ hlog_pos (by positivity)]
      nlinarith
    linarith
  set l : ℕ := 2 * s + u_extra
  have hl_pos : (0 : ℝ) < (l : ℝ) := by dsimp only [l]; exact_mod_cast (by omega : 0 < 2 * s + u_extra)
  set c_scale : ℝ := ((1 : ℝ) / (8 * (l : ℝ))) ^ ((1 : ℝ) / (k : ℝ))
  have hc_pos : 0 < c_scale := by
    dsimp only [c_scale]; exact Real.rpow_pos_of_pos (by positivity) _
  have hc_le1 : c_scale ≤ 1 := by
    dsimp only [c_scale]
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one (by positivity)]
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by dsimp only [l]; exact_mod_cast (by omega : 1 ≤ 2 * s + u_extra)
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_waring_repr_of_circle_hyp hk hs_ge1 hu_ge1 hσ_pos hbeat hdens
    (fun ε hε => hperm k s hk hs_ge1 ε hε) (hminor k hk c_scale hc_pos hc_le1)
  refine ⟨4 * k + (2 * s + u_extra), ?_, N₀, hN₀⟩
  have hlog_ge1 : (1 : ℝ) < Real.log (k : ℝ) := by
    have h1 : Real.exp 1 < (k : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hloglog_nn : 0 ≤ Real.log (Real.log (k : ℝ)) := Real.log_nonneg hlog_ge1.le
  have harg_nn : 0 ≤ (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2 := by
    positivity
  have hceil_lt :
      (Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2) : ℝ) <
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2 + 1 :=
    Nat.ceil_lt_add_one harg_nn
  have hs_r : (s : ℝ) =
      (Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / 2) : ℝ) + 1 := by
    dsimp only [s]; push_cast; rfl
  have hu_r : (u_extra : ℝ) = (Nat.ceil C_min : ℝ) * (k : ℝ) + 1 := by
    dsimp only [u_extra]; push_cast; rfl
  push_cast
  nlinarith

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
