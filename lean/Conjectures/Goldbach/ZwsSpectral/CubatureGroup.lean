import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Conjectures.Goldbach.ZwsSpectral.IsometryVarianceGroup
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Goldbach.ZwsSpectral.EndpointBounds
import Conjectures.Goldbach.ZwsSpectral.BudgetGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- Cubature.lean
section
noncomputable section
open Real Set
namespace SpectralChen.Cubature

variable {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ]

def blend (l f : ι → ℝ) := ∑ i, l i * f i

structure Barycentric (l : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ l i
  total : ∑ i, l i = 1

variable {l : ι → ℝ}

theorem Barycentric.pos (hl : Barycentric l) {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    0 < blend l f := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < l i := by
    by_contra! h
    have hn : (∑ i, l i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    rw [hl.total] at hn
    exact one_pos.not_ge hn
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hl.nonneg j) (hf j).le)
    ⟨i,Finset.mem_univ i,mul_pos hi (hf i)⟩

private theorem exp_neg_logs (f : β → ℝ) (hf : ∀ i, 0 < f i) :
    exp (-(∑ i, log (f i))) = 1 / ∏ i, f i := by
  rw [← log_prod (fun i _ => (hf i).ne'), exp_neg,
    exp_log (Finset.prod_pos (fun i _ => hf i)), one_div]

theorem reciprocal_product (hl : Barycentric l) (p : β → ι → ℝ)
    (hp : ∀ j i, 0 < p j i) :
    1 / (∏ j, blend l (p j)) ≤ blend l (fun i => 1 / ∏ j, p j i) := by
  let r := fun i => -(∑ j, log (p j i))
  have hx : -(∑ j, log (blend l (p j))) ≤ ∑ i, l i * r i := by
    simp only [r, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := p j)
      (fun i _ => hl.nonneg i) hl.total (fun i _ => hp j i)
  rw [← exp_neg_logs _ (fun j => hl.pos (hp j))]
  refine (exp_le_exp.mpr hx).trans ?_
  have he := convexOn_exp.map_sum_le (p := r) (fun i _ => hl.nonneg i) hl.total
    (fun _ _ => mem_univ _)
  simpa only [blend, smul_eq_mul, r, exp_neg_logs _ (fun j => hp j _)] using he

theorem upper_density (hl : Barycentric l) (p : κ → β → ι → ℝ)
    (hp : ∀ k j i, 0 < p k j i) (W : ι → ℝ)
    (hw : ∀ i, (∑ k, 1 / ∏ j, p k j i) ≤ W i) :
    (∑ k, 1 / ∏ j, blend l (p k j)) ≤ blend l W := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => reciprocal_product hl (p k) (hp k))).trans ?_
  unfold blend
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hw i) (hl.nonneg i)

def gram (L M s : ℝ) := L - M^2/s

def plane (k L M s : ℝ) := L - 2*k*M + k^2*s

theorem gram_le_plane (k L M s : ℝ) (hs : 0 ≤ s) (hz : s = 0 → M = 0) :
    gram L M s ≤ plane k L M s := by
  rcases hs.eq_or_lt with h|h
  · simp [gram, plane, ← h, hz h.symm]
  · rw [gram, plane, sub_le_comm, le_div_iff₀ h]
    nlinarith only [sq_nonneg (M-k*s)]

theorem plane_exact (L M s : ℝ) : plane (M/s) L M s = gram L M s := by
  by_cases hs : s = 0
  · simp [gram, plane, hs]
  unfold plane gram
  field_simp
  ring

theorem blend_plane (k : ℝ) (l L M s : ι → ℝ) :
    blend l (fun i => plane k (L i) (M i) (s i)) =
      plane k (blend l L) (blend l M) (blend l s) := by
  simp only [plane, blend, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem concave_gram (hl : ∀ i, 0 ≤ l i) (L M s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, s i = 0 → M i = 0) :
    blend l (fun i => gram (L i) (M i) (s i)) ≤
    gram (blend l L) (blend l M) (blend l s) := by
  rw [← plane_exact, ← blend_plane]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (gram_le_plane _ _ _ _ (hs i) (hz i)) (hl i)

theorem gram_scale (c L M s : ℝ) : gram (c*L) (c*M) (c*s) = c * gram L M s := by
  by_cases hc : c = 0
  · simp [hc, gram]
  by_cases hs : s = 0
  · simp [hs, gram]
  unfold gram
  field_simp

end SpectralChen.Cubature
end
end

-- CubatureWeighted.lean
section
noncomputable section
open MeasureTheory Filter
namespace SpectralChen.Cubature

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

structure Moments (μ : Measure Ω) (l : Ω → ι → ℝ) (q : ℝ) : Prop where
  coords : ∀ᵐ x ∂μ, Barycentric (l x)
  pair : ∀ i j, Integrable (fun x => l x i * l x j) μ
  moment : ∀ i j, (∫ x, l x i * l x j ∂μ) = (1 + if i = j then 1 else 0) / q

def weights (W : ι → ℝ) (i : ι) := W i + ∑ j, W j

variable {μ : Measure Ω} {l : Ω → ι → ℝ} {q : ℝ}

theorem Moments.product (h : Moments μ l q) (W H : ι → ℝ) :
    Integrable (fun x => blend (l x) W * blend (l x) H) μ ∧
    (∫ x, blend (l x) W * blend (l x) H ∂μ) = blend (weights W) H / q := by
  let F := fun j i x => (W i * H j) * (l x i * l x j)
  have hF (j i) : Integrable (F j i) μ := (h.pair i j).const_mul _
  have hg (j) : Integrable (fun x => ∑ i, F j i x) μ :=
    integrable_finsetSum _ (fun i _ => hF j i)
  have he (x) : blend (l x) W * blend (l x) H = ∑ j, ∑ i, F j i x := by
    simp only [blend, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by unfold F; ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j), blend, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => hF j i)]
  simp only [F, integral_const_mul, h.moment]
  have hh (i : ι) : W i * H j * ((1 + if i = j then 1 else 0) / q) =
      W i * H j / q + if i = j then W i * H j / q else 0 := by
    split <;> ring
  simp_rw [hh]
  simp [weights, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  ring

def estimate (W L M s : ι → ℝ) (q : ℝ) :=
  gram (blend (weights W) L) (blend (weights W) M) (blend (weights W) s) / q

def value (l L M s : ι → ℝ) := gram (blend l L) (blend l M) (blend l s)

def support (W L M s l : ι → ℝ) :=
  let k := blend (weights W) M / blend (weights W) s
  blend l W * plane k (blend l L) (blend l M) (blend l s)

theorem Moments.support_mean (h : Moments μ l q) (W L M s : ι → ℝ) :
    Integrable (fun x => support W L M s (l x)) μ ∧
    (∫ x, support W L M s (l x) ∂μ) = estimate W L M s q := by
  let k := blend (weights W) M / blend (weights W) s
  have hp := h.product W (fun i => plane k (L i) (M i) (s i))
  simp only [blend_plane, k, plane_exact] at hp
  exact hp

omit [DecidableEq ι] in
theorem density_support (l W L M s : ι → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hu : w ≤ blend l W)
    (hs : 0 ≤ blend l s) (hz : blend l s = 0 → blend l M = 0)
    (hn : 0 ≤ value l L M s) :
    w * value l L M s ≤ support W L M s l :=
  (mul_le_mul_of_nonneg_right hu hn).trans
    (mul_le_mul_of_nonneg_left (gram_le_plane _ _ _ _ hs hz) (hw.trans hu))

theorem Moments.upper (h : Moments μ l q) (W L M s : ι → ℝ) (w : Ω → ℝ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ blend (l x) W)
    (hs : ∀ᵐ x ∂μ, 0 < blend (l x) s)
    (hn : ∀ᵐ x ∂μ, 0 ≤ value (l x) L M s)
    (hm : AEStronglyMeasurable (fun x => w x * value (l x) L M s) μ) :
    Integrable (fun x => w x * value (l x) L M s) μ ∧
    (∫ x, w x * value (l x) L M s ∂μ) ≤ estimate W L M s q := by
  obtain ⟨hi,he⟩ := h.support_mean W L M s
  have hu : ∀ᵐ x ∂μ, w x * value (l x) L M s ≤ support W L M s (l x) := by
    filter_upwards [hw, hs, hn] with x h₁ h₂ h₃
    exact density_support _ _ _ _ _ _ h₁.1 h₁.2 h₂.le (fun e => (h₂.ne' e).elim) h₃
  have hf : Integrable (fun x => w x * value (l x) L M s) μ := by
    apply hi.mono' hm
    filter_upwards [hw, hn, hu] with x h₁ h₂ h₃
    rw [Real.norm_of_nonneg (mul_nonneg h₁.1 h₂)]
    exact h₃
  exact ⟨hf,(integral_mono_ae hf hi hu).trans_eq he⟩

def centroid (W : ι → ℝ) (i : ι) := weights W i / ∑ j, weights W j

omit [DecidableEq ι] in
theorem centroid_barycentric [Nonempty ι] {W : ι → ℝ} (hw : ∀ i, 0 < W i) :
    Barycentric (centroid W) := by
  have hp (i) : 0 < weights W i := add_pos (hw i) (Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty)
  have hq := Finset.sum_pos (s := Finset.univ) (fun i _ => hp i) Finset.univ_nonempty
  exact ⟨fun i => div_nonneg (hp i).le hq.le, by
    simp only [centroid, ← Finset.sum_div, div_self hq.ne']⟩

omit [DecidableEq ι] in
theorem centroid_formula (W L M s : ι → ℝ) (q : ℝ) (h : (∑ j, weights W j) ≠ 0) :
    estimate W L M s q = ((∑ j, weights W j) / q) * value (centroid W) L M s := by
  let C := ∑ j, weights W j
  have he (A : ι → ℝ) : blend (weights W) A = C * blend (centroid W) A := by
    rw [blend, blend, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change weights W i * A i = C * (weights W i / C * A i)
    have hc : C ≠ 0 := h
    field_simp
  rw [estimate, he, he, he, gram_scale, value]
  change C * _ / q = C / q * _
  ring

end SpectralChen.Cubature
end
end

-- CubatureSimplex.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

def pad : List ℝ → Stream
  | [] => 0
  | x::l => push (x,pad l)

theorem measurable_pad {α : Type} [MeasurableSpace α] {L : α → List ℝ}
    (hl : Coordinates L) : Measurable (fun x => pad (L x)) := by
  induction hl with
  | nil => exact measurable_const
  | cons hx _ ih => exact measurable_push.comp (hx.prodMk ih)

def flat : ℕ → ℝ → Measure Stream
  | 0, z => Measure.dirac (pad [z])
  | n+1, z => (seg z).bind (fun x => (flat n (z-x)).map fun r => push (x,r))

theorem flat_eq (n : ℕ) (z : ℝ) {f : Stream → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂flat n z) = simplex n z (fun l => f (pad l)) := by
  induction n generalizing z f with
  | zero => rw [flat, lintegral_dirac' _ hf, simplex]
  | succ n ih =>
    have hg (x : ℝ) : Measurable (fun r : Stream => push (x,r)) :=
      measurable_push.comp (measurable_const.prodMk measurable_id)
    have hk : Measurable (fun x => (flat n (z-x)).map fun r => push (x,r)) := by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      let g := s.indicator (1 : Stream → ℝ≥0∞)
      have hm : Measurable g := measurable_const.indicator hs
      have he (x : ℝ) : ((flat n (z-x)).map fun r => push (x,r)) s =
          simplex n (z-x) (fun l => g (pad (x::l))) := by
        rw [← lintegral_indicator_one hs, lintegral_map hm (hg x)]
        exact ih (z-x) (hm.comp (hg x))
      simp_rw [he]
      exact sections (H := fun l => g (pad l)) n z (fun {_} _ {_} hl => hm.comp (measurable_pad hl))
    rw [flat, Measure.lintegral_bind hk.aemeasurable hf.aemeasurable, simplex]
    apply lintegral_congr
    intro x
    rw [lintegral_map hf (hg x)]
    exact ih (z-x) (hf.comp (hg x))

theorem beta_nat (m n : ℕ) (z : ℝ) :
    (∫ x in (0:ℝ)..z, x^m * (z-x)^n) =
    z^(m+n+1) * (m.factorial * (n.factorial : ℝ)) / (m+n+1).factorial := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_zero, Nat.cast_one]
    rw [intervalIntegral.integral_comp_sub_left (f := fun x => x^n), sub_self, sub_zero,
      integral_pow, zero_pow (by omega : n+1 ≠ 0), sub_zero, Nat.factorial_succ]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ m ih =>
    have hu (x : ℝ) : HasDerivAt (fun t => t^(m+1)) (((m:ℝ)+1)*x^m) x := by
      simpa using (hasDerivAt_pow (m+1) x)
    have hv (x : ℝ) : HasDerivAt (fun t => (z-t)^(n+1)) (-((n:ℝ)+1)*(z-x)^n) x := by
      rw [neg_mul]
      simpa using! (((hasDerivAt_id' x).const_sub z).pow (n+1))
    have hc := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := z) (u := fun t => t^(m+1)) (v := fun t => (z-t)^(n+1))
      (u' := fun x => ((m:ℝ)+1)*x^m) (v' := fun x => -((n:ℝ)+1)*(z-x)^n)
      (by fun_prop) (by fun_prop) (fun x _ => hu x) (fun x _ => hv x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    simp only [sub_self, zero_pow (by omega : n+1 ≠ 0), zero_pow (by omega : m+1 ≠ 0),
      mul_zero, zero_mul, sub_zero, zero_sub, mul_left_comm (_^(m+1)) (-((n:ℝ)+1)),
      mul_assoc ((m:ℝ)+1), intervalIntegral.integral_const_mul, ih] at hc
    rw [show m.succ+n+1 = m+(n+1)+1 by omega, Nat.factorial_succ m]
    push_cast
    have h₁ : 0 < (n:ℝ)+1 := by positivity
    have h₂ : 0 < ((m+(n+1)+1).factorial : ℝ) := by positivity
    rw [Nat.factorial_succ n] at hc
    push_cast at hc
    apply (mul_left_cancel₀ (neg_ne_zero.mpr h₁.ne'))
    rw [hc]
    ring

theorem flat_step (n : ℕ) (z : ℝ) {f : Stream → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂flat (n+1) z) = ∫⁻ x, ∫⁻ r, f (push (x,r)) ∂flat n (z-x) ∂seg z := by
  rw [flat_eq _ _ hf, simplex]
  apply lintegral_congr
  intro x
  exact (flat_eq n (z-x) (hf.comp
    (measurable_push.comp (measurable_const.prodMk measurable_id)))).symm

theorem integrated_power (m n : ℕ) {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (x^m) * ENNReal.ofReal ((z-x)^n * c) ∂seg z) =
    ENNReal.ofReal ((z^(m+n+1) * (m.factorial * (n.factorial : ℝ)) /
      (m+n+1).factorial) * c) := by
  have hi : Integrable (fun x : ℝ => x^m * (z-x)^n * c) (seg z) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[seg z] (fun x : ℝ => x^m * (z-x)^n * c) := by
    filter_upwards [ae_interior z] with x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) hc
  rw [← beta_nat m n z, intervalIntegral.integral_of_le hz.le,
    ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_interior z] with x hx
  rw [mul_assoc, ENNReal.ofReal_mul (pow_nonneg hx.1.le _)]

end SpectralChen.Cubature
end
end

-- CubatureMoments.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

def monomial {n : ℕ} (p : Fin (n+1) → ℕ) (r : Stream) :=
  ∏ i, (r i.val)^(p i)

theorem measurable_monomial {n : ℕ} (p : Fin (n+1) → ℕ) :
    Measurable (monomial p) := by
  unfold monomial
  fun_prop

private theorem factor_step {X A B D C : ℝ} (h : D ≠ 0) :
    X * (A * D) / C * (B / D) = X * (A * B / C) := by
  field_simp

theorem flat_monomial (n : ℕ) (p : Fin (n+1) → ℕ) {z : ℝ} (hz : 0 < z) :
    (∫⁻ r, ENNReal.ofReal (monomial p r) ∂flat n z) =
    ENNReal.ofReal (z^(n + ∑ i, p i) *
      ((∏ i, ((p i).factorial : ℝ)) / (n + ∑ i, p i).factorial)) := by
  induction n generalizing z with
  | zero =>
    rw [flat, lintegral_dirac' _ (measurable_monomial p).ennreal_ofReal]
    simp [monomial, pad, push, Nat.factorial_ne_zero]
  | succ n ih =>
    let q := fun i : Fin (n+1) => p i.succ
    let d := n + ∑ i, q i
    let c := (∏ i, ((q i).factorial : ℝ)) / d.factorial
    have hc : 0 ≤ c := by unfold c; positivity
    rw [flat_step _ _ (measurable_monomial p).ennreal_ofReal]
    trans ∫⁻ x, ENNReal.ofReal (x^(p 0)) * ENNReal.ofReal ((z-x)^d * c) ∂seg z
    · apply lintegral_congr_ae
      filter_upwards [ae_interior z] with x hx
      have he (r : Stream) : monomial p (push (x,r)) = x^(p 0) * monomial q r := by
        rw [monomial, Fin.prod_univ_succ]
        rfl
      simp_rw [he, ENNReal.ofReal_mul (pow_nonneg hx.1.le _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih q (sub_pos.mpr hx.2)]
    · rw [integrated_power _ _ hz hc, Fin.sum_univ_succ, Fin.prod_univ_succ,
        show n.succ + (p 0 + ∑ i : Fin (n+1), p i.succ) = p 0 + d + 1 by unfold d q; omega]
      exact congrArg ENNReal.ofReal (factor_step (D := (d.factorial : ℝ)) (by positivity))

def inside (n : ℕ) (z : ℝ) : Set Stream :=
  {r | (∀ i : Fin (n+1), 0 < r i.val) ∧ (∑ i : Fin (n+1), r i.val) = z}

theorem measurable_inside (n : ℕ) (z : ℝ) : MeasurableSet (inside n z) := by
  rw [inside, ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply _)
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

theorem flat_inside (n : ℕ) {z : ℝ} (hz : 0 < z) : ∀ᵐ r ∂flat n z, r ∈ inside n z := by
  induction n generalizing z with
  | zero =>
    rw [flat]
    exact (ae_dirac_iff (measurable_inside 0 z)).mpr (by simp [pad, push, hz])
  | succ n ih =>
    rw [ae_iff]
    change flat (n+1) z (inside (n+1) z)ᶜ = 0
    have hm := (measurable_inside (n+1) z).compl
    rw [← lintegral_indicator_one hm, flat_step _ _ (measurable_one.indicator hm)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_interior z] with x hx
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ih (sub_pos.mpr hx.2)] with r hr
    apply indicator_of_notMem
    rw [mem_compl_iff, not_not]
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact hx.1
      | succ i => exact hr.1 i
    · rw [Fin.sum_univ_succ]
      change x + (∑ i : Fin (n+1), r i.val) = z
      rw [hr.2]
      ring

def uniform (n : ℕ) := (n.factorial : ℝ≥0∞) • flat n 1

theorem uniform_inside (n : ℕ) : ∀ᵐ r ∂uniform n, r ∈ inside n 1 :=
  Measure.ae_smul_measure (flat_inside n zero_lt_one) _

theorem uniform_monomial {n : ℕ} (p : Fin (n+1) → ℕ) :
    (∫ r, monomial p r ∂uniform n) =
    n.factorial * ((∏ i, ((p i).factorial : ℝ)) / (n + ∑ i, p i).factorial) := by
  have hn : 0 ≤ᵐ[uniform n] monomial p := by
    filter_upwards [uniform_inside n] with r hr
    exact Finset.prod_nonneg fun i _ => pow_nonneg (hr.1 i).le _
  rw [integral_eq_lintegral_of_nonneg_ae hn (measurable_monomial p).aestronglyMeasurable,
    uniform, lintegral_smul_measure, flat_monomial n p zero_lt_one, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem uniform_monomial_integrable {n : ℕ} (p : Fin (n+1) → ℕ) :
    Integrable (monomial p) (uniform n) := by
  by_contra h
  have he := uniform_monomial p
  rw [integral_undef h] at he
  exact (ne_of_lt (by positivity : (0 : ℝ) < n.factorial *
    ((∏ i, ((p i).factorial : ℝ)) / (n + ∑ i, p i).factorial))) he

instance (n : ℕ) : IsProbabilityMeasure (uniform n) := by
  have h := uniform_monomial (n := n) (fun _ => 0)
  simp [monomial, Nat.factorial_ne_zero] at h
  rw [measureReal_def] at h
  have hn : uniform n univ ≠ ∞ := by
    intro e
    rw [e, ENNReal.toReal_top] at h
    exact zero_ne_one h
  exact ⟨by rw [← ENNReal.ofReal_toReal hn,h,ENNReal.ofReal_one]⟩

def coord (n : ℕ) (r : Stream) (i : Fin (n+1)) := r i.val

theorem coord_barycentric (n : ℕ) : ∀ᵐ r ∂uniform n, Barycentric (coord n r) := by
  filter_upwards [uniform_inside n] with r hr
  exact ⟨fun i => (hr.1 i).le,hr.2⟩

def pairP {n : ℕ} (i j k : Fin (n+1)) : ℕ := (if k = i then 1 else 0) +
  (if k = j then 1 else 0)

theorem pair_eq {n : ℕ} (i j : Fin (n+1)) :
    (fun r => coord n r i * coord n r j) = monomial (pairP i j) := by
  ext r
  simp only [coord, monomial, pairP, pow_add, Finset.prod_mul_distrib]
  simp

theorem pair_product {n : ℕ} (i j : Fin (n+1)) :
    (∏ k, ((pairP i j k).factorial : ℝ)) = (1 + if i = j then 1 else 0) := by
  have he (k) : ((pairP i j k).factorial : ℝ) =
      if k = i then 1 + (if i = j then 1 else 0) else 1 := by
    unfold pairP
    by_cases h : k = i
    · subst k
      split_ifs <;> norm_num [Nat.factorial]
    · simp only [ite_eq_right h, zero_add]
      split <;> norm_num
  simp_rw [he]
  simp

theorem simplex_moments (n : ℕ) :
    Moments (uniform n) (coord n) (((n:ℝ)+1)*(n+2)) := by
  refine ⟨coord_barycentric n, ?_, ?_⟩
  · intro i j
    rw [pair_eq]
    exact uniform_monomial_integrable _
  · intro i j
    have he : (∑ k, pairP i j k) = 2 := by simp [pairP, Finset.sum_add_distrib]
    rw [pair_eq, uniform_monomial, he, pair_product, Nat.factorial_succ (n+1),
      Nat.factorial_succ n]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    field_simp

theorem tetrahedron_moments : Moments (uniform 3) (coord 3) 20 := by
  convert simplex_moments 3 using 1
  norm_num

end SpectralChen.Cubature
end
end

-- EndpointHigh.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint
open Shape Wave Cubature

def mean (x y z : ℝ) :=
  ∫ w in {w : Sample | 1 ≤ w.1}, fiberCharge limitRatio b₀ (1-x-y-z) x y z w ∂law

def raw (x y z : ℝ) := 1 / ((1-x)*(1-x-y)) * mean x y z

theorem charge_pos (A B : ℝ) : 0 ≤ charge limitRatio A B := by
  have he := masses_bound limitRatio_ge A B
  rw [charge_eq]
  exact add_nonneg he.1 he.2.1

theorem mean_nonneg (x y z : ℝ) : 0 ≤ mean x y z :=
  integral_nonneg fun _ => charge_pos _ _

private theorem depth_measurable {α : Type} [MeasurableSpace α] (F : α × Sample → ℝ)
    (h : ∀ n, Measurable fun p : α × Shape.Stream => F (p.1,n,p.2)) : Measurable F := by
  have hf : Measurable (fun p : ℕ × (α × Shape.Stream) => F (p.2.1,p.1,p.2.2)) :=
    measurable_from_prod_countable_right h
  exact hf.comp (show Measurable (fun p : α × Sample => (p.2.1,p.1,p.2.2)) by fun_prop)

theorem measurable_conditioned {α : Type} [MeasurableSpace α] {s x y z : α → ℝ}
    (hs : Measurable s) (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (t : ℝ) :
    Measurable fun p : α × Sample => conditioned (s p.1) (x p.1) (y p.1) (z p.1) t p.2 := by
  apply depth_measurable
  intro n
  simp only [conditioned, markedWave]
  have hl : Coordinates (fun p : α × Shape.Stream =>
      x p.1::y p.1::z p.1::Shape.lengths n p.2 (s p.1)) :=
    .cons (hx.comp measurable_fst) (.cons (hy.comp measurable_fst)
      (.cons (hz.comp measurable_fst) (lengths_coords n (hs.comp measurable_fst) measurable_snd)))
  exact ((regular_wave hl (measurable_const (a := t))).div
    (residual_measurable n (hs.comp measurable_fst) measurable_snd).sqrt).div_const (Real.sqrt a)

theorem measurable_mean {α : Type} [MeasurableSpace α] {x y z : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable fun p => mean (x p) (y p) (z p) := by
  have hs : Measurable (fun p => 1 - x p - y p - z p) := by fun_prop
  have h := measurable_conditioned hs hx hy hz
  have hf := measurable_charge_fn limitRatio_ge (h a) (h b₀)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem mean_bound {x y z p q : ℝ} (hs : 0 < 1-x-y-z) (hp : 0 < p) (hq : 0 < q) :
    mean x y z ≤ supportAt limitRatio b₀ p (evenTable (1-x-y-z) x y z) +
      supportAt limitRatio b₀ q (oddTable (1-x-y-z) x y z) := by
  rw [mean, fiber_split (fiberCharge_integrable b₀ limitRatio_ge hs x y z)]
  exact add_le_add
    (tangent_average_at b₀ limitRatio_ge hs hp _ _ (three_even hs x y z a))
    (tangent_average_at b₀ limitRatio_ge hs hq _ _ (three_odd hs x y z a))

theorem high_positive :
    ENNReal.ofReal high = ∫⁻ x, ∫⁻ v, ∫⁻ r,
      ENNReal.ofReal (mean x ((1-x)*v) ((1-x-(1-x)*v)*r)) ∂seg 1 ∂seg 1 ∂seg 1 := by
  have hb : Measurable (wave B₀) :=
    measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _
  have hm : Measurable cost₀ := measurable_charge_fn limitRatio_ge measurable_A hb
  rw [high, ofReal_integral_eq_lintegral_ofReal cost₀_integrable.integrableOn
    (Eventually.of_forall fun _ => charge_pos _ _), three_marks hm.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with x hx
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with v hv
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with r hr
  have hy := sub_pos.mpr (mul_lt_of_lt_one_right (sub_pos.mpr hx.2) hv.2)
  have hs := sub_pos.mpr (mul_lt_of_lt_one_right hy hr.2)
  rw [mean, ofReal_integral_eq_lintegral_ofReal
    (fiberCharge_integrable b₀ limitRatio_ge hs _ _ _).integrableOn
    (Eventually.of_forall fun _ => charge_pos _ _)]
  apply lintegral_congr
  intro w
  unfold cost₀ A B₀
  rw [wave_X a a a_pos.le, wave_X b₀ a b₀_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w a_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w b₀_pos.le]
  rfl

theorem measurable_raw : Measurable (fun r : Shape.Stream => raw (r 0) (r 1) (r 2)) :=
  (show Measurable (fun r : Shape.Stream => 1 / ((1-r 0)*(1-r 0-r 1))) by fun_prop).mul
    (measurable_mean (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _))

theorem raw_nonneg {r : Shape.Stream} (hr : r ∈ inside 3 1) :
    0 ≤ raw (r 0) (r 1) (r 2) := by
  have ht := hr.2
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero] at ht
  have hp (i : Fin 4) : 0 < r i.val := hr.1 i
  have h₁ : 0 < r 1 := hp 1
  have h₂ : 0 < r 2 := hp 2
  have h₃ : 0 < r 3 := hp 3
  have hx : 0 < 1 - r 0 := by linarith
  have hy : 0 < 1 - r 0 - r 1 := by linarith
  exact mul_nonneg (by positivity) (mean_nonneg _ _ _)

theorem high_flat_positive :
    ENNReal.ofReal high =
    ∫⁻ r, ENNReal.ofReal (raw (r 0) (r 1) (r 2)) ∂flat 3 1 := by
  rw [high_positive, flat_eq _ _ measurable_raw.ennreal_ofReal]
  simp only [simplex, pad, push]
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with x hx
  have hu := sub_pos.mpr hx.2
  let F := fun y r => ENNReal.ofReal (mean x y ((1-x-y)*r))
  have hm : Measurable (Function.uncurry F) :=
    (measurable_mean measurable_const measurable_fst
      ((measurable_const.sub measurable_fst).mul measurable_snd)).ennreal_ofReal
  have hG : Measurable (fun y => ∫⁻ r, F y r ∂seg 1) := hm.lintegral_prod_right
  rw [scale_positive hu hG, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr hu).ne')]
  apply lintegral_congr_ae
  filter_upwards [ae_interior (1-x)] with y hy
  have hv := sub_pos.mpr hy.2
  have hz : Measurable (fun z => ENNReal.ofReal (mean x y z)) :=
    (measurable_mean measurable_const measurable_const measurable_id).ennreal_ofReal
  unfold F
  rw [scale_positive hv hz, ← mul_assoc, ← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hu hv),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [raw, one_div, ENNReal.ofReal_mul (inv_pos.mpr (mul_pos hu hv)).le]

theorem high_flat :
    Integrable (fun r : Shape.Stream => raw (r 0) (r 1) (r 2)) (flat 3 1) ∧
    high = ∫ r, raw (r 0) (r 1) (r 2) ∂flat 3 1 := by
  have hn : 0 ≤ᵐ[flat 3 1] (fun r => raw (r 0) (r 1) (r 2)) :=
    (flat_inside 3 zero_lt_one).mono (fun _ hr => raw_nonneg hr)
  have hp : 0 ≤ high := integral_nonneg (fun _ => charge_pos _ _)
  constructor
  · exact ⟨measurable_raw.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (by rw [← high_flat_positive]; exact ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hn measurable_raw.aestronglyMeasurable,
      ← high_flat_positive, ENNReal.toReal_ofReal hp]

end SpectralChen.Endpoint
end
end
