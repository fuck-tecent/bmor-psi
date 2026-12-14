import Conjectures.Goldbach.ZwsSharp.IsometryFour
import Conjectures.Goldbach.ZwsSharp.ProofLink
import Conjectures.Goldbach.ZwsSharp.Tangent
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: EndpointBounds, Cubature, CubatureWeighted. Grouped and scoped for this proof. -/
/- EndpointBounds.lean -/
section
noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Endpoint
open Wave Shape

def endpointDensity (l : List ℝ) := charge limitRatio (A l) (B₀ l)
def third := simplexMass 2 endpointDensity
def high := ∫ w in {w : Sample | 4 ≤ w.1}, cost₀ w ∂law
def massV (n : ℕ) := simplexMass n (fun l => V₀ l ^ 2)

theorem cost_lift : cost₀ = liftShape 1 endpointDensity := by
  ext w
  rw [cost₀, wave, wave, charge_scale, Real.sq_sqrt (residual_nonneg zero_lt_one w)]
  rfl

theorem third_eq : (∫ w in level 2, cost₀ w ∂law) = third := by
  have hp : symmetricReal endpointDensity := by
    intro l k h
    simp only [endpointDensity, A, B₀, X, diff_perm _ h]
  have hm : regularReal endpointDensity := by
    intro α _ L hl
    have hA : Measurable fun x => A (L x) := (regular_wave hl measurable_const).div_const _
    have hB : Measurable fun x => B₀ (L x) := (regular_wave hl measurable_const).div_const _
    exact measurable_charge_fn limitRatio_ge hA hB
  have hn (l : List ℝ) : 0 ≤ endpointDensity l := by
    have he := masses_bound limitRatio_ge (A l) (B₀ l)
    rw [endpointDensity, charge_eq]
    exact add_nonneg he.1 he.2.1
  rw [cost_lift]
  exact level_integral 2 hm hp hn
    (show Integrable (liftShape 1 endpointDensity) law by rw [← cost_lift]; exact cost₀_integrable).integrableOn

theorem fourth_zero : (∫ w in level 3, cost₀ w ∂law) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae compact_exhaustion, ae_restrict_mem (measurable_level 3)]
    with w hw hn
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  let l := lengths w.1 w.2 1
  have hp : ∀ x ∈ l, 0 ≤ x := fun x hx => le_trans (by positivity) (hj.2.2 x hx)
  have hl : l.length = 4 := by unfold l; rw [lengths_count, show w.1 = 3 from hn]
  have h : A l * B₀ l ≤ 0 := by
    rw [A, B₀, div_mul_div_comm, Real.mul_self_sqrt a_pos.le]
    exact div_nonpos_of_nonpos_of_nonneg
      (four_sign_at (by norm_num [b₀]) (show b₀ ≤ 2/5 from le_rfl) hl hp (lengths_sum _ _ _)) a_pos.le
  have he : (A l)^2 * max (B₀ l / A l) 0 = 0 := by
    rw [scaled_positive_part, max_eq_right h]
  have hz : endpointDensity l = 0 := by
    rw [endpointDensity, charge]
    rcases mul_eq_zero.mp he with h₁ | h₂
    · rw [h₁,zero_mul]
    · simp [h₂, penalty, response]
  rw [cost_lift, liftShape]
  exact mul_eq_zero_of_right _ hz

theorem split_row : (∫ w in rows, cost₀ w ∂law) = third + high := by
  let S := {w : Sample | 4 ≤ w.1}
  have hs : MeasurableSet S := measurableSet_le measurable_const measurable_fst
  have he : rows = (level 2 ∪ level 3) ∪ S := by
    ext w
    simp only [rows, level, S, mem_union, mem_ofPred_eq]
    omega
  have hd : Disjoint (level 2 ∪ level 3) S := by
    rw [Set.disjoint_left]
    intro w h h'
    simp [level,S] at h h'
    omega
  have hd' : Disjoint (level 2) (level 3) := by
    rw [Set.disjoint_left]
    intro w h h'
    simp [level] at h h'
    omega
  have hi := cost₀_integrable
  rw [he, setIntegral_union hd hs hi.integrableOn hi.integrableOn,
    setIntegral_union hd' (measurable_level 3) hi.integrableOn hi.integrableOn,
    fourth_zero, add_zero, third_eq]
  rfl

theorem massV_eq (n : ℕ) : (∫ w in level n, wave V₀ w ^ 2 ∂law) = massV n := by
  have hm : regularReal V₀ := by
    intro α _ L hl
    exact (((measurable_const.mul (regular_wave hl measurable_const)).add
      (measurable_const.mul (regular_Y hl measurable_const))).sub
      (measurable_const.mul (regular_wave hl measurable_const))).div_const _
  have hp : symmetricReal (fun l => V₀ l ^ 2) := by
    intro l k h
    simp only [V₀, columnAt, numeratorAt, X, Y, diff_perm _ h]
  have he : (fun w => wave V₀ w ^ 2) = liftShape 1 (fun l => V₀ l ^ 2) := by
    simp only [sq, wave_product]
  have hi := (memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀
  rw [he] at hi ⊢
  exact level_integral n (fun {_} _ {_} hl => (hm hl).pow_const 2) hp (fun _ => sq_nonneg _)
    hi.integrableOn

theorem first_column : (∫ w in level 0, wave V₀ w ^ 2 ∂law) = (73/250)^2/c := by
  rw [level, singleton_mass, integral_dirac, wave, div_pow, Real.sq_sqrt (residual_nonneg zero_lt_one _),
    V₀, columnAt, div_pow, Real.sq_sqrt c_pos.le]
  norm_num [Shape.lengths, Shape.residual, numeratorAt, X, Y, diff, ramp, e₀, alpha, beta, j, c]

theorem split_column :
    (∫ w in cols, wave V₀ w ^ 2 ∂law) =
      154951/90000 - ((73/250)^2/c + massV 1 + massV 2) := by
  have hi := (memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀
  rw [cols, tail_from_four hi, norm_V₀, first_column, massV_eq, massV_eq]
  norm_num [normAt, e₀, alpha, beta, j, c]

structure Table : Prop where
  rowThree : third ≤ 0.08448049
  rowHigh : high ≤ 0.04311362
  colTwo : 0.831579237 ≤ massV 1
  colThree : 0.252419037 ≤ massV 2

theorem Table.bounds (h : Table) : rowIntegral < 0.12762 ∧ columnIntegral < 0.06926 := by
  rw [rowIntegral, columnIntegral, row_shape_integral, long_shape_integral]
  constructor
  · apply row_displacement
    rw [split_row]
    linarith only [h.rowThree,h.rowHigh]
  · apply column_displacement
    rw [split_column]
    norm_num [c]
    linarith only [h.colTwo,h.colThree]

theorem Table.ordinary (h : Table) (ha : CompactMoments shapeSections Shape.K) : EventuallyChen :=
  ordinary_of_compact ha h.bounds.1.le h.bounds.2.le

end SpectralChen.Endpoint
end
end


/- Cubature.lean -/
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


/- CubatureWeighted.lean -/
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
