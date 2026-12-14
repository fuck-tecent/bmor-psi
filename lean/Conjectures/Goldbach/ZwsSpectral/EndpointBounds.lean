import Conjectures.Goldbach.ZwsSpectral.BudgetGroup
import Conjectures.Goldbach.ZwsSpectral.IsometryCutoffGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- EndpointBounds.lean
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
