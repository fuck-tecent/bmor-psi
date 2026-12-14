import Conjectures.Tfc.Tf049

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF054

/-! ### Decaying weight and collar cutoff definitions and regularity -/

def decayWeight (N : ℕ) (p : ℝ) (x : TF049.X N) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) * (p - 1)) / 2))

def collarCutoff (N : ℕ) (ε : ℝ) (x : TF049.X N) : ℝ :=
  min 1 (max 0 ((|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2)))

lemma decayWeight_pos {N : ℕ} {p : ℝ} (x : TF049.X N) : 0 < decayWeight N p x := by
  unfold decayWeight
  exact Real.rpow_pos_of_pos (by positivity) _

lemma decayWeight_le_one {N : ℕ} {p : ℝ} (hp : 1 < p) (x : TF049.X N) :
    decayWeight N p x ≤ 1 := by
  unfold decayWeight
  have hbase : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hexp : -(((N : ℝ) * (p - 1)) / 2) ≤ 0 := by
    have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith [mul_nonneg hN0 hp1]
  exact Real.rpow_le_one_of_one_le_of_nonpos hbase hexp

lemma decayWeight_cont (N : ℕ) (p : ℝ) : Continuous (decayWeight N p) := by
  unfold decayWeight
  have hbase : Continuous (fun x : TF049.X N => 1 + ‖x‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  exact hbase.rpow_const fun x => Or.inl (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)

private lemma rpow_quad_hasDerivAt (γ r : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ (-(γ / 2)))
      (-(γ / 2) * (1 + r ^ 2) ^ (-(γ / 2) - 1) * (2 * r)) r := by
  have hbase : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa [pow_one] using hasDerivAt_pow 2 r
    simpa using hsq.const_add (1 : ℝ)
  exact (hbase.rpow_const (p := -(γ / 2))
    (Or.inl (by positivity : 1 + r ^ 2 ≠ 0))).congr_deriv (by ring)

private lemma rpow_quad_deriv_abs_le {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    |-(γ / 2) * (1 + r ^ 2) ^ (-(γ / 2) - 1) * (2 * r)| ≤ γ := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have hge1 : (1 : ℝ) ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
  have hrew : -(γ / 2) * (1 + r ^ 2) ^ (-(γ / 2) - 1) * (2 * r) =
      -(γ * r * (1 + r ^ 2) ^ (-(γ / 2) - 1)) := by ring
  rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos hγ,
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have hsplit : (1 + r ^ 2) ^ (-(γ / 2) - 1) =
      (1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
  rw [hsplit]
  have hr_le : |r| ≤ 1 + r ^ 2 := by
    have hsq : 0 ≤ (|r| - 1) ^ 2 := sq_nonneg _
    have habs_sq : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith [hsq, habs_sq]
  have hpow_le : (1 + r ^ 2) ^ (-(γ / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
  have hprod_le : |r| * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹) ≤ 1 := by
    have h1 : |r| * (1 + r ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hpos, one_mul]
      exact hr_le
    calc
      |r| * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹)
        = (|r| * (1 + r ^ 2)⁻¹) * (1 + r ^ 2) ^ (-(γ / 2)) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 hpow_le (Real.rpow_nonneg hpos.le _) zero_le_one
      _ = 1 := one_mul 1
  calc
    γ * |r| * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹)
      = γ * (|r| * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹)) := by ring
    _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hprod_le hγ.le
    _ = γ := mul_one γ

private lemma rpow_quad_lip_lt {γ a b : ℝ} (hγ : 0 < γ) (hab : a < b) :
    |(1 + b ^ 2) ^ (-(γ / 2)) - (1 + a ^ 2) ^ (-(γ / 2))| ≤ γ * (b - a) := by
  let f : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-(γ / 2))
  let f' : ℝ → ℝ := fun t => -(γ / 2) * (1 + t ^ 2) ^ (-(γ / 2) - 1) * (2 * t)
  have hf_cont : ContinuousOn f (Icc a b) :=
    fun t _ => (rpow_quad_hasDerivAt γ t).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t :=
    fun t _ => rpow_quad_hasDerivAt γ t
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' hab hf_cont hf_deriv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : f b - f a = f' c * (b - a) := by
    rw [hc, div_mul_cancel₀ _ hba.ne']
  change |f b - f a| ≤ γ * (b - a)
  rw [hdiff, abs_mul, abs_of_pos hba]
  exact mul_le_mul_of_nonneg_right (rpow_quad_deriv_abs_le hγ c) hba.le

lemma decayWeight_lipschitz {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 1 < p) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : TF049.X N,
      |decayWeight N p x - decayWeight N p y| ≤ L * ‖x - y‖ := by
  let γ : ℝ := (N : ℝ) * (p - 1)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hγ : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  refine ⟨γ, hγ.le, fun x y => ?_⟩
  have hrad : |decayWeight N p x - decayWeight N p y| ≤ γ * |‖x‖ - ‖y‖| := by
    unfold decayWeight
    change |(1 + ‖x‖ ^ 2) ^ (-(γ / 2)) - (1 + ‖y‖ ^ 2) ^ (-(γ / 2))| ≤ γ * |‖x‖ - ‖y‖|
    rcases lt_trichotomy ‖x‖ ‖y‖ with hlt | heq | hgt
    · rw [abs_sub_comm ((1 + ‖x‖ ^ 2) ^ _), abs_sub_comm ‖x‖, abs_of_pos (sub_pos.mpr hlt)]
      exact rpow_quad_lip_lt hγ hlt
    · rw [heq, sub_self, sub_self, abs_zero, mul_zero]
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact rpow_quad_lip_lt hγ hgt
  exact hrad.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hγ.le)

lemma collarCutoff_mem_Icc {N : ℕ} {ε : ℝ} (x : TF049.X N) :
    0 ≤ collarCutoff N ε x ∧ collarCutoff N ε x ≤ 1 := by
  unfold collarCutoff
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma collarCutoff_zero_of_lt {N : ℕ} {ε : ℝ} (hε : 0 < ε) {x : TF049.X N}
    (hx : |‖x‖ - TF046Ann.R N| ≤ ε / 2) : collarCutoff N ε x = 0 := by
  unfold collarCutoff
  have hdiv : (|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
  rw [max_eq_left hdiv, min_eq_right zero_le_one]

lemma collarCutoff_one_of_ge {N : ℕ} {ε : ℝ} (hε : 0 < ε) {x : TF049.X N}
    (hx : ε ≤ |‖x‖ - TF046Ann.R N|) : collarCutoff N ε x = 1 := by
  unfold collarCutoff
  have h1 : (1 : ℝ) ≤ (|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2) := by
    rw [le_div_iff₀ (half_pos hε)]
    linarith
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

lemma collarCutoff_cont (N : ℕ) (ε : ℝ) : Continuous (collarCutoff N ε) := by
  unfold collarCutoff
  have h1 : Continuous (fun x : TF049.X N => |‖x‖ - TF046Ann.R N|) :=
    (continuous_norm.sub continuous_const).abs
  exact continuous_const.min (continuous_const.max ((h1.sub continuous_const).div_const (ε / 2)))

private lemma abs_min_const_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h1 : min c a = -max (-c) (-a) := by rw [← min_neg_neg, neg_neg, neg_neg]
  have h2 : min c b = -max (-c) (-b) := by rw [← min_neg_neg, neg_neg, neg_neg]
  rw [h1, h2, neg_sub_neg, abs_sub_comm, max_comm (-c), max_comm (-c)]
  calc
    |max (-a) (-c) - max (-b) (-c)| ≤ |-a - -b| := abs_max_sub_max_le_abs (-a) (-b) (-c)
    _ = |a - b| := by rw [neg_sub_neg, abs_sub_comm]

lemma collarCutoff_lipschitz {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ x y : TF049.X N, |collarCutoff N ε x - collarCutoff N ε y| ≤ (2 / ε) * ‖x - y‖ := by
  intro x y
  unfold collarCutoff
  refine (abs_min_const_sub_le 1 _ _).trans ?_
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  have hdiff : (|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2) -
      (|‖y‖ - TF046Ann.R N| - ε / 2) / (ε / 2) =
      (2 / ε) * (|‖x‖ - TF046Ann.R N| - |‖y‖ - TF046Ann.R N|) := by
    field_simp [hε.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos two_pos hε)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact abs_norm_sub_norm_le x y

/-! ### Smooth O(α) kernel mass and coefficient bounds -/

private lemma mass_eq_kernelMassFactor (N : ℕ) (a : ℝ) :
    TF046M.mass N a = kernelMassFactor N a := by
  unfold TF046M.mass kernelMassFactor
  rw [add_comm (a / 2) 1]

private lemma mass_nonneg {N : ℕ} {α : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hαN : α < (N : ℝ)) :
    0 ≤ TF046M.mass N α := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold TF046M.mass
  have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNpos)
  have h3 : 0 < Real.Gamma (α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma mass_uniform_bound {N : ℕ} {α₀ : ℝ} (hN : 2 ≤ N) (hα₀N : α₀ < (N : ℝ)) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → TF046M.mass N α ≤ M₀ := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgm (r : ℝ) (hr : 0 < r) : ContinuousAt Real.Gamma r :=
    (Real.differentiableAt_Gamma (fun n => ne_of_gt
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hr))).continuousAt
  have hcont : ContinuousOn (TF046M.mass N) (Icc 0 α₀) := by
    intro a ha
    have hnum_pos : 0 < ((N : ℝ) - a) / 2 := by linarith [ha.2]
    have hden_pos : 0 < a / 2 + 1 := by linarith [ha.1]
    have hgn_pos : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNpos)
    have hga_pos : 0 < Real.Gamma (a / 2 + 1) := Real.Gamma_pos_of_pos hden_pos
    have hnum : ContinuousAt (fun t : ℝ => Real.Gamma (((N : ℝ) - t) / 2)) a :=
      (hgm _ hnum_pos).comp (f := fun t : ℝ => ((N : ℝ) - t) / 2)
        (show ContinuousAt (fun t : ℝ => ((N : ℝ) - t) / 2) a by fun_prop)
    have hden : ContinuousAt (fun t : ℝ => Real.Gamma (t / 2 + 1)) a :=
      (hgm _ hden_pos).comp (f := fun t : ℝ => t / 2 + 1)
        (show ContinuousAt (fun t : ℝ => t / 2 + 1) a by fun_prop)
    have hpow : ContinuousAt (fun t : ℝ => (2 : ℝ) ^ t) a :=
      Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)
    have hfull : ContinuousAt (TF046M.mass N) a := by
      unfold TF046M.mass
      exact hnum.div ((continuousAt_const.mul hpow).mul hden) (by positivity)
    exact hfull.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun α hα hαle => ?_⟩
  have hle : ‖TF046M.mass N α‖ ≤ C := hC α ⟨hα.le, hαle⟩
  rw [Real.norm_eq_abs] at hle
  exact ((le_abs_self _).trans hle).trans (le_max_left C 1)

private lemma mass_sub_one_linear_bound {N : ℕ} {α₀ M₀ : ℝ}
    (hN : 2 ≤ N) (hα₀N : α₀ < (N : ℝ)) (hM₀ : 0 < M₀)
    (hmass : ∀ α : ℝ, 0 < α → α ≤ α₀ → TF046M.mass N α ≤ M₀) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → |TF046M.mass N α - 1| ≤ C_b * α := by
  have hN1 : 1 ≤ N := by omega
  have hlim := kernelMassFactor_first_order hN1
  have hev := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let C_b : ℝ := max (|firstCoefficient N| + 1) ((M₀ + 1) / δ)
  have hCb_pos : 0 < C_b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_b, hCb_pos, fun α hα hαle => ?_⟩
  by_cases hlt : α < δ
  · have hdist : dist α 0 < δ := by simpa [Real.dist_eq, abs_of_pos hα] using hlt
    have hq := hball hdist hα
    rw [Real.dist_eq] at hq
    have hq_le : |(kernelMassFactor N α - 1) / α| ≤ |firstCoefficient N| + 1 := by
      have htri := abs_sub_abs_le_abs_sub ((kernelMassFactor N α - 1) / α) (firstCoefficient N)
      linarith
    rw [abs_div, abs_of_pos hα, div_le_iff₀ hα] at hq_le
    rw [mass_eq_kernelMassFactor]
    exact hq_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hα.le)
  · have hge : δ ≤ α := le_of_not_gt hlt
    have hm_nn : 0 ≤ TF046M.mass N α := mass_nonneg hN hα (hαle.trans_lt hα₀N)
    have hm_le : TF046M.mass N α ≤ M₀ := hmass α hα hαle
    have habs : |TF046M.mass N α - 1| ≤ M₀ + 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hlin : M₀ + 1 ≤ ((M₀ + 1) / δ) * α := by
      have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ (M₀ + 1) / δ by positivity)
      rwa [div_mul_cancel₀ _ hδ.ne'] at hmul
    exact (habs.trans hlin).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hα.le)

/-! ### Truncated power integrability and pointwise far majorant -/

private lemma powCut_nonneg {N : ℕ} (t : ℝ) (s : Set ℝ) (x : TF049.X N) :
    0 ≤ TF046M.powCut N t s x := by
  unfold TF046M.powCut
  split
  · exact le_rfl
  · by_cases hx : ‖x‖ ∈ s
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_nonneg (norm_nonneg x) _
    · rw [Set.indicator_of_notMem hx]

private lemma powCut_near_integrable {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    Integrable (TF046M.powCut N t (Iio 1)) volume := by
  by_contra hnot
  have hval := TF046M.cut_near hN ht
  have hpos : 0 < TF046M.area N / t := div_pos (TF046M.area_pos hN) ht
  exact hpos.ne' (hval.symm.trans (integral_undef hnot))

private lemma powCut_far_integrable {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : 0 < d) :
    Integrable (TF046M.powCut N (0 - d) (Ici 1)) volume := by
  by_contra hnot
  have hval := TF046M.cut_far hN hd
  have hpos : 0 < TF046M.area N / (d - 0) := div_pos (TF046M.area_pos hN) (by linarith)
  exact hpos.ne' (hval.symm.trans (integral_undef hnot))

private lemma decayWeight_le_rpow_one_add {N : ℕ} {p : ℝ} (hp : 1 < p) (y : TF049.X N) :
    decayWeight N p y ≤
      (2 : ℝ) ^ (((N : ℝ) * (p - 1)) / 2) * (1 + ‖y‖) ^ (-((N : ℝ) * (p - 1))) := by
  let γ : ℝ := (N : ℝ) * (p - 1)
  have hγ_nn : 0 ≤ γ := mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hp.le)
  have h1y : 0 < 1 + ‖y‖ := by positivity
  have hsq : (1 + ‖y‖) ^ 2 / 2 ≤ 1 + ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖y‖)]
  unfold decayWeight
  change (1 + ‖y‖ ^ 2) ^ (-(γ / 2)) ≤ (2 : ℝ) ^ (γ / 2) * (1 + ‖y‖) ^ (-γ)
  have hstep : (1 + ‖y‖ ^ 2) ^ (-(γ / 2)) ≤ ((1 + ‖y‖) ^ 2 / 2) ^ (-(γ / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
  refine hstep.trans (le_of_eq ?_)
  rw [Real.div_rpow (sq_nonneg _) two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm,
    ← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul h1y.le]
  congr 2
  push_cast
  ring

private lemma far_decay_pointwise {N : ℕ} {p α : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hα_le : α ≤ ((N : ℝ) * (p - 1)) / 2)
    (x z : TF049.X N) (hz1 : 1 ≤ ‖z‖) :
    let γ : ℝ := (N : ℝ) * (p - 1)
    ‖z‖ ^ (α - (N : ℝ)) * decayWeight N p (x - z) ≤
      TF046M.powCut N (0 - γ / 2) (Ici 1) z +
        (2 : ℝ) ^ (N : ℝ) *
          (({y : TF049.X N | ‖y‖ < 1}.indicator (fun _ => (1 : ℝ)) (x - z)) +
            TF046M.powCut N (0 - γ / 2) (Ici 1) (x - z)) := by
  intro γ
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hγ_pos : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  have hγ_lt_N : γ < (N : ℝ) := by
    have : p - 1 < 1 := by linarith
    nlinarith
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hpow_z : ‖z‖ ^ (α - (N : ℝ)) ≤ ‖z‖ ^ (γ / 2 - (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hz1 (sub_le_sub_right hα_le _)
  have hcut_z : TF046M.powCut N (0 - γ / 2) (Ici 1) z = ‖z‖ ^ (-(γ / 2) - (N : ℝ)) := by
    unfold TF046M.powCut
    simp only [hz_ne, ite_false, Set.indicator_of_mem (show ‖z‖ ∈ Ici (1 : ℝ) from hz1), zero_sub]
  have hdec_nn : 0 ≤ (2 : ℝ) ^ (N : ℝ) *
      (({y : TF049.X N | ‖y‖ < 1}.indicator (fun _ => (1 : ℝ)) (x - z)) +
        TF046M.powCut N (0 - γ / 2) (Ici 1) (x - z)) := by
    have h1 : 0 ≤ ({y : TF049.X N | ‖y‖ < 1}.indicator (fun _ => (1 : ℝ)) (x - z)) := by
      by_cases hm : ‖x - z‖ < 1
      · simp [Set.indicator_of_mem, hm]
      · simp [Set.indicator_of_notMem, hm]
    exact mul_nonneg (by positivity) (add_nonneg h1 (powCut_nonneg _ _ _))
  by_cases hcmp : ‖z‖ ≤ ‖x - z‖
  · have hxz_pos : 0 < ‖x - z‖ := hz_pos.trans_le hcmp
    have hdw_le : decayWeight N p (x - z) ≤ ‖z‖ ^ (-γ) := by
      unfold decayWeight
      change (1 + ‖x - z‖ ^ 2) ^ (-(γ / 2)) ≤ ‖z‖ ^ (-γ)
      have h1 : (1 + ‖x - z‖ ^ 2) ^ (-(γ / 2)) ≤ (‖x - z‖ ^ 2) ^ (-(γ / 2)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxz_pos) (by linarith) (by linarith)
      have h2 : (‖x - z‖ ^ 2) ^ (-(γ / 2)) = ‖x - z‖ ^ (-γ) := by
        rw [← Real.rpow_natCast ‖x - z‖ 2, ← Real.rpow_mul hxz_pos.le]
        congr 1; push_cast; ring
      have h3 : ‖x - z‖ ^ (-γ) ≤ ‖z‖ ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hz_pos hcmp (by linarith)
      exact (h1.trans_eq h2).trans h3
    have hcomb : ‖z‖ ^ (γ / 2 - (N : ℝ)) * ‖z‖ ^ (-γ) = ‖z‖ ^ (-(γ / 2) - (N : ℝ)) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    have hterm : ‖z‖ ^ (α - (N : ℝ)) * decayWeight N p (x - z) ≤
        TF046M.powCut N (0 - γ / 2) (Ici 1) z := by
      rw [hcut_z, ← hcomb]
      exact mul_le_mul hpow_z hdw_le (decayWeight_pos _).le (by positivity)
    linarith
  · have hlt : ‖x - z‖ < ‖z‖ := lt_of_not_ge hcmp
    have hhalf : (1 + ‖x - z‖) / 2 ≤ ‖z‖ := by linarith
    have h1xz_pos : 0 < 1 + ‖x - z‖ := by positivity
    have hpow_xz : ‖z‖ ^ (γ / 2 - (N : ℝ)) ≤
        (2 : ℝ) ^ ((N : ℝ) - γ / 2) * (1 + ‖x - z‖) ^ (γ / 2 - (N : ℝ)) := by
      have h1 : ‖z‖ ^ (γ / 2 - (N : ℝ)) ≤ ((1 + ‖x - z‖) / 2) ^ (γ / 2 - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      refine h1.trans (le_of_eq ?_)
      rw [Real.div_rpow h1xz_pos.le two_pos.le,
        show γ / 2 - (N : ℝ) = -((N : ℝ) - γ / 2) by ring,
        Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    have hdw_le := decayWeight_le_rpow_one_add hp (x - z)
    have hprod_le : ‖z‖ ^ (α - (N : ℝ)) * decayWeight N p (x - z) ≤
        (2 : ℝ) ^ (N : ℝ) * (1 + ‖x - z‖) ^ (-(γ / 2) - (N : ℝ)) := by
      have hmul := mul_le_mul (hpow_z.trans hpow_xz) hdw_le (decayWeight_pos _).le (by positivity)
      refine hmul.trans (le_of_eq ?_)
      have h2exp : (2 : ℝ) ^ ((N : ℝ) - γ / 2) * (2 : ℝ) ^ (γ / 2) = (2 : ℝ) ^ (N : ℝ) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have h1exp : (1 + ‖x - z‖) ^ (γ / 2 - (N : ℝ)) * (1 + ‖x - z‖) ^ (-γ) =
          (1 + ‖x - z‖) ^ (-(γ / 2) - (N : ℝ)) := by
        rw [← Real.rpow_add h1xz_pos]; congr 1; ring
      calc
        (2 : ℝ) ^ ((N : ℝ) - γ / 2) * (1 + ‖x - z‖) ^ (γ / 2 - (N : ℝ)) *
            ((2 : ℝ) ^ (γ / 2) * (1 + ‖x - z‖) ^ (-γ))
          = ((2 : ℝ) ^ ((N : ℝ) - γ / 2) * (2 : ℝ) ^ (γ / 2)) *
              ((1 + ‖x - z‖) ^ (γ / 2 - (N : ℝ)) * (1 + ‖x - z‖) ^ (-γ)) := by ring
        _ = (2 : ℝ) ^ (N : ℝ) * (1 + ‖x - z‖) ^ (-(γ / 2) - (N : ℝ)) := by rw [h2exp, h1exp]
    have hdom : (1 + ‖x - z‖) ^ (-(γ / 2) - (N : ℝ)) ≤
        ({y : TF049.X N | ‖y‖ < 1}.indicator (fun _ => (1 : ℝ)) (x - z)) +
          TF046M.powCut N (0 - γ / 2) (Ici 1) (x - z) := by
      by_cases hsmall : ‖x - z‖ < 1
      · have hle1 : (1 + ‖x - z‖) ^ (-(γ / 2) - (N : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (x - z)]) (by linarith)
        rw [Set.indicator_of_mem (show x - z ∈ {y : TF049.X N | ‖y‖ < 1} from hsmall)]
        linarith [powCut_nonneg (0 - γ / 2) (Ici 1) (x - z)]
      · have hge1 : 1 ≤ ‖x - z‖ := le_of_not_gt hsmall
        have hxz_pos : 0 < ‖x - z‖ := zero_lt_one.trans_le hge1
        have hxz_ne : x - z ≠ 0 := norm_pos_iff.mp hxz_pos
        have hcut_xz : TF046M.powCut N (0 - γ / 2) (Ici 1) (x - z) =
            ‖x - z‖ ^ (-(γ / 2) - (N : ℝ)) := by
          unfold TF046M.powCut
          simp only [hxz_ne, ite_false, Set.indicator_of_mem (show ‖x - z‖ ∈ Ici (1 : ℝ) from hge1),
            zero_sub]
        have hle_norm : (1 + ‖x - z‖) ^ (-(γ / 2) - (N : ℝ)) ≤ ‖x - z‖ ^ (-(γ / 2) - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hxz_pos (by linarith) (by linarith)
        rw [Set.indicator_of_notMem (show x - z ∉ {y : TF049.X N | ‖y‖ < 1} from hsmall),
          zero_add, hcut_xz]
        exact hle_norm
    have hstep2 := hprod_le.trans (mul_le_mul_of_nonneg_left hdom (by positivity))
    linarith [powCut_nonneg (0 - γ / 2) (Ici 1) z]

/-! ### Main operator approximation theorem for decaying Lipschitz test functions -/

theorem decaying_test_op_bound {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {χ : TF049.X N → ℝ} {A L : ℝ} (hA : 0 < A) (hL : 0 ≤ L)
    (hχ_cont : Continuous χ) (hχ_nn : ∀ x, 0 ≤ χ x)
    (hχ_le : ∀ x, χ x ≤ A * decayWeight N p x)
    (hχ_lip : ∀ x y, |χ x - χ y| ≤ L * ‖x - y‖) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ α : ℝ, 0 < α → α ≤ min (((N : ℝ) * (p - 1)) / 2) (TF049.bound N p / 2) →
        ∀ x : TF049.X N,
          Integrable (fun y : TF049.X N => TF049.K N α (x - y) * χ y) volume ∧
          |(∫ y : TF049.X N, TF049.K N α (x - y) * χ y) - χ x| ≤ C_L * α := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let γ : ℝ := (N : ℝ) * (p - 1)
  have hγ_pos : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  have hγ2_pos : 0 < γ / 2 := half_pos hγ_pos
  let α_max : ℝ := min (γ / 2) (TF049.bound N p / 2)
  have hα_max_lt_N : α_max < (N : ℝ) := by
    have h1 : α_max ≤ TF049.bound N p / 2 := min_le_right _ _
    have h2 : TF049.bound N p ≤ (N : ℝ) := TF049.bound_le_N
    linarith
  obtain ⟨M₀, hM₀, hmass_bd⟩ := mass_uniform_bound hN hα_max_lt_N
  obtain ⟨C_b, hCb, hmass_lin⟩ := mass_sub_one_linear_bound hN hα_max_lt_N hM₀ hmass_bd
  have harea_pos : 0 < TF046M.area N := TF046M.area_pos hN
  let B : Set (TF049.X N) := {z : TF049.X N | ‖z‖ < 1}
  have hB_meas : MeasurableSet B := measurableSet_preimage measurable_norm measurableSet_Iio
  have hB_eq : B = Metric.ball (0 : TF049.X N) 1 := by
    ext z; simp [B, Metric.mem_ball]
  have hB_lt_top : volume B < ⊤ := by
    rw [hB_eq]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) measure_closedBall_lt_top
  have hB_ind_int : Integrable (B.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_lt_top.ne)
  have hfar_pow_int : Integrable (TF046M.powCut N (0 - γ / 2) (Ici 1)) volume :=
    powCut_far_integrable hN hγ2_pos
  let g_dec : TF049.X N → ℝ := fun y =>
    B.indicator (fun _ => (1 : ℝ)) y + TF046M.powCut N (0 - γ / 2) (Ici 1) y
  have hg_dec_int : Integrable g_dec volume := hB_ind_int.add hfar_pow_int
  have hg_dec_nn : ∀ y : TF049.X N, 0 ≤ g_dec y := fun y => by
    have h1 : 0 ≤ B.indicator (fun _ => (1 : ℝ)) y := by
      by_cases hm : y ∈ B
      · simp [Set.indicator_of_mem, hm]
      · simp [Set.indicator_of_notMem, hm]
    exact add_nonneg h1 (powCut_nonneg _ _ _)
  let C_far_int : ℝ := TF046M.area N / (γ / 2) + (2 : ℝ) ^ (N : ℝ) * (∫ y : TF049.X N, g_dec y)
  have hC_far_int_pos : 0 < C_far_int := by
    exact add_pos_of_pos_of_nonneg (div_pos harea_pos hγ2_pos)
      (mul_nonneg (by positivity) (integral_nonneg hg_dec_nn))
  let C_L : ℝ := C_b * A + L * M₀ + A * (M₀ / TF046M.area N) * C_far_int
  have hCL_pos : 0 < C_L := by
    exact add_pos (add_pos_of_pos_of_nonneg (mul_pos hCb hA) (mul_nonneg hL hM₀.le)) (by positivity)
  refine ⟨C_L, hCL_pos, fun α hα hα_le x => ?_⟩
  have hα_le_γ2 : α ≤ γ / 2 := hα_le.trans (min_le_left _ _)
  have hαN : α < (N : ℝ) := hα_le.trans_lt hα_max_lt_N
  have hcoeff_pos : 0 < TF046M.coeff N α := by
    unfold TF046M.coeff
    have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hcoeff_le : TF046M.coeff N α ≤ (M₀ / TF046M.area N) * α := by
    have hac := TF046M.area_coeff hN hα
    have hmle := hmass_bd α hα hα_le
    rw [div_mul_eq_mul_div, le_div_iff₀ harea_pos, hac]
    nlinarith
  have hχ_bd : ∀ y : TF049.X N, χ y ≤ A := fun y =>
    (hχ_le y).trans (mul_le_of_le_one_right hA.le (decayWeight_le_one hp y))
  let F : TF049.X N → ℝ := fun z => TF049.K N α z * χ (x - z)
  have hF_meas : AEStronglyMeasurable F volume :=
    ((TF046S.riesz_meas N α).mul (hχ_cont.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
  have hF_nn : ∀ z : TF049.X N, 0 ≤ F z := fun z =>
    mul_nonneg (TF046S.riesz_pos hα hαN z) (hχ_nn (x - z))
  -- Near kernel identification and integral on B
  have hK_ind_eq : B.indicator (TF049.K N α) =
      fun z => TF046M.coeff N α * TF046M.powCut N α (Iio 1) z := by
    funext z
    by_cases hz0 : z = 0
    · subst hz0
      by_cases hm : (0 : TF049.X N) ∈ B
      · simp [Set.indicator_of_mem, hm, TF046.riesz, TF046M.powCut]
      · simp [Set.indicator_of_notMem, hm, TF046M.powCut]
    · by_cases hm : ‖z‖ < 1
      · simp only [Set.indicator_of_mem (show z ∈ B from hm)]
        change TF046.riesz N α z = TF046M.coeff N α * TF046M.powCut N α (Iio 1) z
        unfold TF046.riesz TF046M.coeff TF046M.powCut
        simp only [hz0, ite_false, Set.indicator_of_mem (show ‖z‖ ∈ Iio (1 : ℝ) from hm)]
      · simp only [Set.indicator_of_notMem (show z ∉ B from hm)]
        unfold TF046M.powCut
        simp only [hz0, ite_false, Set.indicator_of_notMem (show ‖z‖ ∉ Iio (1 : ℝ) from hm),
          mul_zero]
  have hK_B_int : IntegrableOn (TF049.K N α) B volume := by
    rw [← integrable_indicator_iff hB_meas, hK_ind_eq]
    exact (powCut_near_integrable hN hα).const_mul (TF046M.coeff N α)
  have hK_B_val : (∫ z in B, TF049.K N α z) = TF046M.mass N α := by
    rw [← integral_indicator hB_meas, hK_ind_eq, integral_const_mul, TF046M.cut_near hN hα]
    have hac := TF046M.area_coeff hN hα
    calc
      TF046M.coeff N α * (TF046M.area N / α)
        = (TF046M.coeff N α * TF046M.area N) / α := by ring
      _ = (α * TF046M.mass N α) / α := by rw [hac]
      _ = TF046M.mass N α := mul_div_cancel_left₀ _ hα.ne'
  have hF_B_int : IntegrableOn F B volume := by
    refine (hK_B_int.const_mul A).mono' hF_meas.restrict ?_
    filter_upwards [ae_restrict_mem hB_meas] with z _
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn z)]
    dsimp only [F]
    calc
      TF049.K N α z * χ (x - z) ≤ TF049.K N α z * A :=
        mul_le_mul_of_nonneg_left (hχ_bd (x - z)) (TF046S.riesz_pos hα hαN z)
      _ = A * TF049.K N α z := mul_comm _ _
  -- Far integrability and O(α) bound on Bᶜ
  let h_far : TF049.X N → ℝ := fun z =>
    TF046M.powCut N (0 - γ / 2) (Ici 1) z + (2 : ℝ) ^ (N : ℝ) * g_dec (x - z)
  have hh_far_int : Integrable h_far volume :=
    hfar_pow_int.add ((hg_dec_int.comp_sub_left x).const_mul ((2 : ℝ) ^ (N : ℝ)))
  have hh_far_nn : ∀ z : TF049.X N, 0 ≤ h_far z := fun z => by
    exact add_nonneg (powCut_nonneg _ _ _) (mul_nonneg (by positivity) (hg_dec_nn (x - z)))
  have hF_Bc_le : ∀ z ∈ Bᶜ, F z ≤ (A * TF046M.coeff N α) * h_far z := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := le_of_not_gt hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz1)
    have hK_eq : TF049.K N α z = TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ)) := by
      change TF046.riesz N α z = _
      unfold TF046.riesz TF046M.coeff
      simp [hz_ne]
    have hpt := far_decay_pointwise hN hp hp2 hα_le_γ2 x z hz1
    dsimp only [F]
    rw [hK_eq]
    calc
      TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ)) * χ (x - z)
        ≤ TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ)) * (A * decayWeight N p (x - z)) :=
          mul_le_mul_of_nonneg_left (hχ_le (x - z)) (by positivity)
      _ = (A * TF046M.coeff N α) * (‖z‖ ^ (α - (N : ℝ)) * decayWeight N p (x - z)) := by ring
      _ ≤ (A * TF046M.coeff N α) * h_far z :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
  have hF_Bc_int : IntegrableOn F Bᶜ volume := by
    refine ((hh_far_int.const_mul (A * TF046M.coeff N α)).integrableOn).mono' hF_meas.restrict ?_
    filter_upwards [ae_restrict_mem hB_meas.compl] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn z)]
    exact hF_Bc_le z hz
  have hF_int : Integrable F volume := by
    have hunion : IntegrableOn F (B ∪ Bᶜ) volume := hF_B_int.union hF_Bc_int
    rwa [union_compl_self, integrableOn_univ] at hunion
  -- Translate back from z to y = x - z for integrability and integral identity
  have hint_y : Integrable (fun y : TF049.X N => TF049.K N α (x - y) * χ y) volume := by
    have h := hF_int.comp_sub_left x
    simpa only [F, sub_sub_cancel] using h
  have hint_eq : (∫ y : TF049.X N, TF049.K N α (x - y) * χ y) = ∫ z : TF049.X N, F z := by
    have h := integral_sub_left_eq_self F volume x
    simpa only [F, sub_sub_cancel] using h
  -- Near error bound: |(∫ z in B, F z) - χ x| ≤ (C_b * A + L * M₀) * α
  have hnear_err : |(∫ z in B, F z) - χ x| ≤ (C_b * A + L * M₀) * α := by
    have hKx_int : IntegrableOn (fun z => TF049.K N α z * χ x) B volume :=
      hK_B_int.mul_const (χ x)
    have hKx_val : (∫ z in B, TF049.K N α z * χ x) = TF046M.mass N α * χ x := by
      rw [integral_mul_const, hK_B_val]
    have hdiff_eq : (∫ z in B, F z) - χ x =
        (∫ z in B, TF049.K N α z * (χ (x - z) - χ x)) + (TF046M.mass N α - 1) * χ x := by
      have hsub : (∫ z in B, F z) - (∫ z in B, TF049.K N α z * χ x) =
          ∫ z in B, TF049.K N α z * (χ (x - z) - χ x) := by
        rw [← integral_sub hF_B_int hKx_int]
        congr 1; funext z; dsimp only [F]; ring
      rw [hKx_val] at hsub
      linarith
    have hterm1 : |(TF046M.mass N α - 1) * χ x| ≤ C_b * A * α := by
      rw [abs_mul, abs_of_nonneg (hχ_nn x)]
      calc
        |TF046M.mass N α - 1| * χ x ≤ (C_b * α) * A :=
          mul_le_mul (hmass_lin α hα hα_le) (hχ_bd x) (hχ_nn x) (by positivity)
        _ = C_b * A * α := by ring
    have hlip_dom_int : Integrable (fun z : TF049.X N =>
        (L * TF046M.coeff N α) * TF046M.powCut N (α + 1) (Iio 1) z) volume :=
      (powCut_near_integrable hN (by linarith : 0 < α + 1)).const_mul _
    have hdiff_int : IntegrableOn (fun z => TF049.K N α z * (χ (x - z) - χ x)) B volume := by
      have h := hF_B_int.sub hKx_int
      refine h.congr_fun (fun z _ => ?_) hB_meas
      dsimp only [F, Pi.sub_apply]
      ring
    have hterm2 : |∫ z in B, TF049.K N α z * (χ (x - z) - χ x)| ≤ L * M₀ * α := by
      have hpt : ∀ z ∈ B, |TF049.K N α z * (χ (x - z) - χ x)| ≤
          (L * TF046M.coeff N α) * TF046M.powCut N (α + 1) (Iio 1) z := by
        intro z hz
        by_cases hz0 : z = 0
        · subst hz0
          simp [TF046.riesz, TF046M.powCut]
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hlip_z : |χ (x - z) - χ x| ≤ L * ‖z‖ := by
            have h1 := hχ_lip (x - z) x
            have h2 : (x - z) - x = -z := by abel
            rwa [h2, norm_neg] at h1
          have hK_z : TF049.K N α z * ‖z‖ =
              TF046M.coeff N α * TF046M.powCut N (α + 1) (Iio 1) z := by
            change TF046.riesz N α z * ‖z‖ = _
            unfold TF046.riesz TF046M.coeff TF046M.powCut
            simp only [hz0, ite_false, Set.indicator_of_mem (show ‖z‖ ∈ Iio (1 : ℝ) from hz)]
            rw [mul_assoc]
            congr 1
            calc
              ‖z‖ ^ (α - (N : ℝ)) * ‖z‖ = ‖z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (1 : ℝ) := by
                rw [Real.rpow_one]
              _ = ‖z‖ ^ ((α - (N : ℝ)) + 1) := (Real.rpow_add hz_pos _ _).symm
              _ = ‖z‖ ^ (α + 1 - (N : ℝ)) := by congr 1; ring
          rw [abs_mul, abs_of_nonneg (TF046S.riesz_pos hα hαN z)]
          calc
            TF049.K N α z * |χ (x - z) - χ x|
              ≤ TF049.K N α z * (L * ‖z‖) :=
                mul_le_mul_of_nonneg_left hlip_z (TF046S.riesz_pos hα hαN z)
            _ = L * (TF049.K N α z * ‖z‖) := by ring
            _ = (L * TF046M.coeff N α) * TF046M.powCut N (α + 1) (Iio 1) z := by
                rw [hK_z]; ring
      have habs_le : |∫ z in B, TF049.K N α z * (χ (x - z) - χ x)| ≤
          ∫ z in B, |TF049.K N α z * (χ (x - z) - χ x)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z => TF049.K N α z * (χ (x - z) - χ x))
      have hdiv_le : TF046M.mass N α / (α + 1) ≤ M₀ :=
        (div_le_self (mass_nonneg hN hα hαN) (by linarith)).trans (hmass_bd α hα hα_le)
      calc
        |∫ z in B, TF049.K N α z * (χ (x - z) - χ x)|
          ≤ ∫ z in B, |TF049.K N α z * (χ (x - z) - χ x)| := habs_le
        _ ≤ ∫ z in B, (L * TF046M.coeff N α) * TF046M.powCut N (α + 1) (Iio 1) z :=
            setIntegral_mono_on hdiff_int.abs hlip_dom_int.integrableOn hB_meas hpt
        _ ≤ ∫ z : TF049.X N, (L * TF046M.coeff N α) * TF046M.powCut N (α + 1) (Iio 1) z :=
            setIntegral_le_integral hlip_dom_int
              (.of_forall fun z => mul_nonneg (by positivity) (powCut_nonneg _ _ _))
        _ = (L * TF046M.coeff N α) * (TF046M.area N / (α + 1)) := by
            rw [integral_const_mul, TF046M.cut_near hN (by linarith : 0 < α + 1)]
        _ = L * (TF046M.mass N α / (α + 1)) * α := by
            have hac := TF046M.area_coeff hN hα
            calc
              L * TF046M.coeff N α * (TF046M.area N / (α + 1))
                = L * ((TF046M.coeff N α * TF046M.area N) / (α + 1)) := by ring
              _ = L * ((α * TF046M.mass N α) / (α + 1)) := by rw [hac]
              _ = L * (TF046M.mass N α / (α + 1)) * α := by ring
        _ ≤ L * M₀ * α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le hL) hα.le
    rw [hdiff_eq]
    calc
      |(∫ z in B, TF049.K N α z * (χ (x - z) - χ x)) + (TF046M.mass N α - 1) * χ x|
        ≤ |∫ z in B, TF049.K N α z * (χ (x - z) - χ x)| + |(TF046M.mass N α - 1) * χ x| :=
          abs_add_le _ _
      _ ≤ L * M₀ * α + C_b * A * α := by exact add_le_add hterm2 hterm1
      _ = (C_b * A + L * M₀) * α := by ring
  -- Far error bound: |∫ z in Bᶜ, F z| ≤ A * (M₀ / area N) * C_far_int * α
  have hfar_err : |∫ z in Bᶜ, F z| ≤ A * (M₀ / TF046M.area N) * C_far_int * α := by
    have hnn_int : 0 ≤ ∫ z in Bᶜ, F z := setIntegral_nonneg hB_meas.compl fun z _ => hF_nn z
    rw [abs_of_nonneg hnn_int]
    have hh_int_val : (∫ z : TF049.X N, h_far z) = C_far_int := by
      dsimp only [h_far, C_far_int]
      rw [integral_add hfar_pow_int ((hg_dec_int.comp_sub_left x).const_mul _),
        integral_const_mul, TF046M.cut_far hN hγ2_pos, sub_zero,
        integral_sub_left_eq_self g_dec volume x]
    calc
      (∫ z in Bᶜ, F z)
        ≤ ∫ z in Bᶜ, (A * TF046M.coeff N α) * h_far z :=
          setIntegral_mono_on hF_Bc_int
            (hh_far_int.const_mul (A * TF046M.coeff N α)).integrableOn hB_meas.compl hF_Bc_le
      _ ≤ ∫ z : TF049.X N, (A * TF046M.coeff N α) * h_far z :=
          setIntegral_le_integral (hh_far_int.const_mul (A * TF046M.coeff N α))
            (.of_forall fun z => mul_nonneg (by positivity) (hh_far_nn z))
      _ = A * TF046M.coeff N α * C_far_int := by
          rw [integral_const_mul, hh_int_val]
      _ ≤ A * ((M₀ / TF046M.area N) * α) * C_far_int :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff_le hA.le) hC_far_int_pos.le
      _ = A * (M₀ / TF046M.area N) * C_far_int * α := by ring
  -- Combine near and far pieces
  refine ⟨hint_y, ?_⟩
  rw [hint_eq, ← integral_add_compl hB_meas hF_int]
  have hrew : ((∫ z in B, F z) + ∫ z in Bᶜ, F z) - χ x =
      ((∫ z in B, F z) - χ x) + ∫ z in Bᶜ, F z := by ring
  rw [hrew]
  calc
    |((∫ z in B, F z) - χ x) + ∫ z in Bᶜ, F z|
      ≤ |(∫ z in B, F z) - χ x| + |∫ z in Bᶜ, F z| := abs_add_le _ _
    _ ≤ (C_b * A + L * M₀) * α + A * (M₀ / TF046M.area N) * C_far_int * α :=
        by exact add_le_add hnear_err hfar_err
    _ = C_L * α := by unfold C_L; ring

end TF054
end
