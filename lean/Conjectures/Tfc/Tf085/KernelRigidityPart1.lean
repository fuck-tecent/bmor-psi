import Conjectures.Tfc.Tf042
import Conjectures.Tfc.Tf082SmoothTests.Maximizer

open MeasureTheory Set Metric Function Real Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section
namespace TF085.KR

/-! ### Section 1: Bridge between TF082.J and Dot042.criticalForm, and bilinear form -/

lemma kappa_eq_firstCoeff {κ : ℝ}
    (hκ : κ = -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
      (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2) :
    κ = TfcTf000.AlphaZero.firstCoefficient 3 := by
  rw [Dot042.offset_eq (by decide : 1 ≤ 3)]
  unfold Dot042.offset Dot042.psi
  rw [hκ]
  norm_num

lemma sigma_eq_sel : TF082.σ = Tf042Selection.Selection033.sigma 3 := by
  rw [← TF082.sphere_factor]
  unfold Tf042Selection.Selection033.sigma
  simp [Measure.real]

lemma sigma_eq_sphereCoeff :
    TF082.σ = TfcTf000.AlphaZero.sphereCoefficient 3 := by
  rw [sigma_eq_sel]
  exact (TfcTf000.AlphaZero.sphereCoefficient_eq_dimension_ballVolume (by decide : 1 ≤ 3)).symm

lemma sigma_pos : 0 < TF082.σ := by
  unfold TF082.σ
  positivity

lemma H_eq_sel (u : TF082.X → ℝ) :
    TF082.H u = Tf042Selection.Selection033.H u := by
  unfold TF082.H Tf042Selection.Selection033.H
  have hmp : MeasurePreserving (fun z : TF082.X => -z) volume volume :=
    Measure.measurePreserving_neg volume
  have hme : MeasurableEmbedding (fun z : TF082.X => -z) :=
    (MeasurableEquiv.neg TF082.X).measurableEmbedding
  rw [← hmp.lintegral_comp_emb hme]
  apply lintegral_congr
  intro z
  simp only [norm_neg, ← sub_eq_add_neg]
  have heq : (∫ x : TF082.X, |u (x - z) - u x| ^ (2 : ℕ)) =
      ∫ x : TF082.X, (u (x - z) - u x) ^ 2 := by
    apply integral_congr_ae
    filter_upwards with x
    rw [sq_abs]
  rw [heq]
  norm_num

lemma farPart_eq_fr (u : TF082.X → ℝ) :
    Tf042Selection.Selection033.farPart u = ∫ z : TF082.X, TF082.fr 1 u z := by
  unfold Tf042Selection.Selection033.farPart TF082.fr TF082.kernel TF082.corr
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with z
  simp only [norm_neg, sub_neg_eq_add]
  norm_num

lemma J_eq_criticalForm {κ : ℝ}
    (hκ : κ = -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
      (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2)
    {u : TF082.X → ℝ} (hu : MemLp u 2 volume) (hH : TF082.H u ≠ ⊤) :
    TF082.J κ u = TfcTf000.AlphaZero.criticalForm u := by
  have hH' : Tf042Selection.Selection033.H u ≠ ⊤ := by rwa [← H_eq_sel u]
  have hfn : TfcTf000.CriticalProfile.FiniteNearForm u :=
    (Tf042Selection.Selection033.H_iff (by decide : 1 ≤ 3) hu).mp hH'
  have hA : TF082.A u = TfcTf000.massL2 u := by
    unfold TF082.A TfcTf000.massL2 TfcTf000.lebesgue
    apply integral_congr_ae
    filter_upwards with x
    rw [sq_abs]
  unfold TF082.J TfcTf000.AlphaZero.criticalForm
  rw [kappa_eq_firstCoeff hκ, hA, H_eq_sel u,
    Tf042Selection.Selection033.H_toReal (by decide : 1 ≤ 3) hfn,
    ← farPart_eq_fr u, Tf042Selection.Selection033.farPart_eq (by decide : 1 ≤ 3) u,
    sigma_eq_sphereCoeff]

def J_bilin (κ : ℝ) (u h : TF082.X → ℝ) : ℝ :=
  (TF082.J κ (fun x => u x + h x) - TF082.J κ (fun x => u x - h x)) / 4

lemma near_comm (u h : TF082.X → ℝ) :
    TF086transfer.near h u = TF086transfer.near u h := by
  funext z
  unfold TF086transfer.near
  split_ifs <;> ring

lemma integral_far_comm (u h : TF082.X → ℝ) :
    (∫ z, TF086transfer.far h u z ∂TF086transfer.μ) =
      ∫ z, TF086transfer.far u h z ∂TF086transfer.μ := by
  have hswap : (∫ z, TF086transfer.far u h z.swap ∂TF086transfer.μ) =
      ∫ z, TF086transfer.far u h z ∂TF086transfer.μ := by
    unfold TF086transfer.μ
    exact Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (TF086transfer.far u h)
  rw [← hswap]
  apply integral_congr_ae
  filter_upwards with z
  unfold TF086transfer.far
  simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1, mul_comm (h z.1) (u z.2)]

lemma J_bilin_formula {κ : ℝ} {u h : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hh : TF086transfer.Espace h) :
    J_bilin κ u h = κ * (∫ x, u x * h x) -
      (∫ z, TF086transfer.near u h z ∂TF086transfer.μ) / (2 * TF082.σ) +
      (∫ z, TF086transfer.far u h z ∂TF086transfer.μ) / TF082.σ := by
  have h1 : TF086transfer.step u h 1 = fun x => u x + h x := by ext x; simp [TF086transfer.step]
  have h2 : TF086transfer.step u h (-1) = fun x => u x - h x := by
    ext x; simp [TF086transfer.step, sub_eq_add_neg]
  have hA (v : TF082.X → ℝ) : (∫ x, v x * v x) = TF082.A v := by simp [TF082.A, sq]
  have hJ1 : TF082.J κ (fun x => u x + h x) =
      TF082.J κ u + (κ * (2 * ∫ x, u x * h x) -
        ((∫ z, TF086transfer.near u h z ∂TF086transfer.μ) +
          (∫ z, TF086transfer.near h u z ∂TF086transfer.μ)) / (2 * TF082.σ) +
        ((∫ z, TF086transfer.far u h z ∂TF086transfer.μ) +
          (∫ z, TF086transfer.far h u z ∂TF086transfer.μ)) / TF082.σ) + TF082.J κ h := by
    rw [← h1, ← TF086transfer.J_eq (TF086transfer.step_space hu hh 1),
      ← TF086transfer.J_eq hu, ← TF086transfer.J_eq hh]
    simp only [TF086transfer.J, hA, (TF086transfer.expand_near hu hh 1).2,
      TF086transfer.expand_area hu hh 1, TF086transfer.expand_far hu hh 1]
    ring
  have hJ2 : TF082.J κ (fun x => u x - h x) =
      TF082.J κ u - (κ * (2 * ∫ x, u x * h x) -
        ((∫ z, TF086transfer.near u h z ∂TF086transfer.μ) +
          (∫ z, TF086transfer.near h u z ∂TF086transfer.μ)) / (2 * TF082.σ) +
        ((∫ z, TF086transfer.far u h z ∂TF086transfer.μ) +
          (∫ z, TF086transfer.far h u z ∂TF086transfer.μ)) / TF082.σ) + TF082.J κ h := by
    rw [← h2, ← TF086transfer.J_eq (TF086transfer.step_space hu hh (-1)),
      ← TF086transfer.J_eq hu, ← TF086transfer.J_eq hh]
    simp only [TF086transfer.J, hA, (TF086transfer.expand_near hu hh (-1)).2,
      TF086transfer.expand_area hu hh (-1), TF086transfer.expand_far hu hh (-1)]
    ring
  unfold J_bilin
  rw [hJ1, hJ2, near_comm u h, integral_far_comm u h]
  ring

lemma J_bilin_symm {κ : ℝ} {u h : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hh : TF086transfer.Espace h) :
    J_bilin κ u h = J_bilin κ h u := by
  rw [J_bilin_formula hu hh, J_bilin_formula hh hu, near_comm h u, integral_far_comm h u]
  congr 2
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma smooth_domain {u : TF082.X → ℝ} (hd : ∀ k : ℕ, ContDiff ℝ k u)
    (hc : HasCompactSupport u) :
    Dot042.Domain (7 / 4) u := by
  have hcont : Continuous u := (hd 0).continuous
  have h2 : MemLp u 2 volume := hcont.memLp_of_hasCompactSupport hc
  have hm : MemLp u (ENNReal.ofReal (7 / 4)) volume := hcont.memLp_of_hasCompactSupport hc
  have hH : TF082.H u ≠ ⊤ := Smooth082.finite_H (hd 1) hc
  have hH' : Tf042Selection.Selection033.H u ≠ ⊤ := by rwa [← H_eq_sel u]
  exact ⟨hm, h2, (Tf042Selection.Selection033.H_iff (by decide : 1 ≤ 3) h2).mp hH'⟩

lemma shell_espace {ρ : ℝ} (hρ : 0 < ρ) :
    TF086transfer.Espace (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) := by
  have hdom := Dot042.shell_space (N := 3) (by decide : 1 ≤ 3) hρ
    (by norm_num : (7 : ℝ) / 4 ≤ 7 / 4) (by norm_num : 3 * (3 : ℝ) / 4 ≤ 3)
  have h2 : MemLp (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) 2 volume := hdom.l2
  have hH : TF082.H (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) ≠ ⊤ := by
    rw [H_eq_sel]
    exact (Tf042Selection.Selection033.H_iff (by decide : 1 ≤ 3) h2).mpr hdom.near
  have hnear : Integrable (TF086transfer.near (Dot042.shell ρ (3 : ℝ)) (Dot042.shell ρ (3 : ℝ)))
      TF086transfer.μ := (TF086transfer.H_iff h2).mpr hH
  have h52 : MemLp (Dot042.shell ρ (5 / 2 : ℝ) : TF082.X → ℝ) 2 volume := by
    simpa using Dot042.shell_mem (N := 3) hρ (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (3 : ℝ) < (5 / 2 : ℝ) * 2)
  have hw_meas : Measurable (fun x : TF082.X =>
      (Dot042.shell ρ (3 : ℝ) x) ^ 2 * (1 + Real.log (2 + ‖x‖))) := by
    have hs := Dot042.shell_meas 3 ρ 3
    fun_prop
  let C : ℝ := 2 + ρ
  have hwt : Integrable (fun x : TF082.X =>
      (Dot042.shell ρ (3 : ℝ) x) ^ 2 * (1 + Real.log (2 + ‖x‖))) volume := by
    refine (h52.integrable_sq.const_mul C).mono' hw_meas.aestronglyMeasurable ?_
    filter_upwards with x
    have hq : 1 ≤ 1 + ‖x‖ ^ 2 / ρ ^ 2 := le_add_of_nonneg_right (by positivity)
    have hqpos : 0 < 1 + ‖x‖ ^ 2 / ρ ^ 2 := zero_lt_one.trans_le hq
    have hnn : 0 ≤ 1 + Real.log (2 + ‖x‖) := by
      exact add_nonneg zero_le_one (Real.log_nonneg (by linarith [norm_nonneg x]))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    have hlog : 1 + Real.log (2 + ‖x‖) ≤ 2 + ‖x‖ := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + ‖x‖ by positivity)
      linarith
    have hroot : 2 + ‖x‖ ≤ C * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ ((1 : ℝ) / 2) := by
      have h1 : 1 ≤ (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hq (by norm_num)
      have h2' : ‖x‖ / ρ ≤ (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : (‖x‖ / ρ) ^ 2 ≤ 1 + ‖x‖ ^ 2 / ρ ^ 2 := by
          rw [div_pow]
          linarith
        exact (Real.sqrt_sq (by positivity : 0 ≤ ‖x‖ / ρ)).symm.le.trans (Real.sqrt_le_sqrt hsq)
      have h3 : ‖x‖ ≤ ρ * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ ((1 : ℝ) / 2) := by
        rwa [div_le_iff₀ hρ, mul_comm] at h2'
      unfold C
      nlinarith
    have hpow : (Dot042.shell ρ (3 : ℝ) x) ^ 2 * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ ((1 : ℝ) / 2) =
        (Dot042.shell ρ (5 / 2 : ℝ) x) ^ 2 := by
      let b : ℝ := 1 + ‖x‖ ^ 2 / ρ ^ 2
      have hb : 0 < b := hqpos
      change (b ^ (-(3 : ℝ) / 2)) ^ (2 : ℕ) * b ^ ((1 : ℝ) / 2) =
        (b ^ (-(5 / 2 : ℝ) / 2)) ^ (2 : ℕ)
      rw [← Real.rpow_natCast (b ^ (-(3 : ℝ) / 2)) 2, ← Real.rpow_mul hb.le,
        ← Real.rpow_natCast (b ^ (-(5 / 2 : ℝ) / 2)) 2, ← Real.rpow_mul hb.le,
        ← Real.rpow_add hb]
      congr 1
      norm_num
    calc
      (Dot042.shell ρ (3 : ℝ) x) ^ 2 * (1 + Real.log (2 + ‖x‖))
          ≤ (Dot042.shell ρ (3 : ℝ) x) ^ 2 * (C * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hlog.trans hroot) (sq_nonneg _)
      _ = C * (Dot042.shell ρ (5 / 2 : ℝ) x) ^ 2 := by rw [← hpow]; ring
  exact ⟨h2, hnear, hwt⟩

lemma J_bilin_eq_mixed {κ : ℝ}
    (hκ : κ = -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
      (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2)
    {u h : TF082.X → ℝ} (huE : TF086transfer.Espace u) (hhE : TF086transfer.Espace h)
    (huD : Dot042.Domain (7 / 4) u) (hhD : Dot042.Domain (7 / 4) h) :
    J_bilin κ u h = Dot042.mixed u h := by
  have h1 := TF086transfer.step_space huE hhE 1
  have h2 := TF086transfer.step_space huE hhE (-1)
  have hs1 : TF086transfer.step u h 1 = u + h := by ext x; simp [TF086transfer.step]
  have hs2 : TF086transfer.step u h (-1) = u - h := by
    ext x; simp [TF086transfer.step, sub_eq_add_neg]
  rw [hs1] at h1
  rw [hs2] at h2
  have hJ1 : TF082.J κ (fun x => u x + h x) = TfcTf000.AlphaZero.criticalForm (u + h) :=
    J_eq_criticalForm hκ h1.1 ((TF086transfer.H_iff h1.1).mp h1.2.1)
  have hJ2 : TF082.J κ (fun x => u x - h x) = TfcTf000.AlphaZero.criticalForm (u - h) :=
    J_eq_criticalForm hκ h2.1 ((TF086transfer.H_iff h2.1).mp h2.2.1)
  have hpar := Dot042.energy_parallelogram (by decide : 1 ≤ 3)
    (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (7 : ℝ) / 4 < 2) huD hhD
  unfold J_bilin Dot042.mixed
  rw [hJ1, hJ2]
  linarith

/-! ### Section 2: Second-order difference bound and L_op on smooth compact tests -/

lemma second_diff_bound {h : TF082.X → ℝ} (hh : ContDiff ℝ 2 h)
    {x z : TF082.X} {M : ℝ}
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ h) (x + t • z)‖ ≤ M) :
    |h (x + z) + h (x - z) - 2 * h x| ≤ 2 * M * ‖z‖ ^ 2 := by
  let g : ℝ → ℝ := fun t => h (x + t • z)
  let g' : ℝ → ℝ := fun t => (fderiv ℝ h (x + t • z)) z
  let g'' : ℝ → ℝ := fun t => ((fderiv ℝ (fderiv ℝ h) (x + t • z)) z) z
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • z) z t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • z) ((1 : ℝ) • z) t :=
      (hasDerivAt_id' t).smul_const z
    rw [one_smul] at h1
    exact h1.const_add x
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hd : HasFDerivAt h (fderiv ℝ h (x + t • z)) (x + t • z) :=
      ((hh.differentiable (by decide)).differentiableAt).hasFDerivAt
    exact hd.comp_hasDerivAt t (hline t)
  have hdh_diff : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  have hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t => by
    have hd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (x + t • z)) (x + t • z) :=
      (hdh_diff.differentiableAt).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ h (x + s • z))
        ((fderiv ℝ (fderiv ℝ h) (x + t • z)) z) t := hd.comp_hasDerivAt t (hline t)
    exact ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasDerivAt t hcomp)
  let φ : ℝ → ℝ := fun t => g t + g (-t)
  have hφ : ∀ t : ℝ, HasDerivAt φ (g' t - g' (-t)) t := fun t => by
    have hneg : HasDerivAt (fun s : ℝ => g (-s)) (g' (-t) * (-1)) t :=
      (hg (-t)).comp t (hasDerivAt_id' t).neg
    convert (hg t).add hneg using 1
    ring
  have hφc : ContinuousOn φ (Icc 0 1) := fun t _ => (hφ t).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope φ (fun t => g' t - g' (-t))
    zero_lt_one hφc (fun t _ => hφ t)
  have hc₁_pos : 0 < c₁ := hc₁.1
  have hc₁_lt : c₁ < 1 := hc₁.2
  have hg'c : ContinuousOn g' (Icc (-c₁) c₁) := fun t _ => (hg' t).continuousAt.continuousWithinAt
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_hasDerivAt_eq_slope g' g'' (by linarith : -c₁ < c₁)
    hg'c (fun t _ => hg' t)
  have hφ1 : φ 1 - φ 0 = h (x + z) + h (x - z) - 2 * h x := by
    simp only [φ, g, one_smul, neg_smul, zero_smul, add_zero, ← sub_eq_add_neg, sub_zero]
    ring
  have hval : h (x + z) + h (x - z) - 2 * h x = 2 * c₁ * g'' c₂ := by
    rw [sub_zero, div_one] at hmv₁
    rw [sub_neg_eq_add, ← two_mul] at hmv₂
    have h2 : g' c₁ - g' (-c₁) = 2 * c₁ * g'' c₂ := by
      have hne : 2 * c₁ ≠ 0 := by positivity
      exact (eq_div_iff hne).mp hmv₂ |>.symm.trans (by ring)
    rw [← hφ1, ← hmv₁, h2]
  have hc₂_mem : c₂ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc₂.1, hc₁_lt], by linarith [hc₂.2, hc₁_lt]⟩
  have hnorm_g'' : |g'' c₂| ≤ M * ‖z‖ ^ 2 := by
    change ‖((fderiv ℝ (fderiv ℝ h) (x + c₂ • z)) z) z‖ ≤ M * ‖z‖ ^ 2
    calc
      ‖((fderiv ℝ (fderiv ℝ h) (x + c₂ • z)) z) z‖
          ≤ ‖(fderiv ℝ (fderiv ℝ h) (x + c₂ • z)) z‖ * ‖z‖ :=
        ContinuousLinearMap.le_opNorm _ z
      _ ≤ (‖fderiv ℝ (fderiv ℝ h) (x + c₂ • z)‖ * ‖z‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ z) (norm_nonneg z)
      _ ≤ (M * ‖z‖) * ‖z‖ := by gcongr; exact hb c₂ hc₂_mem
      _ = M * ‖z‖ ^ 2 := by ring
  rw [hval, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc₁_pos]
  calc
    2 * c₁ * |g'' c₂| ≤ 2 * 1 * (M * ‖z‖ ^ 2) := by gcongr
    _ = 2 * M * ‖z‖ ^ 2 := by ring

def L_near (h : TF082.X → ℝ) (x : TF082.X) : ℝ :=
  ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)

def L_far (h : TF082.X → ℝ) (x : TF082.X) : ℝ :=
  ∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, ‖z‖ ^ (-3 : ℝ) * h (x + z)

def L_op (κ : ℝ) (h : TF082.X → ℝ) (x : TF082.X) : ℝ :=
  κ * h x + (1 / (2 * TF082.σ)) * L_near h x + (1 / TF082.σ) * L_far h x

lemma L_near_aestronglyMeasurable {h : TF082.X → ℝ} (hm : Measurable h) :
    AEStronglyMeasurable (L_near h) volume := by
  unfold L_near
  have h1 : Measurable (fun p : TF082.X × TF082.X => ‖p.2‖ ^ (-3 : ℝ)) := by fun_prop
  have h2 : Measurable (fun p : TF082.X × TF082.X => h (p.1 + p.2)) :=
    hm.comp (measurable_fst.add measurable_snd)
  have h3 : Measurable (fun p : TF082.X × TF082.X => h (p.1 - p.2)) :=
    hm.comp (measurable_fst.sub measurable_snd)
  have h4 : Measurable (fun p : TF082.X × TF082.X => 2 * h p.1) :=
    measurable_const.mul (hm.comp measurable_fst)
  exact (h1.mul ((h2.add h3).sub h4)).aestronglyMeasurable.integral_prod_right'

lemma L_far_aestronglyMeasurable {h : TF082.X → ℝ} (hm : Measurable h) :
    AEStronglyMeasurable (L_far h) volume := by
  unfold L_far
  have h1 : Measurable (fun p : TF082.X × TF082.X => ‖p.2‖ ^ (-3 : ℝ)) := by fun_prop
  have h2 : Measurable (fun p : TF082.X × TF082.X => h (p.1 + p.2)) :=
    hm.comp (measurable_fst.add measurable_snd)
  exact (h1.mul h2).aestronglyMeasurable.integral_prod_right'

lemma L_op_aestronglyMeasurable {κ : ℝ} {h : TF082.X → ℝ} (hm : Measurable h) :
    AEStronglyMeasurable (L_op κ h) volume := by
  unfold L_op
  exact (((measurable_const.mul hm).aestronglyMeasurable).add
    ((L_near_aestronglyMeasurable hm).const_mul _)).add
    ((L_far_aestronglyMeasurable hm).const_mul _)

lemma inv_norm_ball_integrable :
    IntegrableOn (fun z : TF082.X => ‖z‖⁻¹) (Metric.ball 0 1) volume :=
  (integrable_indicator_iff measurableSet_ball).mp Smooth082.inv_ball_integrable

lemma second_diff_bound_of_fderiv_lip {h : TF082.X → ℝ} (hh : ContDiff ℝ 1 h)
    {K : NNReal} (hlip : LipschitzWith K (fderiv ℝ h))
    (x z : TF082.X) :
    |h (x + z) + h (x - z) - 2 * h x| ≤ 2 * (K : ℝ) * ‖z‖ ^ 2 := by
  let g : ℝ → ℝ := fun t => h (x + t • z)
  let g' : ℝ → ℝ := fun t => (fderiv ℝ h (x + t • z)) z
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • z) z t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • z) ((1 : ℝ) • z) t :=
      (hasDerivAt_id' t).smul_const z
    rw [one_smul] at h1
    exact h1.const_add x
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hd : HasFDerivAt h (fderiv ℝ h (x + t • z)) (x + t • z) :=
      ((hh.differentiable (by decide)).differentiableAt).hasFDerivAt
    exact hd.comp_hasDerivAt t (hline t)
  let φ : ℝ → ℝ := fun t => g t + g (-t)
  have hφ : ∀ t : ℝ, HasDerivAt φ (g' t - g' (-t)) t := fun t => by
    have hneg : HasDerivAt (fun s : ℝ => g (-s)) (g' (-t) * (-1)) t :=
      (hg (-t)).comp t (hasDerivAt_id' t).neg
    convert (hg t).add hneg using 1
    ring
  have hφc : ContinuousOn φ (Icc 0 1) := fun t _ => (hφ t).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope φ (fun t => g' t - g' (-t))
    zero_lt_one hφc (fun t _ => hφ t)
  have hφ1 : φ 1 - φ 0 = h (x + z) + h (x - z) - 2 * h x := by
    simp only [φ, g, one_smul, neg_smul, zero_smul, add_zero, ← sub_eq_add_neg, sub_zero]
    ring
  rw [sub_zero, div_one] at hmv₁
  have hval : h (x + z) + h (x - z) - 2 * h x = (fderiv ℝ h (x + c₁ • z) - fderiv ℝ h (x + (-c₁) • z)) z := by
    rw [← hφ1, ← hmv₁]
    simp [g']
  rw [hval]
  have hdist : ‖(x + c₁ • z) - (x + (-c₁) • z)‖ = 2 * c₁ * ‖z‖ := by
    have hsub : (x + c₁ • z) - (x + (-c₁) • z) = (2 * c₁) • z := by
      rw [two_mul, add_smul, neg_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [hc₁.1])]
  calc
    |(fderiv ℝ h (x + c₁ • z) - fderiv ℝ h (x + (-c₁) • z)) z|
        ≤ ‖fderiv ℝ h (x + c₁ • z) - fderiv ℝ h (x + (-c₁) • z)‖ * ‖z‖ :=
      ContinuousLinearMap.le_opNorm _ z
    _ ≤ ((K : ℝ) * ‖(x + c₁ • z) - (x + (-c₁) • z)‖) * ‖z‖ := by
      have hl := hlip.dist_le_mul (x + c₁ • z) (x + (-c₁) • z)
      rw [dist_eq_norm, dist_eq_norm] at hl
      exact mul_le_mul_of_nonneg_right hl (norm_nonneg z)
    _ = 2 * c₁ * ((K : ℝ) * ‖z‖ ^ 2) := by rw [hdist]; ring
    _ ≤ 2 * 1 * ((K : ℝ) * ‖z‖ ^ 2) := by
      have hc1 : c₁ ≤ 1 := hc₁.2.le
      have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
      gcongr
    _ = 2 * (K : ℝ) * ‖z‖ ^ 2 := by ring

lemma fderiv_lip_of_compact {h : TF082.X → ℝ}
    (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    ∃ K : NNReal, LipschitzWith K (fderiv ℝ h) := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) le_rfl
  exact ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) hd1 one_ne_zero

lemma closedBall_indicator_memLp (R c : ℝ) :
    MemLp ((Metric.closedBall (0 : TF082.X) R).indicator (fun _ => c)) 2 volume := by
  have hm : AEStronglyMeasurable
      ((Metric.closedBall (0 : TF082.X) R).indicator (fun _ => c)) volume :=
    aestronglyMeasurable_const.indicator measurableSet_closedBall
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun x : TF082.X =>
      ((Metric.closedBall (0 : TF082.X) R).indicator (fun _ => c) x) ^ 2) =
      (Metric.closedBall (0 : TF082.X) R).indicator (fun _ => c ^ 2) := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : TF082.X) R <;> simp [hx]
  rw [hsq]
  exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
    measurableSet_closedBall

lemma c2_compact_espace {h : TF082.X → ℝ}
    (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    TF086transfer.Espace h := by
  have h2 : MemLp h 2 volume := hh.continuous.memLp_of_hasCompactSupport hc
  have hH : TF082.H h ≠ ⊤ := Smooth082.finite_H (hh.of_le (by decide)) hc
  have hw : Continuous (fun x : TF082.X => h x ^ 2 * (1 + Real.log (2 + ‖x‖))) :=
    (hh.continuous.pow 2).mul (continuous_const.add
      ((continuous_const.add continuous_norm).log
        (fun x => (show (0 : ℝ) < 2 + ‖x‖ by positivity).ne')))
  have hcs : HasCompactSupport (fun x : TF082.X => h x ^ 2 * (1 + Real.log (2 + ‖x‖))) :=
    (hc.comp_left (g := fun a : ℝ => a ^ 2) (by norm_num)).mul_right
  exact ⟨h2, (TF086transfer.H_iff h2).mpr hH, hw.integrable_of_hasCompactSupport hcs⟩

lemma L_near_memLp_compact {h : TF082.X → ℝ}
    (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    MemLp (L_near h) 2 volume := by
  obtain ⟨K, hlip⟩ := fderiv_lip_of_compact hh hc
  let M : ℝ := (K : ℝ)
  have hM : 0 ≤ M := K.coe_nonneg
  have hhh1 : ContDiff ℝ 1 h := hh.of_le (by decide)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : TF082.X)
  have hR' : ∀ x : TF082.X, max R 0 < ‖x‖ → h x = 0 := fun x hx => by
    by_contra hne
    exact hx.not_ge ((mem_closedBall_zero_iff.mp (hR (subset_tsupport h hne))).trans (le_max_left _ _))
  let R0 : ℝ := max R 0 + 1
  let I0 : ℝ := ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹
  let B : TF082.X → ℝ := (Metric.closedBall (0 : TF082.X) R0).indicator (fun _ => 2 * M * I0)
  have hB : MemLp B 2 volume := closedBall_indicator_memLp R0 (2 * M * I0)
  refine hB.mono' (L_near_aestronglyMeasurable hh.continuous.measurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ Metric.closedBall (0 : TF082.X) R0
  · rw [show B x = 2 * M * I0 from indicator_of_mem hx _]
    unfold L_near
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : IntegrableOn (fun z : TF082.X => (2 * M) * ‖z‖⁻¹) (Metric.ball 0 1) volume :=
      inv_norm_ball_integrable.const_mul (2 * M)
    have hdom : ∀ z ∈ Metric.ball (0 : TF082.X) 1,
        ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖ ≤ (2 * M) * ‖z‖⁻¹ := by
      intro z _
      rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _), Real.norm_eq_abs]
      have hsd : |h (x + z) + h (x - z) - 2 * h x| ≤ 2 * M * ‖z‖ ^ 2 :=
            second_diff_bound_of_fderiv_lip hhh1 hlip x z
      rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
      · simp [← hz0]
      · refine (mul_le_mul_of_nonneg_left hsd (rpow_nonneg (norm_nonneg z) _)).trans_eq ?_
        rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
    have hmeas : AEStronglyMeasurable
        (fun z : TF082.X => ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖)
        (volume.restrict (Metric.ball 0 1)) := by
      have hc' : Continuous (fun z : TF082.X => h (x + z) + h (x - z) - 2 * h x) := by
        have hch := hh.continuous
        exact ((hch.comp (continuous_const.add continuous_id)).add
          (hch.comp (continuous_const.sub continuous_id))).sub continuous_const
      exact ((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
        hc'.aestronglyMeasurable).norm
    have hint_lhs : IntegrableOn
        (fun z : TF082.X => ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖)
        (Metric.ball 0 1) volume :=
      hint.mono' hmeas ((ae_restrict_iff' measurableSet_ball).mpr (.of_forall fun z hz => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hdom z hz))
    calc
      (∫ z in Metric.ball (0 : TF082.X) 1,
          ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖)
          ≤ ∫ z in Metric.ball (0 : TF082.X) 1, (2 * M) * ‖z‖⁻¹ :=
        setIntegral_mono_on hint_lhs hint measurableSet_ball hdom
      _ = 2 * M * I0 := by rw [integral_const_mul]
  · rw [show B x = 0 from indicator_of_notMem hx _]
    have hx' : R0 < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hx)
    have hzero : L_near h x = 0 := by
      unfold L_near
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1 : max R 0 < ‖x + z‖ := by
        have := norm_sub_le (x + z) z
        rw [add_sub_cancel_right] at this
        linarith
      have h2 : max R 0 < ‖x - z‖ := by
        have := norm_add_le (x - z) z
        rw [sub_add_cancel] at this
        linarith
      rw [hR' (x + z) h1, hR' (x - z) h2, hR' x (by linarith), add_zero, mul_zero, sub_self,
        mul_zero]
    rw [hzero, norm_zero]

lemma L_far_memLp_compact {h : TF082.X → ℝ}
    (hh : Continuous h) (hc : HasCompactSupport h) :
    MemLp (L_far h) 2 volume := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : TF082.X)
  let R0 : ℝ := max R 0
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hsupp : ∀ x : TF082.X, R0 < ‖x‖ → h x = 0 := fun x hx => by
    by_contra hne
    exact hx.not_ge ((mem_closedBall_zero_iff.mp (hR (subset_tsupport h hne))).trans (le_max_left _ _))
  have hint_h : Integrable h volume := hh.integrable_of_hasCompactSupport hc
  let L1 : ℝ := ∫ y : TF082.X, |h y|
  have hL1 : 0 ≤ L1 := integral_nonneg (fun _ => abs_nonneg _)
  let A : ℝ := 2 * R0 + 1
  have hA : 1 ≤ A := by unfold A; linarith
  let C : ℝ := L1 * max ((1 + A ^ 2) ^ ((3 : ℝ) / 2)) (8 * (2 : ℝ) ^ ((3 : ℝ) / 2))
  have hsh : MemLp (Dot042.shell (1 : ℝ) (3 : ℝ) : TF082.X → ℝ) 2 volume :=
    Dot042.shell_two (by decide : 1 ≤ 3) zero_lt_one
  refine (hsh.const_mul C).mono' (L_far_aestronglyMeasurable hh.measurable) ?_
  filter_upwards with x
  have hfar_le : ‖L_far h x‖ ≤ (if ‖x‖ ≤ A then L1 else 8 * L1 * ‖x‖ ^ (-3 : ℝ)) := by
    unfold L_far
    refine (norm_integral_le_integral_norm _).trans ?_
    split_ifs with hxA
    · have hdom : ∀ z ∈ (Metric.ball (0 : TF082.X) 1)ᶜ,
          ‖‖z‖ ^ (-3 : ℝ) * h (x + z)‖ ≤ |h (x + z)| := by
        intro z hz
        have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
        rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _), Real.norm_eq_abs]
        have hk : ‖z‖ ^ (-3 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hz1)
        exact mul_le_of_le_one_left (abs_nonneg _) hk
      have hint_rhs : Integrable (fun z : TF082.X => |h (x + z)|) volume :=
        hint_h.abs.comp_add_left x
      have hint_lhs : IntegrableOn (fun z : TF082.X => ‖‖z‖ ^ (-3 : ℝ) * h (x + z)‖)
          (Metric.ball (0 : TF082.X) 1)ᶜ volume :=
        hint_rhs.integrableOn.mono'
          (((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
            (hh.comp (continuous_const.add continuous_id)).aestronglyMeasurable).norm)
          ((ae_restrict_iff' measurableSet_ball.compl).mpr (.of_forall fun z hz => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hdom z hz))
      calc
        (∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, ‖‖z‖ ^ (-3 : ℝ) * h (x + z)‖)
            ≤ ∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, |h (x + z)| :=
          setIntegral_mono_on hint_lhs hint_rhs.integrableOn measurableSet_ball.compl hdom
        _ ≤ ∫ z : TF082.X, |h (x + z)| :=
          setIntegral_le_integral hint_rhs (.of_forall fun _ => abs_nonneg _)
        _ = L1 := integral_add_left_eq_self (fun y => |h y|) x
    · have hxgt : A < ‖x‖ := not_le.mp hxA
      have hxpos : 0 < ‖x‖ := by linarith
      have hdom : ∀ z ∈ (Metric.ball (0 : TF082.X) 1)ᶜ,
          ‖‖z‖ ^ (-3 : ℝ) * h (x + z)‖ ≤ (8 * ‖x‖ ^ (-3 : ℝ)) * |h (x + z)| := by
        intro z _
        rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _), Real.norm_eq_abs]
        by_cases hxz : h (x + z) = 0
        · simp [hxz]
        · have hle : ‖x + z‖ ≤ R0 := not_lt.mp (fun hgt => hxz (hsupp (x + z) hgt))
          have hz_ge : ‖x‖ / 2 ≤ ‖z‖ := by
            have := norm_sub_le (x + z) z
            rw [add_sub_cancel_right] at this
            unfold A at hxgt
            linarith
          have hk : ‖z‖ ^ (-3 : ℝ) ≤ 8 * ‖x‖ ^ (-3 : ℝ) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (show 0 < ‖x‖ / 2 by positivity) hz_ge
              (by norm_num : (-3 : ℝ) ≤ 0)
            refine h1.trans_eq ?_
            rw [Real.div_rpow hxpos.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
            ring
          exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      have hint_rhs : Integrable (fun z : TF082.X => (8 * ‖x‖ ^ (-3 : ℝ)) * |h (x + z)|) volume :=
        (hint_h.abs.comp_add_left x).const_mul _
      have hint_lhs : IntegrableOn (fun z : TF082.X => ‖‖z‖ ^ (-3 : ℝ) * h (x + z)‖)
          (Metric.ball (0 : TF082.X) 1)ᶜ volume :=
        hint_rhs.integrableOn.mono'
          (((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
            (hh.comp (continuous_const.add continuous_id)).aestronglyMeasurable).norm)
          ((ae_restrict_iff' measurableSet_ball.compl).mpr (.of_forall fun z hz => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hdom z hz))
      calc
        (∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, ‖‖z‖ ^ (-3 : ℝ) * h (x + z)‖)
            ≤ ∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, (8 * ‖x‖ ^ (-3 : ℝ)) * |h (x + z)| :=
          setIntegral_mono_on hint_lhs hint_rhs.integrableOn measurableSet_ball.compl hdom
        _ ≤ ∫ z : TF082.X, (8 * ‖x‖ ^ (-3 : ℝ)) * |h (x + z)| :=
          setIntegral_le_integral hint_rhs (.of_forall fun _ => by positivity)
        _ = 8 * L1 * ‖x‖ ^ (-3 : ℝ) := by
          rw [integral_const_mul, integral_add_left_eq_self (fun y => |h y|) x]
          ring
  refine hfar_le.trans ?_
  have hsh_eq : Dot042.shell (1 : ℝ) (3 : ℝ) x = (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
    simp [Dot042.shell]
  rw [hsh_eq]
  split_ifs with hxA
  · have hq : 1 + ‖x‖ ^ 2 ≤ 1 + A ^ 2 := by gcongr
    have hpow : ((1 + A ^ 2) ^ ((3 : ℝ) / 2))⁻¹ ≤ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hq (by norm_num))
    have h1 : 1 ≤ (1 + A ^ 2) ^ ((3 : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
      have hp : 0 < (1 + A ^ 2) ^ ((3 : ℝ) / 2) := by positivity
      calc
        (1 : ℝ) = (1 + A ^ 2) ^ ((3 : ℝ) / 2) * ((1 + A ^ 2) ^ ((3 : ℝ) / 2))⁻¹ :=
          (mul_inv_cancel₀ hp.ne').symm
        _ ≤ (1 + A ^ 2) ^ ((3 : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow hp.le
    calc
      L1 = L1 * 1 := (mul_one L1).symm
      _ ≤ L1 * ((1 + A ^ 2) ^ ((3 : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h1 hL1
      _ ≤ C * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
        unfold C
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hL1) (by positivity)
  · have hxgt : 1 ≤ ‖x‖ := hA.trans (not_le.mp hxA).le
    have hxpos : 0 < ‖x‖ := by linarith
    have hq : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
    have hpow : (2 * ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num)
    have h2 : ‖x‖ ^ (-3 : ℝ) = (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 * ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul,
        ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
      congr 1
      norm_num
    calc
      8 * L1 * ‖x‖ ^ (-3 : ℝ)
          = L1 * (8 * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (2 * ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [h2]; ring
      _ ≤ L1 * (8 * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ C * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
        unfold C
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hL1) (by positivity)

lemma L_op_memLp_compact {κ : ℝ} {h : TF082.X → ℝ}
    (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    MemLp (L_op κ h) 2 volume := by
  unfold L_op
  have h1 : MemLp h 2 volume := hh.continuous.memLp_of_hasCompactSupport hc
  exact ((h1.const_mul κ).add ((L_near_memLp_compact hh hc).const_mul _)).add
    ((L_far_memLp_compact hh.continuous hc).const_mul _)

lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
  simp only [comp_apply, Nat.cast_add, Nat.cast_one]
  ring_nf

lemma near_annulus_swap {u h : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h)
    {ε : ℝ} (hε : 0 < ε) :
    -(∫ p, (if ε ≤ ‖p.2‖ ∧ ‖p.2‖ < 1 then TF086transfer.near u h (p.1, p.1 + p.2) else 0)
        ∂TF086transfer.μ) =
      ∫ x, (∫ z in {z : TF082.X | ε ≤ ‖z‖ ∧ ‖z‖ < 1},
        ‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)) * u x := by
  have hhE := c2_compact_espace hh hc
  have hnear_int : Integrable (TF086transfer.near u h) TF086transfer.μ :=
    TF086transfer.near_int hu.1.aestronglyMeasurable hhE.1.aestronglyMeasurable hu.2.1 hhE.2.1
  have hshear : Integrable (fun p : TF082.X × TF082.X => TF086transfer.near u h (p.1, p.1 + p.2))
      TF086transfer.μ :=
    TF086transfer.mp.integrable_comp_of_integrable hnear_int
  let A : Set TF082.X := {z : TF082.X | ε ≤ ‖z‖ ∧ ‖z‖ < 1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hA_fin : volume A < ⊤ :=
    (measure_mono (fun z (hz : z ∈ A) => mem_ball_zero_iff.mpr hz.2)).trans_lt measure_ball_lt_top
  let F : TF082.X × TF082.X → ℝ := fun p =>
    if p.2 ∈ A then TF086transfer.near u h (p.1, p.1 + p.2) else 0
  have hF_meas : AEStronglyMeasurable F TF086transfer.μ := by
    have heq : F = (Prod.snd ⁻¹' A).indicator
        (fun p : TF082.X × TF082.X => TF086transfer.near u h (p.1, p.1 + p.2)) := by
      funext p; simp [F, indicator]
    rw [heq]
    exact hshear.aestronglyMeasurable.indicator (measurable_snd hA_meas)
  have hF_int : Integrable F TF086transfer.μ := by
    refine hshear.norm.mono' hF_meas ?_
    filter_upwards with p
    unfold F
    split_ifs <;> simp
  change -(∫ p, F p ∂TF086transfer.μ) = _
  rw [integral_prod_symm _ hF_int, ← integral_neg]
  let K : TF082.X × TF082.X → ℝ := fun p =>
    A.indicator (fun z => ‖z‖ ^ (-3 : ℝ)) p.2 *
      (u p.1 * (h (p.1 + p.2) + h (p.1 - p.2) - 2 * h p.1))
  have hfiber : ∀ z : TF082.X, -(∫ x, F (x, z)) = ∫ x, K (x, z) := by
    intro z
    by_cases hz : z ∈ A
    · have hzpos : 0 < ‖z‖ := hε.trans_le hz.1
      have hlt : ‖z‖ < 1 := hz.2
      have hpow : (‖z‖ ^ 3)⁻¹ = ‖z‖ ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hrew : (fun x => F (x, z)) =
          fun x => ‖z‖ ^ (-3 : ℝ) * ((u (x + z) - u x) * (h (x + z) - h x)) := by
        funext x
        simp only [F, hz, ite_true, TF086transfer.near, show x - (x + z) = -z by abel,
          norm_neg, hlt, div_eq_mul_inv, hpow]
        ring
      have hrewK : (fun x => K (x, z)) =
          fun x => ‖z‖ ^ (-3 : ℝ) * (u x * (h (x + z) + h (x - z) - 2 * h x)) := by
        funext x
        simp only [K, indicator_of_mem hz]
      rw [hrew, hrewK, integral_const_mul, integral_const_mul, ← mul_neg]
      congr 1
      have hu' : MemLp (fun x => u (x + z)) 2 volume :=
        hu.1.comp_measurePreserving (measurePreserving_add_right volume z)
      have hh' : MemLp (fun x => h (x + z)) 2 volume :=
        hhE.1.comp_measurePreserving (measurePreserving_add_right volume z)
      have hh'' : MemLp (fun x => h (x - z)) 2 volume :=
        hhE.1.comp_measurePreserving (measurePreserving_sub_right volume z)
      have i1 : Integrable (fun x => u (x + z) * h (x + z)) volume := hu'.integrable_mul hh'
      have i2 : Integrable (fun x => u (x + z) * h x) volume := hu'.integrable_mul hhE.1
      have i3 : Integrable (fun x => u x * h (x + z)) volume := hu.1.integrable_mul hh'
      have i4 : Integrable (fun x => u x * h x) volume := hu.1.integrable_mul hhE.1
      have i5 : Integrable (fun x => u x * h (x - z)) volume := hu.1.integrable_mul hh''
      have i12 : Integrable (fun x => u (x + z) * h (x + z) - u (x + z) * h x) volume := i1.sub i2
      have i123 : Integrable (fun x => (u (x + z) * h (x + z) - u (x + z) * h x) - u x * h (x + z))
          volume := i12.sub i3
      have he1 : (∫ x, (u (x + z) - u x) * (h (x + z) - h x)) =
          (∫ x, u (x + z) * h (x + z)) - (∫ x, u (x + z) * h x) -
            (∫ x, u x * h (x + z)) + (∫ x, u x * h x) := by
        have hex : (fun x => (u (x + z) - u x) * (h (x + z) - h x)) =
            fun x => ((u (x + z) * h (x + z) - u (x + z) * h x) - u x * h (x + z)) +
              u x * h x := by funext x; ring
        rw [hex, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2]
      have ht1 : (∫ x, u (x + z) * h (x + z)) = ∫ x, u x * h x :=
        integral_add_right_eq_self (fun x => u x * h x) z
      have ht2 : (∫ x, u (x + z) * h x) = ∫ x, u x * h (x - z) := by
        have hsub := integral_add_right_eq_self (μ := volume) (fun x => u x * h (x - z)) z
        simpa only [add_sub_cancel_right] using hsub
      have i35 : Integrable (fun x => u x * h (x + z) + u x * h (x - z)) volume := i3.add i5
      have he2 : (∫ x, u x * (h (x + z) + h (x - z) - 2 * h x)) =
          (∫ x, u x * h (x + z)) + (∫ x, u x * h (x - z)) - 2 * (∫ x, u x * h x) := by
        have hex : (fun x => u x * (h (x + z) + h (x - z) - 2 * h x)) =
            fun x => (u x * h (x + z) + u x * h (x - z)) - 2 * (u x * h x) := by
          funext x; ring
        rw [hex, integral_sub i35 (i4.const_mul 2), integral_add i3 i5, integral_const_mul]
      rw [he1, ht1, ht2, he2]
      ring
    · simp [F, K, hz]
  simp_rw [hfiber]
  have hK_int : Integrable K TF086transfer.μ := by
    have hA_ind : Integrable (A.indicator (fun _ : TF082.X => (1 : ℝ))) volume :=
      (integrableOn_const hA_fin.ne).integrable_indicator hA_meas
    have hdom1 : Integrable (fun p : TF082.X × TF082.X =>
        A.indicator (fun _ => (1 : ℝ)) p.2 * (u p.1) ^ 2) TF086transfer.μ := by
      simpa [mul_comm] using hu.1.integrable_sq.mul_prod hA_ind
    have hdom2 : Integrable (fun p : TF082.X × TF082.X =>
        A.indicator (fun _ => (1 : ℝ)) p.2 * (h p.1) ^ 2) TF086transfer.μ := by
      simpa [mul_comm] using hhE.1.integrable_sq.mul_prod hA_ind
    have hdom3 : Integrable (fun p : TF082.X × TF082.X =>
        A.indicator (fun _ => (1 : ℝ)) p.2 * (h (p.1 + p.2)) ^ 2) TF086transfer.μ := by
      have hs := MeasurePreserving.skew_product (g := fun z x : TF082.X => x + z)
        (MeasurePreserving.id (volume : Measure TF082.X))
        (measurable_snd.add measurable_fst)
        (.of_forall fun z => (measurePreserving_add_right (volume : Measure TF082.X) z).map_eq)
      have hmp : MeasurePreserving (fun p : TF082.X × TF082.X => (p.1 + p.2, p.2))
          TF086transfer.μ TF086transfer.μ :=
        (Measure.measurePreserving_swap.comp hs).comp Measure.measurePreserving_swap
      exact hmp.integrable_comp_of_integrable hdom2
    have hdom4 : Integrable (fun p : TF082.X × TF082.X =>
        A.indicator (fun _ => (1 : ℝ)) p.2 * (h (p.1 - p.2)) ^ 2) TF086transfer.μ := by
      have hs := MeasurePreserving.skew_product (g := fun z x : TF082.X => x - z)
        (MeasurePreserving.id (volume : Measure TF082.X))
        (measurable_snd.sub measurable_fst)
        (.of_forall fun z => (measurePreserving_sub_right (volume : Measure TF082.X) z).map_eq)
      have hmp : MeasurePreserving (fun p : TF082.X × TF082.X => (p.1 - p.2, p.2))
          TF086transfer.μ TF086transfer.μ :=
        (Measure.measurePreserving_swap.comp hs).comp Measure.measurePreserving_swap
      exact hmp.integrable_comp_of_integrable hdom2
    have hK_meas : AEStronglyMeasurable K TF086transfer.μ := by
      have hm1 : Measurable (fun p : TF082.X × TF082.X =>
          A.indicator (fun z => ‖z‖ ^ (-3 : ℝ)) p.2) :=
        ((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).indicator
          hA_meas).comp measurable_snd
      have hm2 : AEStronglyMeasurable (fun p : TF082.X × TF082.X => u p.1) TF086transfer.μ :=
        hu.1.aestronglyMeasurable.comp_fst
      have hm3 : Continuous (fun p : TF082.X × TF082.X =>
          h (p.1 + p.2) + h (p.1 - p.2) - 2 * h p.1) :=
        ((hh.continuous.comp (continuous_fst.add continuous_snd)).add
          (hh.continuous.comp (continuous_fst.sub continuous_snd))).sub
          (continuous_const.mul (hh.continuous.comp continuous_fst))
      exact hm1.aestronglyMeasurable.mul (hm2.mul hm3.aestronglyMeasurable)
    have hdom : Integrable (fun p : TF082.X × TF082.X =>
        (4 * ε ^ (-3 : ℝ)) *
          (A.indicator (fun _ => (1 : ℝ)) p.2 * (u p.1) ^ 2 +
            A.indicator (fun _ => (1 : ℝ)) p.2 * (h (p.1 + p.2)) ^ 2 +
            A.indicator (fun _ => (1 : ℝ)) p.2 * (h (p.1 - p.2)) ^ 2 +
            A.indicator (fun _ => (1 : ℝ)) p.2 * (h p.1) ^ 2)) TF086transfer.μ :=
      (((hdom1.add hdom3).add hdom4).add hdom2).const_mul _
    refine hdom.mono' hK_meas (.of_forall fun p => ?_)
    unfold K
    by_cases hz : p.2 ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz, one_mul, one_mul, one_mul, one_mul]
      have hk : ‖p.2‖ ^ (-3 : ℝ) ≤ ε ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hε hz.1 (by norm_num)
      rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs, abs_mul]
      have habs1 : |h (p.1 + p.2) + h (p.1 - p.2) - 2 * h p.1| ≤
          |h (p.1 + p.2) + h (p.1 - p.2)| + |2 * h p.1| := abs_sub _ _
      have habs2 : |h (p.1 + p.2) + h (p.1 - p.2)| ≤ |h (p.1 + p.2)| + |h (p.1 - p.2)| :=
        abs_add_le _ _
      have habs3 : |2 * h p.1| = 2 * |h p.1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have habs : |h (p.1 + p.2) + h (p.1 - p.2) - 2 * h p.1| ≤
          |h (p.1 + p.2)| + |h (p.1 - p.2)| + 2 * |h p.1| := by linarith
      have hmul := mul_le_mul_of_nonneg_left habs (abs_nonneg (u p.1))
      have hsq1 : |u p.1| * |h (p.1 + p.2)| ≤ (u p.1) ^ 2 + (h (p.1 + p.2)) ^ 2 := by
        nlinarith [sq_nonneg (|u p.1| - |h (p.1 + p.2)|), sq_abs (u p.1), sq_abs (h (p.1 + p.2))]
      have hsq2 : |u p.1| * |h (p.1 - p.2)| ≤ (u p.1) ^ 2 + (h (p.1 - p.2)) ^ 2 := by
        nlinarith [sq_nonneg (|u p.1| - |h (p.1 - p.2)|), sq_abs (u p.1), sq_abs (h (p.1 - p.2))]
      have hsq3 : |u p.1| * |h p.1| ≤ (u p.1) ^ 2 + (h p.1) ^ 2 := by
        nlinarith [sq_nonneg (|u p.1| - |h p.1|), sq_abs (u p.1), sq_abs (h p.1)]
      have h1 : |u p.1| * |h (p.1 + p.2) + h (p.1 - p.2) - 2 * h p.1| ≤
          4 * ((u p.1) ^ 2 + (h (p.1 + p.2)) ^ 2 + (h (p.1 - p.2)) ^ 2 + (h p.1) ^ 2) := by
        nlinarith [sq_nonneg (u p.1), sq_nonneg (h (p.1 + p.2)), sq_nonneg (h (p.1 - p.2)),
          sq_nonneg (h p.1)]
      calc
        ‖p.2‖ ^ (-3 : ℝ) * (|u p.1| * |h (p.1 + p.2) + h (p.1 - p.2) - 2 * h p.1|)
            ≤ ε ^ (-3 : ℝ) *
              (4 * ((u p.1) ^ 2 + (h (p.1 + p.2)) ^ 2 + (h (p.1 - p.2)) ^ 2 + (h p.1) ^ 2)) :=
          mul_le_mul hk h1 (by positivity) (by positivity)
        _ = 4 * ε ^ (-3 : ℝ) *
              ((u p.1) ^ 2 + (h (p.1 + p.2)) ^ 2 + (h (p.1 - p.2)) ^ 2 + (h p.1) ^ 2) := by ring
    · simp [hz]
  have hswap : (∫ z, ∫ x, K (x, z)) = ∫ x, ∫ z, K (x, z) :=
    integral_integral_swap hK_int.swap
  refine hswap.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  have hrew : (fun z => K (x, z)) =
      A.indicator (fun z => (‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)) * u x) := by
    funext z
    unfold K
    by_cases hz : z ∈ A
    · simp [hz]; ring
    · simp [hz]
  rw [hrew, integral_indicator hA_meas, integral_mul_const]

lemma near_integral_eq_dot_L_near {u h : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    -(∫ p, TF086transfer.near u h p ∂TF086transfer.μ) = ∫ x, L_near h x * u x := by
  have hhE := c2_compact_espace hh hc
  have hnear_int : Integrable (TF086transfer.near u h) TF086transfer.μ :=
    TF086transfer.near_int hu.1.aestronglyMeasurable hhE.1.aestronglyMeasurable hu.2.1 hhE.2.1
  have hshear : Integrable (fun p : TF082.X × TF082.X => TF086transfer.near u h (p.1, p.1 + p.2))
      TF086transfer.μ :=
    TF086transfer.mp.integrable_comp_of_integrable hnear_int
  have hsh_eq : (∫ p, TF086transfer.near u h p ∂TF086transfer.μ) =
      ∫ p, TF086transfer.near u h (p.1, p.1 + p.2) ∂TF086transfer.μ :=
    (TF086transfer.mp.integral_comp' (TF086transfer.near u h)).symm
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let A : ℕ → Set TF082.X := fun n => {z : TF082.X | ε n ≤ ‖z‖ ∧ ‖z‖ < 1}
  have hε_pos : ∀ n, 0 < ε n := fun n => by unfold ε; positivity
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  let Fn : ℕ → TF082.X × TF082.X → ℝ := fun n p =>
    if p.2 ∈ A n then TF086transfer.near u h (p.1, p.1 + p.2) else 0
  have hFn_lim : Tendsto (fun n => ∫ p, Fn n p ∂TF086transfer.μ) atTop
      (𝓝 (∫ p, TF086transfer.near u h (p.1, p.1 + p.2) ∂TF086transfer.μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => ‖TF086transfer.near u h (p.1, p.1 + p.2)‖) ?_ hshear.norm ?_ ?_
    · intro n
      have heq : Fn n = (Prod.snd ⁻¹' A n).indicator
          (fun p : TF082.X × TF082.X => TF086transfer.near u h (p.1, p.1 + p.2)) := by
        funext p; simp [Fn, indicator]
      rw [heq]
      exact hshear.aestronglyMeasurable.indicator (measurable_snd (hA_meas n))
    · intro n
      filter_upwards with p
      unfold Fn
      split_ifs <;> simp
    · have hne0 : ∀ᵐ p : TF082.X × TF082.X ∂TF086transfer.μ, p.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0 : TF082.X))
      filter_upwards [hne0] with p hp
      have hpos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
      have hev : ∀ᶠ n in atTop, ε n ≤ ‖p.2‖ :=
        tendsto_one_div_add_two.eventually (ge_mem_nhds hpos)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      unfold Fn A TF086transfer.near
      have hsub : p.1 - (p.1 + p.2) = -p.2 := by abel
      by_cases hlt : ‖p.2‖ < 1
      · simp [hn, hlt]
      · simp [hsub, hlt]
  let Gn : ℕ → TF082.X → ℝ := fun n x =>
    ∫ z in A n, ‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)
  have hGn_lim : Tendsto (fun n => ∫ x, Gn n x * u x) atTop (𝓝 (∫ x, L_near h x * u x)) := by
    obtain ⟨K, hlip⟩ := fderiv_lip_of_compact hh hc
    let M : ℝ := (K : ℝ)
    have hM : 0 ≤ M := K.coe_nonneg
    have hhh1 : ContDiff ℝ 1 h := hh.of_le (by decide)
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : TF082.X)
    have hR' : ∀ x : TF082.X, max R 0 < ‖x‖ → h x = 0 := fun x hx => by
      by_contra hne
      exact hx.not_ge ((mem_closedBall_zero_iff.mp (hR (subset_tsupport h hne))).trans (le_max_left _ _))
    let R0 : ℝ := max R 0 + 1
    let I0 : ℝ := ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹
    let B : TF082.X → ℝ := (Metric.closedBall (0 : TF082.X) R0).indicator (fun _ => 2 * M * I0)
    have hB_mem : MemLp B 2 volume := closedBall_indicator_memLp R0 (2 * M * I0)
    have hdom_int : Integrable (fun x => B x * |u x|) volume := hB_mem.integrable_mul hu.1.abs
    refine tendsto_integral_of_dominated_convergence (fun x => B x * |u x|) ?_ hdom_int ?_ ?_
    · intro n
      have hGm : AEStronglyMeasurable (Gn n) volume := by
        unfold Gn
        have h1 : Measurable (fun p : TF082.X × TF082.X => ‖p.2‖ ^ (-3 : ℝ)) := by fun_prop
        have h2 : Measurable (fun p : TF082.X × TF082.X =>
            h (p.1 + p.2) + h (p.1 - p.2) - 2 * h p.1) :=
          ((hh.continuous.measurable.comp (measurable_fst.add measurable_snd)).add
            (hh.continuous.measurable.comp (measurable_fst.sub measurable_snd))).sub
            (measurable_const.mul (hh.continuous.measurable.comp measurable_fst))
        exact (h1.mul h2).aestronglyMeasurable.integral_prod_right'
      exact hGm.mul hu.1.aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs (u x)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      by_cases hx : x ∈ Metric.closedBall (0 : TF082.X) R0
      · rw [show B x = 2 * M * I0 from indicator_of_mem hx _]
        unfold Gn
        refine (norm_integral_le_integral_norm _).trans ?_
        have hsub : A n ⊆ Metric.ball (0 : TF082.X) 1 := fun z hz => mem_ball_zero_iff.mpr hz.2
        have hint : IntegrableOn (fun z : TF082.X => (2 * M) * ‖z‖⁻¹) (Metric.ball 0 1) volume :=
          inv_norm_ball_integrable.const_mul (2 * M)
        have hdomz : ∀ z ∈ A n,
            ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖ ≤ (2 * M) * ‖z‖⁻¹ := by
          intro z _
          rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _), Real.norm_eq_abs]
          have hsd : |h (x + z) + h (x - z) - 2 * h x| ≤ 2 * M * ‖z‖ ^ 2 :=
            second_diff_bound_of_fderiv_lip hhh1 hlip x z
          rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
          · simp [← hz0]
          · refine (mul_le_mul_of_nonneg_left hsd (rpow_nonneg (norm_nonneg z) _)).trans_eq ?_
            rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp
        have hmeas_z : AEStronglyMeasurable
            (fun z : TF082.X => ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖)
            (volume.restrict (A n)) := by
          have hc' : Continuous (fun z : TF082.X => h (x + z) + h (x - z) - 2 * h x) :=
            ((hh.continuous.comp (continuous_const.add continuous_id)).add
              (hh.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
          exact ((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
            hc'.aestronglyMeasurable).norm
        have hint_lhs : IntegrableOn
            (fun z : TF082.X => ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖)
            (A n) volume :=
          (hint.mono_set hsub).mono' hmeas_z
            ((ae_restrict_iff' (hA_meas n)).mpr (.of_forall fun z hz => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hdomz z hz))
        calc
          (∫ z in A n, ‖‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)‖)
              ≤ ∫ z in A n, (2 * M) * ‖z‖⁻¹ :=
            setIntegral_mono_on hint_lhs (hint.mono_set hsub) (hA_meas n) hdomz
          _ ≤ ∫ z in Metric.ball (0 : TF082.X) 1, (2 * M) * ‖z‖⁻¹ :=
            setIntegral_mono_set hint (.of_forall fun _ => by positivity) (Eventually.of_forall hsub)
          _ = 2 * M * I0 := by rw [integral_const_mul]
      · rw [show B x = 0 from indicator_of_notMem hx _]
        have hx' : R0 < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hx)
        have hzero : Gn n x = 0 := by
          unfold Gn
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro z hz
          have hz1 : ‖z‖ < 1 := hz.2
          have h1 : max R 0 < ‖x + z‖ := by
            have := norm_sub_le (x + z) z
            rw [add_sub_cancel_right] at this
            linarith
          have h2 : max R 0 < ‖x - z‖ := by
            have := norm_add_le (x - z) z
            rw [sub_add_cancel] at this
            linarith
          rw [hR' (x + z) h1, hR' (x - z) h2, hR' x (by linarith), add_zero, mul_zero, sub_self,
            mul_zero]
        rw [hzero, norm_zero]
    · filter_upwards with x
      apply Tendsto.mul_const (u x)
      unfold Gn L_near
      have hrew : ∀ n, (∫ z in A n, ‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)) =
          ∫ z in Metric.ball (0 : TF082.X) 1,
            (A n).indicator (fun z => ‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x)) z := by
        intro n
        rw [setIntegral_indicator (hA_meas n),
          inter_eq_right.mpr (fun z (hz : z ∈ A n) => mem_ball_zero_iff.mpr hz.2)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun z : TF082.X => (2 * M) * ‖z‖⁻¹) ?_
        (inv_norm_ball_integrable.const_mul (2 * M)) ?_ ?_
      · intro n
        have hc' : Continuous (fun z : TF082.X => h (x + z) + h (x - z) - 2 * h x) :=
          ((hh.continuous.comp (continuous_const.add continuous_id)).add
            (hh.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
        exact ((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
          hc'.aestronglyMeasurable).indicator (hA_meas n)
      · intro n
        filter_upwards with z
        by_cases hz : z ∈ A n
        · rw [indicator_of_mem hz, norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _),
            Real.norm_eq_abs]
          have hsd : |h (x + z) + h (x - z) - 2 * h x| ≤ 2 * M * ‖z‖ ^ 2 :=
            second_diff_bound_of_fderiv_lip hhh1 hlip x z
          have hzpos : 0 < ‖z‖ := (hε_pos n).trans_le hz.1
          refine (mul_le_mul_of_nonneg_left hsd (rpow_nonneg (norm_nonneg z) _)).trans_eq ?_
          rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp
        · simp [hz]; positivity
      · have hne0 : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : TF082.X) 1)), z ≠ 0 :=
          ae_restrict_of_ae (volume.ae_ne (0 : TF082.X))
        filter_upwards [hne0, ae_restrict_mem measurableSet_ball] with z hz0 hzb
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hzb
        have hev : ∀ᶠ n in atTop, ε n ≤ ‖z‖ :=
          tendsto_one_div_add_two.eventually (ge_mem_nhds hpos)
        apply tendsto_const_nhds.congr'
        filter_upwards [hev] with n hn
        exact (indicator_of_mem (show z ∈ A n from ⟨hn, hlt⟩)
          (fun z => ‖z‖ ^ (-3 : ℝ) * (h (x + z) + h (x - z) - 2 * h x))).symm
  have hneg : Tendsto (fun n => -(∫ p, Fn n p ∂TF086transfer.μ)) atTop
      (𝓝 (-(∫ p, TF086transfer.near u h p ∂TF086transfer.μ))) := by
    rw [hsh_eq]
    exact hFn_lim.neg
  have hstep : ∀ n, -(∫ p, Fn n p ∂TF086transfer.μ) = ∫ x, Gn n x * u x :=
    fun n => near_annulus_swap hu hh hc (hε_pos n)
  simp_rw [hstep] at hneg
  exact tendsto_nhds_unique hneg hGn_lim

lemma far_integral_eq_dot_L_far {u h : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hh : TF086transfer.Espace h) :
    (∫ p, TF086transfer.far u h p ∂TF086transfer.μ) = ∫ x, L_far h x * u x := by
  have hfar_int : Integrable (TF086transfer.far u h) TF086transfer.μ :=
    TF086transfer.far_int hu hh
  have hshear : Integrable (fun p : TF082.X × TF082.X => TF086transfer.far u h (p.1, p.1 + p.2))
      TF086transfer.μ :=
    TF086transfer.mp.integrable_comp_of_integrable hfar_int
  rw [← TF086transfer.mp.integral_comp' (TF086transfer.far u h)]
  change (∫ p : TF082.X × TF082.X, TF086transfer.far u h (p.1, p.1 + p.2) ∂TF086transfer.μ) = _
  rw [integral_prod _ hshear]
  apply integral_congr_ae
  filter_upwards with x
  unfold L_far
  rw [← integral_mul_const]
  have hrew : (fun z : TF082.X => TF086transfer.far u h (x, x + z)) =
      ((Metric.ball (0 : TF082.X) 1)ᶜ).indicator (fun z => ‖z‖ ^ (-3 : ℝ) * h (x + z) * u x) := by
    funext z
    unfold TF086transfer.far
    have hsub : x - (x + z) = -z := by abel
    have hmem : z ∈ (Metric.ball (0 : TF082.X) 1)ᶜ ↔ 1 ≤ ‖z‖ := by simp
    by_cases hz : 1 ≤ ‖z‖
    · have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz
      have hpow : (‖z‖ ^ 3)⁻¹ = ‖z‖ ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hsub, norm_neg, ite_eq_left hz, indicator_of_mem (hmem.mpr hz), div_eq_mul_inv, hpow]
      ring
    · rw [hsub, norm_neg, ite_eq_right hz, indicator_of_notMem (mt hmem.mp hz)]
  rw [hrew, integral_indicator measurableSet_ball.compl]

lemma J_bilin_eq_dot_L_op {κ : ℝ} {u h : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    J_bilin κ u h = ∫ x, L_op κ h x * u x := by
  have hhE := c2_compact_espace hh hc
  have h1 : Integrable (fun x => (κ * h x) * u x) volume :=
    (hhE.1.const_mul κ).integrable_mul hu.1
  have h2 : Integrable (fun x => ((1 / (2 * TF082.σ)) * L_near h x) * u x) volume :=
    ((L_near_memLp_compact hh hc).const_mul _).integrable_mul hu.1
  have h3 : Integrable (fun x => ((1 / TF082.σ) * L_far h x) * u x) volume :=
    ((L_far_memLp_compact hh.continuous hc).const_mul _).integrable_mul hu.1
  have hnear_eq := near_integral_eq_dot_L_near hu hh hc
  have hfar_eq := far_integral_eq_dot_L_far hu hhE
  have hsum : (∫ x, L_op κ h x * u x) =
      κ * (∫ x, u x * h x) +
      (1 / (2 * TF082.σ)) * (∫ x, L_near h x * u x) +
      (1 / TF082.σ) * (∫ x, L_far h x * u x) := by
    have hex : (fun x => L_op κ h x * u x) =
        fun x => ((κ * h x) * u x + ((1 / (2 * TF082.σ)) * L_near h x) * u x) +
          ((1 / TF082.σ) * L_far h x) * u x := by
      funext x; unfold L_op; ring
    have h12 : Integrable (fun x => (κ * h x) * u x + ((1 / (2 * TF082.σ)) * L_near h x) * u x)
        volume := h1.add h2
    rw [hex, integral_add h12 h3, integral_add h1 h2]
    have ha : (∫ x, (κ * h x) * u x) = κ * ∫ x, u x * h x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hb : (∫ x, ((1 / (2 * TF082.σ)) * L_near h x) * u x) =
        (1 / (2 * TF082.σ)) * ∫ x, L_near h x * u x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hc' : (∫ x, ((1 / TF082.σ) * L_far h x) * u x) =
        (1 / TF082.σ) * ∫ x, L_far h x * u x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [ha, hb, hc']
  rw [J_bilin_formula hu hhE, hsum, ← hnear_eq, ← hfar_eq]
  ring

/-! ### Section 3: Radial monotonicity, annulus uniform convergence, and limit equation -/

def bubble_rad (r : ℝ) : ℝ :=
  Dot042.height 3 * (1 + r ^ 2 / (Dot042.width 3) ^ 2) ^ (-(3 : ℝ) / 2)

lemma bubble_eq_rad (x : TF082.X) : Dot042.bubble 3 x = bubble_rad ‖x‖ := by
  rw [Dot042.U_bubble]
  rfl

lemma bubble_rad_pos (r : ℝ) : 0 < bubble_rad r := by
  unfold bubble_rad
  exact mul_pos (Dot042.height_pos 3) (Real.rpow_pos_of_pos (by positivity) _)

lemma bubble_rad_cont : Continuous bubble_rad := by
  unfold bubble_rad
  have hbase : Continuous (fun r : ℝ => 1 + r ^ 2 / (Dot042.width 3) ^ 2) := by fun_prop
  exact continuous_const.mul (hbase.rpow_const fun r => Or.inl (by positivity))

lemma bubble_rad_anti : AntitoneOn bubble_rad (Ici 0) := by
  intro a ha b hb hab
  unfold bubble_rad
  have h1 : 0 < 1 + a ^ 2 / (Dot042.width 3) ^ 2 := by positivity
  have h2 : 1 + a ^ 2 / (Dot042.width 3) ^ 2 ≤ 1 + b ^ 2 / (Dot042.width 3) ^ 2 := by
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    gcongr
  have hpow := Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num : -(3 : ℝ) / 2 ≤ 0)
  exact mul_le_mul_of_nonneg_left hpow (Dot042.height_pos 3).le

lemma open_annulus_vol_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < volume.real {x : TF082.X | a < ‖x‖ ∧ ‖x‖ < b} := by
  let S : Set TF082.X := {x : TF082.X | a < ‖x‖ ∧ ‖x‖ < b}
  have hopen : IsOpen S :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let e : TF082.X := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hne : S.Nonempty := by
    refine ⟨((a + b) / 2) • e, ?_⟩
    have hmid : 0 ≤ (a + b) / 2 := by linarith
    have hn : ‖((a + b) / 2) • e‖ = (a + b) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hmid, he, mul_one]
    exact ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩
  have hpos : 0 < volume S := hopen.measure_pos volume hne
  have hfin : volume S < ⊤ :=
    (measure_mono (fun x (hx : x ∈ S) => mem_closedBall_zero_iff.mpr hx.2.le)).trans_lt
      measure_closedBall_lt_top
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

lemma radial_tendsto_pointwise {f : ℕ → TF082.X → ℝ} {φ : ℕ → ℝ → ℝ}
    (hf_mem : ∀ j, MemLp (f j) 2 volume)
    (hanti : ∀ j, AntitoneOn (φ j) (Ici 0))
    (hae : ∀ j, ∀ᵐ x ∂volume, f j x = φ j ‖x‖)
    (hf_l2 : Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0)) :
    (∀ r : ℝ, 0 < r → Tendsto (fun j => φ j r) atTop (𝓝 (bubble_rad r))) ∧
    (∀ᵐ x ∂volume, Tendsto (fun j => f j x) atTop (𝓝 (Dot042.bubble 3 x))) := by
  have hb_mem : MemLp (Dot042.bubble 3) 2 volume := Dot042.bubble_l2 3 (by decide : 1 ≤ 3)
  have hpt : ∀ r : ℝ, 0 < r → Tendsto (fun j => φ j r) atTop (𝓝 (bubble_rad r)) := by
    intro r hr
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt bubble_rad r := bubble_rad_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont (ε / 2) (by positivity)
    let η : ℝ := min (r / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_lt_r : η < r := (min_le_left _ _).trans_lt (by linarith)
    have hη_lt_δ : η < δ := (min_le_right _ _).trans_lt (by linarith)
    let S₁ : Set TF082.X := {x : TF082.X | r - η < ‖x‖ ∧ ‖x‖ < r}
    let S₂ : Set TF082.X := {x : TF082.X | r < ‖x‖ ∧ ‖x‖ < r + η}
    have hS₁_meas : MeasurableSet S₁ :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hS₂_meas : MeasurableSet S₂ :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hv₁ : 0 < volume.real S₁ := open_annulus_vol_pos (by linarith) (by linarith)
    have hv₂ : 0 < volume.real S₂ := open_annulus_vol_pos hr.le (by linarith)
    have hthresh : 0 < (ε / 4) ^ 2 * min (volume.real S₁) (volume.real S₂) := by
      exact mul_pos (by positivity) (lt_min hv₁ hv₂)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hf_l2.eventually (gt_mem_nhds hthresh))
    refine ⟨J, fun j hj => ?_⟩
    have hlt := hJ j hj
    have hint : Integrable (fun x => (f j x - Dot042.bubble 3 x) ^ 2) volume :=
      ((hf_mem j).sub hb_mem).integrable_sq
    have hS₁_fin : volume S₁ < ⊤ :=
      (measure_mono (fun x (hx : x ∈ S₁) => mem_closedBall_zero_iff.mpr hx.2.le)).trans_lt
        measure_closedBall_lt_top
    have hS₂_fin : volume S₂ < ⊤ :=
      (measure_mono (fun x (hx : x ∈ S₂) => mem_closedBall_zero_iff.mpr hx.2.le)).trans_lt
        measure_closedBall_lt_top
    have hupper : φ j r ≤ bubble_rad r + ε / 2 + ε / 4 := by
      by_contra hgt
      have hgt' : bubble_rad r + ε / 2 + ε / 4 < φ j r := lt_of_not_ge hgt
      have hbr_minus : bubble_rad (r - η) ≤ bubble_rad r + ε / 2 := by
        have hd : dist (r - η) r < δ := by
          rw [Real.dist_eq, show r - η - r = -η by ring, abs_neg, abs_of_pos hη_pos]
          exact hη_lt_δ
        have := hδ_bound hd
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).2]
      have hlow : ∀ᵐ x ∂(volume.restrict S₁), (ε / 4) ^ 2 ≤ (f j x - Dot042.bubble 3 x) ^ 2 := by
        filter_upwards [ae_restrict_of_ae (hae j), ae_restrict_mem hS₁_meas] with x hfx hx
        have hx1 : r - η < ‖x‖ := hx.1
        have hx2 : ‖x‖ < r := hx.2
        rw [hfx, bubble_eq_rad]
        have hfge : φ j r ≤ φ j ‖x‖ := hanti j (norm_nonneg x) hr.le hx2.le
        have hble : bubble_rad ‖x‖ ≤ bubble_rad (r - η) :=
          bubble_rad_anti (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (norm_nonneg x)) hx1.le
        have hdiff : ε / 4 ≤ φ j ‖x‖ - bubble_rad ‖x‖ := by linarith
        exact pow_le_pow_left₀ (by positivity) hdiff 2
      have hbound : (ε / 4) ^ 2 * volume.real S₁ ≤ ∫ x, (f j x - Dot042.bubble 3 x) ^ 2 := by
        calc
          (ε / 4) ^ 2 * volume.real S₁
              = ∫ _x in S₁, (ε / 4) ^ 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in S₁, (f j x - Dot042.bubble 3 x) ^ 2 :=
            integral_mono_ae (integrableOn_const hS₁_fin.ne) hint.integrableOn hlow
          _ ≤ ∫ x, (f j x - Dot042.bubble 3 x) ^ 2 :=
            setIntegral_le_integral hint (.of_forall fun _ => sq_nonneg _)
      have hlt' : ∫ x, (f j x - Dot042.bubble 3 x) ^ 2 < (ε / 4) ^ 2 * volume.real S₁ :=
        hlt.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
      linarith
    have hupper' : φ j r < bubble_rad r + ε := by linarith
    have hlower : bubble_rad r - ε / 2 - ε / 4 ≤ φ j r := by
      by_contra hlt_phi
      have hlt_phi' : φ j r < bubble_rad r - ε / 2 - ε / 4 := lt_of_not_ge hlt_phi
      have hbr_plus : bubble_rad r - ε / 2 ≤ bubble_rad (r + η) := by
        have hd : dist (r + η) r < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
          exact hη_lt_δ
        have := hδ_bound hd
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      have hlow : ∀ᵐ x ∂(volume.restrict S₂), (ε / 4) ^ 2 ≤ (f j x - Dot042.bubble 3 x) ^ 2 := by
        filter_upwards [ae_restrict_of_ae (hae j), ae_restrict_mem hS₂_meas] with x hfx hx
        have hx1 : r < ‖x‖ := hx.1
        have hx2 : ‖x‖ < r + η := hx.2
        rw [hfx, bubble_eq_rad]
        have hfle : φ j ‖x‖ ≤ φ j r := hanti j hr.le (norm_nonneg x) hx1.le
        have hbge : bubble_rad (r + η) ≤ bubble_rad ‖x‖ :=
          bubble_rad_anti (mem_Ici.mpr (norm_nonneg x)) (mem_Ici.mpr (by linarith)) hx2.le
        have hdiff : ε / 4 ≤ bubble_rad ‖x‖ - φ j ‖x‖ := by linarith
        have hsq : (ε / 4) ^ 2 ≤ (bubble_rad ‖x‖ - φ j ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff 2
        linarith only [hsq]
      have hbound : (ε / 4) ^ 2 * volume.real S₂ ≤ ∫ x, (f j x - Dot042.bubble 3 x) ^ 2 := by
        calc
          (ε / 4) ^ 2 * volume.real S₂
              = ∫ _x in S₂, (ε / 4) ^ 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in S₂, (f j x - Dot042.bubble 3 x) ^ 2 :=
            integral_mono_ae (integrableOn_const hS₂_fin.ne) hint.integrableOn hlow
          _ ≤ ∫ x, (f j x - Dot042.bubble 3 x) ^ 2 :=
            setIntegral_le_integral hint (.of_forall fun _ => sq_nonneg _)
      have hlt' : ∫ x, (f j x - Dot042.bubble 3 x) ^ 2 < (ε / 4) ^ 2 * volume.real S₂ :=
        hlt.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
      linarith
    have hlower' : bubble_rad r - ε < φ j r := by linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hpt, ?_⟩
  filter_upwards [volume.ae_ne (0 : TF082.X), ae_all_iff.mpr hae] with x hx0 hfx
  rw [bubble_eq_rad]
  have hlim := hpt ‖x‖ (norm_pos_iff.mpr hx0)
  exact hlim.congr (fun j => (hfx j).symm)

lemma radial_unif_annulus {φ : ℕ → ℝ → ℝ}
    (hanti : ∀ j, AntitoneOn (φ j) (Ici 0))
    (hpt : ∀ r : ℝ, 0 < r → Tendsto (fun j => φ j r) atTop (𝓝 (bubble_rad r)))
    {r₁ r₂ ε : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ r ∈ Icc r₁ r₂, |φ j r - bubble_rad r| ≤ ε := by
  rcases hr₁₂.eq_or_lt with rfl | hrlt
  · have hlim := Metric.tendsto_atTop.mp (hpt r₁ hr₁) ε hε
    obtain ⟨J, hJ⟩ := hlim
    refine eventually_atTop.mpr ⟨J, fun j hj r hr => ?_⟩
    have hr_eq : r = r₁ := le_antisymm hr.2 hr.1
    rw [hr_eq]
    exact (Real.dist_eq _ _ ▸ hJ j hj).le
  have huc : UniformContinuousOn bubble_rad (Icc r₁ r₂) :=
    isCompact_Icc.uniformContinuousOn_of_continuous bubble_rad_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((r₂ - r₁) / δ)
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let step : ℝ := (r₂ - r₁) / (M : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hrlt) hM_pos
  have hstep_lt : step < δ := by
    unfold step
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hδ).mp hm
    have h2 : (m : ℝ) < (m : ℝ) + 1 := lt_add_one _
    have h3 : (m : ℝ) * δ < ((m : ℝ) + 1) * δ := mul_lt_mul_of_pos_right h2 hδ
    have hM_eq : (M : ℝ) = (m : ℝ) + 1 := by unfold M; push_cast; rfl
    rw [hM_eq]
    linarith
  let t : ℕ → ℝ := fun k => r₁ + (k : ℝ) * step
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k => by unfold t; positivity
  have ht_mem : ∀ k ≤ M, t k ∈ Icc r₁ r₂ := fun k hk => by
    have hk' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    refine ⟨by unfold t; linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le], ?_⟩
    unfold t step
    have hle : (k : ℝ) * ((r₂ - r₁) / (M : ℝ)) ≤ (M : ℝ) * ((r₂ - r₁) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hk' (div_nonneg (sub_nonneg.mpr hrlt.le) hM_pos.le)
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hle
    linarith
  have hev_fin : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (M + 1),
      |φ j (t k) - bubble_rad (t k)| ≤ ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    have hlim := Metric.tendsto_atTop.mp (hpt (t k) (ht_pos k)) (ε / 2) (by positivity)
    obtain ⟨J, hJ⟩ := hlim
    exact eventually_atTop.mpr ⟨J, fun j hj => (Real.dist_eq _ _ ▸ hJ j hj).le⟩
  filter_upwards [hev_fin] with j hj r hr
  let k : ℕ := min (M - 1) ⌊(r - r₁) / step⌋₊
  have hk_lt : k < M := lt_of_le_of_lt (min_le_left _ _) (by omega)
  have hk_in : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hk1_in : k + 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have htk_le : t k ≤ r := by
    have hle1 : (k : ℝ) ≤ (⌊(r - r₁) / step⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
    have hle2 : (⌊(r - r₁) / step⌋₊ : ℝ) ≤ (r - r₁) / step :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hr.1) hstep_pos.le)
    have hle3 : (k : ℝ) * step ≤ r - r₁ := (le_div_iff₀ hstep_pos).mp (hle1.trans hle2)
    unfold t
    linarith
  have hr_le_tk1 : r ≤ t (k + 1) := by
    by_cases hcase : ⌊(r - r₁) / step⌋₊ ≤ M - 1
    · have hk_eq : k = ⌊(r - r₁) / step⌋₊ := min_eq_right hcase
      have hlt1 : (r - r₁) / step < (k : ℝ) + 1 := by
        rw [hk_eq]
        exact Nat.lt_floor_add_one _
      have hlt2 : r - r₁ < ((k : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp hlt1
      unfold t
      push_cast
      linarith
    · have hk_eq : k = M - 1 := min_eq_left (by omega)
      have hk1_eq : k + 1 = M := by omega
      rw [hk1_eq]
      unfold t step
      rw [mul_div_cancel₀ _ hM_pos.ne']
      linarith [hr.2]
  have hosc : bubble_rad (t k) - bubble_rad (t (k + 1)) ≤ ε / 2 := by
    have hd : dist (t k) (t (k + 1)) < δ := by
      rw [Real.dist_eq]
      have heq : t k - t (k + 1) = -step := by unfold t; push_cast; ring
      rw [heq, abs_neg, abs_of_pos hstep_pos]
      exact hstep_lt
    have hbd := hδ_bound (t k) (ht_mem k hk_lt.le) (t (k + 1)) (ht_mem (k + 1) hk_lt) hd
    rw [Real.dist_eq] at hbd
    exact (abs_lt.mp hbd).2.le
  have h1 : φ j r ≤ φ j (t k) := hanti j (ht_pos k).le (hr₁.le.trans hr.1) htk_le
  have h2 : φ j (t (k + 1)) ≤ φ j r := hanti j (hr₁.le.trans hr.1) (ht_pos (k + 1)).le hr_le_tk1
  have hb1 : bubble_rad r ≤ bubble_rad (t k) :=
    bubble_rad_anti (ht_pos k).le (hr₁.le.trans hr.1) htk_le
  have hb2 : bubble_rad (t (k + 1)) ≤ bubble_rad r :=
    bubble_rad_anti (hr₁.le.trans hr.1) (ht_pos (k + 1)).le hr_le_tk1
  have hjk := abs_le.mp (hj k hk_in)
  have hjk1 := abs_le.mp (hj (k + 1) hk1_in)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def QFn (t S u : ℝ) : ℝ :=
  u * (S - (2 / 3) * Real.log u + (t / 2) * ((Real.log u) ^ 2 + Real.log u))

def QdFn (t S u : ℝ) : ℝ :=
  S - (2 / 3) * (Real.log u + 1) + (t / 2) * ((Real.log u) ^ 2 + 3 * Real.log u + 1)

def QSec (t S a c : ℝ) : ℝ :=
  if a = c then QdFn t S a else (QFn t S a - QFn t S c) / (a - c)

lemma QFn_hasDerivAt (t S : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (QFn t S) (QdFn t S u) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hlog2 : HasDerivAt (fun y => (Real.log y) ^ 2) (2 * Real.log u * u⁻¹) u := by
    convert hlog.pow 2 using 1
    ring
  have hinner : HasDerivAt
      (fun y => S - (2 / 3) * Real.log y + (t / 2) * ((Real.log y) ^ 2 + Real.log y))
      (-(2 / 3) * u⁻¹ + (t / 2) * (2 * Real.log u * u⁻¹ + u⁻¹)) u := by
    have h1 := (hasDerivAt_const u S).sub (hlog.const_mul (2 / 3))
    have h2 := (hlog2.add hlog).const_mul (t / 2)
    convert h1.add h2 using 1
    ring
  unfold QFn QdFn
  convert (hasDerivAt_id' u).mul hinner using 1
  field_simp [hu.ne']
  ring

lemma QSec_mul_sub (t S a c : ℝ) :
    QSec t S a c * (a - c) = QFn t S a - QFn t S c := by
  unfold QSec
  split_ifs with h
  · rw [h, sub_self, mul_zero, sub_self]
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

lemma QSec_mvt (t S : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ξ ∈ Icc (min a c) (max a c), QSec t S a c = QdFn t S ξ := by
  rcases lt_trichotomy a c with hlt | heq | hgt
  · have hcont : ContinuousOn (QFn t S) (Icc a c) := fun y hy =>
      (QFn_hasDerivAt t S (ha.trans_le hy.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (QFn t S) (QdFn t S) hlt hcont
      (fun y hy => QFn_hasDerivAt t S (ha.trans hy.1))
    refine ⟨ξ, ⟨by rw [min_eq_left hlt.le]; exact hξ.1.le,
      by rw [max_eq_right hlt.le]; exact hξ.2.le⟩, ?_⟩
    unfold QSec
    rw [ite_eq_right hlt.ne, hmv]
    have hne : a - c ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hne' : c - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp
    ring
  · refine ⟨a, ⟨by simp [heq], by simp [heq]⟩, ?_⟩
    simp [QSec, heq]
  · have hcont : ContinuousOn (QFn t S) (Icc c a) := fun y hy =>
      (QFn_hasDerivAt t S (hc.trans_le hy.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (QFn t S) (QdFn t S) hgt hcont
      (fun y hy => QFn_hasDerivAt t S (hc.trans hy.1))
    refine ⟨ξ, ⟨by rw [min_eq_right hgt.le]; exact hξ.1.le,
      by rw [max_eq_left hgt.le]; exact hξ.2.le⟩, ?_⟩
    unfold QSec
    rw [ite_eq_right hgt.ne', hmv]

lemma QSec_measurable (t S : ℝ) :
    Measurable (fun p : ℝ × ℝ => QSec t S p.1 p.2) := by
  unfold QSec QFn QdFn
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  exact Measurable.ite hdiag (by fun_prop) (by fun_prop)

lemma annulus_test_eq {κ : ℝ}
    {s : ℕ → ℝ} {f g d : ℕ → TF082.X → ℝ} {Z : ℕ → ℝ} {v : TF082.X → ℝ}
    (hs_pos : ∀ j, 0 < s j)
    (hs_tend : Tendsto s atTop (𝓝 0))
    (hf_val : ∀ j, TF082.valid (f j))
    (hg_val : ∀ j, TF082.valid (g j))
    (hf_cen : ∀ j, TF082.centered (f j))
    (hg_cen : ∀ j, TF082.centered (g j))
    (hf_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (f j) - s j * TF082.M (f j) / 2)
    (hg_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (g j) - s j * TF082.M (g j) / 2)
    (hS_tend : Tendsto (fun j => TF082.J κ (f j) - s j * TF082.M (f j) / 2) atTop
      (𝓝 (Dot042.threshold 3)))
    (hf_l2 : Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hg_l2 : Tendsto (fun j => ∫ x, (g j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (_hZ_pos : ∀ j, 0 < Z j)
    (hd_def : ∀ j x, d j x = (f j x - g j x) / Z j)
    (hd_mass : ∀ j, TfcTf000.massL2 (d j) = 1)
    (hv_weak : Dot042.WeakTo d v)
    {h : TF082.X → ℝ} (hd : ∀ k : ℕ, ContDiff ℝ k h) (hc : HasCompactSupport h)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hsupp : ∀ x : TF082.X, h x ≠ 0 → r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂) :
    (∫ x, L_op κ h x * v x) =
      ∫ x, (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1)) * h x * v x := by
  let S : ℕ → ℝ := fun j => TF082.J κ (f j) - s j * TF082.M (f j) / 2
  have hSg : ∀ j, TF082.J κ (g j) - s j * TF082.M (g j) / 2 = S j := fun j =>
    le_antisymm (hf_max j (g j) (hg_val j)) (hg_max j (f j) (hf_val j))
  have hd_mem : ∀ j, MemLp (d j) 2 volume := fun j => by
    have heq : d j = fun x => (Z j)⁻¹ * (f j x - g j x) := by
      funext x; rw [hd_def j x, div_eq_inv_mul]
    rw [heq]
    exact ((hf_val j).mem.sub (hg_val j).mem).const_mul (Z j)⁻¹
  have hLop_mem : MemLp (L_op κ h) 2 volume := L_op_memLp_compact (hd 2) hc
  have hpair : ∀ j, (∫ x, L_op κ h x * d j x) =
      ∫ x, (QSec (s j) (S j) (f j x) (g j x) * h x) * d j x := by
    intro j
    have hfE := ((TF086transfer.adm_iff (f j)).mpr (hf_val j)).1
    have hgE := ((TF086transfer.adm_iff (g j)).mpr (hg_val j)).1
    have hEf := TF082.stationary_formula (hs_pos j).le (hf_val j) (hf_max j) (hf_cen j) hd hc
    have hEg := TF082.stationary_formula (hs_pos j).le (hg_val j) (hg_max j) (hg_cen j) hd hc
    rw [hSg j] at hEg
    change J_bilin κ (f j) h = _ at hEf
    change J_bilin κ (g j) h = _ at hEg
    rw [J_bilin_eq_dot_L_op hfE (hd 2) hc] at hEf
    rw [J_bilin_eq_dot_L_op hgE (hd 2) hc] at hEg
    have hif := TF082.moment_variations (hs_pos j).le (hf_val j) (hf_max j) (hf_cen j)
      (hd 1).continuous hc
    have hig := TF082.moment_variations (hs_pos j).le (hg_val j) (hg_max j) (hg_cen j)
      (hd 1).continuous hc
    have hint_f : Integrable (fun x => QFn (s j) (S j) (f j x) * h x) volume := by
      have h1 : Integrable (fun x => S j * (f j x * h x) - (2 / 3) * (f j x * h x * Real.log (f j x)))
          volume := (hif.1.const_mul _).sub (hif.2.1.const_mul _)
      have h2 : Integrable (fun x => (s j / 2) * (f j x * h x * (Real.log (f j x)) ^ 2 +
          f j x * h x * Real.log (f j x))) volume := (hif.2.2.1.add hif.2.1).const_mul _
      exact (h1.add h2).congr (.of_forall fun x => by simp only [Pi.add_apply, QFn]; ring)
    have hint_g : Integrable (fun x => QFn (s j) (S j) (g j x) * h x) volume := by
      have h1 : Integrable (fun x => S j * (g j x * h x) - (2 / 3) * (g j x * h x * Real.log (g j x)))
          volume := (hig.1.const_mul _).sub (hig.2.1.const_mul _)
      have h2 : Integrable (fun x => (s j / 2) * (g j x * h x * (Real.log (g j x)) ^ 2 +
          g j x * h x * Real.log (g j x))) volume := (hig.2.2.1.add hig.2.1).const_mul _
      exact (h1.add h2).congr (.of_forall fun x => by simp only [Pi.add_apply, QFn]; ring)
    have hEf' : (∫ x, L_op κ h x * f j x) = ∫ x, QFn (s j) (S j) (f j x) * h x := by
      refine hEf.trans (integral_congr_ae (.of_forall fun x => ?_))
      unfold QFn S; ring
    have hEg' : (∫ x, L_op κ h x * g j x) = ∫ x, QFn (s j) (S j) (g j x) * h x := by
      refine hEg.trans (integral_congr_ae (.of_forall fun x => ?_))
      unfold QFn; ring
    have hL_diff : (∫ x, L_op κ h x * d j x) =
        ((∫ x, L_op κ h x * f j x) - (∫ x, L_op κ h x * g j x)) / Z j := by
      have hi1 : Integrable (fun x => L_op κ h x * f j x) volume :=
        hLop_mem.integrable_mul (hf_val j).mem
      have hi2 : Integrable (fun x => L_op κ h x * g j x) volume :=
        hLop_mem.integrable_mul (hg_val j).mem
      rw [← integral_sub hi1 hi2, ← integral_div]
      apply integral_congr_ae
      filter_upwards with x
      rw [hd_def j x]; ring
    have hR_diff : (∫ x, (QSec (s j) (S j) (f j x) (g j x) * h x) * d j x) =
        ((∫ x, QFn (s j) (S j) (f j x) * h x) - (∫ x, QFn (s j) (S j) (g j x) * h x)) / Z j := by
      rw [← integral_sub hint_f hint_g, ← integral_div]
      apply integral_congr_ae
      filter_upwards with x
      rw [hd_def j x]
      have hmul := QSec_mul_sub (s j) (S j) (f j x) (g j x)
      calc
        QSec (s j) (S j) (f j x) (g j x) * h x * ((f j x - g j x) / Z j)
            = (QSec (s j) (S j) (f j x) (g j x) * (f j x - g j x)) * h x / Z j := by ring
        _ = (QFn (s j) (S j) (f j x) - QFn (s j) (S j) (g j x)) * h x / Z j := by rw [hmul]
        _ = (QFn (s j) (S j) (f j x) * h x - QFn (s j) (S j) (g j x) * h x) / Z j := by ring
    rw [hL_diff, hR_diff, hEf', hEg']
  let w0 : TF082.X → ℝ := fun x =>
    (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1)) * h x
  have hw0_cont : Continuous w0 := by
    have hb_cont : Continuous (Dot042.bubble 3) := by
      have heq : Dot042.bubble 3 = fun x => bubble_rad ‖x‖ := funext bubble_eq_rad
      rw [heq]
      exact bubble_rad_cont.comp continuous_norm
    have hlog_cont : Continuous (fun x => Real.log (Dot042.bubble 3 x)) :=
      hb_cont.log (fun x => (Dot042.bubble_pos 3 x).ne')
    exact (continuous_const.sub (continuous_const.mul (hlog_cont.add continuous_const))).mul
      (hd 0).continuous
  have hw0_mem : MemLp w0 2 volume :=
    hw0_cont.memLp_of_hasCompactSupport hc.mul_left
  choose φf hφf_anti hφf_ae using hf_cen
  choose φg hφg_anti hφg_ae using hg_cen
  have hφf_pt := (radial_tendsto_pointwise (fun j => (hf_val j).mem) hφf_anti hφf_ae hf_l2).1
  have hφg_pt := (radial_tendsto_pointwise (fun j => (hg_val j).mem) hφg_anti hφg_ae hg_l2).1
  let bmin : ℝ := bubble_rad r₂
  let bmax : ℝ := bubble_rad r₁
  have hbmin_pos : 0 < bmin := bubble_rad_pos r₂
  have hbmax_pos : 0 < bmax := bubble_rad_pos r₁
  obtain ⟨Ch, hCh⟩ := hc.exists_bound_of_continuous (hd 0).continuous
  let Ch0 : ℝ := max Ch 0
  have hCh0 : 0 ≤ Ch0 := le_max_right _ _
  have hCh_le : ∀ x : TF082.X, |h x| ≤ Ch0 := fun x =>
    (Real.norm_eq_abs (h x) ▸ hCh x).trans (le_max_left _ _)
  let F : ℕ → TF082.X → ℝ := fun j x => QSec (s j) (S j) (f j x) (g j x) * h x
  have hF_unif : ∀ ε > 0, ∀ᶠ j in atTop, ∀ᵐ x ∂volume, |F j x - w0 x| ≤ ε * |h x| := by
    intro ε hε
    let Llog : ℝ := (bmin / 2)⁻¹
    have hLlog : 0 < Llog := inv_pos.mpr (by positivity)
    let Clog : ℝ := (max |Real.log (bmin / 2)| |Real.log (bmax + bmin / 2)|) ^ 2 +
      3 * max |Real.log (bmin / 2)| |Real.log (bmax + bmin / 2)| + 1
    have hClog : 0 < Clog := by unfold Clog; positivity
    let η : ℝ := min (bmin / 2) (ε / (2 * Llog))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hf_u := radial_unif_annulus hφf_anti hφf_pt hr₁ hr₁₂ hη_pos
    have hg_u := radial_unif_annulus hφg_anti hφg_pt hr₁ hr₁₂ hη_pos
    have hS_u : ∀ᶠ j in atTop, |S j - Dot042.threshold 3| ≤ ε / 3 := by
      have := Metric.tendsto_atTop.mp hS_tend (ε / 3) (by positivity)
      obtain ⟨J, hJ⟩ := this
      exact eventually_atTop.mpr ⟨J, fun j hj => (Real.dist_eq _ _ ▸ hJ j hj).le⟩
    have hs_u : ∀ᶠ j in atTop, |s j| ≤ (2 * ε / 3) / Clog := by
      have := Metric.tendsto_atTop.mp hs_tend ((2 * ε / 3) / Clog) (by positivity)
      obtain ⟨J, hJ⟩ := this
      exact eventually_atTop.mpr ⟨J, fun j hj => by
        have := hJ j hj
        simpa [Real.dist_eq] using this.le⟩
    filter_upwards [hf_u, hg_u, hS_u, hs_u] with j hfj hgj hSj hsj
    filter_upwards [hφf_ae j, hφg_ae j] with x hfx hgx
    by_cases hhx : h x = 0
    · simp [F, w0, hhx]
    · obtain ⟨hx1, hx2⟩ := hsupp x hhx
      have hxb_mem : ‖x‖ ∈ Icc r₁ r₂ := ⟨hx1, hx2⟩
      have hbx_ge : bmin ≤ Dot042.bubble 3 x := by
        rw [bubble_eq_rad]; exact bubble_rad_anti (hr₁.le.trans hx1) (hr₁.le.trans hr₁₂) hx2
      have hbx_le : Dot042.bubble 3 x ≤ bmax := by
        rw [bubble_eq_rad]; exact bubble_rad_anti hr₁.le (hr₁.le.trans hx1) hx1
      have hfd : |f j x - Dot042.bubble 3 x| ≤ η := by
        rw [hfx, bubble_eq_rad]; exact hfj ‖x‖ hxb_mem
      have hgd : |g j x - Dot042.bubble 3 x| ≤ η := by
        rw [hgx, bubble_eq_rad]; exact hgj ‖x‖ hxb_mem
      have hη_le1 : η ≤ bmin / 2 := min_le_left _ _
      have hη_le2 : η ≤ ε / (2 * Llog) := min_le_right _ _
      have hf_lo : bmin / 2 ≤ f j x := by linarith [(abs_le.mp hfd).1]
      have hg_lo : bmin / 2 ≤ g j x := by linarith [(abs_le.mp hgd).1]
      have hf_hi : f j x ≤ bmax + bmin / 2 := by linarith [(abs_le.mp hfd).2]
      have hg_hi : g j x ≤ bmax + bmin / 2 := by linarith [(abs_le.mp hgd).2]
      obtain ⟨ξ, hξ, hqeq⟩ := QSec_mvt (s j) (S j) (lt_of_lt_of_le (by positivity) hf_lo)
        (lt_of_lt_of_le (by positivity) hg_lo)
      have hξ_lo : bmin / 2 ≤ ξ := (le_min hf_lo hg_lo).trans hξ.1
      have hξ_hi : ξ ≤ bmax + bmin / 2 := hξ.2.trans (max_le hf_hi hg_hi)
      have hξ_pos : 0 < ξ := lt_of_lt_of_le (by positivity) hξ_lo
      have hξ_diff : |ξ - Dot042.bubble 3 x| ≤ η := by
        have h1 : min (f j x) (g j x) ≥ Dot042.bubble 3 x - η :=
          le_min (by linarith [(abs_le.mp hfd).1]) (by linarith [(abs_le.mp hgd).1])
        have h2 : max (f j x) (g j x) ≤ Dot042.bubble 3 x + η :=
          max_le (by linarith [(abs_le.mp hfd).2]) (by linarith [(abs_le.mp hgd).2])
        exact abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hlog_lip : |Real.log ξ - Real.log (Dot042.bubble 3 x)| ≤ Llog * |ξ - Dot042.bubble 3 x| := by
        have hbx_pos := Dot042.bubble_pos 3 x
        have hbx_lo : bmin / 2 ≤ Dot042.bubble 3 x := by linarith
        rcases eq_or_ne ξ (Dot042.bubble 3 x) with heq | hne
        · simp [heq]
        · have hlog_mv : ∀ u v : ℝ, bmin / 2 ≤ u → u < v →
              |Real.log v - Real.log u| ≤ Llog * |v - u| := by
            intro u v hu huv
            have hcont : ContinuousOn Real.log (Icc u v) :=
              continuousOn_id.log fun y hy => (lt_of_lt_of_le (by positivity) (hu.trans hy.1)).ne'
            obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.log Inv.inv huv hcont
              (fun y hy => Real.hasDerivAt_log (lt_of_lt_of_le (by positivity) (hu.trans hy.1.le)).ne')
            have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (hu.trans hc.1.le)
            have heq' : Real.log v - Real.log u = c⁻¹ * (v - u) := by
              rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
            rw [heq', abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
            exact mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) (hu.trans hc.1.le)) (abs_nonneg _)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [abs_sub_comm (Real.log ξ), abs_sub_comm ξ]
            exact hlog_mv ξ (Dot042.bubble 3 x) hξ_lo hlt
          · exact hlog_mv (Dot042.bubble 3 x) ξ hbx_lo hgt
      have hlog_bound : |Real.log ξ| ≤ max |Real.log (bmin / 2)| |Real.log (bmax + bmin / 2)| := by
        have h1 : Real.log (bmin / 2) ≤ Real.log ξ := Real.log_le_log (by positivity) hξ_lo
        have h2 : Real.log ξ ≤ Real.log (bmax + bmin / 2) := Real.log_le_log hξ_pos hξ_hi
        have hm1 : |Real.log (bmin / 2)| ≤
            max |Real.log (bmin / 2)| |Real.log (bmax + bmin / 2)| := le_max_left _ _
        have hm2 : |Real.log (bmax + bmin / 2)| ≤
            max |Real.log (bmin / 2)| |Real.log (bmax + bmin / 2)| := le_max_right _ _
        exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (bmin / 2))],
          by linarith [le_abs_self (Real.log (bmax + bmin / 2))]⟩
      have hpoly_bound : |(Real.log ξ) ^ 2 + 3 * Real.log ξ + 1| ≤ Clog := by
        let Mlog := max |Real.log (bmin / 2)| |Real.log (bmax + bmin / 2)|
        have hMlog : 0 ≤ Mlog := le_trans (abs_nonneg _) (le_max_left _ _)
        have hsq : |(Real.log ξ) ^ 2| ≤ Mlog ^ 2 := by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hlog_bound 2
        have hlin : |3 * Real.log ξ| ≤ 3 * Mlog := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact mul_le_mul_of_nonneg_left hlog_bound (by norm_num)
        have htri1 := abs_add_le ((Real.log ξ) ^ 2 + 3 * Real.log ξ) 1
        have htri2 := abs_add_le ((Real.log ξ) ^ 2) (3 * Real.log ξ)
        rw [abs_of_pos zero_lt_one] at htri1
        unfold Clog
        linarith
      have hterm2 : (2 / 3) * |Real.log ξ - Real.log (Dot042.bubble 3 x)| ≤ ε / 3 := by
        have hle := hlog_lip.trans (mul_le_mul_of_nonneg_left hξ_diff hLlog.le)
        have hle' : Llog * η ≤ ε / 2 := by
          calc
            Llog * η ≤ Llog * (ε / (2 * Llog)) := mul_le_mul_of_nonneg_left hη_le2 hLlog.le
            _ = ε / 2 := by field_simp [hLlog.ne']
        linarith
      have hterm3 : |s j / 2 * ((Real.log ξ) ^ 2 + 3 * Real.log ξ + 1)| ≤ ε / 3 := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc
          |s j| / 2 * |(Real.log ξ) ^ 2 + 3 * Real.log ξ + 1|
              ≤ ((2 * ε / 3) / Clog) / 2 * Clog := by
            exact mul_le_mul (div_le_div_of_nonneg_right hsj (by norm_num)) hpoly_bound
              (abs_nonneg _) (by positivity)
          _ = ε / 3 := by field_simp [hClog.ne']
      have hdiff_q : |QSec (s j) (S j) (f j x) (g j x) -
          (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1))| ≤ ε := by
        rw [hqeq]
        unfold QdFn
        have heq : S j - 2 / 3 * (Real.log ξ + 1) +
            s j / 2 * (Real.log ξ ^ 2 + 3 * Real.log ξ + 1) -
            (Dot042.threshold 3 - 2 / 3 * (Real.log (Dot042.bubble 3 x) + 1)) =
            (S j - Dot042.threshold 3) +
              (-(2 / 3) * (Real.log ξ - Real.log (Dot042.bubble 3 x))) +
              (s j / 2 * (Real.log ξ ^ 2 + 3 * Real.log ξ + 1)) := by ring
        rw [heq]
        have ht1 := abs_add_le ((S j - Dot042.threshold 3) +
          (-(2 / 3) * (Real.log ξ - Real.log (Dot042.bubble 3 x))))
          (s j / 2 * (Real.log ξ ^ 2 + 3 * Real.log ξ + 1))
        have ht2 := abs_add_le (S j - Dot042.threshold 3)
          (-(2 / 3) * (Real.log ξ - Real.log (Dot042.bubble 3 x)))
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at ht2
        linarith
      have hF_diff : F j x - w0 x =
          (QSec (s j) (S j) (f j x) (g j x) -
            (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1))) * h x := by
        unfold F w0; ring
      rw [hF_diff, abs_mul]
      exact mul_le_mul_of_nonneg_right hdiff_q (abs_nonneg _)
  have hF_mem : ∀ᶠ j in atTop, MemLp (F j) 2 volume := by
    filter_upwards [hF_unif 1 zero_lt_one] with j hj
    have hF_meas : AEStronglyMeasurable (F j) volume := by
      have hp : AEMeasurable (fun x => (f j x, g j x)) volume :=
        (hf_val j).1.prodMk (hg_val j).1
      exact (((QSec_measurable (s j) (S j)).comp_aemeasurable hp).mul
        (hd 0).continuous.aemeasurable).aestronglyMeasurable
    have hh_mem : MemLp h 2 volume := (hd 0).continuous.memLp_of_hasCompactSupport hc
    refine (hw0_mem.abs.add hh_mem.abs).mono' hF_meas ?_
    filter_upwards [hj] with x hx
    change |F j x| ≤ |w0 x| + |h x|
    have htri := abs_sub_abs_le_abs_sub (F j x) (w0 x)
    linarith
  have hF_l2 : Tendsto (fun j => TfcTf000.massL2 (F j - w0)) atTop (𝓝 0) := by
    have hh_int : Integrable (fun x => (h x) ^ 2) volume :=
      ((hd 0).continuous.memLp_of_hasCompactSupport hc).integrable_sq
    let H2 : ℝ := ∫ x, (h x) ^ 2
    have hH2 : 0 ≤ H2 := integral_nonneg fun _ => sq_nonneg _
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := Real.sqrt (δ / (H2 + 1)) / 2
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hF_unif ε hε)
    refine ⟨J, fun j hj => ?_⟩
    have hnn : 0 ≤ TfcTf000.massL2 (F j - w0) := integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hle : TfcTf000.massL2 (F j - w0) ≤ ε ^ 2 * H2 := by
      unfold TfcTf000.massL2 TfcTf000.lebesgue
      have hdom : ∀ᵐ x ∂volume, |F j x - w0 x| ^ (2 : ℕ) ≤ ε ^ 2 * (h x) ^ 2 := by
        filter_upwards [hJ j hj] with x hx
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [mul_pow, sq_abs (h x)] at hsq
        exact hsq
      refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hh_int.const_mul _) hdom).trans_eq ?_
      rw [integral_const_mul]
    have hεsq : ε ^ 2 = (δ / (H2 + 1)) / 4 := by
      unfold ε
      rw [div_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have hlt : ε ^ 2 * H2 < δ := by
      rw [hεsq]
      have h1 : H2 / (H2 + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have heq : δ / (H2 + 1) / 4 * H2 = (δ / 4) * (H2 / (H2 + 1)) := by ring
      rw [heq]
      nlinarith
    exact hle.trans_lt hlt
  have hL_tend : Tendsto (fun j => Dot042.dot (L_op κ h) (d j)) atTop (𝓝 (Dot042.dot (L_op κ h) v)) :=
    hv_weak (L_op κ h) hLop_mem
  have hR_tend : Tendsto (fun j => Dot042.dot (F j) (d j)) atTop (𝓝 (Dot042.dot w0 v)) :=
    Dot042.moving_pair hd_mem hd_mass hv_weak hw0_mem hF_mem hF_l2
  have heq_tend : Tendsto (fun j => Dot042.dot (F j) (d j)) atTop (𝓝 (Dot042.dot (L_op κ h) v)) :=
    hL_tend.congr hpair
  exact tendsto_nhds_unique heq_tend hR_tend


end TF085.KR
end
