import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdOuter

noncomputable section

open scoped Real Classical ComplexConjugate FourierTransform
open MeasureTheory Filter Topology Real Complex
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Weighted

namespace Bfi47Spec.Watt

/-!
# Mellin Separation & Arithmetic Reindexing for `WattProdSieve` (`WattProdReindex`)

Provides:
1. Box integrability (`prodOffIntegrand_integrable_box`) and elementary integral/Taylor-tail bounds.
2. Exact Mellin Fourier separation of `∑ q' ∈ Qset', prodPsi (q'/Q') * prodOffIntegrand` into
   `∫ t_M, 𝓕 (prodH s₀ β₀) t_M * innerModeSum ... t_M` (`prodOff_sum_q'_eq_mellin`).
3. Exact arithmetic reindexing of `innerModeSum` via `kloostermanSum_mul_common`,
   `totient_mul_div_eq_sum`, `kloosterman_m1_poisson`, `lcm_div_gcd_spec`, and Möbius `a`
   (`innerModeSum_reindex`).
-/

/-! ### 1. Integrability, Box-Integral, and Taylor-Tail Helpers -/

private theorem contOn_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Finset ι} {t : Set α} {f : ι → α → β}
    (h : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem finset_sum_integrable {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hrew]; exact h1.add h2

private theorem integral_finset_sum_eq {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun x => ∑ i ∈ s, f i x) :=
        finset_sum_integrable fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h3 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simp_rw [Finset.sum_insert ha]
      rw [integral_add h1 h2, h3]

theorem prodOffIntegrand_integrable_box {d_s q' c : ℕ} [NeZero (c * d_s * q')] {ε : ℤ}
    {F M Q' d : ℝ} (_hd_s : 1 ≤ d_s) (hq' : 1 ≤ q') (_hc : 1 ≤ c)
    (_hF : 1 ≤ F) (_hM : 1 ≤ M) (hQ' : 0 < Q') (hd : 0 < d) (Φ W : ℝ → ℂ) :
    let u_lo := d / 4 * Real.exp (-8)
    let u_hi := 4 * d * Real.exp 8
    (∀ u ∈ Set.Icc u_lo u_hi,
      IntegrableOn (fun ξ => prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ)
        (Set.Icc (-prodXiMax) prodXiMax)) ∧
    IntegrableOn
      (fun u => ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ)
      (Set.Icc u_lo u_hi) := by
  intro u_lo u_hi
  have hu_lo_pos : 0 < u_lo := by unfold u_lo; positivity
  have hτ_pos : 0 < (q' : ℝ) / Q' := div_pos (Nat.cast_pos.mpr hq') hQ'
  set α : ℝ := (c : ℝ) * Q' / (2 * Real.pi * F * M)
  set τ : ℝ := (q' : ℝ) / Q'
  let base : ℝ × ℝ → ℂ := fun p =>
    ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * p.1⁻¹ * (τ * Real.sqrt (max prodRsqMin (p.2 ^ 2 + (α * p.1) ^ 2)))⁻¹ : ℝ) : ℂ) *
      ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
          R15Spec.profile 0 d (p.1 * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
          R15Spec.profile 0 d (p.1 * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / max prodRsqMin (p.2 ^ 2 + (α * p.1) ^ 2)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * p.2 : ℝ) : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) *
              (p.2 / (τ ^ 2 * max prodRsqMin (p.2 ^ 2 + (α * p.1) ^ 2))) : ℝ) : ℂ)) *
          kloostermanSum (c * d_s * q')
            ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
            ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
  let S_reg : Set (ℝ × ℝ) := {p : ℝ × ℝ | prodRsqMin ≤ p.2 ^ 2 + (α * p.1) ^ 2}
  have hS_meas : MeasurableSet S_reg :=
    isClosed_le continuous_const ((continuous_snd.pow 2).add ((continuous_const.mul continuous_fst).pow 2))
      |>.measurableSet
  have hR_pos (p : ℝ × ℝ) : 0 < max prodRsqMin (p.2 ^ 2 + (α * p.1) ^ 2) :=
    lt_of_lt_of_le prodRsqMin_pos (le_max_left _ _)
  have hR_cont : Continuous (fun p : ℝ × ℝ => max prodRsqMin (p.2 ^ 2 + (α * p.1) ^ 2)) :=
    continuous_const.max ((continuous_snd.pow 2).add ((continuous_const.mul continuous_fst).pow 2))
  have hprof_cont : Continuous (R15Spec.profile 0 d) := (R15Spec.profile_smooth 0 hd).continuous
  have hbase_cont : ContinuousOn base (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) := by
    refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine ((continuousOn_const.mul (continuousOn_fst.inv₀ fun p (hp : p ∈ Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) =>
        (lt_of_lt_of_le hu_lo_pos hp.1.1).ne')).mul ?_)
      exact (continuousOn_const.mul (Real.continuous_sqrt.comp hR_cont).continuousOn).inv₀ fun p _ =>
        (mul_pos hτ_pos (Real.sqrt_pos.mpr (hR_pos p))).ne'
    · refine contOn_finset_sum fun f₁ _ => contOn_finset_sum fun m₁ _ =>
        contOn_finset_sum fun f₂ _ => contOn_finset_sum fun m₂ _ => ?_
      refine (((((continuousOn_const.mul ?_).mul ?_).mul ?_).mul ?_).mul continuousOn_const)
      · exact hprof_cont.continuousOn.comp ((continuousOn_fst.mul continuousOn_const).mul continuousOn_const)
          (Set.mapsTo_univ _ _)
      · exact hprof_cont.continuousOn.comp
          ((continuousOn_fst.mul continuousOn_const).div hR_cont.continuousOn fun p _ => (hR_pos p).ne')
          (Set.mapsTo_univ _ _)
      · exact Complex.continuous_exp.continuousOn.comp
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_const.mul continuousOn_snd) (Set.mapsTo_univ _ _))) (Set.mapsTo_univ _ _)
      · exact Complex.continuous_exp.continuousOn.comp
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_const.mul (continuousOn_snd.div (continuousOn_const.mul hR_cont.continuousOn)
              fun p _ => (mul_pos (pow_pos hτ_pos 2) (hR_pos p)).ne')) (Set.mapsTo_univ _ _))) (Set.mapsTo_univ _ _)
  have heq (p : ℝ × ℝ) : prodOffIntegrand d_s q' c ε F M Q' d Φ W p.1 p.2 = S_reg.indicator base p := by
    unfold prodOffIntegrand
    dsimp only [Set.indicator, S_reg, base, α, τ]
    have hmem : (p ∈ {p : ℝ × ℝ | prodRsqMin ≤ p.2 ^ 2 + ((c : ℝ) * Q' / (2 * Real.pi * F * M) * p.1) ^ 2}) ↔
        prodRsqMin ≤ p.2 ^ 2 + ((c : ℝ) * Q' / (2 * Real.pi * F * M) * p.1) ^ 2 := Iff.rfl
    by_cases h : prodRsqMin ≤ p.2 ^ 2 + ((c : ℝ) * Q' / (2 * Real.pi * F * M) * p.1) ^ 2
    · rw [ite_eq_left h, ite_eq_left (hmem.mpr h), max_eq_right h]
    · rw [ite_eq_right h, ite_eq_right (fun hm => h (hmem.mp hm))]
  have hprod_int : Integrable (fun p : ℝ × ℝ => prodOffIntegrand d_s q' c ε F M Q' d Φ W p.1 p.2)
      ((volume.restrict (Set.Icc u_lo u_hi)).prod (volume.restrict (Set.Icc (-prodXiMax) prodXiMax))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hbi : IntegrableOn base (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
      hbase_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (hbi.indicator hS_meas).congr (Filter.Eventually.of_forall fun p => (heq p).symm)
  refine ⟨fun u hu => ?_, ?_⟩
  · have hSlice_cont : ContinuousOn (fun ξ => base (u, ξ)) (Set.Icc (-prodXiMax) prodXiMax) :=
      hbase_cont.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ => ⟨hu, hξ⟩
    have hS_u : MeasurableSet {ξ : ℝ | prodRsqMin ≤ ξ ^ 2 + (α * u) ^ 2} :=
      isClosed_le continuous_const ((continuous_id.pow 2).add continuous_const) |>.measurableSet
    have hint := (hSlice_cont.integrableOn_compact (μ := volume) isCompact_Icc).indicator hS_u
    exact hint.congr (Filter.Eventually.of_forall fun ξ => (heq (u, ξ)).symm)
  · exact hprod_int.integral_prod_left

theorem integral_inv_one_add_abs_sq_le :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℤ)) ∧
      (∫ t : ℝ, (1 + |t|) ^ (-2 : ℤ)) ≤ 4 := by
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-2 : ℤ)) :=
    (continuous_const.add continuous_abs).zpow₀ _ fun t => Or.inl (by change 1 + |t| ≠ 0; linarith [abs_nonneg t])
  have hdom (t : ℝ) : (1 + |t|) ^ (-2 : ℤ) ≤ (1 + t ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_two]
    exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg t, sq_abs t])
  have hbase_int : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hint : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℤ)) :=
    hbase_int.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hdom t)
  refine ⟨hint, ?_⟩
  have hle : (∫ t : ℝ, (1 + |t|) ^ (-2 : ℤ)) ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
    integral_mono hint hbase_int hdom
  rw [integral_univ_inv_one_add_sq] at hle
  linarith [Real.pi_lt_four]

theorem integral_u_inv_Icc_le {d : ℝ} (hd : 0 < d) :
    (∫ u in Set.Icc (d / 4 * Real.exp (-8)) (4 * d * Real.exp 8), u⁻¹) ≤ 16 * Real.exp 16 := by
  set u_lo := d / 4 * Real.exp (-8)
  set u_hi := 4 * d * Real.exp 8
  have hu_lo_pos : 0 < u_lo := by unfold u_lo; positivity
  have hle : u_lo ≤ u_hi := by
    unfold u_lo u_hi
    have h1 : Real.exp (-8) ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [Real.exp_pos 8]
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Set.Icc u_lo u_hi) :=
    (continuousOn_id.inv₀ fun u (hu : u ∈ Set.Icc u_lo u_hi) => (lt_of_lt_of_le hu_lo_pos hu.1).ne').integrableOn_compact isCompact_Icc
  have hbd : (∫ u in Set.Icc u_lo u_hi, u⁻¹) ≤ ∫ _u in Set.Icc u_lo u_hi, u_lo⁻¹ :=
    setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc
      (fun (u : ℝ) (hu : u ∈ Set.Icc u_lo u_hi) => inv_anti₀ hu_lo_pos hu.1)
  refine hbd.trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have hsub : u_hi - u_lo ≤ u_hi := by linarith
  calc (u_hi - u_lo) * u_lo⁻¹ ≤ u_hi * u_lo⁻¹ := mul_le_mul_of_nonneg_right hsub (by positivity)
    _ = 16 * Real.exp 16 := by
        unfold u_lo u_hi
        rw [Real.exp_neg, show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add]
        field_simp [hd.ne', (Real.exp_pos 8).ne']; ring

theorem tsum_taylor_pow10_le :
    Summable (fun j : ℕ => (8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 / (j.factorial : ℝ)) ∧
      (∑' j : ℕ, (8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 / (j.factorial : ℝ)) ≤ Real.exp (8192 / 3) := by
  have h2pow (j : ℕ) : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ n ih =>
      push_cast at ih ⊢
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
  have hdom (j : ℕ) :
      (8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 / (j.factorial : ℝ) ≤
        (8192 / 3 : ℝ) ^ j / (j.factorial : ℝ) := by
    have h10 : ((j + 1 : ℕ) : ℝ) ^ 10 ≤ (1024 : ℝ) ^ j := by
      calc ((j + 1 : ℕ) : ℝ) ^ 10 ≤ ((2 : ℝ) ^ j) ^ 10 := pow_le_pow_left₀ (by positivity) (h2pow j) 10
        _ = ((2 : ℝ) ^ 10) ^ j := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (1024 : ℝ) ^ j := by norm_num
    have hmul : (8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 ≤ (8192 / 3 : ℝ) ^ j := by
      calc (8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10
          ≤ (8 / 3 : ℝ) ^ j * (1024 : ℝ) ^ j := mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = (8 / 3 * 1024 : ℝ) ^ j := (mul_pow _ _ _).symm
        _ = (8192 / 3 : ℝ) ^ j := by norm_num
    exact div_le_div_of_nonneg_right hmul (by positivity)
  have hsumm_exp : Summable (fun j : ℕ => (8192 / 3 : ℝ) ^ j / (j.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (8192 / 3)
  have hsumm : Summable (fun j : ℕ => (8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 / (j.factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hdom hsumm_exp
  refine ⟨hsumm, (hsumm.tsum_le_tsum hdom hsumm_exp).trans_eq ?_⟩
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-! ### 2. Mellin Separation for Fixed `(c, u, ξ)` -/

/-- Fixed-`(c, u, ξ, t_M)` separated `q'`-sum after Mellin Fourier inversion of `prodH s₀ β₀`. -/
def innerModeSum (d_s c : ℕ) (ε : ℤ) (F M Q' d u ξ t_M : ℝ) (Φ W : ℝ → ℂ) : ℂ :=
  let Qset' : Finset ℕ := (Finset.Icc 1 ⌊5 * Q'⌋₊).filter (fun q' => 3 / 4 * Q' ≤ (q' : ℝ))
  let Ψ₀ : ℝ → ℂ := fun τ =>
    if 0 < τ then (prodPsi τ : ℂ) * Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
    else 0
  ∑ q' ∈ Qset',
    if hc : c * d_s * q' ≠ 0 then
      haveI : NeZero (c * d_s * q') := ⟨hc⟩
      Ψ₀ ((q' : ℝ) / Q') * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
        ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) *
            (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
            (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
            R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
            kloostermanSum (c * d_s * q')
              ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
              ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
    else 0

private theorem prodOff_mellin_params {c : ℕ} {ε : ℤ} {F M Q' d u ξ Rsq : ℝ}
    (hc : 1 ≤ c) (hε : |ε| = 1) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hFM : F * M ≤ Q')
    (hd : 0 < d) (hu_lo : d / 4 * Real.exp (-8) ≤ u) (hu_hi : u ≤ 4 * d * Real.exp 8)
    (hξ : |ξ| ≤ prodXiMax) (hRlo : prodRsqMin ≤ Rsq) (hRhi : Rsq ≤ 32 * Real.exp 16) :
    |Real.log (u / (d * Rsq))| ≤ 35 ∧
      |(ε : ℝ) * (F * M / ((c : ℝ) * Q')) * (ξ / Rsq)| ≤ 2500 * Real.exp 24 := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hRpos : 0 < Rsq := lt_of_lt_of_le prodRsqMin_pos hRlo
  refine ⟨?_, ?_⟩
  · have he11 : (1600 : ℝ) < Real.exp 11 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hpow : (2 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ h2e (by norm_num) (by omega)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hlo : Real.exp (-35) ≤ u / (d * Rsq) := by
      have h1 : (d / 4 * Real.exp (-8)) / (d * (32 * Real.exp 16)) ≤ u / (d * Rsq) :=
        div_le_div₀ (by positivity) hu_lo (by positivity) (mul_le_mul_of_nonneg_left hRhi hd.le)
      refine le_trans ?_ h1
      rw [show (d / 4 * Real.exp (-8)) / (d * (32 * Real.exp 16)) = (128 : ℝ)⁻¹ * Real.exp (-24) by
        rw [show (-24 : ℝ) = -8 - 16 by norm_num, Real.exp_sub]
        field_simp [hd.ne', (Real.exp_pos 16).ne']; ring]
      rw [show (-35 : ℝ) = -11 + -24 by norm_num, Real.exp_add, Real.exp_neg]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) (by linarith)) (Real.exp_pos _).le
    have hhi : u / (d * Rsq) ≤ Real.exp 35 := by
      have h1 : u / (d * Rsq) ≤ (4 * d * Real.exp 8) / (d * prodRsqMin) :=
        div_le_div₀ (by positivity) hu_hi (mul_pos hd prodRsqMin_pos) (mul_le_mul_of_nonneg_left hRlo hd.le)
      refine h1.trans ?_
      unfold prodRsqMin
      rw [show (4 * d * Real.exp 8) / (d * (1 / 400 * Real.exp (-16))) = 1600 * Real.exp 24 by
        rw [Real.exp_neg, show (24 : ℝ) = 8 + 16 by norm_num, Real.exp_add]
        field_simp [hd.ne', (Real.exp_pos 16).ne']; ring]
      rw [show (35 : ℝ) = 11 + 24 by norm_num, Real.exp_add]
      exact mul_le_mul_of_nonneg_right he11.le (Real.exp_pos _).le
    exact abs_le.mpr ⟨by linarith [Real.log_le_log (Real.exp_pos _) hlo, Real.log_exp (-35)],
      by linarith [Real.log_le_log (div_pos hu_pos (mul_pos hd hRpos)) hhi, Real.log_exp 35]⟩
  · have hε1 : |(ε : ℝ)| = 1 := by rw [← Int.cast_abs, hε, Int.cast_one]
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
    have hFM_div : F * M / ((c : ℝ) * Q') ≤ 1 :=
      (div_le_one (by positivity)).mpr (hFM.trans (le_mul_of_one_le_left (by linarith) hc1))
    rw [abs_mul, abs_mul, hε1, one_mul, abs_of_pos (by positivity : 0 < F * M / ((c : ℝ) * Q')),
      abs_div, abs_of_pos hRpos]
    calc F * M / ((c : ℝ) * Q') * (|ξ| / Rsq)
        ≤ 1 * (prodXiMax / prodRsqMin) :=
          mul_le_mul hFM_div (div_le_div₀ prodXiMax_pos.le hξ prodRsqMin_pos hRlo)
            (div_nonneg (abs_nonneg _) hRpos.le) zero_le_one
      _ ≤ 2500 * Real.exp 24 := by
          unfold prodXiMax prodRsqMin
          rw [one_mul, Real.exp_neg, show (24 : ℝ) = 8 + 16 by norm_num, Real.exp_add]
          have : 16 / 3 * Real.exp 8 / (1 / 400 * (Real.exp 16)⁻¹) = (6400 / 3) * (Real.exp 8 * Real.exp 16) := by
            field_simp [(Real.exp_pos 16).ne']; ring
          rw [this]; nlinarith [mul_pos (Real.exp_pos 8) (Real.exp_pos 16)]

private def innerTermConst (d_s c : ℕ) (ε : ℤ) (F M Q' d u ξ : ℝ) (Φ W : ℝ → ℂ)
    (q' f₁ m₁ f₂ m₂ : ℕ) : ℂ :=
  if hne : c * d_s * q' ≠ 0 then
    haveI : NeZero (c * d_s * q') := ⟨hne⟩
    (prodPsi ((q' : ℝ) / Q') : ℂ) * ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ((q' : ℝ) / Q')⁻¹ : ℝ) : ℂ) *
    conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
    R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
    Complex.exp (2 * ↑Real.pi * Complex.I *
      (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
    kloostermanSum (c * d_s * q')
      ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
      ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
  else 0

private theorem innerModeSum_expand {d_s c : ℕ} {ε : ℤ} {F M Q' d u ξ : ℝ}
    {Φ W : ℝ → ℂ} (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (t_M : ℝ) :
    let Qset' : Finset ℕ := (Finset.Icc 1 ⌊5 * Q'⌋₊).filter (fun q' => 3 / 4 * Q' ≤ (q' : ℝ))
    innerModeSum d_s c ε F M Q' d u ξ t_M Φ W =
      ∑ q' ∈ Qset', ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          innerTermConst d_s c ε F M Q' d u ξ Φ W q' f₁ m₁ f₂ m₂ *
            Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) *
              (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) : ℂ)) := by
  intro Qset'
  unfold innerModeSum
  refine Finset.sum_congr rfl fun q' hq' => ?_
  have hq'_pos : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
  have hne : c * d_s * q' ≠ 0 := (Nat.mul_pos (Nat.mul_pos hc hd_s) hq'_pos).ne'
  have : NeZero (c * d_s * q') := ⟨hne⟩
  have hτ_pos : 0 < (q' : ℝ) / Q' := div_pos (Nat.cast_pos.mpr hq'_pos) (by linarith)
  simp only [dite_eq_left hne, ite_eq_left hτ_pos]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun f₂ hf₂ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
  have hf2_pos : 0 < (f₂ : ℝ) / F := div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hf₂).1) (by linarith)
  have hm2_pos : 0 < (m₂ : ℝ) / M := div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm₂).1) (by linarith)
  have hlog_split :
      Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) =
        Real.log ((f₂ : ℝ) / F) + Real.log ((m₂ : ℝ) / M) - 2 * Real.log ((q' : ℝ) / Q') := by
    rw [Real.log_div (mul_pos hf2_pos hm2_pos).ne' (pow_pos hτ_pos 2).ne',
      Real.log_mul hf2_pos.ne' hm2_pos.ne', Real.log_pow]; push_cast; rfl
  have hτinv : Complex.exp (-(Real.log ((q' : ℝ) / Q') : ℂ)) = (((q' : ℝ) / Q')⁻¹ : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hτ_pos,
      Complex.ofReal_inv, Complex.ofReal_div]
  have hexp_comb :
      Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((q' : ℝ) / Q') : ℂ)) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ)) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ)) =
      (((q' : ℝ) / Q')⁻¹ : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) *
          (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) : ℂ)) := by
    rw [← hτinv, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [hlog_split]; push_cast; ring
  unfold innerTermConst; rw [dite_eq_left hne]
  set K_kl := kloostermanSum (c * d_s * q')
    ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
    ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
  calc ((prodPsi ((q' : ℝ) / Q') : ℂ) *
          Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((q' : ℝ) / Q') : ℂ)) *
          (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ)) *
        (conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) *
          (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
          (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
          R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) * K_kl)
      = (prodPsi ((q' : ℝ) / Q') : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
          conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
          R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) * K_kl *
          (Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((q' : ℝ) / Q') : ℂ)) *
           Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ)) *
           Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) := by ring
    _ = _ := by rw [hexp_comb]; simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_natCast]; ring

theorem prodOff_sum_q'_eq_mellin {d_s c k : ℕ} {ε : ℤ} {F M Q' d u ξ : ℝ}
    {Φ W : ℝ → ℂ} (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hk : 2 ≤ k) (hε : |ε| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hFM : F * M ≤ Q') (hd : 0 < d)
    (hu_lo : d / 4 * Real.exp (-8) ≤ u) (hu_hi : u ≤ 4 * d * Real.exp 8)
    (hξ : |ξ| ≤ prodXiMax)
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) :
    let Qset' : Finset ℕ := (Finset.Icc 1 ⌊5 * Q'⌋₊).filter (fun q' => 3 / 4 * Q' ≤ (q' : ℝ))
    let α : ℝ := (c : ℝ) * Q' / (2 * Real.pi * F * M)
    let Rsq : ℝ := ξ ^ 2 + (α * u) ^ 2
    ∃ C_H : ℝ, 0 < C_H ∧
      ((Rsq < prodRsqMin ∨ 32 * Real.exp 16 < Rsq) →
        (∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
          if hne : c * d_s * q' ≠ 0 then
            haveI : NeZero (c * d_s * q') := ⟨hne⟩
            prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
          else 0) = 0) ∧
      (prodRsqMin ≤ Rsq → Rsq ≤ 32 * Real.exp 16 →
        let s₀ := Real.log (u / (d * Rsq))
        let β₀ := (ε : ℝ) * (F * M / ((c : ℝ) * Q')) * (ξ / Rsq)
        (∀ t : ℝ, ‖𝓕 (prodH s₀ β₀) t‖ ≤ C_H * (1 + |t|) ^ (-(k : ℤ))) ∧
        Integrable (fun t_M : ℝ => 𝓕 (prodH s₀ β₀) t_M * innerModeSum d_s c ε F M Q' d u ξ t_M Φ W) ∧
        (∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
          if hne : c * d_s * q' ≠ 0 then
            haveI : NeZero (c * d_s * q') := ⟨hne⟩
            prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
          else 0) =
          (((u⁻¹ * (Real.sqrt Rsq)⁻¹ : ℝ) : ℂ)) *
            ∫ t_M : ℝ, 𝓕 (prodH s₀ β₀) t_M * innerModeSum d_s c ε F M Q' d u ξ t_M Φ W) := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := prodH_fourier_uniform k hk
  intro Qset' α Rsq
  refine ⟨C_H, hCH_pos, ?_, ?_⟩
  · intro hcase
    refine Finset.sum_eq_zero fun q' hq' => ?_
    have hq'm := Finset.mem_filter.mp hq'
    have hq'_pos : 1 ≤ q' := (Finset.mem_Icc.mp hq'm.1).1
    have hne : c * d_s * q' ≠ 0 := (Nat.mul_pos (Nat.mul_pos hc hd_s) hq'_pos).ne'
    have : NeZero (c * d_s * q') := ⟨hne⟩
    rw [dite_eq_left hne]
    dsimp only [prodOffIntegrand]
    rcases hcase with hlt | hgt
    · rw [ite_eq_right (not_le.mpr hlt), mul_zero]
    · split_ifs with hRmin
      · suffices h0 : (∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
              R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
              R15Spec.profile 0 d (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) / Rsq) *
              Complex.exp (2 * ↑Real.pi * Complex.I *
                (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I *
                (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) *
                  (ξ / (((q' : ℝ) / Q') ^ 2 * Rsq)) : ℝ) : ℂ)) *
              kloostermanSum (c * d_s * q')
                ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
                ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))) = 0 by
          rw [h0, mul_zero, mul_zero]
        refine Finset.sum_eq_zero fun f₁ _ => Finset.sum_eq_zero fun m₁ _ =>
          Finset.sum_eq_zero fun f₂ hf₂ => Finset.sum_eq_zero fun m₂ hm₂ => ?_
        by_cases hΦ2 : (f₂ : ℝ) ∈ Set.Icc (F / 2) (2 * F)
        · by_cases hW2 : (m₂ : ℝ) ∈ Set.Icc (M / 2) (2 * M)
          · have hτ_ge : 3 / 4 ≤ (q' : ℝ) / Q' := (le_div_iff₀ (by linarith)).mpr hq'm.2
            have hτsq : (9 / 16 : ℝ) ≤ ((q' : ℝ) / Q') ^ 2 := by nlinarith
            have hf2_le : (f₂ : ℝ) / F ≤ 2 := (div_le_iff₀ (by linarith)).mpr hΦ2.2
            have hm2_le : (m₂ : ℝ) / M ≤ 2 := (div_le_iff₀ (by linarith)).mpr hW2.2
            have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
            have harg_lt : u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) / Rsq < d * Real.exp (-8) := by
              have hnum : u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) ≤
                  (4 * d * Real.exp 8) * (4 / (9 / 16)) := by
                have h1 : ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) ≤ 4 := by
                  calc ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) ≤ 2 * 2 := mul_le_mul hf2_le hm2_le (by positivity) (by norm_num)
                    _ = 4 := by norm_num
                have h2 : ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2 ≤ 4 / (9 / 16) :=
                  div_le_div₀ (by norm_num) h1 (by norm_num) hτsq
                exact mul_le_mul hu_hi h2 (by positivity) (by positivity)
              have hdiv_lt : (4 * d * Real.exp 8) * (4 / (9 / 16)) / (32 * Real.exp 16) < d * Real.exp (-8) := by
                have heq : (4 * d * Real.exp 8) * (4 / (9 / 16)) / (32 * Real.exp 16) = (8 / 9) * (d * Real.exp (-8)) := by
                  rw [Real.exp_neg, show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add]
                  field_simp [(Real.exp_pos 8).ne']; ring
                rw [heq]; nlinarith [mul_pos hd (Real.exp_pos (-8))]
              exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_lt
                ((div_lt_div_of_pos_left (by positivity) (by positivity) hgt).trans hdiv_lt)
            have hprof0 : R15Spec.profile 0 d (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) / Rsq) = 0 :=
              R15Spec.profile_support 0 hd _ fun hmem => not_lt.mpr hmem.1 harg_lt
            rw [hprof0]; ring
          · rw [hW_supp _ hW2]; ring
        · rw [hΦ_supp _ hΦ2]; ring
      · rw [mul_zero]
  · intro hRlo hRhi s₀ β₀
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
    have hRpos : 0 < Rsq := lt_of_lt_of_le prodRsqMin_pos hRlo
    obtain ⟨hs₀_le, hβ₀_le⟩ := prodOff_mellin_params hc hε hF hM hQ' hFM hd hu_lo hu_hi hξ hRlo hRhi
    obtain ⟨hHint, hHinv, hHbd⟩ := hCH s₀ β₀ hs₀_le hβ₀_le
    have hterm_int (q' f₂ m₂ : ℕ) (C_const : ℂ) :
        let s := Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2)
        Integrable (fun t_M : ℝ => 𝓕 (prodH s₀ β₀) t_M * (C_const * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (s : ℂ)))) := by
      intro s
      have hcont : Continuous (fun t_M : ℝ => C_const * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (s : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      refine (hHint.norm.const_mul ‖C_const‖).mono' (hHint.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t_M => ?_)
      have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (s : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, show (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (s : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero]
      rw [norm_mul, norm_mul, hexp1, mul_one, mul_comm]
    let termConst := innerTermConst d_s c ε F M Q' d u ξ Φ W
    have hinner_eq (t_M : ℝ) :
        innerModeSum d_s c ε F M Q' d u ξ t_M Φ W =
          ∑ q' ∈ Qset', ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              termConst q' f₁ m₁ f₂ m₂ *
                Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) *
                  (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) : ℂ)) :=
      innerModeSum_expand hd_s hc hF hM hQ' t_M
    have hrew_prod : (fun t_M : ℝ => 𝓕 (prodH s₀ β₀) t_M * innerModeSum d_s c ε F M Q' d u ξ t_M Φ W) =
        fun t_M => ∑ q' ∈ Qset', ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            𝓕 (prodH s₀ β₀) t_M * (termConst q' f₁ m₁ f₂ m₂ *
              Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) *
                (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) : ℂ))) := by
      funext t_M; rw [hinner_eq t_M]; simp_rw [Finset.mul_sum]
    have hint_prod : Integrable (fun t_M : ℝ => 𝓕 (prodH s₀ β₀) t_M * innerModeSum d_s c ε F M Q' d u ξ t_M Φ W) := by
      rw [hrew_prod]
      exact finset_sum_integrable fun q' _ => finset_sum_integrable fun f₁ _ =>
        finset_sum_integrable fun m₁ _ => finset_sum_integrable fun f₂ _ =>
          finset_sum_integrable fun m₂ _ => hterm_int q' f₂ m₂ _
    refine ⟨hHbd, hint_prod, ?_⟩
    have hint_pull :
        (∫ t_M : ℝ, 𝓕 (prodH s₀ β₀) t_M * innerModeSum d_s c ε F M Q' d u ξ t_M Φ W) =
          ∑ q' ∈ Qset', ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              termConst q' f₁ m₁ f₂ m₂ *
                prodH s₀ β₀ (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2)) := by
      rw [hrew_prod]
      rw [integral_finset_sum_eq fun q' _ => finset_sum_integrable fun f₁ _ =>
        finset_sum_integrable fun m₁ _ => finset_sum_integrable fun f₂ _ =>
          finset_sum_integrable fun m₂ _ => hterm_int q' f₂ m₂ _]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [integral_finset_sum_eq fun f₁ _ => finset_sum_integrable fun m₁ _ =>
        finset_sum_integrable fun f₂ _ => finset_sum_integrable fun m₂ _ => hterm_int q' f₂ m₂ _]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      rw [integral_finset_sum_eq fun m₁ _ => finset_sum_integrable fun f₂ _ =>
        finset_sum_integrable fun m₂ _ => hterm_int q' f₂ m₂ _]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [integral_finset_sum_eq fun f₂ _ => finset_sum_integrable fun m₂ _ => hterm_int q' f₂ m₂ _]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      rw [integral_finset_sum_eq fun m₂ _ => hterm_int q' f₂ m₂ _]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      have hcomm : (fun t_M : ℝ => 𝓕 (prodH s₀ β₀) t_M * (termConst q' f₁ m₁ f₂ m₂ *
            Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) *
              (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) : ℂ)))) =
          fun t_M : ℝ => termConst q' f₁ m₁ f₂ m₂ *
            (Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) *
              (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) : ℂ)) * 𝓕 (prodH s₀ β₀) t_M) :=
        funext fun _ => by ring
      rw [hcomm, integral_const_mul, ← hHinv]
    rw [hint_pull, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    have hq'_pos : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
    have hne : c * d_s * q' ≠ 0 := (Nat.mul_pos (Nat.mul_pos hc hd_s) hq'_pos).ne'
    have hτ_pos : 0 < (q' : ℝ) / Q' := div_pos (Nat.cast_pos.mpr hq'_pos) (by linarith)
    simp only [dite_eq_left hne]
    unfold prodOffIntegrand
    rw [ite_eq_left hRlo]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun m₁ _ =>
      Finset.sum_congr rfl fun f₂ hf₂ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
    have hf2_pos : 0 < (f₂ : ℝ) / F := div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hf₂).1) (by linarith)
    have hm2_pos : 0 < (m₂ : ℝ) / M := div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm₂).1) (by linarith)
    have harg_pos : 0 < ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2 := by positivity
    have hv_pos : 0 < u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) / Rsq := by positivity
    have hH_eval :
        prodH s₀ β₀ (Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2)) =
          R15Spec.profile 0 d (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) / Rsq) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) *
                (ξ / (((q' : ℝ) / Q') ^ 2 * Rsq)) : ℝ) : ℂ)) := by
      unfold prodH R15Spec.profile
      rw [ite_eq_left hv_pos]
      have hsp0 : ∀ r : ℝ, spectralPhase 0 r = 1 := fun r => by simp [spectralPhase]
      rw [hsp0, mul_one, Real.exp_log harg_pos]
      have hlog_eq : Real.log (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) + s₀ =
          Real.log (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2) / Rsq / d) := by
        unfold s₀
        rw [← Real.log_mul harg_pos.ne' (div_pos hu_pos (mul_pos hd hRpos)).ne']
        exact congrArg Real.log (by ring)
      have hphase_eq :
          2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * ((((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / ((q' : ℝ) / Q') ^ 2 : ℝ) : ℂ) =
          2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) *
              (ξ / (((q' : ℝ) / Q') ^ 2 * Rsq)) : ℝ) : ℂ) := by
        unfold β₀; push_cast; ring
      rw [hlog_eq, hphase_eq]
    dsimp only [termConst, innerTermConst]; rw [dite_eq_left hne, hH_eval]
    dsimp only [Rsq, α]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Nat.cast_mul]
    ring

/-! ### 3. Compact Helpers and Exact Arithmetic Reindexing of `innerModeSum` -/

private theorem zmod_cancel_a_inv {R c₀ a t M₁ M₂ : ℕ} [NeZero R] {σ : ℤ}
    (hc0 : R.Coprime c₀) (ha : R.Coprime a) (ht : t.Coprime R) :
    (((M₁ : ℤ) * ((a * M₂ : ℕ) : ℤ) * σ : ℤ) : ZMod R) * (((c₀ * (a * t) : ℕ) : ZMod R))⁻¹ =
      ((((M₁ * M₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹ := by
  rcases (ZMod.isUnit_iff_coprime a R).mpr ha.symm with ⟨ua, hua_eq⟩
  rcases (ZMod.isUnit_iff_coprime c₀ R).mpr hc0.symm with ⟨uc, huc_eq⟩
  rcases (ZMod.isUnit_iff_coprime t R).mpr ht with ⟨ut, hut_eq⟩
  have hcast : ((c₀ * (a * t) : ℕ) : ZMod R) = ((uc * (ua * ut) : (ZMod R)ˣ) : ZMod R) := by
    push_cast; rw [hua_eq, huc_eq, hut_eq]
  rw [hcast, ZMod.inv_coe_unit]
  have hinv : (((uc * (ua * ut))⁻¹ : (ZMod R)ˣ) : ZMod R) =
      (↑ut⁻¹ : ZMod R) * (↑ua⁻¹ : ZMod R) * (↑uc⁻¹ : ZMod R) := by
    simp only [mul_inv_rev, Units.val_mul]
  rw [hinv]
  push_cast
  rw [← hua_eq, ← huc_eq, ← hut_eq, ZMod.inv_coe_unit, ZMod.inv_coe_unit]
  calc (M₁ : ZMod R) * ((ua : ZMod R) * (M₂ : ZMod R)) * (σ : ZMod R) *
        ((↑ut⁻¹ : ZMod R) * (↑ua⁻¹ : ZMod R) * (↑uc⁻¹ : ZMod R))
      = ((M₁ : ZMod R) * (M₂ : ZMod R) * (σ : ZMod R) * (↑uc⁻¹ : ZMod R)) * (↑ut⁻¹ : ZMod R) *
          ((ua : ZMod R) * (↑ua⁻¹ : ZMod R)) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

private theorem fourier_c4_summable_nat {A₁ : ℝ → ℂ} {M K α_s : ℝ}
    (hM : 0 < M) (hK : 0 ≤ K) (hα : α_s ≠ 0)
    (hsm : ContDiff ℝ 4 A₁) (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0)
    (hbd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K * M ^ (-(k : ℤ))) :
    Summable (fun R : ℕ => ‖𝓕 A₁ (α_s * (R : ℝ))‖) := by
  have hαp : 0 < |α_s| := abs_pos.mpr hα
  have hsupp' : ∀ x ∉ Set.Icc ((1 / 2 : ℝ) * M) (2 * M), A₁ x = 0 := fun x hx =>
    hsupp x fun hm => hx ⟨by linarith [hm.1], hm.2⟩
  have hb0 : ∀ x, ‖A₁ x‖ ≤ K := fun x => by
    have h := hbd 0 (by omega) x
    simpa [iteratedDeriv_zero] using h
  have hdom (R : ℕ) : ‖𝓕 A₁ (α_s * (R : ℝ))‖ ≤
      16 * (2 - 1 / 2) * K * M * (1 + (M * |α_s|) * (R : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    have h1 := fourier_c4_scaled_decay (a := 1 / 2) (b := 2) (by norm_num) hM hK hsm hsupp' hb0 (hbd 4 le_rfl) (α_s * (R : ℝ))
    rw [abs_mul, Nat.abs_cast] at h1
    have hge1 : 1 ≤ 1 + (M * |α_s|) * (R : ℝ) := by linarith [mul_nonneg (mul_pos hM hαp).le (Nat.cast_nonneg R)]
    have hpow : ((1 + (M * |α_s|) * (R : ℝ))⁻¹) ^ 4 ≤ (1 + (M * |α_s|) * (R : ℝ)) ^ (-(3 / 2 : ℝ)) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
    refine h1.trans ?_
    rw [show M * (|α_s| * (R : ℝ)) = (M * |α_s|) * (R : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hnat_summ : Summable (fun R : ℕ => (1 + (M * |α_s|) * (R : ℝ)) ^ (-(3 / 2 : ℝ))) :=
    ((summable_inv_one_add_rpow32 (mul_pos hM hαp)).comp_injective Nat.cast_injective).congr fun R => by
      simp [Nat.abs_cast]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom (hnat_summ.mul_left _)

/-- Compact definition of the single-`(q', f₁, g, d_g, σ, R)` inner `(f₂, m₂)` sum after `m₁`-Poisson. -/
private def modeQTerm (c : ℕ) (F M Q' t_M : ℝ) (Φ W : ℝ → ℂ) (A₁ : ℕ → ℝ → ℂ)
    (q' f₁ g d_g : ℕ) (σ : ℤ) (R : ℕ) : ℂ :=
  let Ψ₀ : ℝ → ℂ := fun τ =>
    if 0 < τ then (prodPsi τ : ℂ) * Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
    else 0
  let h_g := g / d_g
  if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime ((c * q') / g) then
    have : NeZero R := ⟨by omega⟩
    ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      if h_g ∣ f₂ * m₂ then
        (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
        (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
        (Ψ₀ ((q' : ℝ) / Q') *
          𝓕 (A₁ f₁) ((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ)) *
          ZMod.stdAddChar
            ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
              (((c * q') / g : ℕ) : ZMod R)⁻¹))
      else 0
  else 0

/-- Compact definition of the single-`(f₁, g, d_g, L_c, c₀, a, σ, R)` inner `(f₂, m₂, t)` sum. -/
def modeRTerm (c : ℕ) (F M Q' t_M : ℝ) (Φ W : ℝ → ℂ) (A₁ : ℕ → ℝ → ℂ)
    (g d_g L_c c₀ a f₁ : ℕ) (σ : ℤ) (R : ℕ) : ℂ :=
  let Ψ₀ : ℝ → ℂ := fun τ =>
    if 0 < τ then (prodPsi τ : ℂ) * Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
    else 0
  let h_g := g / d_g
  let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
  if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime c₀ ∧ R.Coprime a then
    have : NeZero R := ⟨by omega⟩
    let ξ₁ := (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')
    ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      if h_g ∣ f₂ * m₂ then
        let Φ_rec := -(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q')
        (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
        (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
        ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
          Ψ₀ ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / ((t : ℝ) / T₀) : ℝ) : ℂ)) *
          ZMod.stdAddChar
            (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
              (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)
      else 0
  else 0

private theorem m1_r1_half_reindex {c q' f₁ f₂ m₂ g d_g : ℕ} {σ : ℤ} {A₁ : ℝ → ℂ}
    (hg_pos : 1 ≤ g) (hdg_dvd : d_g ∣ g) (hdg_pos : 1 ≤ d_g) (hhg_dvd : (g / d_g) ∣ f₂ * m₂)
    (hσ : σ = 1 ∨ σ = -1) :
    let h_g := g / d_g
    (∑' n : ℕ, (if hr₁ : σ * (n : ℤ) = 0 then (0 : ℂ) else
      if hdiv : (g : ℤ) ∣ σ * (n : ℤ) ∧ (σ * (n : ℤ) / (g : ℤ)).natAbs.Coprime (c * q' / g) then
        𝓕 A₁ (((σ * (n : ℤ) : ℤ) : ℝ) / ((c * q' : ℕ) : ℝ)) *
        if hd : d_g ∣ g ∧ d_g.Coprime (c * q' / g) ∧ h_g ∣ f₂ * m₂ then
          let R := (σ * (n : ℤ) / (h_g : ℤ)).natAbs
          have : NeZero R := ⟨by
            have hhg_r : (h_g : ℤ) ∣ σ * (n : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd.1)) hdiv.1
            intro h0; have hq0 := Int.natAbs_eq_zero.mp h0
            have := Int.mul_ediv_cancel' hhg_r; rw [hq0, mul_zero] at this; exact hr₁ this.symm⟩
          ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
            ZMod.stdAddChar
              ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * (σ * (n : ℤ)).sign : ℤ) : ZMod R) *
                (((c * q') / g : ℕ) : ZMod R)⁻¹) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((-((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((σ * (n : ℤ) : ℤ) : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
        else 0
      else 0)) =
    ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
    ∑' R : ℕ, if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g) then
      have : NeZero R := ⟨by omega⟩
      𝓕 A₁ ((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
      ZMod.stdAddChar
        ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
          (((c * q') / g : ℕ) : ZMod R)⁻¹) *
      Complex.exp (2 * ↑Real.pi * Complex.I *
        (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
    else 0 := by
  intro h_g
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg_pos hdg_dvd) hdg_pos
  have hdg_hg : d_g * h_g = g := Nat.mul_div_cancel' hdg_dvd
  rw [← tsum_mul_left]
  have hinj : Function.Injective (fun R : ℕ => h_g * R) := fun a b hab => Nat.eq_of_mul_eq_mul_left hhg_pos hab
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun R : ℕ => h_g * R) →
      (if hr₁ : σ * (n : ℤ) = 0 then (0 : ℂ) else
        if hdiv : (g : ℤ) ∣ σ * (n : ℤ) ∧ (σ * (n : ℤ) / (g : ℤ)).natAbs.Coprime (c * q' / g) then
          𝓕 A₁ (((σ * (n : ℤ) : ℤ) : ℝ) / ((c * q' : ℕ) : ℝ)) *
          if hd : d_g ∣ g ∧ d_g.Coprime (c * q' / g) ∧ h_g ∣ f₂ * m₂ then
            let R := (σ * (n : ℤ) / (h_g : ℤ)).natAbs
            have : NeZero R := ⟨by
              have hhg_r : (h_g : ℤ) ∣ σ * (n : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd.1)) hdiv.1
              intro h0; have hq0 := Int.natAbs_eq_zero.mp h0
              have := Int.mul_ediv_cancel' hhg_r; rw [hq0, mul_zero] at this; exact hr₁ this.symm⟩
            ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
              ZMod.stdAddChar
                ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * (σ * (n : ℤ)).sign : ℤ) : ZMod R) *
                  (((c * q') / g : ℕ) : ZMod R)⁻¹) *
              Complex.exp (2 * ↑Real.pi * Complex.I *
                (((-((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((σ * (n : ℤ) : ℤ) : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
          else 0
        else 0) = 0 := by
    intro n hnr
    split_ifs with hr₁ hdiv hd
    · rfl
    · exfalso; apply hnr
      have hhg_dvd_r : (h_g : ℤ) ∣ σ * (n : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hdg_dvd)) hdiv.1
      have hhg_n : h_g ∣ n := by
        have hnat := Int.natCast_dvd.mp hhg_dvd_r
        rcases hσ with rfl | rfl <;> simpa using hnat
      rcases hhg_n with ⟨R, rfl⟩; exact ⟨R, rfl⟩
    · rw [mul_zero]
    · rfl
  rw [← hinj.tsum_eq (fun n hn => by_contra fun hnr => hn (hzero n hnr))]
  refine tsum_congr fun R => ?_
  by_cases hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g)
  · rcases hR with ⟨hR1, hdR, hcopR⟩
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> decide
    have hr1_ne : σ * ((h_g * R : ℕ) : ℤ) ≠ 0 := mul_ne_zero hσ_ne (by exact_mod_cast (Nat.mul_pos hhg_pos hR1).ne')
    have hg_dvd_r : (g : ℤ) ∣ σ * ((h_g * R : ℕ) : ℤ) := by
      rcases hdR with ⟨k, rfl⟩
      refine ⟨σ * (k : ℤ), ?_⟩; rw [← hdg_hg]; push_cast; ring
    have hdiv_g : (σ * ((h_g * R : ℕ) : ℤ) / (g : ℤ)).natAbs = R / d_g := by
      have h1 : σ * ((h_g * R : ℕ) : ℤ) = (g : ℤ) * (σ * ((R / d_g : ℕ) : ℤ)) := by
        calc σ * ((h_g * R : ℕ) : ℤ) = σ * ((h_g * (d_g * (R / d_g)) : ℕ) : ℤ) := by rw [Nat.mul_div_cancel' hdR]
          _ = ((d_g * h_g : ℕ) : ℤ) * (σ * ((R / d_g : ℕ) : ℤ)) := by push_cast; ring
          _ = (g : ℤ) * (σ * ((R / d_g : ℕ) : ℤ)) := by rw [hdg_hg]
      rw [h1, Int.mul_ediv_cancel_left _ (by omega : (g : ℤ) ≠ 0)]
      rcases hσ with rfl | rfl
      · rw [one_mul, Int.natAbs_natCast]
      · rw [neg_one_mul, Int.natAbs_neg, Int.natAbs_natCast]
    have hcop_split : (R / d_g).Coprime (c * q' / g) ∧ d_g.Coprime (c * q' / g) := by
      rw [← Nat.mul_div_cancel' hdR] at hcopR
      exact ⟨Nat.Coprime.coprime_mul_left hcopR, Nat.Coprime.coprime_mul_right hcopR⟩
    have hdiv_hg : (σ * ((h_g * R : ℕ) : ℤ) / (h_g : ℤ)).natAbs = R := by
      have h1 : σ * ((h_g * R : ℕ) : ℤ) = (h_g : ℤ) * (σ * (R : ℤ)) := by push_cast; ring
      rw [h1, Int.mul_ediv_cancel_left _ (by omega : (h_g : ℤ) ≠ 0)]
      rcases hσ with rfl | rfl <;> simp
    have hsign : (σ * ((h_g * R : ℕ) : ℤ)).sign = σ := by
      have hpos : (0 : ℤ) < ((h_g * R : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hhg_pos hR1
      rcases hσ with rfl | rfl
      · rw [one_mul, Int.sign_eq_one_of_pos hpos]
      · rw [neg_one_mul, Int.sign_neg, Int.sign_eq_one_of_pos hpos]
    have hphase_eq :
        -((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((σ * ((h_g * R : ℕ) : ℤ) : ℤ) : ℝ) * ((c * q' : ℕ) : ℝ)) =
          -(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ)) := by
      rcases hσ with rfl | rfl <;> (push_cast; ring)
    have : NeZero R := ⟨by omega⟩
    rw [dite_eq_right hr1_ne, dite_eq_left ⟨hg_dvd_r, by rw [hdiv_g]; exact hcop_split.1⟩,
      dite_eq_left ⟨hdg_dvd, hcop_split.2, hhg_dvd⟩, dite_eq_left ⟨hR1, hdR, hcopR⟩]
    have hstd_eq :
        ∀ (R' : ℕ) (inst : NeZero R') (heq : R' = R),
          @ZMod.stdAddChar R' inst
            ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * (σ * ((h_g * R : ℕ) : ℤ)).sign : ℤ) : ZMod R') *
              (((c * q') / g : ℕ) : ZMod R')⁻¹) =
          ZMod.stdAddChar
            ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
              (((c * q') / g : ℕ) : ZMod R)⁻¹) := by
      intro R' inst heq; subst heq; rw [hsign]
    dsimp only
    rw [hstd_eq _ _ hdiv_hg, hphase_eq]
    rw [show (((σ * ((h_g * R : ℕ) : ℤ) : ℤ) : ℝ) / ((c * q' : ℕ) : ℝ)) =
      (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ) by push_cast; ring]; ring
  · rw [dite_eq_right hR]
    trans (0 : ℂ)
    swap
    · exact (mul_zero _).symm
    split_ifs with hr1 hdiv hd
    · rfl
    · exfalso; apply hR
      have hR1 : 1 ≤ R := by
        by_contra h0; push Not at h0
        have hR0 : R = 0 := by omega
        rw [hR0, mul_zero] at hr1; exact hr1 (by simp)
      have hdR : d_g ∣ R := by
        have hnat : d_g * h_g ∣ h_g * R := by
          rw [hdg_hg]
          have h1 := Int.natCast_dvd.mp hdiv.1
          rcases hσ with rfl | rfl
          · simpa only [one_mul, Int.natAbs_natCast] using h1
          · simpa only [neg_one_mul, Int.natAbs_neg, Int.natAbs_natCast] using h1
        rw [mul_comm d_g h_g] at hnat
        exact (Nat.mul_dvd_mul_iff_left hhg_pos).mp hnat
      have hdiv_g : (σ * ((h_g * R : ℕ) : ℤ) / (g : ℤ)).natAbs = R / d_g := by
        have h1 : σ * ((h_g * R : ℕ) : ℤ) = (g : ℤ) * (σ * ((R / d_g : ℕ) : ℤ)) := by
          calc σ * ((h_g * R : ℕ) : ℤ) = σ * ((h_g * (d_g * (R / d_g)) : ℕ) : ℤ) := by rw [Nat.mul_div_cancel' hdR]
            _ = ((d_g * h_g : ℕ) : ℤ) * (σ * ((R / d_g : ℕ) : ℤ)) := by push_cast; ring
            _ = (g : ℤ) * (σ * ((R / d_g : ℕ) : ℤ)) := by rw [hdg_hg]
        rw [h1, Int.mul_ediv_cancel_left _ (by omega : (g : ℤ) ≠ 0)]
        rcases hσ with rfl | rfl
        · rw [one_mul, Int.natAbs_natCast]
        · rw [neg_one_mul, Int.natAbs_neg, Int.natAbs_natCast]
      exact ⟨hR1, hdR, by rw [← Nat.mul_div_cancel' hdR]; exact hd.2.1.mul_left (by rw [← hdiv_g]; exact hdiv.2)⟩
    · rw [mul_zero]
    · rfl

private theorem m1_kloosterman_reindex {d_s c q' f₁ f₂ m₂ : ℕ} {ε : ℤ} {M Q' : ℝ}
    {A₁ : ℝ → ℂ} {K_A : ℝ} [NeZero (c * d_s * q')]
    (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hq' : 1 ≤ q') (hf₁ : 1 ≤ f₁) (hf₂ : 1 ≤ f₂) (hm₂ : 1 ≤ m₂)
    (hε : |ε| = 1) (hM : 0 < M) (hKA : 0 ≤ K_A) (_hQ' : 0 < Q') (hf1_lt : f₁ < c * q')
    (hA1_sm : ContDiff ℝ 4 A₁) (hA1_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0)
    (hA1_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K_A * M ^ (-(k : ℤ))) :
    let g := Nat.gcd f₁ (c * q')
    (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        A₁ (m₁ : ℝ) * kloostermanSum (c * d_s * q')
          ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
          ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))) =
      ∑ b ∈ d_s.divisors, if b ∣ c * q' then
        (totientRatioCoeff d_s b : ℂ) *
        ∑ d_g ∈ g.divisors,
          let h_g := g / d_g
          if h_g ∣ f₂ * m₂ then
            ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
              ∑' R : ℕ,
                if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime ((c * q') / g) then
                  have : NeZero R := ⟨by omega⟩
                  𝓕 A₁ ((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
                  ZMod.stdAddChar
                    ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                      (((c * q') / g : ℕ) : ZMod R)⁻¹) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
                else 0
          else 0
      else 0 := by
  intro g
  have hcq_pos : 1 ≤ c * q' := Nat.mul_pos hc hq'
  have : NeZero (c * q') := ⟨by omega⟩
  have : NeZero (d_s * (c * q')) := ⟨by positivity⟩
  have hmod_eq : c * d_s * q' = d_s * (c * q') := by ring
  have hkl_pull (m₁ : ℕ) :
      kloostermanSum (c * d_s * q')
        ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
        ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) =
      (((Nat.totient (d_s * (c * q')) : ℝ) / (Nat.totient (c * q') : ℝ)) : ℂ) *
        kloostermanSum (c * q')
          ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * q'))
          ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * q')) := by
    have hsubst : ∀ (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (heq : N₁ = N₂) (a b : ℤ),
        kloostermanSum N₁ (a : ZMod N₁) (b : ZMod N₁) = kloostermanSum N₂ (a : ZMod N₂) (b : ZMod N₂) := by
      intro N₁ N₂ _ _ heq a b; subst heq; rfl
    rw [hsubst _ _ hmod_eq]
    have ha1 : -(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) = (d_s : ℤ) * (-(ε * ((f₁ * m₁ : ℕ) : ℤ))) := by push_cast; ring
    have hb1 : -(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) = (d_s : ℤ) * (-(ε * ((f₂ * m₂ : ℕ) : ℤ))) := by push_cast; ring
    rw [ha1, hb1]
    exact kloostermanSum_mul_common hd_s _ _
  simp_rw [hkl_pull, ← mul_assoc]
  have hpull_tot :
      (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        A₁ (m₁ : ℝ) * (((Nat.totient (d_s * (c * q')) : ℝ) / (Nat.totient (c * q') : ℝ)) : ℂ) *
          kloostermanSum (c * q')
            ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * q'))
            ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * q'))) =
      (∑ b ∈ d_s.divisors, if b ∣ c * q' then (totientRatioCoeff d_s b : ℂ) else 0) *
      ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, A₁ (m₁ : ℝ) *
        kloostermanSum (c * q')
          ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * q'))
          ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * q')) := by
    have htot := congrArg (fun r : ℝ => (r : ℂ)) (totient_mul_div_eq_sum hd_s hcq_pos)
    rw [Complex.ofReal_sum] at htot
    have htot' : (((Nat.totient (d_s * (c * q')) : ℝ) / (Nat.totient (c * q') : ℝ)) : ℂ) =
        ∑ b ∈ d_s.divisors, if b ∣ c * q' then (totientRatioCoeff d_s b : ℂ) else 0 := by
      rw [← Complex.ofReal_div, htot]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [← htot', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => by push_cast; ring
  have hrew_mul : (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      A₁ (m₁ : ℝ) * (((Nat.totient (d_s * c * q') : ℝ) / (Nat.totient (c * q') : ℝ)) : ℂ) *
        kloostermanSum (c * q')
          ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * q'))
          ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * q'))) =
      ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        A₁ (m₁ : ℝ) * (((Nat.totient (d_s * (c * q')) : ℝ) / (Nat.totient (c * q') : ℝ)) : ℂ) *
          kloostermanSum (c * q')
            ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * q'))
            ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * q')) := by
    refine Finset.sum_congr rfl fun m₁ _ => by rw [mul_assoc d_s c q']
  rw [hrew_mul, hpull_tot, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hbcq : b ∣ c * q'
  · rw [ite_eq_left hbcq, ite_eq_left hbcq]
    refine congrArg (_ * ·) ?_
    rw [kloosterman_m1_poisson hM (hA1_sm.of_le (by norm_num)) hA1_supp hε hf₁ hf1_lt hf₂ hm₂]
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left (c * q') hf₁
    have hcqR_pos : (0 : ℝ) < ((c * q' : ℕ) : ℝ) := Nat.cast_pos.mpr hcq_pos
    have hF_int_summ : Summable (fun r₁ : ℤ => ‖𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ))‖) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨(fourier_c4_summable_nat hM hKA (inv_ne_zero hcqR_pos.ne') hA1_sm hA1_supp hA1_bd).congr fun n => by
          rw [show ((c * q' : ℕ) : ℝ)⁻¹ * (n : ℝ) = (((n : ℤ) : ℝ) / ((c * q' : ℕ) : ℝ)) by push_cast; ring],
        (fourier_c4_summable_nat hM hKA (neg_ne_zero.mpr (inv_ne_zero hcqR_pos.ne')) hA1_sm hA1_supp hA1_bd).congr fun n => by
          rw [show -((c * q' : ℕ) : ℝ)⁻¹ * (n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) / ((c * q' : ℕ) : ℝ) by push_cast; ring]⟩
    have hstd1 : ∀ (R : ℕ) [NeZero R] (x : ZMod R), ‖ZMod.stdAddChar x‖ = 1 := fun R _ x =>
      (ZMod.toCircle x).norm_coe
    have hexp1 : ∀ r : ℝ, ‖Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))‖ = 1 := fun r => by
      rw [Complex.norm_exp, show (2 * ↑Real.pi * Complex.I * (r : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero]
    have hterm_r1_summ (d_g : ℕ) (_hdg : d_g ∈ g.divisors) :
        Summable (fun r₁ : ℤ =>
          if hr₁ : r₁ = 0 then (0 : ℂ) else
          if hdiv : (g : ℤ) ∣ r₁ ∧ (r₁ / (g : ℤ)).natAbs.Coprime (c * q' / g) then
            𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ)) *
            if hd : d_g ∣ g ∧ d_g.Coprime (c * q' / g) ∧ (g / d_g) ∣ f₂ * m₂ then
              let R := (r₁ / ((g / d_g : ℕ) : ℤ)).natAbs
              have : NeZero R := ⟨by
                have hhg_r : ((g / d_g : ℕ) : ℤ) ∣ r₁ := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd.1)) hdiv.1
                intro h0; have hq0 := Int.natAbs_eq_zero.mp h0
                have := Int.mul_ediv_cancel' hhg_r; rw [hq0, mul_zero] at this; exact hr₁ this.symm⟩
              ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
                ZMod.stdAddChar
                  ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * r₁.sign : ℤ) : ZMod R) *
                    (((c * q') / g : ℕ) : ZMod R)⁻¹) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  (((-((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((r₁ : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
            else 0
          else 0) := by
      refine Summable.of_norm_bounded (g := fun r₁ : ℤ => ((g / d_g : ℕ) : ℝ) * ‖𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ))‖)
        (hF_int_summ.mul_left _) fun r₁ => ?_
      split_ifs with hr₁ hdiv hd
      · simp; positivity
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, hstd1, hexp1, mul_one, mul_one, Complex.norm_natCast]
        have hμ := norm_moebius_C_le_one d_g
        calc ‖𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ))‖ * (‖((ArithmeticFunction.moebius d_g : ℤ) : ℂ)‖ * ((g / d_g : ℕ) : ℝ))
            ≤ ‖𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ))‖ * (1 * ((g / d_g : ℕ) : ℝ)) := by gcongr
          _ = _ := by ring
      · simp; positivity
      · simp; positivity
    have hswap_d :
        (∑' r₁ : ℤ, if hr₁ : r₁ = 0 then (0 : ℂ) else
          if hdiv : (g : ℤ) ∣ r₁ ∧ (r₁ / (g : ℤ)).natAbs.Coprime (c * q' / g) then
            𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ)) *
            ∑ d_g ∈ g.divisors,
              if hd : d_g ∣ g ∧ d_g.Coprime (c * q' / g) ∧ (g / d_g) ∣ f₂ * m₂ then
                let R := (r₁ / ((g / d_g : ℕ) : ℤ)).natAbs
                have : NeZero R := ⟨by
                  have hhg_r : ((g / d_g : ℕ) : ℤ) ∣ r₁ := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd.1)) hdiv.1
                  intro h0; have hq0 := Int.natAbs_eq_zero.mp h0
                  have := Int.mul_ediv_cancel' hhg_r; rw [hq0, mul_zero] at this; exact hr₁ this.symm⟩
                ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
                  ZMod.stdAddChar
                    ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * r₁.sign : ℤ) : ZMod R) *
                      (((c * q') / g : ℕ) : ZMod R)⁻¹) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    (((-((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((r₁ : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
              else 0
          else 0) =
        ∑ d_g ∈ g.divisors, ∑' r₁ : ℤ,
          if hr₁ : r₁ = 0 then (0 : ℂ) else
          if hdiv : (g : ℤ) ∣ r₁ ∧ (r₁ / (g : ℤ)).natAbs.Coprime (c * q' / g) then
            𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ)) *
            if hd : d_g ∣ g ∧ d_g.Coprime (c * q' / g) ∧ (g / d_g) ∣ f₂ * m₂ then
              let R := (r₁ / ((g / d_g : ℕ) : ℤ)).natAbs
              have : NeZero R := ⟨by
                have hhg_r : ((g / d_g : ℕ) : ℤ) ∣ r₁ := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd.1)) hdiv.1
                intro h0; have hq0 := Int.natAbs_eq_zero.mp h0
                have := Int.mul_ediv_cancel' hhg_r; rw [hq0, mul_zero] at this; exact hr₁ this.symm⟩
              ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
                ZMod.stdAddChar
                  ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * r₁.sign : ℤ) : ZMod R) *
                    (((c * q') / g : ℕ) : ZMod R)⁻¹) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  (((-((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((r₁ : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
            else 0
          else 0 := by
      rw [← Summable.tsum_finsetSum hterm_r1_summ]
      refine tsum_congr fun r₁ => ?_
      split_ifs with hr₁ hdiv
      · rw [Finset.sum_const_zero]
      · rw [Finset.mul_sum]
      · rw [Finset.sum_const_zero]
    rw [hswap_d]
    refine Finset.sum_congr rfl fun d_g hdg => ?_
    set h_g := g / d_g
    have hdg_dvd : d_g ∣ g := (Nat.mem_divisors.mp hdg).1
    have hdg_pos : 1 ≤ d_g := Nat.pos_of_mem_divisors hdg
    have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg_pos hdg_dvd) hdg_pos
    have hdg_hg : d_g * h_g = g := Nat.mul_div_cancel' hdg_dvd
    by_cases hhg_dvd : h_g ∣ f₂ * m₂
    · rw [ite_eq_left hhg_dvd]
      have hpos_neg : ∀ F_z : ℤ → ℂ, F_z 0 = 0 → Summable (fun z => ‖F_z z‖) →
          (∑' r₁ : ℤ, F_z r₁) = (∑' n : ℕ, F_z (n : ℤ)) + (∑' n : ℕ, F_z (-(n : ℤ))) := by
        intro F_z h0 hsn
        let fP : ℤ → ℂ := fun z => if (0 : ℤ) ≤ z then F_z z else 0
        let fN : ℤ → ℂ := fun z => if ¬ (0 : ℤ) ≤ z then F_z z else 0
        have hsP : Summable fP := Summable.of_norm_bounded hsn fun z => by
          dsimp only [fP]; split_ifs <;> simp
        have hsN : Summable fN := Summable.of_norm_bounded hsn fun z => by
          dsimp only [fN]; split_ifs <;> simp
        have hsplit : (∑' z : ℤ, F_z z) = (∑' z : ℤ, fP z) + (∑' z : ℤ, fN z) := by
          rw [← hsP.tsum_add hsN]
          exact tsum_congr fun z => by dsimp only [fP, fN]; split_ifs <;> simp
        have hP : (∑' z : ℤ, fP z) = ∑' n : ℕ, F_z (n : ℤ) := by
          have hsupp : Function.support fP ⊆ Set.range (fun n : ℕ => (n : ℤ)) := fun z hz => by
            dsimp only [Function.mem_support, fP] at hz
            have hge : 0 ≤ z := by by_contra hn; exact hz (ite_eq_right hn)
            exact ⟨z.toNat, Int.toNat_of_nonneg hge⟩
          rw [← Nat.cast_injective.tsum_eq hsupp]
          exact tsum_congr fun n => by dsimp only [fP]; exact ite_eq_left (Int.natCast_nonneg n)
        have hN : (∑' z : ℤ, fN z) = ∑' n : ℕ, F_z (-(n : ℤ)) := by
          have hinjN : Function.Injective (fun n : ℕ => -(n : ℤ)) := fun a b h => Int.ofNat.inj (neg_injective h)
          have hsupp : Function.support fN ⊆ Set.range (fun n : ℕ => -(n : ℤ)) := fun z hz => by
            dsimp only [Function.mem_support, fN] at hz
            have hlt : z < 0 := not_le.mp (by by_contra hn; exact hz (ite_eq_right (not_not.mpr hn)))
            exact ⟨(-z).toNat, by dsimp; rw [Int.toNat_of_nonneg (by omega), neg_neg]⟩
          rw [← hinjN.tsum_eq hsupp]
          refine tsum_congr fun n => ?_
          dsimp only [fN]
          rcases n with _ | n
          · simp [h0]
          · exact ite_eq_left (by omega)
        rw [hsplit, hP, hN]
      let F_r1 (r₁ : ℤ) : ℂ :=
        if hr₁ : r₁ = 0 then (0 : ℂ) else
        if hdiv : (g : ℤ) ∣ r₁ ∧ (r₁ / (g : ℤ)).natAbs.Coprime (c * q' / g) then
          𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ)) *
          if hd : d_g ∣ g ∧ d_g.Coprime (c * q' / g) ∧ h_g ∣ f₂ * m₂ then
            let R := (r₁ / (h_g : ℤ)).natAbs
            have : NeZero R := ⟨by
              have hhg_r : (h_g : ℤ) ∣ r₁ := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hd.1)) hdiv.1
              intro h0; have hq0 := Int.natAbs_eq_zero.mp h0
              have := Int.mul_ediv_cancel' hhg_r; rw [hq0, mul_zero] at this; exact hr₁ this.symm⟩
            ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
              ZMod.stdAddChar
                ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * r₁.sign : ℤ) : ZMod R) *
                  (((c * q') / g : ℕ) : ZMod R)⁻¹) *
              Complex.exp (2 * ↑Real.pi * Complex.I *
                (((-((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((r₁ : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
          else 0
        else 0
      have hterm_norm_summ : Summable (fun r₁ : ℤ => ‖F_r1 r₁‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₁ => ?_) (hF_int_summ.mul_left ((h_g : ℕ) : ℝ))
        dsimp only [F_r1]
        split_ifs with hr₁ hdiv hd
        · simp; positivity
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, hstd1, hexp1, mul_one, mul_one, Complex.norm_natCast]
          have hμ := norm_moebius_C_le_one d_g
          calc ‖𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ))‖ * (‖((ArithmeticFunction.moebius d_g : ℤ) : ℂ)‖ * (h_g : ℝ))
              ≤ ‖𝓕 A₁ ((r₁ : ℝ) / ((c * q' : ℕ) : ℝ))‖ * (1 * (h_g : ℝ)) := by gcongr
            _ = _ := by ring
        · simp; positivity
        · simp; positivity
      change (∑' r₁ : ℤ, F_r1 r₁) = _
      rw [hpos_neg F_r1 (by simp [F_r1]) hterm_norm_summ]
      rw [tsum_congr (fun n : ℕ => congrArg F_r1 (one_mul (n : ℤ)).symm),
        tsum_congr (fun n : ℕ => congrArg F_r1 (neg_one_mul (n : ℤ)).symm)]
      have h1 := m1_r1_half_reindex (c := c) (q' := q') (f₁ := f₁) (A₁ := A₁) hg_pos hdg_dvd hdg_pos hhg_dvd (Or.inl rfl)
      have h2 := m1_r1_half_reindex (c := c) (q' := q') (f₁ := f₁) (A₁ := A₁) hg_pos hdg_dvd hdg_pos hhg_dvd (Or.inr rfl)
      dsimp only [F_r1]
      rw [h1, h2]
      have hpair : ({(1 : ℤ), -1} : Finset ℤ) = insert 1 {-1} := rfl
      rw [hpair, Finset.sum_insert (by decide), Finset.sum_singleton, mul_add]
      refine congrArg₂ (· + ·)
        (congrArg (_ * ·) (tsum_congr fun R => by
          split_ifs
          · rw [show -((1 : ℤ) : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) =
              -((1 : ℤ) : ℝ) * (f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ) by ring]
          · rfl))
        (congrArg (_ * ·) (tsum_congr fun R => by
          split_ifs
          · rw [show -((-1 : ℤ) : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) =
              -((-1 : ℤ) : ℝ) * (f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ) by ring]
          · rfl))
    · rw [ite_eq_right hhg_dvd]
      rw [tsum_congr fun r₁ => ?_, tsum_zero]
      split_ifs with hr1 hdiv hd
      · rfl
      · exact absurd hd.2.2 hhg_dvd
      · rw [mul_zero]
      · rfl
  · rw [ite_eq_right hbcq, ite_eq_right hbcq, zero_mul]

/-- Step 1 of `innerModeSum_reindex`: applies `m1_kloosterman_reindex`, partitions by `g = gcd f₁ (c q')`,
and pulls `∑' R` outside `(f₂, m₂)`. -/
private theorem innerModeSum_step1 {d_s c : ℕ} {ε : ℤ} {F M Q' d u ξ t_M : ℝ}
    {Φ W : ℝ → ℂ} (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hε : |ε| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (h4F : 4 * F ≤ Q') (hFM : F * M ≤ Q')
    (hd : 0 < d) (hu_lo : d / 4 * Real.exp (-8) ≤ u) (hu_hi : u ≤ 4 * d * Real.exp 8)
    (hξ : |ξ| ≤ prodXiMax)
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_sm : ContDiff ℝ 4 W) (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    {KW : ℝ} (hKW : 0 ≤ KW) (hW_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) :
    let Qset' : Finset ℕ := (Finset.Icc 1 ⌊5 * Q'⌋₊).filter (fun q' => 3 / 4 * Q' ≤ (q' : ℝ))
    let A₁ (f₁ : ℕ) : ℝ → ℂ := fun x =>
      conj (W x) * R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * (x / M)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((((ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ) * x : ℝ) : ℂ))
    innerModeSum d_s c ε F M Q' d u ξ t_M Φ W =
      ∑ q' ∈ Qset', ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ d_g ∈ g.divisors,
        ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g ∣ f₁),
          if b ∣ c * q' ∧ Nat.gcd f₁ (c * q') = g then
            (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ q' f₁ g d_g σ R
          else 0 := by
  intro Qset' A₁
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := deriv_A1_c4_bound
  have hQ'_pos : 0 < Q' := by linarith
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hε1 : |(ε : ℝ)| = 1 := by rw [← Int.cast_abs, hε, Int.cast_one]
  let Ψ₀ : ℝ → ℂ := fun τ =>
    if 0 < τ then (prodPsi τ : ℂ) * Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
    else 0
  let Φ_tw (f₂ : ℕ) : ℂ := Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))
  let W_tw (m₂ : ℕ) : ℂ := W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))
  have hA1_props (f₁ : ℕ) (hf₁_supp : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F)) :
      ContDiff ℝ 4 (A₁ f₁) ∧ (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ f₁ x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (A₁ f₁) x‖ ≤ C_A1 * KW * M ^ (-(k : ℤ))) := by
    have hs1_lo : 1 / 2 ≤ (f₁ : ℝ) / F := (le_div_iff₀ hF_pos).mpr (by linarith [hf₁_supp.1])
    have hs1_hi : (f₁ : ℝ) / F ≤ 2 := (div_le_iff₀ hF_pos).mpr hf₁_supp.2
    have hβ_bd : |(ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ| * M ≤ 12 * Real.exp 8 := by
      rw [abs_mul, abs_mul, abs_mul, hε1, one_mul, abs_of_pos (by linarith : 0 < (f₁ : ℝ) / F),
        abs_of_pos (by positivity : 0 < F / ((c : ℝ) * Q'))]
      have hFM_div : F * M / ((c : ℝ) * Q') ≤ 1 :=
        (div_le_one (by positivity)).mpr (hFM.trans (le_mul_of_one_le_left hQ'_pos.le (Nat.one_le_cast.mpr hc)))
      calc ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * |ξ| * M
          = ((f₁ : ℝ) / F) * (F * M / ((c : ℝ) * Q')) * |ξ| := by ring
        _ ≤ 2 * 1 * prodXiMax := mul_le_mul (mul_le_mul hs1_hi hFM_div (by positivity) (by norm_num)) hξ (abs_nonneg _) (by norm_num)
        _ ≤ 12 * Real.exp 8 := by unfold prodXiMax; linarith [Real.exp_pos 8]
    exact hCA1 hM_pos hKW hd hu_lo hu_hi hs1_lo hs1_hi hβ_bd hW_sm hW_supp hW_bd
  unfold innerModeSum
  refine Finset.sum_congr rfl fun q' hq' => ?_
  have hq'm := Finset.mem_filter.mp hq'
  have hq'_pos : 1 ≤ q' := (Finset.mem_Icc.mp hq'm.1).1
  have hne : c * d_s * q' ≠ 0 := (Nat.mul_pos (Nat.mul_pos hc hd_s) hq'_pos).ne'
  have : NeZero (c * d_s * q') := ⟨hne⟩
  rw [dite_eq_left hne]
  -- Move `m₁` inside `(f₂, m₂)`.
  have hmove_m1 :
      Ψ₀ ((q' : ℝ) / Q') * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
        (∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ_tw f₂ * W_tw m₂ *
            R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
            kloostermanSum (c * d_s * q')
              ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
              ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))) =
      ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊,
        Ψ₀ ((q' : ℝ) / Q') * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) * conj (Φ (f₁ : ℝ)) *
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            Φ_tw f₂ * W_tw m₂ *
              ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                A₁ f₁ (m₁ : ℝ) * kloostermanSum (c * d_s * q')
                  ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
                  ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => ?_
    dsimp only [A₁]
    rw [show ((ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ) * (m₁ : ℝ) =
      (ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ by field_simp [hM_pos.ne']]; ring
  change Ψ₀ ((q' : ℝ) / Q') * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
    (∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ_tw f₂ * W_tw m₂ *
        R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
        kloostermanSum (c * d_s * q')
          ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
          ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))) = _
  rw [hmove_m1]
  -- Swap `f₁` to outermost on RHS and collapse `g = Nat.gcd f₁ (c * q')`.
  have hrhs_swap :
      (∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ d_g ∈ g.divisors,
        ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g ∣ f₁),
          if b ∣ c * q' ∧ Nat.gcd f₁ (c * q') = g then
            (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ q' f₁ g d_g σ R
          else 0) =
      ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ b ∈ d_s.divisors, if b ∣ c * q' then
        let g := Nat.gcd f₁ (c * q')
        ∑ d_g ∈ g.divisors,
          (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
          conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
          ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ q' f₁ g d_g σ R
      else 0 := by
    symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.sum_filter]
    have h1 (g : ℕ) :
        (∑ d_g ∈ g.divisors, ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          if g ∣ f₁ then if b ∣ c * q' ∧ Nat.gcd f₁ (c * q') = g then
            (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ q' f₁ g d_g σ R
          else 0 else 0) =
        ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, if Nat.gcd f₁ (c * q') = g then if b ∣ c * q' then
          ∑ d_g ∈ g.divisors,
            (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ q' f₁ g d_g σ R
        else 0 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      by_cases hgcd : Nat.gcd f₁ (c * q') = g
      · have hgf1 : g ∣ f₁ := by rw [← hgcd]; exact Nat.gcd_dvd_left _ _
        by_cases hbc : b ∣ c * q' <;> simp [hgcd, hgf1, hbc]
      · simp [hgcd]
    refine (Finset.sum_congr rfl fun g _ => h1 g).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f₁ hf₁ => ?_
    have hmem_g : Nat.gcd f₁ (c * q') ∈ Finset.Icc 1 ⌊2 * F⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hf₁).1,
        (Nat.gcd_le_left _ (Finset.mem_Icc.mp hf₁).1).trans (Finset.mem_Icc.mp hf₁).2⟩
    rw [Finset.sum_ite_eq (Finset.Icc 1 ⌊2 * F⌋₊) (Nat.gcd f₁ (c * q')), ite_eq_left hmem_g]
  rw [hrhs_swap]
  refine Finset.sum_congr rfl fun f₁ hf₁ => ?_
  by_cases hf₁_supp : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F)
  · have hf1_lt : f₁ < c * q' := by
      have h1 : (f₁ : ℝ) ≤ 2 * F := hf₁_supp.2
      have h2 : 3 / 4 * Q' ≤ (q' : ℝ) := hq'm.2
      have h3 : (q' : ℝ) ≤ ((c * q' : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left q' hc
      exact_mod_cast (show (f₁ : ℝ) < ((c * q' : ℕ) : ℝ) by linarith)
    obtain ⟨hsm4, hsupp, hbd⟩ := hA1_props f₁ hf₁_supp
    set g := Nat.gcd f₁ (c * q')
    have hm1_eq : ∀ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∀ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, A₁ f₁ (m₁ : ℝ) * kloostermanSum (c * d_s * q')
            ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
            ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))) =
          ∑ b ∈ d_s.divisors, if b ∣ c * q' then
            (totientRatioCoeff d_s b : ℂ) *
            ∑ d_g ∈ g.divisors,
              let h_g := g / d_g
              if h_g ∣ f₂ * m₂ then
                ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
                ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑' R : ℕ,
                    if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime ((c * q') / g) then
                      have : NeZero R := ⟨by omega⟩
                      𝓕 (A₁ f₁) ((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
                      ZMod.stdAddChar
                        ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                          (((c * q') / g : ℕ) : ZMod R)⁻¹) *
                      Complex.exp (2 * ↑Real.pi * Complex.I *
                        (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
                    else 0
              else 0
          else 0 := fun f₂ hf₂ m₂ hm₂ =>
      m1_kloosterman_reindex hd_s hc hq'_pos (Finset.mem_Icc.mp hf₁).1
        (Finset.mem_Icc.mp hf₂).1 (Finset.mem_Icc.mp hm₂).1 hε hM_pos (by positivity) hQ'_pos hf1_lt hsm4 hsupp hbd
    rw [Finset.sum_congr rfl fun f₂ hf₂ => Finset.sum_congr rfl fun m₂ hm₂ => by rw [hm1_eq f₂ hf₂ m₂ hm₂]]
    -- Pull `∑ b, ∑ d_g, ∑ σ, ∑' R` outside `∑ f₂, ∑ m₂`!
    rw [Finset.mul_sum]
    have hb_out (f₂ : ℕ) :
        (Ψ₀ ((q' : ℝ) / Q') * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) * conj (Φ (f₁ : ℝ)) *
          ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, Φ_tw f₂ * W_tw m₂ *
            ∑ b ∈ d_s.divisors, if b ∣ c * q' then
              (totientRatioCoeff d_s b : ℂ) *
              ∑ d_g ∈ g.divisors, if g / d_g ∣ f₂ * m₂ then
                ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
                ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ,
                  if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g) then
                    have : NeZero R := ⟨by omega⟩
                    𝓕 (A₁ f₁) ((σ : ℝ) * ((g / d_g : ℕ) : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
                    ZMod.stdAddChar
                      ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                        (((c * q') / g : ℕ) : ZMod R)⁻¹) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((g / d_g : ℕ) : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ))
                  else 0
              else 0
            else 0) =
        ∑ b ∈ d_s.divisors, if b ∣ c * q' then
          ∑ d_g ∈ g.divisors,
            (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * ((g / d_g : ℕ) : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              ∑' R : ℕ, if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g) then
                have : NeZero R := ⟨by omega⟩
                if g / d_g ∣ f₂ * m₂ then
                  Φ_tw f₂ * W_tw m₂ *
                  (Ψ₀ ((q' : ℝ) / Q') *
                    𝓕 (A₁ f₁) ((σ : ℝ) * ((g / d_g : ℕ) : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((g / d_g : ℕ) : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ)) *
                    ZMod.stdAddChar
                      ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                        (((c * q') / g : ℕ) : ZMod R)⁻¹))
                else 0
              else 0
        else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbc : b ∣ c * q'
      · simp only [ite_eq_left hbc]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d_g _ => ?_
        symm; rw [Finset.sum_comm]; symm
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        by_cases hdvd : g / d_g ∣ f₂ * m₂
        · simp only [ite_eq_left hdvd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [← tsum_mul_left]
          refine tsum_congr fun R => by split_ifs <;> ring
        · simp [hdvd]
      · simp [hbc]
    rw [Finset.sum_congr rfl (fun f₂ _ => hb_out f₂), Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hbc : b ∣ c * q'
    · simp only [ite_eq_left hbc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d_g hdg => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ_ne : (σ : ℝ) ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
        rcases hσ with rfl | rfl <;> norm_num
      have hhg_pos : 1 ≤ g / d_g := Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hf₁).1)
        (Nat.mem_divisors.mp hdg).1) (Nat.pos_of_mem_divisors hdg)
      have hcqR_pos : (0 : ℝ) < ((c * q' : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hc hq'_pos)
      have hα_ne : (σ : ℝ) * ((g / d_g : ℕ) : ℝ) / ((c * q' : ℕ) : ℝ) ≠ 0 :=
        div_ne_zero (mul_ne_zero hσ_ne (Nat.cast_pos.mpr hhg_pos).ne') hcqR_pos.ne'
      have hbase := fourier_c4_summable_nat hM_pos (by positivity) hα_ne hsm4 hsupp hbd
      have hs_f2m2 (f₂ m₂ : ℕ) :
          Summable (fun R : ℕ =>
            if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g) then
              have : NeZero R := ⟨by omega⟩
              if g / d_g ∣ f₂ * m₂ then
                Φ_tw f₂ * W_tw m₂ *
                (Ψ₀ ((q' : ℝ) / Q') *
                  𝓕 (A₁ f₁) ((σ : ℝ) * ((g / d_g : ℕ) : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((g / d_g : ℕ) : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ)) *
                  ZMod.stdAddChar
                    ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                      (((c * q') / g : ℕ) : ZMod R)⁻¹))
              else 0
            else 0) := by
        refine Summable.of_norm_bounded (g := fun R : ℕ =>
            (‖Φ_tw f₂ * W_tw m₂‖ * ‖Ψ₀ ((q' : ℝ) / Q')‖) *
              ‖𝓕 (A₁ f₁) (((σ : ℝ) * ((g / d_g : ℕ) : ℝ) / ((c * q' : ℕ) : ℝ)) * (R : ℝ))‖)
          (hbase.mul_left _) fun R => ?_
        split_ifs with hR hdvd
        · have : NeZero R := ⟨by omega⟩
          have hstd (x : ZMod R) : ‖ZMod.stdAddChar x‖ = 1 := (ZMod.toCircle x).norm_coe
          have hexp (r : ℝ) : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
            rw [Complex.norm_exp, show (2 * ↑Real.pi * Complex.I * (r : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero]
          simp_rw [norm_mul]
          rw [hstd, hexp, mul_one, mul_one]
          exact le_of_eq (by rw [show (σ : ℝ) * ((g / d_g : ℕ) : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ) =
            (σ : ℝ) * ((g / d_g : ℕ) : ℝ) / ((c * q' : ℕ) : ℝ) * (R : ℝ) by ring]; ring)
        · simp; positivity
        · simp; positivity
      have hswap_m2 (f₂ : ℕ) :
          (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑' R : ℕ,
            if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g) then
              have : NeZero R := ⟨by omega⟩
              if g / d_g ∣ f₂ * m₂ then
                Φ_tw f₂ * W_tw m₂ *
                (Ψ₀ ((q' : ℝ) / Q') *
                  𝓕 (A₁ f₁) ((σ : ℝ) * ((g / d_g : ℕ) : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((g / d_g : ℕ) : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ)) *
                  ZMod.stdAddChar
                    ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                      (((c * q') / g : ℕ) : ZMod R)⁻¹))
              else 0
            else 0) =
          ∑' R : ℕ, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g) then
              have : NeZero R := ⟨by omega⟩
              if g / d_g ∣ f₂ * m₂ then
                Φ_tw f₂ * W_tw m₂ *
                (Ψ₀ ((q' : ℝ) / Q') *
                  𝓕 (A₁ f₁) ((σ : ℝ) * ((g / d_g : ℕ) : ℝ) * (R : ℝ) / ((c * q' : ℕ) : ℝ)) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / (((g / d_g : ℕ) : ℝ) * (R : ℝ) * ((c * q' : ℕ) : ℝ))) : ℝ) : ℂ)) *
                  ZMod.stdAddChar
                    ((((((f₂ * m₂) / (g / d_g) : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                      (((c * q') / g : ℕ) : ZMod R)⁻¹))
              else 0
            else 0 := (Summable.tsum_finsetSum fun m₂ _ => hs_f2m2 f₂ m₂).symm
      rw [Finset.sum_congr rfl (fun f₂ _ => hswap_m2 f₂),
        ← Summable.tsum_finsetSum (fun f₂ _ => summable_sum fun m₂ _ => hs_f2m2 f₂ m₂)]
      refine tsum_congr fun R => ?_
      unfold modeQTerm
      by_cases hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * q' / g)
      · simp only [dite_eq_left hR]; rfl
      · simp only [dite_eq_right hR, Finset.sum_const_zero]
    · simp [hbc]
  · have h0 : Φ (f₁ : ℝ) = 0 := hΦ_supp _ hf₁_supp
    simp [h0]

/-- Complete arithmetic reindexing of `innerModeSum` into `modeRTerm` via `lcm_div_gcd_spec` and Möbius `a`. -/
theorem innerModeSum_reindex {d_s c : ℕ} {ε : ℤ} {F M Q' d u ξ t_M : ℝ}
    {Φ W : ℝ → ℂ} (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hε : |ε| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (h4F : 4 * F ≤ Q') (hFM : F * M ≤ Q')
    (hd : 0 < d) (hu_lo : d / 4 * Real.exp (-8) ≤ u) (hu_hi : u ≤ 4 * d * Real.exp 8)
    (hξ : |ξ| ≤ prodXiMax)
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_sm : ContDiff ℝ 4 W) (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    {KW : ℝ} (hKW : 0 ≤ KW) (hW_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) :
    let A₁ (f₁ : ℕ) : ℝ → ℂ := fun x =>
      conj (W x) * R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * (x / M)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((((ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ) * x : ℝ) : ℂ))
    innerModeSum d_s c ε F M Q' d u ξ t_M Φ W =
      ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ d_g ∈ g.divisors,
        let h_g := g / d_g
        let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
        let c₀ := (c * L_c) / g
        ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
          ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
            if (f₁ / g).Coprime c₀ then
              (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
              conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
              ((ArithmeticFunction.moebius a : ℤ) : ℂ) *
              ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R
            else 0 := by
  intro A₁
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := deriv_A1_c4_bound
  set Qset' : Finset ℕ := (Finset.Icc 1 ⌊5 * Q'⌋₊).filter (fun q' => 3 / 4 * Q' ≤ (q' : ℝ))
  have hQ'_pos : 0 < Q' := by linarith
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hε1 : |(ε : ℝ)| = 1 := by rw [← Int.cast_abs, hε, Int.cast_one]
  let Ψ₀ : ℝ → ℂ := fun τ =>
    if 0 < τ then (prodPsi τ : ℂ) * Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
    else 0
  let Φ_tw (f₂ : ℕ) : ℂ := Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))
  let W_tw (m₂ : ℕ) : ℂ := W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))
  have hΨ0_zero (τ : ℝ) (hτ : τ ∉ Set.Icc (3 / 4 : ℝ) 5) : Ψ₀ τ = 0 := by
    unfold Ψ₀; split_ifs with h0
    · rw [prodPsi_eq_zero hτ, Complex.ofReal_zero, zero_mul]
    · rfl
  have hA1_props (f₁ : ℕ) (hf₁_supp : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F)) :
      ContDiff ℝ 4 (A₁ f₁) ∧ (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ f₁ x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (A₁ f₁) x‖ ≤ C_A1 * KW * M ^ (-(k : ℤ))) := by
    have hs1_lo : 1 / 2 ≤ (f₁ : ℝ) / F := (le_div_iff₀ hF_pos).mpr (by linarith [hf₁_supp.1])
    have hs1_hi : (f₁ : ℝ) / F ≤ 2 := (div_le_iff₀ hF_pos).mpr hf₁_supp.2
    have hβ_bd : |(ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ| * M ≤ 12 * Real.exp 8 := by
      rw [abs_mul, abs_mul, abs_mul, hε1, one_mul, abs_of_pos (by linarith : 0 < (f₁ : ℝ) / F),
        abs_of_pos (by positivity : 0 < F / ((c : ℝ) * Q'))]
      have hFM_div : F * M / ((c : ℝ) * Q') ≤ 1 :=
        (div_le_one (by positivity)).mpr (hFM.trans (le_mul_of_one_le_left hQ'_pos.le (Nat.one_le_cast.mpr hc)))
      calc ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * |ξ| * M
          = ((f₁ : ℝ) / F) * (F * M / ((c : ℝ) * Q')) * |ξ| := by ring
        _ ≤ 2 * 1 * prodXiMax := mul_le_mul (mul_le_mul hs1_hi hFM_div (by positivity) (by norm_num)) hξ (abs_nonneg _) (by norm_num)
        _ ≤ 12 * Real.exp 8 := by unfold prodXiMax; linarith [Real.exp_pos 8]
    exact hCA1 hM_pos hKW hd hu_lo hu_hi hs1_lo hs1_hi hβ_bd hW_sm hW_supp hW_bd
  rw [innerModeSum_step1 hd_s hc hε hF hM hQ' h4F hFM hd hu_lo hu_hi hξ hΦ_supp hW_sm hW_supp hKW hW_bd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d_g hdg => ?_
  rw [Finset.sum_comm]
  set h_g := g / d_g
  set L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
  set c₀ := (c * L_c) / g
  have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
  have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
  have hdg_dvd : d_g ∣ g := (Nat.mem_divisors.mp hdg).1
  have hdg_pos : 1 ≤ d_g := Nat.pos_of_mem_divisors hdg
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg_pos hdg_dvd) hdg_pos
  -- Swap `∑ a` inside `∑ f₁` on RHS.
  have hrhs_f1_out :
      (∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
        ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
          if (f₁ / g).Coprime c₀ then
            (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
            ((ArithmeticFunction.moebius a : ℤ) : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R
          else 0) =
      ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g ∣ f₁),
        if (f₁ / g).Coprime c₀ then
          (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
          conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
          ∑ a ∈ (f₁ / g).divisors, ((ArithmeticFunction.moebius a : ℤ) : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R
        else 0 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f₁ hf₁ => ?_
    by_cases hgf1 : g ∣ f₁
    · rw [ite_eq_left hgf1]
      have hf1g_pos : 0 < f₁ / g := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hf₁).1 hgf1) hg_pos
      have hf1g_le : f₁ / g ≤ ⌊2 * F / (g : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (Nat.cast_pos.mpr hg_pos)]
        have hmul : ((f₁ / g : ℕ) : ℝ) * (g : ℝ) = (f₁ : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hgf1)
        rw [hmul]; exact (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf₁).2
      by_cases hcop0 : (f₁ / g).Coprime c₀
      · rw [ite_eq_left hcop0, Finset.mul_sum]
        have hsub : (f₁ / g).divisors ⊆ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊ := fun a ha =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, (Nat.le_of_dvd hf1g_pos (Nat.mem_divisors.mp ha).1).trans hf1g_le⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have hga_dvd : g * a ∣ f₁ := by
            rw [← Nat.mul_div_cancel' hgf1]; exact Nat.mul_dvd_mul_left g (Nat.mem_divisors.mp ha).1
          rw [ite_eq_left hga_dvd, ite_eq_left hcop0]; ring
        · intro a _ hnot
          have hga_not : ¬ (g * a ∣ f₁) := fun hga => hnot <|
            Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hg_pos).mp (by rwa [Nat.mul_div_cancel' hgf1]), hf1g_pos.ne'⟩
          rw [ite_eq_right hga_not]
      · rw [ite_eq_right hcop0]
        refine Finset.sum_eq_zero fun a _ => by split_ifs <;> simp
    · rw [ite_eq_right hgf1]
      refine Finset.sum_eq_zero fun a _ => by
        rw [ite_eq_right (fun h => hgf1 (dvd_trans (dvd_mul_right g a) h))]
  rw [hrhs_f1_out]
  refine Finset.sum_congr rfl fun f₁ hf₁ => ?_
  have hf1m := Finset.mem_filter.mp hf₁
  have hf1_pos : 1 ≤ f₁ := (Finset.mem_Icc.mp hf1m.1).1
  have hgf1 : g ∣ f₁ := hf1m.2
  by_cases hf₁_supp : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F)
  · obtain ⟨hLc_pos, hc0_pos, _, hcL_eq, _, _, hiff_Lc, hiff_gcd, _⟩ :=
      lcm_div_gcd_spec hb_pos hg_pos hc hgf1 hdg_dvd
    obtain ⟨hsm4, hsupp, hbd⟩ := hA1_props f₁ hf₁_supp
    have hcLq_div (q₁ : ℕ) : (c * (L_c * q₁)) / g = c₀ * q₁ := by
      rw [← mul_assoc, hcL_eq, mul_assoc, Nat.mul_div_cancel_left _ hg_pos]
    -- Reindex `q' = L_c * q₁` (`q₁ ∈ Icc 1 ⌊5 Q' / L_c⌋₊`)!
    have hq'_to_q1 :
        (∑ q' ∈ Qset', if b ∣ c * q' ∧ Nat.gcd f₁ (c * q') = g then
            (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ q' f₁ g d_g σ R
          else 0) =
        if (f₁ / g).Coprime c₀ then
          (totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
          conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
          ∑ q₁ ∈ Finset.Icc 1 ⌊5 * (Q' / (L_c : ℝ))⌋₊,
            (if (f₁ / g).Coprime q₁ then (1 : ℂ) else 0) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ (L_c * q₁) f₁ g d_g σ R
        else 0 := by
      by_cases hcop0 : (f₁ / g).Coprime c₀
      · rw [ite_eq_left hcop0, Finset.mul_sum]
        refine Finset.sum_bij_ne_zero (fun q' _ _ => q' / L_c) ?_ ?_ ?_ ?_
        · intro q' hq' hne0
          have hcond : b ∣ c * q' ∧ Nat.gcd f₁ (c * q') = g := by by_contra hc'; exact hne0 (ite_eq_right hc')
          have hLc_dvd : L_c ∣ q' := (hiff_Lc q').mp ⟨hcond.1, by rw [← hcond.2]; exact Nat.gcd_dvd_right _ _⟩
          have hq'm := Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1
          refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq'm.1 hLc_dvd) hLc_pos, Nat.le_floor ?_⟩
          rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hLc_pos)]
          have hmul : ((q' / L_c : ℕ) : ℝ) * (L_c : ℝ) = (q' : ℝ) := by
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hLc_dvd)
          rw [hmul]; exact (Nat.le_floor_iff (by positivity)).mp hq'm.2
        · intro q₁' _ hne₁ q₂' _ hne₂ heq
          have h1 : b ∣ c * q₁' ∧ Nat.gcd f₁ (c * q₁') = g := by by_contra hc'; exact hne₁ (ite_eq_right hc')
          have h2 : b ∣ c * q₂' ∧ Nat.gcd f₁ (c * q₂') = g := by by_contra hc'; exact hne₂ (ite_eq_right hc')
          have hd1 : L_c ∣ q₁' := (hiff_Lc q₁').mp ⟨h1.1, by rw [← h1.2]; exact Nat.gcd_dvd_right _ _⟩
          have hd2 : L_c ∣ q₂' := (hiff_Lc q₂').mp ⟨h2.1, by rw [← h2.2]; exact Nat.gcd_dvd_right _ _⟩
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        · intro q₁ hq₁ hne0
          have hq₁m := Finset.mem_Icc.mp hq₁
          have hcop1 : (f₁ / g).Coprime q₁ := by by_contra hc'; exact hne0 (by simp [hc'])
          have hτ_lo : 3 / 4 * Q' ≤ ((L_c * q₁ : ℕ) : ℝ) := by
            by_contra hlt; push Not at hlt; apply hne0
            have hΨ0 : Ψ₀ (((L_c * q₁ : ℕ) : ℝ) / Q') = 0 :=
              hΨ0_zero _ fun hm => not_lt.mpr ((le_div_iff₀ hQ'_pos).mp hm.1) hlt
            have hQ0 (σ : ℤ) (R : ℕ) : modeQTerm c F M Q' t_M Φ W A₁ (L_c * q₁) f₁ g d_g σ R = 0 := by
              unfold modeQTerm
              split_ifs with hR
              · refine Finset.sum_eq_zero fun f₂ _ => Finset.sum_eq_zero fun m₂ _ => ?_
                split_ifs; · exact by change _ * (Ψ₀ _ * _ * _ * _) = 0; rw [hΨ0]; ring
                · rfl
              · rfl
            simp [hQ0]
          have hmem : L_c * q₁ ∈ Qset' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hLc_pos hq₁m.1, Nat.le_floor ?_⟩, hτ_lo⟩
            have h1 : (q₁ : ℝ) ≤ 5 * (Q' / (L_c : ℝ)) := (Nat.le_floor_iff (by positivity)).mp hq₁m.2
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L_c)
            rw [mul_comm (5 : ℝ), ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hLc_pos).ne'] at h2
            push_cast; linarith
          refine ⟨L_c * q₁, hmem, ?_, Nat.mul_div_cancel_left q₁ hLc_pos⟩
          intro h0; apply hne0
          have hcond : b ∣ c * (L_c * q₁) ∧ Nat.gcd f₁ (c * (L_c * q₁)) = g :=
            ⟨((hiff_Lc (L_c * q₁)).mpr (dvd_mul_right L_c q₁)).1, (hiff_gcd q₁).mpr ⟨hcop0, hcop1⟩⟩
          rw [ite_eq_left hcond] at h0; rw [ite_eq_left hcop1, one_mul]; exact h0
        · intro q' _ hne0
          have hcond : b ∣ c * q' ∧ Nat.gcd f₁ (c * q') = g := by by_contra hc'; exact hne0 (ite_eq_right hc')
          have hLc_dvd : L_c ∣ q' := (hiff_Lc q').mp ⟨hcond.1, by rw [← hcond.2]; exact Nat.gcd_dvd_right _ _⟩
          have hq'_eq : L_c * (q' / L_c) = q' := Nat.mul_div_cancel' hLc_dvd
          have hcop1 : (f₁ / g).Coprime (q' / L_c) := ((hiff_gcd (q' / L_c)).mp (by rw [hq'_eq]; exact hcond.2)).2
          rw [ite_eq_left hcond, ite_eq_left hcop1, one_mul, hq'_eq]
      · rw [ite_eq_right hcop0]
        refine Finset.sum_eq_zero fun q' _ => ?_
        have hnot : ¬ (b ∣ c * q' ∧ Nat.gcd f₁ (c * q') = g) := fun ⟨hbc, hgcd⟩ => by
          have hLc_dvd : L_c ∣ q' := (hiff_Lc q').mp ⟨hbc, by rw [← hgcd]; exact Nat.gcd_dvd_right _ _⟩
          exact hcop0 ((hiff_gcd (q' / L_c)).mp (by rw [Nat.mul_div_cancel' hLc_dvd]; exact hgcd)).1
        rw [ite_eq_right hnot]
    rw [hq'_to_q1]
    by_cases hcop0 : (f₁ / g).Coprime c₀
    · rw [ite_eq_left hcop0, ite_eq_left hcop0]
      congr 1
      have hf1g_pos : 0 < f₁ / g := Nat.div_pos (Nat.le_of_dvd hf1_pos hgf1) hg_pos
      have hmoeb (q₁ : ℕ) : (if (f₁ / g).Coprime q₁ then (1 : ℂ) else 0) =
          ∑ a ∈ (f₁ / g).divisors, if a ∣ q₁ then ((ArithmeticFunction.moebius a : ℤ) : ℂ) else 0 := by
        simpa [Nat.coprime_comm] using (sum_moebius_divisors_coprime_C q₁ (f₁ / g) hf1g_pos).symm
      simp_rw [hmoeb, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_dvd : a ∣ f₁ / g := (Nat.mem_divisors.mp ha).1
      have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
      set T₀ := Q' / ((L_c * a : ℕ) : ℝ)
      have hT₀_pos : 0 < T₀ := div_pos hQ'_pos (Nat.cast_pos.mpr (Nat.mul_pos hLc_pos ha_pos))
      -- Helper equality: `modeQTerm` at `q' = L_c * (a * t)` equals the single-`t` summand of `modeRTerm`!
      have hq_to_t_term (t : ℕ) (σ : ℤ) (R : ℕ) :
          modeQTerm c F M Q' t_M Φ W A₁ (L_c * (a * t)) f₁ g d_g σ R =
            if hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime c₀ ∧ R.Coprime a ∧ t.Coprime R then
              have : NeZero R := ⟨by omega⟩
              let ξ₁ := (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')
              ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                if h_g ∣ f₂ * m₂ then
                  let Φ_rec := -(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q')
                  Φ_tw f₂ * W_tw m₂ *
                  (Ψ₀ ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / ((t : ℝ) / T₀) : ℝ) : ℂ)) *
                    ZMod.stdAddChar
                      (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                        (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹))
                else 0
            else 0 := by
        unfold modeQTerm
        have hcop_iff : (1 ≤ R ∧ d_g ∣ R ∧ R.Coprime (c * (L_c * (a * t)) / g)) ↔
            (1 ≤ R ∧ d_g ∣ R ∧ R.Coprime c₀ ∧ R.Coprime a ∧ t.Coprime R) := by
          rw [hcLq_div (a * t)]
          simp only [Nat.coprime_mul_iff_right, Nat.coprime_comm (m := t) (n := R)]
        by_cases hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime c₀ ∧ R.Coprime a ∧ t.Coprime R
        · rw [dite_eq_left (hcop_iff.mpr hR), dite_eq_left hR]
          have : NeZero R := ⟨by omega⟩
          refine Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          by_cases hdvd : h_g ∣ f₂ * m₂
          · rw [ite_eq_left hdvd, ite_eq_left hdvd]
            have hτ_eq : (((L_c * (a * t) : ℕ) : ℝ) / Q') = (t : ℝ) / T₀ := by
              unfold T₀; push_cast; field_simp [hQ'_pos.ne', (Nat.cast_pos.mpr hLc_pos).ne', (Nat.cast_pos.mpr ha_pos).ne']
            have hcq_eq : ((c * (L_c * (a * t)) : ℕ) : ℝ) = ((c : ℝ) * Q') * ((t : ℝ) / T₀) := by
              unfold T₀; push_cast; field_simp [hQ'_pos.ne', (Nat.cast_pos.mpr hLc_pos).ne', (Nat.cast_pos.mpr ha_pos).ne']
            have hf1_eq : f₁ / g = a * (f₁ / (g * a)) := by
              rw [← Nat.div_div_eq_div_mul]; exact (Nat.mul_div_cancel' ha_dvd).symm
            have hstd' : ZMod.stdAddChar
                ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                  (((c * (L_c * (a * t))) / g : ℕ) : ZMod R)⁻¹) =
                ZMod.stdAddChar
                  (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                    (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹) := by
              rw [hcLq_div (a * t), hf1_eq]
              exact congrArg ZMod.stdAddChar (zmod_cancel_a_inv (M₁ := (f₂ * m₂) / h_g) (M₂ := f₁ / (g * a)) (σ := σ)
                hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2)
            rw [hτ_eq, hcq_eq, hstd']
            rw [show (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q' * ((t : ℝ) / T₀)) =
                (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q') / ((t : ℝ) / T₀) by ring,
              show -(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * ((c : ℝ) * Q' * ((t : ℝ) / T₀))) =
                -(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀) by ring]
          · rw [ite_eq_right hdvd, ite_eq_right hdvd]
        · rw [dite_eq_right (fun h => hR (hcop_iff.mp h)), dite_eq_right hR]
      -- Reindex `q₁ = a * t` (`t ∈ Icc 1 ⌊5 * T₀⌋₊`).
      have hq1_to_t :
          (∑ q₁ ∈ Finset.Icc 1 ⌊5 * (Q' / (L_c : ℝ))⌋₊,
            (if a ∣ q₁ then ((ArithmeticFunction.moebius a : ℤ) : ℂ) else 0) *
            ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ (L_c * q₁) f₁ g d_g σ R) =
          ((ArithmeticFunction.moebius a : ℤ) : ℂ) *
          ∑ t ∈ Finset.Icc 1 ⌊5 * T₀⌋₊, ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
            ∑' R : ℕ, modeQTerm c F M Q' t_M Φ W A₁ (L_c * (a * t)) f₁ g d_g σ R := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij_ne_zero (fun q₁ _ _ => q₁ / a) ?_ ?_ ?_ ?_
        · intro q₁ hq₁ hne0
          have haq : a ∣ q₁ := by by_contra hn; exact hne0 (by simp [hn])
          have hq₁m := Finset.mem_Icc.mp hq₁
          refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq₁m.1 haq) ha_pos, Nat.le_floor ?_⟩
          have hmul : ((q₁ / a : ℕ) : ℝ) * (a : ℝ) = (q₁ : ℝ) := by
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' haq)
          have hT0_eq : 5 * T₀ = 5 * (Q' / (L_c : ℝ)) / (a : ℝ) := by unfold T₀; push_cast; ring
          rw [hT0_eq, le_div_iff₀ (Nat.cast_pos.mpr ha_pos), hmul]
          exact (Nat.le_floor_iff (by positivity)).mp hq₁m.2
        · intro q₁ _ hne₁ q₂ _ hne₂ heq
          have h1 : a ∣ q₁ := by by_contra hn; exact hne₁ (by simp [hn])
          have h2 : a ∣ q₂ := by by_contra hn; exact hne₂ (by simp [hn])
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        · intro t ht hne0
          have htm := Finset.mem_Icc.mp ht
          have hmem : a * t ∈ Finset.Icc 1 ⌊5 * (Q' / (L_c : ℝ))⌋₊ := by
            refine Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos htm.1, Nat.le_floor ?_⟩
            have h1 : (t : ℝ) ≤ 5 * T₀ := (Nat.le_floor_iff (by positivity)).mp htm.2
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg a)
            have hT0_eq : (a : ℝ) * (5 * T₀) = 5 * (Q' / (L_c : ℝ)) := by
              unfold T₀; push_cast
              field_simp [(Nat.cast_pos.mpr ha_pos).ne', (Nat.cast_pos.mpr hLc_pos).ne']
            push_cast; linarith
          refine ⟨a * t, hmem, ?_, Nat.mul_div_cancel_left t ha_pos⟩
          intro h0; apply hne0; rw [ite_eq_left (dvd_mul_right a t)] at h0; exact h0
        · intro q₁ _ hne0
          have haq : a ∣ q₁ := by by_contra hn; exact hne0 (by simp [hn])
          rw [ite_eq_left haq, Nat.mul_div_cancel' haq]
      rw [hq1_to_t]
      refine congrArg (_ * ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ_ne : (σ : ℝ) ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
        rcases hσ with rfl | rfl <;> norm_num
      have hs_t (t : ℕ) (ht : t ∈ Finset.Icc 1 ⌊5 * T₀⌋₊) :
          Summable (fun R : ℕ => modeQTerm c F M Q' t_M Φ W A₁ (L_c * (a * t)) f₁ g d_g σ R) := by
        have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hcqR_pos : (0 : ℝ) < ((c * (L_c * (a * t)) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hc (Nat.mul_pos hLc_pos (Nat.mul_pos ha_pos ht_pos)))
        have hα_ne : (σ : ℝ) * (h_g : ℝ) / ((c * (L_c * (a * t)) : ℕ) : ℝ) ≠ 0 :=
          div_ne_zero (mul_ne_zero hσ_ne (Nat.cast_pos.mpr hhg_pos).ne') hcqR_pos.ne'
        have hbase := fourier_c4_summable_nat hM_pos (by positivity) hα_ne hsm4 hsupp hbd
        set B_t : ℝ := (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖Φ_tw f₂ * W_tw m₂‖) *
          ‖Ψ₀ (((L_c * (a * t) : ℕ) : ℝ) / Q')‖
        refine Summable.of_norm_bounded (g := fun R : ℕ =>
            B_t * ‖𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) / ((c * (L_c * (a * t)) : ℕ) : ℝ)) * (R : ℝ))‖)
          (hbase.mul_left _) fun R => ?_
        unfold modeQTerm
        split_ifs with hR
        · have : NeZero R := ⟨by omega⟩
          refine (norm_sum_le _ _).trans ?_
          have hpt (f₂ : ℕ) :
              ‖∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_g ∣ f₂ * m₂ then
                Φ_tw f₂ * W_tw m₂ * (Ψ₀ (((L_c * (a * t) : ℕ) : ℝ) / Q') *
                  𝓕 (A₁ f₁) ((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c * (L_c * (a * t)) : ℕ) : ℝ)) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * ((c * (L_c * (a * t)) : ℕ) : ℝ))) : ℝ) : ℂ)) *
                  ZMod.stdAddChar
                    ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * σ : ℤ) : ZMod R) *
                      (((c * (L_c * (a * t))) / g : ℕ) : ZMod R)⁻¹)) else 0‖ ≤
              (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖Φ_tw f₂ * W_tw m₂‖) *
                (‖Ψ₀ (((L_c * (a * t) : ℕ) : ℝ) / Q')‖ *
                  ‖𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) / ((c * (L_c * (a * t)) : ℕ) : ℝ)) * (R : ℝ))‖) := by
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun m₂ _ => ?_
            by_cases hdvd : h_g ∣ f₂ * m₂
            · rw [ite_eq_left hdvd]
              have hstd (x : ZMod R) : ‖ZMod.stdAddChar x‖ = 1 := (ZMod.toCircle x).norm_coe
              have hexp (r : ℝ) : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
                rw [Complex.norm_exp, show (2 * ↑Real.pi * Complex.I * (r : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero]
              simp_rw [norm_mul]
              rw [hstd, hexp, mul_one, mul_one]
              exact le_of_eq (by
                rw [show (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c * (L_c * (a * t)) : ℕ) : ℝ) =
                  (σ : ℝ) * (h_g : ℝ) / ((c * (L_c * (a * t)) : ℕ) : ℝ) * (R : ℝ) by ring])
            · rw [ite_eq_right hdvd, norm_zero]; positivity
          calc (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, _)
              ≤ ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖Φ_tw f₂ * W_tw m₂‖) *
                  (‖Ψ₀ (((L_c * (a * t) : ℕ) : ℝ) / Q')‖ *
                    ‖𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) / ((c * (L_c * (a * t)) : ℕ) : ℝ)) * (R : ℝ))‖) :=
                Finset.sum_le_sum fun f₂ _ => hpt f₂
            _ = _ := by rw [← Finset.sum_mul]; unfold B_t; ring
        · simp; positivity
      rw [← Summable.tsum_finsetSum hs_t]
      refine tsum_congr fun R => ?_
      simp_rw [hq_to_t_term]
      unfold modeRTerm
      by_cases hR : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime c₀ ∧ R.Coprime a
      · rw [dite_eq_left hR]
        have : NeZero R := ⟨by omega⟩
        have hstep_t :
            (∑ t ∈ Finset.Icc 1 ⌊5 * T₀⌋₊,
              if hRt : 1 ≤ R ∧ d_g ∣ R ∧ R.Coprime c₀ ∧ R.Coprime a ∧ t.Coprime R then
                ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                  if h_g ∣ f₂ * m₂ then
                    Φ_tw f₂ * W_tw m₂ *
                    (Ψ₀ ((t : ℝ) / T₀) *
                      𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')) / ((t : ℝ) / T₀)) *
                      Complex.exp (2 * ↑Real.pi * Complex.I *
                        (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
                      ZMod.stdAddChar
                        (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                          (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹))
                  else 0
              else 0) =
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                if h_g ∣ f₂ * m₂ then
                  Φ_tw f₂ * W_tw m₂ *
                  (Ψ₀ ((t : ℝ) / T₀) *
                    𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')) / ((t : ℝ) / T₀)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
                    ZMod.stdAddChar
                      (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                        (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹))
                else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t.Coprime R
          · rw [dite_eq_left ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, ht⟩, ite_eq_left ht]
          · rw [dite_eq_right (fun h => ht h.2.2.2.2), ite_eq_right ht]
        rw [hstep_t, Finset.sum_comm]
        refine Finset.sum_congr rfl fun f₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        by_cases hdvd : h_g ∣ f₂ * m₂
        · simp only [ite_eq_left hdvd, ite_eq_left (show g / d_g ∣ f₂ * m₂ from hdvd), Finset.mul_sum]; rfl
        · simp only [ite_eq_right hdvd, ite_eq_right (show ¬ g / d_g ∣ f₂ * m₂ from hdvd), Finset.sum_const_zero]
      · rw [dite_eq_right hR]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [dite_eq_right (fun h => hR ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]
    · rw [ite_eq_right hcop0, ite_eq_right hcop0]
  · have h0 : Φ (f₁ : ℝ) = 0 := hΦ_supp _ hf₁_supp
    simp [h0]

/-- Summability of `modeRTerm` in `R : ℕ` (used to split `∑' R` into Range 1 and Range 2). -/
theorem modeRTerm_summable {c g d_g L_c c₀ a f₁ : ℕ} {σ : ℤ} {F M Q' t_M K_A : ℝ}
    {Φ W : ℝ → ℂ} {A₁ : ℕ → ℝ → ℂ}
    (hc : 1 ≤ c) (hg : 1 ≤ g) (hdg : d_g ∣ g) (hLc : 1 ≤ L_c) (ha : 1 ≤ a) (hσ : |σ| = 1)
    (hM : 0 < M) (hQ' : 0 < Q') (hKA : 0 ≤ K_A)
    (hA1_sm : ContDiff ℝ 4 (A₁ f₁)) (hA1_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ f₁ x = 0)
    (hA1_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (A₁ f₁) x‖ ≤ K_A * M ^ (-(k : ℤ))) :
    Summable (modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ) := by
  set h_g := g / d_g
  set T₀ := Q' / ((L_c * a : ℕ) : ℝ)
  have hd_pos : 1 ≤ d_g := Nat.pos_of_dvd_of_pos hdg hg
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg hdg) hd_pos
  have hT₀_pos : 0 < T₀ := div_pos hQ' (Nat.cast_pos.mpr (Nat.mul_pos hLc ha))
  have hσ_ne : (σ : ℝ) ≠ 0 := by
    have : |(σ : ℝ)| = 1 := by rw [← Int.cast_abs, hσ, Int.cast_one]
    intro h; rw [h, abs_zero] at this; norm_num at this
  let Ψ₀ : ℝ → ℂ := fun τ =>
    if 0 < τ then (prodPsi τ : ℂ) * Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
    else 0
  let Φ_tw (f₂ : ℕ) : ℂ := Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))
  let W_tw (m₂ : ℕ) : ℂ := W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))
  have hdom_summ : Summable (fun R : ℕ =>
      ∑ t ∈ Finset.Icc 1 ⌊5 * T₀⌋₊,
        ((∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖Φ_tw f₂ * W_tw m₂‖) * ‖Ψ₀ ((t : ℝ) / T₀)‖) *
          ‖𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) / ((c : ℝ) * Q' * ((t : ℝ) / T₀))) * (R : ℝ))‖) := by
    refine summable_sum fun t ht => ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
    have hα_ne : (σ : ℝ) * (h_g : ℝ) / ((c : ℝ) * Q' * ((t : ℝ) / T₀)) ≠ 0 :=
      div_ne_zero (mul_ne_zero hσ_ne (Nat.cast_pos.mpr hhg_pos).ne') (by positivity)
    exact (fourier_c4_summable_nat hM hKA hα_ne hA1_sm hA1_supp hA1_bd).mul_left _
  refine Summable.of_norm_bounded hdom_summ fun R => ?_
  unfold modeRTerm
  split_ifs with hR
  · have : NeZero R := ⟨by omega⟩
    refine (norm_sum_le _ _).trans ?_
    have hpt (f₂ : ℕ) :
        ‖∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_g ∣ f₂ * m₂ then
          Φ_tw f₂ * W_tw m₂ * ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
            Ψ₀ ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')) / ((t : ℝ) / T₀)) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
            ZMod.stdAddChar
              (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹) else 0‖ ≤
        (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖Φ_tw f₂ * W_tw m₂‖) *
          ∑ t ∈ Finset.Icc 1 ⌊5 * T₀⌋₊, ‖Ψ₀ ((t : ℝ) / T₀)‖ *
            ‖𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) / ((c : ℝ) * Q' * ((t : ℝ) / T₀))) * (R : ℝ))‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m₂ _ => ?_
      by_cases hdvd : h_g ∣ f₂ * m₂
      · rw [ite_eq_left hdvd, norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _).trans ?_
        refine Finset.sum_le_sum fun t _ => ?_
        have hstd (x : ZMod R) : ‖ZMod.stdAddChar x‖ = 1 := (ZMod.toCircle x).norm_coe
        have hexp (r : ℝ) : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
          rw [Complex.norm_exp, show (2 * ↑Real.pi * Complex.I * (r : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero]
        rw [norm_mul, norm_mul, norm_mul, hstd, hexp, mul_one, mul_one]
        exact le_of_eq (by
          rw [show (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q') / ((t : ℝ) / T₀) =
            (σ : ℝ) * (h_g : ℝ) / ((c : ℝ) * Q' * ((t : ℝ) / T₀)) * (R : ℝ) by ring])
      · rw [ite_eq_right hdvd, norm_zero]
        exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
    calc (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, _)
        ≤ ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖Φ_tw f₂ * W_tw m₂‖) *
            ∑ t ∈ Finset.Icc 1 ⌊5 * T₀⌋₊, ‖Ψ₀ ((t : ℝ) / T₀)‖ *
              ‖𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) / ((c : ℝ) * Q' * ((t : ℝ) / T₀))) * (R : ℝ))‖ :=
          Finset.sum_le_sum fun f₂ _ => hpt f₂
      _ = (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖Φ_tw f₂ * W_tw m₂‖) *
            ∑ t ∈ Finset.Icc 1 ⌊5 * T₀⌋₊, ‖Ψ₀ ((t : ℝ) / T₀)‖ *
              ‖𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) / ((c : ℝ) * Q' * ((t : ℝ) / T₀))) * (R : ℝ))‖ :=
          (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  · rw [norm_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)

end Bfi47Spec.Watt
end
