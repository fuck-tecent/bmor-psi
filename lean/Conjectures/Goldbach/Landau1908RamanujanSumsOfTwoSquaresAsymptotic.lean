import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.Landau1908RamanujanSumsOfTwoSquaresAsymptotic.Dirichlet

open scoped BigOperators Topology
open Filter Set MeasureTheory
open Conjectures.Goldbach.Landau1908Dirichlet

namespace Conjectures.Goldbach.Landau1908Ramanujan_aux

/-! ### Part 4: Karamata Tauberian theorem for α = 1/2 -/

private lemma summable_bVal_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => bVal n / (n : ℝ) ^ s) := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  refine Summable.of_norm_bounded hsum fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg s)]
  by_cases hn : n = 0
  · subst hn
    simp only [bVal_zero, abs_zero, zero_div]
    exact inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) s)
  · have hpos : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) s
    rw [div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (bVal_abs_le_one n) (inv_nonneg.mpr hpos.le)

private lemma bVal_div_rpow_eq_exp (n : ℕ) (σ : ℝ) :
    (bVal n / (n : ℝ)) * Real.exp (-σ * Real.log (n : ℝ)) =
      bVal n / (n : ℝ) ^ (1 + σ) := by
  by_cases hn : n = 0
  · subst hn; simp [bVal_zero]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_def_of_pos hpos, mul_comm (Real.log (n : ℝ)) σ,
      neg_mul, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', hpos.ne']

private noncomputable def Lsum (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, (bVal n / (n : ℝ)) * Real.exp (-σ * Real.log (n : ℝ)) *
    f (Real.exp (-σ * Real.log (n : ℝ)))

private noncomputable def Ihalf (f : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * f (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ))

private lemma exp_neg_mul_log_mem_Icc {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-σ * Real.log (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  nlinarith

private lemma summable_Lsum_term {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ M) :
    Summable (fun n : ℕ =>
      (bVal n / (n : ℝ)) * Real.exp (-σ * Real.log (n : ℝ)) *
        f (Real.exp (-σ * Real.log (n : ℝ)))) := by
  have hbase : Summable (fun n : ℕ => M * (bVal n / (n : ℝ) ^ (1 + σ))) :=
    (summable_bVal_div_rpow (by linarith : 1 < 1 + σ)).mul_left M
  refine Summable.of_norm_bounded hbase fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [bVal_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [bVal_div_rpow_eq_exp, Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ bVal n / (n : ℝ) ^ (1 + σ) :=
      div_nonneg (bVal_nonneg n) (Real.rpow_nonneg n.cast_nonneg _)
    rw [abs_of_nonneg hnn]
    have hbd := hf _ (exp_neg_mul_log_mem_Icc hσ hn1)
    nlinarith

private lemma Lsum_mono {σ : ℝ} (hσ : 0 < σ) {f g : ℝ → ℝ} {Mf Mg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ Mf)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ Mg)
    (hle : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ g y) :
    Lsum σ f ≤ Lsum σ g := by
  refine (summable_Lsum_term hσ hMf hf).tsum_le_tsum (fun n => ?_) (summable_Lsum_term hσ hMg hg)
  by_cases hn : n = 0
  · subst hn; simp [bVal_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnn : 0 ≤ (bVal n / (n : ℝ)) * Real.exp (-σ * Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg (bVal_nonneg n) n.cast_nonneg) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (hle _ (exp_neg_mul_log_mem_Icc hσ hn1)) hnn

private lemma Lsum_pow {σ : ℝ} (_hσ : 0 < σ) (k : ℕ) :
    Lsum σ (fun y => y ^ k) = Bdir (1 + ((k + 1 : ℕ) : ℝ) * σ) := by
  unfold Lsum Bdir
  congr 1 with n
  by_cases hn : n = 0
  · subst hn; simp [bVal_zero]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    dsimp only
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    have hexp : -σ * Real.log (n : ℝ) + (k : ℝ) * (-σ * Real.log (n : ℝ)) =
        -(((k + 1 : ℕ) : ℝ) * σ) * Real.log (n : ℝ) := by
      push_cast; ring
    rw [hexp, bVal_div_rpow_eq_exp]

private lemma integrableOn_gamma_half :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
  have h := Real.GammaIntegral_convergent (s := (1 / 2 : ℝ)) (by norm_num)
  have heq : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  simpa only [heq] using h

private lemma integrableOn_Ihalf_of_bounded {f : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hm : Measurable f) (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ M) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * f (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ)))
      (Set.Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun u : ℝ => M * (Real.exp (-u) * u ^ (-(1 / 2 : ℝ)))) (Set.Ioi (0 : ℝ)) :=
    integrableOn_gamma_half.const_mul M
  refine hdom.mono' ?_ ?_
  · have hm1 : Measurable (fun u : ℝ => Real.exp (-u)) := Real.continuous_exp.measurable.comp measurable_neg
    have hm2 : Measurable (fun u : ℝ => f (Real.exp (-u))) := hm.comp hm1
    have hm3 : Measurable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) := measurable_id.pow_const _
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hy : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    have hbd := hf _ hy
    have heu : 0 ≤ Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _)
    nlinarith

private lemma Ihalf_mono {f g : ℝ → ℝ} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ Mf)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ Mg)
    (hle : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ g y) :
    Ihalf f ≤ Ihalf g := by
  refine MeasureTheory.setIntegral_mono_on
    (integrableOn_Ihalf_of_bounded hMf hmf hf)
    (integrableOn_Ihalf_of_bounded hMg hmg hg)
    measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := hu
  have hy : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have he : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hr : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle _ hy) he) hr

private lemma Ihalf_pow (k : ℕ) :
    Ihalf (fun y => y ^ k) = (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) * Real.sqrt Real.pi := by
  unfold Ihalf
  have hr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hstep :
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (Real.exp (-u)) ^ k * u ^ (-(1 / 2 : ℝ))) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have h1 : -u + (k : ℝ) * -u = -(((k + 1 : ℕ) : ℝ) * u) := by push_cast; ring
    have h2 : -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 := by norm_num
    rw [h1, h2, mul_comm]
  rw [hstep, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr, Real.Gamma_one_half_eq]
  congr 1
  rw [one_div, Real.inv_rpow hr.le, ← Real.sqrt_eq_rpow, one_div]

private lemma Ihalf_const (c : ℝ) : Ihalf (fun _ => c) = c * Real.sqrt Real.pi := by
  have h1 : Ihalf (fun _ => (1 : ℝ)) = Real.sqrt Real.pi := by
    simpa only [pow_zero, Nat.zero_add, Nat.cast_one, Real.sqrt_one, div_one, one_mul] using Ihalf_pow 0
  unfold Ihalf
  have hpull : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * c * u ^ (-(1 / 2 : ℝ))) =
      c * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (1 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [hpull]
  simpa [Ihalf] using congrArg (fun z => c * z) h1

private lemma tendsto_sqrt_mul_Lsum_pow (k : ℕ) :
    Filter.Tendsto (fun σ : ℝ => Real.sqrt σ * Lsum σ (fun y => y ^ k))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (landauK * Ihalf (fun y => y ^ k))) := by
  have hr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmap : Filter.Tendsto (fun σ : ℝ => 1 + ((k + 1 : ℕ) : ℝ) * σ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun σ : ℝ => 1 + ((k + 1 : ℕ) : ℝ) * σ) := by fun_prop
      have h0 := hc.tendsto 0
      simpa only [mul_zero, add_zero] using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_Ioi] at hσ ⊢
      nlinarith
  have hcomp := tendsto_sqrt_sub_one_mul_Bdir.comp hmap
  have hscaled := hcomp.const_mul (1 / Real.sqrt ((k + 1 : ℕ) : ℝ))
  have hlim : (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) * (Real.sqrt Real.pi * landauK) =
      landauK * Ihalf (fun y => y ^ k) := by
    rw [Ihalf_pow]; ring
  rw [hlim] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  simp only [Function.comp_apply]
  rw [Lsum_pow hσ0 k]
  have hsub : 1 + ((k + 1 : ℕ) : ℝ) * σ - 1 = ((k + 1 : ℕ) : ℝ) * σ := by ring
  rw [hsub, Real.sqrt_mul hr.le]
  have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hsq]

private lemma Lsum_poly {σ : ℝ} (hσ : 0 < σ) (p : Polynomial ℝ) :
    Lsum σ (fun y => p.eval y) = ∑ k ∈ p.support, p.coeff k * Lsum σ (fun y => y ^ k) := by
  unfold Lsum
  have hterm : ∀ n : ℕ,
      (bVal n / (n : ℝ)) * Real.exp (-σ * Real.log (n : ℝ)) *
          p.eval (Real.exp (-σ * Real.log (n : ℝ))) =
        ∑ k ∈ p.support, p.coeff k *
          ((bVal n / (n : ℝ)) * Real.exp (-σ * Real.log (n : ℝ)) *
            (Real.exp (-σ * Real.log (n : ℝ))) ^ k) := by
    intro n
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm]
  have hs : ∀ k ∈ p.support, Summable (fun n : ℕ =>
      p.coeff k * ((bVal n / (n : ℝ)) * Real.exp (-σ * Real.log (n : ℝ)) *
        (Real.exp (-σ * Real.log (n : ℝ))) ^ k)) := by
    intro k _
    refine (summable_Lsum_term hσ (f := fun y : ℝ => y ^ k) (M := 1) zero_le_one fun y hy => ?_).mul_left (p.coeff k)
    rw [abs_of_nonneg (pow_nonneg hy.1 k)]
    exact pow_le_one₀ hy.1 hy.2
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tsum_mul_left]

private lemma setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) :
    (∫ u in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Set.Ioi (0 : ℝ), f i u := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c t hc ih =>
      have hfc := hf c (Finset.mem_cons_self c t)
      have hf' : ∀ i ∈ t, IntegrableOn (f i) (Set.Ioi (0 : ℝ)) :=
        fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hft : IntegrableOn (fun u => ∑ i ∈ t, f i u) (Set.Ioi (0 : ℝ)) := by
        clear ih hfc hf hc
        induction t using Finset.cons_induction with
        | empty => simp
        | cons d u hd ihu =>
            have h1 := hf' d (Finset.mem_cons_self d u)
            have h2 := ihu fun i hi => hf' i (Finset.mem_cons_of_mem hi)
            exact (h1.add h2).congr_fun (fun x _ => by simp only [Pi.add_apply, Finset.sum_cons]) measurableSet_Ioi
      have hstep : (∫ u in Set.Ioi (0 : ℝ), (f c u + ∑ i ∈ t, f i u)) =
          (∫ u in Set.Ioi (0 : ℝ), f c u) + ∫ u in Set.Ioi (0 : ℝ), ∑ i ∈ t, f i u :=
        MeasureTheory.integral_add hfc hft
      rw [Finset.sum_cons hc, ← ih fun i hi => hf i (Finset.mem_cons_of_mem hi), ← hstep]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => Finset.sum_cons hc

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons c t hc ih =>
      have h1 := hf c (Finset.mem_cons_self c t)
      have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hsum := h1.add h2
      rw [Finset.sum_cons hc]
      refine hsum.congr fun x => (Finset.sum_cons (f := fun i => f i x) hc).symm

private lemma Ihalf_poly (p : Polynomial ℝ) :
    Ihalf (fun y => p.eval y) = ∑ k ∈ p.support, p.coeff k * Ihalf (fun y => y ^ k) := by
  unfold Ihalf
  have hterm : ∀ u : ℝ,
      Real.exp (-u) * p.eval (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ)) =
        ∑ k ∈ p.support, p.coeff k *
          (Real.exp (-u) * (Real.exp (-u)) ^ k * u ^ (-(1 / 2 : ℝ))) := by
    intro u
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm]
  have hi : ∀ k ∈ p.support, IntegrableOn (fun u : ℝ =>
      p.coeff k * (Real.exp (-u) * (Real.exp (-u)) ^ k * u ^ (-(1 / 2 : ℝ)))) (Set.Ioi (0 : ℝ)) := by
    intro k _
    refine (integrableOn_Ihalf_of_bounded (f := fun y : ℝ => y ^ k) (M := 1) zero_le_one
      (measurable_id.pow_const k) fun y hy => ?_).const_mul (p.coeff k)
    rw [abs_of_nonneg (pow_nonneg hy.1 k)]
    exact pow_le_one₀ hy.1 hy.2
  rw [setIntegral_finset_sum_Ioi p.support _ hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MeasureTheory.integral_const_mul]

private lemma tendsto_sqrt_mul_Lsum_poly (p : Polynomial ℝ) :
    Filter.Tendsto (fun σ : ℝ => Real.sqrt σ * Lsum σ (fun y => p.eval y))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (landauK * Ihalf (fun y => p.eval y))) := by
  have hsum : Filter.Tendsto
      (fun σ : ℝ => ∑ k ∈ p.support, p.coeff k * (Real.sqrt σ * Lsum σ (fun y => y ^ k)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∑ k ∈ p.support, p.coeff k * (landauK * Ihalf (fun y => y ^ k)))) :=
    tendsto_finset_sum_real p.support
      (fun k σ => p.coeff k * (Real.sqrt σ * Lsum σ (fun y => y ^ k)))
      (fun k => p.coeff k * (landauK * Ihalf (fun y => y ^ k)))
      fun k _ => (tendsto_sqrt_mul_Lsum_pow k).const_mul (p.coeff k)
  have hlim : (∑ k ∈ p.support, p.coeff k * (landauK * Ihalf (fun y => y ^ k))) =
      landauK * Ihalf (fun y => p.eval y) := by
    rw [Ihalf_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [Lsum_poly hσ p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private noncomputable def gK (y : ℝ) : ℝ :=
  if Real.exp (-1) ≤ y then y⁻¹ else 0

private lemma measurable_gK : Measurable gK := by
  unfold gK
  exact Measurable.ite (measurableSet_Ici) measurable_inv measurable_const

private lemma abs_gK_le (y : ℝ) : |gK y| ≤ Real.exp 1 := by
  unfold gK
  split_ifs with h
  · have hc : 0 < Real.exp (-1) := Real.exp_pos _
    have hy : 0 < y := hc.trans_le h
    rw [abs_of_nonneg (inv_nonneg.mpr hy.le)]
    calc y⁻¹ ≤ (Real.exp (-1))⁻¹ := inv_anti₀ hc h
      _ = Real.exp 1 := by rw [← Real.exp_neg, neg_neg]
  · simp [(Real.exp_pos _).le]

private lemma Ihalf_gK : Ihalf gK = 2 := by
  unfold Ihalf
  have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.Ioc_disjoint_Ioi_same
  have hint_all := integrableOn_Ihalf_of_bounded (M := Real.exp 1) (Real.exp_pos _).le
    measurable_gK (fun y _ => abs_gK_le y)
  have hint1 : IntegrableOn (fun u : ℝ => Real.exp (-u) * gK (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun u : ℝ => Real.exp (-u) * gK (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ)))
      (Set.Ioi (1 : ℝ)) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have hzero : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) * gK (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ))) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hlt : Real.exp (-u) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hu])
    simp [gK, not_le.mpr hlt]
  have hmain : (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-u) * gK (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ))) =
      ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hge : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    simp only [gK, hge, ite_true, mul_inv_cancel₀ (Real.exp_pos (-u)).ne', one_mul]
  rw [hzero, add_zero, hmain, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hexp, Real.one_rpow, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  norm_num

private noncomputable def gLo (δ y : ℝ) : ℝ :=
  max 0 (min 1 ((y - Real.exp (-1)) / δ)) * (max y (Real.exp (-1)))⁻¹

private noncomputable def gHi (δ y : ℝ) : ℝ :=
  max 0 (min 1 ((y - (Real.exp (-1) - δ)) / δ)) * (max y (Real.exp (-1) - δ))⁻¹

private lemma continuous_gLo (δ : ℝ) : Continuous (gLo δ) := by
  unfold gLo
  have h1 : Continuous (fun y : ℝ => (y - Real.exp (-1)) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  have h2 : Continuous (fun y : ℝ => max (0 : ℝ) (min (1 : ℝ) ((y - Real.exp (-1)) / δ))) :=
    continuous_const.max (continuous_const.min h1)
  have h3 : Continuous (fun y : ℝ => (max y (Real.exp (-1)))⁻¹) :=
    (continuous_id.max continuous_const).inv₀ fun y =>
      ((Real.exp_pos (-1)).trans_le (le_max_right y _)).ne'
  exact h2.mul h3

private lemma continuous_gHi {δ : ℝ} (hδ : δ < Real.exp (-1) / 2) : Continuous (gHi δ) := by
  unfold gHi
  have hpos : 0 < Real.exp (-1) - δ := by linarith [Real.exp_pos (-1)]
  have h1 : Continuous (fun y : ℝ => (y - (Real.exp (-1) - δ)) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  have h2 : Continuous (fun y : ℝ => max (0 : ℝ) (min (1 : ℝ) ((y - (Real.exp (-1) - δ)) / δ))) :=
    continuous_const.max (continuous_const.min h1)
  have h3 : Continuous (fun y : ℝ => (max y (Real.exp (-1) - δ))⁻¹) :=
    (continuous_id.max continuous_const).inv₀ fun y =>
      (hpos.trans_le (le_max_right y _)).ne'
  exact h2.mul h3

private lemma gLo_bounds {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    0 ≤ gLo δ y ∧ gLo δ y ≤ gK y ∧ |gLo δ y| ≤ Real.exp 1 := by
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hnn : 0 ≤ gLo δ y :=
    mul_nonneg (le_max_left 0 _) (inv_nonneg.mpr (hc.le.trans (le_max_right y _)))
  have hle : gLo δ y ≤ gK y := by
    unfold gLo gK
    by_cases hy : Real.exp (-1) ≤ y
    · simp only [hy, ite_true, max_eq_left hy]
      have h1 : max 0 (min 1 ((y - Real.exp (-1)) / δ)) ≤ 1 :=
        max_le zero_le_one (min_le_left 1 _)
      have hy0 : 0 < y := hc.trans_le hy
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hy0.le)
    · simp only [hy, ite_false]
      have hneg : (y - Real.exp (-1)) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have hmin : min 1 ((y - Real.exp (-1)) / δ) ≤ 0 := (min_le_right 1 _).trans hneg
      rw [max_eq_left hmin, zero_mul]
  have habs : |gLo δ y| ≤ Real.exp 1 := by
    rw [abs_of_nonneg hnn]
    exact hle.trans (by simpa only [abs_of_nonneg (by linarith : 0 ≤ gK y)] using abs_gK_le y)
  exact ⟨hnn, hle, habs⟩

private lemma gHi_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1) / 2) (y : ℝ) :
    gK y ≤ gHi δ y ∧ 0 ≤ gHi δ y ∧ |gHi δ y| ≤ 2 * Real.exp 1 := by
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hcd : Real.exp (-1) / 2 < Real.exp (-1) - δ := by linarith
  have hcd0 : 0 < Real.exp (-1) - δ := by linarith
  have hnn : 0 ≤ gHi δ y :=
    mul_nonneg (le_max_left 0 _) (inv_nonneg.mpr (hcd0.le.trans (le_max_right y _)))
  have hge : gK y ≤ gHi δ y := by
    unfold gHi gK
    by_cases hy : Real.exp (-1) ≤ y
    · simp only [hy, ite_true]
      have hy2 : Real.exp (-1) - δ ≤ y := by linarith
      rw [max_eq_left hy2]
      have hq : 1 ≤ (y - (Real.exp (-1) - δ)) / δ := by
        rw [one_le_div hδ0]; linarith
      rw [min_eq_left hq, max_eq_right zero_le_one, one_mul]
    · simp only [hy, ite_false]
      exact hnn
  have habs : |gHi δ y| ≤ 2 * Real.exp 1 := by
    rw [abs_of_nonneg hnn]
    unfold gHi
    have h1 : max 0 (min 1 ((y - (Real.exp (-1) - δ)) / δ)) ≤ 1 :=
      max_le zero_le_one (min_le_left 1 _)
    have h2 : (max y (Real.exp (-1) - δ))⁻¹ ≤ (Real.exp (-1) / 2)⁻¹ :=
      inv_anti₀ (by linarith) (hcd.le.trans (le_max_right y _))
    have h3 : (Real.exp (-1) / 2)⁻¹ = 2 * Real.exp 1 := by
      rw [inv_div, Real.exp_neg, div_inv_eq_mul]
    calc max 0 (min 1 ((y - (Real.exp (-1) - δ)) / δ)) * (max y (Real.exp (-1) - δ))⁻¹
        ≤ 1 * (Real.exp (-1) / 2)⁻¹ :=
          mul_le_mul h1 h2 (inv_nonneg.mpr (hcd0.le.trans (le_max_right y _))) zero_le_one
      _ = 2 * Real.exp 1 := by rw [one_mul, h3]
  exact ⟨hge, hnn, habs⟩

private lemma Ihalf_gK_sub_gLo_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1) / 2) :
    Ihalf gK - Ihalf (gLo δ) ≤ 2 * δ / Real.exp (-1) := by
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hintK := integrableOn_Ihalf_of_bounded (M := Real.exp 1) (Real.exp_pos _).le
    measurable_gK (fun y _ => abs_gK_le y)
  have hintL := integrableOn_Ihalf_of_bounded (M := Real.exp 1) (Real.exp_pos _).le
    (continuous_gLo δ).measurable (fun y _ => (gLo_bounds hδ0 y).2.2)
  set a : ℝ := 1 - δ / Real.exp (-1)
  have ha_half : (1 / 2 : ℝ) < a := by
    have : δ / Real.exp (-1) < 1 / 2 := (div_lt_iff₀ hc).mpr (by linarith)
    linarith
  have ha_lt_one : a < 1 := by
    have : 0 < δ / Real.exp (-1) := div_pos hδ0 hc
    linarith
  have hsub_eq : Ihalf gK - Ihalf (gLo δ) =
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ)) := by
    unfold Ihalf
    rw [← MeasureTheory.integral_sub hintK hintL]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [hsub_eq]
  have hsub_int : IntegrableOn
      (fun u : ℝ => Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ)))
      (Set.Ioi (0 : ℝ)) :=
    (hintK.sub hintL).congr_fun (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsplit1 : (Set.Ioi (0 : ℝ)) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hsplit2 : (Set.Ioc (0 : ℝ) 1) = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) ha_lt_one.le).symm
  rw [hsplit1, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hsub_int.mono_set Set.Ioc_subset_Ioi_self)
      (hsub_int.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)))]
  have hzero_hi :
      (∫ u in Set.Ioi (1 : ℝ),
        Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ))) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hlt : Real.exp (-u) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hu])
    have hgK0 : gK (Real.exp (-u)) = 0 := by simp [gK, not_le.mpr hlt]
    have hgL0 : gLo δ (Real.exp (-u)) = 0 := by
      have hbd := gLo_bounds hδ0 (Real.exp (-u))
      linarith [hbd.1, hbd.2.1, hgK0]
    rw [hgK0, hgL0, sub_self, mul_zero, zero_mul]
  have hdisj2 : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a 1) :=
    Set.disjoint_left.mpr fun _ hu1 hu2 => not_lt.mpr hu1.2 hu2.1
  rw [hzero_hi, add_zero, hsplit2,
    MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioc
      (hsub_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi le_rfl)))
      (hsub_int.mono_set (fun u hu => (by linarith : (0 : ℝ) < a).trans hu.1))]
  have hzero_lo :
      (∫ u in Set.Ioc (0 : ℝ) a,
        Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ))) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hexp_ge : Real.exp (-1) + δ ≤ Real.exp (-u) := by
      have hstep1 : Real.exp (-a) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
      have hstep2 : Real.exp (-a) = Real.exp (-1) * Real.exp (δ / Real.exp (-1)) := by
        rw [← Real.exp_add]; congr 1; simp only [a]; ring
      have hstep3 : 1 + δ / Real.exp (-1) ≤ Real.exp (δ / Real.exp (-1)) := by
        linarith [Real.add_one_le_exp (δ / Real.exp (-1))]
      have hstep4 : Real.exp (-1) * (1 + δ / Real.exp (-1)) = Real.exp (-1) + δ := by
        field_simp [hc.ne']
      nlinarith
    have hge_c : Real.exp (-1) ≤ Real.exp (-u) := by linarith
    have heq : gLo δ (Real.exp (-u)) = gK (Real.exp (-u)) := by
      unfold gLo gK
      simp only [hge_c, ite_true, max_eq_left hge_c]
      have hq : 1 ≤ (Real.exp (-u) - Real.exp (-1)) / δ := by
        rw [one_le_div hδ0]; linarith
      rw [min_eq_left hq, max_eq_right zero_le_one, one_mul]
    rw [heq, sub_self, mul_zero, zero_mul]
  rw [hzero_lo, zero_add]
  have hmid :
      (∫ u in Set.Ioc a 1,
        Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ))) ≤
      ∫ _u in Set.Ioc a 1, (2 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on
      (hsub_int.mono_set (fun u hu => (by linarith : (0 : ℝ) < a).trans hu.1))
      (integrableOn_const (by simp)) measurableSet_Ioc fun u hu => ?_
    have hu0 : 0 < u := (by linarith : (0 : ℝ) < a).trans hu.1
    have hge_c : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    have hdiff_le : gK (Real.exp (-u)) - gLo δ (Real.exp (-u)) ≤ (Real.exp (-u))⁻¹ := by
      have hgK : gK (Real.exp (-u)) = (Real.exp (-u))⁻¹ := by simp [gK, hge_c]
      linarith [(gLo_bounds hδ0 (Real.exp (-u))).1]
    have hprod_le : Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u))) ≤ 1 := by
      calc Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u)))
          ≤ Real.exp (-u) * (Real.exp (-u))⁻¹ :=
            mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hrpow_le : u ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      have hu_half : (1 / 2 : ℝ) < u := ha_half.trans hu.1
      rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact (inv_le_comm₀ (Real.sqrt_pos.mpr hu0) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    calc Real.exp (-u) * (gK (Real.exp (-u)) - gLo δ (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ))
        ≤ 1 * 2 := mul_le_mul hprod_le hrpow_le (Real.rpow_nonneg hu0.le _) zero_le_one
      _ = 2 := by norm_num
  have hconst_eq : (∫ _u in Set.Ioc a 1, (2 : ℝ)) = 2 * δ / Real.exp (-1) := by
    rw [← intervalIntegral.integral_of_le ha_lt_one.le, intervalIntegral.integral_const, smul_eq_mul]
    simp only [a]; ring
  exact hmid.trans_eq hconst_eq

private lemma Ihalf_gHi_sub_gK_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1) / 2) :
    Ihalf (gHi δ) - Ihalf gK ≤ 2 * δ / Real.exp (-1) := by
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hintK := integrableOn_Ihalf_of_bounded (M := Real.exp 1) (Real.exp_pos _).le
    measurable_gK (fun y _ => abs_gK_le y)
  have hintH := integrableOn_Ihalf_of_bounded (M := 2 * Real.exp 1) (by positivity)
    (continuous_gHi hδ1).measurable (fun y _ => (gHi_bounds hδ0 hδ1 y).2.2)
  set b : ℝ := 1 + 2 * δ / Real.exp (-1)
  have hsub_eq : Ihalf (gHi δ) - Ihalf gK =
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * (gHi δ (Real.exp (-u)) - gK (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ)) := by
    unfold Ihalf
    rw [← MeasureTheory.integral_sub hintH hintK]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [hsub_eq]
  have hb_gt : (1 : ℝ) < b := by
    simp only [b]
    have : 0 < 2 * δ / Real.exp (-1) := div_pos (mul_pos (by norm_num) hδ0) hc
    linarith
  have hsub_int : IntegrableOn
      (fun u : ℝ => Real.exp (-u) * (gHi δ (Real.exp (-u)) - gK (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ)))
      (Set.Ioi (0 : ℝ)) :=
    (hintH.sub hintK).congr_fun (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsplit1 : (Set.Ioi (0 : ℝ)) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hsplit2 : (Set.Ioi (1 : ℝ)) = Set.Ioc (1 : ℝ) b ∪ Set.Ioi b :=
    (Set.Ioc_union_Ioi_eq_Ioi hb_gt.le).symm
  rw [hsplit1, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hsub_int.mono_set Set.Ioc_subset_Ioi_self)
      (hsub_int.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)))]
  have hzero_lo :
      (∫ u in Set.Ioc (0 : ℝ) 1,
        Real.exp (-u) * (gHi δ (Real.exp (-u)) - gK (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ))) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hge_c : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    have heq : gHi δ (Real.exp (-u)) = gK (Real.exp (-u)) := by
      unfold gHi gK
      simp only [hge_c, ite_true]
      have h2 : Real.exp (-1) - δ ≤ Real.exp (-u) := by linarith
      rw [max_eq_left h2]
      have hq : 1 ≤ (Real.exp (-u) - (Real.exp (-1) - δ)) / δ := by
        rw [one_le_div hδ0]; linarith
      rw [min_eq_left hq, max_eq_right zero_le_one, one_mul]
    rw [heq, sub_self, mul_zero, zero_mul]
  rw [hzero_lo, zero_add, hsplit2,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hsub_int.mono_set (fun u hu => (by norm_num : (0 : ℝ) < 1).trans hu.1))
      (hsub_int.mono_set (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ b)))]
  have hzero_hi :
      (∫ u in Set.Ioi b,
        Real.exp (-u) * (gHi δ (Real.exp (-u)) - gK (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ))) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have h2 : b < u := hu
    have hexp_le : Real.exp (-u) ≤ Real.exp (-1) - δ := by
      have ht0 : 0 < δ / Real.exp (-1) := div_pos hδ0 hc
      have ht1 : δ / Real.exp (-1) < 1 / 2 := (div_lt_iff₀ hc).mpr (by linarith)
      have hprod : 1 ≤ (1 - δ / Real.exp (-1)) * (1 + 2 * δ / Real.exp (-1)) := by
        have : (1 - δ / Real.exp (-1)) * (1 + 2 * δ / Real.exp (-1)) - 1 =
            (δ / Real.exp (-1)) * (1 - 2 * (δ / Real.exp (-1))) := by ring
        nlinarith
      have hexp2 : 1 + 2 * δ / Real.exp (-1) ≤ Real.exp (2 * δ / Real.exp (-1)) := by
        linarith [Real.add_one_le_exp (2 * δ / Real.exp (-1))]
      have hstep : 1 ≤ (1 - δ / Real.exp (-1)) * Real.exp (2 * δ / Real.exp (-1)) :=
        hprod.trans (mul_le_mul_of_nonneg_left hexp2 (by linarith))
      have hstep2 : Real.exp (-(2 * δ / Real.exp (-1))) ≤ 1 - δ / Real.exp (-1) := by
        have hmul := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-(2 * δ / Real.exp (-1)))).le
        rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
        exact hmul
      have hstep3 : Real.exp (-b) ≤ Real.exp (-1) - δ := by
        have hbe : Real.exp (-b) = Real.exp (-1) * Real.exp (-(2 * δ / Real.exp (-1))) := by
          rw [← Real.exp_add]; congr 1; simp only [b]; ring
        have hce : Real.exp (-1) * (1 - δ / Real.exp (-1)) = Real.exp (-1) - δ := by
          field_simp [hc.ne']
        rw [hbe, ← hce]
        exact mul_le_mul_of_nonneg_left hstep2 hc.le
      exact (Real.exp_le_exp.mpr (by linarith)).trans hstep3
    have hlt_c : Real.exp (-u) < Real.exp (-1) := by linarith
    have hgK0 : gK (Real.exp (-u)) = 0 := by simp [gK, not_le.mpr hlt_c]
    have hgH0 : gHi δ (Real.exp (-u)) = 0 := by
      unfold gHi
      have hneg : (Real.exp (-u) - (Real.exp (-1) - δ)) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      have hmin : min 1 ((Real.exp (-u) - (Real.exp (-1) - δ)) / δ) ≤ 0 :=
        (min_le_right 1 _).trans hneg
      rw [max_eq_left hmin, zero_mul]
    rw [hgH0, hgK0, sub_self, mul_zero, zero_mul]
  rw [hzero_hi, add_zero]
  have hmid :
      (∫ u in Set.Ioc 1 b,
        Real.exp (-u) * (gHi δ (Real.exp (-u)) - gK (Real.exp (-u))) * u ^ (-(1 / 2 : ℝ))) ≤
      ∫ _u in Set.Ioc 1 b, (1 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on
      (hsub_int.mono_set (fun u hu => (by norm_num : (0 : ℝ) < 1).trans hu.1))
      (integrableOn_const (by simp)) measurableSet_Ioc fun u hu => ?_
    have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu.1
    have hlt_c : Real.exp (-u) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith [hu.1])
    have hgK0 : gK (Real.exp (-u)) = 0 := by simp [gK, not_le.mpr hlt_c]
    rw [hgK0, sub_zero]
    have hgH_le : gHi δ (Real.exp (-u)) ≤ (Real.exp (-u))⁻¹ := by
      unfold gHi
      have h1m : max 0 (min 1 ((Real.exp (-u) - (Real.exp (-1) - δ)) / δ)) ≤ 1 :=
        max_le zero_le_one (min_le_left 1 _)
      have h2m : (max (Real.exp (-u)) (Real.exp (-1) - δ))⁻¹ ≤ (Real.exp (-u))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) (le_max_left _ _)
      have hcd0 : 0 < Real.exp (-1) - δ := by linarith
      calc max 0 (min 1 ((Real.exp (-u) - (Real.exp (-1) - δ)) / δ)) *
            (max (Real.exp (-u)) (Real.exp (-1) - δ))⁻¹
          ≤ 1 * (Real.exp (-u))⁻¹ :=
            mul_le_mul h1m h2m (inv_nonneg.mpr (hcd0.le.trans (le_max_right _ _))) zero_le_one
        _ = (Real.exp (-u))⁻¹ := one_mul _
    have hprod_le : Real.exp (-u) * gHi δ (Real.exp (-u)) ≤ 1 := by
      calc Real.exp (-u) * gHi δ (Real.exp (-u))
          ≤ Real.exp (-u) * (Real.exp (-u))⁻¹ :=
            mul_le_mul_of_nonneg_left hgH_le (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hrpow_le : u ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hu0.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu.1.le (by norm_num))
    calc Real.exp (-u) * gHi δ (Real.exp (-u)) * u ^ (-(1 / 2 : ℝ))
        ≤ 1 * 1 := mul_le_mul hprod_le hrpow_le (Real.rpow_nonneg hu0.le _) zero_le_one
      _ = 1 := by norm_num
  have hconst_eq : (∫ _u in Set.Ioc 1 b, (1 : ℝ)) = 2 * δ / Real.exp (-1) := by
    rw [← intervalIntegral.integral_of_le hb_gt.le, intervalIntegral.integral_const, smul_eq_mul]
    simp only [b]; ring
  exact hmid.trans_eq hconst_eq

private lemma tendsto_sqrt_mul_Lsum_gK :
    Filter.Tendsto (fun σ : ℝ => Real.sqrt σ * Lsum σ gK)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (2 * landauK)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hK : 0 < landauK := landauK_pos
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  set δ : ℝ := min (Real.exp (-1) / 4) (ε * Real.exp (-1) / (8 * landauK))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ < Real.exp (-1) / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_err : 2 * δ / Real.exp (-1) ≤ ε / (4 * landauK) := by
    have hle : δ ≤ ε * Real.exp (-1) / (8 * landauK) := min_le_right _ _
    rw [div_le_iff₀ hc]
    have : ε / (4 * landauK) * Real.exp (-1) = 2 * (ε * Real.exp (-1) / (8 * landauK)) := by
      field_simp [hK.ne']
      ring
    linarith
  set η : ℝ := ε / (4 * landauK * Real.sqrt Real.pi)
  have hη0 : 0 < η := by positivity
  have hη_err : η * Real.sqrt Real.pi = ε / (4 * landauK) := by
    simp only [η]
    field_simp [hK.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  obtain ⟨pLo, hpLo⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun y => gLo δ y - η / 2) ((continuous_gLo δ).sub continuous_const).continuousOn
    (η / 2) (by linarith)
  obtain ⟨pHi, hpHi⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun y => gHi δ y + η / 2) ((continuous_gHi hδ1).add continuous_const).continuousOn
    (η / 2) (by linarith)
  have hpLo_le : ∀ y ∈ Set.Icc (0 : ℝ) 1, pLo.eval y ≤ gK y := fun y hy => by
    have h1 := (abs_lt.mp (hpLo y hy)).2
    linarith [(gLo_bounds hδ0 y).2.1]
  have hpLo_ge : ∀ y ∈ Set.Icc (0 : ℝ) 1, gLo δ y - η ≤ pLo.eval y := fun y hy => by
    have h1 := (abs_lt.mp (hpLo y hy)).1
    linarith
  have hpHi_ge : ∀ y ∈ Set.Icc (0 : ℝ) 1, gK y ≤ pHi.eval y := fun y hy => by
    have h1 := (abs_lt.mp (hpHi y hy)).1
    linarith [(gHi_bounds hδ0 hδ1 y).1]
  have hpHi_le : ∀ y ∈ Set.Icc (0 : ℝ) 1, pHi.eval y ≤ gHi δ y + η := fun y hy => by
    have h1 := (abs_lt.mp (hpHi y hy)).2
    linarith
  have hpLo_bd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |pLo.eval y| ≤ Real.exp 1 + η := fun y hy => by
    rw [abs_le]
    have hg := gLo_bounds hδ0 y
    have h1 := hpLo_le y hy
    have h2 := hpLo_ge y hy
    have hgK := abs_gK_le y
    constructor <;> linarith [(abs_le.mp hgK).2]
  have hpHi_bd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |pHi.eval y| ≤ 2 * Real.exp 1 + η := fun y hy => by
    rw [abs_le]
    have hg := gHi_bounds hδ0 hδ1 y
    have hgK_nn : 0 ≤ gK y := by
      unfold gK
      split_ifs with h
      · exact inv_nonneg.mpr ((Real.exp_pos (-1)).le.trans h)
      · exact le_rfl
    have h1 := hpHi_le y hy
    have h2 := hpHi_ge y hy
    constructor <;> linarith [(abs_le.mp hg.2.2).2, Real.exp_pos 1]
  have hhalf_eps : ε / (4 * landauK) + ε / (4 * landauK) = ε / (2 * landauK) := by ring
  have hI_lo : 2 * landauK - ε / 2 ≤ landauK * Ihalf (fun y => pLo.eval y) := by
    have hm1 : Ihalf (fun y => gLo δ y - η) ≤ Ihalf (fun y => pLo.eval y) :=
      Ihalf_mono (Mf := Real.exp 1 + η) (Mg := Real.exp 1 + η) (by positivity) (by positivity)
        ((continuous_gLo δ).sub continuous_const).measurable pLo.continuous.measurable
        (fun y _ => abs_le.mpr ⟨by linarith [(gLo_bounds hδ0 y).1, Real.exp_pos 1],
          by linarith [(abs_le.mp (gLo_bounds hδ0 y).2.2).2]⟩)
        hpLo_bd hpLo_ge
    have hsub : Ihalf (fun y => gLo δ y - η) = Ihalf (gLo δ) - η * Real.sqrt Real.pi := by
      have hintL := integrableOn_Ihalf_of_bounded (M := Real.exp 1) (Real.exp_pos _).le
        (continuous_gLo δ).measurable (fun y _ => (gLo_bounds hδ0 y).2.2)
      have hintC := integrableOn_Ihalf_of_bounded (M := η) hη0.le
        measurable_const (fun _ _ => by rw [abs_of_nonneg hη0.le])
      rw [← Ihalf_const η]
      unfold Ihalf
      rw [← MeasureTheory.integral_sub hintL hintC]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    have hdiff := Ihalf_gK_sub_gLo_le hδ0 hδ1
    rw [Ihalf_gK] at hdiff
    have hI2 : 2 - ε / (2 * landauK) ≤ Ihalf (fun y => pLo.eval y) := by linarith
    have : landauK * (2 - ε / (2 * landauK)) = 2 * landauK - ε / 2 := by
      field_simp [hK.ne']
    nlinarith
  have hI_hi : landauK * Ihalf (fun y => pHi.eval y) ≤ 2 * landauK + ε / 2 := by
    have hm1 : Ihalf (fun y => pHi.eval y) ≤ Ihalf (fun y => gHi δ y + η) :=
      Ihalf_mono (Mf := 2 * Real.exp 1 + η) (Mg := 2 * Real.exp 1 + η) (by positivity) (by positivity)
        pHi.continuous.measurable ((continuous_gHi hδ1).add continuous_const).measurable
        hpHi_bd
        (fun y _ => abs_le.mpr ⟨by linarith [(gHi_bounds hδ0 hδ1 y).2.1, Real.exp_pos 1],
          by linarith [(abs_le.mp (gHi_bounds hδ0 hδ1 y).2.2).2]⟩)
        hpHi_le
    have hadd : Ihalf (fun y => gHi δ y + η) = Ihalf (gHi δ) + η * Real.sqrt Real.pi := by
      have hintH := integrableOn_Ihalf_of_bounded (M := 2 * Real.exp 1) (by positivity)
        (continuous_gHi hδ1).measurable (fun y _ => (gHi_bounds hδ0 hδ1 y).2.2)
      have hintC := integrableOn_Ihalf_of_bounded (M := η) hη0.le
        measurable_const (fun _ _ => by rw [abs_of_nonneg hη0.le])
      rw [← Ihalf_const η]
      unfold Ihalf
      rw [← MeasureTheory.integral_add hintH hintC]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    have hdiff := Ihalf_gHi_sub_gK_le hδ0 hδ1
    rw [Ihalf_gK] at hdiff
    have hI2 : Ihalf (fun y => pHi.eval y) ≤ 2 + ε / (2 * landauK) := by linarith
    have : landauK * (2 + ε / (2 * landauK)) = 2 * landauK + ε / 2 := by
      field_simp [hK.ne']
    nlinarith
  obtain ⟨r1, hr1_pos, hr1⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_sqrt_mul_Lsum_poly pLo) (ε / 2) (by linarith)
  obtain ⟨r2, hr2_pos, hr2⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_sqrt_mul_Lsum_poly pHi) (ε / 2) (by linarith)
  refine ⟨min r1 r2, lt_min hr1_pos hr2_pos, fun σ hσ hdist => ?_⟩
  have hσ0 : 0 < σ := hσ
  have hd1 := hr1 hσ (hdist.trans_le (min_le_left _ _))
  have hd2 := hr2 hσ (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
  have hL_lo : Lsum σ (fun y => pLo.eval y) ≤ Lsum σ gK :=
    Lsum_mono hσ0 (by positivity) (Real.exp_pos _).le hpLo_bd (fun y _ => abs_gK_le y) hpLo_le
  have hL_hi : Lsum σ gK ≤ Lsum σ (fun y => pHi.eval y) :=
    Lsum_mono hσ0 (Real.exp_pos _).le (by positivity) (fun y _ => abs_gK_le y) hpHi_bd hpHi_ge
  have hsq_nn : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
  have hmul_lo := mul_le_mul_of_nonneg_left hL_lo hsq_nn
  have hmul_hi := mul_le_mul_of_nonneg_left hL_hi hsq_nn
  constructor <;> linarith

private noncomputable def Binv (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, bVal n / (n : ℝ)

private lemma Lsum_gK_eq_Binv {N : ℕ} (hN : 2 ≤ N) :
    Lsum (1 / Real.log (N : ℝ)) gK = Binv N := by
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt
  unfold Lsum Binv
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN)
    have hge : Real.exp (-1) ≤ Real.exp (-(1 / Real.log (N : ℝ)) * Real.log (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have : (1 / Real.log (N : ℝ)) * Real.log (n : ℝ) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hlogN]; linarith
      linarith
    simp only [gK, hge, ite_true, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  · intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [bVal_zero]
    · have hNlt : N < n := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn
        exact hn (Nat.one_le_iff_ne_zero.mpr hn0)
      have hlog_gt : Real.log (N : ℝ) < Real.log (n : ℝ) :=
        Real.log_lt_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hNlt)
      have hlt : Real.exp (-(1 / Real.log (N : ℝ)) * Real.log (n : ℝ)) < Real.exp (-1) := by
        refine Real.exp_lt_exp.mpr ?_
        have : 1 < (1 / Real.log (N : ℝ)) * Real.log (n : ℝ) := by
          rw [one_div, lt_inv_mul_iff₀ hlogN]; linarith
        linarith
      have hnot : ¬ Real.exp (-1) ≤ Real.exp (-(1 / Real.log (N : ℝ)) * Real.log (n : ℝ)) :=
        not_le.mpr hlt
      simp only [gK, hnot, ite_false, mul_zero]

private lemma tendsto_Binv_div_sqrt_log :
    Filter.Tendsto (fun N : ℕ => Binv N / Real.sqrt (Real.log (N : ℝ)))
      Filter.atTop (nhds (2 * landauK)) := by
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hσ_lim : Filter.Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ))
      Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_inv_atTop_zero.comp hlog_top).congr fun N => by simp [one_div]
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      simp only [Set.mem_Ioi]
      exact div_pos one_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
  have hcomp := tendsto_sqrt_mul_Lsum_gK.comp hσ_lim
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  simp only [Function.comp_apply]
  rw [Lsum_gK_eq_Binv hN, one_div, Real.sqrt_inv, inv_mul_eq_div]

/-! ### Part 5: PNT mod 4 from EstermannAlmostAllPolylog -/

private noncomputable def theta41 (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)

private lemma theta41_nonneg (N : ℕ) : 0 ≤ theta41 N := by
  refine Finset.sum_nonneg fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact Real.log_nonneg (by exact_mod_cast hpr.one_le)

private lemma theta41_eq_classMass (N : ℕ) :
    theta41 N =
      Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.classMass (N + 1) 4 1 := by
  unfold theta41
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.classMass
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight
  have h1 :
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ) =
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
        (if p.Prime then Real.log (p : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [(Finset.mem_filter.mp hp).2.1]
  rw [h1]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2.2⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp hnot
    have hnp : ¬ p.Prime := by
      intro hpr
      apply hnot
      exact ⟨⟨hpr.one_le, by omega⟩, hpr, hp.2⟩
    simp [hnp]

private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hpos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hlog : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt (by linarith)] at hlog
  linarith

private lemma nat_log_two_mul_log_four_le {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) * Real.log 4 ≤ 2 * Real.log (N : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog_le
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4]
  linarith

private lemma tendsto_theta41_div :
    Filter.Tendsto (fun N : ℕ => theta41 N / (N : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  obtain ⟨M, hM, x₀, hx₀, herr⟩ :=
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.prime_progression_error
      1 1 zero_lt_one zero_lt_one
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      |theta41 N / (N : ℝ) - (1 / 2 : ℝ)| ≤
        M / Real.log (N : ℝ) + 16 / Real.sqrt (Real.sqrt (N : ℝ)) := by
    set N₀ : ℕ := max 2 (max (Nat.ceil x₀) (Nat.ceil (Real.exp 4)))
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
    have hNx0 : x₀ ≤ (N : ℝ) := (Nat.le_ceil x₀).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
    have hNexp : Real.exp 4 ≤ (N : ℝ) :=
      (Nat.le_ceil (Real.exp 4)).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog4 : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 4) hNexp
    have hcop : Nat.Coprime 1 4 := by decide
    have he := herr N 4 1 hNx0 (by norm_num) hlog4 (by norm_num) hcop
    rw [← theta41_eq_classMass] at he
    have htot : ((4 : ℕ).totient : ℝ) = 2 := by
      have : (4 : ℕ).totient = 2 := by decide
      exact_mod_cast this
    rw [htot] at he
    have hdiv : |theta41 N / (N : ℝ) - 1 / 2| = |theta41 N - (N : ℝ) / 2| / (N : ℝ) := by
      have heq : theta41 N / (N : ℝ) - 1 / 2 = (theta41 N - (N : ℝ) / 2) / (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [heq, abs_div, abs_of_pos hNpos]
    rw [hdiv]
    have h1 : (M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 : ℝ))) / (N : ℝ) = M / Real.log (N : ℝ) := by
      rw [Real.rpow_neg_one]
      field_simp [hNpos.ne']
    have hlog_bd : Real.log (N : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (N : ℝ)) :=
      log_le_four_sqrt_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    have hss_pos : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNpos)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    have h2 : ((Nat.log 2 N : ℝ) * Real.log 4) / (N : ℝ) ≤ 8 / Real.sqrt (Real.sqrt (N : ℝ)) := by
      have ha := nat_log_two_mul_log_four_le (by omega : 1 ≤ N)
      have hb : (Nat.log 2 N : ℝ) * Real.log 4 ≤ 8 * Real.sqrt (Real.sqrt (N : ℝ)) := by linarith
      have hc : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hNpos.le).symm
      have hd : Real.sqrt (N : ℝ) = Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ)) :=
        (Real.mul_self_sqrt hsq_pos.le).symm
      have hNge : Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ)) ≤ (N : ℝ) := by
        rw [← hd]; nlinarith
      calc ((Nat.log 2 N : ℝ) * Real.log 4) / (N : ℝ)
          ≤ (8 * Real.sqrt (Real.sqrt (N : ℝ))) / (N : ℝ) :=
            div_le_div_of_nonneg_right hb hNpos.le
        _ ≤ (8 * Real.sqrt (Real.sqrt (N : ℝ))) / (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hNge
        _ = 8 / Real.sqrt (Real.sqrt (N : ℝ)) := by field_simp [hss_pos.ne']
    have h3 : (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ≤ 8 / Real.sqrt (Real.sqrt (N : ℝ)) := by
      have hsq_eq : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
        rw [div_eq_div_iff hNpos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hNpos.le]
      calc (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
          = 2 * Real.log (N : ℝ) * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
        _ = 2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by rw [hsq_eq]; ring
        _ ≤ 2 * (4 * Real.sqrt (Real.sqrt (N : ℝ))) / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hsq_pos.le
        _ = 8 / Real.sqrt (Real.sqrt (N : ℝ)) := by
            rw [div_eq_div_iff hsq_pos.ne' hss_pos.ne']
            nlinarith [Real.mul_self_sqrt hsq_pos.le]
    have he_div := div_le_div_of_nonneg_right he hNpos.le
    rw [add_div, add_div, h1] at he_div
    simp only [Nat.cast_ofNat] at he_div
    have h16 : (8 : ℝ) / Real.sqrt (Real.sqrt (N : ℝ)) + 8 / Real.sqrt (Real.sqrt (N : ℝ)) =
        16 / Real.sqrt (Real.sqrt (N : ℝ)) := by ring
    linarith
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsq_top : Filter.Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt (N : ℝ))) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b ^ 2), fun x hx => by
      have : b ≤ Real.sqrt x := by
        by_cases hb : b ≤ 0
        · exact hb.trans (Real.sqrt_nonneg x)
        · push Not at hb
          rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
      exact this⟩).comp
    ((Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b ^ 2), fun x hx => by
      by_cases hb : b ≤ 0
      · exact hb.trans (Real.sqrt_nonneg x)
      · push Not at hb
        rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)⟩).comp
      tendsto_natCast_atTop_atTop)
  have hzero : Filter.Tendsto
      (fun N : ℕ => M / Real.log (N : ℝ) + 16 / Real.sqrt (Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h1 : Filter.Tendsto (fun N : ℕ => M / Real.log (N : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hlog_top).const_mul M
    have h2 : Filter.Tendsto (fun N : ℕ => 16 / Real.sqrt (Real.sqrt (N : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hsq_top).const_mul 16
    simpa only [add_zero] using h1.add h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hzero ε hε
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 N ((le_max_left _ _).trans hN)
  have h2 := hN2 N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq, sub_zero] at h2
  have hnn : 0 ≤ M / Real.log (N : ℝ) + 16 / Real.sqrt (Real.sqrt (N : ℝ)) :=
    (abs_nonneg _).trans h1
  rw [abs_of_nonneg hnn] at h2
  rw [Real.dist_eq]
  linarith

private lemma exists_theta41_linear_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, theta41 N ≤ C * (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp tendsto_theta41_div (1 / 2) (by norm_num)
  set C : ℝ := max 1 (theta41 N₀)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N => ?_⟩
  by_cases h0 : N = 0
  · subst h0; simp [theta41]
  · by_cases hbig : N₀ ≤ N
    · have h1 := hN₀ N hbig
      rw [Real.dist_eq, abs_lt] at h1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hle1 : theta41 N / (N : ℝ) ≤ 1 := by linarith
      have hleN : theta41 N ≤ (N : ℝ) := by simpa only [one_mul] using (div_le_iff₀ hNpos).mp hle1
      have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
      nlinarith
    · push Not at hbig
      have hmono : theta41 N ≤ theta41 N₀ := by
        unfold theta41
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le))
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, hp.1.2.trans hbig.le⟩, hp.2⟩
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hC2 : theta41 N₀ ≤ C := le_max_right _ _
      have hCpos : 0 ≤ C := (zero_lt_one.trans_le (le_max_left _ _)).le
      nlinarith

/-! ### Part 6: Prime-weighted convolution and de-weighting -/

private noncomputable def Slog (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, bVal n * Real.log (n : ℝ)

private noncomputable def Bcnt (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, bVal n

private lemma sum_log_div_sq_le_four (M : ℕ) :
    ∑ n ∈ Finset.Icc 2 M, Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ 4 := by
  by_cases hM : M < 2
  · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; norm_num
  · push Not at hM
    have hterm : ∀ n ∈ Finset.Icc 2 M,
        Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤
          4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsq1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
      have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hsq_pos
        rw [Real.log_sqrt hn_pos.le] at h1
        linarith
      have hsq1_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
      have hdiff_mul :
          (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
        have hsub_cast : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          have : (n - 1 : ℕ) + 1 = n := by omega
          have hR : (((n - 1 : ℕ) : ℝ)) + 1 = (n : ℝ) := by exact_mod_cast this
          linarith
        calc (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))
            = (Real.sqrt (n : ℝ)) ^ 2 - (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 := by ring
          _ = (n : ℝ) - ((n - 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le]
          _ = 1 := hsub_cast
      have hinv_diff :
          1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
            1 / ((Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by linarith
        rw [div_sub_div _ _ hsq1_pos.ne' hsq_pos.ne']
        field_simp [hsq1_pos.ne', hsq_pos.ne', hsum_pos.ne']
        linarith
      have hden_le :
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
        have h1 : (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤
            (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_le_mul (by linarith) hsq1_le hsq1_pos.le (by positivity)
        have h2 : (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = 2 * (n : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
        rw [h2] at h1
        exact mul_le_mul_of_nonneg_right h1 hsq_pos.le
      have hden_pos :
          0 < (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) := by positivity
      calc Real.log (n : ℝ) / ((n : ℝ) ^ 2)
          ≤ (2 * Real.sqrt (n : ℝ)) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right hlog (by positivity)
        _ = 4 * (1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))) := by
            have : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
            field_simp [hn_pos.ne', hsq_pos.ne']
            nlinarith [Real.sq_sqrt hn_pos.le]
        _ ≤ 4 * (1 / ((Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hden_pos hden_le) (by norm_num)
        _ = 4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by rw [← hinv_diff]
    have htele : ∀ K : ℕ, 1 ≤ K →
        ∑ n ∈ Finset.Icc 2 K, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
          1 - 1 / Real.sqrt (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
          have hsp : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : k + 1 ∉ Finset.Icc 2 k := by simp
          rw [hsp, Finset.sum_insert hnm, ih]
          simp only [Nat.add_sub_cancel]
          ring
    calc ∑ n ∈ Finset.Icc 2 M, Real.log (n : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 2 M, 4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 4 * (1 - 1 / Real.sqrt (M : ℝ)) := by
          rw [← Finset.mul_sum, htele M (by omega)]
      _ ≤ 4 := by
          have : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
          linarith

private lemma card_filter_dvd_le_div (M d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card ≤ M / d := by
  have hcard : (Finset.Icc 1 (M / d)).card = M / d := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
  · intro n hn
    obtain ⟨hn_Icc, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn_Icc
    refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnM⟩
    obtain ⟨k, rfl⟩ := hdvd
    have hk : 1 ≤ k := by
      by_contra h
      push Not at h
      interval_cases k
      omega
    simpa [Nat.mul_div_cancel_left _ hd] using hk
  · intro a ha b hb hab
    have hda := (Finset.mem_filter.mp ha).2
    have hdb := (Finset.mem_filter.mp hb).2
    have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hda
    have hb_eq : d * (b / d) = b := Nat.mul_div_cancel' hdb
    dsimp only at hab
    rw [← ha_eq, ← hb_eq, hab]

private lemma sum_half_pow_Icc_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((1 / 2 : ℝ) ^ k) ≤ 1 := by
  have hclosed : ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
        have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hsp, Finset.sum_insert hnm, ih, pow_succ]
        ring
  rw [hclosed N]
  have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma sum_inv_pow_Icc_two_le {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 / ((p : ℝ) ^ k)) ≤ 2 / ((p : ℝ) ^ 2) := by
  by_cases hN : N < 2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hN
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hterm : ∀ k ∈ Finset.Icc 2 N,
        1 / ((p : ℝ) ^ k) ≤ (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (k - 2) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow : (p : ℝ) ^ k = (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      rw [hpow]
      rw [show (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k - 2) =
          1 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) by
        rw [one_div_pow, one_div_mul_one_div]]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2p (k - 2)) (by positivity)
    have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
      intro M
      have hclosed : ∀ K : ℕ, ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j = 2 - (1 / 2 : ℝ) ^ K := by
        intro K
        induction K with
        | zero => norm_num
        | succ k ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
      rw [hclosed M]
      have : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
      linarith
    calc ∑ k ∈ Finset.Icc 2 N, (1 / ((p : ℝ) ^ k))
        ≤ ∑ k ∈ Finset.Icc 2 N, (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (k - 2) :=
          Finset.sum_le_sum hterm
      _ = (1 / ((p : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 2 N, (1 / 2 : ℝ) ^ (k - 2) := by
          rw [← Finset.mul_sum]
      _ = (1 / ((p : ℝ) ^ 2)) * ∑ j ∈ Finset.range (N - 2 + 1), (1 / 2 : ℝ) ^ j := by
          congr 1
          refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_range]; omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
            dsimp only at hab; omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_range] at hj
            refine ⟨j + 2, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro k _; rfl
      _ ≤ (1 / ((p : ℝ) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left (hgeom (N - 2)) (by positivity)
      _ = 2 / ((p : ℝ) ^ 2) := by ring

private lemma log_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hprodR : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) := by
    conv_lhs => rw [← hprod]
    push_cast
    rfl
  rw [hprodR, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (n.factorization p)
  · intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hpr.ne_zero)

private lemma factorization_le_self {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    n.factorization p ≤ n := by
  have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have h2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
  have hpow : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
  omega

private lemma factorization_eq_card_Icc {N n p : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.factorization p = ((Finset.Icc 1 N).filter (fun k => p ^ k ∣ n)).card := by
  have hn0 : n ≠ 0 := by omega
  have hleN : n.factorization p ≤ N := (factorization_le_self hp hn0).trans hnN
  have hset : (Finset.Icc 1 N).filter (fun k => p ^ k ∣ n) = Finset.Icc 1 (n.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn0]
    omega
  rw [hset]; simp

private lemma factorization_ge_two_le_twice_card {N n p : ℕ} (hp : p.Prime)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (if 2 ≤ n.factorization p then (n.factorization p : ℝ) else 0) ≤
      2 * (((Finset.Icc 2 N).filter (fun k => p ^ k ∣ n)).card : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hleN : n.factorization p ≤ N := (factorization_le_self hp hn0).trans hnN
  have hset : (Finset.Icc 2 N).filter (fun k => p ^ k ∣ n) = Finset.Icc 2 (n.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn0]
    omega
  rw [hset]
  split_ifs with h2
  · have hcard : (Finset.Icc 2 (n.factorization p)).card = n.factorization p - 1 := by
      simp only [Nat.card_Icc]; omega
    rw [hcard]
    have : n.factorization p ≤ 2 * (n.factorization p - 1) := by omega
    exact_mod_cast this
  · positivity

private noncomputable def Msum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
    Real.log (p : ℝ) * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m), bVal m

private noncomputable def Csum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, bVal m * theta41 (N / m)

private lemma Csum_eq_prime_sum (N : ℕ) :
    Csum N =
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 1 (N / p), bVal m := by
  unfold Csum theta41
  have hlhs :
      (∑ m ∈ Finset.Icc 1 N,
        bVal m * ∑ p ∈ (Finset.Icc 1 (N / m)).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)) =
      ∑ m ∈ Finset.Icc 1 N,
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
          if p * m ≤ N then bVal m * Real.log (p : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, hpdiv⟩, hpr, hmod⟩
      have hpm : p * m ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hpdiv
      have hpN : p ≤ N := (Nat.le_mul_of_pos_right p (by omega : 0 < m)).trans hpm
      exact ⟨⟨⟨hp1, hpN⟩, hpr, hmod⟩, hpm⟩
    · rintro ⟨⟨⟨hp1, _⟩, hpr, hmod⟩, hpm⟩
      exact ⟨⟨hp1, (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hpm⟩, hpr, hmod⟩
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun m _ => mul_comm _ _)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm1, _⟩, hpm⟩
    exact ⟨hm1, (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rwa [mul_comm])⟩
  · rintro ⟨hm1, hmdiv⟩
    have hpm : p * m ≤ N := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mp hmdiv
      rwa [mul_comm] at this
    have hmN : m ≤ N := (Nat.le_mul_of_pos_left m (by omega : 0 < p)).trans hpm
    exact ⟨⟨hm1, hmN⟩, hpm⟩

private lemma Csum_sub_Msum_bounds (N : ℕ) :
    0 ≤ Csum N - Msum N ∧ Csum N - Msum N ≤ 4 * (N : ℝ) := by
  rw [Csum_eq_prime_sum]
  unfold Msum
  rw [← Finset.sum_sub_distrib]
  have hdiff : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
      Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 1 (N / p), bVal m -
        Real.log (p : ℝ) * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m), bVal m =
      Real.log (p : ℝ) * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), bVal m := by
    intro p _
    rw [← mul_sub]
    congr 1
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N / p)) (fun m => p ∣ m) bVal
    linarith
  rw [Finset.sum_congr rfl hdiff]
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le))
      (Finset.sum_nonneg fun m _ => bVal_nonneg m)
  · calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ) * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), bVal m
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ) * ((N : ℝ) / ((p : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
          have hsum_le : ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), bVal m ≤
              (((Finset.Icc 1 (N / p)).filter (fun m => p ∣ m)).card : ℝ) := by
            calc ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), bVal m
                ≤ ∑ _m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), (1 : ℝ) :=
                  Finset.sum_le_sum fun m _ => bVal_le_one m
              _ = _ := by simp
          have hcard_le : ((Finset.Icc 1 (N / p)).filter (fun m => p ∣ m)).card ≤ N / p ^ 2 := by
            have h1 := card_filter_dvd_le_div (N / p) p hpr.pos
            rwa [Nat.div_div_eq_div_mul, ← sq] at h1
          have hcast_le : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ 2) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
            have hp2_pos : (0 : ℝ) < ((p : ℝ) ^ 2) := by positivity
            refine (le_div_iff₀ hp2_pos).mpr ?_
            have hmul : N / p ^ 2 * p ^ 2 ≤ N := Nat.div_mul_le_self N (p ^ 2)
            exact_mod_cast hmul
          exact hsum_le.trans ((by exact_mod_cast hcard_le : _ ≤ ((N / p ^ 2 : ℕ) : ℝ)).trans hcast_le)
      _ = (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ N.cast_nonneg
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => by
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity))
          intro p hp
          obtain ⟨hp_Icc, hpr, _⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp hp_Icc).2⟩
      _ ≤ (N : ℝ) * 4 := mul_le_mul_of_nonneg_left (sum_log_div_sq_le_four N) N.cast_nonneg
      _ = 4 * (N : ℝ) := by ring

private lemma Msum_eq_factorization_sum (N : ℕ) :
    Msum N =
      ∑ n ∈ Finset.Icc 1 N,
        bVal n * ∑ p ∈ n.primeFactors.filter (fun p => p % 4 = 1 ∧ n.factorization p = 1),
          Real.log (p : ℝ) := by
  have hrhs :
      (∑ n ∈ Finset.Icc 1 N,
        bVal n * ∑ p ∈ n.primeFactors.filter (fun p => p % 4 = 1 ∧ n.factorization p = 1),
          Real.log (p : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
          if p ∣ n ∧ ¬ p ^ 2 ∣ n then bVal n * Real.log (p : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpr, hdvd, _⟩, hmod, hfac⟩
      have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hnN
      have hndvd2 : ¬ p ^ 2 ∣ n := by
        rw [hpr.pow_dvd_iff_le_factorization hn0]; omega
      exact ⟨⟨⟨hpr.one_le, hpN⟩, hpr, hmod⟩, hdvd, hndvd2⟩
    · rintro ⟨⟨⟨_, _⟩, hpr, hmod⟩, hdvd, hndvd2⟩
      have hge1 : 1 ≤ n.factorization p := by
        have h1 := (hpr.pow_dvd_iff_le_factorization hn0 (k := 1)).mp (by simpa using hdvd)
        exact h1
      have hlt2 : n.factorization p < 2 := by
        by_contra h
        push Not at h
        exact hndvd2 ((hpr.pow_dvd_iff_le_factorization hn0).mpr h)
      exact ⟨⟨hpr, hdvd, hn0⟩, hmod, by omega⟩
  rw [hrhs, Finset.sum_comm]
  unfold Msum
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun m => p * m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm_Icc, hndvd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmdiv⟩ := Finset.mem_Icc.mp hm_Icc
    have hpmN : p * m ≤ N := by
      have := (Nat.le_div_iff_mul_le hpr.pos).mp hmdiv
      rwa [mul_comm] at this
    have hpm1 : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hpr.ne_zero (by omega))
    have hndvd2 : ¬ p ^ 2 ∣ p * m := by
      rw [sq]
      intro h
      exact hndvd ((mul_dvd_mul_iff_left hpr.ne_zero).mp h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpm1, hpmN⟩, dvd_mul_right p m, hndvd2⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hpr.pos hab
  · intro n hn
    obtain ⟨hn_Icc, hdvd, hndvd2⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn_Icc
    obtain ⟨m, rfl⟩ := hdvd
    have hm1 : 1 ≤ m := by
      by_contra h; push Not at h; interval_cases m; simp at hn1
    have hmdiv : m ≤ N / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by rwa [mul_comm])
    have hndvd : ¬ p ∣ m := by
      intro h
      apply hndvd2
      rw [sq]
      exact mul_dvd_mul_left p h
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmdiv⟩, hndvd⟩, rfl⟩
  · intro m hm
    have hndvd : ¬ p ∣ m := (Finset.mem_filter.mp hm).2
    have hcop : Nat.Coprime p m := hpr.coprime_iff_not_dvd.mpr hndvd
    have hbp : bVal p = 1 := by
      have := bVal_prime_pow hpr 1
      have hne3 : p % 4 ≠ 3 := by omega
      simpa [hne3] using this
    rw [bVal_mul_coprime hcop, hbp, one_mul, mul_comm]

private lemma Slog_sub_Msum_bounds (N : ℕ) :
    0 ≤ Slog N - Msum N ∧ Slog N - Msum N ≤ 17 * (N : ℝ) := by
  rw [Msum_eq_factorization_sum]
  unfold Slog
  rw [← Finset.sum_sub_distrib]
  have hterm_eq : ∀ n ∈ Finset.Icc 1 N,
      bVal n * Real.log (n : ℝ) -
        bVal n * ∑ p ∈ n.primeFactors.filter (fun p => p % 4 = 1 ∧ n.factorization p = 1),
          Real.log (p : ℝ) =
      bVal n * ∑ p ∈ n.primeFactors.filter (fun p => ¬ (p % 4 = 1 ∧ n.factorization p = 1)),
        (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [← mul_sub, log_eq_sum_factorization hn0]
    congr 1
    have hpart := Finset.sum_filter_add_sum_filter_not n.primeFactors
      (fun p => p % 4 = 1 ∧ n.factorization p = 1) (fun p => (n.factorization p : ℝ) * Real.log (p : ℝ))
    have hmain :
        ∑ p ∈ n.primeFactors.filter (fun p => p % 4 = 1 ∧ n.factorization p = 1),
          (n.factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ n.primeFactors.filter (fun p => p % 4 = 1 ∧ n.factorization p = 1),
          Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
      rw [h1, Nat.cast_one, one_mul]
    linarith
  rw [Finset.sum_congr rfl hterm_eq]
  constructor
  · refine Finset.sum_nonneg fun n _ => mul_nonneg (bVal_nonneg n) ?_
    refine Finset.sum_nonneg fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpr.one_le))
  · have hstep_n : ∀ n ∈ Finset.Icc 1 N,
        bVal n * ∑ p ∈ n.primeFactors.filter (fun p => ¬ (p % 4 = 1 ∧ n.factorization p = 1)),
            (n.factorization p : ℝ) * Real.log (p : ℝ) ≤
          (n.factorization 2 : ℝ) * Real.log 2 +
            ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
              (if 2 ≤ n.factorization p then (n.factorization p : ℝ) else 0) * Real.log (p : ℝ) := by
      intro n hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      by_cases hb0 : bVal n = 0
      · rw [hb0, zero_mul]
        refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) ?_
        refine Finset.sum_nonneg fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
        split_ifs <;> positivity
      · have hsq : ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
          by_contra h
          apply hb0
          classical
          simp [bVal, hn0, h]
        have heven3 := (Conjectures.Goldbach.Landau1908Dirichlet.isSumSq_iff n).mp hsq
        have h1 : bVal n * ∑ p ∈ n.primeFactors.filter (fun p => ¬ (p % 4 = 1 ∧ n.factorization p = 1)),
            (n.factorization p : ℝ) * Real.log (p : ℝ) ≤
            ∑ p ∈ n.primeFactors.filter (fun p => ¬ (p % 4 = 1 ∧ n.factorization p = 1)),
              (n.factorization p : ℝ) * Real.log (p : ℝ) := by
          have hsnn : 0 ≤ ∑ p ∈ n.primeFactors.filter (fun p => ¬ (p % 4 = 1 ∧ n.factorization p = 1)),
              (n.factorization p : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_nonneg fun p hp =>
              mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (bVal_le_one n) hsnn
        refine h1.trans ?_
        have hsub_le :
            ∑ p ∈ n.primeFactors.filter (fun p => ¬ (p % 4 = 1 ∧ n.factorization p = 1)),
              (n.factorization p : ℝ) * Real.log (p : ℝ) ≤
            ∑ p ∈ n.primeFactors.filter (fun p => p = 2 ∨ 2 ≤ n.factorization p),
              (n.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
          intro p hp
          obtain ⟨hp_pf, hnot⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hp_pf, ?_⟩
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
          have hfac_pos : 1 ≤ n.factorization p := by
            have := (Nat.mem_primeFactors.mp hp_pf).2.1
            exact (hpr.pow_dvd_iff_le_factorization hn0 (k := 1)).mp (by simpa using this)
          rcases hpr.eq_two_or_odd with rfl | hodd
          · exact Or.inl rfl
          · have hmod13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
            rcases hmod13 with h1 | h3
            · refine Or.inr ?_
              by_contra hlt; push Not at hlt
              exact hnot ⟨h1, by omega⟩
            · refine Or.inr ?_
              obtain ⟨k, hk⟩ := heven3 p hp_pf h3
              omega
        refine hsub_le.trans ?_
        have hsplit_union :
            ∑ p ∈ n.primeFactors.filter (fun p => p = 2 ∨ 2 ≤ n.factorization p),
              (n.factorization p : ℝ) * Real.log (p : ℝ) ≤
            (n.factorization 2 : ℝ) * Real.log 2 +
              ∑ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
                (n.factorization p : ℝ) * Real.log (p : ℝ) := by
          have hsub_u : n.primeFactors.filter (fun p => p = 2 ∨ 2 ≤ n.factorization p) ⊆
              insert 2 (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)) := by
            intro p hp
            obtain ⟨hp_pf, hor⟩ := Finset.mem_filter.mp hp
            rcases hor with rfl | hge
            · exact Finset.mem_insert_self 2 _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp_pf, hge⟩)
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun p : ℕ => (n.factorization p : ℝ) * Real.log (p : ℝ)) hsub_u fun p hp _ => by
            rcases Finset.mem_insert.mp hp with rfl | hmem
            · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
            · have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
              exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpr.one_le))
          refine h1.trans ?_
          by_cases h2in : 2 ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
          · rw [Finset.insert_eq_of_mem h2in]
            have : 0 ≤ (n.factorization 2 : ℝ) * Real.log 2 :=
              mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
            linarith
          · rw [Finset.sum_insert h2in]
            simp only [Nat.cast_ofNat, le_refl]
        refine hsplit_union.trans (add_le_add le_rfl ?_)
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter (s := (Finset.Icc 2 N).filter Nat.Prime)
          (p := fun p => 2 ≤ n.factorization p) (f := fun p => (n.factorization p : ℝ) * Real.log (p : ℝ))]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => by
          have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpr.one_le)))
        intro p hp
        obtain ⟨hp_pf, hge⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
        have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hnN
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hpN⟩, hpr⟩, hge⟩
    have hsum_all := (Finset.sum_le_sum hstep_n).trans_eq (Finset.sum_add_distrib)
    have hpart2 : ∑ n ∈ Finset.Icc 1 N, (n.factorization 2 : ℝ) * Real.log 2 ≤ (N : ℝ) := by
      rw [← Finset.sum_mul]
      have hfac2 : ∑ n ∈ Finset.Icc 1 N, (n.factorization 2 : ℝ) ≤ (N : ℝ) := by
        have hrew : ∑ n ∈ Finset.Icc 1 N, (n.factorization 2 : ℝ) =
            ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if 2 ^ k ∣ n then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
          rw [factorization_eq_card_Icc Nat.prime_two hn1 hnN, ← Finset.sum_filter]
          simp
        rw [hrew, Finset.sum_comm]
        calc ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if 2 ^ k ∣ n then (1 : ℝ) else 0)
            = ∑ k ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun n => 2 ^ k ∣ n)).card : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_filter]; simp
          _ ≤ ∑ k ∈ Finset.Icc 1 N, (N : ℝ) * (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hc := card_filter_dvd_le_div N (2 ^ k) (by positivity)
              have hcast : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((2 : ℝ) ^ k) := by
                refine (le_div_iff₀ (by positivity)).mpr ?_
                have hmul : N / 2 ^ k * 2 ^ k ≤ N := Nat.div_mul_le_self N (2 ^ k)
                exact_mod_cast hmul
              have h1 : (((Finset.Icc 1 N).filter (fun n => 2 ^ k ∣ n)).card : ℝ) ≤ (N : ℝ) / ((2 : ℝ) ^ k) :=
                (by exact_mod_cast hc : _ ≤ ((N / 2 ^ k : ℕ) : ℝ)).trans hcast
              simpa only [one_div_pow, mul_one_div] using h1
          _ = (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
          _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_half_pow_Icc_le_one N) N.cast_nonneg
          _ = (N : ℝ) := mul_one _
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      calc (∑ n ∈ Finset.Icc 1 N, (n.factorization 2 : ℝ)) * Real.log 2
          ≤ (N : ℝ) * 1 := mul_le_mul hfac2 hlog2 (Real.log_nonneg (by norm_num)) N.cast_nonneg
        _ = (N : ℝ) := mul_one _
    have hpart_ge2 :
        ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            (if 2 ≤ n.factorization p then (n.factorization p : ℝ) else 0) * Real.log (p : ℝ) ≤
        16 * (N : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
              ∑ n ∈ Finset.Icc 1 N,
                (if 2 ≤ n.factorization p then (n.factorization p : ℝ) else 0) * Real.log (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
              Real.log (p : ℝ) * (4 * (N : ℝ) / ((p : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr : p.Prime := (Finset.mem_filter.mp hp).2
            rw [← Finset.sum_mul, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
            calc ∑ n ∈ Finset.Icc 1 N,
                    (if 2 ≤ n.factorization p then (n.factorization p : ℝ) else 0)
                ≤ ∑ n ∈ Finset.Icc 1 N,
                    2 * (((Finset.Icc 2 N).filter (fun k => p ^ k ∣ n)).card : ℝ) := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
                  exact factorization_ge_two_le_twice_card hpr hn1 hnN
              _ = 2 * ∑ n ∈ Finset.Icc 1 N,
                    ∑ k ∈ Finset.Icc 2 N, (if p ^ k ∣ n then (1 : ℝ) else 0) := by
                  rw [← Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun n _ => by rw [← Finset.sum_filter]; simp
              _ = 2 * ∑ k ∈ Finset.Icc 2 N,
                    (((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card : ℝ) := by
                  congr 1
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_filter]; simp
              _ ≤ 2 * ∑ k ∈ Finset.Icc 2 N, (N : ℝ) * (1 / ((p : ℝ) ^ k)) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
                  have hc := card_filter_dvd_le_div N (p ^ k) (pow_pos hpr.pos k)
                  have hcast : ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ k) := by
                    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
                    refine (le_div_iff₀ (by positivity)).mpr ?_
                    have hmul : N / p ^ k * p ^ k ≤ N := Nat.div_mul_le_self N (p ^ k)
                    exact_mod_cast hmul
                  have h1 : (((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card : ℝ) ≤
                      (N : ℝ) / ((p : ℝ) ^ k) :=
                    (by exact_mod_cast hc : _ ≤ ((N / p ^ k : ℕ) : ℝ)).trans hcast
                  simpa only [mul_one_div] using h1
              _ = 2 * (N : ℝ) * ∑ k ∈ Finset.Icc 2 N, (1 / ((p : ℝ) ^ k)) := by
                  rw [← Finset.mul_sum, mul_assoc]
              _ ≤ 2 * (N : ℝ) * (2 / ((p : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_two_le hpr.two_le N) (by positivity)
              _ = 4 * (N : ℝ) / ((p : ℝ) ^ 2) := by ring
        _ = 4 * (N : ℝ) * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ 4 * (N : ℝ) * ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => by
              have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
              exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
        _ ≤ 4 * (N : ℝ) * 4 := mul_le_mul_of_nonneg_left (sum_log_div_sq_le_four N) (by positivity)
        _ = 16 * (N : ℝ) := by ring
    linarith

private lemma abs_Slog_sub_Csum_le (N : ℕ) : |Slog N - Csum N| ≤ 21 * (N : ℝ) := by
  have h1 := Slog_sub_Msum_bounds N
  have h2 := Csum_sub_Msum_bounds N
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_Csum_div :
    Filter.Tendsto (fun N : ℕ => Csum N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))))
      Filter.atTop (nhds landauK) := by
  obtain ⟨Cθ, hCθ_pos, hCθ⟩ := exists_theta41_linear_bound
  have hK : 0 < landauK := landauK_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (8 * landauK)
  have hδ : 0 < δ := by positivity
  obtain ⟨Y₀, hY₀⟩ := Metric.tendsto_atTop.mp tendsto_theta41_div δ hδ
  set Y : ℕ := max 1 Y₀
  have hY_pos : 0 < Y := by omega
  have hY_err : ∀ y : ℕ, Y ≤ y → |theta41 y - (y : ℝ) / 2| ≤ δ * (y : ℝ) := by
    intro y hy
    have h1 := hY₀ y ((le_max_right _ _).trans hy)
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    rw [Real.dist_eq] at h1
    have heq : |theta41 y - (y : ℝ) / 2| = |theta41 y / (y : ℝ) - 1 / 2| * (y : ℝ) := by
      have h1 : theta41 y - (y : ℝ) / 2 = (theta41 y / (y : ℝ) - 1 / 2) * (y : ℝ) := by
        field_simp [hy_pos.ne']
      rw [h1, abs_mul, abs_of_pos hy_pos]
    rw [heq]
    exact mul_le_mul_of_nonneg_right h1.le hy_pos.le
  have hCsum_approx : ∀ N : ℕ,
      |Csum N - ((N : ℝ) / 2) * Binv N| ≤
        δ * (N : ℝ) * Binv N + ((1 / 2 + (Cθ + 1) * (Y : ℝ)) * (N : ℝ)) := by
    intro N
    unfold Csum Binv
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.Icc 1 N, (bVal m * theta41 (N / m) - (N : ℝ) / 2 * (bVal m / (m : ℝ)))|
        ≤ ∑ m ∈ Finset.Icc 1 N, |bVal m * theta41 (N / m) - (N : ℝ) / 2 * (bVal m / (m : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 N,
            (δ * (N : ℝ) * (bVal m / (m : ℝ)) + (1 / 2 + (Cθ + 1) * (Y : ℝ))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hfact : bVal m * theta41 (N / m) - (N : ℝ) / 2 * (bVal m / (m : ℝ)) =
              bVal m * (theta41 (N / m) - (N : ℝ) / (2 * (m : ℝ))) := by ring
          rw [hfact, abs_mul, abs_of_nonneg (bVal_nonneg m)]
          have hdiv_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
          have hdiv_gt : (N : ℝ) / (m : ℝ) < ((N / m : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ hm_pos]
            have hlt : N < m * (N / m + 1) := by
              have := Nat.lt_mul_div_succ N (by omega : 0 < m)
              linarith
            have hltR : (N : ℝ) < (m : ℝ) * (((N / m : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
            linarith
          by_cases hbig : Y ≤ N / m
          · have he1 := hY_err (N / m) hbig
            have he2 : |((N / m : ℕ) : ℝ) / 2 - (N : ℝ) / (2 * (m : ℝ))| ≤ 1 / 2 := by
              rw [abs_le]
              have : (N : ℝ) / (2 * (m : ℝ)) = ((N : ℝ) / (m : ℝ)) / 2 := by ring
              rw [this]; constructor <;> linarith
            have he3 : |theta41 (N / m) - (N : ℝ) / (2 * (m : ℝ))| ≤
                δ * ((N : ℝ) / (m : ℝ)) + 1 / 2 := by
              have htri := abs_sub_le (theta41 (N / m)) (((N / m : ℕ) : ℝ) / 2) ((N : ℝ) / (2 * (m : ℝ)))
              have hdm : δ * ((N / m : ℕ) : ℝ) ≤ δ * ((N : ℝ) / (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiv_le hδ.le
              linarith
            calc bVal m * |theta41 (N / m) - (N : ℝ) / (2 * (m : ℝ))|
                ≤ bVal m * (δ * ((N : ℝ) / (m : ℝ)) + 1 / 2) :=
                  mul_le_mul_of_nonneg_left he3 (bVal_nonneg m)
              _ = δ * (N : ℝ) * (bVal m / (m : ℝ)) + bVal m * (1 / 2) := by ring
              _ ≤ δ * (N : ℝ) * (bVal m / (m : ℝ)) + (1 / 2 + (Cθ + 1) * (Y : ℝ)) := by
                  have hbm : bVal m * (1 / 2) ≤ 1 / 2 := by linarith [bVal_le_one m]
                  have hCY : 0 ≤ (Cθ + 1) * (Y : ℝ) := by positivity
                  linarith
          · push Not at hbig
            have hltY : ((N / m : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hbig.le
            have hNm_le : (N : ℝ) / (m : ℝ) ≤ (Y : ℝ) := by
              have h1 : N / m + 1 ≤ Y := by omega
              have h1R : ((N / m : ℕ) : ℝ) + 1 ≤ (Y : ℝ) := by exact_mod_cast h1
              linarith
            have hth_le : theta41 (N / m) ≤ Cθ * (Y : ℝ) :=
              (hCθ (N / m)).trans (mul_le_mul_of_nonneg_left hltY hCθ_pos.le)
            have habs_le : |theta41 (N / m) - (N : ℝ) / (2 * (m : ℝ))| ≤ (Cθ + 1) * (Y : ℝ) := by
              have hth_nn := theta41_nonneg (N / m)
              have hNm_nn : 0 ≤ (N : ℝ) / (2 * (m : ℝ)) := by positivity
              have hNm2 : (N : ℝ) / (2 * (m : ℝ)) ≤ (Y : ℝ) := by
                have : (N : ℝ) / (2 * (m : ℝ)) = ((N : ℝ) / (m : ℝ)) / 2 := by ring
                rw [this]; linarith
              rw [abs_le]
              constructor <;> nlinarith
            have hb_le : bVal m * |theta41 (N / m) - (N : ℝ) / (2 * (m : ℝ))| ≤ (Cθ + 1) * (Y : ℝ) :=
              (mul_le_mul_of_nonneg_right (bVal_le_one m) (abs_nonneg _)).trans (by simpa using habs_le)
            have hterm_nn : 0 ≤ δ * (N : ℝ) * (bVal m / (m : ℝ)) :=
              mul_nonneg (by positivity) (div_nonneg (bVal_nonneg m) hm_pos.le)
            linarith
      _ = δ * (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, bVal m / (m : ℝ)) +
            (1 / 2 + (Cθ + 1) * (Y : ℝ)) * (N : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp only [Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  have hBinv_lim := tendsto_Binv_div_sqrt_log
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqlog_top : Filter.Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b ^ 2), fun x hx => by
      by_cases hb : b ≤ 0
      · exact hb.trans (Real.sqrt_nonneg x)
      · push Not at hb
        rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)⟩).comp hlog_top
  have htail_zero : Filter.Tendsto
      (fun N : ℕ => (1 / 2 + (Cθ + 1) * (Y : ℝ)) / Real.sqrt (Real.log (N : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hsqlog_top).const_mul (1 / 2 + (Cθ + 1) * (Y : ℝ))
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hBinv_lim (min (ε / 2) landauK) (lt_min (by linarith) hK)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htail_zero (ε / 4) (by linarith)
  refine ⟨max 2 (max N1 N2), fun N hN => ?_⟩
  have hN2_ge : 2 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsq_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hden_pos : 0 < (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) := mul_pos hNpos hsq_pos
  have hB1 := hN1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  rw [Real.dist_eq] at hB1
  have hB_close : |Binv N / Real.sqrt (Real.log (N : ℝ)) - 2 * landauK| < ε / 2 :=
    hB1.trans_le (min_le_left _ _)
  have hB_le : Binv N / Real.sqrt (Real.log (N : ℝ)) ≤ 3 * landauK := by
    have h1 := (abs_lt.mp (hB1.trans_le (min_le_right _ _))).2
    linarith
  have hT := hN2 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT
  have hdiv_approx :
      |Csum N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) -
        (1 / 2) * (Binv N / Real.sqrt (Real.log (N : ℝ)))| ≤
      δ * (Binv N / Real.sqrt (Real.log (N : ℝ))) +
        (1 / 2 + (Cθ + 1) * (Y : ℝ)) / Real.sqrt (Real.log (N : ℝ)) := by
    have hlhs :
        |Csum N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) -
          (1 / 2) * (Binv N / Real.sqrt (Real.log (N : ℝ)))| =
        |Csum N - ((N : ℝ) / 2) * Binv N| / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
      have h1 : Csum N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) -
          (1 / 2) * (Binv N / Real.sqrt (Real.log (N : ℝ))) =
          (Csum N - ((N : ℝ) / 2) * Binv N) / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
        field_simp [hNpos.ne', hsq_pos.ne']
      rw [h1, abs_div, abs_of_pos hden_pos]
    rw [hlhs]
    have h1 := div_le_div_of_nonneg_right (hCsum_approx N) hden_pos.le
    rw [add_div] at h1
    have ha : (δ * (N : ℝ) * Binv N) / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) =
        δ * (Binv N / Real.sqrt (Real.log (N : ℝ))) := by
      field_simp [hNpos.ne', hsq_pos.ne']
    have hb : ((1 / 2 + (Cθ + 1) * (Y : ℝ)) * (N : ℝ)) / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) =
        (1 / 2 + (Cθ + 1) * (Y : ℝ)) / Real.sqrt (Real.log (N : ℝ)) := by
      field_simp [hNpos.ne', hsq_pos.ne']
    rwa [ha, hb] at h1
  have hδB : δ * (Binv N / Real.sqrt (Real.log (N : ℝ))) ≤ 3 * ε / 8 := by
    have : δ * (3 * landauK) = 3 * ε / 8 := by
      simp only [δ]; field_simp [hK.ne']
    exact (mul_le_mul_of_nonneg_left hB_le hδ.le).trans_eq this
  have hhalf_close : |(1 / 2) * (Binv N / Real.sqrt (Real.log (N : ℝ))) - landauK| < ε / 4 := by
    have : (1 / 2) * (Binv N / Real.sqrt (Real.log (N : ℝ))) - landauK =
        (1 / 2) * (Binv N / Real.sqrt (Real.log (N : ℝ)) - 2 * landauK) := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  rw [Real.dist_eq]
  have htri := abs_sub_le
    (Csum N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))))
    ((1 / 2) * (Binv N / Real.sqrt (Real.log (N : ℝ))))
    landauK
  linarith

private lemma tendsto_Slog_div :
    Filter.Tendsto (fun N : ℕ => Slog N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))))
      Filter.atTop (nhds landauK) := by
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqlog_top : Filter.Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b ^ 2), fun x hx => by
      by_cases hb : b ≤ 0
      · exact hb.trans (Real.sqrt_nonneg x)
      · push Not at hb
        rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)⟩).comp hlog_top
  have herr_zero : Filter.Tendsto (fun N : ℕ => (21 : ℝ) / Real.sqrt (Real.log (N : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hsqlog_top).const_mul 21
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp tendsto_Csum_div (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp herr_zero (ε / 2) (by linarith)
  refine ⟨max 2 (max N1 N2), fun N hN => ?_⟩
  have hN2_ge : 2 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
  have h1 := hN1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have h2 := hN2 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  rw [Real.dist_eq] at h1 ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  have hdiff :
      |Slog N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) -
        Csum N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ)))| ≤
      21 / Real.sqrt (Real.log (N : ℝ)) := by
    rw [← sub_div, abs_div, abs_of_pos (mul_pos hNpos hsq_pos)]
    calc |Slog N - Csum N| / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ)))
        ≤ (21 * (N : ℝ)) / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) :=
          div_le_div_of_nonneg_right (abs_Slog_sub_Csum_le N) (mul_pos hNpos hsq_pos).le
      _ = 21 / Real.sqrt (Real.log (N : ℝ)) := by field_simp [hNpos.ne', hsq_pos.ne']
  have htri := abs_sub_le
    (Slog N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))))
    (Csum N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))))
    landauK
  linarith

private lemma sum_log_sub_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ)) ≤ (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsp, Finset.sum_insert hnm, sub_self, zero_add]
      have hrew : ∑ n ∈ Finset.Icc 1 k, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
          (∑ n ∈ Finset.Icc 1 k, (Real.log (k : ℝ) - Real.log (n : ℝ))) +
            (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
        have hconst : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
            ∑ _n ∈ Finset.Icc 1 k, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc]; simp
        rw [hconst, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hrew]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        rw [← Real.log_div (by positivity) hk_pos.ne']
        have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']
        rw [hdiv]
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (k : ℝ))
        linarith
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        calc (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
            ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_step hk_pos.le
          _ = 1 := by field_simp [hk_pos.ne']
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      linarith

lemma tendsto_Bcnt_div :
    Filter.Tendsto
      (fun N : ℕ => Bcnt N / ((N : ℝ) / Real.sqrt (Real.log (N : ℝ))))
      Filter.atTop (nhds landauK) := by
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqlog_top : Filter.Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b ^ 2), fun x hx => by
      by_cases hb : b ≤ 0
      · exact hb.trans (Real.sqrt_nonneg x)
      · push Not at hb
        rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)⟩).comp hlog_top
  have herr_zero : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / Real.sqrt (Real.log (N : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    exact (tendsto_inv_atTop_zero.comp hsqlog_top).congr fun N => by simp [one_div]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp tendsto_Slog_div (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp herr_zero (ε / 2) (by linarith)
  refine ⟨max 2 (max N1 N2), fun N hN => ?_⟩
  have hN2_ge : 2 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsq_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have h1 := hN1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have h2 := hN2 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  rw [Real.dist_eq] at h1 ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  have hrew : Bcnt N / ((N : ℝ) / Real.sqrt (Real.log (N : ℝ))) =
      (Bcnt N * Real.log (N : ℝ)) / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
    field_simp [hNpos.ne', hsq_pos.ne']
    rw [Real.sq_sqrt hlog_pos.le]
  have hdiff_nn : 0 ≤ Bcnt N * Real.log (N : ℝ) - Slog N := by
    unfold Bcnt Slog
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN)
    have : bVal n * Real.log (N : ℝ) - bVal n * Real.log (n : ℝ) =
        bVal n * (Real.log (N : ℝ) - Real.log (n : ℝ)) := by ring
    rw [this]
    exact mul_nonneg (bVal_nonneg n) (sub_nonneg.mpr hlog_le)
  have hdiff_le : Bcnt N * Real.log (N : ℝ) - Slog N ≤ (N : ℝ) := by
    unfold Bcnt Slog
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc ∑ n ∈ Finset.Icc 1 N, (bVal n * Real.log (N : ℝ) - bVal n * Real.log (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
          have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN)
          have : bVal n * Real.log (N : ℝ) - bVal n * Real.log (n : ℝ) =
              bVal n * (Real.log (N : ℝ) - Real.log (n : ℝ)) := by ring
          rw [this]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (bVal_le_one n) (sub_nonneg.mpr hlog_le)
      _ ≤ (N : ℝ) := sum_log_sub_le N (by omega)
  have hdiff :
      |Bcnt N / ((N : ℝ) / Real.sqrt (Real.log (N : ℝ))) -
        Slog N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ)))| ≤
      1 / Real.sqrt (Real.log (N : ℝ)) := by
    rw [hrew, ← sub_div, abs_div, abs_of_nonneg hdiff_nn, abs_of_pos (mul_pos hNpos hsq_pos)]
    calc (Bcnt N * Real.log (N : ℝ) - Slog N) / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ)))
        ≤ (N : ℝ) / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))) :=
          div_le_div_of_nonneg_right hdiff_le (mul_pos hNpos hsq_pos).le
      _ = 1 / Real.sqrt (Real.log (N : ℝ)) := by field_simp [hNpos.ne', hsq_pos.ne']
  have htri := abs_sub_le
    (Bcnt N / ((N : ℝ) / Real.sqrt (Real.log (N : ℝ))))
    (Slog N / ((N : ℝ) * Real.sqrt (Real.log (N : ℝ))))
    landauK
  linarith

end Conjectures.Goldbach.Landau1908Ramanujan_aux

theorem Conjectures.Goldbach.Landau1908RamanujanSumsOfTwoSquaresAsymptotic : (letI := Classical.propDecidable;
∃ K : ℝ, 0 < K ∧
  Filter.Tendsto
    (fun Y : ℕ =>
      (1 / Real.sqrt 2) *
        Finset.prod
          ((Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3))
          (fun p : ℕ => (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ (-((1 : ℝ) / 2))))
    Filter.atTop (nhds K) ∧
  Filter.Tendsto
    (fun N : ℕ =>
      ((((Finset.Icc 1 N).filter (fun n : ℕ =>
          ∃ a b : ℕ, a ^ 2 + b ^ 2 = n)).card : ℝ) /
        ((N : ℝ) / Real.sqrt (Real.log (N : ℝ)))))
    Filter.atTop (nhds K)) := by
  let := Classical.propDecidable
  refine ⟨Conjectures.Goldbach.Landau1908Dirichlet.landauK,
    Conjectures.Goldbach.Landau1908Dirichlet.landauK_pos, ?_, ?_⟩
  · refine Conjectures.Goldbach.Landau1908Dirichlet.tendsto_landauK.congr fun Y => ?_
    congr 2
    ext p
    simp
  · refine Conjectures.Goldbach.Landau1908Ramanujan_aux.tendsto_Bcnt_div.congr fun N => ?_
    congr 1
    unfold Conjectures.Goldbach.Landau1908Ramanujan_aux.Bcnt
    rw [← Finset.sum_boole (s := Finset.Icc 1 N) (p := fun n : ℕ => ∃ a b : ℕ, a ^ 2 + b ^ 2 = n)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hn).1)
    unfold Conjectures.Goldbach.Landau1908Dirichlet.bVal
    simp only [hn0, ite_false]
