import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.Moment.FareyErrorSup
/-
Source module: Conjectures.Goldbach.KcDeviationMomentInequality
Original SHA256: 4401aee4fd684b4b7d7f733430a6cbf9d39565590a78a38d6d059e6a8793a369
Change: package-local imports only. All original declarations and attribution below are retained.
-/

/-!
Moment inequality for Goldbach exceptions in an arithmetic progression inside a dyadic window.
Route: the GRH circle-method `2s`-energy bound of the module `SingleNGeneral2sEnergyGrh` (final assembly
re-run with a constant that is uniform in the exponent), the identity between the `2j`-th moment of the
exponential sum and the additive energy, and a pigeonhole reduction of a general progression to a
centred one with even modulus.
-/

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

namespace KcDevMoment

-- @@ defs

/-- Additive energy of order `2j`: the number of pairs `(f, g)` of `j`-tuples from `B` with equal sums. -/
noncomputable def energy (j : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
    if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0

/-- All terms `a + d k`, `k < m`, of the progression lie in `[N, 2N]`. -/
def InWindow (N : ℝ) (a d : ℤ) (m : ℕ) : Prop :=
  ∀ k : ℕ, k ∈ Finset.range m →
    N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N

/-- `B` consists of even terms of the progression that are not sums of two primes. -/
def ExcSet (a d : ℤ) (m : ℕ) (B : Finset ℤ) : Prop :=
  ∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ) ∧ Even n ∧
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n

/-- Uniform centred moment bound with constants `K` and `X₀` (natural exponent `j`, energy form). -/
def CoreBound (K : ℝ) (X₀ : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ X a q H : ℕ, X₀ ≤ X → X ≤ 2 * a → a ≤ X → Even a → 2 ≤ q → Even q → 1 ≤ H →
    2000 * q * H ≤ X →
    ∀ D : Finset ℤ, (∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) →
      (∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) →
      (D.card : ℝ) ^ (2 * j) ≤
        K ^ j * (Real.log (X : ℝ)) ^ (2 * j + 1) * Real.sqrt (H : ℝ) * energy j D

/- The next five lemmas are verbatim copies (renamed) of the private lemmas of the verified module
`Conjectures.Goldbach.SingleNGeneral2sEnergyGrh` (final assembly of the circle-method energy bound). -/

lemma lib_parseval (D : Finset ℤ) :
    ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 = (D.card : ℝ) := by
  have hceq :
      (((∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ)) = (D.card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ α : ℝ, ((‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α) := by
      intro α
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← e_neg, ← e_add]; congr 1; push_cast; ring
    simp_rw [hpt]
    have hint2 : ∀ k₁ k₂ : ℤ, IntervalIntegrable (fun α : ℝ => e (((k₁ - k₂ : ℤ) : ℝ) * α)) volume 0 1 :=
      fun k₁ k₂ => (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset _ _ 0 1 fun k₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
    calc ∑ k₁ ∈ D, ∫ α in (0 : ℝ)..1, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α)
        = ∑ k₁ ∈ D, ∑ k₂ ∈ D, (if k₁ - k₂ = 0 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [intervalIntegral_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
          exact Finset.sum_congr rfl fun k₂ _ => integral_e_int (k₁ - k₂)
      _ = ∑ _k₁ ∈ D, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro k₂ _ hne; simp [sub_ne_zero.mpr hne.symm]
          · intro hnot; exact absurd hk₁ hnot
      _ = (D.card : ℂ) := by simp
  have hre := congrArg Complex.re hceq
  simpa using hre

lemma lib_jensen_rpow {s : ℝ} (hs : 1 ≤ s) (D : Finset ℤ) (hDpos : 1 ≤ D.card) :
    (D.card : ℝ) ^ s ≤ ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDpos
  have hparseval : ∫ α in (0 : ℝ)..1, ‖E α‖ ^ 2 = (D.card : ℝ) := lib_parseval D
  rcases eq_or_lt_of_le hs with rfl | hs1
  · simp only [Real.rpow_one, mul_one]
    have h2 : ∀ α : ℝ, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 : ℝ) = ‖E α‖ ^ 2 := fun α => Real.rpow_two ‖E α‖
    simp_rw [h2]; exact hparseval.ge
  · have hs_pos : 0 < s := by linarith
    have hw1 : 0 ≤ 1 / s := by positivity
    have hw2 : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := (div_le_one hs_pos).mpr hs
      linarith
    have hwsum : 1 / s + (1 - 1 / s) = 1 := by ring
    have hpt : ∀ α : ℝ, ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1) ≤
        (1 / s) * ‖E α‖ ^ (2 * s) + (1 - 1 / s) * (D.card : ℝ) ^ s := by
      intro α
      have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg (norm_nonneg (E α)) (2 * s)) (Real.rpow_nonneg hD_posR.le s) hwsum
      have hL1 : (‖E α‖ ^ (2 * s)) ^ (1 / s) = ‖E α‖ ^ 2 := by
        rw [← Real.rpow_mul (norm_nonneg _), show 2 * s * (1 / s) = (2 : ℝ) by field_simp [hs_pos.ne'], Real.rpow_two]
      have hL2 : ((D.card : ℝ) ^ s) ^ (1 - 1 / s) = (D.card : ℝ) ^ (s - 1) := by
        rw [← Real.rpow_mul hD_posR.le]; congr 1; field_simp [hs_pos.ne']
      rwa [hL1, hL2] at hy
    have hint1 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1)) volume 0 1 :=
      ((hE_cont.norm.pow 2).mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ (2 * s)) volume 0 1 :=
      (hE_cont.norm.rpow_const (fun _ => Or.inr (by linarith))).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on zero_le_one hint1
      ((hint2.const_mul (1 / s)).add intervalIntegrable_const) (fun α _ => hpt α)
    rw [intervalIntegral.integral_mul_const, hparseval,
      intervalIntegral.integral_add (hint2.const_mul (1 / s)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
    have hpow_add : (D.card : ℝ) * (D.card : ℝ) ^ (s - 1) = (D.card : ℝ) ^ s := by
      conv_lhs => arg 1; rw [← Real.rpow_one (D.card : ℝ)]
      rw [← Real.rpow_add hD_posR]; congr 1; ring
    rw [hpow_add] at hm
    have h1 : (1 / s) * (D.card : ℝ) ^ s ≤ (1 / s) * ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul, one_mul] at h2
    exact h2

lemma lib_holder_rpow {s : ℝ} (hs : 1 ≤ s) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hg_cont : Continuous g)
    (hf_nn : ∀ α, 0 ≤ f α) (hg_nn : ∀ α, 0 ≤ g α)
    (hf_bd : ∃ M : ℝ, ∀ α, f α ≤ M)
    (hI_f : ∫ α in (0 : ℝ)..1, (f α) ^ (2 * s / (2 * s - 1)) ≤ A)
    (hI_g : ∫ α in (0 : ℝ)..1, (g α) ^ (2 * s) ≤ B) :
    ∫ α in (0 : ℝ)..1, f α * g α ≤ A ^ ((2 * s - 1) / (2 * s)) * B ^ (1 / (2 * s)) := by
  set p : ℝ := 2 * s / (2 * s - 1)
  set q : ℝ := 2 * s
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp_pos : 0 < p := div_pos h2s_pos h2sm1_pos
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 / q := by positivity
  have hwsum : 1 / p + 1 / q = 1 := by dsimp only [p, q]; field_simp [h2s_pos.ne', h2sm1_pos.ne']; ring
  have hpt : ∀ α : ℝ, f α * g α / (A ^ (1 / p) * B ^ (1 / q)) ≤
      (1 / p) * ((f α) ^ p / A) + (1 / q) * ((g α) ^ q / B) := by
    intro α
    have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (div_nonneg (Real.rpow_nonneg (hf_nn α) p) hA.le)
      (div_nonneg (Real.rpow_nonneg (hg_nn α) q) hB.le) hwsum
    have hL1 : ((f α) ^ p / A) ^ (1 / p) = f α / A ^ (1 / p) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hf_nn α) p) hA.le,
        ← Real.rpow_mul (hf_nn α), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hL2 : ((g α) ^ q / B) ^ (1 / q) = g α / B ^ (1 / q) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hg_nn α) q) hB.le,
        ← Real.rpow_mul (hg_nn α), mul_one_div_cancel h2s_pos.ne', Real.rpow_one]
    rw [hL1, hL2, div_mul_div_comm] at hy
    exact hy
  obtain ⟨M, hM⟩ := hf_bd
  have hMnn : 0 ≤ M := (hf_nn 0).trans (hM 0)
  have hfg_int : IntervalIntegrable (fun α : ℝ => f α * g α) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hgb : ∃ Mg : ℝ, ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ≤ Mg := by
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      exact ⟨Mg, fun α hα => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg α hα)⟩
    obtain ⟨Mg, hMg⟩ := hgb
    have hMgnn : 0 ≤ Mg := (hg_nn 0).trans (hMg 0 ⟨le_rfl, zero_le_one⟩)
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine (integrable_const (M * Mg)).mono' (hf_meas.mul hg_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn α) (hg_nn α))]
    exact mul_le_mul (hM α) (hMg α ⟨hα.1.le, hα.2⟩) (hg_nn α) hMnn
  have hfp_int : IntervalIntegrable (fun α : ℝ => (f α) ^ p) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hm_fp : AEStronglyMeasurable (fun α : ℝ => (f α) ^ p) (volume.restrict (Set.Ioc 0 1)) :=
      (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable hf_meas
    refine (integrable_const (M ^ p)).mono' hm_fp (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn α) p)]
    exact Real.rpow_le_rpow (hf_nn α) (hM α) hp_pos.le
  have hgq_int : IntervalIntegrable (fun α : ℝ => (g α) ^ q) volume 0 1 :=
    (hg_cont.rpow_const (fun _ => Or.inr h2s_pos.le)).intervalIntegrable 0 1
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hfg_int.div_const _)
    (((hfp_int.div_const A).const_mul (1 / p)).add ((hgq_int.div_const B).const_mul (1 / q)))
    (fun α _ => hpt α)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hfp_int.div_const A).const_mul (1 / p)) ((hgq_int.div_const B).const_mul (1 / q)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_div] at hm
  have hRHS1 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) + (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 := by
    have h1 : (∫ α in (0 : ℝ)..1, (f α) ^ p) / A ≤ 1 := (div_le_one hA).mpr hI_f
    have h2 : (∫ α in (0 : ℝ)..1, (g α) ^ q) / B ≤ 1 := (div_le_one hB).mpr hI_g
    have h3 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) ≤ 1 / p := by
      have := mul_le_mul_of_nonneg_left h1 hw1; rwa [mul_one] at this
    have h4 : (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 / q := by
      have := mul_le_mul_of_nonneg_left h2 hw2; rwa [mul_one] at this
    linarith
  have hcomb := hm.trans hRHS1
  have hden_pos : 0 < A ^ (1 / p) * B ^ (1 / q) := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hres := (div_le_one hden_pos).mp hcomb
  have h1p : 1 / p = (2 * s - 1) / (2 * s) := by dsimp only [p]; field_simp [h2s_pos.ne', h2sm1_pos.ne']
  rwa [h1p] at hres

lemma lib_aestronglyMeasurable_Herr (X a q H Q : ℕ) (hH : 1 ≤ H) :
    AEStronglyMeasurable (fun α : ℝ => H_err X a q H Q α) (volume.restrict (Set.Ioc 0 1)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hD_meas : Measurable (fun β : ℝ => G_M X a q Q β - G X a q β) := by
    have hGM : Measurable (G_M X a q Q) := by
      have hbase : Measurable (G_M_base X a q Q) := by
        unfold G_M_base
        have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
            Measurable (fun x : ℝ => (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
              (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum) := by
          intro L
          induction L with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico).add ih
        exact haux (fareyArcs Q)
      unfold G_M
      exact hbase.comp (measurable_id.sub
        ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
          (Int.measurable_floor.comp (measurable_id.add measurable_const))))
    exact hGM.sub (continuous_G X a q).measurable
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  have hm2 : Measurable (Function.uncurry fun α η : ℝ =>
      ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) :=
    ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
      (hD_meas.comp (measurable_fst.sub measurable_snd))
  have hsm := hm2.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))
  have heq : (fun α : ℝ => H_err X a q H Q α) =
      (fun α : ℝ => ∫ η in Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
        Function.uncurry (fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) (α, η)) := by
    ext α; unfold H_err; dsimp only [Function.uncurry]; exact intervalIntegral.integral_of_le hlo_le_hi
  rw [heq]
  exact hsm.aestronglyMeasurable

lemma lib_large_H_bound {C_sup C_pp s : ℝ} (hCsup_pos : 0 < C_sup) (hCpp_pos : 0 < C_pp) (hs : 1 ≤ s)
    (hCsup : ∀ (X a q H : ℕ) (α : ℝ), 2000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ‖H_err X a q H Q α‖ ≤ C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hCpp : ∀ X : ℕ, ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n ≤ C_pp * Real.sqrt (X : ℝ))
    {X a q H : ℕ} (hX0 : max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100) ≤ X)
    (hXa : X ≤ 2 * a) (haX : a ≤ X) (ha_even : Even a)
    (hq2 : 2 ≤ q) (hq_even : Even q) (hH400 : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    {D : Finset ℤ} (hD1 : 1 ≤ D.card)
    (hD_box : ∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ))
    (hD_no : ∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) :
    (D.card : ℝ) ^ (2 * s) ≤
      ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
        ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  have hX2000 : 2000 ≤ X := (le_max_left _ _).trans hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq1 : 1 ≤ q := by omega
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2000
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
  have hJ : (D.card : ℝ) ^ s ≤ I_E := lib_jensen_rpow hs D hD1
  have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s) hJ
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊
  have hsqrtH_ge20 : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ1 : 1 ≤ Q := (show 1 ≤ 5 by omega).trans (Nat.le_floor (by linarith))
  have hqQ_leX : q * Q ≤ X := by
    have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
    have h1 : (Q : ℝ) ≤ (H : ℝ) := by
      have : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have h1' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq hHpos.le] at this
      linarith
    have hQ_leH : Q ≤ H := by exact_mod_cast h1
    have hqQH : q * Q ≤ q * H := Nat.mul_le_mul_left q hQ_leH
    nlinarith [h2000, hqQH]
  have hpp_small : 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (1 / 80000 : ℝ) * (X : ℝ) := by
    have hX_ge : (640000 * C_pp + 10) ^ 4 ≤ (X : ℝ) := by
      have h1 : ⌈(640000 * C_pp + 10) ^ 4⌉₊ ≤ X :=
        (by omega : ⌈(640000 * C_pp + 10) ^ 4⌉₊ ≤ max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100)).trans hX0
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hrt2 : (640000 * C_pp + 10) ^ 2 ≤ Real.sqrt (X : ℝ) := by
      have h := Real.sqrt_le_sqrt hX_ge
      rwa [show (640000 * C_pp + 10) ^ 4 = ((640000 * C_pp + 10) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)] at h
    have hrt4 : 640000 * C_pp + 10 ≤ Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h := Real.sqrt_le_sqrt hrt2
      rwa [Real.sqrt_sq (by positivity)] at h
    have hlog_rt4 : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) ≤ Real.sqrt (Real.sqrt (X : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hXpos))).trans (by linarith)
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hXpos.le] at h1
      linarith
    have hsq4 : Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)) = Real.sqrt (X : ℝ) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hsq2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    calc 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ)
        ≤ 2 * C_pp * Real.sqrt (X : ℝ) * (4 * Real.sqrt (Real.sqrt (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_rt4 (by positivity)
      _ = (1 / 80000 : ℝ) * (640000 * C_pp) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by ring
      _ ≤ (1 / 80000 : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by
          have hnn : 0 ≤ (1 / 80000 : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by positivity
          nlinarith only [hrt4, hnn]
      _ = (1 / 80000 : ℝ) * (Real.sqrt (X : ℝ) * (Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)))) := by ring
      _ = (1 / 80000 : ℝ) * (X : ℝ) := by rw [hsq4, hsq2]
  have hk_lower : ∀ k ∈ D,
      (1 / 240000 : ℝ) * (X : ℝ) ≤ (∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := by
    intro k hk
    have hbox := hD_box k hk
    have hpos_n : (0 : ℤ) ≤ (a : ℤ) + (q : ℤ) * k := by
      have h1 : (q : ℤ) * (-(H : ℤ)) ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left hbox.1 (by omega)
      have h2 : (2000 : ℤ) * (q : ℤ) * (H : ℤ) ≤ (X : ℤ) := by exact_mod_cast h2000
      have h3 : (X : ℤ) ≤ 2 * (a : ℤ) := by exact_mod_cast hXa
      nlinarith only [h1, h2, h3, show (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) by positivity]
    set n : ℕ := ((a : ℤ) + (q : ℤ) * k).toNat
    have hn_eq : (n : ℤ) = (a : ℤ) + (q : ℤ) * k := Int.toNat_of_nonneg hpos_n
    have hno_n : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = n := by
      rintro ⟨p₁, p₂, hp₁, hp₂, hsum⟩
      exact hD_no k hk ⟨p₁, p₂, hp₁, hp₂, by omega⟩
    have hfour := integral_Herr_mul_e (X := X) (Q := Q) hq1 hH1 hn_eq
    rw [hfour, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.ofReal_re]
    have hM := farey_main_term_lower hX2000 hXa haX ha_even hq2 hq_even hH400 h2000 hbox.1 hbox.2
    have hR := goldbachR_le_prime_power hCpp (by omega : 2 ≤ X) hno_n
    have hphi := phiPhys_ge_on_H hH1 hbox.1 hbox.2
    have hdiff : (1 / 80000 : ℝ) * (X : ℝ) ≤
        (∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), G_M X a q Q β * e (-((k : ℝ) * β))).re -
          goldbachR X n := by linarith only [hM, hR, hpp_small]
    nlinarith only [hphi, hdiff, hXpos]
  have hH_meas : AEStronglyMeasurable (fun α : ℝ => H_err X a q H Q α) (volume.restrict (Set.Ioc 0 1)) :=
    lib_aestronglyMeasurable_Herr X a q H Q hH1
  set M_inf : ℝ := C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  set M_1 : ℝ := 18 * (X : ℝ) * Real.log (X : ℝ)
  have hMinf_pos : 0 < M_inf := by positivity
  have hM1_pos : 0 < M_1 := by positivity
  have hH_sup : ∀ α : ℝ, ‖H_err X a q H Q α‖ ≤ M_inf := fun α =>
    hCsup X a q H α hX2000 hq2 hH400 h2000
  have hH_L1 : ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ≤ M_1 :=
    integral_Herr_L1_le (by omega) hq1 hH1 hQ1 hqQ_leX
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hH_int_e : ∀ k ∈ D, IntervalIntegrable (fun α : ℝ => H_err X a q H Q α * e (-((k : ℝ) * α))) volume 0 1 := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const M_inf).mono'
      (hH_meas.mul (continuous_e.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun α => by rw [norm_mul, norm_e, mul_one]; exact hH_sup α)
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hsum_lower : (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ)) ≤ ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ * ‖E α‖ := by
    have h1 : (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ)) ≤
        (∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := by
      rw [Complex.re_sum]
      calc (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ))
          = ∑ _k ∈ D, (1 / 240000 : ℝ) * (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ D, (∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := Finset.sum_le_sum hk_lower
    have hsum_eq : ∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α)) =
        ∫ α in (0 : ℝ)..1, H_err X a q H Q α * starRingEnd ℂ (E α) := by
      rw [← intervalIntegral_sum_finset _ _ 0 1 hH_int_e]
      refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp only [E]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← e_neg]
    rw [hsum_eq] at h1
    have h2 := h1.trans (Complex.re_le_norm _)
    have h3 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun α => H_err X a q H Q α * starRingEnd ℂ (E α)) zero_le_one
    have h4 : (∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α * starRingEnd ℂ (E α)‖) =
        ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ * ‖E α‖ :=
      intervalIntegral.integral_congr fun α _ => by rw [norm_mul, Complex.norm_conj]
    exact h2.trans (h3.trans_eq h4)
  set p' : ℝ := 2 * s / (2 * s - 1)
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp'_sub1 : p' - 1 = 1 / (2 * s - 1) := by dsimp only [p']; field_simp [h2sm1_pos.ne']; ring
  have hp'_pos : 0 < p' := div_pos h2s_pos h2sm1_pos
  set A_p : ℝ := M_inf ^ (p' - 1) * M_1
  have hAp_pos : 0 < A_p := mul_pos (Real.rpow_pos_of_pos hMinf_pos _) hM1_pos
  have hH_Lp : ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ^ p' ≤ A_p := by
    have hpt : ∀ α : ℝ, ‖H_err X a q H Q α‖ ^ p' ≤ M_inf ^ (p' - 1) * ‖H_err X a q H Q α‖ := fun α => by
      by_cases h0 : ‖H_err X a q H Q α‖ = 0
      · rw [h0, Real.zero_rpow hp'_pos.ne', mul_zero]
      · have hpos : 0 < ‖H_err X a q H Q α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsp : ‖H_err X a q H Q α‖ ^ p' = ‖H_err X a q H Q α‖ ^ (p' - 1) * ‖H_err X a q H Q α‖ := by
          conv_rhs => arg 2; rw [← Real.rpow_one ‖H_err X a q H Q α‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) (by rw [hp'_sub1]; positivity)) (norm_nonneg _)
    have hLp_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖ ^ p') volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const (M_inf ^ p')).mono'
        ((Real.continuous_rpow_const hp'_pos.le).comp_aestronglyMeasurable hH_meas.norm)
        (Filter.Eventually.of_forall fun α => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p')]
          exact Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) hp'_pos.le)
    have hL1_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const M_inf).mono' hH_meas.norm
        (Filter.Eventually.of_forall fun α => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hH_sup α)
    have hm := intervalIntegral.integral_mono_on zero_le_one hLp_int (hL1_int.const_mul _) (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hH_L1 (Real.rpow_nonneg hMinf_pos.le _))
  have hhold := lib_holder_rpow hs hAp_pos hI_E_pos
    (fun α => ‖H_err X a q H Q α‖) (fun α => ‖E α‖) hH_meas.norm hE_cont.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ⟨M_inf, hH_sup⟩ hH_Lp le_rfl
  have hmain := hsum_lower.trans hhold
  have hpow := Real.rpow_le_rpow (by positivity) hmain h2s_pos.le
  rw [Real.mul_rpow (Nat.cast_nonneg D.card) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hAp_pos.le _) (Real.rpow_nonneg hI_E_pos.le _),
    ← Real.rpow_mul hAp_pos.le, ← Real.rpow_mul hI_E_pos.le,
    div_mul_cancel₀ _ h2s_pos.ne', one_div_mul_cancel h2s_pos.ne', Real.rpow_one] at hpow
  have hAp_pow : A_p ^ (2 * s - 1) =
      C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
    dsimp only [A_p]
    rw [Real.mul_rpow (Real.rpow_nonneg hMinf_pos.le _) hM1_pos.le,
      ← Real.rpow_mul hMinf_pos.le, hp'_sub1, one_div_mul_cancel h2sm1_pos.ne', Real.rpow_one]
    dsimp only [M_inf, M_1]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 18 * (X : ℝ)) (by linarith),
      Real.mul_rpow (by norm_num) hXpos.le]
    have hX_comb : (X : ℝ) * (X : ℝ) ^ (2 * s - 1) = (X : ℝ) ^ (2 * s) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have hL_comb : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1) = (Real.log (X : ℝ)) ^ (2 * s + 1) := by
      rw [← Real.rpow_two (Real.log (X : ℝ)), ← Real.rpow_add (by linarith)]; congr 1; ring
    calc C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          ((18 : ℝ) ^ (2 * s - 1) * (X : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s - 1))
        = C_sup * (18 : ℝ) ^ (2 * s - 1) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1)) *
            Real.sqrt (H : ℝ) * ((X : ℝ) * (X : ℝ) ^ (2 * s - 1)) := by ring
      _ = C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
          rw [hL_comb, hX_comb]
  rw [hAp_pow] at hpow
  have hX2s_pos : 0 < (X : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos hXpos (2 * s)
  have hscale_L : ((1 / 240000 : ℝ) * (X : ℝ)) ^ (2 * s) = ((240000 : ℝ) ^ (2 * s))⁻¹ * (X : ℝ) ^ (2 * s) := by
    rw [Real.mul_rpow (by norm_num) hXpos.le, one_div, Real.inv_rpow (by norm_num)]
  rw [hscale_L] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 240000) (2 * s))
  have h240_ne : (240000 : ℝ) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (2 * s)).ne'
  have hcancel_L : (D.card : ℝ) ^ (2 * s) * (((240000 : ℝ) ^ (2 * s))⁻¹ * (X : ℝ) ^ (2 * s)) * (240000 : ℝ) ^ (2 * s) =
      (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) := by
    calc _ = (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) * (((240000 : ℝ) ^ (2 * s))⁻¹ * (240000 : ℝ) ^ (2 * s)) := by ring
      _ = (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) := by rw [inv_mul_cancel₀ h240_ne, mul_one]
  have hcancel_R : C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) *
        I_E * (240000 : ℝ) ^ (2 * s) =
      ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) * (Real.log (X : ℝ)) ^ (2 * s + 1) *
        Real.sqrt (H : ℝ) * I_E * (X : ℝ) ^ (2 * s) := by ring
  rw [hcancel_L, hcancel_R] at hmul
  exact le_of_mul_le_mul_right hmul hX2s_pos

/- Proved helper lemmas (complete; shared by all segments). -/

lemma energy_nonneg (j : ℕ) (B : Finset ℤ) : 0 ≤ energy j B := by
  unfold energy
  exact Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ => by split_ifs <;> norm_num

/-- Diagonal lower bound. -/
lemma energy_ge_card_pow (j : ℕ) (B : Finset ℤ) : (B.card : ℝ) ^ j ≤ energy j B := by
  unfold energy
  have h : ∀ f ∈ Fintype.piFinset (fun _ : Fin j => B),
      (1 : ℝ) ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
        if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0 := by
    intro f hf
    have h1 := Finset.single_le_sum
      (f := fun g : Fin j → ℤ => if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0)
      (fun g _ => by split_ifs <;> norm_num) hf
    simpa using h1
  calc (B.card : ℝ) ^ j = ((Fintype.piFinset (fun _ : Fin j => B)).card : ℝ) := by
        rw [Fintype.card_piFinset_const]; push_cast; rfl
    _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum h

lemma energy_mono (j : ℕ) {D B : Finset ℤ} (h : D ⊆ B) : energy j D ≤ energy j B := by
  unfold energy
  have hsub : Fintype.piFinset (fun _ : Fin j => D) ⊆ Fintype.piFinset (fun _ : Fin j => B) :=
    Fintype.piFinset_subset _ _ (fun _ => h)
  refine le_trans (Finset.sum_le_sum fun f _ =>
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => by split_ifs <;> norm_num)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun f _ _ => Finset.sum_nonneg fun g _ => by split_ifs <;> norm_num)

lemma sum_affine (j : ℕ) (n0 q : ℤ) (f : Fin j → ℤ) :
    ∑ i : Fin j, (n0 + q * f i) = (j : ℤ) * n0 + q * ∑ i : Fin j, f i := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

/-- A product of additive characters is the character of the sum. -/
lemma e_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ) (α : ℝ) :
    ∏ i ∈ s, e ((f i : ℝ) * α) = e (((∑ i ∈ s, f i : ℤ) : ℝ) * α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← e_add]
    congr 1; push_cast; ring

/-- The `j`-th power of the exponential sum over `D`, expanded over `j`-tuples. -/
lemma expSum_pow (j : ℕ) (D : Finset ℤ) (α : ℝ) :
    (∑ k ∈ D, e ((k : ℝ) * α)) ^ j =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => D), e (((∑ i : Fin j, f i : ℤ) : ℝ) * α) := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun f _ => ?_
  exact e_prod_eq Finset.univ (fun i => f i) α

/-- Orthogonality for a double sum of characters with integer frequencies `F f - F g`. -/
lemma integral_double_e {ι : Type*} (P : Finset ι) (F : ι → ℤ) :
    ∫ α in (0 : ℝ)..1, ∑ f ∈ P, ∑ g ∈ P, e (((F f - F g : ℤ) : ℝ) * α) =
      ∑ f ∈ P, ∑ g ∈ P, if F f = F g then (1 : ℂ) else 0 := by
  have hint : ∀ f g : ι,
      IntervalIntegrable (fun α : ℝ => e (((F f - F g : ℤ) : ℝ) * α)) volume 0 1 :=
    fun f g => (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral_sum_finset _ _ 0 1 fun f _ =>
    intervalIntegrable_sum_finset _ _ 0 1 fun g _ => hint f g]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [intervalIntegral_sum_finset _ _ 0 1 fun g _ => hint f g]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_e_int (F f - F g)]
  simp only [sub_eq_zero]

lemma log_three_N_ge_one {N : ℝ} (hN : 3 ≤ N) : 1 ≤ Real.log (3 * N) := by
  have h1 : Real.exp 1 ≤ 3 * N := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

lemma card_le_m (a d : ℤ) (m : ℕ) (B : Finset ℤ)
    (hB : ∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ)) : B.card ≤ m := by
  have hsub : B ⊆ (Finset.range m).image (fun k : ℕ => a + d * (k : ℤ)) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := hB n hn
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  calc B.card ≤ ((Finset.range m).image (fun k : ℕ => a + d * (k : ℤ))).card := Finset.card_le_card hsub
    _ ≤ (Finset.range m).card := Finset.card_image_le
    _ = m := Finset.card_range m

lemma card_le_N {N : ℝ} (hN : 0 ≤ N) (B : Finset ℤ)
    (hB : ∀ n ∈ B, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) : (B.card : ℝ) ≤ N + 1 := by
  have hsub : B ⊆ Finset.Icc ⌈N⌉ ⌊2 * N⌋ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hB n hn
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have h1 : ((B.card : ℕ) : ℤ) ≤ max (⌊2 * N⌋ + 1 - ⌈N⌉) 0 := by
    have h : ((⌊2 * N⌋ + 1 - ⌈N⌉).toNat : ℤ) = max (⌊2 * N⌋ + 1 - ⌈N⌉) 0 := Int.toNat_eq_max _
    rw [← h]; exact_mod_cast hcard
  have h2 : ((max (⌊2 * N⌋ + 1 - ⌈N⌉) 0 : ℤ) : ℝ) ≤ N + 1 := by
    rw [Int.cast_max]; push_cast
    apply max_le
    · have h3 := Int.floor_le (2 * N); have h4 := Int.le_ceil N; linarith
    · linarith
  have h5 : (((B.card : ℕ) : ℤ) : ℝ) ≤ ((max (⌊2 * N⌋ + 1 - ⌈N⌉) 0 : ℤ) : ℝ) := by exact_mod_cast h1
  have h6 : (((B.card : ℕ) : ℤ) : ℝ) = (B.card : ℝ) := by push_cast; rfl
  linarith

lemma step_bound {N : ℝ} (a d : ℤ) (m : ℕ) (hm : 2 ≤ m) (hAP : InWindow N a d m) :
    |(d : ℝ)| * ((m : ℝ) - 1) ≤ N := by
  have h0 := hAP 0 (Finset.mem_range.mpr (by omega))
  have h1 := hAP (m - 1) (Finset.mem_range.mpr (by omega))
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  push_cast at h0 h1
  rw [hm1] at h1
  simp only [mul_zero, add_zero] at h0
  have hmpos : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [← abs_of_nonneg hmpos, ← abs_mul, abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma size_bound {N : ℝ} (a d : ℤ) (m : ℕ) (hm : 2 ≤ m) (hAP : InWindow N a d m) {n0 : ℤ}
    (hn0 : N ≤ (n0 : ℝ)) : 4000 * |d| * ((m / 8000 : ℕ) : ℤ) ≤ n0 := by
  have hstep := step_bound a d m hm hAP
  have hw : (4000 : ℤ) * ((m / 8000 : ℕ) : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hd0 : (0 : ℤ) ≤ |d| := abs_nonneg d
  have h1 : 4000 * |d| * ((m / 8000 : ℕ) : ℤ) ≤ |d| * ((m : ℤ) - 1) := by nlinarith
  have h2 : ((|d| * ((m : ℤ) - 1) : ℤ) : ℝ) ≤ (n0 : ℝ) := by
    push_cast; linarith
  have h3 : |d| * ((m : ℤ) - 1) ≤ n0 := by exact_mod_cast h2
  linarith

/-- Two indices with the same parity and in the same block of length `w` differ by `2 u`, `|u| ≤ w`. -/
lemma same_label_shift {k k0 w : ℕ} (hw1 : 1 ≤ w) (h2 : k % 2 = k0 % 2) (hw : k / w = k0 / w) :
    ∃ u : ℤ, (k : ℤ) - (k0 : ℤ) = 2 * u ∧ -(w : ℤ) ≤ u ∧ u ≤ (w : ℤ) := by
  have e1 := Nat.div_add_mod k w
  have e2 := Nat.div_add_mod k0 w
  have l1 := Nat.mod_lt k (by omega : 0 < w)
  have l2 := Nat.mod_lt k0 (by omega : 0 < w)
  rw [hw] at e1
  refine ⟨((k : ℤ) - (k0 : ℤ)) / 2, by omega, by omega, by omega⟩

/-- From the product form to the quotient form of the target. -/
lemma div_form {x E L C0 C : ℝ} {m j : ℕ} (hL : 1 ≤ L) (hC0 : 0 < C0) (hC : C0 ≤ C) (hm : 1 ≤ m)
    (hE : 0 ≤ E) (h : x ^ (2 * j) ≤ C0 ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * E) :
    E ≥ x ^ (2 * j) / (Real.sqrt (m : ℝ) * L * (C * L ^ 2) ^ j) := by
  have hL0 : 0 < L := by linarith
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hCpos : 0 < C := lt_of_lt_of_le hC0 hC
  have hden : 0 < Real.sqrt (m : ℝ) * L * (C * L ^ 2) ^ j := by positivity
  rw [ge_iff_le, div_le_iff₀ hden]
  have hpow : C0 ^ j ≤ C ^ j := pow_le_pow_left₀ hC0.le hC j
  have hrest : 0 ≤ L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * E := by positivity
  calc x ^ (2 * j) ≤ C0 ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * E := h
    _ = C0 ^ j * (L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * E) := by ring
    _ ≤ C ^ j * (L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * E) := mul_le_mul_of_nonneg_right hpow hrest
    _ = E * (Real.sqrt (m : ℝ) * L * (C * L ^ 2) ^ j) := by
        rw [mul_pow, ← pow_mul]; ring

/-- Small sets: the diagonal bound suffices. -/
lemma trivial_case {C N : ℝ} (hC : 1 ≤ C) (hN : 3 ≤ N) {m : ℕ} (hm : 2 ≤ m) (B : Finset ℤ)
    (hBC : (B.card : ℝ) ≤ C) (j : ℕ) :
    energy j B ≥ (B.card : ℝ) ^ (2 * j) /
      (Real.sqrt (m : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2) ^ j) := by
  have hL := log_three_N_ge_one hN
  have hE := energy_nonneg j B
  refine div_form hL (by linarith) le_rfl (by omega) hE ?_
  have h1 : (B.card : ℝ) ^ j ≤ C ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hBC j
  have h2 := energy_ge_card_pow j B
  have hsm : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ m))
  have hLp : 1 ≤ (Real.log (3 * N)) ^ (2 * j + 1) := one_le_pow₀ hL
  have hCj : 0 ≤ C ^ j := by positivity
  have hfac : C ^ j ≤ C ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) := by
    calc C ^ j = C ^ j * 1 * 1 := by ring
      _ ≤ C ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLp hCj) hsm zero_le_one (by positivity)
  calc (B.card : ℝ) ^ (2 * j) = (B.card : ℝ) ^ j * (B.card : ℝ) ^ j := by rw [two_mul, pow_add]
    _ ≤ C ^ j * energy j B := mul_le_mul h1 h2 (by positivity) hCj
    _ ≤ C ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B :=
        mul_le_mul_of_nonneg_right hfac hE

/-- The core bound applied to a centred progression `n0 + 2 |d| t`, `|t| ≤ w`, in integer form. -/
lemma centred_apply {K : ℝ} {X₀ : ℕ} (hcore : CoreBound K X₀) {j : ℕ} (hj : 1 ≤ j) {n0 d : ℤ} {w : ℕ}
    (hd : d ≠ 0) (hw : 1 ≤ w) (hX : (X₀ : ℤ) ≤ n0) (hev : Even n0)
    (hsize : 4000 * |d| * (w : ℤ) ≤ n0) (T : Finset ℤ)
    (hT : ∀ t ∈ T, -(w : ℤ) ≤ t ∧ t ≤ (w : ℤ) ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n0 + (2 * |d|) * t) :
    (T.card : ℝ) ^ (2 * j) ≤
      K ^ j * (Real.log (n0 : ℝ)) ^ (2 * j + 1) * Real.sqrt (w : ℝ) * energy j T := by
  have hd1 : 1 ≤ |d| := Int.one_le_abs hd
  have hw1 : (1 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw
  have hn0pos : 0 < n0 := by nlinarith
  have hcast : ((n0.toNat : ℕ) : ℤ) = n0 := Int.toNat_of_nonneg hn0pos.le
  have hq : ((2 * d.natAbs : ℕ) : ℤ) = 2 * |d| := by
    push_cast; ring
  have hr : ((n0.toNat : ℕ) : ℝ) = (n0 : ℝ) := by
    have h : (((n0.toNat : ℕ) : ℤ) : ℝ) = (n0 : ℝ) := by rw [hcast]
    exact_mod_cast h
  have hevN : Even n0.toNat := by
    have h : Even ((n0.toNat : ℕ) : ℤ) := by rw [hcast]; exact hev
    exact_mod_cast h
  have hq2 : 2 ≤ 2 * d.natAbs := by
    have := Int.natAbs_pos.mpr hd; omega
  have hsz : 2000 * (2 * d.natAbs) * w ≤ n0.toNat := by
    zify; rw [hcast]; linarith
  have h := hcore j hj n0.toNat n0.toNat (2 * d.natAbs) w
    ((Int.le_toNat hn0pos.le).mpr hX) (by omega) le_rfl hevN hq2 (even_two_mul _) hw hsz T
    (fun t ht => ⟨(hT t ht).1, (hT t ht).2.1⟩)
    (fun t ht => by rw [hcast, hq]; exact (hT t ht).2.2)
  rwa [hr] at h

/-- Pure inequality bookkeeping for the reduction step. -/
lemma combine_bound {b t K L0 L sw sm ET EB : ℝ} {j : ℕ} (hb : 0 ≤ b) (hbt : b ≤ 32002 * t)
    (hK : 1 ≤ K) (hL0 : 0 ≤ L0) (hL : L0 ≤ L) (hsw : 0 ≤ sw) (hsm : sw ≤ sm) (hET : 0 ≤ ET)
    (hE : ET ≤ EB) (h : t ^ (2 * j) ≤ K ^ j * L0 ^ (2 * j + 1) * sw * ET) :
    b ^ (2 * j) ≤ (32002 ^ 2 * K) ^ j * L ^ (2 * j + 1) * sm * EB := by
  have h1 : b ^ (2 * j) ≤ (32002 * t) ^ (2 * j) := pow_le_pow_left₀ hb hbt _
  have h2 : (32002 * t) ^ (2 * j) = (32002 ^ 2) ^ j * t ^ (2 * j) := by rw [mul_pow, pow_mul]
  have hKj : 0 ≤ K ^ j := by positivity
  have hLp : L0 ^ (2 * j + 1) ≤ L ^ (2 * j + 1) := pow_le_pow_left₀ hL0 hL _
  have hLp0 : 0 ≤ L0 ^ (2 * j + 1) := by positivity
  have hL' : 0 ≤ L ^ (2 * j + 1) := hLp0.trans hLp
  have h3 : K ^ j * L0 ^ (2 * j + 1) * sw * ET ≤ K ^ j * L ^ (2 * j + 1) * sm * EB :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hLp hKj) hsm hsw (mul_nonneg hKj hL')) hE hET
      (mul_nonneg (mul_nonneg hKj hL') (hsw.trans hsm))
  calc b ^ (2 * j) ≤ (32002 ^ 2) ^ j * t ^ (2 * j) := by rw [← h2]; exact h1
    _ ≤ (32002 ^ 2) ^ j * (K ^ j * L ^ (2 * j + 1) * sm * EB) :=
        mul_le_mul_of_nonneg_left (h.trans h3) (by positivity)
    _ = (32002 ^ 2 * K) ^ j * L ^ (2 * j + 1) * sm * EB := by rw [mul_pow]; ring

/-- Pigeonhole over the labels `(k mod 2, k / w)`. -/
lemma pigeon_labels (S : Finset ℕ) (m w : ℕ) (hmw : m ≤ 16000 * w)
    (hS : ∀ k ∈ S, k < m) (hne : S.Nonempty) :
    ∃ k0 ∈ S, S.card ≤ 32002 * (S.filter (fun k => k % 2 = k0 % 2 ∧ k / w = k0 / w)).card := by
  classical
  have hmaps : Set.MapsTo (fun k : ℕ => 2 * (k / w) + k % 2) (↑S : Set ℕ) ↑(Finset.range 32000) := by
    intro k hk
    have hk' : k < m := hS k hk
    have h1 : k / w < 16000 := Nat.div_lt_of_lt_mul (by omega)
    have h2 : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.range 32000)
    (fun b => (S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = b)).card) ⟨0, by simp⟩
  have hle : S.card ≤ 32000 * (S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = y)).card := by
    rw [hsum]
    calc ∑ b ∈ Finset.range 32000, (S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = b)).card
        ≤ ∑ _b ∈ Finset.range 32000, (S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = y)).card :=
          Finset.sum_le_sum hmax
      _ = 32000 * (S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = y)).card := by simp
  have hpos : 0 < (S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = y)).card := by
    have hSpos := Finset.card_pos.mpr hne
    by_contra h0
    have h00 : (S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = y)).card = 0 := by omega
    rw [h00] at hle
    omega
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hk0
  refine ⟨k0, hk0.1, ?_⟩
  have heq : S.filter (fun k : ℕ => 2 * (k / w) + k % 2 = y) =
      S.filter (fun k => k % 2 = k0 % 2 ∧ k / w = k0 / w) := by
    apply Finset.filter_congr
    intro k _
    rw [← hk0.2]
    constructor
    · intro h; constructor <;> omega
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  rw [← heq]; omega

-- @@ energyint

/-- `|z|^(2j) = z^j * conj (z^j)` as complex numbers. -/
lemma ofReal_norm_pow (z : ℂ) (j : ℕ) :
    ((‖z‖ ^ (2 * j) : ℝ) : ℂ) = z ^ j * (starRingEnd ℂ) (z ^ j) := by
  rw [Complex.mul_conj', norm_pow, Complex.ofReal_pow, Complex.ofReal_pow, ← pow_mul, mul_comm]

/-- The energy as a complex number. -/
lemma energy_cast (j : ℕ) (D : Finset ℤ) :
    ((energy j D : ℝ) : ℂ) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => D), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => D),
        if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℂ) else 0 := by
  unfold energy
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

/-- The `2j`-th power of the modulus of the exponential sum as a double sum of characters. -/
lemma norm_expSum_pow (j : ℕ) (D : Finset ℤ) (α : ℝ) :
    ((‖∑ k ∈ D, e ((k : ℝ) * α)‖ ^ (2 * j) : ℝ) : ℂ) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => D), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => D),
        e ((((∑ i : Fin j, f i) - (∑ i : Fin j, g i) : ℤ) : ℝ) * α) := by
  rw [ofReal_norm_pow, expSum_pow, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← e_neg, ← e_add]
  congr 1; push_cast; ring

/-- The `2j`-th moment (natural power) of the exponential sum equals the additive energy. -/
lemma integral_norm_pow_eq_energy (j : ℕ) (D : Finset ℤ) :
    ∫ α in (0 : ℝ)..1, ‖∑ k ∈ D, e ((k : ℝ) * α)‖ ^ (2 * j) = energy j D := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, energy_cast]
  simp_rw [norm_expSum_pow]
  exact integral_double_e (Fintype.piFinset (fun _ : Fin j => D)) (fun f => ∑ i : Fin j, f i)

-- @@ energycomb

lemma sum_affine_eq_iff {j : ℕ} {n0 q : ℤ} (hq : q ≠ 0) (f g : Fin j → ℤ) :
    (∑ i : Fin j, (n0 + q * f i) = ∑ i : Fin j, (n0 + q * g i)) ↔
      (∑ i : Fin j, f i = ∑ i : Fin j, g i) := by
  rw [sum_affine, sum_affine]
  constructor
  · intro h
    exact mul_left_cancel₀ hq (add_left_cancel h)
  · intro h; rw [h]

/-- The energy is invariant under an injective affine map. -/
lemma energy_image_affine (j : ℕ) (T : Finset ℤ) (n0 q : ℤ) (hq : q ≠ 0) :
    energy j (T.image (fun t => n0 + q * t)) = energy j T := by
  classical
  have hinj : Function.Injective (fun (b : Fin j → ℤ) (i : Fin j) => n0 + q * b i) := by
    intro b1 b2 h
    funext i
    have h1 := congrFun h i
    exact mul_left_cancel₀ hq (add_left_cancel h1)
  unfold energy
  rw [Fintype.piFinset_image (fun _ t => n0 + q * t) (fun _ => T)]
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [sum_affine_eq_iff hq]

-- @@ core

lemma card_le_of_box {H : ℕ} {D : Finset ℤ} (hD : ∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) :
    D.card ≤ 2 * H + 1 := by
  have hsub : D ⊆ Finset.Icc (-(H : ℤ)) (H : ℤ) := fun k hk => Finset.mem_Icc.mpr (hD k hk)
  have hcard : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    rw [Int.card_Icc]; omega
  exact (Finset.card_le_card hsub).trans hcard.le

/-- The constants of the circle-method bound are dominated by the `s`-th power of one constant. -/
lemma const_bound {C_sup s : ℝ} (hC : 0 < C_sup) (hs : 1 ≤ s) :
    max ((801 : ℝ) ^ (2 * s)) ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) ≤
      ((240000 * 18 : ℝ) ^ 2 * max C_sup 1) ^ s := by
  have h2s : 0 ≤ 2 * s := by linarith
  have hmax1 : (1 : ℝ) ≤ max C_sup 1 := le_max_right _ _
  have hmaxpos : (0 : ℝ) < max C_sup 1 := by linarith
  have hR : ((240000 * 18 : ℝ) ^ 2 * max C_sup 1) ^ s =
      (240000 * 18 : ℝ) ^ (2 * s) * (max C_sup 1) ^ s := by
    rw [Real.mul_rpow (by positivity) hmaxpos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hR]
  have hmaxs : max C_sup 1 ≤ (max C_sup 1) ^ s := Real.self_le_rpow_of_one_le hmax1 hs
  have hbig : (0 : ℝ) ≤ (240000 * 18 : ℝ) ^ (2 * s) := Real.rpow_nonneg (by norm_num) _
  apply max_le
  · calc (801 : ℝ) ^ (2 * s) ≤ (240000 * 18 : ℝ) ^ (2 * s) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) h2s
      _ = (240000 * 18 : ℝ) ^ (2 * s) * 1 := (mul_one _).symm
      _ ≤ (240000 * 18 : ℝ) ^ (2 * s) * (max C_sup 1) ^ s :=
          mul_le_mul_of_nonneg_left (hmax1.trans hmaxs) hbig
  · have h18 : (18 : ℝ) ^ (2 * s - 1) ≤ (18 : ℝ) ^ (2 * s) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsplit : (240000 * 18 : ℝ) ^ (2 * s) = (240000 : ℝ) ^ (2 * s) * (18 : ℝ) ^ (2 * s) :=
      Real.mul_rpow (by norm_num) (by norm_num)
    rw [hsplit]
    have h240 : (0 : ℝ) ≤ (240000 : ℝ) ^ (2 * s) := Real.rpow_nonneg (by norm_num) _
    have hCle : C_sup ≤ (max C_sup 1) ^ s := (le_max_left _ _).trans hmaxs
    calc (240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)
        = (240000 : ℝ) ^ (2 * s) * (18 : ℝ) ^ (2 * s - 1) * C_sup := by ring
      _ ≤ (240000 : ℝ) ^ (2 * s) * (18 : ℝ) ^ (2 * s) * (max C_sup 1) ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_left h18 h240) hCle hC.le
            (mul_nonneg h240 (Real.rpow_nonneg (by norm_num) _))

/-- Short progressions (`H < 400`): Parseval and Jensen. -/
lemma small_H_bound {s : ℝ} (hs : 1 ≤ s) {X H : ℕ} (hX : 2000 ≤ X) (hH1 : 1 ≤ H) (hH400 : H < 400)
    {D : Finset ℤ} (hD_box : ∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) :
    (D.card : ℝ) ^ (2 * s) ≤
      (801 : ℝ) ^ (2 * s) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
        ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hsqrtH_ge1 : 1 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  have hI_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hlog_ge1 : 1 ≤ (Real.log (X : ℝ)) ^ (2 * s + 1) :=
    Real.one_le_rpow hlogX_ge1 (by linarith)
  have h801nn : (0 : ℝ) ≤ (801 : ℝ) ^ (2 * s) := Real.rpow_nonneg (by norm_num) _
  by_cases hD0 : D.card = 0
  · rw [hD0, Nat.cast_zero, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    exact mul_nonneg (mul_nonneg (mul_nonneg h801nn (by linarith)) (Real.sqrt_nonneg _)) hI_nn
  · have hD1 : 1 ≤ D.card := Nat.pos_of_ne_zero hD0
    have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
    have hJ := lib_jensen_rpow hs D hD1
    have hD_le801 : D.card ≤ 801 := (card_le_of_box hD_box).trans (by omega)
    have hD_le801R : (D.card : ℝ) ≤ 801 := by exact_mod_cast hD_le801
    have hsplit_pow : (D.card : ℝ) ^ (2 * s) = (D.card : ℝ) ^ s * (D.card : ℝ) ^ s := by
      rw [← Real.rpow_add hD_posR]; congr 1; ring
    have h801_s : (D.card : ℝ) ^ s ≤ (801 : ℝ) ^ (2 * s) := by
      calc (D.card : ℝ) ^ s ≤ (801 : ℝ) ^ s :=
            Real.rpow_le_rpow hD_posR.le hD_le801R (by linarith)
        _ ≤ (801 : ℝ) ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hfac : (801 : ℝ) ^ (2 * s) ≤
        (801 : ℝ) ^ (2 * s) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) := by
      calc (801 : ℝ) ^ (2 * s) = (801 : ℝ) ^ (2 * s) * 1 * 1 := by ring
        _ ≤ (801 : ℝ) ^ (2 * s) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog_ge1 h801nn) hsqrtH_ge1 zero_le_one
              (mul_nonneg h801nn (by linarith))
    rw [hsplit_pow]
    exact (mul_le_mul h801_s hJ (Real.rpow_nonneg hD_posR.le s) h801nn).trans
      (mul_le_mul_of_nonneg_right hfac hI_nn)

-- @@ window

/-- The set is no larger than its set of indices. -/
lemma card_le_index_card (a d : ℤ) (m : ℕ) (B : Finset ℤ)
    (hB : ∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ)) :
    B.card ≤ ((Finset.range m).filter (fun k : ℕ => a + d * (k : ℤ) ∈ B)).card := by
  classical
  have hsub : B ⊆ ((Finset.range m).filter (fun k : ℕ => a + d * (k : ℤ) ∈ B)).image
      (fun k : ℕ => a + d * (k : ℤ)) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := hB n hn
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A set of indices with the same label as `k0` is carried injectively into a centred progression
of step `2 * |d|` around `a + d * k0`. -/
lemma fiber_transport (a d : ℤ) (hd : d ≠ 0) {w : ℕ} (hw : 1 ≤ w) (B : Finset ℤ) (k0 : ℕ)
    (F : Finset ℕ)
    (hF : ∀ k ∈ F, a + d * (k : ℤ) ∈ B ∧ k % 2 = k0 % 2 ∧ k / w = k0 / w) :
    ∃ T : Finset ℤ,
      (∀ t ∈ T, -(w : ℤ) ≤ t ∧ t ≤ (w : ℤ) ∧ (a + d * (k0 : ℤ)) + (2 * |d|) * t ∈ B) ∧
      F.card ≤ T.card := by
  classical
  have hsgn : d.sign = 1 ∨ d.sign = -1 := by
    rcases lt_or_gt_of_ne hd with h | h
    · right; exact Int.sign_eq_neg_one_of_neg h
    · left; exact Int.sign_eq_one_of_pos h
  have hsa := Int.sign_mul_abs d
  refine ⟨F.image (fun k : ℕ => d.sign * (((k : ℤ) - (k0 : ℤ)) / 2)), ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hkB, h2, h3⟩ := hF k hk
    obtain ⟨u, hu, hu1, hu2⟩ := same_label_shift hw h2 h3
    have hdiv : ((k : ℤ) - (k0 : ℤ)) / 2 = u := by omega
    rw [hdiv]
    refine ⟨?_, ?_, ?_⟩
    · rcases hsgn with h | h <;> rw [h] <;> linarith
    · rcases hsgn with h | h <;> rw [h] <;> linarith
    · have hid : (a + d * (k0 : ℤ)) + (2 * |d|) * (d.sign * u) = a + d * (k : ℤ) := by
        linear_combination (2 * u) * hsa - d * hu
      rw [hid]; exact hkB
  · apply le_of_eq
    symm
    apply Finset.card_image_of_injOn
    intro k1 hk1 k2 hk2 h
    simp only at h
    obtain ⟨_, h21, h31⟩ := hF k1 hk1
    obtain ⟨_, h22, h32⟩ := hF k2 hk2
    obtain ⟨u1, hu1, _, _⟩ := same_label_shift hw h21 h31
    obtain ⟨u2, hu2, _, _⟩ := same_label_shift hw h22 h32
    have hd1 : ((k1 : ℤ) - (k0 : ℤ)) / 2 = u1 := by omega
    have hd2 : ((k2 : ℤ) - (k0 : ℤ)) / 2 = u2 := by omega
    rw [hd1, hd2] at h
    have hu : u1 = u2 := by
      rcases hsgn with hs | hs <;> rw [hs] at h <;> linarith
    omega

-- @@ main

/- Glue: everything below is complete and only uses the statements of the lemmas above. -/

/-- The same with the real exponent `2 * (j : ℝ)` used by the circle-method bound. -/
lemma energy_integral (j : ℕ) (D : Finset ℤ) :
    ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * (j : ℝ)) = energy j D := by
  have e1 : ∀ α : ℝ, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * (j : ℝ)) =
      ‖∑ k ∈ D, e ((k : ℝ) * α)‖ ^ (2 * j) := by
    intro α
    rw [← Real.rpow_natCast]; congr 1; norm_num
  simp_rw [e1]
  exact integral_norm_pow_eq_energy j D

lemma energy_affine_le (j : ℕ) {T B : Finset ℤ} (n0 q : ℤ) (hq : q ≠ 0)
    (h : ∀ t ∈ T, n0 + q * t ∈ B) : energy j T ≤ energy j B := by
  have hsub : T.image (fun t => n0 + q * t) ⊆ B := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact h t ht
  rw [← energy_image_affine j T n0 q hq]
  exact energy_mono j hsub

/-- The circle-method energy bound with constants uniform in the exponent `s`
(and without the unused size hypothesis on `q * sqrt H`). -/
theorem core_real :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ X₀ : ℕ, ∀ s : ℝ, 1 ≤ s → ∀ X a q H : ℕ, X₀ ≤ X → X ≤ 2 * a → a ≤ X → Even a →
      2 ≤ q → Even q → 1 ≤ H → 2000 * q * H ≤ X →
      ∀ D : Finset ℤ, (∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) →
        (∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
          ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) →
        (D.card : ℝ) ^ (2 * s) ≤
          K ^ s * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
            ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := norm_Herr_sup_le LFunction_eq_zero_re
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := exists_prime_power_sum_le
  have hK1 : (1 : ℝ) ≤ (240000 * 18 : ℝ) ^ 2 * max C_sup 1 := by
    have h1 : (1 : ℝ) ≤ max C_sup 1 := le_max_right _ _
    nlinarith
  refine ⟨(240000 * 18 : ℝ) ^ 2 * max C_sup 1, hK1,
    max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100), ?_⟩
  intro s hs X a q H hX0 hXa haX ha_even hq2 hq_even hH1 h2000 D hD_box hD_no
  have hX2000 : 2000 ≤ X := (le_max_left _ _).trans hX0
  have hcb := const_bound hCsup_pos hs
  have hI_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hlog_nn : 0 ≤ (Real.log (X : ℝ)) ^ (2 * s + 1) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) _
  by_cases hH400 : H < 400
  · have h1 := small_H_bound hs hX2000 hH1 hH400 hD_box
    have h801 : (801 : ℝ) ^ (2 * s) ≤ ((240000 * 18 : ℝ) ^ 2 * max C_sup 1) ^ s :=
      (le_max_left _ _).trans hcb
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h801 hlog_nn) (Real.sqrt_nonneg _)) hI_nn)
  · have hH400' : 400 ≤ H := not_lt.mp hH400
    by_cases hD0 : D.card = 0
    · rw [hD0, Nat.cast_zero, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hlog_nn)
        (Real.sqrt_nonneg _)) hI_nn
    · have hfin := lib_large_H_bound hCsup_pos hCpp_pos hs hCsup hCpp hX0 hXa haX ha_even hq2 hq_even
        hH400' h2000 (Nat.pos_of_ne_zero hD0) hD_box hD_no
      have hge : (240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1) ≤
          ((240000 * 18 : ℝ) ^ 2 * max C_sup 1) ^ s := (le_max_right _ _).trans hcb
      exact hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hge hlog_nn) (Real.sqrt_nonneg _)) hI_nn)

/-- Natural exponents and energy form. -/
theorem core_nat : ∃ K : ℝ, 1 ≤ K ∧ ∃ X₀ : ℕ, CoreBound K X₀ := by
  obtain ⟨K, hK, X₀, h⟩ := core_real
  refine ⟨K, hK, X₀, ?_⟩
  intro j hj X a q H hX0 hXa haX ha hq2 hq hH h2000 D hbox hno
  have hs : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h1 := h (j : ℝ) hs X a q H hX0 hXa haX ha hq2 hq hH h2000 D hbox hno
  rw [energy_integral j D] at h1
  have e1 : (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) := by norm_num
  have e2 : (2 * (j : ℝ) + 1) = ((2 * j + 1 : ℕ) : ℝ) := by norm_num
  rw [e2, e1] at h1
  simp only [Real.rpow_natCast] at h1
  exact h1

/-- A positive proportion of a subset of a progression of length `m` lies in a centred
subprogression of step `2 * |d|` and half-length `m / 8000` around one of its points. -/
lemma window_select (a d : ℤ) (m : ℕ) (hd : d ≠ 0) (hm : 16000 ≤ m) (B : Finset ℤ) (hBne : B.Nonempty)
    (hB : ∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ)) :
    ∃ n0 ∈ B, ∃ T : Finset ℤ,
      (∀ t ∈ T, -((m / 8000 : ℕ) : ℤ) ≤ t ∧ t ≤ ((m / 8000 : ℕ) : ℤ) ∧ n0 + (2 * |d|) * t ∈ B) ∧
      B.card ≤ 32002 * T.card := by
  classical
  have hw : 1 ≤ m / 8000 := by omega
  have hmw : m ≤ 16000 * (m / 8000) := by omega
  obtain ⟨n1, hn1⟩ := hBne
  obtain ⟨k1, hk1, hn1k⟩ := hB n1 hn1
  set S : Finset ℕ := (Finset.range m).filter (fun k : ℕ => a + d * (k : ℤ) ∈ B) with hSdef
  have hSne : S.Nonempty := ⟨k1, Finset.mem_filter.mpr ⟨hk1, hn1k ▸ hn1⟩⟩
  obtain ⟨k0, hk0, hpig⟩ := pigeon_labels S m (m / 8000) hmw
    (fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp hk).1) hSne
  obtain ⟨T, hT, hFT⟩ := fiber_transport a d hd hw B k0
    (S.filter (fun k => k % 2 = k0 % 2 ∧ k / (m / 8000) = k0 / (m / 8000))) (fun k hk => by
      obtain ⟨hkS, h2, h3⟩ := Finset.mem_filter.mp hk
      exact ⟨(Finset.mem_filter.mp hkS).2, h2, h3⟩)
  refine ⟨a + d * (k0 : ℤ), (Finset.mem_filter.mp hk0).2, T, hT, ?_⟩
  have h1 : B.card ≤ S.card := card_le_index_card a d m B hB
  exact h1.trans (hpig.trans (Nat.mul_le_mul_left _ hFT))

/-- The moment inequality for a long progression, in product form. -/
lemma reduced_bound {K : ℝ} (hK : 1 ≤ K) {X₀ : ℕ} (hcore : CoreBound K X₀) {N : ℝ} (hN : 3 ≤ N)
    (a d : ℤ) (m : ℕ) (hd : d ≠ 0) (hm : 16000 ≤ m) (hAP : InWindow N a d m) (hNX : (X₀ : ℝ) ≤ N)
    (B : Finset ℤ) (hBne : B.Nonempty) (hB : ExcSet a d m B) {j : ℕ} (hj : 1 ≤ j) :
    (B.card : ℝ) ^ (2 * j) ≤
      (32002 ^ 2 * K) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B := by
  obtain ⟨n0, hn0B, T, hT, hcard⟩ := window_select a d m hd hm B hBne (fun n hn => by
    obtain ⟨k, hk, hnk, _⟩ := hB n hn; exact ⟨k, hk, hnk⟩)
  obtain ⟨k0, hk0, hn0, hev, _⟩ := hB n0 hn0B
  have hwin := hAP k0 hk0
  rw [← hn0] at hwin
  have hw : 1 ≤ m / 8000 := by omega
  have hX : (X₀ : ℤ) ≤ n0 := by
    have h : (X₀ : ℝ) ≤ (n0 : ℝ) := hNX.trans hwin.1
    exact_mod_cast h
  have hsize := size_bound a d m (by omega) hAP hwin.1
  have hT' : ∀ t ∈ T, -((m / 8000 : ℕ) : ℤ) ≤ t ∧ t ≤ ((m / 8000 : ℕ) : ℤ) ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n0 + (2 * |d|) * t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hT t ht
    obtain ⟨_, _, _, _, h4⟩ := hB _ h3
    exact ⟨h1, h2, h4⟩
  have hcen := centred_apply hcore hj hd hw hX hev hsize T hT'
  have hq0 : (2 * |d| : ℤ) ≠ 0 := by
    have := abs_pos.mpr hd
    omega
  have hEle : energy j T ≤ energy j B :=
    energy_affine_le j n0 (2 * |d|) hq0 (fun t ht => (hT t ht).2.2)
  have hn0pos : (1 : ℝ) ≤ (n0 : ℝ) := by linarith [hwin.1]
  have hlog0 : 0 ≤ Real.log (n0 : ℝ) := Real.log_nonneg hn0pos
  have hlog : Real.log (n0 : ℝ) ≤ Real.log (3 * N) :=
    Real.log_le_log (by linarith) (by linarith [hwin.2])
  have hsq : Real.sqrt ((m / 8000 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self m 8000)
  have hbt : (B.card : ℝ) ≤ 32002 * (T.card : ℝ) := by exact_mod_cast hcard
  exact combine_bound (Nat.cast_nonneg _) hbt hK hlog0 hlog (Real.sqrt_nonneg _) hsq
    (energy_nonneg j T) hEle hcen

/-- Large sets: reduction to the centred core bound. -/
lemma nontrivial_case {K : ℝ} (hK : 1 ≤ K) {X₀ : ℕ} (hcore : CoreBound K X₀) {C : ℝ}
    (hC1 : 32002 ^ 2 * K ≤ C) (hC2 : (X₀ : ℝ) + 16002 ≤ C) {N : ℝ} (hN : 3 ≤ N) (a d : ℤ) (m : ℕ)
    (hd : d ≠ 0) (hAP : InWindow N a d m) (B : Finset ℤ) (hB : ExcSet a d m B)
    (hBC : C < (B.card : ℝ)) {j : ℕ} (hj : 1 ≤ j) :
    energy j B ≥ (B.card : ℝ) ^ (2 * j) /
      (Real.sqrt (m : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2) ^ j) := by
  have hL := log_three_N_ge_one hN
  have hX0 : (0 : ℝ) ≤ (X₀ : ℝ) := Nat.cast_nonneg X₀
  have hcard_m := card_le_m a d m B (fun n hn => by
    obtain ⟨k, hk, hnk, _⟩ := hB n hn; exact ⟨k, hk, hnk⟩)
  have hcardN : (B.card : ℝ) ≤ N + 1 := card_le_N (by linarith) B (fun n hn => by
    obtain ⟨k, hk, hnk, _⟩ := hB n hn; rw [hnk]; exact hAP k hk)
  have hm16 : 16000 ≤ m := by
    have h1 : (B.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_m
    have h3 : (16000 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h3
  have hNX : (X₀ : ℝ) ≤ N := by linarith
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (B.card : ℝ) := by linarith
    exact_mod_cast this
  have hred := reduced_bound hK hcore hN a d m hd hm16 hAP hNX B hBne hB hj
  exact div_form hL (by positivity) hC1 (le_trans (by norm_num) hm16) (energy_nonneg j B) hred

end KcDevMoment

theorem Conjectures.Goldbach.KcDeviationMomentInequality : (by
  classical
  exact
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, 3 ≤ N → ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → 2 ≤ m → (∀ k : ℕ, k ∈ Finset.range m → N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) → ∀ B : Finset ℤ, B.Nonempty → (∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ) ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n) → ∀ j : ℕ, 1 ≤ j → (∑ f ∈ Fintype.piFinset (fun _ : Fin j => B), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B), if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) ≥ (B.card : ℝ) ^ (2 * j) / (Real.sqrt (m : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2) ^ j)) := by
  classical
  obtain ⟨K, hK, X₀, hcore⟩ := KcDevMoment.core_nat
  have hC1 : (1 : ℝ) ≤ max (32002 ^ 2 * K) ((X₀ : ℝ) + 16002) :=
    le_trans (by nlinarith) (le_max_left _ _)
  refine ⟨max (32002 ^ 2 * K) ((X₀ : ℝ) + 16002), hC1, ?_⟩
  intro N hN a d m hd hm hAP B _ hB j hj
  by_cases hBC : (B.card : ℝ) ≤ max (32002 ^ 2 * K) ((X₀ : ℝ) + 16002)
  · exact KcDevMoment.trivial_case hC1 hN hm B hBC j
  · exact KcDevMoment.nontrivial_case hK hcore (le_max_left _ _) (le_max_right _ _) hN a d m hd hAP B hB
      (not_le.mp hBC) hj
