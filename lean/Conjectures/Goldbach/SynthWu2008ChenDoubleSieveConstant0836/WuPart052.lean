import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart050
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart051

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedAPWeight

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.Richert1969

noncomputable section

def balancedAPEnvelopeConstant (F : ℝ) : ℝ :=
  F * (2 / Real.log 2 + liuPanLiEnvelopeConstant 0) * richertReciprocalTotientConstant

theorem balancedAPEnvelopeConstant_nonneg {F : ℝ} (hF : 0 ≤ F) :
    0 ≤ balancedAPEnvelopeConstant F := by
  unfold balancedAPEnvelopeConstant
  positivity [liuPanLiEnvelopeConstant_nonneg 0, richertReciprocalTotientConstant_pos]

theorem balanced_modulus_mul_actualAPError_le (x F : ℝ) (S : Finset ℕ)
    (f r : ℕ → ℝ) (d b : ℕ)
    (hx : 2 ≤ x) (hF : 0 ≤ F) (hd : 0 < d) (hdx : (d : ℝ) ≤ x)
    (hS : ∀ m ∈ S, 0 < m) (hf : ∀ m ∈ S, |f m| ≤ F)
    (hr : ∀ m ∈ S, 2 ≤ r m ∧ (m : ℝ) * r m ≤ x) :
    (d : ℝ) * actualAPError S f r d b ≤
      balancedAPEnvelopeConstant F * x * (1 + Real.log x) ^ 2 := by
  let T := S.filter (fun m => m.Coprime d)
  have hT : ∀ m ∈ T, m ∈ S := fun m hm => (mem_filter.mp hm).1
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hC : 0 ≤ liuPanLiEnvelopeConstant 0 := liuPanLiEnvelopeConstant_nonneg 0
  have hmass : (∑ m ∈ T, r m) ≤ x * (1 + Real.log x) := by
    calc
      _ ≤ ∑ m ∈ T, x * (1 / (m : ℝ)) := by
        apply sum_le_sum
        intro m hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hS m (hT m hm)
        have h := (le_div_iff₀ hm0).mpr (by
          simpa only [mul_comm] using (hr m (hT m hm)).2)
        simpa only [mul_one_div] using h
      _ = x * (∑ m ∈ T, 1 / (m : ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ap_source_reciprocal_bound x T hx (by
        intro m hm
        refine ⟨hS m (hT m hm), ?_⟩
        have hp := hr m (hT m hm)
        have hm0 := Nat.cast_nonneg (α := ℝ) m
        nlinarith)) (by linarith)
  have hcount := balanced_scaledPrimeCount_sum_bound x T r d b hx hdx
    (fun m hm => hS m (hT m hm))
    (fun m hm => ⟨by have := (hr m (hT m hm)).1; linarith, (hr m (hT m hm)).2⟩)
  have htot :
      (d.totient : ℝ) * actualAPError S f r d b ≤
      F * (2 / Real.log 2 + liuPanLiEnvelopeConstant 0) * x * (1 + Real.log x) := by
    calc
      _ ≤ (d.totient : ℝ) *
          ∑ m ∈ T, |f m * ebar ((m : ℝ) * r m) d b m| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hphi.le
      _ ≤ ∑ m ∈ T, F *
          ((d : ℝ) * scaledPrimeCount ((m : ℝ) * r m) d b m +
            liuPanLiEnvelopeConstant 0 * r m) := by
        rw [mul_sum]
        apply sum_le_sum
        intro m hm
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (hS m (hT m hm)).ne'
        have he : (d.totient : ℝ) * |ebar ((m : ℝ) * r m) d b m| ≤
            (d : ℝ) * scaledPrimeCount ((m : ℝ) * r m) d b m +
              liuPanLiEnvelopeConstant 0 * r m := by
          unfold ebar
          rw [mul_div_cancel_left₀ _ hm0]
          calc
            _ ≤ (d.totient : ℝ) *
                (|(scaledPrimeCount ((m : ℝ) * r m) d b m : ℝ)| +
                  |wuLi (r m) / d.totient|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) hphi.le
            _ = (d.totient : ℝ) * scaledPrimeCount ((m : ℝ) * r m) d b m +
                |wuLi (r m)| := by
              rw [abs_of_nonneg (by positivity), abs_div, abs_of_pos hphi, mul_add]
              field_simp
            _ ≤ _ := add_le_add
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le d) (by positivity))
              (wuLi_abs_le_linear (hr m (hT m hm)).1)
        rw [abs_mul, mul_left_comm]
        exact mul_le_mul (hf m (hT m hm)) he
          (mul_nonneg hphi.le (abs_nonneg _)) hF
      _ = F * ((d : ℝ) * (∑ m ∈ T, (scaledPrimeCount ((m : ℝ) * r m) d b m : ℝ)) +
          liuPanLiEnvelopeConstant 0 * ∑ m ∈ T, r m) := by
        simp only [mul_add, sum_add_distrib, ← mul_sum]
      _ ≤ F * ((2 / Real.log 2) * x * Real.log x +
          liuPanLiEnvelopeConstant 0 * (x * (1 + Real.log x))) :=
        mul_le_mul_of_nonneg_left (add_le_add hcount
          (mul_le_mul_of_nonneg_left hmass hC)) hF
      _ ≤ _ := by
        have h := mul_nonneg hF (show 0 ≤ (2 / Real.log 2) * x by positivity)
        nlinarith
  calc
    _ = ((d : ℝ) / d.totient) * ((d.totient : ℝ) * actualAPError S f r d b) := by
      field_simp
    _ ≤ (richertReciprocalTotientConstant * Real.log x) *
        (F * (2 / Real.log 2 + liuPanLiEnvelopeConstant 0) * x * (1 + Real.log x)) :=
      mul_le_mul (ap_totient_ratio_le_log x d hx hd hdx) htot
        (mul_nonneg hphi.le (actualAPError_nonneg ..))
        (mul_nonneg richertReciprocalTotientConstant_pos.le hlog)
    _ ≤ _ := by
      unfold balancedAPEnvelopeConstant
      have h := mul_nonneg
        (mul_nonneg (mul_nonneg hF (show 0 ≤ 2 / Real.log 2 +
          liuPanLiEnvelopeConstant 0 by positivity)) richertReciprocalTotientConstant_pos.le)
        (show 0 ≤ x * (1 + Real.log x) by positivity)
      nlinarith

theorem balanced_actualAP_weighted_log_saving_of_unweighted (A F U : ℝ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (Q : ℕ)
      (S : Finset ℕ) (f r : ℕ → ℝ) (b : ℕ → ℕ),
      Real.exp 1 ≤ x → (Q : ℝ) ≤ x →
      (∀ m ∈ S, 0 < m) → (∀ m ∈ S, |f m| ≤ F) →
      (∀ m ∈ S, 2 ≤ r m ∧ (m : ℝ) * r m ≤ x) →
      (∑ d ∈ Icc 1 Q, |actualAPSum S f r d (b d)|) ≤
        U * x / Real.log x ^ (2 * A + 11) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * |actualAPSum S f r d (b d)|) ≤
        C * x / Real.log x ^ A := by
  obtain ⟨C₉, hC₉, hC⟩ := wu_weighted_sq_le_envelope
  let D := 4 * C₉ * balancedAPEnvelopeConstant F * U
  have hD : 0 ≤ D := by dsimp [D]; positivity [balancedAPEnvelopeConstant_nonneg hF]
  refine ⟨Real.sqrt D + 1, by positivity, ?_⟩
  intro x Q S f r b hx hQ hS hf hr hUbound
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    norm_num at h
    exact h.le
  have hx2 : 2 ≤ x := htwo.trans hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hlog : 0 < Real.log x := by linarith
  have henv := balancedAPEnvelopeConstant_nonneg hF
  have hsq := hC x (balancedAPEnvelopeConstant F * x * (1 + Real.log x) ^ 2)
    Q (fun d => actualAPError S f r d (b d)) hx2 hQ (by positivity)
    (fun d _ => actualAPError_nonneg ..) (by
      intro d hd
      exact balanced_modulus_mul_actualAPError_le x F S f r d (b d) hx2 hF
        (mem_Icc.mp hd).1 ((by exact_mod_cast (mem_Icc.mp hd).2 : (d : ℝ) ≤ Q).trans hQ)
        hS hf hr)
  simp only [actualAPError_eq_abs_actualAPSum] at hsq
  have hmajor :
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * |actualAPSum S f r d (b d)|) ^ 2 ≤
        D * (x / Real.log x ^ A) ^ 2 := by
    calc
      _ ≤ (C₉ * Real.log x ^ (9 : ℝ)) *
          ((balancedAPEnvelopeConstant F * x * (1 + Real.log x) ^ 2) *
              ∑ d ∈ Icc 1 Q, |actualAPSum S f r d (b d)|) := hsq
      _ ≤ (C₉ * Real.log x ^ (9 : ℝ)) *
          ((balancedAPEnvelopeConstant F * x * (2 * Real.log x) ^ 2) *
              (U * x / Real.log x ^ (2 * A + 11))) := by
        gcongr
        linarith
      _ = _ := by
        dsimp [D]
        rw [Real.rpow_add hlog, mul_comm 2 A, Real.rpow_mul hlog.le]
        norm_cast
        field_simp [hlog.ne', (Real.rpow_pos_of_pos hlog A).ne']
        ring
  have hs :
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * |actualAPSum S f r d (b d)|) ^ 2 ≤
        (Real.sqrt D * (x / Real.log x ^ A)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD]
    exact hmajor
  have hratio : 0 ≤ x / Real.log x ^ A := by positivity
  have hfinal := le_of_sq_le_sq hs (mul_nonneg (Real.sqrt_nonneg D) hratio)
  have hrelax : (Real.sqrt D + 1) * (x / Real.log x ^ A) =
      (Real.sqrt D + 1) * x / Real.log x ^ A := by ring
  rw [← hrelax]
  nlinarith

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedAP

namespace Wu2004MeanValue

open Classical Finset Filter

open scoped BigOperators Topology

open AnalyticNumberTheory.LargeSieve

noncomputable section

theorem balanced_common_profile_unit_natural (A eta : ℝ)
    (hA : 0 < A) (heta : 0 < eta) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (Q : ℕ) (S : Finset ℕ) (f r : ℕ → ℝ) (a : ℕ → ℕ),
      (Q : ℝ) ≤ Real.sqrt N / Real.log (N : ℝ) ^ B →
      (∀ m ∈ S, (N : ℝ) ^ eta ≤ m ∧ (m : ℝ) ≤ (N : ℝ) ^ (1 - eta)) →
      (∀ m ∈ S, |f m| ≤ 1) →
      (∀ m ∈ S, 2 ≤ r m ∧ (m : ℝ) * r m ≤ N) →
      (∀ d ∈ Icc 1 Q, (a d).Coprime d) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * |actualAPSum S f r d (a d)|) ≤
        C * N / Real.log (N : ℝ) ^ A := by
  obtain ⟨b, J, hb, hJ, N₁, hunweighted⟩ :=
    balanced_large_actualAP_unweighted (2 * A + 11) eta (by linarith) heta
  obtain ⟨C, hC, hweight⟩ :=
    balanced_actualAP_weighted_log_saving_of_unweighted A 1 J (by norm_num) hJ.le
  have hlog : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  have hpower := ((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hcut := PanPrincipal.eventually_log_rpow_le_rpow (2 * b + 1) (eta / 2) (by positivity)
  refine ⟨b + 1, C, by linarith, hC, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hlog, hpower, hcut, eventually_ge_atTop (max 3 N₁)]
    with N hlog hpower hcut hN
  dsimp only [Function.comp_apply] at hpower
  intro Q S f r a hQ hS hf hr ha
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog0 : 0 < Real.log (N : ℝ) := by linarith
  have hNexp : Real.exp 1 ≤ (N : ℝ) := by
    apply (Real.le_log_iff_exp_le hN0).mp
    linarith
  have hQroot : (Q : ℝ) ≤ Real.sqrt N :=
    hQ.trans (div_le_self (Real.sqrt_nonneg _)
      (Real.one_le_rpow (by linarith) (by linarith)))
  have hQx : (Q : ℝ) ≤ N :=
    hQroot.trans (Real.sqrt_le_self_iff.mpr (Or.inr hN1.le))
  let L : ℕ := ⌈Real.log (N : ℝ) ^ (2 * b)⌉₊
  let U : ℕ := ⌊(N : ℝ) ^ (1 - eta)⌋₊
  have hL : Real.log (N : ℝ) ^ (2 * b) ≤ (L : ℝ) := Nat.le_ceil _
  have hLsmall : (L : ℝ) < (N : ℝ) ^ eta := by
    calc
      _ ≤ Real.log (N : ℝ) ^ (2 * b + 1) := (ceil_log_source_cutoff N b hlog hb).2
      _ ≤ (N : ℝ) ^ (eta / 2) := hcut
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hN1 (by linarith)
  have hU : (U : ℝ) ≤ (N : ℝ) ^ (1 - eta) :=
    Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hSpos : ∀ m ∈ S, 0 < m := by
    intro m hm
    have hm2 := hpower.trans (hS m hm).1
    exact_mod_cast (by linarith : (0 : ℝ) < m)
  have hSinterval : S ⊆ Ioc L U := by
    intro m hm
    exact mem_Ioc.mpr ⟨by exact_mod_cast hLsmall.trans_le (hS m hm).1,
      Nat.le_floor (hS m hm).2⟩
  let rext : ℕ → ℝ := fun m => if m ∈ S then r m else 2
  have hrext : ∀ m ∈ Ioc L U, 2 ≤ rext m ∧ (m : ℝ) * rext m ≤ N := by
    intro m hm
    by_cases hmS : m ∈ S
    · simpa only [rext, ite_eq_left hmS] using hr m hmS
    · rw [show rext m = 2 by simp only [rext, ite_eq_right hmS]]
      refine ⟨le_rfl, ?_⟩
      have hmU : (m : ℝ) ≤ (N : ℝ) ^ (1 - eta) :=
        (by exact_mod_cast (mem_Ioc.mp hm).2 : (m : ℝ) ≤ U).trans hU
      calc
        _ ≤ (N : ℝ) ^ (1 - eta) * (N : ℝ) ^ eta :=
          mul_le_mul hmU hpower (by norm_num) (by positivity)
        _ = N := by rw [← Real.rpow_add hN0]; simp
  have heq (d v : ℕ) :
      actualAPSum S f r d v = actualAPSum (Ioc L U) (sourceMask S f) rext d v := by
    unfold actualAPSum
    calc
      _ = ∑ m ∈ S, if m.Coprime d then
          sourceMask S f m * ebar ((m : ℝ) * rext m) d v m else 0 := by
        apply sum_congr rfl
        intro m hm
        simp only [sourceMask, rext, ite_eq_left hm]
      _ = _ := by
        apply sum_subset hSinterval
        intro m _ hm
        simp only [sourceMask, ite_eq_right hm, zero_mul, ite_self]
  have hu := hunweighted N hN₁ (b + 1) (by linarith) Q L U
    (sourceMask S f) rext a hU hQ hL (abs_sourceMask_le S f 1 (by norm_num) hf) hrext ha
  have hu' : (∑ d ∈ Icc 1 Q, |actualAPSum S f r d (a d)|) ≤
      J * N / Real.log (N : ℝ) ^ (2 * A + 11) := by
    simpa only [heq] using hu
  exact hweight N Q S f r a hNexp hQx hSpos hf hr hu'

theorem balanced_common_profile_weighted_natural (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (Q : ℕ) (S : Finset ℕ) (f r : ℕ → ℝ) (a : ℕ → ℕ),
      (Q : ℝ) ≤ Real.sqrt N / Real.log (N : ℝ) ^ B →
      (∀ m ∈ S, (N : ℝ) ^ eta ≤ m ∧ (m : ℝ) ≤ (N : ℝ) ^ (1 - eta)) →
      (∀ m ∈ S, |f m| ≤ F) →
      (∀ m ∈ S, 2 ≤ r m ∧ (m : ℝ) * r m ≤ N) →
      (∀ d ∈ Icc 1 Q, (a d).Coprime d) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * |actualAPSum S f r d (a d)|) ≤
        C * N / Real.log (N : ℝ) ^ A := by
  obtain ⟨B, C, hB, hC, N₀, hbound⟩ := balanced_common_profile_unit_natural A eta hA heta
  have hF1 : 0 < F + 1 := by linarith
  refine ⟨B, (F + 1) * C, hB, by positivity, N₀, ?_⟩
  intro N hN Q S f r a hQ hS hf hr ha
  let g : ℕ → ℝ := fun m => f m / (F + 1)
  have hg : ∀ m ∈ S, |g m| ≤ 1 := by
    intro m hm
    dsimp only [g]
    rw [abs_div, abs_of_pos hF1]
    exact (div_le_one hF1).mpr (by linarith [hf m hm])
  have h := hbound N hN Q S g r a hQ hS hg hr ha
  have heq (d v : ℕ) : actualAPSum S f r d v = (F + 1) * actualAPSum S g r d v := by
    unfold actualAPSum
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    by_cases hm : m.Coprime d
    · simp only [ite_eq_left hm, g]
      field_simp
    · simp only [ite_eq_right hm, mul_zero]
  calc
    _ = (F + 1) * ∑ d ∈ Icc 1 Q, wuModulusWeight d * |actualAPSum S g r d (a d)| := by
      simp only [heq, abs_mul, abs_of_pos hF1, mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ (F + 1) * (C * N / Real.log (N : ℝ) ^ A) :=
      mul_le_mul_of_nonneg_left h hF1.le
    _ = _ := by ring

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.PrimeCenteredDistribution

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

noncomputable section

theorem balanced_common_profile_primeCentered_natural (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (Q : ℕ) (S : Finset ℕ) (f r : ℕ → ℝ) (b : ℕ → ℕ),
      (Q : ℝ) ≤ Real.sqrt N / Real.log (N : ℝ) ^ B →
      (∀ m ∈ S, (N : ℝ) ^ eta ≤ m ∧ (m : ℝ) ≤ (N : ℝ) ^ (1 - eta)) →
      (∀ m ∈ S, |f m| ≤ F) →
      (∀ m ∈ S, 2 ≤ r m ∧ (m : ℝ) * r m ≤ N) →
      (∀ d ∈ Icc 1 Q, (b d).Coprime d) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * |primeCenteredAPSum S f r d (b d)|) ≤
        C * N / Real.log (N : ℝ) ^ A := by
  obtain ⟨B, J, hB, hJ, N₁, hAP⟩ :=
    balanced_common_profile_weighted_natural A eta F hA heta hF
  obtain ⟨P, hP, x₂, htransport⟩ :=
    weighted_primeCenteredAPSum_le_actual_add A eta F hA heta hF
  refine ⟨B, J + P, hB, by positivity, max 3 (max N₁ ⌈x₂⌉₊), ?_⟩
  intro N hN Q S f r b hQ hS hf hr hb
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hx₂ : x₂ ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNexp : Real.exp 1 ≤ (N : ℝ) :=
    (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).le.trans
      (by exact_mod_cast hN3)
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hNexp
  have hQN : (Q : ℝ) ≤ N :=
    (hQ.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hlog1 hB.le))).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hN1))
  have hS' : ∀ m ∈ S, 1 ≤ m ∧ (m : ℝ) ≤ (N : ℝ) ^ (1 - eta) := by
    intro m hm
    exact ⟨by exact_mod_cast (Real.one_le_rpow hN1 heta.le).trans (hS m hm).1,
      (hS m hm).2⟩
  calc
    _ ≤ (∑ d ∈ Icc 1 Q, wuModulusWeight d * |actualAPSum S f r d (b d)|) +
        P * N / Real.log (N : ℝ) ^ A :=
      htransport N hx₂ Q (fun _ => S) (fun _ => f) (fun _ => r) b hQN
        (fun _ _ => hS') (fun _ _ => hf) (fun _ _ => hr)
    _ ≤ J * N / Real.log (N : ℝ) ^ A + P * N / Real.log (N : ℝ) ^ A := by
      exact add_le_add (hAP N hN₁ Q S f r b hQ hS hf hr hb) le_rfl
    _ = _ := by ring

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectOuterMassConsumer

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1632_six_smallPower (C X δ : ℝ) (hX : 0 ≤ X) :
    (C * X ^ (δ / 6)) ^ 6 = C ^ 6 * X ^ δ := by
  rw [mul_pow, ← Real.rpow_mul_natCast hX]
  congr 1
  congr 1
  ring

theorem direct_outerMass_subpower (k m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X →
      ∀ (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (a : ℤ)
        (x η R S T : ℝ) (b : ℕ) (K : WExtractedKey)
        (j : Fin 5 → ℕ) (positive : Bool) (U : Finset (WExtractedTuple × ℤ))
        (c : Finset (ℕ × ℕ)) (β γ ζ : ℕ → ℝ),
      (∀ n ∈ N, 0 < n) → (∀ q ∈ Q, 0 < q) →
      (∀ n ∈ N, (n : ℝ) ≤ X) → (∀ q ∈ Q, (q : ℝ) ≤ X) →
      0 ≤ R → 0 ≤ S → R ≤ X → S ≤ X →
      0 ≤ T → (∀ n ∈ N, (n : ℝ) ≤ 2 * T) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau m n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau m n : ℝ)) →
      U ⊆ wAnalyticDyadicBlock
        (wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
          R S (highOmegaCutoff x) b K) j positive →
      wCorrelationOuterMass x N S U c K (betaClean β a)
        (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ≤
          C * X ^ δ * (8 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * T) := by
  obtain ⟨A, hA, hm⟩ := direct_outerMass_fixedOrder k m (show 0 < δ / 6 by positivity)
  refine ⟨A ^ 6, by positivity, ?_⟩
  intro X hX H N Q a x η R S T b K j positive U c β γ ζ
    hN hQ hNX hQX hR hS hRX hSX hT hNT hβ hγ hζ hU
  simpa only [wu1632_six_smallPower A X δ (by linarith)] using
    hm X hX H N Q a x η R S T b K j positive U c β γ ζ
      hN hQ hNX hQX hR hS hRX hSX hT hNT hβ hγ hζ hU

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectJoinedPrefix

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_retained_prefix_three_terms (k m : ℕ)
    {ε κ δ ρ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ Czero Cnonzero Csecondary Cτ Cjoint Ca Ccoeff Couter : ℝ,
      0 < Czero ∧ 0 < Cnonzero ∧ 0 < Csecondary ∧ 0 < Cτ ∧
      0 < Cjoint ∧ 0 < Ca ∧ 0 < Ccoeff ∧ 0 < Couter ∧
    ∀ (X : ℝ), 1 ≤ X →
    ∀ (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β γ ζ : ℕ → ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → R ≤ X → S ≤ X → R * S ≤ X →
      0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → (∀ n ∈ N, (n : ℝ) ≤ 2 * T) →
      (∀ n ∈ N, n ≤ F) → (∀ n ∈ N, (n : ℝ) ≤ X) →
      1 < x → η < εSupport → x ^ εSupport ≤ T →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau m n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau m n : ℝ)) →
      let E := Ccoeff * X ^ ρ
      let W := (E * E) ^ 2
      let Ez := W * (2 ^ j 1 : ℕ) * Czero *
        (wGramResonanceScaleBoxCard K F j : ℝ) * wGramResonanceScaleEnvelope K F j ε
      let Es := wGramSecondaryBaseCountBound K F j *
        (W * wGramSecondaryScaleEnvelope κ δ Cnonzero Csecondary a R S K F j cap)
      let Em := W * wGramDirectMainSubpowerFactor κ δ Cnonzero Ca a R S K j cap *
        wGramMainJointMean δ Cτ Cjoint a K F j
      wBlockAmplitude K j *
        ‖∑ t ∈ wCoprimeFiber x N S
          (wGramPrefix N a x η R S M Z K b j cap positive) c,
          (wExtractedCoefficient (betaClean β a)
            (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ t.1 : ℂ) *
            wExtractedArithmeticPhase a t.2 t.1‖ ≤
        wBlockAmplitude K j *
          Real.sqrt (Couter * X ^ ρ * (8 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * T)) *
          (Real.sqrt Ez + Real.sqrt Es + Real.sqrt Em) := by
  obtain ⟨Czero, Cnonzero, Csecondary, Cτ, Cjoint, Ca,
    hz, hn, hs, ht, hj, haC, henergy⟩ :=
      wSeparatedCorrelationEnergy_direct_main_subpower hε hκ hδ
  obtain ⟨Ccoeff, hc, hcoeff⟩ := direct_fixedOrder_envelopes k m hρ
  obtain ⟨Couter, ho, houter⟩ := direct_outerMass_subpower k m hρ
  refine ⟨Czero, Cnonzero, Csecondary, Cτ, Cjoint, Ca, Ccoeff, Couter,
    hz, hn, hs, ht, hj, haC, hc, ho, ?_⟩
  intro X hX N F a x η R S M Z T εSupport K b j cap positive c β γ ζ
    ha hR hS hRX hSX hRSX hM hZ hNT hNTup hNF hNX hx hη hSupport hβ hγ hζ
  let E := Ccoeff * X ^ ρ
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hT : 0 < T := (Real.rpow_pos_of_pos (by linarith : 0 < x) εSupport).trans_le hSupport
  have hN : ∀ n ∈ N, 0 < n := by
    intro n hh
    exact_mod_cast hT.trans_le (hNT n hh)
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hh => (mem_Ioc.mp hh).1
  have hQX : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, (q : ℝ) ≤ X := by
    intro q hh
    exact (Nat.cast_le.mpr (mem_Ioc.mp hh).2).trans
      ((Nat.floor_le (mul_nonneg hR hS)).trans hRSX)
  obtain ⟨hb, _, hzeta, _⟩ := hcoeff X hX N β γ ζ a (highOmegaCutoff x) hNX hβ hγ hζ
  have hzs : ∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ E := by
    intro s hh
    exact hzeta s ((Nat.cast_le.mpr (mem_Ioc.mp hh).2).trans ((Nat.floor_le hS).trans hSX))
  let V := wGramPrefix N a x η R S M Z K b j cap positive
  have hV : V ⊆ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive := by
    intro t hh
    exact (mem_filter.mp hh).1
  have hm := houter X hX (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a x η R S T b K
    j positive V c β γ ζ hN hQ hNX hQX hR hS hRX hSX hT.le hNTup hβ hγ hζ hV
  have he := henergy N F a x η R S M Z T εSupport K b j cap positive c
    (betaClean β a) ζ E E ha hR hS hM hZ hNT hNF hx hη hSupport hE hE hb hzs
  have hlog : 0 ≤ Real.log (2 ^ (j 0 + 1) : ℕ) := by
    apply Real.log_nonneg
    have hp : 0 < (2 : ℕ) ^ (j 0 + 1) := by positivity
    exact_mod_cast (Nat.succ_le_of_lt hp)
  have hcount : 0 ≤ wGramSecondaryBaseCountBound K F j := by
    unfold wGramSecondaryBaseCountBound
    positivity
  have hzEnv := wGramResonanceScaleEnvelope_nonneg K F j ε
  have hsEnv := wGramSecondaryScaleEnvelope_nonneg hn.le κ δ Csecondary a R S K F j cap
  have hmEnv := wGramMainJointMean_nonneg δ Cτ Cjoint a K F j
  have hmFactor : 0 ≤ wGramDirectMainSubpowerFactor κ δ Cnonzero Ca a R S K j cap := by
    unfold wGramDirectMainSubpowerFactor
    positivity
  have he' : wSeparatedCorrelationEnergy x N S V c K (betaClean β a) ζ a ≤
      (E * E) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
        (wGramResonanceScaleBoxCard K F j : ℝ) * wGramResonanceScaleEnvelope K F j ε +
      wGramSecondaryBaseCountBound K F j *
        ((E * E) ^ 2 * wGramSecondaryScaleEnvelope κ δ Cnonzero Csecondary a R S K F j cap) +
      ((E * E) ^ 2 * wGramDirectMainSubpowerFactor κ δ Cnonzero Ca a R S K j cap) *
        wGramMainJointMean δ Cτ Cjoint a K F j := by
    simpa only [add_assoc] using he
  exact directNormalization_actual_cauchy_three hN hQ
    (wGramPrefix_subset N a x η R S M Z K b j cap positive) c j
    (betaClean β a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ
    (by positivity) (by positivity) (by positivity) (by positivity) hm he'

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectJoinedTerms

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def directJoinedMass (ρ Couter x T : ℝ) (j : Fin 5 → ℕ) : ℝ :=
  Couter * x ^ ρ * (8 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * T)

def directJoinedZero (ε ρ Czero Ccoeff x : ℝ) (K : WExtractedKey)
    (F : ℕ) (j : Fin 5 → ℕ) : ℝ :=
  ((Ccoeff * x ^ ρ) * (Ccoeff * x ^ ρ)) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
    (wGramResonanceScaleBoxCard K F j : ℝ) * wGramResonanceScaleEnvelope K F j ε

def directJoinedSecondary (κ δ ρ Cnonzero Csecondary Ccoeff x : ℝ)
    (a : ℤ) (R S : ℝ) (K : WExtractedKey) (F : ℕ) (j cap : Fin 5 → ℕ) : ℝ :=
  wGramSecondaryBaseCountBound K F j *
    ((((Ccoeff * x ^ ρ) * (Ccoeff * x ^ ρ)) ^ 2) *
      wGramSecondaryScaleEnvelope κ δ Cnonzero Csecondary a R S K F j cap)

def directJoinedMain (κ δ ρ Cnonzero Cτ Cjoint Ca Ccoeff x : ℝ)
    (a : ℤ) (R S : ℝ) (K : WExtractedKey) (F : ℕ) (j cap : Fin 5 → ℕ) : ℝ :=
  ((Ccoeff * x ^ ρ) * (Ccoeff * x ^ ρ)) ^ 2 *
    wGramDirectMainSubpowerFactor κ δ Cnonzero Ca a R S K j cap *
      wGramMainJointMean δ Cτ Cjoint a K F j

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPrefixAssembly

noncomputable abbrev wuRectangleCapsLiLiuPrereqFouvryDirectPrefixAssembly {ι : Type*} [Fintype ι] (lo hi : ι → ℕ) :
    Finset (ι → ℕ) := LiLiuPrereqFouvry.Rectangle.box lo hi


noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_prefix_coprime_commute (x S : ℝ) (N : Finset ℕ)
    (U : Finset (WExtractedTuple × ℤ)) (c : Finset (ℕ × ℕ)) (cap : Fin 5 → ℕ) :
    wAnalyticPrefix (wCoprimeFiber x N S U c) cap =
      wCoprimeFiber x N S (wAnalyticPrefix U cap) c := by
  ext t
  simp only [wAnalyticPrefix, wCoprimeFiber, mem_filter]
  tauto

theorem direct_block_prefix_assembly
    (x S : ℝ) (N : Finset ℕ) (U : Finset (WExtractedTuple × ℤ))
    (K : WExtractedKey) (j : Fin 5 → ℕ) (positive : Bool)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (B C : ℝ)
    (hcard : (((wAnalyticDyadicBlock U j positive).image (wCoprimeLabel x N S)).card : ℝ) ≤ C)
    (hB : 0 ≤ B)
    (hcell : ∀ c ∈ (wAnalyticDyadicBlock U j positive).image (wCoprimeLabel x N S),
      ∀ cap ∈ wuRectangleCapsLiLiuPrereqFouvryDirectPrefixAssembly (wAnalyticBoxLo j) (wAnalyticBoxHi j),
      wBlockAmplitude K j *
        ‖wAnalyticPrefixSum (wCoprimeFiber x N S (wAnalyticDyadicBlock U j positive) c)
          β c₁ γ ζ a cap‖ ≤ B) :
    wBlockAmplitude K j * wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j positive)
      j β c₁ γ ζ a ≤ C*B := by
  have hA : 0 ≤ wBlockAmplitude K j := by unfold wBlockAmplitude; positivity
  apply (mul_le_mul_of_nonneg_left
    (wAnalyticBlockPrefixMax_le_coprime x N S _ j β c₁ γ ζ a) hA).trans
  unfold wCoprimeBlockPrefixMajorant
  rw [mul_sum]
  calc
    _ ≤ ∑ _c ∈ (wAnalyticDyadicBlock U j positive).image (wCoprimeLabel x N S), B := by
      apply sum_le_sum
      intro c hc
      obtain ⟨cap, hcap, he⟩ := wAnalyticBlockPrefixMax_attained
        (wCoprimeFiber x N S (wAnalyticDyadicBlock U j positive) c) j β c₁ γ ζ a
      rw [he]
      exact hcell c hc cap hcap
    _ = (((wAnalyticDyadicBlock U j positive).image (wCoprimeLabel x N S)).card : ℝ)*B := by simp
    _ ≤ C*B := mul_le_mul_of_nonneg_right hcard hB

theorem direct_key_prefix_assembly
    (U : Finset (WExtractedTuple × ℤ)) (K : WExtractedKey)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (B D : ℝ)
    (hB : 0 ≤ B) (hD : ((U.image wAnalyticDyadicKey).card : ℝ) ≤ D)
    (hblock : ∀ j ∈ U.image wAnalyticDyadicKey, ∀ positive : Bool,
      wBlockAmplitude K j * wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j positive)
        j β c₁ γ ζ a ≤ B) :
    wAnalyticKeyPrefixMajorant U K β c₁ γ ζ a ≤ 2*D*B := by
  unfold wAnalyticKeyPrefixMajorant
  calc
    _ ≤ ∑ _j ∈ U.image wAnalyticDyadicKey, (B+B) := by
      apply sum_le_sum
      intro j hj
      rw [mul_add]
      exact add_le_add (hblock j hj true) (hblock j hj false)
    _ = 2*((U.image wAnalyticDyadicKey).card : ℝ)*B := by simp; ring
    _ ≤ 2*D*B := by gcongr

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectErrorScalar

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_power_to_log (C : ℝ) (hC : 0 ≤ C) (A : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C*x^2*x^(-ε) ≤ x^2/Real.log x^A := by
  filter_upwards [betaPayment_eventually_log_mul_rpow_le C hC A
      (show -ε < (0 : ℝ) by linarith),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (1 : ℝ)] with x hp hlog hx
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hs : C*Real.log x^A*x^(-ε) ≤ 1 := by
    apply le_trans _ (by simpa using hp)
    gcongr
    linarith
  apply (le_div_iff₀ (pow_pos hl0 A)).2
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg x)
  nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKPrefixReduction

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wellFactorable_signedError_sq_le_floor_prefix_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M ν : ℝ,
      1 ≤ M → 4 * M * T z = x →
      ε ≤ ν → ν ≤ 1 / 10+ε/10 → T z = x ^ ν →
      ∀ U : Finset ℕ,
      (∀ m ∈ U, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      ∀ α c : ℕ → ℝ,
      (∀ m ∈ U, |α m| ≤ (fouvryTau i m : ℝ)) →
      SignedWellFactorable j (x ^ ((5 - 5 * ν) / 9 - ε)) c →
      let L := x ^ ((5 - 5 * ν) / 9 - ε)
      let R₀ := x ^ c2RExponent ν ε
      let S₀ := x ^ c2SExponent ν ε
      let J := Nat.log 2 ⌈L ^ 2 / M * x ^ η⌉₊
      R₀ * S₀ = L ∧
        ∃ γ ζ : ℕ → ℝ,
          factorSupported R₀ γ ∧ factorSupported S₀ ζ ∧
          (∀ r, |γ r| ≤ (fouvryTau j r : ℝ)) ∧
          (∀ s, |ζ s| ≤ (fouvryTau j s : ℝ)) ∧ c = factorConvolution γ ζ ∧
          ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
            ∃ b ≤ J, ∃ K ∈ wExtractedKeyBox (x ^ η),
              signedError U (N z) (Ioc 0 ⌊L⌋₊) α (β z) c a ^ 2 ≤
                3072 * M * (∑ m ∈ U, α m ^ 2) * (J + 1 : ℕ) * (x ^ η) ^ 7 *
                  wAnalyticVariationConstant (Cscale*x ^ η) *
                  wAnalyticKeyPrefixMajorant
                    (wExtractedKeyFiber (wFloorCutoff M (x ^ η)) (N z)
                      (Ioc 0 ⌊L⌋₊) a (c2FiveSmallMask x η) R₀ S₀ (highOmegaCutoff x) b K)
                    K (betaClean (β z) a)
                    (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ζ a +
                  x ^ 2 / Real.log x ^ A := by
  filter_upwards [wellFactorable_signedError_sq_le_floor_key_kscale
    (i := i) (j := j) A hSW hT hN hβ hCscale hε hη,
    eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro z M ν hM he hεν hν hTν U hU α c hα hc
  obtain ⟨hRS, γ, ζ, hγ, hζ, hγτ, hζτ, hcγ, ha⟩ :=
    hx z M ν hM he hεν hν hTν U hU α c hα hc
  refine ⟨hRS, γ, ζ, hγ, hζ, hγτ, hζτ, hcγ, ?_⟩
  intro a ha0 hax
  obtain ⟨b, hb, y, hy, K, hK, hk⟩ := ha a ha0 hax
  have hZ : 0 ≤ x ^ η := Real.rpow_nonneg (by linarith) η
  have hp := wExtractedFloorKeyExponential_norm_le_prefixes_kscale
    (Q := Ioc 0 ⌊x ^ ((5 - 5 * ν) / 9 - ε)⌋₊)
    hCscale (lt_of_lt_of_le zero_lt_one hM) (lt_of_lt_of_le zero_lt_one (hT z)) hZ
    he.symm hy (fun n hn => (hN z n hn).1) (fun _ hq => (mem_Ioc.mp hq).1) hax
    (betaClean (β z) a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
    γ ζ (c2FiveSmallMask x η) (x ^ c2RExponent ν ε) (x ^ c2SExponent ν ε)
    (highOmegaCutoff x) b K
  refine ⟨b, hb, K, hK, hk.trans (add_le_add ?_ le_rfl)⟩
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 3072 * M * (∑ m ∈ U, α m ^ 2) *
      (Nat.log 2 ⌈(x ^ ((5 - 5 * ν) / 9 - ε)) ^ 2 / M * x ^ η⌉₊ + 1 : ℕ) *
        (x ^ η) ^ 7 from by positivity)
  convert hm using 1
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourcePairingFinal

open scoped Classical BigOperators Interval ENNReal

open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

private noncomputable def wu428_sourceWeighted (s : ℝ) : ℝ :=
  s * suzukiProposition118SourceQ s

set_option maxHeartbeats 1200000 in

private noncomputable def wu428_sourceWeightedPrimitive (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, wu428_sourceWeighted t

set_option maxHeartbeats 1200000 in

private theorem wu428_continuousWithinAt_sourceQ_Ici
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    ContinuousWithinAt suzukiProposition118SourceQ (Ici s) s := by
  by_cases hs2 : s < 2
  · have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hs)
    have hrat : ContinuousAt
        (fun u : ℝ => SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude / u) s :=
      continuousAt_const.div continuousAt_id hs0
    apply hrat.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hs2)] with u hu
      rw [suzukiProposition118SourceQ, ite_eq_left hu]
    · rw [suzukiProposition118SourceQ, ite_eq_left hs2]
  · have hs2' : 2 ≤ s := le_of_not_gt hs2
    have hW := continuousOn_weighted_suzukiProposition118SourceQ hH
      (M := s + 1) (by linarith)
    have hWsmall : ContinuousWithinAt wu428_sourceWeighted (Icc s (s + 1)) s := by
      apply (hW.continuousWithinAt ⟨hs2', by linarith⟩).mono
      intro u hu
      exact ⟨hs2'.trans hu.1, hu.2⟩
    have hsets : Icc s (s + 1) =ᶠ[𝓝 s] Ici s := by
      filter_upwards [Iio_mem_nhds (by linarith : s < s + 1)] with u hu
      change (s ≤ u ∧ u ≤ s + 1) ↔ s ≤ u
      exact ⟨fun h => h.1, fun h => ⟨h, hu.le⟩⟩
    have hWright : ContinuousWithinAt wu428_sourceWeighted (Ici s) s :=
      hWsmall.congr_set hsets
    have hdiv := hWright.div continuousWithinAt_id (ne_of_gt (by linarith : 0 < s))
    apply hdiv.congr
    · intro u hu
      change s ≤ u at hu
      dsimp [wu428_sourceWeighted]
      field_simp [ne_of_gt (by linarith [hu] : 0 < u)]
    · dsimp [wu428_sourceWeighted]
      field_simp [ne_of_gt (by linarith : 0 < s)]

set_option maxHeartbeats 1200000 in

private theorem wu428_continuousWithinAt_sourceWeighted_Ici
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    ContinuousWithinAt wu428_sourceWeighted (Ici s) s := by
  exact continuousWithinAt_id.mul (wu428_continuousWithinAt_sourceQ_Ici hH hs)

set_option maxHeartbeats 1200000 in

private theorem wu428_sourceWeighted_intervalIntegrable_history
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    IntervalIntegrable wu428_sourceWeighted volume x y := by
  have hc : IntervalIntegrable
      (fun _ : ℝ => SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude)
      volume x y := continuousOn_const.intervalIntegrable
  apply hc.congr_ae
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (2 : ℝ))
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t ht2 ht
  rw [uIoc_of_le hxy] at ht
  have htlt : t < 2 := lt_of_le_of_ne (ht.2.trans hy) (fun h => ht2 h)
  dsimp [wu428_sourceWeighted]
  rw [suzukiProposition118SourceQ, ite_eq_left htlt]
  have ht0 : t ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hx.trans ht.1.le))
  field_simp [ht0]

set_option maxHeartbeats 1200000 in

private theorem wu428_sourceWeighted_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable wu428_sourceWeighted volume x y := by
  by_cases hy : y ≤ 2
  · exact wu428_sourceWeighted_intervalIntegrable_history hx hxy hy
  · have h2y : 2 ≤ y := le_of_not_ge hy
    by_cases hx2 : 2 ≤ x
    · have hc : ContinuousOn wu428_sourceWeighted (Set.uIcc x y) := by
        rw [uIcc_of_le hxy]
        change ContinuousOn (fun s => s * suzukiProposition118SourceQ s) (Icc x y)
        exact (continuousOn_weighted_suzukiProposition118SourceQ hH h2y).mono
          (by intro s hs; exact ⟨hx2.trans hs.1, hs.2⟩)
      exact hc.intervalIntegrable
    · have hxle2 : x ≤ 2 := le_of_not_ge hx2
      have hlo := wu428_sourceWeighted_intervalIntegrable_history hx hxle2 le_rfl
      have hhi : IntervalIntegrable wu428_sourceWeighted volume 2 y := by
        have hc : ContinuousOn wu428_sourceWeighted (Set.uIcc (2 : ℝ) y) := by
          rw [uIcc_of_le h2y]
          change ContinuousOn (fun s => s * suzukiProposition118SourceQ s) (Icc 2 y)
          exact continuousOn_weighted_suzukiProposition118SourceQ hH h2y
        exact hc.intervalIntegrable
      exact hlo.trans hhi

set_option maxHeartbeats 1200000 in

private theorem wu428_stronglyMeasurableAtFilter_sourceWeighted_Ioi
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    StronglyMeasurableAtFilter wu428_sourceWeighted (𝓝[Ioi s] s) volume := by
  refine ⟨Ioc s (s + 1), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio (s + 1), Iio_mem_nhds (by linarith), ?_⟩
    intro u hu
    exact ⟨hu.2, hu.1.le⟩
  · exact (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : s ≤ s + 1)).1
      (wu428_sourceWeighted_intervalIntegrable hH hs (by linarith))).mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable

set_option maxHeartbeats 1200000 in

private theorem wu428_hasDerivWithinAt_sourceWeightedPrimitive_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    HasDerivWithinAt wu428_sourceWeightedPrimitive (wu428_sourceWeighted s) (Ici s) s := by
  have h := intervalIntegral.integral_hasDerivWithinAt_right
    (wu428_sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := s) (by norm_num) hs)
    (s := Ici s) (t := Ioi s)
    (wu428_stronglyMeasurableAtFilter_sourceWeighted_Ioi hH hs)
    ((wu428_continuousWithinAt_sourceWeighted_Ici hH hs).mono Ioi_subset_Ici_self)
  change HasDerivWithinAt (fun u => ∫ t in (1 : ℝ)..u, wu428_sourceWeighted t)
    (wu428_sourceWeighted s) (Ici s) s
  exact h

set_option maxHeartbeats 1200000 in

private theorem wu428_hasDerivWithinAt_sourceWeighted_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    HasDerivWithinAt wu428_sourceWeighted
      (-suzukiProposition118SourceQ (s - 1)) (Ici s) s := by
  let f : ℝ → ℝ := fun t => suzukiProposition118SourceQ (t - 1)
  have hfcont : ContinuousWithinAt f (Ici s) s := by
    have hshift : ContinuousWithinAt (fun u : ℝ => u - 1) (Ici s) s :=
      ((hasDerivAt_id s).sub_const 1).continuousAt.continuousWithinAt
    have hc := ContinuousWithinAt.comp
      (f := fun u : ℝ => u - 1) (g := suzukiProposition118SourceQ)
      (s := Ici s) (t := Ici (s - 1))
      (wu428_continuousWithinAt_sourceQ_Ici hH (s := s - 1) (by linarith)) hshift
      (by
        intro u hu
        change s ≤ u at hu
        change s - 1 ≤ u - 1
        exact sub_le_sub_right hu 1)
    exact hc
  have hfmeas : StronglyMeasurableAtFilter f (𝓝[Ioi s] s) volume := by
    refine ⟨Ioc s (s + 1), ?_, ?_⟩
    · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (s + 1), Iio_mem_nhds (by linarith), ?_⟩
      intro u hu
      exact ⟨hu.2, hu.1.le⟩
    · exact (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : s ≤ s + 1)).1
        (suzukiProposition118SourceQ_shift_intervalIntegrable hH hs (by linarith))).mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable
  have hprim := intervalIntegral.integral_hasDerivWithinAt_right
    (suzukiProposition118SourceQ_shift_intervalIntegrable hH
      (x := (2 : ℝ)) (y := s) (by norm_num) hs)
    (s := Ici s) (t := Ioi s) hfmeas (hfcont.mono Ioi_subset_Ici_self)
  have hbase := hprim.neg.const_add
    ((2 : ℝ) * suzukiProposition118SourceQ 2)
  apply hbase.congr
  · intro u hu
    have hdde := suzukiProposition118SourceQ_weighted_sub hH
      (x := (2 : ℝ)) (y := u) (by norm_num) (hs.trans hu)
    dsimp [wu428_sourceWeighted, f]
    linarith
  · have hdde := suzukiProposition118SourceQ_weighted_sub hH
      (x := (2 : ℝ)) (y := s) (by norm_num) hs
    dsimp [wu428_sourceWeighted, f]
    linarith

set_option maxHeartbeats 1200000 in

private theorem wu428_hasDerivWithinAt_sourceWeighted_movingWindow_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    HasDerivWithinAt
      (fun u => ∫ t in u - 1..u, wu428_sourceWeighted t)
      (wu428_sourceWeighted s - wu428_sourceWeighted (s - 1)) (Ici s) s := by
  have hright := wu428_hasDerivWithinAt_sourceWeightedPrimitive_right hH (s := s) (by linarith)
  have hleft0 := wu428_hasDerivWithinAt_sourceWeightedPrimitive_right hH
    (s := s - 1) (by linarith)
  have hshift : HasDerivWithinAt (fun u : ℝ => u - 1) 1 (Ici s) s :=
    ((hasDerivAt_id s).sub_const 1).hasDerivWithinAt
  have hmap : MapsTo (fun u : ℝ => u - 1) (Ici s) (Ici (s - 1)) := by
    intro u hu
    change s ≤ u at hu
    exact sub_le_sub_right hu 1
  have hleft := hleft0.comp s hshift hmap
  have hsub0 := hright.sub hleft
  have hsub : HasDerivWithinAt
      (wu428_sourceWeightedPrimitive - wu428_sourceWeightedPrimitive ∘ fun u => u - 1)
      (wu428_sourceWeighted s - wu428_sourceWeighted (s - 1)) (Ici s) s :=
    hsub0.congr_deriv (by rw [mul_one])
  apply hsub.congr
  · intro u hu
    have hu1 : 1 ≤ u - 1 := by linarith [hs.trans hu]
    have huu : u - 1 ≤ u := by linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (wu428_sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := u - 1)
        (by norm_num) hu1)
      (wu428_sourceWeighted_intervalIntegrable hH (x := u - 1) (y := u) hu1 huu)
    dsimp [wu428_sourceWeightedPrimitive] at hadd ⊢
    linarith
  · have hu1 : 1 ≤ s - 1 := by linarith
    have huu : s - 1 ≤ s := by linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (wu428_sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := s - 1)
        (by norm_num) hu1)
      (wu428_sourceWeighted_intervalIntegrable hH (x := s - 1) (y := s) hu1 huu)
    dsimp [wu428_sourceWeightedPrimitive] at hadd ⊢
    linarith

set_option maxHeartbeats 1200000 in

theorem hasDerivWithinAt_suzukiProposition118SourceQPairing_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    HasDerivWithinAt suzukiProposition118SourceQPairing 0 (Ici s) s := by
  have hq : HasDerivWithinAt (fun u : ℝ => u - 1) 1 (Ici s) s :=
    ((hasDerivAt_id s).sub_const 1).hasDerivWithinAt
  have hW := wu428_hasDerivWithinAt_sourceWeighted_right hH hs
  have hpoint := hq.mul hW
  have hwindow := wu428_hasDerivWithinAt_sourceWeighted_movingWindow_right hH hs
  have hout0 := hpoint.sub hwindow
  have hout : HasDerivWithinAt
      ((fun u : ℝ => u - 1) * wu428_sourceWeighted -
        fun u => ∫ t in u - 1..u, wu428_sourceWeighted t)
      0 (Ici s) s :=
    hout0.congr_deriv (by dsimp [wu428_sourceWeighted]; ring)
  apply hout.congr_of_eventuallyEq
  · filter_upwards [] with u
    simp only [suzukiProposition118SourceQPairing, section10SignedPairing, suzukiProposition118KappaOneSourceAdjoint, one_mul]
    dsimp [wu428_sourceWeighted]
    congr 1
    · ring
    · apply intervalIntegral.integral_congr
      intro t _
      ring
  · simp only [suzukiProposition118SourceQPairing, section10SignedPairing, suzukiProposition118KappaOneSourceAdjoint, one_mul]
    dsimp [wu428_sourceWeighted]
    congr 1
    · ring
    · apply intervalIntegral.integral_congr
      intro t _
      ring

set_option maxHeartbeats 1200000 in

theorem continuousOn_suzukiProposition118SourceQPairing
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {M : ℝ} (hM : 2 ≤ M) :
    ContinuousOn suzukiProposition118SourceQPairing (Icc 2 M) := by
  have hW := continuousOn_weighted_suzukiProposition118SourceQ hH hM
  have hInt := wu428_sourceWeighted_intervalIntegrable hH
    (x := (1 : ℝ)) (y := M) (by norm_num) (by linarith)
  have hIntOn : IntegrableOn wu428_sourceWeighted (Icc 1 M) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (1 : ℝ) ≤ M)).1 hInt
  have hJset := intervalIntegral.continuousOn_primitive hIntOn
  have hJ : ContinuousOn wu428_sourceWeightedPrimitive (Icc 1 M) := by
    apply hJset.congr
    intro s hs
    change (∫ t in (1 : ℝ)..s, wu428_sourceWeighted t) =
      ∫ t in Ioc (1 : ℝ) s, wu428_sourceWeighted t
    exact intervalIntegral.integral_of_le hs.1
  have hJright : ContinuousOn (fun s => wu428_sourceWeightedPrimitive s) (Icc 2 M) :=
    hJ.mono (Icc_subset_Icc_left (by norm_num : (1 : ℝ) ≤ 2))
  have hJleft : ContinuousOn (fun s => wu428_sourceWeightedPrimitive (s - 1)) (Icc 2 M) := by
    apply hJ.comp (continuousOn_id.sub continuousOn_const)
    intro s hs
    change 1 ≤ s - 1 ∧ s - 1 ≤ M
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmodel : ContinuousOn
      (fun s => (s - 1) * wu428_sourceWeighted s -
        (wu428_sourceWeightedPrimitive s - wu428_sourceWeightedPrimitive (s - 1)))
      (Icc 2 M) := by
    exact ((continuousOn_id.sub continuousOn_const).mul hW).sub (hJright.sub hJleft)
  apply hmodel.congr
  intro s hs
  have hs1 : 1 ≤ s - 1 := by linarith [hs.1]
  have hss : s - 1 ≤ s := by linarith
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (wu428_sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := s - 1)
      (by norm_num) hs1)
    (wu428_sourceWeighted_intervalIntegrable hH (x := s - 1) (y := s) hs1 hss)
  simp only [suzukiProposition118SourceQPairing, section10SignedPairing, one_mul,
    suzukiProposition118KappaOneSourceAdjoint]
  dsimp [wu428_sourceWeighted, wu428_sourceWeightedPrimitive] at hadd ⊢
  simp only [add_sub_cancel_right]
  linarith

set_option maxHeartbeats 1200000 in

theorem suzukiProposition118SourceQPairing_eq_lowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {y : ℝ} (hy : 2 ≤ y) :
    suzukiProposition118SourceQPairing y =
      suzukiProposition118SourceQPairing 2 := by
  exact constant_of_has_deriv_right_zero
    (continuousOn_suzukiProposition118SourceQPairing hH hy)
    (fun x hx => hasDerivWithinAt_suzukiProposition118SourceQPairing_right hH hx.1)
    y ⟨hy, le_rfl⟩

set_option maxHeartbeats 1200000 in

theorem suzukiProposition118SourceQPairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {y : ℝ} (hy : 2 ≤ y) :
    suzukiProposition118SourceQPairing y = 0 := by
  have hev : suzukiProposition118SourceQPairing =ᶠ[atTop]
      (fun _ => suzukiProposition118SourceQPairing 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact suzukiProposition118SourceQPairing_eq_lowerBoundary hH hs
  have hconst : Tendsto suzukiProposition118SourceQPairing atTop
      (𝓝 (suzukiProposition118SourceQPairing 2)) :=
    tendsto_const_nhds.congr' hev.symm
  have htwo : suzukiProposition118SourceQPairing 2 = 0 :=
    tendsto_nhds_unique hconst (tendsto_suzukiProposition118SourceQPairing_zero hH)
  rw [suzukiProposition118SourceQPairing_eq_lowerBoundary hH hy, htwo]

set_option maxHeartbeats 1200000 in

theorem suzukiLowerBoundaryLimit_eq_zero_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiLowerBoundaryLimit = 0 := by
  have hp := suzukiProposition118SourceQPairing_zero hH (y := (2 : ℝ)) (by norm_num)
  rw [suzukiProposition118SourceQPairing_at_lowerBoundary hH,
    suzukiProposition118LowerBoundaryPairingScalar_eq_neg] at hp
  linarith

set_option maxHeartbeats 1200000 in

theorem suzukiProposition118SourceTMinus_at_two_eq_one
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiProposition118SourceTMinus 2 = 1 := by
  rw [suzukiProposition118SourceTMinus_eq]
  exact suzukiLowerBoundaryLimit_eq_zero_iff.mp
    (suzukiLowerBoundaryLimit_eq_zero_of_sourceContract hH)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveFactorFirstIntervalIdentity

open scoped Classical BigOperators Interval

open Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    1 - suzukiProposition118SourceTMinus s =
      suzukiLowerSieveFactorFirstInterval s := by
  have hpartial : Tendsto (fun m => suzukiEvenSourceLowerPartialSum m s) atTop
      (𝓝 (suzukiProposition118SourceTMinus s)) := by
    simpa only [suzukiProposition118SourceTMinus_eq] using
      tendsto_suzukiEvenSourceLowerPartialSum_real hH hs2
  have hleft : Tendsto
      (fun m => 1 - suzukiEvenSourceLowerPartialSum m s) atTop
      (𝓝 (1 - suzukiProposition118SourceTMinus s)) :=
    tendsto_const_nhds.sub hpartial
  have hboundary : Tendsto suzukiFiniteLowerBoundary atTop (𝓝 0) := by
    simpa only [suzukiLowerBoundaryLimit_eq_zero_of_sourceContract hH] using
      tendsto_suzukiFiniteLowerBoundary hH
  have hamplitude := tendsto_suzukiFiniteLowerAmplitude_residual_zero hH s
  have hboundaryDiv : Tendsto (fun m => suzukiFiniteLowerBoundary m / s) atTop
      (𝓝 0) := by
    simpa using hboundary.div_const s
  have hfactor : Tendsto
      (fun _ : ℕ => suzukiLowerSieveFactorFirstInterval s) atTop
      (𝓝 (suzukiLowerSieveFactorFirstInterval s)) := tendsto_const_nhds
  have hright : Tendsto
      (fun m =>
        suzukiLowerSieveFactorFirstInterval s +
          suzukiFiniteLowerBoundary m / s +
          (suzukiFiniteLowerAmplitude m - suzukiLowerSieveAmplitude) / s *
            (∫ t in (2 : ℝ)..s, (t - 1)⁻¹))
      atTop (𝓝 (suzukiLowerSieveFactorFirstInterval s)) := by
    simpa using ((hfactor.add hboundaryDiv).add hamplitude)
  have heq :
      (fun m => 1 - suzukiEvenSourceLowerPartialSum m s) =ᶠ[atTop]
        (fun m =>
          suzukiLowerSieveFactorFirstInterval s +
            suzukiFiniteLowerBoundary m / s +
            (suzukiFiniteLowerAmplitude m - suzukiLowerSieveAmplitude) / s *
              (∫ t in (2 : ℝ)..s, (t - 1)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact one_sub_evenPartialSum_eq_firstInterval_add_residuals hm hs2 hs4
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147ContinuousLowerFactor

open scoped Classical BigOperators Interval

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem finiteSourceLayer_adaptive_le_suzukiProposition118SourceTMinus
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {α : Type*} (carrier : Finset α) {s : ℝ} (hs : 2 ≤ s) :
    finiteSourceLayer 1 2 (2 * (carrier.card + 1)) s ≤
      suzukiProposition118SourceTMinus s := by
  rw [finiteSourceLayer_two_mul_eq_sum_evenLayers]
  unfold suzukiProposition118SourceTMinus
  exact
    (summable_suzukiProposition118SourceTMinus_of_sourceContract hH hs).sum_le_tsum
      (Finset.range (carrier.card + 1))
      (fun k _ => suzukiLayer_one_two_even_nonneg hs k)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiContinuousLowerFactorSecondInterval

namespace MathlibNt.SieveTheory

open MeasureTheory intervalIntegral Set

open scoped Interval BigOperators

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

noncomputable def suzukiContinuousLowerTail (s : ℝ) : ℝ :=
  suzukiProposition118SourceTMinus s

noncomputable def suzukiContinuousLowerFactor (s : ℝ) : ℝ :=
  1 - suzukiContinuousLowerTail s

noncomputable def suzukiContinuousUpperFactor (s : ℝ) : ℝ :=
  1 + suzukiProposition118SourceTPlus s

private theorem wu431_upper_inner_shift {u : ℝ} :
    (∫ x in (3 : ℝ)..u, Real.log (x - 2) / (x - 1)) =
      ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t := by
  let f : ℝ → ℝ := fun t => Real.log (t - 1) / t
  have h := intervalIntegral.integral_comp_sub_right (a := (3 : ℝ)) (b := u) f 1
  calc
    (∫ x in (3 : ℝ)..u, Real.log (x - 2) / (x - 1)) =
        ∫ x in (3 : ℝ)..u, f (x - 1) := by
      apply intervalIntegral.integral_congr
      intro x _hx
      dsimp [f]
      congr 2; ring
    _ = ∫ t in (2 : ℝ)..(u - 1), f t := by
      convert h using 1; norm_num
    _ = ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t := by rfl

theorem suzukiContinuousUpperFactor_eq_second_source_formula
    {H : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatLayers}
    (hH : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatSourceContract H)
    {u : ℝ} (hu₃ : 3 ≤ u) (hu₅ : u ≤ 5) :
    suzukiContinuousUpperFactor u =
      suzukiLowerSieveAmplitude / u *
        (1 + ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t) := by
  have hsource := suzukiProposition118SourceTPlus_weighted_sub hH
    (x := (3 : ℝ)) (y := u) (by norm_num) hu₃
  have hpoint : ∀ x ∈ Set.uIcc (3 : ℝ) u,
      suzukiProposition118SourceTMinus (x - 1) =
        1 - suzukiLowerSieveAmplitude * (Real.log (x - 2) / (x - 1)) := by
    rw [Set.uIcc_of_le hu₃]
    intro x hx
    have hx₂ : 2 ≤ x - 1 := by linarith [hx.1]
    have hx₄ : x - 1 ≤ 4 := by linarith [hx.2, hu₅]
    have hid := one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      hH hx₂ hx₄
    rw [suzukiLowerSieveFactorFirstInterval_eq_log hx₂ hx₄] at hid
    calc
      suzukiProposition118SourceTMinus (x - 1) =
          1 - (1 - suzukiProposition118SourceTMinus (x - 1)) := by ring
      _ = 1 - suzukiLowerSieveAmplitude * Real.log (x - 1 - 1) / (x - 1) := by
        rw [hid]
      _ = 1 - suzukiLowerSieveAmplitude * (Real.log (x - 2) / (x - 1)) := by ring_nf
  rw [intervalIntegral.integral_congr hpoint] at hsource
  have hratio : IntervalIntegrable
      (fun x : ℝ => Real.log (x - 2) / (x - 1)) volume 3 u := by
    apply ContinuousOn.intervalIntegrable
    apply (Real.continuousOn_log.comp
      (continuousOn_id.sub continuousOn_const) ?_).div
      (continuousOn_id.sub continuousOn_const)
    · intro x hx
      rw [Set.uIcc_of_le hu₃] at hx
      change x - 1 ≠ 0
      exact ne_of_gt (by linarith [hx.1] : 0 < x - 1)
    · intro x hx
      rw [Set.uIcc_of_le hu₃] at hx
      change x - 2 ≠ 0
      exact ne_of_gt (by linarith [hx.1] : 0 < x - 2)
  have hone : IntervalIntegrable (fun _x : ℝ => (1 : ℝ)) volume 3 u :=
    continuousOn_const.intervalIntegrable
  rw [intervalIntegral.integral_sub hone
    (hratio.const_mul suzukiLowerSieveAmplitude),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hsource
  rw [wu431_upper_inner_shift] at hsource
  have hbase : 3 * suzukiProposition118SourceTPlus 3 =
      suzukiLowerSieveAmplitude - 3 := by
    exact mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := (3 : ℝ)) (by norm_num) (by norm_num)
  have hu0 : u ≠ 0 := by linarith
  unfold suzukiContinuousUpperFactor
  field_simp
  change (1 + suzukiProposition118SourceTPlus u) * u = _
  simp only [smul_eq_mul, mul_one] at hsource
  ring_nf at hsource hbase ⊢
  nlinarith [hsource, hbase]

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePairingNormalization

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set

open scoped Interval BigOperators

open SuzukiFiniteContinuousLayers

noncomputable section

noncomputable def suzukiUpperSourceP (s : ℝ) : ℝ :=
  if s ≤ 2 then suzukiLowerSieveAmplitude / s
  else suzukiContinuousUpperFactor s + suzukiContinuousLowerFactor s

noncomputable def suzukiUpperSourcePairing (p : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * p s * suzukiUpperSourceP s +
    ∫ t in (s - 1)..s, p (t + 1) * suzukiUpperSourceP t

@[simp] theorem suzukiUpperSourceP_of_le_two {s : ℝ} (hs : s ≤ 2) :
    suzukiUpperSourceP s = suzukiLowerSieveAmplitude / s := by
  simp [suzukiUpperSourceP, hs]

theorem suzukiUpperSourceP_of_two_lt {s : ℝ} (hs : 2 < s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s - suzukiContinuousLowerTail s := by
  rw [suzukiUpperSourceP]
  simp only [ite_eq_right (not_le_of_gt hs), suzukiContinuousUpperFactor,
    suzukiContinuousLowerFactor, suzukiContinuousLowerTail]
  ring

theorem integral_upperAdjoint_shift_div_eq_sub
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    (∫ t in (1 : ℝ)..2, p (t + 1) / t) = p 1 - p 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (-p) (p (t + 1) / t) t := by
    intro t ht
    simpa only [neg_div, neg_neg] using (hp t ht).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · change -p 2 - -p 1 = p 1 - p 2
    ring
  · exact hint

theorem suzukiUpperSourcePairing_two_eq_amplitude_mul_adjoint_one
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    suzukiUpperSourcePairing p 2 = suzukiLowerSieveAmplitude * p 1 := by
  unfold suzukiUpperSourcePairing
  rw [show (2 : ℝ) - 1 = 1 by norm_num,
    suzukiUpperSourceP_of_le_two (by norm_num : (2 : ℝ) ≤ 2)]
  have hIntegral :
      (∫ t in (1 : ℝ)..2, p (t + 1) * suzukiUpperSourceP t) =
        suzukiLowerSieveAmplitude * ∫ t in (1 : ℝ)..2, p (t + 1) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    rw [suzukiUpperSourceP_of_le_two ht.2]
    ring
  rw [hIntegral, integral_upperAdjoint_shift_div_eq_sub hp hint]
  ring

theorem suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_upperPairing
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2)
    (hpair : suzukiUpperSourcePairing p 2 = 2)
    (hpone : p 1 = Real.exp (-Real.eulerMascheroniConstant)) :
    suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant := by
  rw [suzukiUpperSourcePairing_two_eq_amplitude_mul_adjoint_one hp hint,
    hpone] at hpair
  have hexp : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  apply (mul_right_cancel₀ hexp)
  rw [hpair]
  rw [mul_assoc, ← Real.exp_add]
  simp

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiStandardUpperAdjoint

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set

open scoped Interval

noncomputable section

noncomputable def suzukiEinKernel : ℝ → ℝ :=
  Function.update (fun x : ℝ => (1 - Real.exp (-x)) / x) 0 1

@[simp] theorem suzukiEinKernel_zero : suzukiEinKernel 0 = 1 := by
  simp [suzukiEinKernel]

theorem suzukiEinKernel_of_ne {x : ℝ} (hx : x ≠ 0) :
    suzukiEinKernel x = (1 - Real.exp (-x)) / x := by
  simp [suzukiEinKernel, hx]

theorem continuous_suzukiEinKernel : Continuous suzukiEinKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hderiv : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) 1 0 := by
      simpa using ((hasDerivAt_neg' (0 : ℝ)).exp.const_sub 1)
    simpa [suzukiEinKernel] using hderiv.continuousAt_div
  · rw [suzukiEinKernel, continuousAt_update_of_ne hx]
    fun_prop

noncomputable def suzukiEin (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, suzukiEinKernel t

noncomputable def suzukiStandardUpperAdjoint (s : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, Real.exp (-s * x - suzukiEin x)

theorem mul_suzukiEinKernel {x : ℝ} (hx : x ≠ 0) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rw [suzukiEinKernel_of_ne hx]
  field_simp

theorem mul_suzukiEinKernel_all (x : ℝ) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_suzukiEinKernel hx

theorem suzukiEinKernel_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ suzukiEinKernel x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rw [suzukiEinKernel_of_ne hx0]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hx

theorem suzukiEin_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ suzukiEin x := by
  unfold suzukiEin
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact suzukiEinKernel_nonneg ht.1

theorem hasDerivAt_suzukiEin
    {x : ℝ} :
    HasDerivAt suzukiEin (suzukiEinKernel x) x := by
  unfold suzukiEin
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_suzukiEinKernel.intervalIntegrable 0 x)
    (continuous_suzukiEinKernel.stronglyMeasurableAtFilter
      (μ := volume) (l := 𝓝 x)) continuous_suzukiEinKernel.continuousAt

theorem continuous_suzukiEin : Continuous suzukiEin := by
  rw [continuous_iff_continuousAt]
  exact fun x => (hasDerivAt_suzukiEin (x := x)).continuousAt

theorem integrableOn_standardUpperAdjoint_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hscale : IntegrableOn (fun x : ℝ => Real.exp (-(s * x))) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u)) 0 hs).mpr (by simpa using hbase)
  apply MeasureTheory.Integrable.mono hscale
  · have hlinear : Continuous (fun x : ℝ => -s * x) :=
      continuous_const.mul continuous_id
    have hcont : Continuous (fun x : ℝ =>
        Real.exp (-s * x - suzukiEin x)) :=
      Real.continuous_exp.comp (hlinear.sub continuous_suzukiEin)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    linarith

theorem hasDerivAt_mul_exp_neg_suzukiEin
    (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-suzukiEin y))
      (Real.exp (-x - suzukiEin x)) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hneg : HasDerivAt (fun y : ℝ => Real.exp (-suzukiEin y))
      (Real.exp (-suzukiEin x) * -suzukiEinKernel x) x := by
    simpa only [Pi.neg_apply] using hEin.neg.exp
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hprod := hid.mul hneg
  have heq :
      1 * Real.exp (-suzukiEin x) +
          x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
        Real.exp (-x - suzukiEin x) := by
    rw [show x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
      Real.exp (-suzukiEin x) * -(x * suzukiEinKernel x) by ring,
      mul_suzukiEinKernel_all x]
    rw [show 1 * Real.exp (-suzukiEin x) +
        Real.exp (-suzukiEin x) * -(1 - Real.exp (-x)) =
      Real.exp (-suzukiEin x) * Real.exp (-x) by ring,
      ← Real.exp_add]
    congr 1; ring
  exact hprod.congr_deriv heq

theorem integral_exp_neg_sub_suzukiEin_zero_to (R : ℝ) :
    (∫ x in (0 : ℝ)..R, Real.exp (-x - suzukiEin x)) =
      R * Real.exp (-suzukiEin R) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_mul_exp_neg_suzukiEin x)]
  · simp [suzukiEin]
  · exact (Real.continuous_exp.comp
      ((continuous_neg.sub continuous_suzukiEin))).intervalIntegrable 0 R

def SuzukiEinEulerTailAsymptotic : Prop :=
  Tendsto (fun x : ℝ => x * Real.exp (-suzukiEin x)) atTop
    (nhds (Real.exp (-Real.eulerMascheroniConstant)))

theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    (htail : SuzukiEinEulerTailAsymptotic) :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x - suzukiEin x)
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      simp only [mem_iUnion, mem_Ioc]
      exact ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro m n hmn x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hmn)⟩
  have hint : IntegrableOn f (Ioi 0) := by
    simpa [f] using
      (integrableOn_standardUpperAdjoint_integrand (s := (1 : ℝ)) zero_lt_one)
  have hlimIntegral : Tendsto
      (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), f x)
      atTop (nhds (∫ x in Ioi (0 : ℝ), f x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (f := f) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono
      (by rwa [hunion])
    simpa only [hunion] using h
  have hfinite (n : ℕ) :
      (∫ x in Ioc (0 : ℝ) (n : ℝ), f x) =
        (n : ℝ) * Real.exp (-suzukiEin n) := by
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    simpa only [f] using integral_exp_neg_sub_suzukiEin_zero_to (n : ℝ)
  have hlimBoundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-suzukiEin n)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) :=
    htail.comp tendsto_natCast_atTop_atTop
  have heqIntegral :
      (∫ x in Ioi (0 : ℝ), f x) =
        Real.exp (-Real.eulerMascheroniConstant) := by
    apply tendsto_nhds_unique hlimIntegral
    exact hlimBoundary.congr' (Filter.Eventually.of_forall fun n => (hfinite n).symm)
  simpa [suzukiStandardUpperAdjoint, f] using heqIntegral

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEinEulerTailAsymptotic

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set

open scoped Interval

noncomputable section

private noncomputable def wu437_einNatKernel (n : ℕ) : ℝ → ℝ :=
  Function.update (fun u : ℝ => (1 - Real.exp (-(n : ℝ) * u)) / u) 0 n

private noncomputable def wu437_harmonicKernel (n : ℕ) : ℝ → ℝ :=
  Function.update (fun u : ℝ => (1 - (1 - u) ^ n) / u) 0 n

private noncomputable def wu437_gapKernel (n : ℕ) : ℝ → ℝ :=
  fun u => wu437_harmonicKernel n u - wu437_einNatKernel n u

private theorem wu437_continuous_einNatKernel (n : ℕ) : Continuous (wu437_einNatKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - Real.exp (-(n : ℝ) * y)) n 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((((hasDerivAt_id (0 : ℝ)).const_mul (-(n : ℝ))).exp).const_sub 1)
    simpa [wu437_einNatKernel] using hderiv.continuousAt_div
  · rw [wu437_einNatKernel, continuousAt_update_of_ne hu]
    fun_prop

private theorem wu437_continuous_harmonicKernel (n : ℕ) : Continuous (wu437_harmonicKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - (1 - y) ^ n) n 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow n).const_sub 1)
    simpa [wu437_harmonicKernel] using hderiv.continuousAt_div
  · rw [wu437_harmonicKernel, continuousAt_update_of_ne hu]
    fun_prop

private theorem wu437_continuous_gapKernel (n : ℕ) : Continuous (wu437_gapKernel n) :=
  (wu437_continuous_harmonicKernel n).sub (wu437_continuous_einNatKernel n)

private theorem wu437_suzukiEin_nat_eq_integral_einNatKernel (n : ℕ) :
    suzukiEin n = ∫ u in (0 : ℝ)..1, wu437_einNatKernel n u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin, wu437_einNatKernel]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    suzukiEin (n : ℝ) = (n : ℝ) * ∫ u in (0 : ℝ)..1, suzukiEinKernel (u * (n : ℝ)) := by
      simp [suzukiEin]
    _ = ∫ u in (0 : ℝ)..1, (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ u in (0 : ℝ)..1, wu437_einNatKernel n u := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      have hun0 : u * (n : ℝ) ≠ 0 := mul_ne_zero hu0 hn0
      change (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) = wu437_einNatKernel n u
      rw [suzukiEinKernel_of_ne hun0]
      simp [wu437_einNatKernel, hu0]
      field_simp [hu0, hn0]

private theorem wu437_integral_harmonicKernel (n : ℕ) :
    ∫ u in (0 : ℝ)..1, wu437_harmonicKernel n u = (harmonic n : ℝ) := by
  calc
    ∫ u in (0 : ℝ)..1, wu437_harmonicKernel n u
        = ∫ u in (0 : ℝ)..1, ∑ i ∈ Finset.range n, (1 - u) ^ i := by
            apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
            intro u hu
            have hu0 : u ≠ 0 := ne_of_gt hu.1
            have hneq : 1 - u ≠ (1 : ℝ) := by
              intro h
              apply hu0
              linarith
            simp [wu437_harmonicKernel, hu0]
            rw [geom_sum_eq hneq n]
            field_simp [hu0]
            ring
    _ = ∑ i ∈ Finset.range n, ∫ u in (0 : ℝ)..1, (1 - u) ^ i := by
          rw [intervalIntegral.integral_finsetSum]
          intro i hi
          exact ((continuous_const.sub continuous_id).pow i).intervalIntegrable 0 1
    _ = ∑ i ∈ Finset.range n, ((((i + 1 : ℕ) : ℝ)))⁻¹ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hsub :
              ∫ u in (0 : ℝ)..1, (1 - u) ^ i = ∫ u in (0 : ℝ)..1, u ^ i := by
            simpa using
              (intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ i)
                (a := (0 : ℝ)) (b := 1) (d := 1))
          rw [hsub]
          simp [div_eq_mul_inv]
    _ = (harmonic n : ℝ) := by
          simp [harmonic]

private theorem wu437_harmonic_sub_suzukiEin_eq_integral_gapKernel (n : ℕ) :
    (harmonic n : ℝ) - suzukiEin n = ∫ u in (0 : ℝ)..1, wu437_gapKernel n u := by
  have hh : IntervalIntegrable (wu437_harmonicKernel n) volume 0 1 :=
    (wu437_continuous_harmonicKernel n).intervalIntegrable 0 1
  have he : IntervalIntegrable (wu437_einNatKernel n) volume 0 1 :=
    (wu437_continuous_einNatKernel n).intervalIntegrable 0 1
  calc
    (harmonic n : ℝ) - suzukiEin n
        = (∫ u in (0 : ℝ)..1, wu437_harmonicKernel n u) -
            (∫ u in (0 : ℝ)..1, wu437_einNatKernel n u) := by
              rw [wu437_integral_harmonicKernel n, wu437_suzukiEin_nat_eq_integral_einNatKernel n]
    _ = ∫ u in (0 : ℝ)..1, wu437_gapKernel n u := by
          rw [← intervalIntegral.integral_sub hh he]
          rfl

private theorem wu437_harmonicKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    wu437_harmonicKernel n u = (1 - (1 - u) ^ n) / u := by
  simp [wu437_harmonicKernel, hu]

private theorem wu437_einNatKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    wu437_einNatKernel n u = (1 - Real.exp (-(n : ℝ) * u)) / u := by
  simp [wu437_einNatKernel, hu]

private theorem wu437_gapKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    wu437_gapKernel n u = (Real.exp (-(n : ℝ) * u) - (1 - u) ^ n) / u := by
  rw [wu437_gapKernel, wu437_harmonicKernel_eq_quotient hu, wu437_einNatKernel_eq_quotient hu]
  ring

private theorem wu437_gapKernel_nonneg {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ wu437_gapKernel n u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [wu437_gapKernel, wu437_harmonicKernel, wu437_einNatKernel]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hpow :=
    Real.one_sub_div_pow_le_exp_neg (n := n) (t := (n : ℝ) * u)
      (by nlinarith [hu.2])
  have hmain : (1 - u) ^ n ≤ Real.exp (-(n : ℝ) * u) := by
    convert hpow using 1
    field_simp [hn0]
    ring
  rw [wu437_gapKernel_eq_quotient hu0]
  exact div_nonneg (sub_nonneg.mpr hmain) hu.1

private theorem wu437_gapKernel_le_aux {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    wu437_gapKernel n u ≤ (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [wu437_gapKernel, wu437_harmonicKernel, wu437_einNatKernel, hn]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hy_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hxy : 1 - u ≤ Real.exp (-u) := by
    simpa using Real.one_sub_le_exp_neg u
  have hxy_nonneg : 0 ≤ Real.exp (-u) - (1 - u) := by linarith
  have hdiff_sq : Real.exp (-u) - (1 - u) ≤ u ^ 2 := by
    have h :=
      Real.abs_exp_sub_one_sub_id_le (x := -u) (by simpa [abs_of_nonneg hu.1] using hu.2)
    have hnonneg : 0 ≤ Real.exp (-u) - 1 - (-u) := by
      linarith [Real.one_sub_le_exp_neg u]
    rw [abs_of_nonneg hnonneg] at h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, pow_two] using h
  let x : ℝ := Real.exp (-u)
  let y : ℝ := 1 - u
  let S : ℝ := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hfactor : x ^ n - y ^ n = (x - y) * S := by
    dsimp [S]
    simpa [x, y, mul_comm] using (geom_sum₂_mul x y n).symm
  have hratio_nonneg : 0 ≤ (x - y) / u := by
    exact div_nonneg (by simpa [x, y] using hxy_nonneg) hu.1
  have hratio_le : (x - y) / u ≤ u := by
    rw [div_le_iff₀ hu_pos]
    simpa [x, y, pow_two] using hdiff_sq
  have hS_nonneg : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · exact pow_nonneg (by positivity : 0 ≤ x) _
    · exact pow_nonneg (by simpa [y] using hy_nonneg) _
  have hS_le : S ≤ (n : ℝ) * x ^ (n - 1) := by
    calc
      S ≤ ∑ i ∈ Finset.range n, x ^ i * x ^ (n - 1 - i) := by
            apply Finset.sum_le_sum
            intro i hi
            have hyxpow : y ^ (n - 1 - i) ≤ x ^ (n - 1 - i) := by
              exact pow_le_pow_left₀ (by simpa [y] using hy_nonneg)
                (by simpa [x, y] using hxy) _
            exact mul_le_mul_of_nonneg_left hyxpow (pow_nonneg (by positivity : 0 ≤ x) _)
      _ = (n : ℝ) * x ^ (n - 1) := by
            simpa [S, x, mul_comm, mul_left_comm, mul_assoc] using (geom_sum₂_self x n)
  have hxpow : x ^ n = Real.exp (-(n : ℝ) * u) := by
    simp [x, ← Real.exp_nat_mul, mul_comm]
  rw [wu437_gapKernel_eq_quotient hu0, ← hxpow]
  change (x ^ n - y ^ n) / u ≤
    (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
  have hquot :
      (x ^ n - y ^ n) / u = ((x - y) / u) * S := by
    rw [hfactor]
    field_simp [hu0]
  rw [hquot]
  calc
    ((x - y) / u) * S ≤ u * S := by
      exact mul_le_mul_of_nonneg_right hratio_le hS_nonneg
    _ ≤ u * ((n : ℝ) * x ^ (n - 1)) := by
      exact mul_le_mul_of_nonneg_left hS_le hu.1
    _ = (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
      simp [x, ← Real.exp_nat_mul, mul_comm, mul_assoc]

private theorem wu437_harmonic_sub_suzukiEin_nonneg (n : ℕ) :
    0 ≤ (harmonic n : ℝ) - suzukiEin n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin]
  rw [wu437_harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  exact wu437_gapKernel_nonneg hn hu

private theorem wu437_harmonic_sub_suzukiEin_le (n : ℕ) (hn : 2 ≤ n) :
    (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (n - 1 : ℝ) ^ 2 := by
  rw [wu437_harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  have hupperInt :
      IntervalIntegrable (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
        volume 0 1 := by
    have hcont : Continuous (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      have hlin : Continuous (fun u : ℝ => -((n - 1 : ℕ) : ℝ) * u) :=
        continuous_const.mul continuous_id
      exact (continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp hlin)
    exact hcont.intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := wu437_gapKernel n)
    (g := fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
    zero_le_one
    ((wu437_continuous_gapKernel n).intervalIntegrable 0 1)
    hupperInt
    (fun u hu => wu437_gapKernel_le_aux (Nat.one_le_of_lt hn) hu)
  refine hmono.trans ?_
  have hpos_nat : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hpos : 0 < (((n - 1 : ℕ) : ℝ)) := by exact_mod_cast hpos_nat
  have h_int :
      ∫ u in (0 : ℝ)..1, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        ≤ ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_measure (volume.restrict_mono_set Ioc_subset_Ioi_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        exact mul_nonneg (mul_nonneg hn_nonneg hu.le) (by positivity))
      (by
        have hbase : IntegrableOn
            (fun x : ℝ => x * Real.exp (-((((n - 1 : ℕ) : ℝ)) * x))) (Ioi 0) := by
          simpa [one_mul, Real.rpow_one, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            mul_assoc, mul_left_comm, mul_comm] using
            (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
              (b := (((n - 1 : ℕ) : ℝ))) (by norm_num) zero_lt_one hpos)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hbase.const_mul (n : ℝ))
  refine h_int.trans ?_
  have h_eq :
      ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        = (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    have hfun :
        (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) =
          fun u : ℝ => (n : ℝ) * (u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      funext u
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    norm_num
  rw [h_eq]
  have hgamma :
      ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2 :=
    by
      simpa using
        (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := (((n - 1 : ℕ) : ℝ)))
          (by positivity) hpos)
  have hgamma' :
      (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (n : ℝ) * ((1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2) := by
    exact congrArg (fun z : ℝ => (n : ℝ) * z) hgamma
  rw [hgamma']
  have hpow : (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) = 1 / (((n - 1 : ℕ) : ℝ)) ^ 2 := by
    have hne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hne]
  have hG : Real.Gamma 2 = 1 := by simp
  rw [hpow, hG]
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    ring
  have hfinal : (n : ℝ) * (1 / (((n - 1 : ℕ) : ℝ)) ^ 2 * 1) = (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    rw [hcast]
    ring
  simpa [Nat.cast_sub hn1] using hfinal.le

private theorem wu437_tendsto_harmonic_sub_suzukiEin : Tendsto
    (fun n : ℕ => (harmonic n : ℝ) - suzukiEin n) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact wu437_harmonic_sub_suzukiEin_nonneg n
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hle := wu437_harmonic_sub_suzukiEin_le n (by exact_mod_cast hn)
    have hnreal : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hle' : (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := by
      simpa [Nat.cast_sub hn.le] using hle
    have hbound : (n : ℝ) / (((n : ℝ) - 1) ^ 2) ≤ (4 : ℝ) / n := by
      have hgt1 : (1 : ℝ) < n := by exact_mod_cast hn
      have hpos1 : 0 < (n : ℝ) - 1 := by linarith
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnreal
      have hsub0 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hineq : (n : ℝ) ^ 2 ≤ 4 * (((n : ℝ) - 1) ^ 2) := by
        have hge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hfac : 0 ≤ ((n : ℝ) - 2) * (3 * (n : ℝ) - 2) := by
          apply mul_nonneg
          · linarith
          · linarith
        nlinarith
      calc
        (n : ℝ) / (((n : ℝ) - 1) ^ 2)
            = (n : ℝ) ^ 2 / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
                field_simp [hn0]
        _ ≤ (4 * (((n : ℝ) - 1) ^ 2)) / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
              gcongr
        _ = (4 : ℝ) / n := by
              field_simp [hn0, hsub0]
    calc
      (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := hle'
      _ ≤ (4 : ℝ) / n := hbound
  · simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ))

private theorem wu437_tendsto_suzukiEin_sub_log_nat :
    Tendsto (fun n : ℕ => suzukiEin n - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have hharm : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hgap : Tendsto (fun n : ℕ => -((harmonic n : ℝ) - suzukiEin n)) atTop (𝓝 0) :=
    by simpa using wu437_tendsto_harmonic_sub_suzukiEin.neg
  have hadd : Tendsto
      (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) + -((harmonic n : ℝ) - suzukiEin n))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using hharm.add hgap
  refine hadd.congr' ?_
  filter_upwards with n
  ring

private theorem wu437_tendsto_suzukiEin_sub_log :
    Tendsto (fun x : ℝ => suzukiEin x - Real.log x) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hinterior : interior (Ici (1 : ℝ)) = Ioi 1 := interior_Ici
  have hg_cont : ContinuousOn g (Ici 1) := by
    exact continuous_suzukiEin.continuousOn.sub
      (Real.continuousOn_log.mono fun x hx => (zero_lt_one.trans_le hx).ne')
  have hg_diff : DifferentiableOn ℝ g (interior (Ici (1 : ℝ))) := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    exact ((hasDerivAt_suzukiEin (x := x)).sub
      (Real.hasDerivAt_log hx0)).differentiableAt.differentiableWithinAt
  have hg_deriv_nonpos : ∀ x ∈ interior (Ici (1 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hxpos : 0 < x := zero_lt_one.trans hx
    have hderiv := (hasDerivAt_suzukiEin (x := x)).sub (Real.hasDerivAt_log hx0)
    have hvalue : suzukiEinKernel x - x⁻¹ = -(Real.exp (-x) / x) := by
      rw [suzukiEinKernel_of_ne hx0]
      field_simp [hx0]
      ring
    have hderiv' : HasDerivAt g (suzukiEinKernel x - x⁻¹) x := by
      simpa [g] using hderiv
    have hderiv_eq : deriv g x = suzukiEinKernel x - x⁻¹ := hderiv'.deriv
    rw [hderiv_eq, hvalue]
    exact neg_nonpos.mpr (div_nonneg (by positivity) hxpos.le)
  have hg_anti : AntitoneOn g (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (1 : ℝ)) hg_cont hg_diff hg_deriv_nonpos
  have hupper : Tendsto (fun x : ℝ => g (⌊x⌋₊ : ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine (wu437_tendsto_suzukiEin_sub_log_nat.comp tendsto_nat_floor_atTop).congr' ?_
    filter_upwards with x
    simp [g]
  have hlower : Tendsto (fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hshift : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
    refine (wu437_tendsto_suzukiEin_sub_log_nat.comp hshift).congr' ?_
    filter_upwards with x
    simp [g, Nat.cast_add]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun x : ℝ => g x)
    (g := fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1))
    (h := fun x : ℝ => g (⌊x⌋₊ : ℝ))
    hlower hupper ?_ ?_
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hceil_mem : ((⌊x⌋₊ : ℝ) + 1) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1
      have hfloor_nonneg : 0 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.zero_le ⌊x⌋₊)
      linarith
    have hx_le : x ≤ (⌊x⌋₊ : ℝ) + 1 := by
      exact (Nat.lt_floor_add_one x).le
    exact hg_anti hx_mem hceil_mem hx_le
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hfloor_mem : (⌊x⌋₊ : ℝ) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
      exact_mod_cast (Nat.one_le_floor_iff x).2 hx1.le
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (show 0 ≤ x by linarith)
    exact hg_anti hfloor_mem hx_mem hfloor_le

theorem suzukiEinEulerTailAsymptotic_proof : SuzukiEinEulerTailAsymptotic := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hg : Tendsto g atTop (𝓝 Real.eulerMascheroniConstant) := wu437_tendsto_suzukiEin_sub_log
  have hexp : Tendsto (fun x : ℝ => Real.exp (-g x)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hg.neg
  refine hexp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  simp [g, sub_eq_add_neg, add_comm]
  calc
    Real.exp (Real.log x + -suzukiEin x)
        = Real.exp (Real.log x) * Real.exp (-suzukiEin x) := by rw [Real.exp_add]
    _ = x * Real.exp (-suzukiEin x) := by simp [Real.exp_log hx]

theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) :=
  suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    suzukiEinEulerTailAsymptotic_proof

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiStandardUpperAdjointScaledTail

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory Set

noncomputable section

def SuzukiStandardUpperAdjointScaledTail : Prop :=
  Tendsto (fun s : ℝ => s * suzukiStandardUpperAdjoint s) atTop (nhds 1)

theorem suzukiStandardUpperAdjoint_scaledTail :
    SuzukiStandardUpperAdjointScaledTail := by
  change Tendsto (fun s : ℝ => s * suzukiStandardUpperAdjoint s) atTop (nhds 1)
  let F : ℝ → ℝ → ℝ := fun s u => Real.exp (-u - suzukiEin (u / s))
  let bound : ℝ → ℝ := fun u => Real.exp (-u)
  have hbound : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    change IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0)
    exact integrableOn_exp_neg_Ioi 0
  have hmeas : ∀ᶠ s : ℝ in atTop,
      AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards with s
    apply AEStronglyMeasurable.restrict
    dsimp only [F]
    exact (Real.continuous_exp.comp
      (continuous_neg.sub (continuous_suzukiEin.comp
        (continuous_id.div_const s)))).aestronglyMeasurable
  have hdom : ∀ᶠ s : ℝ in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F s u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin : 0 ≤ suzukiEin (u / s) :=
      suzukiEin_nonneg (div_nonneg (le_of_lt hu) hs.le)
    linarith
  have hpoint : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun s : ℝ => F s u) atTop (nhds (bound u)) := by
    filter_upwards with u
    have hdiv : Tendsto (fun s : ℝ => u / s) atTop (nhds 0) :=
      tendsto_id.const_div_atTop u
    have hEin : Tendsto (fun s : ℝ => suzukiEin (u / s)) atTop
        (nhds (suzukiEin 0)) :=
      continuous_suzukiEin.continuousAt.tendsto.comp hdiv
    have hneg_u : Tendsto (fun _ : ℝ => -u) atTop (nhds (-u)) :=
      tendsto_const_nhds
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hneg_u.sub hEin)
    change Tendsto (fun s : ℝ => Real.exp (-u - suzukiEin (u / s))) atTop
      (nhds (Real.exp (-u - suzukiEin 0))) at hexp
    simpa only [F, bound, suzukiEin, intervalIntegral.integral_same, sub_zero] using hexp
  have hint : Tendsto (fun s : ℝ => ∫ u : ℝ in Ioi 0, F s u)
      atTop (nhds (∫ u : ℝ in Ioi 0, bound u)) :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound hpoint
  have hchange : ∀ᶠ s : ℝ in atTop,
      s * suzukiStandardUpperAdjoint s = ∫ u : ℝ in Ioi 0, F s u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hcomp := integral_comp_mul_left_Ioi (F s) 0 hs
    have hfun : (fun x : ℝ => F s (s * x)) =
        (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) := by
      funext x
      dsimp only [F]
      congr 2
      · ring
      · rw [mul_div_cancel_left₀ x hs.ne']
    rw [hfun] at hcomp
    rw [suzukiStandardUpperAdjoint, hcomp]
    simp only [mul_zero, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have htail := hint.congr' (Filter.EventuallyEq.symm hchange)
  simpa only [bound, integral_exp_neg_Ioi_zero] using htail

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiStandardUpperAdjointDDE

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory Set

noncomputable section

private theorem wu436_integrableOn_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(s * x))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num))
  have hscaled : IntegrableOn (fun x : ℝ => Real.exp (-(s * x)) * (s * x)) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u) 0 hs).mpr (by simpa using hgamma)
  have h := hscaled.const_mul s⁻¹
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  field_simp [hs.ne']

theorem integrableOn_standardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  apply MeasureTheory.Integrable.mono (wu436_integrableOn_mul_exp_neg hs)
  · apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change |x * Real.exp (-s * x - suzukiEin x)| ≤ |x * Real.exp (-(s * x))|
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    exact (by
      have hEin := suzukiEin_nonneg (le_of_lt hx)
      linarith)

theorem hasDerivAt_suzukiStandardUpperAdjoint_integral {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s := by
  let F : ℝ → ℝ → ℝ := fun u x => Real.exp (-u * x - suzukiEin x)
  let F' : ℝ → ℝ → ℝ := fun u x => -x * Real.exp (-u * x - suzukiEin x)
  let bound : ℝ → ℝ := fun x => x * Real.exp (-(s / 2) * x)
  have hs2 : 0 < s / 2 := by positivity
  have hbound : IntegrableOn bound (Ioi 0) := by
    dsimp only [bound]
    convert wu436_integrableOn_mul_exp_neg hs2 using 1
    ext x
    congr 2
    ring
  have hnhds : Ici (s / 2) ∈ 𝓝 s := by
    exact mem_of_superset (Ioi_mem_nhds (by linarith : s / 2 < s)) Ioi_subset_Ici_self
  have hmeas : ∀ᶠ u in 𝓝 s,
      AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    filter_upwards with u
    dsimp only [F]
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => Real.exp (-u * x - suzukiEin x)) :=
      Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    exact hc.aestronglyMeasurable
  have hint : Integrable (F s) (volume.restrict (Ioi 0)) := by
    exact integrableOn_standardUpperAdjoint_integrand hs
  have hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) := by
    dsimp only [F']
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => -x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_neg.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  have hderiv : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x
    intro u hu
    dsimp only [F, F']
    have hd := (((hasDerivAt_id u).mul_const x).neg.sub_const (suzukiEin x)).exp
    have hd' : HasDerivAt (fun v : ℝ => Real.exp (-v * x - suzukiEin x))
        (Real.exp (-u * x - suzukiEin x) * (-x)) u := by
      simpa only [Pi.neg_apply, id_eq, one_mul, neg_mul] using hd
    exact hd'.congr_deriv (by ring)
  have hmajor : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro u hu
    change |-x * Real.exp (-u * x - suzukiEin x)| ≤
      x * Real.exp (-(s / 2) * x)
    rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    calc
      -u * x - suzukiEin x ≤ -u * x := by linarith
      _ ≤ -(s / 2) * x := mul_le_mul_of_nonneg_right (neg_le_neg hu) hx.le
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := F) (F' := F') (bound := bound) hnhds hmeas hint hF'meas hmajor hbound hderiv).2
  change HasDerivAt (fun u : ℝ =>
    ∫ x : ℝ in Ioi 0, Real.exp (-u * x - suzukiEin x))
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s
  simpa only [F, F'] using h

theorem hasDerivAt_suzukiStandardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-(∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x))) s := by
  convert hasDerivAt_suzukiStandardUpperAdjoint_integral hs using 1
  rw [← MeasureTheory.integral_neg]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring

theorem hasDerivAt_mul_standardUpperAdjoint_integrand (s x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-s * y - suzukiEin y))
      (Real.exp (-(s + 1) * x - suzukiEin x) -
        s * (x * Real.exp (-s * x - suzukiEin x))) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-s * y - suzukiEin y))
      (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) x := by
    simpa using ((((hasDerivAt_const x s).mul (hasDerivAt_id x)).neg.sub hEin).exp)
  have hprod := (hasDerivAt_id x).mul hexp
  apply hprod.congr_deriv
  change 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) = _
  rw [show 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) =
      -s * (x * Real.exp (-s * x - suzukiEin x)) +
        Real.exp (-s * x - suzukiEin x) * (1 - x * suzukiEinKernel x) by ring,
    mul_suzukiEinKernel_all]
  rw [show Real.exp (-s * x - suzukiEin x) * (1 - (1 - Real.exp (-x))) =
      Real.exp (-s * x - suzukiEin x) * Real.exp (-x) by ring,
    ← Real.exp_add]
  have hexponents : -s * x - suzukiEin x + -x = -(s + 1) * x - suzukiEin x := by ring
  rw [hexponents]
  ring

theorem standardUpperAdjoint_moment_identity {s : ℝ} (hs : 0 < s) :
    s * (∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x)) =
      suzukiStandardUpperAdjoint (s + 1) := by
  let m : ℝ → ℝ := fun x => x * Real.exp (-s * x - suzukiEin x)
  let q : ℝ → ℝ := fun x => Real.exp (-(s + 1) * x - suzukiEin x)
  have hmint : IntegrableOn m (Ioi 0) := by
    simpa only [m] using integrableOn_standardUpperAdjoint_moment hs
  have hqint : IntegrableOn q (Ioi 0) := by
    have hs1 : 0 < s + 1 := by linarith
    simpa only [q] using integrableOn_standardUpperAdjoint_integrand hs1
  have hfinite (R : ℝ) (hR : 0 ≤ R) :
      s * (∫ x in Ioc (0 : ℝ) R, m x) =
        (∫ x in Ioc (0 : ℝ) R, q x) -
          R * Real.exp (-s * R - suzukiEin R) := by
    have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ =>
        y * Real.exp (-s * y - suzukiEin y)) (q x - s * m x) x := by
      simpa only [q, m] using hasDerivAt_mul_standardUpperAdjoint_integrand s x
    have hcontq : Continuous q := by
      dsimp only [q]
      exact Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    have hcontm : Continuous m := by
      dsimp only [m]
      exact continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    have hftc : (∫ x in (0 : ℝ)..R, (q x - s * m x)) =
        R * Real.exp (-s * R - suzukiEin R) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)]
      · simp [suzukiEin]
      · exact (hcontq.sub (continuous_const.mul hcontm)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_sub (hcontq.intervalIntegrable 0 R)
        ((hcontm.const_mul s).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul] at hftc
    rw [← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le hR]
    linarith
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro a b hab x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hab)⟩
  have hm_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), m x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), m x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := m) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hmint)
    simpa only [hunion] using h
  have hq_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), q x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), q x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := q) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hqint)
    simpa only [hunion] using h
  have hexp_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(s * (n : ℝ))))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
    have h' := h.const_mul s⁻¹
    convert h' using 1
    · funext n
      simp only [Function.comp_apply, pow_one]
      field_simp [hs.ne']
    · simp
  have hboundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-s * (n : ℝ) - suzukiEin (n : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      positivity
    · intro n
      have hEin : 0 ≤ suzukiEin (n : ℝ) := suzukiEin_nonneg (Nat.cast_nonneg n)
      have hle : -s * (n : ℝ) - suzukiEin (n : ℝ) ≤ -(s * (n : ℝ)) := by
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Nat.cast_nonneg n)
    · simpa only [neg_mul] using hexp_lim
  have hl := hm_lim.const_mul s
  have hr := hq_lim.sub hboundary
  change s * (∫ x in Ioi (0 : ℝ), m x) = ∫ x in Ioi (0 : ℝ), q x
  apply tendsto_nhds_unique hl
  have hr' := hr.congr' (by
    filter_upwards with n
    exact (hfinite n (Nat.cast_nonneg n)).symm)
  simpa only [sub_zero] using hr'

theorem suzukiStandardUpperAdjoint_hasDerivAt_dde {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s := by
  have h := hasDerivAt_suzukiStandardUpperAdjoint_moment hs
  apply h.congr_deriv
  have hm := standardUpperAdjoint_moment_identity hs
  rw [neg_div]
  congr 1
  exact (eq_div_iff hs.ne').2 (by simpa [mul_comm] using hm)

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge

namespace MathlibNt.SieveTheory

open LinearSieve

namespace SwitchingPrinciple

theorem suzukiSupportedBelow_eq_primeFactors_of_all_lt
    (S : BoundingSieve) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    suzukiSupportedBelow S z = S.prodPrimes.primeFactors := by
  apply Finset.filter_eq_self.mpr
  intro p hp
  exact hz p hp

theorem suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt
    (S : BoundingSieve) {z : ℝ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) :
    suzukiVProduct S z =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
  unfold suzukiVProduct AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
  rw [Finset.filter_eq_self.mpr hz]

theorem mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt
    (S : BoundingSieve) (D : ℕ) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  rw [suzukiSupportedBelow_eq_primeFactors_of_all_lt S hz]
  exact mainSum_lowerRosserWeight_eq_setDensitySum S D

theorem suzukiDensityProduct_lowerRosserWeight_exact_bridge
    (S : BoundingSieve) (D z : ℕ)
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z)
    (hD : ∀ p ∈ S.prodPrimes.primeFactors, p < D) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
        lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) ∧
      suzukiVProduct S (z : ℝ) =
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ∧
      IsLowerRosserCertificate S.prodPrimes D := by
  refine ⟨mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hz, ?_, ?_⟩
  · apply suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt
    intro p hp
    exact_mod_cast hz p hp
  · exact lowerRosserWeight_certificate S.prodPrimes_squarefree
      S.prodPrimes_ne_zero hD

end SwitchingPrinciple

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayMainLocal

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayMain_span (R S : ℝ) (K : WExtractedKey) (j cap : Fin 5 → ℕ) :
    ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j 1 := by
  have hu : wKSectionGridUpper R S K j cap ≤ 2 ^ (j 1 + 1) - 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hp : 0 < (2 : ℕ) ^ (j 1 + 1) := by positivity
  have hh : wKSectionGridUpper R S K j cap + 1 ≤ 2 ^ (j 1 + 1) := by omega
  have hh' : ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (j 1 + 1) := by exact_mod_cast hh
  simpa only [pow_succ, mul_comm] using hh'

theorem directPayMain_modulus (j : Fin 5 → ℕ) :
    ((2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) *
      2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) : ℝ) ≤
      16 * (2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 3 * ((2 : ℝ) ^ j 4) ^ 2 := by
  have hh : (2 ^ (j 3 + 1) - 1 : ℕ) ≤ 2 ^ (j 3 + 1) := Nat.sub_le _ _
  have h := Nat.mul_le_mul_right (2 ^ (j 4 + 1))
    (Nat.mul_le_mul_right (2 ^ (j 4 + 1))
      (Nat.mul_le_mul_left (2 ^ (j 2 + 1)) hh))
  have hr : ((2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) *
      2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (j 2 + 1) * (2 : ℝ) ^ (j 3 + 1) *
      (2 : ℝ) ^ (j 4 + 1) * (2 : ℝ) ^ (j 4 + 1) := by exact_mod_cast h
  convert hr using 1
  simp only [pow_succ]
  ring

theorem directPayMain_mean_identity {N m s H A B L : ℝ}
    (hN : 0 ≤ N) (_hm : 0 ≤ m) (_hs : 0 ≤ s) (_hH : 0 ≤ H)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hL : 0 ≤ L) :
    Real.sqrt (N * m^2 * s^2 * H^2 * (A * L)) *
      Real.sqrt ((N * m^2 * H^2) * (B * s^2 * L)) =
      N * m^2 * s^2 * H^2 * Real.sqrt (A * B) * L := by
  rw [← Real.sqrt_mul (by positivity)]
  have he : N * m^2 * s^2 * H^2 * (A * L) *
      (N * m^2 * H^2 * (B * s^2 * L)) =
      (N * m^2 * s^2 * H^2 * L)^2 * (A * B) := by ring
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

theorem directPayMain_mean_eq (δ Cτ Cjoint : ℝ) (a : ℤ) (K : WExtractedKey)
    (F : ℕ) (j : Fin 5 → ℕ) (hCτ : 0 ≤ Cτ) (hCjoint : 0 ≤ Cjoint) :
    wGramMainJointMean δ Cτ Cjoint a K F j =
      (2 ^ (j 3 + 1) - 1 : ℕ) *
      ((2 : ℝ) ^ (j 2 + 1) * (F / K.1.1 : ℕ)^2 *
        ((2 : ℝ) ^ (j 4 + 1))^2 * ((2 : ℝ)^j 0)^2 *
        Real.sqrt (Cτ * Cjoint) *
        (mainRestrictedMax a K.1.2.1 (2^(j 2+1)) (F/K.1.1)
          (2^(j 0+1)) (2^(j 4+1)) : ℝ)^δ *
        Real.sqrt (1 + Real.log ((2 : ℝ)^(j 4+1)))) := by
  have hs : 1 ≤ (2 : ℝ) ^ (j 4 + 1) := one_le_pow₀ (by norm_num)
  have hl : 0 ≤ 1 + Real.log ((2 : ℝ) ^ (j 4 + 1)) := by
    exact add_nonneg (by norm_num) (Real.log_nonneg hs)
  unfold wGramMainJointMean
  dsimp only
  push_cast
  rw [show Cjoint * ((2 : ℝ) ^ (j 4 + 1))^2 *
      (1 + Real.log ((2 : ℝ) ^ (j 4 + 1))) =
      (Cjoint * (1 + Real.log ((2 : ℝ) ^ (j 4 + 1)))) *
        ((2 : ℝ) ^ (j 4 + 1))^2 by ring]
  rw [directPayMain_mean_identity (by positivity) (by positivity) (by positivity)
    (by positivity) hCτ (mul_nonneg hCjoint hl) (by positivity)]
  rw [show Cτ * (Cjoint * (1 + Real.log ((2 : ℝ) ^ (j 4 + 1)))) =
    (Cτ * Cjoint) * (1 + Real.log ((2 : ℝ) ^ (j 4 + 1))) by ring,
    Real.sqrt_mul (mul_nonneg hCτ hCjoint)]
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectPayZeroGeometry

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directPayZero_n_le
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ T : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber H N Q a P R S ξ b K) j positive)
    (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2 * T) :
    (2 : ℝ) ^ j 2 ≤ 2 * T :=
  (wAnalyticDyadicBlock_bounds hN hQ ht 2).1.trans
    (direct_outer_n_le hN hQ (mem_filter.mp ht).1 hNT).2

theorem directPayZero_scalar
    {D k r s H n f T x Z R S : ℝ}
    (hD : 1 ≤ D) (hk : 0 < k) (hr : 0 < r) (hs : 0 < s)
    (hH : 0 ≤ H) (_hn : 0 ≤ n) (hf : 0 ≤ f)
    (hT : 0 < T) (hx : 0 < x) (hZ : 0 ≤ Z)
    (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hfreq : H ≤ 32 * (D * k * r * s) * Z * T / x)
    (hnT : n ≤ 2 * T) (hfT : f ≤ 2 * T)
    (hkRS : k ≤ R * S) (hrR : r ≤ R) :
    ((D * k * r * s)⁻¹) ^ 2 * (8 * k * r * T) *
      (k * (r * n * H * f * s)) / (T ^ 2) ^ 2 ≤
      1024 * Z * (R ^ 2 * S / x) := by
  have hD0 : 0 < D := by linarith
  have hbase : ((D * k * r * s)⁻¹) ^ 2 * (8 * k * r * T) *
      (k * (r * n * H * f * s)) / (T ^ 2) ^ 2 ≤
      ((D * k * r * s)⁻¹) ^ 2 * (8 * k * r * T) *
      (k * (r * (2*T) * (32 * (D*k*r*s)*Z*T/x) * (2*T) * s)) /
        (T ^ 2) ^ 2 := by
    gcongr
  have heq : ((D * k * r * s)⁻¹) ^ 2 * (8 * k * r * T) *
      (k * (r * (2*T) * (32 * (D*k*r*s)*Z*T/x) * (2*T) * s)) /
        (T ^ 2) ^ 2 = 1024 * Z * (k * r / (D * x)) := by
    field_simp
    ring
  rw [heq] at hbase
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_div_iff₀ (by positivity) hx).2
  have hkr : k * r ≤ R ^ 2 * S := by
    calc
      k * r ≤ (R*S)*R := mul_le_mul hkRS hrR hr.le (mul_nonneg hR hS)
      _ = _ := by ring
  have hd : R ^ 2 * S ≤ (R ^ 2 * S) * D := le_mul_of_one_le_right (by positivity) hD
  nlinarith [mul_le_mul_of_nonneg_right (hkr.trans hd) hx.le]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
