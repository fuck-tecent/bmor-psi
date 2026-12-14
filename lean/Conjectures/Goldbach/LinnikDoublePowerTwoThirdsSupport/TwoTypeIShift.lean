import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoDetectDefs

/- TwoDetectI -/
section

/-! Detecting the mean size of stepped geometric sums.
The orthogonality calculation uses the phase convention and integral argument of
Conjectures.Goldbach.ContinuousParseval. The dyadic comparison uses
LinnikK3GrhOutsideL2Mass.DyadicWindow, applied to the square root of the detector. -/

namespace Lin2
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

private lemma int_phase (h : ℤ) : (∫ x in (0:ℝ)..1, phase ((h:ℝ)*x)) =
    if h = 0 then 1 else 0 := by
  by_cases h0 : h = 0
  · simp [h0, phase]
  have hc : (h:ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast h0)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  have he (x : ℝ) : phase ((h:ℝ)*x) =
      Complex.exp ((h:ℂ) * (2 * Real.pi * Complex.I) * (x:ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [Complex.exp_int_mul_two_pi_mul_I, h0]

private lemma step_expand (h : ℤ) (d H : ℕ) (x : ℝ) :
    phase ((h:ℝ)*x) * ((‖B H ((d:ℝ)*x)‖^2 : ℝ):ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H,
        phase (((h + (d:ℤ) * ((j:ℤ)-i) : ℤ):ℝ)*x) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, B_eq_sum, map_sum, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← phase_neg, ← phase_add, ← phase_add]
  congr 1
  push_cast
  ring

private lemma step_orth (h : ℤ) (d H : ℕ) :
    (∫ x in (0:ℝ)..1, phase ((h:ℝ)*x) * ((‖B H ((d:ℝ)*x)‖^2 : ℝ):ℂ)) =
      ∑ i ∈ range H, ∑ j ∈ range H,
        if h + (d:ℤ) * ((j:ℤ)-i) = 0 then (1:ℂ) else 0 := by
  simp_rw [step_expand]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun j _ => int_phase _
    · intro j _
      exact Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _
  · intro i _
    exact Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _

private lemma single_step (h : ℤ) {d : ℕ} (hd : 0 < d) (H i : ℕ) :
    ‖∑ j ∈ range H, if h + (d:ℤ) * ((j:ℤ)-i) = 0 then (1:ℂ) else 0‖ ≤
      if d ∣ h.natAbs then (1:ℝ) else 0 := by
  by_cases he : ∃ j ∈ range H, h + (d:ℤ) * ((j:ℤ)-i) = 0
  · obtain ⟨j, hj, h0⟩ := he
    have hdiv : d ∣ h.natAbs := by
      have h' : (d:ℤ) ∣ h := ⟨(i:ℤ)-j, by linarith⟩
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h'
    rw [ite_eq_left hdiv, sum_eq_single_of_mem j hj, ite_eq_left h0, norm_one]
    intro k _ hne
    refine ite_eq_right ?_
    intro hk
    have hmul : (d:ℤ) * ((k:ℤ)-i) = (d:ℤ) * ((j:ℤ)-i) := by linarith
    have e := mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0) hmul
    omega
  · rw [sum_eq_zero (fun j hj => ite_eq_right (fun h0 => he ⟨j, hj, h0⟩)), norm_zero]
    split <;> norm_num

private lemma step_coeff (h : ℤ) {d : ℕ} (hd : 0 < d) (H : ℕ) :
    ‖∫ x in (0:ℝ)..1, phase ((h:ℝ)*x) * ((‖B H ((d:ℝ)*x)‖^2 : ℝ):ℂ)‖ ≤
      if d ∣ h.natAbs then (H:ℝ) else 0 := by
  rw [step_orth]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => single_step h hd H i).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  split <;> simp

namespace Detector
variable {N : ℕ} {A : Set ℝ} (P : Detector N A)

private def per_step (d : ℕ) : ℝ :=
  ∑ h ∈ P.freq, if d ∣ h.natAbs then ‖P.coeff h‖ else 0

private lemma per_step_nonneg (d : ℕ) : 0 ≤ P.per_step d := by
  exact sum_nonneg fun h _ => by split <;> simp

private lemma continuous_val : Continuous P.val := by
  have he : P.val = fun x => (∑ h ∈ P.freq, P.coeff h * phase ((h:ℝ)*x)).re := by
    funext x
    rw [← P.expansion, Complex.ofReal_re]
  rw [he]
  unfold phase
  fun_prop

private lemma step_integral {d : ℕ} (hd : 0 < d) (H : ℕ) :
    (∫ x in (0:ℝ)..1, P.val x * ‖B H ((d:ℝ)*x)‖^2) ≤ P.per_step d * (H:ℝ) := by
  have he (x : ℝ) : ((P.val x * ‖B H ((d:ℝ)*x)‖^2 : ℝ):ℂ) =
      ∑ h ∈ P.freq, P.coeff h * (phase ((h:ℝ)*x) * ((‖B H ((d:ℝ)*x)‖^2 : ℝ):ℂ)) := by
    rw [Complex.ofReal_mul, P.expansion, sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← intervalIntegral.integral_ofReal]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · refine (norm_sum_le _ _).trans ?_
    rw [per_step, sum_mul]
    refine sum_le_sum fun h _ => ?_
    rw [intervalIntegral.integral_const_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (step_coeff h hd H) (norm_nonneg _)).trans ?_
    split <;> simp
  · intro h _
    have hc : Continuous (fun x : ℝ => B H ((d:ℝ)*x)) := (continuous_B _).comp (by fun_prop)
    exact Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _

private lemma step_variance {d : ℕ} (hd : 0 < d) (H : ℕ) :
    (∫ x in (0:ℝ)..1, ‖(Real.sqrt (P.val x) : ℂ) * B H (-(d:ℝ)*x)‖^2) ≤
      P.per_step d * (H:ℝ) := by
  refine Eq.trans_le (intervalIntegral.integral_congr fun x _ => ?_) (P.step_integral hd H)
  rw [norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (P.nonneg x), neg_mul, norm_B_neg]

private lemma step_B (ha : A ⊆ line) (ham : MeasurableSet A)
    {d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (∫ x in A, ‖B (N/d) ((d:ℝ)*x)‖) ≤
      32 * ((Nat.log 2 N:ℝ) + 1) * P.per_step d := by
  let E : ℝ → ℂ := fun x => Real.sqrt (P.val x)
  have he : Continuous E := Complex.continuous_ofReal.comp P.continuous_val.sqrt
  have hi (x : ℝ) (hx : x ∈ A) : ‖(2:ℂ)‖ ≤ 2 * ‖E x‖ := by
    dsimp only [E]
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
    exact P.detects x hx
  have h := dyadic_transfer (N/d) (Nat.div_pos hdN hd) d (fun _ => 2) E continuous_const he A
    ham hi (P.per_step d) (fun H _ _ => P.step_variance hd H)
  unfold line at ha
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator ham,
    Set.inter_eq_right.mpr ha, integral_const_mul] at h
  norm_num at h
  have hl : (Nat.log 2 (N/d):ℝ) + 1 ≤ (Nat.log 2 N:ℝ) + 1 := add_le_add_left
      (Nat.cast_le.mpr (Nat.log_mono_right (Nat.div_le_self N d))) _
  have hu := h.trans (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) (P.per_step_nonneg d)))
  linarith only [hu]

private lemma frequency_cost (D : ℕ) (h : ℤ) :
    (∑ d ∈ Icc 1 D, if d ∣ h.natAbs then ‖P.coeff h‖ else 0) ≤
      (if h = 0 then (D:ℝ) * ‖P.coeff 0‖ else 0) +
        (h.natAbs.divisors.card:ℝ) * ‖P.coeff h‖ := by
  by_cases hh : h = 0
  · simp [hh, Nat.card_Icc, nsmul_eq_mul]
  rw [ite_eq_right hh, zero_add, ← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, Int.natAbs_ne_zero.mpr hh⟩))) (norm_nonneg _)

private lemma sum_steps (D Z : ℕ) (hZ : Z^2 ≤ D) (hz : 0 < Z) :
    (∑ d ∈ Icc 1 D, P.per_step d) ≤ (D:ℝ)/(Z:ℝ)^2 * P.cost Z := by
  unfold per_step
  rw [sum_comm]
  refine (sum_le_sum (fun h _ => P.frequency_cost D h)).trans ?_
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left P.zero_mem, cost, mul_add,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity : (Z:ℝ)^2 ≠ 0)]
  have h : (1:ℝ) ≤ (D:ℝ)/(Z:ℝ)^2 := by
    rw [one_le_div (by positivity)]
    exact_mod_cast hZ
  exact add_le_add_right (le_mul_of_one_le_left (sum_nonneg fun _ _ => by positivity) h) _

end Detector

theorem Detector.sum_B (N D Z : ℕ) (A : Set ℝ) (P : Detector N A)
    (ha : A ⊆ line) (ham : MeasurableSet A) (hD : D ≤ N) (hZ : Z^2 ≤ D) (hz : 0 < Z) :
    (∑ d ∈ Icc 1 D, ∫ x in A, ‖B (N/d) ((d:ℝ)*x)‖) ≤
      64*((Nat.log 2 N:ℝ)+1)*(D:ℝ)/(Z:ℝ)^2 * P.cost Z := by
  have hc : 0 ≤ P.cost Z := add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  calc
    _ ≤ ∑ d ∈ Icc 1 D, 32 * ((Nat.log 2 N:ℝ)+1) * P.per_step d := by
      refine sum_le_sum fun d hd => P.step_B ha ham (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hD)
    _ = 32 * ((Nat.log 2 N:ℝ)+1) * (∑ d ∈ Icc 1 D, P.per_step d) := by rw [mul_sum]
    _ ≤ 32 * ((Nat.log 2 N:ℝ)+1) * ((D:ℝ)/(Z:ℝ)^2 * P.cost Z) :=
      mul_le_mul_of_nonneg_left (P.sum_steps D Z hZ hz) (by positivity)
    _ ≤ 64 * ((Nat.log 2 N:ℝ)+1) * ((D:ℝ)/(Z:ℝ)^2 * P.cost Z) := by
      gcongr
      norm_num
    _ = _ := by ring

end
end Lin2

end

/- TwoTypeIShift -/
section

/-! Translation of the Type I test.  We translate the polynomial and
its superlevel set together, so the original measurable set need
not be periodic.  The periodic integral step follows the argument of
Lin2.minor_shift in TwoMaskLemmas. -/

namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

namespace Detector
variable {N : ℕ} {A : Set ℝ} (P : Detector N A)

private lemma phase_integer (j : ℤ) : phase j = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

private lemma val_periodic : Function.Periodic P.val 1 := by
  intro x
  apply Complex.ofReal_injective
  rw [P.expansion, P.expansion]
  simp only [mul_add, mul_one, phase_add, phase_integer]

private lemma val_continuous : Continuous P.val := by
  have he : P.val = fun x => (∑ h ∈ P.freq, P.coeff h * phase ((h:ℝ)*x)).re := by
    funext x
    rw [← P.expansion, Complex.ofReal_re]
  rw [he]
  unfold phase
  fun_prop

private def moved (u : ℝ) : Detector N (line ∩ {x : ℝ | 1 ≤ P.val (x-u)}) where
  val x := P.val (x-u)
  freq := P.freq
  coeff h := P.coeff h * phase (-(h:ℝ)*u)
  zero_mem := P.zero_mem
  small := P.small
  nonneg _ := P.nonneg _
  detects _ h := h.2
  expansion x := by
    rw [P.expansion]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← phase_add]
    congr 2
    ring

private lemma moved_cost (u : ℝ) (Z : ℕ) : (P.moved u).cost Z = P.cost Z := by
  simp only [cost, moved, norm_mul, norm_phase, mul_one]

private lemma move_B (ha : A ⊆ line) (ham : MeasurableSet A) (u : ℝ) (k d : ℕ) :
    (∫ x in A, ‖B k ((d:ℝ)*(x+u))‖) ≤
      ∫ x in line ∩ {x : ℝ | 1 ≤ P.val (x-u)}, ‖B k ((d:ℝ)*x)‖ := by
  classical
  let E := {x : ℝ | 1 ≤ P.val (x-u)}
  let G := fun x : ℝ => ‖B k ((d:ℝ)*x)‖
  have hc : Continuous G := ((continuous_B k).comp (continuous_const.mul continuous_id')).norm
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (P.val_continuous.comp
      (continuous_id'.sub continuous_const)).measurable
  have hper : Function.Periodic (E.indicator G) 1 := by
    intro x
    have hmem : x+1 ∈ E ↔ x ∈ E := by
      change 1 ≤ P.val (x+1-u) ↔ 1 ≤ P.val (x-u)
      rw [show x+1-u = x-u+1 by ring, P.val_periodic (x-u)]
    have hg : G (x+1) = G x := by
      have hd : phase (d:ℝ) = 1 := by simpa using phase_integer (d:ℤ)
      simp only [G, B, mul_add, mul_one, phase_add, hd]
    exact if_congr hmem hg rfl
  have hi : IntegrableOn (fun x => E.indicator G (x+u)) line := by
    have hi' : (fun x => E.indicator G (x+u)) =
        ((fun x : ℝ => x+u) ⁻¹' E).indicator (fun x => G (x+u)) := by
      rfl
    rw [hi']
    exact ((hc.comp (continuous_id'.add continuous_const)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).indicator (hE.preimage (by fun_prop))
  calc
    _ = ∫ x in A, E.indicator G (x+u) := by
      refine setIntegral_congr_fun ham fun x hx => ?_
      exact (Set.indicator_of_mem (show x+u ∈ E from
        by simpa only [E, Set.mem_ofPred_eq, add_sub_cancel_right] using P.detects x hx) G).symm
    _ ≤ ∫ x in line, E.indicator G (x+u) := by
      refine setIntegral_mono_set hi (ae_of_all _ fun x => ?_) (ae_of_all _ ha)
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    _ = _ := by
      change _ = ∫ x in Set.Ioc (0:ℝ) 1 ∩ E, G x
      unfold line
      rw [← setIntegral_indicator hE, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_right]
      simpa only [zero_add, add_comm 1 u] using hper.intervalIntegral_add_eq u 0

theorem sum_B_shift (D Z : ℕ) (ha : A ⊆ line) (ham : MeasurableSet A)
    (hD : D ≤ N) (hZ : Z^2 ≤ D) (hz : 0 < Z) (u : ℝ) :
    (∑ d ∈ Icc 1 D, ∫ x in A, ‖B (N/d) ((d:ℝ)*(x+u))‖) ≤
      64*((Nat.log 2 N:ℝ)+1)*(D:ℝ)/(Z:ℝ)^2 * P.cost Z := by
  have hme : MeasurableSet {x : ℝ | 1 ≤ P.val (x-u)} :=
    measurableSet_le measurable_const
      (P.val_continuous.comp (continuous_id'.sub continuous_const)).measurable
  rw [← P.moved_cost u]
  exact (sum_le_sum (fun d _ => P.move_B ha ham u (N/d) d)).trans
    ((P.moved u).sum_B N D Z _ Set.inter_subset_left (measurableSet_Ioc.inter hme) hD hZ hz)

end Detector

end
end Lin2

end
