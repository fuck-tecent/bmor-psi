import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLimit
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumWindow

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

/-- Any fixed relative position in each subinterval of the uniform partition
gives the same limit. In particular, both endpoints are allowed. -/
theorem spec_riemann_shift (f : ℝ → ℂ) (hf : Continuous f) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, f (((i : ℝ) + s) / N)) / (N : ℂ))
      atTop (𝓝 (∫ t : ℝ in (0 : ℝ)..1, f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1/δ)] with N hN hlarge
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmesh : 1/(N : ℝ) < δ := by
    rw [div_lt_iff₀ hn, mul_comm]
    exact (div_lt_iff₀ hδ).mp hlarge
  let a (i : ℕ) : ℝ := (i : ℝ)/N
  let p (i : ℕ) : ℝ := ((i : ℝ) + s)/N
  have he (i : ℕ) : a (i+1) - a i = 1/(N : ℝ) := by
    unfold a
    push_cast
    ring
  have hcell (i : ℕ) (hi : i ∈ range N) :
      ‖f (p i) / (N : ℂ) - ∫ t in a i..a (i+1), f t‖ ≤ ε/2 * (1/(N : ℝ)) := by
    have ha : 0 ≤ a i := by unfold a; positivity
    have hb : a (i+1) ≤ 1 := by
      rw [show a (i+1) = ((i+1 : ℕ):ℝ)/N from rfl, div_le_iff₀ hn, one_mul]
      exact Nat.cast_le.mpr (mem_range.mp hi)
    have hp : a i ≤ p i :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hs.1) hn.le
    have hp' : p i ≤ a (i+1) := by
      unfold p a
      rw [Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_right (by linarith [hs.2]) hn.le
    have hi' : f (p i) / (N : ℂ) = ∫ _ in a i..a (i+1), f (p i) := by
      rw [intervalIntegral.integral_const, he, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast]
      ring
    rw [hi', ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_) ?_
    · intro t ht
      rw [Set.uIoc_of_le (hp.trans hp')] at ht
      have hpt : dist (p i) t < δ := by
        rw [Real.dist_eq]
        refine lt_of_le_of_lt ?_ hmesh
        rw [← he i, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      rw [← dist_eq_norm]
      exact (hsmall _ ⟨ha.trans hp, hp'.trans hb⟩ _
        ⟨ha.trans ht.1.le, ht.2.trans hb⟩ hpt).le
    · rw [he, abs_of_pos (by positivity : (0 : ℝ) < 1/N)]
  have hsum : (∑ i ∈ range N, ∫ t in a i..a (i+1), f t) = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (fun _ _ => hf.intervalIntegrable _ _)]
    simp [a, hn.ne']
  rw [dist_eq_norm, ← hsum, Finset.sum_div, ← sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (sum_le_sum hcell)) ?_
  rw [sum_const, card_range, nsmul_eq_mul, show (N : ℝ) * (ε/2 * (1/N)) = ε/2 by field_simp]
  exact half_lt_self hε

private theorem spec_riemann_split (Q N : ℕ) (v : ℕ → ℂ) :
    ∑ n ∈ range (N*Q), v n = ∑ i ∈ range N, ∑ r ∈ range Q, v (i*Q+r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem spec_riemann_blocks (Q : ℕ) (hQ : 0 < Q) (f : ℝ → ℂ)
    (u : ℕ → ℂ) (hu : ∀ n, u (n+Q) = u n) (N : ℕ) :
    (∑ n ∈ range (N*Q), f ((n : ℝ)/(N*Q : ℕ)) * u n) / ((N*Q : ℕ) : ℂ) =
    ∑ r ∈ range Q, ((∑ i ∈ range N, f (((i : ℝ) + (r : ℝ)/Q) / N)) / (N : ℂ)) *
      (u r / (Q : ℂ)) := by
  have hp (i r : ℕ) : u (i*Q+r) = u r := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul, add_right_comm, hu, ih]
  have harg (i r : ℕ) :
      ((i*Q+r : ℕ) : ℝ) / (N*Q : ℕ) = ((i : ℝ) + (r : ℝ)/Q) / N := by
    push_cast
    rw [div_mul_eq_div_div_swap, add_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [spec_riemann_split Q N, sum_comm, Finset.sum_div]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [hp, harg]
  rw [← sum_mul, Nat.cast_mul, div_mul_div_comm]

/-- A continuous test at unit scale sees a periodic weight through its average
when the sample length tends to infinity through multiples of its period. -/
theorem spec_riemann (Q : ℕ) (hQ : 0 < Q) (f : ℝ → ℂ) (hf : Continuous f)
    (u : ℕ → ℂ) (hu : ∀ n, u (n+Q) = u n) (M : ℕ → ℕ)
    (hM : Tendsto M atTop atTop) (hdiv : ∀ᶠ k in atTop, Q ∣ M k) :
    Tendsto (fun k => (∑ n ∈ range (M k), f ((n : ℝ)/M k) * u n) / (M k : ℂ))
      atTop (𝓝 ((∫ t : ℝ in (0 : ℝ)..1, f t) * ((∑ r ∈ range Q, u r)/(Q : ℂ)))) := by
  have ht : Tendsto (fun k => M k / Q) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact (hM.eventually_ge_atTop (b*Q)).mono fun k hk => (Nat.le_div_iff_mul_le hQ).mpr hk
  rw [Finset.sum_div, Finset.mul_sum]
  have hlim (r : ℕ) (hr : r ∈ range Q) : Tendsto (fun k =>
      ((∑ i ∈ range (M k / Q), f (((i : ℝ) + (r : ℝ)/Q) / (M k / Q : ℕ))) /
        ((M k / Q : ℕ) : ℂ)) * (u r / (Q : ℂ))) atTop
        (𝓝 ((∫ t : ℝ in (0 : ℝ)..1, f t) * (u r / (Q : ℂ)))) := by
    have hs : (r : ℝ)/Q ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Q), one_mul]
      exact Nat.cast_le.mpr (mem_range.mp hr).le
    exact ((spec_riemann_shift f hf _ hs).comp ht).mul_const _
  refine (tendsto_finsetSum (range Q) hlim).congr' ?_
  filter_upwards [hdiv] with k hk
  simpa only [Nat.div_mul_cancel hk] using (spec_riemann_blocks Q hQ f u hu (M k / Q)).symm

end BilateralAnchor

namespace BilateralAnchor

noncomputable def specWave (r : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r)

noncomputable def specStepPhase (P a q n : ℕ) : ℂ :=
  (roughWeight P n : ℂ) * specWave ((n : ℝ) * a / q)

@[simp] theorem norm_specWave (r : ℝ) : ‖specWave r‖ = 1 := by
  have he : 2 * Real.pi * Complex.I * r = Complex.I * ((2 * Real.pi * r : ℝ) : ℂ) := by
    push_cast
    ring
  rw [specWave, he, Complex.norm_exp_I_mul_ofReal]

theorem specWave_continuous : Continuous specWave := by
  unfold specWave
  fun_prop

theorem specWave_add (r s : ℝ) : specWave (r+s) = specWave r * specWave s := by
  rw [specWave, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

@[simp] theorem specWave_natCast (n : ℕ) : specWave n = 1 := by
  rw [specWave, Complex.ofReal_natCast, mul_comm, Complex.exp_nat_mul_two_pi_mul_I]

@[simp] theorem specWave_intCast (n : ℤ) : specWave n = 1 := by
  rw [specWave, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem specStepPhase_period (P a q : ℕ) (hq : 0 < q) :
    Function.Periodic (specStepPhase P a q) (specPeriod P * q) := by
  intro n
  have he (p : ℕ) (hp : p ∈ primesTo P) :
      ((n + specPeriod P * q : ℕ) : ZMod p) = (n : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr
      (specPeriod_dvd P hp), zero_mul, add_zero]
  have hw : roughWeight P (n + specPeriod P * q) = roughWeight P n := by
    unfold roughWeight
    exact if_congr (forall_congr' fun p => forall_congr' fun hp => by rw [he p hp]) rfl rfl
  have hrat : ((n + specPeriod P * q : ℕ) : ℝ) * a / q =
      (n : ℝ) * a / q + ((specPeriod P * a : ℕ) : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [specStepPhase, hw, hrat, specWave_add, specWave_natCast, mul_one]
  rfl

theorem spec_base_phase (D : specFrame) (m : ℤ) (a q : ℕ) (hq : q ∣ D.M)
    (x : ZMod D.M) :
    ZMod.stdAddChar (x * D.eval (m • specOne + specRat a q)) =
      specWave ((x.val : ℝ) / D.M * m) * specWave ((x.val : ℝ) * a / q) := by
  let t := (x.val : ℤ) * (m + (a : ℤ) * ((D.M / q : ℕ) : ℤ))
  have ht : x * D.eval (m • specOne + specRat a q) = (t : ZMod D.M) := by
    rw [specFrame.eval_base]
    simp only [t, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hq D.ready.1).ne'
  have hM : (D.M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.ready.1.ne'
  have hdiv : ((D.M / q : ℕ) : ℝ) * q = D.M := by exact_mod_cast Nat.div_mul_cancel hq
  have hrat : (t : ℝ) / D.M = (x.val : ℝ) / D.M * m + (x.val : ℝ) * a / q := by
    simp only [t, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    field_simp
    linear_combination (x.val : ℝ) * a * hdiv
  rw [ht, ZMod.stdAddChar_coe, ← specWave_add, ← hrat, specWave,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, ← mul_div_assoc]

theorem spec_base_char (D : specFrame) (m : ℤ) (P a q : ℕ) (_hp : specPeriod P ∣ D.M)
    (hq : q ∣ D.M) (x : ZMod D.M) :
    (specRough P x : ℂ) * ZMod.stdAddChar (x * D.eval (m • specOne + specRat a q)) =
      specWave ((x.val : ℝ) / D.M * m) * specStepPhase P a q x.val := by
  rw [spec_base_phase D m a q hq x, specRough, specStepPhase, mul_left_comm]

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

noncomputable def specArch (m : ℤ) (t : ℝ) : ℂ :=
  (max 0 (9/20000 - |t - 3/2000|) : ℝ) * specWave (t * m)

theorem specArch_continuous (m : ℤ) : Continuous (specArch m) := by
  unfold specArch specWave
  fun_prop

theorem spec_val_sum (M : ℕ) [NeZero M] (f : ℕ → ℂ) :
    ∑ x : ZMod M, f x.val = ∑ n ∈ range M, f n := by
  refine sum_bij' (fun x _ => x.val) (fun n _ => (n : ZMod M)) ?_
    (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x) ?_ (fun _ _ => rfl)
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · exact fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn)

theorem spec_gate_main (D : specFrame) (m : ℤ) (P a q : ℕ)
    (hp : specPeriod P ∣ D.M) (hq : q ∣ D.M) :
    ‖D.coeff (.inr P) (m • specOne + specRat a q) -
      (∑ n ∈ range D.M, specArch m ((n:ℝ)/D.M) * specStepPhase P a q n) / (D.M:ℂ)‖ ≤
        2 / (D.M:ℝ) * atomNorm (atomPrimes P) := by
  let r := D.eval (m • specOne + specRat a q)
  let f (x : ZMod D.M) := (specGate P x:ℂ) * ZMod.stdAddChar (x*r)
  let g (n : ℕ) := specArch m ((n:ℝ)/D.M) * specStepPhase P a q n
  have hu (x : ZMod D.M) :
      ‖f x - g x.val‖ ≤ 2 / (D.M:ℝ) * atomNorm (atomPrimes P) := by
    unfold f g specGate specArch r
    rw [Complex.ofReal_mul, mul_assoc, mul_assoc, ← spec_base_char D m P a q hp hq,
      ← sub_mul, norm_mul, ← Complex.ofReal_sub,Complex.norm_real,norm_mul,
      show ‖ZMod.stdAddChar (x * D.eval (m • specOne + specRat a q))‖ = 1 from Circle.norm_coe _,mul_one,Complex.norm_real,Real.norm_eq_abs (specRough P x)]
    exact mul_le_mul (specPulse_approx x) (specRough_le P x) (abs_nonneg _) (by positivity)
  change ‖(∑ x, f x) / (D.M:ℂ) - (∑ n ∈ range D.M, g n) / (D.M:ℂ)‖ ≤ _
  rw [← spec_val_sum, ← sub_div, ← sum_sub_distrib, norm_div,Complex.norm_natCast]
  rw [div_le_iff₀ (Nat.cast_pos.mpr D.ready.1)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun x _ => hu x)).trans
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

end BilateralAnchor

open Filter Topology Finset
namespace BilateralAnchor

noncomputable def specStepMean (P a q : ℕ) : ℂ :=
  (∑ r ∈ range (specPeriod P * q), specStepPhase P a q r) / ((specPeriod P * q : ℕ) : ℂ)

/-- The step measure separates into an ordinary integral and a finite
periodic average on the entire base subgroup. -/
theorem specRepresents.gate_base {d : ℕ → specFrame} {A : specData d}
    (ha : specRepresents d A) (hd : specSeq d)
    (m : ℤ) (P a q : ℕ) (hq : 0 < q) :
    A (.inr P) (specClass d (m • specOne + specRat a q)) =
      (∫ t : ℝ in (0:ℝ)..1, specArch m t) * specStepMean P a q := by
  have hp := Nat.mul_pos (specPeriod_pos P) hq
  have h := spec_riemann _ hp (specArch m) (specArch_continuous m)
    (specStepPhase P a q) (specStepPhase_period P a q hq)
    (fun k => (d k).M) hd.grow (hd.2.2.2.1 _ hp)
  have he : Tendsto (fun k => 2 / ((d k).M:ℝ) * atomNorm (atomPrimes P)) atTop (𝓝 0) := by
    have hr : Tendsto (fun k => 2 / ((d k).M:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd.grow)
    simpa only [zero_mul] using hr.mul_const (atomNorm (atomPrimes P))
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto ((ha (.inr P) (m • specOne + specRat a q)).sub h).norm he ?_
  filter_upwards [hd.2.2.2.1 _ (specPeriod_pos P), hd.2.2.2.1 _ hq] with k hr hq'
  exact spec_gate_main (d k) m P a q hr hq'

end BilateralAnchor
