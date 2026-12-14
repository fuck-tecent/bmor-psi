import Mathlib
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Cuts.Taskbeec5f5a5c694c24f6b05670

/-!
Small Fourier and residue lemmas extracted from the accepted Apache-2.0
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8 (GoldbachLiLiu,
by yanze6767, commit 564982690) and
ranko-sama's Conjectures.Goldbach.LinnikTripleCenteredEnergy,
revision 57de868b029435038cdb1efc946b5e09d7b17258. The constant jw is
as in Conjectures.Goldbach.BinaryShiftThirteen (including material
adapted from Nous Research and accepted community contributions).
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical ComplexConjugate Topology Interval BigOperators

namespace GoldbachLiLiuPeriodicAverage

private theorem periodic_mul_shift {f : ℕ → ℂ} {k : ℕ}
    (hf : Function.Periodic f k) (m j : ℕ) : f (j + m * k) = f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]

private theorem sum_period_blocks {f : ℕ → ℂ} {k : ℕ}
    (hf : Function.Periodic f k) (m : ℕ) :
    (∑ j ∈ range (m * k), f j) = (m : ℂ) * ∑ j ∈ range k, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : (∑ j ∈ range k, f (m * k + j)) = ∑ j ∈ range k, f j := by
      refine sum_congr rfl (fun j _ => ?_)
      simpa only [Nat.add_comm (m * k) j] using periodic_mul_shift hf m j
    rw [Nat.succ_mul, sum_range_add, ih, hshift, Nat.cast_succ, add_mul, one_mul]

theorem sum_periodic_div_mod {f : ℕ → ℂ} {k : ℕ}
    (hf : Function.Periodic f k) (L : ℕ) :
    (∑ j ∈ range L, f j) =
      ((L / k : ℕ) : ℂ) * (∑ j ∈ range k, f j) + ∑ j ∈ range (L % k), f j := by
  have hsplit : L / k * k + L % k = L := calc
    _ = L % k + k * (L / k) := by ac_rfl
    _ = _ := Nat.mod_add_div L k
  calc
    _ = ∑ j ∈ range (L / k * k + L % k), f j := by rw [hsplit]
    _ = _ := by
      rw [sum_range_add, sum_period_blocks hf]
      apply congrArg (fun w : ℂ => ((L / k : ℕ) : ℂ) * (∑ j ∈ range k, f j) + w)
      refine sum_congr rfl (fun j _ => ?_)
      simpa only [Nat.add_comm (L / k * k) j] using periodic_mul_shift hf (L / k) j

theorem tendsto_periodic_average {f : ℕ → ℂ} {k : ℕ} (hk : 0 < k)
    (hf : Function.Periodic f k) :
    Tendsto (fun L : ℕ => (∑ j ∈ range L, f j) / (L : ℂ)) atTop
      (𝓝 ((∑ j ∈ range k, f j) / (k : ℂ))) := by
  let c : ℂ := (∑ j ∈ range k, f j) / (k : ℂ)
  let g (j : ℕ) : ℂ := f j - c
  let M : ℝ := ∑ j ∈ range k, ‖g j‖
  have hg : Function.Periodic g k := by
    intro j
    change f (j + k) - c = f j - c
    rw [hf j]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hzero : (∑ j ∈ range k, g j) = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, c]
    field_simp [hkC]; ring
  have hnorm (L : ℕ) : ‖∑ j ∈ range L, g j‖ ≤ M := by
    rw [sum_periodic_div_mod hg, hzero, mul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt L hk).le)
      (fun j _ _ => norm_nonneg (g j))
  change Tendsto (fun L : ℕ => (∑ j ∈ range L, f j) / (L : ℂ)) atTop (𝓝 c)
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hNTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNTop.eventually_gt_atTop (M / ε), eventually_ge_atTop (1 : ℕ)]
    with L hL hpos
  have hLNat : 0 < L := by omega
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hLNat.ne'
  have hLReal : (0 : ℝ) < L := by exact_mod_cast hLNat
  have hcenter : (∑ j ∈ range L, f j) / (L : ℂ) - c =
      (∑ j ∈ range L, g j) / (L : ℂ) := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp [hLC]
  change dist ((∑ j ∈ range L, f j) / (L : ℂ)) c < ε
  rw [dist_eq_norm, hcenter, norm_div, Complex.norm_natCast]
  calc
    _ ≤ M / (L : ℝ) := div_le_div_of_nonneg_right (hnorm L) hLReal.le
    _ < ε := (div_lt_iff₀ hLReal).2 (by
      have h := (div_lt_iff₀ hε).mp (show M / ε < (L : ℝ) from hL)
      simpa only [mul_comm] using h)

end GoldbachLiLiuPeriodicAverage

namespace GoldbachLiLiuResidueLimits

private noncomputable def sequence {d : ℕ} [NeZero d] (a : ZMod d) (k : ℕ) : ℂ :=
  ZMod.stdAddChar (a * (2 : ZMod d) ^ (k + 1))

private theorem sequence_periodic {d : ℕ} [NeZero d] (hcop : Nat.Coprime 2 d)
    (a : ZMod d) :
    Function.Periodic (sequence a) (orderOf (ZMod.unitOfCoprime 2 hcop)) := by
  let u := ZMod.unitOfCoprime 2 hcop
  have h := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) (pow_orderOf_eq_one u)
  have hu : (2 : ZMod d) ^ orderOf u = 1 := by
    simpa only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat,
      Units.val_one] using h
  intro k
  unfold sequence
  change ZMod.stdAddChar (a * (2 : ZMod d)^(k + orderOf u + 1)) = _
  rw [Nat.add_right_comm k (orderOf u) 1, pow_add, hu, mul_one]

noncomputable def periodAverage {d : ℕ} [NeZero d] (hcop : Nat.Coprime 2 d) (a : ZMod d) : ℂ :=
  let t := orderOf (ZMod.unitOfCoprime 2 hcop)
  (∑ k ∈ Finset.range t, sequence a k) / (t : ℂ)

end GoldbachLiLiuResidueLimits

namespace GoldbachLiLiuFourier

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def wave (N : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N + 1), (c k : ℂ) * phase ((k : ℝ) * t)

noncomputable def dyadic (L : ℕ) (t : ℝ) : ℂ :=
  ∑ k : Fin L, phase (((2 ^ (k.val + 1) : ℕ) : ℝ) * t)

noncomputable def realCorrelation (F : ℝ → ℝ) (A : Set ℝ) (k : ℤ) : ℝ :=
  ∫ t in A, F t * (phase ((k:ℝ)*t)).re

end GoldbachLiLiuFourier

namespace GoldbachLiLiuResidueLimits

theorem dyadic_at_rational_tendsto (q a : ℕ) [NeZero q] (hcop : Nat.Coprime 2 q) :
    Tendsto (fun L : ℕ => GoldbachLiLiuFourier.dyadic L ((a:ℝ)/q)/(L:ℂ)) atTop
      (𝓝 (periodAverage hcop (a:ZMod q))) := by
  have hphase (p : ℕ) :
      GoldbachLiLiuFourier.phase ((p:ℝ)*((a:ℝ)/q)) =
        ZMod.stdAddChar ((a:ZMod q)*(p:ZMod q)) := by
    rw [show (a:ZMod q)*(p:ZMod q)=(((a:ℤ)*(p:ℤ):ℤ):ZMod q) by push_cast; rfl,
      ZMod.stdAddChar_coe]
    unfold GoldbachLiLiuFourier.phase
    congr 1
    push_cast
    ring
  have heq (L : ℕ) : GoldbachLiLiuFourier.dyadic L ((a:ℝ)/q) =
      ∑ k ∈ range L, sequence (a:ZMod q) k := by
    unfold GoldbachLiLiuFourier.dyadic
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [hphase]
    simp [sequence,Nat.cast_pow]
  simp_rw [heq]
  exact GoldbachLiLiuPeriodicAverage.tendsto_periodic_average
    (orderOf_pos (ZMod.unitOfCoprime 2 hcop)) (sequence_periodic hcop (a:ZMod q))

end GoldbachLiLiuResidueLimits

namespace GoldbachLiLiuCorrelations

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

noncomputable def correl (A : Set ℝ) (S : ℝ → ℂ) (k : ℤ) : ℝ :=
  (∫ t in A, (↑(‖S t‖^2 : ℝ) : ℂ) * phase ((k : ℝ) * t)).re

end GoldbachLiLiuCorrelations

namespace GoldbachLiLiuFourier

private theorem difference_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem difference_conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem difference_integral_phase (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  have hrew :
      (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) =
        ∫ t in (0 : ℝ)..1,
          Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold phase
    congr 1
    push_cast
    ring
  rw [hrew]
  by_cases hm : m = 0
  · subst m
    simp
  · have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hcoeff :
        (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hcoeff, integral_exp_mul_complex (mul_ne_zero hmC
      (mul_ne_zero (mul_ne_zero two_ne_zero hpC) Complex.I_ne_zero))]
    simp [hm, Complex.exp_int_mul_two_pi_mul_I]

noncomputable def finiteDifferenceWeight (N : ℕ) (w : ℕ → ℝ) (h : ℤ) : ℝ :=
  ∑ p ∈ range (N + 1), ∑ q ∈ range (N + 1),
    if (p : ℤ) - q = h then w p * w q else 0

theorem integral_finiteDifferenceWeight (N : ℕ) (w : ℕ → ℝ) (h : ℤ) :
    (∫ t in (0 : ℝ)..1, (↑(‖wave N w t‖ ^ 2 : ℝ) : ℂ) * phase (-(h : ℝ) * t)) =
      (finiteDifferenceWeight N w h : ℂ) := by
  let T := range (N + 1)
  let f (p q : ℕ) (t : ℝ) := ((w p : ℂ) * (w q : ℂ)) *
    phase ((((p : ℤ) - q - h : ℤ) : ℝ) * t)
  have hpoint (t : ℝ) :
      (↑(‖wave N w t‖ ^ 2 : ℝ) : ℂ) * phase (-(h : ℝ) * t) =
        ∑ p ∈ T, ∑ q ∈ T, f p q t := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
      mul_comm (conj (wave N w t)) (wave N w t)]
    unfold wave
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    simp only [map_mul, Complex.conj_ofReal, difference_conj_phase, f]
    have hphase :
        phase ((p : ℝ) * t) * phase (-((q : ℝ) * t)) * phase (-(h : ℝ) * t) =
          phase ((((p : ℤ) - q - h : ℤ) : ℝ) * t) := by
      rw [← difference_phase_add, ← difference_phase_add]
      congr 1
      push_cast
      ring
    calc
      _ = ((w p : ℂ) * (w q : ℂ)) *
          (phase ((p : ℝ) * t) * phase (-((q : ℝ) * t)) * phase (-(h : ℝ) * t)) := by
        ring
      _ = _ := by rw [hphase]
  have hcont (p q : ℕ) : Continuous (f p q) := by
    unfold f phase
    fun_prop
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ p ∈ T, ∑ q ∈ T, f p q t :=
      intervalIntegral.integral_congr (fun t _ => hpoint t)
    _ = _ := by
      have hi (p : ℕ) (_ : p ∈ T) :
          IntervalIntegrable (fun t => ∑ q ∈ T, f p q t) volume 0 1 :=
        (continuous_finsetSum _ (fun q _ => hcont p q)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum hi]
      simp only [finiteDifferenceWeight, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [intervalIntegral.integral_finsetSum (fun q _ => (hcont p q).intervalIntegrable 0 1)]
      apply Finset.sum_congr rfl
      intro q _
      dsimp only [f]
      rw [intervalIntegral.integral_const_mul, difference_integral_phase]
      by_cases hpq : (p : ℤ) - q = h
      · simp [hpq]
      · simp [sub_eq_zero, hpq]

noncomputable def primeDifferenceWeight (N B : ℕ) (h : ℤ) : ℝ :=
  ∑ p ∈ (Ioc B N).filter Nat.Prime, ∑ q ∈ (Ioc B N).filter Nat.Prime,
    if (p : ℤ) - q = h then Real.log p * Real.log q else 0

theorem finiteDifferenceWeight_clippedWeight (N B : ℕ) (h : ℤ) :
    finiteDifferenceWeight N (LinnikFirstInput.clippedWeight B) h =
      primeDifferenceWeight N B h := by
  have hsupport :
      ((range (N + 1)).filter (fun p => B < p ∧ p.Prime)) = (Ioc B N).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Ioc]
    tauto
  unfold finiteDifferenceWeight primeDifferenceWeight
  rw [← hsupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : B < p ∧ p.Prime
  · rw [ite_eq_left hp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : B < q ∧ q.Prime <;> simp [LinnikFirstInput.clippedWeight, hp, hq]
  · simp [LinnikFirstInput.clippedWeight, hp]

theorem integral_primeDifferenceWeight (N B : ℕ) (h : ℤ) :
    (∫ t in (0 : ℝ)..1,
      (↑(‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2 : ℝ) : ℂ) *
        phase (-(h : ℝ) * t)) = (primeDifferenceWeight N B h : ℂ) := by
  rw [integral_finiteDifferenceWeight, finiteDifferenceWeight_clippedWeight]

theorem correl_primeDifferenceWeight (N B : ℕ) (h : ℤ) :
    GoldbachLiLiuCorrelations.correl (Set.Ioc (0 : ℝ) 1)
      (wave N (LinnikFirstInput.clippedWeight B)) (-h) = primeDifferenceWeight N B h := by
  have heq := congrArg Complex.re (integral_primeDifferenceWeight N B h)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at heq
  simpa only [GoldbachLiLiuCorrelations.correl, GoldbachLiLiuCorrelations.phase, phase,
    Int.cast_neg, Complex.ofReal_re] using heq

private theorem nonnegative_difference_reindex (N B h : ℕ) :
    primeDifferenceWeight N B (h : ℤ) =
      ∑ q ∈ ((Ioc B N).filter Nat.Prime).filter
        (fun q => q+h ∈ (Ioc B N).filter Nat.Prime),
        Real.log (q+h) * Real.log q := by
  classical
  let T := (Ioc B N).filter Nat.Prime
  change (∑ p ∈ T, ∑ q ∈ T, if (p : ℤ) - (q : ℤ) = (h : ℤ)
      then Real.log p * Real.log q else 0) =
    ∑ q ∈ T.filter (fun q => q+h ∈ T), Real.log (q+h) * Real.log q
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have h (p : ℕ) : (p : ℤ) - (q : ℤ) = (h : ℤ) ↔ p=q+h := by omega
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Nat.cast_add]

theorem primeDifference_zero_le (N B : ℕ) :
    primeDifferenceWeight N B 0 ≤ Chebyshev.theta (N:ℝ) * Real.log N := by
  classical
  let P := (Ioc B N).filter Nat.Prime
  rw [show (0:ℤ) = ((0:ℕ):ℤ) by rfl,nonnegative_difference_reindex]
  simp only [add_zero,Nat.cast_zero]
  rw [show P.filter (fun q => q ∈ P) = P from Finset.filter_true_of_mem (fun q hq => hq)]
  change (∑ q ∈ P,Real.log (q:ℝ) * Real.log (q:ℝ)) ≤ _
  rw [Chebyshev.theta_eq_sum_primesLE_log,Finset.sum_mul]
  have hP : P ⊆ Nat.primesLE N := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  calc
    _ ≤ ∑ q ∈ P,Real.log (q:ℝ)*Real.log N := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
      exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.pos)
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hP
      (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))

theorem realCorrelation_eq_primeDifferenceWeight (N B : ℕ) (h : ℤ) :
    realCorrelation (fun t => ‖wave N (LinnikFirstInput.clippedWeight B) t‖^2)
      (Set.Ioc (0:ℝ) 1) (-h) = primeDifferenceWeight N B h := by
  have e := correl_primeDifferenceWeight N B h
  unfold GoldbachLiLiuCorrelations.correl at e
  have hI : IntegrableOn (fun t : ℝ => (↑(‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2 : ℝ):ℂ) *
      GoldbachLiLiuCorrelations.phase ((↑(-h) : ℝ)*t)) (Set.Ioc (0:ℝ) 1) := by
    apply Continuous.integrableOn_Ioc
    unfold wave GoldbachLiLiuCorrelations.phase phase
    fun_prop
  change RCLike.re (∫ t in Set.Ioc (0:ℝ) 1,
    (↑(‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2 : ℝ):ℂ) *
      GoldbachLiLiuCorrelations.phase ((↑(-h) : ℝ)*t)) = _ at e
  rw [← integral_re hI] at e
  change (∫ t in Set.Ioc (0:ℝ) 1,
    ((↑(‖wave N (LinnikFirstInput.clippedWeight B) t‖ ^ 2 : ℝ):ℂ) *
      GoldbachLiLiuCorrelations.phase ((↑(-h) : ℝ)*t)).re) = _ at e
  simpa only [realCorrelation,GoldbachLiLiuCorrelations.phase,phase,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using e

end GoldbachLiLiuFourier

namespace GoldbachLiLiuCanonicalPrefix

def windowWeightedSum (B n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc B n, (w k : ℂ) *
    Complex.exp (((2*Real.pi*((k : ℝ)*t) : ℝ) : ℂ)*Complex.I)

open Complex
open scoped ArithmeticFunction.Moebius

def crossPhase (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)

private theorem crossPhase_add (x y : ℝ) : crossPhase (x+y) = crossPhase x*crossPhase y := by
  unfold crossPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem crossPhase_continuous : Continuous crossPhase := by
  unfold crossPhase
  fun_prop

def openNumerators (q : ℕ) : Finset ℕ := (range q).filter (fun a => a.Coprime q)

def principalBase (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)

private theorem crossPhase_conj (t : ℝ) : conj (crossPhase t) = crossPhase (-t) := by
  unfold crossPhase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem crossPhase_int_unit (m : ℤ) :
    (∫ t in (0:ℝ)..1, crossPhase ((m:ℝ)*t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [crossPhase]
  let c : ℂ := (m:ℂ)*(2*Real.pi*Complex.I)
  have he (t : ℝ) : crossPhase ((m:ℝ)*t) = Complex.exp (c*(t:ℂ)) := by
    unfold crossPhase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem crossPhase_int_symmetric (m : ℤ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), crossPhase ((m:ℝ)*t)) = if m = 0 then 1 else 0 := by
  let f (t : ℝ) := crossPhase ((m:ℝ)*t)
  have h := intervalIntegral.integral_comp_add_right (f := f) (a := (0:ℝ)) (b := 1) (-(1/2:ℝ))
  rw [zero_add,show (1:ℝ) + -(1/2:ℝ)=1/2 by norm_num] at h
  change (∫ t in (-(1/2:ℝ))..(1/2:ℝ), f t) = _
  rw [← h]
  change (∫ t in (0:ℝ)..1, crossPhase ((m:ℝ)*(t+ -(1/2:ℝ)))) = _
  simp_rw [mul_add, crossPhase_add]
  rw [intervalIntegral.integral_mul_const, crossPhase_int_unit]
  by_cases hm : m = 0
  · simp [hm, crossPhase]
  · simp [hm]

theorem centeredPole_continuous (B n : ℕ) :
    Continuous (windowWeightedSum B n (fun _ => 1)) := by
  unfold windowWeightedSum
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)

private theorem centeredPole_unit_energy (B n : ℕ) :
    (∫ β in (-(1/2:ℝ))..(1/2:ℝ), ‖windowWeightedSum B n (fun _ => 1) β‖^2) =
      ((Ioc B n).card:ℝ) := by
  classical
  let T := Ioc B n
  let F (i j : ℕ) (t : ℝ) := crossPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)
  have hF (i j : ℕ) : Continuous (F i j) :=
    crossPhase_continuous.comp (continuous_id.const_mul _)
  have hWindow (t : ℝ) :
      windowWeightedSum B n (fun _ => 1) t = ∑ j ∈ T, crossPhase ((j:ℝ)*t) := by
    simp [windowWeightedSum, crossPhase, T]
  have hPoint (t : ℝ) : (↑(‖windowWeightedSum B n (fun _ => 1) t‖^2 : ℝ) : ℂ) =
      ∑ i ∈ T, ∑ j ∈ T, F i j t := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, hWindow, map_sum, Finset.sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [F, crossPhase_conj, Int.cast_sub, Int.cast_natCast]
    rw [show ((j:ℝ)-(i:ℝ))*t = -((i:ℝ)*t)+(j:ℝ)*t by ring, crossPhase_add]
  apply Complex.ofReal_injective
  calc
    _ = ∫ β in (-(1/2:ℝ))..(1/2:ℝ), ((‖windowWeightedSum B n (fun _ => 1) β‖^2 : ℝ) : ℂ) := by
      simp only [intervalIntegral.integral_of_le (show (-(1/2:ℝ)) ≤ 1/2 by norm_num)]
      exact integral_complex_ofReal.symm
    _ = ∑ i ∈ T, ∑ j ∈ T, ∫ β in (-(1/2:ℝ))..(1/2:ℝ), F i j β := by
      simp_rw [hPoint]
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        (continuous_finsetSum _ (fun j _ => hF i j)).intervalIntegrable _ _)]
      apply sum_congr rfl
      intro i _
      exact intervalIntegral.integral_finsetSum (fun j _ => (hF i j).intervalIntegrable _ _)
    _ = _ := by
      have hI (i j : ℕ) :
          (∫ β in (-(1/2:ℝ))..(1/2:ℝ), F i j β) = if j = i then 1 else 0 := by
        simpa only [F, sub_eq_zero, Int.natCast_inj] using crossPhase_int_symmetric ((j:ℤ)-(i:ℤ))
      have hRow (i : ℕ) (hi : i ∈ T) : (∑ j ∈ T, if j = i then (1:ℂ) else 0) = 1 := by
        simp [hi]
      simp only [hI]
      calc
        _ = ∑ _i ∈ T, (1:ℂ) := sum_congr rfl hRow
        _ = _ := by simp [T]

theorem centeredPole_band_le (B n : ℕ) {R : ℝ} (hR : 0 ≤ R) (hRhalf : R ≤ 1/2) :
    (∫ β in (-R)..R, ‖windowWeightedSum B n (fun _ => 1) β‖^2) ≤ (n:ℝ) := by
  have hBound : ((Ioc B n).card:ℝ) ≤ n := by
    have h : (Ioc B n).card ≤ n := by simpa only [Nat.card_Ioc] using Nat.sub_le n B
    exact_mod_cast h
  calc
    _ ≤ ∫ β in (-(1/2:ℝ))..(1/2:ℝ), ‖windowWeightedSum B n (fun _ => 1) β‖^2 := by
      rw [intervalIntegral.integral_of_le (neg_le_self hR),
        intervalIntegral.integral_of_le (show (-(1/2:ℝ)) ≤ 1/2 by norm_num)]
      exact setIntegral_mono_set (((centeredPole_continuous B n).norm.pow 2).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (fun _ hx => ⟨(neg_le_neg hRhalf).trans_lt hx.1, hx.2.trans hRhalf⟩))
    _ = _ := centeredPole_unit_energy B n
    _ ≤ _ := hBound

end GoldbachLiLiuCanonicalPrefix

namespace GoldbachLiLiuThirdArc

def maxDenominator (q : ℕ) : ℕ := if 3 ∣ q then q else 3*q

end GoldbachLiLiuThirdArc

namespace GoldbachLiLiuCanonicalPrefix

open GoldbachLiLiuThirdArc

def stableArcDenominators (P : ℕ) : Finset ℕ :=
  (Icc 1 P).filter (fun q => maxDenominator q ≤ P)

def reducedTwist (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ openNumerators q, crossPhase ((h:ℝ)*((a:ℝ)/q))

private theorem crossPhase_int (h : ℤ) : crossPhase (h:ℝ) = 1 := by
  unfold crossPhase
  rw [show (((2*Real.pi*(h:ℝ):ℝ):ℂ)*Complex.I) =
    (h:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I h

private theorem reducedTwist_neg (q : ℕ) (h : ℤ) :
    reducedTwist q (-h) = conj (reducedTwist q h) := by
  unfold reducedTwist
  rw [map_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Int.cast_neg,neg_mul,crossPhase_conj]

theorem reducedTwist_squarefree {q : ℕ} (hq : Squarefree q) (h : ℤ) :
    reducedTwist q h = ∏ p ∈ q.primeFactors, ((if p ∣ h.natAbs then (p:ℂ) else 0)-1) := by
  let m := h.natAbs
  let product := ∏ p ∈ q.primeFactors, ((if p ∣ m then (p:ℂ) else 0)-1)
  have hproduct : conj product = product := by
    unfold product
    rw [map_prod]
    refine prod_congr rfl (fun p _ => ?_)
    by_cases hp : p∣m <;> simp [hp]
  have hNeg : reducedTwist q (-(m:ℤ)) = product := by
    have h := GoldbachDensity.squarefree_ramanujan_sum q.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) m
    rw [Nat.prod_primeFactors_of_squarefree hq] at h
    unfold product
    rw [← h]
    unfold reducedTwist openNumerators
    apply sum_congr rfl
    intro a _
    unfold crossPhase GoldbachDensity.rationalPhase
    congr 1
    push_cast
    ring
  change reducedTwist q h=product
  rcases Int.natAbs_eq h with hh|hh
  · change h=(m:ℤ) at hh
    rw [hh,← neg_neg (m:ℤ),reducedTwist_neg,hNeg,hproduct]
  · change h=-(m:ℤ) at hh
    rw [hh,hNeg]

theorem principalBase_norm_sq {q : ℕ} (hq : Squarefree q) :
    ‖principalBase q‖^2 = 1/(q.totient:ℝ)^2 := by
  unfold principalBase
  rw [norm_div,div_pow,Complex.norm_intCast,Complex.norm_natCast,sq_abs]
  exact congrArg (fun x : ℝ => x/(q.totient:ℝ)^2)
    (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq)

theorem principalBase_zero {q : ℕ} (hq : ¬Squarefree q) : principalBase q = 0 := by
  simp [principalBase,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

end GoldbachLiLiuCanonicalPrefix

namespace GoldbachLiLiuFourier

def oddSquarefreeDenominators (H : ℕ) : Finset ℕ :=
  (Icc 1 H).filter (fun q => Squarefree q ∧ Odd q)

open GoldbachLiLiuCanonicalPrefix

private def removedWeight (k : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt k - (if k.Prime then Real.log (k:ℝ) else 0)

private theorem removedWeight_nonneg (k : ℕ) : 0 ≤ removedWeight k := by
  by_cases hk : k.Prime <;> simp [removedWeight,hk,ArithmeticFunction.vonMangoldt_apply_prime]

private theorem removedWeight_le {k N : ℕ} (hk : k ≤ N) :
    removedWeight k ≤ Real.log N := by
  by_cases hK : k = 0
  · subst k
    simp [removedWeight,Real.log_natCast_nonneg]
  have h := ArithmeticFunction.vonMangoldt_le_log (n:=k)
  have h2 : 0 ≤ (if k.Prime then Real.log (k:ℝ) else 0) := by
    split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl
  apply (sub_le_self _ h2).trans (h.trans _)
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hK) (by exact_mod_cast hk)

private theorem sum_removedWeight {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ range (N+1),removedWeight k) ≤ 2*Real.sqrt N*Real.log N := by
  have he : (∑ k ∈ range (N+1),removedWeight k) = Chebyshev.psi N-Chebyshev.theta N := by
    rw [Nat.range_succ_eq_Icc_zero,← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    simp [removedWeight,Chebyshev.psi,Chebyshev.theta,Finset.sum_filter,Finset.sum_sub_distrib]
  rw [he]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

theorem primePowerRemoval_L2_le {N : ℕ} (hN : 1 ≤ N) (B : ℕ) :
    (∫ t in (0:ℝ)..1, ‖windowWeightedSum B N ArithmeticFunction.vonMangoldt t -
      wave N (LinnikFirstInput.clippedWeight B) t‖^2) ≤ 2*Real.sqrt N*(Real.log N)^2 := by
  let W (k : ℕ) := if B<k then removedWeight k else 0
  have hEq (t : ℝ) :
      windowWeightedSum B N ArithmeticFunction.vonMangoldt t -
        wave N (LinnikFirstInput.clippedWeight B) t = wave N W t := by
    unfold windowWeightedSum wave
    have hS : (Ioc B N) = (range (N+1)).filter (fun k => B<k) := by
      ext k
      simp only [mem_filter,mem_Ioc,mem_range,Nat.lt_succ_iff,and_comm]
    rw [hS,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hk : B<k
    · by_cases hp : k.Prime
      · simp [W,removedWeight,LinnikFirstInput.clippedWeight,hk,hp,phase,sub_mul]
      · simp [W,removedWeight,LinnikFirstInput.clippedWeight,hk,hp,phase]
    · simp [W,LinnikFirstInput.clippedWeight,hk]
  simp only [hEq]
  have hP := Conjectures.Goldbach.ContinuousParseval N W
  change (∫ t in (0:ℝ)..1, ‖wave N W t‖^2) = _ at hP
  rw [hP]
  calc
    _ ≤ ∑ k ∈ range (N+1),removedWeight k*Real.log N := by
      apply sum_le_sum
      intro k hk
      have hle := removedWeight_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
      have hg := mul_le_mul_of_nonneg_left hle (removedWeight_nonneg k)
      by_cases hp : B<k
      · simpa only [W,ite_eq_left hp,pow_two] using hg
      · rw [show W k=0 by exact ite_eq_right hp,zero_pow (by decide : (2:ℕ)≠0)]
        exact mul_nonneg (removedWeight_nonneg k) (Real.log_natCast_nonneg _)
    _ = (∑ k ∈ range (N+1),removedWeight k)*Real.log N := by rw [Finset.sum_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (sum_removedWeight hN) (Real.log_natCast_nonneg N)
      convert h using 1; ring

end GoldbachLiLiuFourier

namespace GoldbachLiLiuStationaryEnvelope

theorem stationary_region_of_sums {ι : Type*} (A : Finset ι) (f : ι → ℂ) (z : ℂ)
    (hA : 0 < A.card) (hunit : ∀ i ∈ A, ‖f i‖ = 1)
    (hmean : (∑ i ∈ A, f i) = (A.card : ℂ) * z)
    (hsecond : (∑ i ∈ A, f i ^ 2) = (A.card : ℂ) * z) :
    ‖z‖ ≤ 1 ∧ (3 - 2 * z.re) * ‖z‖ ^ 2 ≤ 1 := by
  have hAreal : (0 : ℝ) < A.card := by exact_mod_cast hA
  have hprod : (∑ i ∈ A, (f i * conj z).re) = (A.card : ℝ) * ‖z‖ ^ 2 := by
    rw [← Complex.re_sum, ← sum_mul, hmean, mul_assoc, Complex.mul_conj]
    simp [Complex.mul_re, Complex.sq_norm]
  have hvar : (∑ i ∈ A, ‖f i - z‖ ^ 2) = (A.card : ℝ) * (1 - ‖z‖ ^ 2) := by
    calc
      _ = ∑ i ∈ A, (1 + ‖z‖ ^ 2 - 2 * (f i * conj z).re) := by
        refine sum_congr rfl (fun i hi => ?_)
        rw [Complex.sq_norm (f i - z), Complex.normSq_sub, Complex.normSq_eq_norm_sq (f i),
          Complex.normSq_eq_norm_sq z, hunit i hi, one_pow]
      _ = _ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hprod]
        ring
  have hcenter : (∑ i ∈ A, (f i - z) ^ 2) = (A.card : ℂ) * (z - z ^ 2) := by
    calc
      _ = ∑ i ∈ A, (f i ^ 2 - 2 * z * f i + z ^ 2) := by
        refine sum_congr rfl (fun i _ => ?_)
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
          ← mul_sum, hmean, hsecond]
        ring
  have hcmp : (A.card : ℝ) * ‖z - z ^ 2‖ ≤ (A.card : ℝ) * (1 - ‖z‖ ^ 2) := by
    calc
      _ = ‖∑ i ∈ A, (f i - z) ^ 2‖ := by rw [hcenter, norm_mul, Complex.norm_natCast]
      _ ≤ ∑ i ∈ A, ‖(f i - z) ^ 2‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_pow, hvar]
  have hbound := (mul_le_mul_iff_of_pos_left hAreal).mp hcmp
  have hu : ‖z‖ ^ 2 ≤ 1 := by linarith only [hbound, norm_nonneg (z - z ^ 2)]
  have hnorm : ‖z‖ ≤ 1 := by
    by_contra! h
    have hsq : (1 : ℝ)^2 < ‖z‖^2 := pow_lt_pow_left₀ h (by norm_num) (by decide)
    exact (not_lt_of_ge hu) (by simpa only [one_pow] using hsq)
  have hs := pow_le_pow_left₀ (norm_nonneg (z - z ^ 2)) hbound 2
  have hOne : ‖(1 : ℂ) - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm ((1 : ℂ) - z), Complex.sq_norm z]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [show z - z ^ 2 = z * (1 - z) by ring, norm_mul, mul_pow, hOne] at hs
  exact ⟨hnorm, by nlinarith only [hs]⟩

end GoldbachLiLiuStationaryEnvelope

namespace GoldbachLiLiuResidueLimits

theorem periodAverage_stationary_region {d : ℕ} [NeZero d]
    (hcop : Nat.Coprime 2 d) (a : ZMod d) :
    ‖periodAverage hcop a‖ ≤ 1 ∧
      (3 - 2 * (periodAverage hcop a).re) * ‖periodAverage hcop a‖^2 ≤ 1 := by
  let m := orderOf (ZMod.unitOfCoprime 2 hcop)
  have hm : 0 < m := orderOf_pos _
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp : (sequence a) m = (sequence a) 0 := by
    simpa only [zero_add] using (sequence_periodic hcop a) 0
  have hshift : (∑ k ∈ range m, sequence a (k+1)) = ∑ k ∈ range m, sequence a k := by
    have hs := sum_range_succ' (sequence a) m
    rw [sum_range_succ, hp] at hs
    exact add_right_cancel hs.symm
  have hsq (k : ℕ) : (sequence a k)^2 = sequence a (k+1) := by
    unfold sequence
    rw [pow_two, ← AddChar.map_add_eq_mul]
    congr 1
    rw [pow_succ (2 : ZMod d) (k+1)]
    ring
  have hmean : (∑ k ∈ range m, sequence a k) =
      ((range m).card : ℂ) * periodAverage hcop a := by
    simp only [card_range]
    change _ = (m : ℂ)*((∑ k ∈ range m, sequence a k)/(m : ℂ))
    field_simp
  refine GoldbachLiLiuStationaryEnvelope.stationary_region_of_sums (range m) (sequence a)
    (periodAverage hcop a) (by simpa using hm) ?_ hmean ?_
  · intro k _
    unfold sequence
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  · simpa only [hsq, hshift] using hmean

end GoldbachLiLiuResidueLimits

namespace GoldbachLiLiuFourier

open GoldbachLiLiuResidueLimits

def oddOrbitLimit (q a : ℕ) : ℂ :=
  if h : 0 < q ∧ Nat.Coprime 2 q then
    letI : NeZero q := ⟨h.1.ne'⟩
    periodAverage h.2 (a:ZMod q)
  else 0

theorem oddOrbitLimit_stationary (q a : ℕ) :
    ‖oddOrbitLimit q a‖ ≤ 1 ∧ (3-2*(oddOrbitLimit q a).re)*‖oddOrbitLimit q a‖^2 ≤ 1 := by
  unfold oddOrbitLimit
  split_ifs with h
  · let : NeZero q := ⟨h.1.ne'⟩
    exact periodAverage_stationary_region h.2 (a:ZMod q)
  · simp

end GoldbachLiLiuFourier

namespace GoldbachLiLiuStationaryHeadArithmetic

structure HeadRow where
  modulus : ℕ
  period : ℕ
  primeFactors : List ℕ

end GoldbachLiLiuStationaryHeadArithmetic

namespace GoldbachLiLiuPackedHead

open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuCanonicalPrefix

def words (q : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun x => ys.map fun y => (x+y) % q

def pack (b : ℕ) (xs : List ℕ) : ℕ := (xs.map fun x => b^x).sum

def cyclicProduct (b q u v : ℕ) : ℕ := (u*v) % (b^q-1)

def digit (b v r : ℕ) : ℕ := v / b^r % b

theorem words_length (q : ℕ) (xs ys : List ℕ) :
    (words q xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    change (List.map (fun y => (x+y) % q) ys ++ words q xs ys).length = _
    rw [List.length_append,List.length_map,ih]
    simp [List.length_cons,add_mul,add_comm]

theorem word_lt {q : ℕ} (hq : 0 < q) (xs ys : List ℕ) :
    ∀ z ∈ words q xs ys, z < q := by
  intro z hz
  obtain ⟨x,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
  exact Nat.mod_lt _ hq

private theorem pack_append (b : ℕ) (xs ys : List ℕ) :
    pack b (xs++ys) = pack b xs+pack b ys := by
  simp [pack]

private theorem pack_shift (b a : ℕ) (xs : List ℕ) :
    pack b (xs.map fun x => a+x) = b^a*pack b xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack,List.map_cons,List.sum_cons,pow_add,mul_add] at ih ⊢
    rw [ih]

private theorem pow_mod_exponent {b q : ℕ} (hb : 0 < b) (j : ℕ) :
    b^j ≡ b^(j % q) [MOD b^q-1] := by
  let m := b^q-1
  have hbq : 0 < b^q := pow_pos hb _
  have hbm : b^q = m+1 := by dsimp [m]; omega
  have hm : b^q ≡ 1 [MOD m] := by
    rw [hbm]
    simp [Nat.ModEq]
  have he : b^j = b^(j % q)*(b^q)^(j/q) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [he]
  have hr : b^(j % q) ≡ b^(j % q) [MOD m] := Nat.ModEq.refl _
  simpa only [one_pow,mul_one] using hr.mul (hm.pow (j/q))

private theorem pack_wrap {b q : ℕ} (hb : 0 < b) (a : ℕ) (ys : List ℕ) :
    pack b (ys.map fun y => (a+y) % q) ≡
      pack b (ys.map fun y => a+y) [MOD b^q-1] := by
  induction ys with
  | nil => exact Nat.ModEq.refl _
  | cons y ys ih =>
    simpa only [pack,List.map_cons,List.sum_cons] using
      (pow_mod_exponent (q := q) hb (a+y)).symm.add ih

private theorem pack_words_congr {b q : ℕ} (hb : 0 < b) (xs ys : List ℕ) :
    pack b (words q xs ys) ≡ pack b xs*pack b ys [MOD b^q-1] := by
  induction xs with
  | nil => simp [words,pack,Nat.ModEq]
  | cons x xs ih =>
    have ht := pack_wrap (q := q) hb x ys
    rw [pack_shift] at ht
    simpa only [words,List.flatMap_cons,pack_append,show pack b (x::xs) =
        b^x+pack b xs from rfl,add_mul] using ht.add ih

private theorem pack_le {b q : ℕ} (hb : 0 < b) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < q) : pack b xs ≤ xs.length*b^(q-1) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx : x ≤ q-1 := by have hh := hxs x (by simp); omega
    have hx' : b^x ≤ b^(q-1) := Nat.pow_le_pow_right hb hx
    have hs := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
    calc
      _ = b^x+pack b xs := rfl
      _ ≤ b^(q-1)+xs.length*b^(q-1) := Nat.add_le_add hx' hs
      _ = _ := by simp [List.length_cons,add_mul,add_comm]

theorem pack_cyclicProduct {b q : ℕ} (hb : 1 < b) (hq : 0 < q)
    (xs ys : List ℕ) (hxy : xs.length*ys.length < b-1) :
    pack b (words q xs ys) = cyclicProduct b q (pack b xs) (pack b ys) := by
  have hpos : 0 < b^(q-1) := pow_pos (by omega) _
  have hpow : b^q = b^(q-1)*b := by
    conv_lhs => rw [show q=(q-1)+1 by omega,pow_succ]
  have hBound : pack b (words q xs ys) < b^q-1 := by
    calc
      _ ≤ (words q xs ys).length*b^(q-1) := pack_le (by omega) _ (word_lt hq xs ys)
      _ < (b-1)*b^(q-1) := by
        rw [words_length]
        exact Nat.mul_lt_mul_of_pos_right hxy hpos
      _ ≤ _ := by
        rw [Nat.sub_mul,one_mul,hpow,mul_comm b (b^(q-1))]
        omega
  have h := pack_words_congr (q := q) (by omega : 0 < b) xs ys
  rw [Nat.ModEq,Nat.mod_eq_of_lt hBound] at h
  exact h

private theorem positional_sum (b : ℕ) (f : ℕ → ℕ) (a q : ℕ) :
    Nat.ofDigits b ((List.range q).map fun i => f (a+i)) =
      ∑ i ∈ range q, f (a+i)*b^i := by
  induction q generalizing a with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ_eq_map, List.map_cons,List.map_map,Nat.ofDigits_cons,
      Finset.sum_range_succ']
    have hn : (fun i => f (a+i)) ∘ Nat.succ = fun i => f (a+1+i) := by
      funext i
      dsimp
      congr 1
      omega
    simp only [hn,add_zero,pow_zero,mul_one]
    rw [ih (a+1),Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show a+1+i=a+(i+1) by omega,pow_succ]
    ring

private theorem count_sum (b q : ℕ) (xs : List ℕ) (hx : ∀ x ∈ xs, x<q) :
    pack b xs = ∑ r ∈ range q, xs.count r*b^r := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx' : x ∈ range q := mem_range.mpr (hx x (by simp))
    have hs : ∀ y ∈ xs, y<q := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hc (r : ℕ) : (x::xs).count r = xs.count r+(if r=x then 1 else 0) := by
      by_cases h : r=x
      · simp [h]
      · rw [List.count_cons_of_ne (Ne.symm h),ite_eq_right h,add_zero]
    have he : (∑ r ∈ range q, (if r=x then 1 else 0)*b^r) = b^x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hi
        simp [hi]
      · exact fun hc => False.elim (hc hx')
    simp only [hc,add_mul,Finset.sum_add_distrib,he]
    change b^x+pack b xs = _
    rw [ih hs]
    exact add_comm _ _

theorem digit_pack {b q r : ℕ} (hb : 1 < b) (hr : r<q) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x<q) (hlen : xs.length<b) :
    digit b (pack b xs) r = xs.count r := by
  let counts := (List.range q).map fun i => xs.count i
  have hcount (c : ℕ) (hc : c ∈ counts) : c<b := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact List.count_le_length.trans_lt hlen
  have he : pack b xs = Nat.ofDigits b counts := by
    rw [count_sum b q xs hxs]
    simpa [counts] using (positional_sum b (fun i => xs.count i) 0 q).symm
  have hrC : r<counts.length := by simpa [counts] using hr
  unfold digit
  rw [he,Nat.ofDigits_div_pow_eq_ofDigits_drop r (by omega : 0 < b) counts hcount,
    List.drop_eq_getElem_cons hrC,Nat.ofDigits_cons,Nat.add_mul_mod_self_left]
  have hc : counts[r] = xs.count r := by simp [counts]
  rw [hc,Nat.mod_eq_of_lt (List.count_le_length.trans_lt hlen)]

def orbitResidues (r : HeadRow) : List ℕ :=
  (List.range r.period).map fun j => 2^(j+1) % r.modulus

def headCharacter (q a : ℕ) (h : ℤ) : ℂ :=
  crossPhase ((h:ℝ)*((a:ℝ)/q))

theorem character_add (q a : ℕ) (x y : ℤ) :
    headCharacter q a (x+y)=headCharacter q a x*headCharacter q a y := by
  unfold headCharacter
  rw [Int.cast_add,add_mul,crossPhase_add]

theorem character_neg (q a : ℕ) (x : ℤ) :
    headCharacter q a (-x)=conj (headCharacter q a x) := by
  simp only [headCharacter,Int.cast_neg,neg_mul,crossPhase_conj]

theorem character_residue {q : ℕ} (hq : 0<q) (a j : ℕ) :
    headCharacter q a ((j % q:ℕ):ℤ) = headCharacter q a (j:ℤ) := by
  have hqR : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hj : (j:ℝ)=((j % q:ℕ):ℝ)+(q:ℝ)*((j/q:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div j q).symm
  have he : (j:ℝ)*((a:ℝ)/q) =
      ((j % q:ℕ):ℝ)*((a:ℝ)/q)+(((j/q*a:ℕ):ℤ):ℝ) := by
    rw [hj,Int.cast_natCast,Nat.cast_mul]
    field_simp [hqR]
  have hWhole : crossPhase ((j/q*a:ℕ):ℝ)=1 := by
    simpa only [Int.cast_natCast] using crossPhase_int ((j/q*a:ℕ):ℤ)
  simp only [Int.cast_natCast] at he
  simp only [headCharacter,Int.cast_natCast,he,crossPhase_add,hWhole,mul_one]

def negativeResidue (q j : ℕ) : ℕ := (q-j) % q

theorem character_negativeResidue {q : ℕ} (hq : 0<q) (a j : ℕ) (hj : j<q) :
    headCharacter q a (negativeResidue q j : ℤ) = conj (headCharacter q a (j:ℤ)) := by
  rw [negativeResidue,character_residue hq,← character_neg]
  have hqR : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have he : ((q-j:ℕ):ℝ)*((a:ℝ)/q) = -(j:ℝ)*((a:ℝ)/q)+(a:ℝ) := by
    rw [Nat.cast_sub hj.le]
    field_simp [hqR]; ring
  have hWhole : crossPhase (a:ℝ)=1 := by
    simpa only [Int.cast_natCast] using crossPhase_int (a:ℤ)
  simp only [headCharacter,Int.cast_natCast,Int.cast_neg,he,crossPhase_add,hWhole,mul_one]

def orbitSpectrum (q a : ℕ) (O : List ℕ) : ℂ :=
  (O.map fun j : ℕ => headCharacter q a (j:ℤ)).sum

private theorem orbit_spectrum_shift {q : ℕ} (hq : 0<q) (a j : ℕ) (O : List ℕ) :
    orbitSpectrum q a (O.map fun k => (j+k) % q) =
      headCharacter q a (j:ℤ)*orbitSpectrum q a O := by
  induction O with
  | nil => simp [orbitSpectrum]
  | cons k O ih =>
    change headCharacter q a (((j+k) % q:ℕ):ℤ)+
        orbitSpectrum q a (O.map fun k => (j+k) % q) =
      headCharacter q a (j:ℤ)*(headCharacter q a (k:ℤ)+orbitSpectrum q a O)
    rw [character_residue hq,Nat.cast_add,character_add,ih,mul_add]

theorem orbit_spectrum_convolve {q : ℕ} (hq : 0<q) (a : ℕ) (O V : List ℕ) :
    orbitSpectrum q a (words q O V) = orbitSpectrum q a O*orbitSpectrum q a V := by
  induction O with
  | nil => simp [words,orbitSpectrum]
  | cons j O ih =>
    change orbitSpectrum q a ((V.map fun k => (j+k) % q) ++ words q O V) = _
    have happ : orbitSpectrum q a ((V.map fun k => (j+k) % q) ++ words q O V) =
        orbitSpectrum q a (V.map fun k => (j+k) % q)+orbitSpectrum q a (words q O V) := by
      simp [orbitSpectrum]
    rw [happ,orbit_spectrum_shift hq,ih]
    simp [orbitSpectrum,add_mul]

theorem orbit_spectrum_conj {q : ℕ} (hq : 0<q) (a : ℕ) (O : List ℕ)
    (hO : ∀ t∈O,t<q) :
    orbitSpectrum q a (O.map (negativeResidue q)) = conj (orbitSpectrum q a O) := by
  induction O with
  | nil => simp [orbitSpectrum]
  | cons j O ih =>
    have hj := hO j (by simp)
    have htail : ∀ t∈O, t<q := fun t ht => hO t (List.mem_cons_of_mem _ ht)
    change headCharacter q a (negativeResidue q j:ℤ)+
      orbitSpectrum q a (O.map (negativeResidue q)) =
      conj (headCharacter q a (j:ℤ) + orbitSpectrum q a O)
    rw [character_negativeResidue hq a j hj,ih htail,map_add]

theorem count_spectrum_eq {q : ℕ} (a : ℕ) (O : List ℕ) (hO : ∀ j∈O,j<q) :
    (∑ j ∈ range q, (O.count j:ℂ)*headCharacter q a (j:ℤ)) = orbitSpectrum q a O := by
  induction O with
  | nil => simp [orbitSpectrum]
  | cons j O ih =>
    have hj : j∈range q := mem_range.mpr (hO j (by simp))
    have htail : ∀ t∈O, t<q := fun t ht => hO t (List.mem_cons_of_mem _ ht)
    have hc (i : ℕ) : ((j::O).count i:ℂ) =
        (O.count i:ℂ)+if i=j then 1 else 0 := by
      by_cases hi : i=j
      · simp [hi]
      · rw [List.count_cons_of_ne (Ne.symm hi)]
        simp [hi]
    have hsum : (∑ i ∈ range q, (if i=j then (1:ℂ) else 0)*headCharacter q a (i:ℤ)) =
        headCharacter q a (j:ℤ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · exact fun h => False.elim (h hj)
    simp only [hc,add_mul,Finset.sum_add_distrib,hsum,ih htail]
    change _ = headCharacter q a (j:ℤ)+orbitSpectrum q a O
    exact add_comm _ _

def orbitMean (r : HeadRow) (a : ℕ) : ℂ :=
  orbitSpectrum r.modulus a (orbitResidues r)/(r.period:ℂ)

private theorem sum_listRange {R : Type*} [AddCommMonoid R] (f : ℕ→R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j∈range n,f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]
    simp

theorem orbitMean_as_finite_average (r : HeadRow) (hq : 0<r.modulus) (a : ℕ) :
    orbitMean r a =
      (∑ j∈range r.period, crossPhase ((2:ℝ)^(j+1)*((a:ℝ)/r.modulus)))/(r.period:ℂ) := by
  unfold orbitMean orbitSpectrum orbitResidues
  rw [List.map_map,sum_listRange]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  rw [character_residue hq]
  simp [headCharacter]

end GoldbachLiLiuPackedHead

namespace GoldbachLinnikTriple

theorem norm_sq_add_le_weighted (η : ℝ) (hη : 0 < η) (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ (1 + η) * ‖u‖ ^ 2 + (1 + 1 / η) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (1 + η) * ‖u‖ ^ 2 + (1 + 1 / η) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 =
      (η * ‖u‖ - ‖v‖) ^ 2 / η := by
    field_simp [hη.ne']
    ring
  have hnn : 0 ≤ (η * ‖u‖ - ‖v‖) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  linarith

theorem wave_continuous (N : ℕ) (w : ℕ → ℝ) :
    Continuous (GoldbachLiLiuFourier.wave N w) := by
  unfold GoldbachLiLiuFourier.wave GoldbachLiLiuFourier.phase
  fun_prop

theorem maxDenominator_bounds_local (q : ℕ) :
    q ≤ GoldbachLiLiuThirdArc.maxDenominator q ∧
      GoldbachLiLiuThirdArc.maxDenominator q ≤ 3 * q := by
  unfold GoldbachLiLiuThirdArc.maxDenominator
  split_ifs <;> omega

end GoldbachLinnikTriple

namespace Goldbach.eW

def jw:ℝ:=9999/10000

end Goldbach.eW
