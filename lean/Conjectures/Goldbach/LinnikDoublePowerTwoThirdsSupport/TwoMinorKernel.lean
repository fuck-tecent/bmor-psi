import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMaskLemmas
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicModels
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.MinorScalarBounds
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

/- TwoMinorKernel -/
section

/-!
A minor-arc estimate for translated geometric kernels. We use the dyadic
majorant of kronos-00 (LinnikK3GrhOutsideL2Mass.DyadicWindow) and the
stepped estimates from BlueLinnikSubpowerTripleVariance.ArcSteps.
The coprimality expansion is adapted from its ArcLocal section and
the totient comparison from BlueLinnikSubpowerTripleVariance.SievePair.
-/

namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Interval
noncomputable section

private lemma integrable_subline {S : Set ℝ} (hs : S ⊆ line) {f : ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn f S :=
  hf.integrableOn_Icc.mono_set (hs.trans Set.Ioc_subset_Icc_self)

private lemma bcont (k h : ℕ) : Continuous (fun x : ℝ => B k ((h:ℝ)*x)) :=
  (continuous_B k).comp (continuous_const.mul continuous_id')

private lemma multiples_sum {R : Type} [AddCommMonoid R] (N h : ℕ)
    (hh : 0 < h) (f : ℕ → R) :
    (∑ n ∈ (Icc 1 N).filter (h ∣ ·), f n) =
      ∑ i ∈ range (N / h), f ((i+1)*h) := by
  symm
  refine sum_nbij' (fun i => (i+1)*h) (fun n => n / h - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) hh,
      (Nat.le_div_iff_mul_le hh).mp (mem_range.mp hi)⟩, dvd_mul_left _ _⟩
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn,hN⟩ := mem_Icc.mp hn
    have h1 : 1 ≤ n / h := (Nat.le_div_iff_mul_le hh).mpr (by
      simpa only [one_mul] using Nat.le_of_dvd hn hd)
    have h2 := Nat.div_le_div_right (c := h) hN
    exact mem_range.mpr (by omega)
  · intro i _
    rw [Nat.mul_div_cancel _ hh, Nat.add_sub_cancel]
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have h1 : 1 ≤ n / h := (Nat.le_div_iff_mul_le hh).mpr (by
      simpa only [one_mul] using Nat.le_of_dvd (mem_Icc.mp hn).1 hd)
    rw [Nat.sub_add_cancel h1, Nat.div_mul_cancel hd]
  · intro i _
    rfl

private lemma multiples_phase (N h : ℕ) (hh : 0 < h) (x : ℝ) :
    (∑ n ∈ (Icc 1 N).filter (h ∣ ·), phase ((n:ℝ)*x)) =
      B (N / h) ((h:ℝ)*x) * phase ((h:ℝ)*x) := by
  rw [multiples_sum N h hh, B_eq_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← phase_add]
  congr 1
  push_cast
  ring

private lemma B_square (k h : ℕ) (hh : 0 < h) :
    (∫ x in line, ‖B k ((h:ℝ)*x)‖ ^ 2) = k := by
  let f : ℕ → ℝ := fun n => if h ∣ n then 1 else 0
  have hF (x : ℝ) : ‖sharpSum (k*h) f x‖ = ‖B k ((h:ℝ)*x)‖ := by
    simp only [sharpSum, f, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, ite_mul, one_mul, zero_mul, ← sum_filter]
    rw [multiples_phase _ h hh, Nat.mul_div_cancel _ hh, norm_mul, norm_phase, mul_one]
  have he := parseval 2 (k*h) f
  rw [mass, mean, energy] at he
  simp only [hF, f, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter,
    multiples_sum _ h hh, Nat.mul_div_cancel _ hh, sum_const, card_range,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat, div_self (by norm_num : (2:ℝ) ≠ 0),
    one_mul] at he
  exact he.symm

private lemma B_norm {k N h : ℕ} (hk : 0 < k) (hN : k ≤ N) (hh : 0 < h) :
    (∫ x in line, ‖B k ((h:ℝ)*x)‖) ≤ 64 * logScale N := by
  let I := range (Nat.log 2 k + 1)
  let F (i : ℕ) (x : ℝ) := ‖B (2^i) ((h:ℝ)*x)‖^2 / ((2^i:ℕ):ℝ)
  have hF (i : ℕ) (_ : i ∈ I) : IntegrableOn (F i) line := by
    exact integrable_subline (Set.Subset.refl _) (((bcont _ _).norm.pow 2).div_const _)
  have hI (i : ℕ) : (∫ x in line, F i x) = 1 := by
    unfold F
    rw [integral_div, B_square _ _ hh, div_self (by positivity)]
  calc
    _ ≤ ∫ x in line, 32 * ∑ i ∈ I, F i x := by
      exact setIntegral_mono
        (integrable_subline (Set.Subset.refl _) (bcont k h).norm)
        ((integrable_finsetSum I hF).const_mul _) (fun x => dyadic_majorant k hk _)
    _ = 32 * ((Nat.log 2 k:ℝ) + 1) := by
      rw [integral_const_mul, integral_finsetSum I hF]
      simp [hI, I]
    _ ≤ _ := by
      have hlog : (Nat.log 2 k:ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right hN
      linarith only [hlog, count_dyadic_le (hk.trans_le hN)]

private lemma B_far {N : ℕ} (hN : 0 < N) {t : ℝ} (hf : 1/Real.sqrt N < distZ t)
    (k : ℕ) : ‖B k t‖ ≤ Real.sqrt N := by
  have hs : 0 < Real.sqrt N := by positivity
  have he : distZ t = LinnikK3Outside.MinorScalar.RealPhase.integerDistance t := by
    rw [distZ, UnitAddCircle.norm_eq]
    rfl
  have hu := LinnikK3Outside.MinorScalar.RealPhase.norm_sum_phase_le_envelope t k
  have hp (u : ℝ) : LinnikK3Outside.MinorScalar.RealPhase.phase u = phase u := by
    unfold LinnikK3Outside.MinorScalar.RealPhase.phase phase
    rw [mul_comm Complex.I]
  simp only [hp, ← B_eq_sum, LinnikK3Outside.MinorScalar.RealPhase.envelope, ← he] at hu
  have ht : 0 < distZ t := lt_trans (by positivity) hf
  rw [ite_eq_right ht.ne'] at hu
  refine (hu.trans (min_le_right _ _)).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < 2 * distZ t)]
  linarith only [(div_lt_iff₀ hs).mp hf]

private lemma length_large {N h : ℕ} (hN : 0 < N) (hh : cutoff N < h) :
    ((N / h : ℕ) : ℝ) ≤ (N:ℝ)^(0.501:ℝ) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by positivity
  have hlarge : (N:ℝ)^expo < h := lt_of_not_ge fun hle => hh.not_ge (Nat.le_floor hle)
  refine (Nat.cast_div_le (m := N) (n := h)).trans ?_
  calc
    _ ≤ (N:ℝ)/(N:ℝ)^expo := div_le_div_of_nonneg_left (by positivity) (by positivity) hlarge.le
    _ = (N:ℝ)^(1-expo) := by rw [Real.rpow_sub hpos, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [expo])

private lemma small_price {N : ℕ} (hN : 0 < N) :
    Real.sqrt N * (64 * logScale N) ≤ 128128 * (N:ℝ)^(0.501:ℝ) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.001)
  have h3 := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) N) (by norm_num : (0:ℝ) < 0.001)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.001)] at h3
  have h4 : 64 * logScale N ≤ 128128 * (N:ℝ)^(0.001:ℝ) := by
    linarith only [h2, h3, logScale_le hN]
  refine (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, show (0.501:ℝ) = (1 / 2 : ℝ) + 0.001 by norm_num,
    Real.rpow_add (by positivity : (0:ℝ) < N)]
  ring

private lemma B_minor {N h : ℕ} (hN : 0 < N) (hh : 0 < h) (hl : h ≤ N)
    {S : Set ℝ} (hs : S ⊆ line) (hm : MeasurableSet S)
    (hf : h ≤ cutoff N → ∀ x ∈ S, 1 / Real.sqrt N < distZ ((h:ℝ)*x)) :
    (∫ x in S, ‖B (N / h) ((h:ℝ)*x)‖^2) ≤ 128128 * (N:ℝ)^(0.501:ℝ) := by
  have hb := (bcont (N / h) h).norm
  by_cases hsmall : h ≤ cutoff N
  · have hk : 0 < N / h := (Nat.le_div_iff_mul_le (x := 1) hh).mpr (by simpa only [one_mul] using hl)
    calc
      _ ≤ ∫ x in S, Real.sqrt N * ‖B (N / h) ((h:ℝ)*x)‖ := by
        refine setIntegral_mono_on (integrable_subline hs (hb.pow 2))
          (integrable_subline hs (continuous_const.mul hb)) hm ?_
        intro x hx
        rw [sq]
        exact mul_le_mul_of_nonneg_right (B_far hN (hf hsmall x hx) _) (norm_nonneg _)
      _ ≤ Real.sqrt N * (64 * logScale N) := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (setIntegral_mono_set (integrable_subline (Set.Subset.refl _) hb)
          (ae_of_all _ fun x => norm_nonneg _) (ae_of_all _ hs)).trans
            (B_norm hk (Nat.div_le_self _ _) hh)
      _ ≤ _ := small_price hN
  · refine (setIntegral_mono_set (integrable_subline (Set.Subset.refl _) (hb.pow 2))
      (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hs)).trans ?_
    simp only [Pi.pow_apply]
    rw [B_square _ _ hh]
    exact (length_large hN (lt_of_not_ge hsmall)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

private lemma ratio_le_card {n : ℕ} (hn : 0 < n) :
    (n:ℝ) / n.totient ≤ (n.divisors.card:ℝ) := by
  have ht := Nat.totient_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  have h : n ≤ n.divisors.card * n.totient := calc
    _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      exact sum_le_sum fun d hd =>
        Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, smul_eq_mul]
  exact_mod_cast h

private lemma model_divisors {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (model d n : ℂ) = ((d:ℂ) / d.totient) *
      ∑ h ∈ d.divisors, if h ∣ n then (ArithmeticFunction.moebius h : ℂ) else 0 := by
  have hg := Nat.gcd_pos_of_pos_right n hd
  have hs : d.divisors.filter (· ∣ n) = (n.gcd d).divisors := by
    ext h
    simp [Nat.mem_divisors, hd.ne', hg.ne', Nat.dvd_gcd_iff, and_comm]
  have hm := congrArg (fun f : ArithmeticFunction ℤ => f (n.gcd d))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  rw [← sum_filter, hs, ← Int.cast_sum, hm]
  by_cases he : n.gcd d = 1 <;> simp [model, Nat.coprime_iff_gcd_eq_one, he]

private lemma model_decomp (N : ℕ) {d : ℕ} (hd : 0 < d) (x : ℝ) :
    sharpSum N (model d) x = ((d:ℂ) / d.totient) *
      ∑ h ∈ d.divisors, (ArithmeticFunction.moebius h:ℂ) *
        (B (N / h) ((h:ℝ)*x) * phase ((h:ℝ)*x)) := by
  simp only [sharpSum, model_divisors hd, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun h hmem => ?_
  have hh := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hmem) hd
  simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum, multiples_phase _ _ hh]

private lemma model_kernel_le (N : ℕ) {d : ℕ} (hd : 0 < d) (x : ℝ) :
    ‖sharpSum N (model d) x‖ ^ 2 ≤ (d.divisors.card:ℝ)^3 *
      ∑ h ∈ d.divisors, ‖B (N / h) ((h:ℝ)*x)‖ ^ 2 := by
  let f (h : ℕ) := ‖B (N / h) ((h:ℝ)*x)‖
  have hCS : (∑ h ∈ d.divisors, f h) ^ 2 ≤
      (d.divisors.card:ℝ) * ∑ h ∈ d.divisors, f h ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq d.divisors (fun _ => (1:ℝ)) f
  have hmain : ‖sharpSum N (model d) x‖ ≤ (d.divisors.card:ℝ) * ∑ h ∈ d.divisors, f h := by
    rw [model_decomp _ hd, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    refine mul_le_mul (ratio_le_card hd) ((norm_sum_le _ _).trans ?_)
      (norm_nonneg _) (by positivity)
    refine sum_le_sum fun h _ => ?_
    rw [norm_mul, norm_mul, norm_phase, mul_one]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (pow_le_pow_left₀ (norm_nonneg _) hmain 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hCS (sq_nonneg _)).trans_eq ?_
  unfold f
  ring

private lemma model_minor {N H d : ℕ} (hH : 0 < H) (hd : 0 < d) (hle : d ≤ N) :
    (∫ x in minor H N, ‖sharpSum N (model d) x‖^2) ≤
      (d.divisors.card:ℝ)^4 * (128128 * (N:ℝ)^(0.501:ℝ)) := by
  have hN := hd.trans_le hle
  have hs := minor_subset H N
  let F (h : ℕ) (x : ℝ) := ‖B (N / h) ((h:ℝ)*x)‖^2
  have hF (h : ℕ) (_ : h ∈ d.divisors) : IntegrableOn (F h) (minor H N) :=
    integrable_subline hs ((bcont _ _).norm.pow 2)
  calc
    _ ≤ ∫ x in minor H N, (d.divisors.card:ℝ)^3 * ∑ h ∈ d.divisors, F h x :=
      setIntegral_mono (integrable_subline hs ((continuous_sharpSum _ _).norm.pow 2))
        ((integrable_finsetSum _ hF).const_mul _) (model_kernel_le N hd)
    _ ≤ (d.divisors.card:ℝ)^3 * ∑ _h ∈ d.divisors, 128128 * (N:ℝ)^(0.501:ℝ) := by
      rw [integral_const_mul, integral_finsetSum _ hF]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun h hm => ?_) (by positivity)
      have hdiv := Nat.dvd_of_mem_divisors hm
      have hh := Nat.pos_of_dvd_of_pos hdiv hd
      exact B_minor hN hh ((Nat.le_of_dvd hd hdiv).trans hle) hs (measurableSet_minor _ _)
        fun hcut _ hx => far_one _ hH hx.2 (mem_Icc.mpr ⟨hh, hcut⟩)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private lemma model_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ H N d : ℕ, 0 < H → 0 < d → d ≤ N →
      (∫ x in minor H N, ‖sharpSum N (model d) x‖^2) ≤ C * (N:ℝ)^(0.51:ℝ) := by
  obtain ⟨D, hD, hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.002 (by norm_num)
  refine ⟨D^4 * 128128, by positivity, ?_⟩
  intro H N d hH hd hle
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hd.trans_le hle
  have hn : (0:ℝ) < N := zero_lt_one.trans_le hN
  have hb : (d.divisors.card:ℝ) ≤ D * (N:ℝ)^(0.002:ℝ) :=
    (hτ d hd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by norm_num))
      (zero_le_one.trans hD))
  refine (model_minor hH hd hle).trans ?_
  calc
    _ ≤ (D * (N:ℝ)^(0.002:ℝ))^4 * (128128 * (N:ℝ)^(0.501:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 4) (by positivity)
    _ = (D^4 * 128128) * (N:ℝ)^((0.002:ℝ) * (4:ℕ) + 0.501) := by
      rw [Real.rpow_add hn, Real.rpow_mul_natCast hn.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)

private lemma residual_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ N d Z : ℕ, 0 < d → 0 < Z → d * Z ≤ N →
      (∫ x in line, ‖E N d x‖^2 * ‖B Z ((d:ℝ)*x)‖) ≤ C * ((N:ℝ) * logScale N ^ 6) := by
  obtain ⟨C, hC, hv⟩ := stepped_variance (New.zeros_on_line New.grh)
  refine ⟨256 * C, by positivity, ?_⟩
  intro N d Z hd hz h
  have hN := (Nat.mul_pos hd hz).trans_le h
  have hL := one_le_logScale hN
  have hZ : Z ≤ N := (Nat.le_mul_of_pos_left Z hd).trans h
  have hb : (Nat.log 2 Z:ℝ)+1 ≤ 2 * logScale N := by
    have hlog : (Nat.log 2 Z:ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right hZ
    linarith only [hlog, count_dyadic_le hN]
  have hc : Continuous (E N d) := continuous_sharpSum _ _
  have hv' (m : ℕ) (hm : 0 < m) (hmz : m ≤ Z) :
      (∫ x in (0:ℝ)..1, ‖E N d x * B m (-(d:ℝ)*x)‖^2) ≤
        (C * (N:ℝ) * logScale N ^ 5) * m :=
    (hv N d m hd hm ((Nat.mul_le_mul_left d hmz).trans h)).trans_eq (by ring)
  have hu := dyadic_transfer Z hz d (E N d) (E N d) hc hc Set.univ MeasurableSet.univ
    (fun x _ => le_mul_of_one_le_left (norm_nonneg _) (by norm_num)) _ hv'
  rw [Set.indicator_univ, intervalIntegral.integral_of_le zero_le_one] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))

private lemma SΛ_sq (N d : ℕ) (x : ℝ) :
    ‖SΛ N x‖^2 ≤ 2 * ‖E N d x‖^2 + 2 * ‖sharpSum N (model d) x‖^2 := by
  have he : E N d x = SΛ N x - sharpSum N (model d) x := by
    simp only [E, SΛ, sharpSum, errorCoeff, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  have hh := norm_add_le (E N d x) (sharpSum N (model d) x)
  rw [show E N d x + sharpSum N (model d) x = SΛ N x by rw [he, sub_add_cancel] ] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  nlinarith only [sq_nonneg (‖E N d x‖ - ‖sharpSum N (model d) x‖)]

private lemma base_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ H N d Z : ℕ, 0 < H → 0 < d → 0 < Z → d * Z ≤ N →
      (∫ x in minor H N, ‖SΛ N x‖^2 * ‖B Z ((d:ℝ)*x)‖) ≤
        C * ((N:ℝ) * logScale N ^ 6 + (Z:ℝ)*(N:ℝ)^(0.51:ℝ)) := by
  obtain ⟨C, hC, hE⟩ := residual_kernel
  obtain ⟨D, hD, hv⟩ := model_uniform
  refine ⟨2 * C + 2 * D, by positivity, ?_⟩
  intro H N d Z hH hd hZ h
  have hdN := (Nat.le_mul_of_pos_right d hZ).trans h
  have hs := minor_subset H N
  have hc : Continuous (SΛ N) := continuous_sharpSum _ _
  have he : Continuous (E N d) := continuous_sharpSum _ _
  have hc' : Continuous (fun x : ℝ => ‖E N d x‖^2 * ‖B Z ((d:ℝ)*x)‖) :=
    (he.norm.pow 2).mul (bcont Z d).norm
  have hei := integrable_subline (Set.Subset.refl _) hc'
  have hmi : IntegrableOn (fun x => ‖sharpSum N (model d) x‖^2) (minor H N) :=
    integrable_subline hs ((continuous_sharpSum N (model d)).norm.pow 2)
  have hEi := (setIntegral_mono_set hei (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ hs)).trans (hE N d Z hd hZ h)
  calc
    _ ≤ ∫ x in minor H N, 2 * (‖E N d x‖^2 * ‖B Z ((d:ℝ)*x)‖) +
        (2 * (Z:ℝ)) * ‖sharpSum N (model d) x‖^2 := by
      refine setIntegral_mono (integrable_subline hs ((hc.norm.pow 2).mul (bcont Z d).norm))
        (((hei.mono_set hs).const_mul 2).add (hmi.const_mul _)) ?_
      intro x
      refine (mul_le_mul_of_nonneg_right (SΛ_sq N d x) (norm_nonneg _)).trans ?_
      rw [add_mul, mul_assoc]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (norm_B_le Z _) (by positivity)).trans_eq
        (by ring))
    _ ≤ 2 * (C * ((N:ℝ) * logScale N ^ 6)) +
        (2 * (Z:ℝ)) * (D * (N:ℝ)^(0.51:ℝ)) := by
      rw [integral_add ((hei.mono_set hs).const_mul 2) (hmi.const_mul (2 * (Z:ℝ))),
        integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hEi (by norm_num))
        (mul_le_mul_of_nonneg_left (hv H N d hH hd hdN) (by positivity))
    _ ≤ _ := by
      nlinarith only [show 0 ≤ D * ((N:ℝ) * logScale N ^ 6) by positivity,
        show 0 ≤ C * ((Z:ℝ) * (N:ℝ)^(0.51:ℝ)) by positivity]

private lemma B_add (a b : ℕ) (x : ℝ) :
    B (a+b) x = B a x + phase x ^ a * B b x := by
  unfold B
  rw [sum_range_add]
  simp only [pow_add, mul_sum]

private lemma phase_nat (h : ℕ) (x : ℝ) : phase ((h:ℝ)*x) = phase x ^ h := by
  induction h with
  | zero => simp [phase]
  | succ h ih =>
    rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

private lemma B_block (H k : ℕ) (y : ℝ) :
    B (H*k) y = B H y * B k ((H:ℝ)*y) := by
  induction k with
  | zero => simp [B]
  | succ k ih =>
    rw [Nat.mul_succ, B_add, ih, B_add k 1, phase_nat, ← pow_mul,
      show B 1 ((H:ℝ)*y) = 1 by simp [B] ]
    ring

private lemma phase_integer (z : ℤ) : phase z = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

private lemma B_integer (u : ℝ) (j : ℤ) (k : ℕ) : B k (u+j) = B k u := by
  simp [B, phase_add, phase_integer]

private lemma B_translate {H : ℕ} (hH : 0 < H) (Z r : ℕ) (j : ℤ) (x : ℝ) :
    ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖ ≤
      (H:ℝ) * (1 + ‖B (Z / H) (((H*r : ℕ):ℝ)*x)‖) := by
  let y := (r:ℝ)*(x+(j:ℝ)/H)
  have hy : (H:ℝ) * y = ((H*r:ℕ):ℝ) * x + (((r:ℤ)*j:ℤ):ℝ) := by
    unfold y
    push_cast
    field_simp
  have hh : B Z y = B H y * B (Z/H) (((H*r:ℕ):ℝ)*x) +
      phase y ^ (H*(Z/H)) * B (Z % H) y := by
    conv_lhs => rw [← Nat.div_add_mod Z H]
    rw [B_add, B_block, hy, B_integer]
  change ‖B Z y‖ ≤ _
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_phase, one_pow, one_mul]
  have hrest := (norm_B_le (Z % H) y).trans
    (Nat.cast_le.mpr (Nat.mod_lt Z hH).le)
  refine (add_le_add (mul_le_mul_of_nonneg_right (norm_B_le H _) (norm_nonneg _))
    hrest).trans_eq ?_
  ring

/-- Grouping into blocks of length H removes any rational translation j/H,
leaving a short remainder controlled by the length-one kernel. -/
theorem minor_kernel (H : ℕ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r Z : ℕ, 0 < r → 0 < Z → r * Z ≤ N → ∀ j : ℤ,
      (∫ x in minor H N, ‖SΛ N x‖^2 * ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖) ≤
        C * ((N:ℝ) * logScale N ^ 6 + (Z:ℝ)*(N:ℝ)^(0.51:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := base_kernel
  refine ⟨(H:ℝ)*(2*C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro r Z hr hZ hle j
  let R := (N:ℝ)*logScale N^6 + (Z:ℝ)*(N:ℝ)^(0.51:ℝ)
  have hs := minor_subset H N
  have hc : Continuous (SΛ N) := continuous_sharpSum _ _
  have hU (d k : ℕ) (hd : 0 < d) (hk : k ≤ Z) (hkN : d*k ≤ N) :
      (∫ x in minor H N, ‖SΛ N x‖^2 * ‖B k ((d:ℝ)*x)‖) ≤ C * R := by
    by_cases h0 : k = 0
    · subst k
      simp only [B, range_zero, sum_empty, norm_zero, mul_zero, integral_zero]
      unfold R
      positivity
    refine (hb H N d k hH hd (Nat.pos_of_ne_zero h0) hkN).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk) (by positivity))) hC.le
  have h0 : (∫ x in minor H N, ‖SΛ N x‖^2) ≤ C * R := by
    simpa [B] using hU 1 1 (by decide) hZ (by simpa using hN)
  have hk : H*r*(Z/H) ≤ N := by
    rw [mul_comm H r, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans hle
  have h1 := hU (H*r) (Z/H) (Nat.mul_pos hH hr) (Nat.div_le_self _ _) hk
  have hi : IntegrableOn (fun x => ‖SΛ N x‖^2) (minor H N) :=
    integrable_subline hs (hc.norm.pow 2)
  have hi' : IntegrableOn (fun x => ‖SΛ N x‖^2 * ‖B (Z/H) (((H*r:ℕ):ℝ)*x)‖)
      (minor H N) := integrable_subline hs ((hc.norm.pow 2).mul (bcont _ _).norm)
  calc
    _ ≤ ∫ x in minor H N, (H:ℝ)*(‖SΛ N x‖^2 +
        ‖SΛ N x‖^2 * ‖B (Z/H) (((H*r:ℕ):ℝ)*x)‖) := by
      have hbc : Continuous (fun x : ℝ => B Z ((r:ℝ)*(x+(j:ℝ)/H))) :=
        (continuous_B Z).comp (by fun_prop : Continuous (fun x : ℝ => (r:ℝ)*(x+(j:ℝ)/H)))
      refine setIntegral_mono (integrable_subline hs ((hc.norm.pow 2).mul hbc.norm))
        ((hi.add hi').const_mul _) ?_
      intro x
      exact (mul_le_mul_of_nonneg_left (B_translate hH Z r j x)
        (sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi hi']
      refine (mul_le_mul_of_nonneg_left (add_le_add h0 h1) (Nat.cast_nonneg H)).trans_eq ?_
      unfold R
      ring

end
end Lin2

end
