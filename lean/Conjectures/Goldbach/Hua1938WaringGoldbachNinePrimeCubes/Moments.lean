import Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes.MinorArcs
import Conjectures.Goldbach.Hua1938LemmaWeylExponentialSumMoments
import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor.WaringFourierInversion

open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory
open Filter
open scoped Topology

namespace NinePrimeCubes

noncomputable section

private def tuples (s P : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset (fun _ => Icc 1 P)

private def cubeTotal {s : ℕ} (x : Fin s → ℕ) : ℕ := ∑ i, x i ^ 3

private def tupleWeight {s : ℕ} (w : ℕ → ℝ) (x : Fin s → ℕ) : ℝ := ∏ i, w (x i)

private theorem weightedSum_pow (s P : ℕ) (w : ℕ → ℝ) (α : ℝ) :
    weightedSum P w α ^ s =
      ∑ x ∈ tuples s P, (tupleWeight w x : ℂ) * phase (α * (cubeTotal x : ℝ)) := by
  classical
  calc
    _ = ∏ _i : Fin s, weightedSum P w α := by simp
    _ = ∑ x ∈ tuples s P, ∏ i : Fin s, (w (x i) : ℂ) * phase (α * (x i : ℝ) ^ 3) := by
      exact Finset.prod_univ_sum (fun _ : Fin s => Icc 1 P)
        (fun _ n => (w n : ℂ) * phase (α * (n : ℝ) ^ 3))
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib, tupleWeight, Complex.ofReal_prod, cubeTotal, Nat.cast_sum,
        Finset.mul_sum]
      simp only [Nat.cast_pow, phase_eq_e, e_sum]

private theorem weightedSum_moment_expand (s P : ℕ) (w : ℕ → ℝ) (α : ℝ) :
    ((‖weightedSum P w α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ x ∈ tuples s P, ∑ y ∈ tuples s P,
        (↑(tupleWeight w x * tupleWeight w y) : ℂ) *
          (phase (α * (cubeTotal x : ℝ)) * phase (-α * (cubeTotal y : ℝ))) := by
  let z := weightedSum P w α ^ s
  have hnorm : ((‖weightedSum P w α‖ ^ (2 * s) : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖z‖ = ‖weightedSum P w α‖ ^ s
      from norm_pow _ _, ← pow_mul, mul_comm s]
  rw [hnorm]
  dsimp only [z]
  rw [weightedSum_pow, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [← Complex.star_def, star_phase, neg_mul]
  ring

private theorem weightedSum_moment_identity (s P : ℕ) (w : ℕ → ℝ) (a : ℝ) :
    (∫ α in a..(a + 1), ‖weightedSum P w α‖ ^ (2 * s)) =
      ∑ x ∈ tuples s P, ∑ y ∈ tuples s P,
        if cubeTotal x = cubeTotal y then tupleWeight w x * tupleWeight w y else 0 := by
  classical
  let g (x y : Fin s → ℕ) (α : ℝ) :=
    (↑(tupleWeight w x * tupleWeight w y) : ℂ) *
      (phase (α * (cubeTotal x : ℝ)) * phase (-α * (cubeTotal y : ℝ)))
  have hg (x y : Fin s → ℕ) : Continuous (g x y) := by
    dsimp only [g]
    exact continuous_const.mul ((continuous_phase.comp (by fun_prop)).mul
      (continuous_phase.comp (by fun_prop)))
  have hEq : ((∫ α in a..(a + 1), ‖weightedSum P w α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ x ∈ tuples s P, ∑ y ∈ tuples s P,
        if cubeTotal x = cubeTotal y then (↑(tupleWeight w x * tupleWeight w y) : ℂ) else 0 := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr (fun α _ => weightedSum_moment_expand s P w α)]
    change (∫ α in a..(a + 1), ∑ x ∈ tuples s P, ∑ y ∈ tuples s P, g x y α) = _
    rw [intervalIntegral.integral_finsetSum fun x _ =>
      (continuous_finsetSum _ fun y _ => hg x y).intervalIntegrable a (a + 1)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum fun y _ => (hg x y).intervalIntegrable a (a + 1)]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul]
    simp only [phase_eq_e, intervalIntegral_e_mul_nat_sub_shift, mul_ite, mul_one, mul_zero]
  simpa only [Complex.re_sum, Complex.ofReal_re, apply_ite Complex.re, Complex.zero_re] using
    congrArg Complex.re hEq

/-- For nonnegative bounded weights the even moment is bounded by its unweighted counterpart. -/
theorem weightedSum_moment_le (s P : ℕ) (w : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ n ∈ Icc 1 P, 0 ≤ w n ∧ w n ≤ L) (a : ℝ) :
    (∫ α in a..(a + 1), ‖weightedSum P w α‖ ^ (2 * s)) ≤
      L ^ (2 * s) * ∫ α in a..(a + 1), ‖weightedSum P (fun _ => 1) α‖ ^ (2 * s) := by
  classical
  rw [weightedSum_moment_identity, weightedSum_moment_identity, Finset.mul_sum]
  have hweight (x : Fin s → ℕ) (hx : x ∈ tuples s P) :
      0 ≤ tupleWeight w x ∧ tupleWeight w x ≤ L ^ s := by
    have hb i := hw (x i) (Fintype.mem_piFinset.mp hx i)
    refine ⟨Finset.prod_nonneg fun i _ => (hb i).1, ?_⟩
    calc
      _ ≤ ∏ _i : Fin s, L := Finset.prod_le_prod₀ (fun i _ => (hb i).1) (fun i _ => (hb i).2)
      _ = _ := by simp
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases he : cubeTotal x = cubeTotal y
  · simp only [ite_eq_left he, mul_one, show
      tupleWeight (fun _ => 1) x = 1 by simp [tupleWeight], show
      tupleWeight (fun _ => 1) y = 1 by simp [tupleWeight]]
    change tupleWeight w x * tupleWeight w y ≤ L ^ (2 * s)
    rw [mul_comm (2 : ℕ), pow_mul, pow_two]
    exact mul_le_mul (hweight x hx).2 (hweight y hy).2 (hweight y hy).1 (pow_nonneg hL _)
  · simp [he]

set_option maxHeartbeats 1000000 in
theorem eighth_moment_primeSum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P → ∀ a : ℝ,
      (∫ α in a..(a + 1), ‖primeSum P α‖ ^ 8) ≤
        C * (Real.log (P : ℝ)) ^ 8 * (P : ℝ) ^ (5 + ε) := by
  obtain ⟨C, hC, hHua⟩ := Conjectures.Goldbach.Hua1938LemmaWeylExponentialSumMoments
    3 3 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun P hP a => ?_⟩
  have hp : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hlog := Real.log_nonneg hp
  have hcomp := weightedSum_moment_le 4 P primeWeight hlog (fun _ => primeWeight_bounds) a
  change (∫ α in a..(a + 1), ‖primeSum P α‖ ^ 8) ≤ _ at hcomp
  refine hcomp.trans ?_
  have hbase : (∫ α in a..(a + 1), ‖weightedSum P (fun _ => 1) α‖ ^ 8) ≤
      C * (P : ℝ) ^ (5 + ε) := by
    change (∫ α in a..(a + 1), ‖weightedSum P (fun _ => 1) α‖ ^ (2 * 4)) ≤ _
    rw [weightedSum_moment_identity, ← weightedSum_moment_identity 4 P (fun _ => 1) 0]
    have h := hHua P hP
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
    simpa only [weightedSum, phase, Complex.ofReal_one, one_mul, zero_add] using
      (show (∫ α in (0 : ℝ)..1, ‖∑ n ∈ Icc 1 P,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α * (n : ℝ) ^ 3 : ℝ))‖ ^ 8) ≤
        C * (P : ℝ) ^ (5 + ε) by norm_num at h ⊢; exact h)
  calc
    _ ≤ (Real.log (P : ℝ)) ^ 8 * (C * (P : ℝ) ^ (5 + ε)) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg hlog _)
    _ = _ := by ring

theorem norm_minorIntegral_le {P N : ℕ} {Q H M : ℝ} (hM : 0 ≤ M)
    (hpoint : ∀ α ∈ minorArcsFixed Q H, ‖primeSum P α‖ ≤ M) :
    ‖∫ α in minorArcsFixed Q H, primeSum P α ^ 9 * phase (-(N : ℝ) * α)‖ ≤
      M * ∫ α in (0 : ℝ)..1, ‖primeSum P α‖ ^ 8 := by
  have h := norm_minorArcIntegralFixed_mul_pow_e_neg_le_of_bound
    (continuous_primeSum P) (continuous_primeSum P) (periodic_weightedSum P primeWeight)
    hM hpoint 9 (N : ℤ)
  have hphase (α : ℝ) : e (-α * ((N : ℤ) : ℝ)) = phase (-(N : ℝ) * α) := by
    rw [phase_eq_e, Int.cast_natCast]
    congr 1
    ring
  simpa only [show 9 - 1 = 8 by decide, hphase, ← pow_succ', show 8 + 1 = 9 by decide] using h

theorem cubic_arc_scales {P : ℕ} (hP : 2 ≤ P) :
    let Q := (P : ℝ) ^ ((1 : ℝ) / 20)
    let H := (P : ℝ) ^ ((59 : ℝ) / 20)
    1 ≤ Q ∧ 2 * Q ^ 2 < H := by
  let x : ℝ := P
  have hx2 : 2 ≤ x := show (2 : ℝ) ≤ (P : ℝ) by exact_mod_cast hP
  have hx1 : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx1
  refine ⟨Real.one_le_rpow hx1.le (by norm_num), ?_⟩
  have h2 : (x ^ ((1 : ℝ) / 20)) ^ 2 = x ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hg : x < x ^ ((57 : ℝ) / 20) := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num)
  calc
    _ = 2 * x ^ ((1 : ℝ) / 10) := by rw [h2]
    _ < x ^ ((57 : ℝ) / 20) * x ^ ((1 : ℝ) / 10) :=
      mul_lt_mul_of_pos_right (hx2.trans_lt hg) (Real.rpow_pos_of_pos hx0 _)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num [x]

theorem minorArcFixed_rat_sep {Q H α : ℝ} (hQ : 1 ≤ Q) (hscale : 2 * Q ^ 2 < H)
    (hα : α ∈ minorArcsFixed Q H) (r : ℚ) (hr : r.den ≤ ⌊Q⌋₊) :
    1 / (2 * H) < |α - (r : ℝ)| := by
  have h2QH : 2 * Q < H := by nlinarith
  have hH : 0 < H := by linarith
  have hhalf : 1 / (2 * H) < 1 / H := by
    exact one_div_lt_one_div_of_lt hH (by linarith)
  have hαbounds := Set.mem_Icc.mp (minorArcsFixed_subset_Icc Q H hα)
  have hrQ : (r.den : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp hr
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  rw [Rat.cast_def]
  by_cases hneg : r.num < 0
  · have hnum : (r.num : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have he : -((r.num : ℝ) / r.den) ≥ 1 / (r.den : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    have hgap : 1 / H + 1 / H ≤ 1 / (r.den : ℝ) := by
      rw [← add_div, div_le_div_iff₀ hH hd]
      linarith
    refine hhalf.trans_le ?_
    exact (show 1 / H ≤ α - (r.num : ℝ) / r.den by linarith [hαbounds.1]).trans (le_abs_self _)
  · have hnum : 0 ≤ r.num := le_of_not_gt hneg
    by_cases hupper : (r.den : ℤ) ≤ r.num
    · have hnumR : (r.den : ℝ) ≤ r.num := by exact_mod_cast hupper
      have hd1 : 1 ≤ (r.num : ℝ) / r.den := (one_le_div hd).mpr hnumR
      refine hhalf.trans_le ?_
      exact (show 1 / H ≤ - (α - (r.num : ℝ) / r.den) by linarith [hαbounds.2]).trans (neg_le_abs _)
    · have hnumLt : r.num < (r.den : ℤ) := lt_of_not_ge hupper
      have hcast := Int.toNat_of_nonneg hnum
      have hnumEq : r.num.toNat = r.num.natAbs := by omega
      have hres : r.num.toNat ∈ coprimeResidues r.den := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        simpa only [hnumEq] using r.reduced
      have hden : r.den ∈ majorArcDenoms Q := mem_Icc.mpr ⟨r.den_pos, hr⟩
      have hdist : 1 / H < |α - (r.num : ℝ) / r.den| := by
        by_contra! he
        exact hα.2 (by
          simp only [majorArcsFixed, Set.mem_iUnion, exists_prop]
          refine ⟨r.den, hden, r.num.toNat, hres, mem_majorArcFixed_iff.mpr ?_⟩
          simpa only [hcast] using he)
      exact hhalf.trans hdist

theorem eventually_power_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (C s : ℝ) :
    ∀ᶠ P : ℕ in atTop, C * (P : ℝ) ^ (s - δ) ≤ ε * (P : ℝ) ^ s := by
  have hpow := (tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun P : ℕ => (P : ℝ)) atTop atTop)
  filter_upwards [hpow.eventually_ge_atTop (C / ε), eventually_ge_atTop (1 : ℕ)] with P hP hP1
  have hP0 : 0 < (P : ℝ) := by exact_mod_cast zero_lt_one.trans_le hP1
  have h := (div_le_iff₀ hε).mp hP
  calc
    _ ≤ ((P : ℝ) ^ δ * ε) * (P : ℝ) ^ (s - δ) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hP0.le _)
    _ = ε * (P : ℝ) ^ s := by
      rw [mul_comm _ ε, mul_assoc, ← Real.rpow_add hP0]
      congr 2
      ring

theorem eventually_minorIntegral_small {Q H : ℕ → ℝ} {C η : ℝ}
    (hC : 0 < C) (hη : 0 < η)
    (hpoint : ∀ᶠ P : ℕ in atTop, ∀ α ∈ minorArcsFixed (Q P) (H P),
      ‖primeSum P α‖ ≤ C * (P : ℝ) ^ (1 - η)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ N : ℕ,
      ‖∫ α in minorArcsFixed (Q P) (H P), primeSum P α ^ 9 * phase (-(N : ℝ) * α)‖ ≤
        ε * (P : ℝ) ^ 6 := by
  obtain ⟨D, hD, hmoment⟩ := eighth_moment_primeSum (show 0 < η / 4 by positivity)
  have hlog := (isLittleO_log_rpow_rpow_atTop 8 (show 0 < η / 4 by positivity)).def
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hpoint, eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop : Tendsto (fun P : ℕ => (P : ℝ)) atTop atTop).eventually hlog,
    eventually_power_le (show 0 < η / 2 by positivity) hε (C * D) 6] with P hpoint hP hlog hsmall N
  have hP1 : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hP0 := zero_lt_one.trans_le hP1
  have hlog' : (Real.log (P : ℝ)) ^ 8 ≤ (P : ℝ) ^ (η / 4) := by
    have hh : ‖(Real.log (P : ℝ)) ^ (8 : ℕ)‖ ≤ (P : ℝ) ^ (η / 4) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlog
      simpa only [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hP0.le _), one_mul] using hlog
    rwa [Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hP1) 8)] at hh
  have hM : 0 ≤ C * (P : ℝ) ^ (1 - η) := by positivity
  refine (norm_minorIntegral_le hM hpoint).trans ?_
  have hmoment0 := hmoment P hP 0
  rw [zero_add] at hmoment0
  refine (mul_le_mul_of_nonneg_left hmoment0 hM).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hD.le)
      (Real.rpow_nonneg hP0.le (5 + η / 4))) hM).trans ?_
  have hscale :
      C * (P : ℝ) ^ (1 - η) * (D * (P : ℝ) ^ (η / 4) * (P : ℝ) ^ (5 + η / 4)) =
        C * D * (P : ℝ) ^ (6 - η / 2) := by
    calc
      _ = C * D * ((P : ℝ) ^ (1 - η) * (P : ℝ) ^ (η / 4) * (P : ℝ) ^ (5 + η / 4)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]
        congr 2
        ring
  rw [hscale]
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsmall
  exact hsmall

theorem cutoff_cube_bounds {N : ℕ} (hN : 1 ≤ N) :
    let P := Nat.nthRoot 3 N + 1
    N < P ^ 3 ∧ P ^ 3 ≤ 8 * N := by
  dsimp only
  have hroot : 1 ≤ Nat.nthRoot 3 N := (Nat.le_nthRoot_iff (by decide)).mpr (by simpa using hN)
  refine ⟨Nat.lt_pow_nthRoot_add_one (by decide) N, ?_⟩
  calc
    (Nat.nthRoot 3 N + 1) ^ 3 ≤ (2 * Nat.nthRoot 3 N) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    _ = 8 * Nat.nthRoot 3 N ^ 3 := by ring
    _ ≤ 8 * N := Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le_iff.2 (Or.inl (by decide)))

theorem truncated_singularIntegral_uniform_lower :
    ∃ c R₀ : ℝ, 0 < c ∧ ∀ R ≥ R₀, ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 1 →
      c ≤ (∫ β in -R..R, waringOscillatoryIntegral 3 β ^ 9 * phase (-β * t)).re := by
  let c₀ := Real.Gamma (1 / 3 + 1) ^ 9 / Real.Gamma 3
  have hc₀ : 0 < c₀ :=
    div_pos (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) _) (Real.Gamma_pos_of_pos (by norm_num))
  have hdensity (t : ℝ) (ht : 1 / 8 ≤ t) (ht' : t ≤ 1) :
      waringSingularIntegral 9 3 t = (↑(c₀ * t ^ 2) : ℂ) := by
    rcases ht'.lt_or_eq with hlt | rfl
    · have h := waringSingularIntegral_eq_density (s := 9) (k := 3)
        (by decide) (by decide) (by linarith : 0 < t) hlt
      norm_num [c₀] at h ⊢
      convert h using 2
    · have h := waringSingularIntegral_one (s := 9) (k := 3) (by decide) (by decide)
      norm_num [c₀] at h ⊢
      exact h
  have htail := tendsto_waringSingularIntegral_tail (s := 9) (k := 3) (by decide) (by decide)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (htail.eventually_lt_const (show 0 < c₀ / 128 by positivity))
  refine ⟨c₀ / 128, max R₁ 0, by positivity, fun R hR t ht ht' => ?_⟩
  have htrunc := norm_waringSingularIntegral_sub_truncation_le (s := 9) (k := 3)
    (by decide) (by decide) ((le_max_right _ _).trans hR) t
  have htailR := hR₁ R ((le_max_left _ _).trans hR)
  have hre := Complex.re_le_norm (waringSingularIntegral 9 3 t -
     ∫ β in -R..R, waringOscillatoryIntegral 3 β ^ 9 * e (-β * t))
  have hr := hre.trans (htrunc.trans htailR.le)
  rw [Complex.sub_re, hdensity t ht ht', Complex.ofReal_re] at hr
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
  have hc := mul_le_mul_of_nonneg_left hsq hc₀.le
  simp only [phase_eq_e]
  linarith

section VaughanBounds

private theorem sum_Icc_eq_sum_range_succ {G : Type*} [AddCommMonoid G] (f : ℕ → G) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i + 1) := by
  rw [range_eq_Ico, sum_Ico_add' f 0 n (c := 1)]
  simp only [Nat.zero_add, Ico_add_one_right_eq_Icc]

/-- Applying an increasing logarithmic weight to a finite sum via its initial sums. -/
theorem norm_sum_log_mul_le {L : ℕ} (hL : 1 ≤ L) {B : ℝ} (g : ℕ → ℂ)
    (h : ∀ j ≤ L, ‖∑ n ∈ Icc 1 j, g n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 L, (Real.log (n : ℝ) : ℂ) * g n‖ ≤ 2 * Real.log L * B := by
  let w (i : ℕ) := Real.log ((i + 1 : ℕ) : ℝ)
  let u (i : ℕ) := g (i + 1)
  let S (j : ℕ) := ∑ i ∈ range j, u i
  have hw : w (L - 1) = Real.log L := by dsimp only [w]; rw [Nat.sub_add_cancel hL]
  have hw0 : w 0 = 0 := by simp [w]
  have hwpos (i : ℕ) : 0 ≤ w (i + 1) - w i := by
    apply sub_nonneg.mpr
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have hS (j : ℕ) (hj : j ≤ L) : ‖S j‖ ≤ B := by
    dsimp only [S, u]
    rw [← sum_Icc_eq_sum_range_succ g]
    exact h j hj
  have hparts : ∑ n ∈ Icc 1 L, (Real.log (n : ℝ) : ℂ) * g n =
      w (L - 1) • S L - ∑ i ∈ range (L - 1), (w (i + 1) - w i) • S (i + 1) := by
    rw [sum_Icc_eq_sum_range_succ]
    exact Finset.sum_range_by_parts w u L
  rw [hparts]
  calc
    _ ≤ Real.log L * B + ∑ i ∈ range (L - 1), (w (i + 1) - w i) * B := by
      refine (norm_sub_le _ _).trans ((add_le_add_left ?_ _).trans (add_le_add_right ?_ _))
      · rw [norm_smul, hw, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg L)]
        exact mul_le_mul_of_nonneg_left (hS L le_rfl) (Real.log_natCast_nonneg L)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwpos i)]
        exact mul_le_mul_of_nonneg_left (hS _ (by have := mem_range.mp hi; omega)) (hwpos i)
    _ = _ := by rw [← sum_mul, sum_range_sub, hw, hw0, sub_zero]; ring

private theorem harmonic_sum_le_log {D P : ℕ} (hD : 1 ≤ D) (hDP : D ≤ P) :
    ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ ≤ 1 + Real.log P := by
  have h := harmonic_le_one_add_log D
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have hlog : Real.log (D : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) (by exact_mod_cast hDP)
  exact h.trans (add_le_add_right hlog _)

/-- Both Type I pieces in the finite Vaughan decomposition, using a uniform bound for initial sums. -/
theorem vaughan_typeI_bounds {P U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVP : U * V ≤ P)
    (g : ℕ → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hrow : ∀ d ∈ Icc 1 (U * V), ∀ L ≤ P / d, ‖∑ k ∈ Icc 1 L, g (d * k)‖ ≤ H / d) :
    ‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * g (d * k)‖ ≤
        2 * Real.log P * H * (1 + Real.log P) ∧
      ‖∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
          ∑ k ∈ Icc 1 (P / m), g (m * k)‖ ≤
        Real.log P * H * (1 + Real.log P) := by
  have hlogP := Real.log_natCast_nonneg P
  have hUP : U ≤ P := (Nat.le_mul_of_pos_right U (by omega)).trans hUVP
  have hUU : U ≤ U * V := Nat.le_mul_of_pos_right U (by omega)
  have hUV : 1 ≤ U * V := hU.trans hUU
  constructor
  · calc
      _ ≤ ∑ d ∈ Icc 1 U, (2 * Real.log P * H) * (d : ℝ)⁻¹ := by
        apply (norm_sum_le _ _).trans
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1, hdU⟩ := mem_Icc.mp hd
        have hdP := hdU.trans hUP
        have hd0 : 0 < d := by omega
        have hL : 1 ≤ P / d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa using hdP)
        have hμ : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
          calc
            _ = |((ArithmeticFunction.moebius d : ℤ) : ℝ)| := by
              simpa only [Complex.ofReal_intCast, Real.norm_eq_abs] using
                (Complex.norm_real ((ArithmeticFunction.moebius d : ℤ) : ℝ))
            _ ≤ _ := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
        have hpart := norm_sum_log_mul_le hL (fun k => g (d * k))
          (hrow d (mem_Icc.mpr ⟨hd1, hdU.trans hUU⟩))
        refine hpart.trans ?_
        have hlog : Real.log ((P / d : ℕ) : ℝ) ≤ Real.log (P : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < P / d)) (by exact_mod_cast Nat.div_le_self P d)
        rw [div_eq_mul_inv]
        calc
          _ ≤ (2 * Real.log P) * (H * (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
          _ = _ := by ring
      _ = (2 * Real.log P * H) * ∑ d ∈ Icc 1 U, (d : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_sum_le_log hU hUP) (by positivity)
  · calc
      _ ≤ ∑ d ∈ Icc 1 (U * V), (Real.log P * H) * (d : ℝ)⁻¹ := by
        apply (norm_sum_le _ _).trans
        refine sum_le_sum fun d hd => ?_
        rw [norm_mul, Complex.norm_real, mul_assoc, ← div_eq_mul_inv]
        refine mul_le_mul ?_ (hrow d hd _ le_rfl) (norm_nonneg _) hlogP
        have hd := mem_Icc.mp hd
        refine (abs_vaughanCoeffA_le _ _ _).trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (by omega : 0 < d)
        · exact_mod_cast hd.2.trans hUVP
      _ = (Real.log P * H) * ∑ d ∈ Icc 1 (U * V), (d : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_sum_le_log hUV hUVP) (by positivity)

set_option maxHeartbeats 1200000 in
/-- A simultaneous Type I bound for all initial sums of length at most `P / d`. -/
theorem cubic_typeI_prefix_of_inner {ζ C : ℝ} (hζ : 0 < ζ) (hζmax : ζ ≤ 1 / 10) (hC : 0 < C)
    (hweyl : ∀ (α W : ℝ) (Q d R T A L : ℕ),
      0 < d → 0 < R → 0 < T → 2 ≤ L → d ^ 3 * T ≤ Q →
      1 / ((d : ℝ)^3 * ((R : ℝ) + 1)) ≤ W →
      (∀ r : ℚ, r.den ≤ Q → W < |α - (r : ℝ)|) →
      ‖∑ n ∈ Icc 1 L, e (α * ((d : ℝ) * ((A : ℝ) + n))^3)‖ ≤
        C * (L : ℝ)^(1 + ζ / 8) *
          (1 / (T : ℝ) + 1 / (L : ℝ) + R / (L : ℝ)^3)^((1 : ℝ) / 4))
    {P Q : ℕ} {W α : ℝ} (hP : 1 ≤ P) (hlarge : 2 ≤ (P : ℝ) ^ ζ)
    (hQ : (P : ℝ) ^ (4 * ζ) ≤ (Q : ℝ)) (hW : (P : ℝ) ^ (-3 + 4 * ζ) ≤ W)
    (hminor : ∀ r : ℚ, r.den ≤ Q → W < |α - (r : ℝ)|)
    {d L : ℕ} (hd : 0 < d) (hdsmall : (d : ℝ) ≤ (P : ℝ) ^ (ζ / 5)) (hL : L ≤ P / d) :
    ‖∑ k ∈ Icc 1 L, phase (α * ((d * k : ℕ) : ℝ)^3)‖ ≤
      max 1 (4 * C) * ((P : ℝ) / d) * (P : ℝ) ^ (-ζ / 8) := by
  have hP1 : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : 0 < (P : ℝ) := zero_lt_one.trans_le hP1
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hLp : (L : ℝ) ≤ (P : ℝ) / d := by
    apply (le_div_iff₀ hdpos).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hL
  by_cases hshort : (L : ℝ) ≤ (P : ℝ) ^ (1 - ζ) / d
  · calc
      _ ≤ ∑ _k ∈ Icc 1 L, (1 : ℝ) := by
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_phase _).le)
      _ = (L : ℝ) := by simp
      _ ≤ _ := hshort.trans (by
        have hbase : (P : ℝ) ^ (1 - ζ) / d = ((P : ℝ) / d) * (P : ℝ) ^ (-ζ) := by
          rw [sub_eq_add_neg, Real.rpow_add hPpos, Real.rpow_one]
          ring
        rw [hbase]
        calc
          _ ≤ ((P : ℝ) / d) * (P : ℝ) ^ (-ζ / 8) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)) (by positivity)
          _ ≤ _ := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hlong : (P : ℝ) ^ (1 - ζ) ≤ (d : ℝ) * L := by
      exact ((div_le_iff₀ hdpos).mp (le_of_lt (lt_of_not_ge hshort))).trans_eq (mul_comm _ _)
    have hLlower : (P : ℝ) ^ ζ ≤ (L : ℝ) := by
      have hs : (P : ℝ) ^ ζ * (P : ℝ) ^ (ζ / 5) ≤ (P : ℝ) ^ (1 - ζ) := by
        rw [← Real.rpow_add hPpos]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      apply (mul_le_mul_iff_right₀ hdpos).mp
      exact (mul_le_mul_of_nonneg_right hdsmall (by positivity)).trans
        ((mul_comm _ _).le.trans (hs.trans hlong))
    have hLtwo : 2 ≤ L := by exact_mod_cast hlarge.trans hLlower
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    let X := (P : ℝ) ^ (-ζ)
    let R := ⌊(L : ℝ)^3 * X⌋₊
    let T := ⌊(P : ℝ)^ζ⌋₊
    have hX : 0 < X := Real.rpow_pos_of_pos hPpos _
    have hXinv : X = ((P : ℝ)^ζ)⁻¹ := Real.rpow_neg hPpos.le _
    have hRpos : 0 < R := by
      apply Nat.floor_pos.mpr
      rw [hXinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (P : ℝ)^ζ), one_mul]
      exact hLlower.trans (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))
    have hTpos : 0 < T := Nat.floor_pos.mpr (by linarith)
    have hTlow : (P : ℝ)^ζ ≤ 2 * (T : ℝ) := by
      have ha := Nat.lt_floor_add_one ((P : ℝ)^ζ)
      change (P : ℝ)^ζ < (T : ℝ) + 1 at ha
      have hb : 1 ≤ (T : ℝ) := by exact_mod_cast hTpos
      linarith
    have hTle : (T : ℝ) ≤ (P : ℝ)^ζ := Nat.floor_le (by positivity)
    have hRle : (R : ℝ) ≤ (L : ℝ)^3 * X := Nat.floor_le (by positivity)
    have hRl : (L : ℝ)^3 * X ≤ (R : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hQT : d ^ 3 * T ≤ Q := by
      have hcast : (d : ℝ)^3 * T ≤ (Q : ℝ) := calc
        _ ≤ ((P : ℝ) ^ (ζ / 5)) ^ 3 * (P : ℝ)^ζ :=
          mul_le_mul (pow_le_pow_left₀ hdpos.le hdsmall _) hTle (Nat.cast_nonneg _) (by positivity)
        _ ≤ (P : ℝ) ^ (4 * ζ) := by
          rw [← Real.rpow_mul_natCast hPpos.le, ← Real.rpow_add hPpos]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by push_cast; linarith)
        _ ≤ _ := hQ
      exact_mod_cast hcast
    have hW' : 1 / ((d : ℝ)^3 * ((R : ℝ) + 1)) ≤ W := by
      have he : 1 / (((P : ℝ) ^ (1 - ζ)) ^ 3 * X) = (P : ℝ) ^ (-3 + 4 * ζ) := by
        rw [← Real.rpow_mul_natCast hPpos.le]
        dsimp only [X]
        rw [← Real.rpow_add hPpos, one_div, ← Real.rpow_neg hPpos.le]
        congr 1
        push_cast
        ring
      rw [← he] at hW
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans hW
      calc
        _ ≤ ((d : ℝ) * L)^3 * X := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hlong _) hX.le
        _ = (d : ℝ)^3 * ((L : ℝ)^3 * X) := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hRl (by positivity)
    have hbracket : 1 / (T : ℝ) + 1 / (L : ℝ) + R / (L : ℝ)^3 ≤ 4 * X := by
      have hTinv : 1 / (T : ℝ) ≤ 2 * X := by
        rw [hXinv, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ (by exact_mod_cast hTpos) (by positivity)).mpr (by simpa using hTlow)
      have hLinv : 1 / (L : ℝ) ≤ X := by
        rw [hXinv, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hLlower
      have hRinv : (R : ℝ) / (L : ℝ)^3 ≤ X :=
        (div_le_iff₀ (by positivity)).mpr (hRle.trans_eq (mul_comm _ _))
      linarith
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 := by
      calc
        _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one _
    have hX4 : X ^ ((1 : ℝ) / 4) = (P : ℝ) ^ (-ζ / 4) := by
      dsimp only [X]
      rw [← Real.rpow_mul hPpos.le]
      congr 1
      ring
    have hrow := hweyl α W Q d R T 0 L hd hRpos hTpos hLtwo hQT hW' hminor
    simp only [Nat.cast_zero, zero_add] at hrow
    simp only [Nat.cast_mul, phase_eq_e]
    have hLp' : (L : ℝ) ≤ (P : ℝ) :=
      hLp.trans (div_le_self hPpos.le hd1)
    have hpow : (L : ℝ) ^ (1 + ζ / 8) ≤ ((P : ℝ) / d) * (P : ℝ)^(ζ / 8) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]
      exact mul_le_mul hLp (Real.rpow_le_rpow hLpos.le hLp' (by positivity)) (by positivity) (by positivity)
    refine hrow.trans ?_
    calc
      _ ≤ (C * (((P : ℝ) / d) * (P : ℝ)^(ζ / 8))) * (4 * X)^((1 : ℝ) / 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le)
          (Real.rpow_le_rpow (by positivity) hbracket (by norm_num)) (by positivity) (by positivity)
      _ ≤ (C * (((P : ℝ) / d) * (P : ℝ)^(ζ / 8))) * (4 * (P : ℝ)^(-ζ / 4)) := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hX.le, hX4]
        gcongr
      _ = (4 * C) * ((P : ℝ) / d) * (P : ℝ)^(-ζ / 8) := by
        rw [show -ζ / 8 = ζ / 8 + -ζ / 4 by ring, Real.rpow_add hPpos]
        ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Vaughan's decomposition with the Type I estimates already evaluated on the cubic minor arcs. -/
theorem norm_primeSum_minor_of_typeII {ζ : ℝ} (hζ : 0 < ζ) (hζmax : ζ ≤ 1 / 10) :
    ∃ C Cpow : ℝ, 0 < C ∧ 0 < Cpow ∧
      ∀ (P Q U V : ℕ) (W α B : ℝ), 1 ≤ U → 1 ≤ V → U * V ≤ P →
      2 ≤ (P : ℝ)^ζ → ((U * V : ℕ) : ℝ) ≤ (P : ℝ)^(ζ / 5) →
      (P : ℝ) ^ (4 * ζ) ≤ (Q : ℝ) → (P : ℝ) ^ (-3 + 4 * ζ) ≤ W →
      (∀ r : ℚ, r.den ≤ Q → W < |α - (r : ℝ)|) →
      ‖∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
            phase (α * ((m * k : ℕ) : ℝ)^3)‖ ≤ B →
      ‖primeSum P α‖ ≤ Cpow * Real.sqrt P + V * Real.log P +
        3 * Real.log P * (C * P * (P : ℝ)^(-ζ / 8)) * (1 + Real.log P) + B := by
  obtain ⟨c, hc, hweyl⟩ := MinorArcs.cubic_typeI_inner (ε := ζ / 8) (by positivity)
  obtain ⟨Cpow, hCpow, hpow⟩ := norm_mangoldtSum_sub_primeSum_le
  let C := max 1 (4 * c)
  refine ⟨C, Cpow, zero_lt_one.trans_le (le_max_left _ _), hCpow, ?_⟩
  intro P Q U V W α B hU hV hUV hlarge hUVsmall hQ hW hminor hII
  have hP : 1 ≤ P := by simpa using (Nat.mul_le_mul hU hV).trans hUV
  have hVP : V ≤ P := (Nat.le_mul_of_pos_left V (by omega)).trans hUV
  let g (n : ℕ) := phase (α * (n : ℝ)^3)
  let H := C * P * (P : ℝ)^(-ζ / 8)
  have hH : 0 ≤ H := by
    dsimp only [H]
    exact mul_nonneg (mul_nonneg ((zero_lt_one.trans_le (le_max_left 1 (4 * c))).le)
      (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hrows (d : ℕ) (hd : d ∈ Icc 1 (U * V)) (L : ℕ) (hL : L ≤ P / d) :
      ‖∑ k ∈ Icc 1 L, g (d * k)‖ ≤ H / (d : ℝ) := by
    obtain ⟨hd1, hdUV⟩ := mem_Icc.mp hd
    have hdsmall := (Nat.cast_le.mpr hdUV : (d : ℝ) ≤ ((U * V : ℕ) : ℝ)).trans hUVsmall
    refine (cubic_typeI_prefix_of_inner hζ hζmax hc hweyl hP hlarge hQ hW hminor ?_ hdsmall hL).trans_eq ?_
    · omega
    · change C * ((P : ℝ) / d) * (P : ℝ)^(-ζ / 8) = (C * P * (P : ℝ)^(-ζ / 8)) / d
      ring
  obtain ⟨hI1, hI2⟩ := vaughan_typeI_bounds hU hV hUV g hH hrows
  have hshort : ‖∑ n ∈ Icc 1 V, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤ V * Real.log P := by
    calc
      _ ≤ ∑ _n ∈ Icc 1 V, Real.log P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, show ‖g n‖ = 1 from norm_phase _, mul_one]
        obtain ⟨hn1, hnV⟩ := mem_Icc.mp hn
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnV.trans hVP))
      _ = _ := by simp [nsmul_eq_mul]
  have hmain : ‖weightedSum P ArithmeticFunction.vonMangoldt α‖ ≤
      V * Real.log P + 3 * Real.log P * H * (1 + Real.log P) + B := by
    change ‖∑ n ∈ Icc 1 P, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤ _
    rw [vaughan_weighted_decomposition P U V hU hV hUV g]
    calc
      _ ≤ ((V * Real.log P + 2 * Real.log P * H * (1 + Real.log P)) +
          Real.log P * H * (1 + Real.log P)) + B := by
        refine (norm_sub_le _ _).trans ((add_le_add_left ?_ _).trans (add_le_add_right hII _))
        refine (norm_sub_le _ _).trans ((add_le_add_left ?_ _).trans (add_le_add_right hI2 _))
        exact (norm_add_le _ _).trans ((add_le_add_left hshort _).trans (add_le_add_right hI1 _))
      _ = _ := by ring
  have hfinal := norm_sub_le (weightedSum P ArithmeticFunction.vonMangoldt α)
    (weightedSum P ArithmeticFunction.vonMangoldt α - primeSum P α)
  rw [sub_sub_cancel] at hfinal
  exact (hfinal.trans ((add_le_add_left hmain _).trans (add_le_add_right (hpow P α) _))).trans_eq (by ring)

/-- The common Vaughan cutoff used for the cubic minor arcs. -/
def cubicVaughanCutoff (P : ℕ) : ℕ := ⌊(P : ℝ)^((1 : ℝ) / 2000)⌋₊

/-- A Type II power saving suffices for a prime cubic minor-arc power saving. -/
theorem norm_primeSum_minor_eventually_of_typeII (Q : ℕ → ℕ) (W : ℕ → ℝ)
    (hScale : ∀ᶠ P : ℕ in atTop, (P : ℝ)^((1 : ℝ) / 50) ≤ (Q P : ℝ) ∧
      (P : ℝ)^(-3 + (1 : ℝ) / 50) ≤ W P)
    (hII : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ P : ℕ in atTop, ∀ α : ℝ,
      (∀ r : ℚ, r.den ≤ Q P → W P < |α - (r : ℝ)|) →
      let U := cubicVaughanCutoff P
      ‖∑ m ∈ Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
            phase (α * ((m * k : ℕ) : ℝ)^3)‖ ≤ C * (P : ℝ)^(1 - η)) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ P : ℕ in atTop, ∀ α : ℝ,
      (∀ r : ℚ, r.den ≤ Q P → W P < |α - (r : ℝ)|) →
      ‖primeSum P α‖ ≤ C * (P : ℝ)^(1 - η) := by
  obtain ⟨CII, ηII, hCII, hηII, hII⟩ := hII
  let ζ : ℝ := 1 / 200
  let ε : ℝ := 1 / 6400
  let c : ℝ := 6400
  let η : ℝ := min ηII (1 / 3200)
  have hζ : 0 < ζ := by norm_num [ζ]
  have hε : 0 < ε := by norm_num [ε]
  have hc : 0 < c := by norm_num [c]
  have hη : 0 < η := lt_min hηII (by norm_num)
  have hηmax : η ≤ 1 / 3200 := min_le_right _ _
  have hηII' : η ≤ ηII := min_le_left _ _
  obtain ⟨C, Cpow, hC, hCpow, hvaughan⟩ := norm_primeSum_minor_of_typeII hζ (by norm_num [ζ])
  let Ctot := Cpow + c + 3 * c * C * (c + 1) + CII
  refine ⟨Ctot, η, by dsimp only [Ctot]; positivity, hη, ?_⟩
  have hlarge : ∀ᶠ P : ℕ in atTop, 2 ≤ (P : ℝ)^ζ :=
    ((tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, hlarge, hScale, hII] with P hP hlarge hscale hII
  intro α hminor
  let U := cubicVaughanCutoff P
  let x := (P : ℝ)
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hP
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hU : 1 ≤ U := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx (by norm_num))
  have hUle : (U : ℝ) ≤ x^((1 : ℝ) / 2000) := Nat.floor_le (by positivity)
  have hUVsmall : ((U * U : ℕ) : ℝ) ≤ x ^ (ζ / 5) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ x^((1 : ℝ) / 2000) * x^((1 : ℝ) / 2000) :=
        mul_le_mul hUle hUle (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hxpos]; congr 1; norm_num [ζ]
  have hUVP : U * U ≤ P := by
    have h : x^(ζ / 5) ≤ x := by
      calc
        _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num [ζ])
        _ = x := Real.rpow_one _
    have hh := hUVsmall.trans h
    dsimp only [x] at hh
    exact_mod_cast hh
  have hscaleQ : x^(4 * ζ) ≤ Q P := by convert hscale.1 using 2; norm_num [ζ]
  have hscaleW : x^(-3 + 4 * ζ) ≤ W P := by convert hscale.2 using 2; norm_num [ζ]
  have hb := hvaughan P (Q P) U U (W P) α (CII * x^(1 - ηII)) hU hU hUVP hlarge
    hUVsmall hscaleQ hscaleW hminor (hII α hminor)
  have hlog : Real.log x ≤ c * x^ε := by
    refine (Real.log_le_rpow_div hxpos.le hε).trans_eq ?_
    dsimp only [c, ε]
    ring
  have hxε : 1 ≤ x^ε := Real.one_le_rpow hx hε.le
  have h1log : 1 + Real.log x ≤ (c + 1) * x^ε := by
    exact ((add_le_add_left hxε _).trans (add_le_add_right hlog _)).trans_eq (by ring)
  have hsqrt : Real.sqrt x ≤ x^(1 - η) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hshort : (U : ℝ) * Real.log x ≤ c * x^(1 - η) := by
    calc
      _ ≤ x^((1 : ℝ) / 2000) * (c * x^ε) :=
        mul_le_mul hUle hlog (Real.log_nonneg hx) (by positivity)
      _ = c * x^((1 : ℝ) / 2000 + ε) := by rw [Real.rpow_add hxpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [ε]; linarith)) hc.le
  have hI : 3 * Real.log x * (C * x * x^(-ζ / 8)) * (1 + Real.log x) ≤
      (3 * c * C * (c + 1)) * x^(1 - η) := by
    calc
      _ ≤ 3 * (c * x^ε) * (C * x * x^(-ζ / 8)) * ((c + 1) * x^ε) := by
        gcongr
      _ = (3 * c * C * (c + 1)) * x^((1 : ℝ) + (-ζ / 8) + ε + ε) := by
        simp only [Real.rpow_add hxpos, Real.rpow_one]
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
        dsimp only [ζ, ε]
        linarith
  have hIIfinal : CII * x^(1 - ηII) ≤ CII * x^(1 - η) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hCII.le
  exact hb.trans (by
    calc
      _ ≤ Cpow * x^(1 - η) + c * x^(1 - η) + (3 * c * C * (c + 1)) * x^(1 - η) +
          CII * x^(1 - η) := by
        have hfirst := mul_le_mul_of_nonneg_left hsqrt hCpow.le
        linarith only [hfirst, hshort, hI, hIIfinal]
      _ = _ := by dsimp only [Ctot, x]; ring)

theorem eventually_cubic_minor_scales : ∀ᶠ P : ℕ in atTop,
    (P : ℝ)^((1 : ℝ) / 50) ≤ (⌊(P : ℝ)^((1 : ℝ) / 20)⌋₊ : ℕ) ∧
    (P : ℝ)^(-3 + (1 : ℝ) / 50) ≤ 1 / (2 * (P : ℝ)^((59 : ℝ) / 20)) := by
  have hlarge : ∀ᶠ P : ℕ in atTop, 2 ≤ (P : ℝ)^((3 : ℝ) / 100) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlarge] with P hP hlarge
  have hx : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hp := zero_lt_one.trans_le hx
  have hm (b : ℝ) : 2 * (P : ℝ)^b ≤ (P : ℝ)^((3 : ℝ) / 100 + b) := by
    rw [Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right hlarge (by positivity)
  constructor
  · have hQ := Nat.lt_floor_add_one ((P : ℝ)^((1 : ℝ) / 20))
    have hM := hm ((1 : ℝ) / 50)
    rw [show (3 : ℝ) / 100 + 1 / 50 = 1 / 20 by norm_num] at hM
    have hy : 1 ≤ (P : ℝ)^((1 : ℝ) / 50) := Real.one_le_rpow hx (by norm_num)
    linarith
  · rw [show (-3 : ℝ) + 1 / 50 = -((149 : ℝ) / 50) by norm_num, Real.rpow_neg hp.le, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    convert hm ((59 : ℝ) / 20) using 2
    norm_num

end VaughanBounds

end

end NinePrimeCubes
