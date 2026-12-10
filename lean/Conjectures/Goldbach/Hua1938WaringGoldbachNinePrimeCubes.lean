import Main
import Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes.MajorArcs
import Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes.Moments
import Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes.Local

open Filter MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory

namespace NinePrimeCubes

private noncomputable def Q (P : ℕ) := (P : ℝ) ^ ((1 : ℝ) / 20)
private noncomputable def H (P : ℕ) := (P : ℝ) ^ ((59 : ℝ) / 20)

private theorem cubic_minor_approx {P : ℕ} (hP : 2 ≤ P) {α : ℝ}
    (hminor : ∀ r : ℚ, r.den ≤ ⌊Q P⌋₊ → 1 / (2 * H P) < |α - (r : ℝ)|) :
    ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 ∧
      (P : ℝ) ^ (8 * ((1 : ℝ) / 2000)) ≤ 2 * (q : ℝ) ∧
      (q : ℝ) ≤ 2 * (P : ℝ) ^ (3 - 8 * ((1 : ℝ) / 2000)) := by
  have hp1 : (1 : ℝ) ≤ P := by exact_mod_cast one_le_two.trans hP
  have hH : 1 ≤ H P := Real.one_le_rpow hp1 (by norm_num)
  obtain ⟨a, q, hq, hqT, hcop, hdist⟩ :=
    dirichlet_rational_approx_lt α (Q := 2 * H P) (by linarith)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans_le hq1
  have hT0 : 0 < 2 * H P := by linarith
  have hQq : Q P < (q : ℝ) := by
    by_contra! hqQ
    let r : ℚ := (a : ℚ) / (q : ℚ)
    have hrdvd : r.den ∣ q := by
      have h := Rat.den_dvd a (q : ℤ)
      rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast] at h
      exact Int.natCast_dvd_natCast.mp h
    have hrq : r.den ≤ q := Nat.le_of_dvd (zero_lt_one.trans_le hq) hrdvd
    have hr := hminor r (hrq.trans (Nat.le_floor hqQ))
    have hr' : (r : ℝ) = (a : ℝ) / (q : ℝ) := by simp [r]
    rw [hr'] at hr
    have hbound : 1 / ((q : ℝ) * (2 * H P)) ≤ 1 / (2 * H P) :=
      one_div_le_one_div_of_le hT0 (le_mul_of_one_le_left hT0.le hq1)
    exact (hr.trans (hdist.trans_le hbound)).false
  refine ⟨a, q, hq, hcop, hdist.le.trans ?_, ?_, ?_⟩
  · rw [pow_two]
    exact one_div_le_one_div_of_le (mul_pos hq0 hq0) (mul_le_mul_of_nonneg_left hqT hq0.le)
  · exact (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (8 * ((1 : ℝ) / 2000)) ≤ 1 / 20)).trans
      (hQq.le.trans (by linarith))
  · exact hqT.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (59 : ℝ) / 20 ≤ 3 - 8 * (1 / 2000))) (by norm_num))

private theorem truncatedIntegral_lower {P N : ℕ} (hP : 0 < P)
    (hRatio : N < P ^ 3 ∧ P ^ 3 ≤ 8 * N) {c R₀ : ℝ} (hR₀ : R₀ ≤ Q P)
    (hi : ∀ R ≥ R₀, ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 1 →
      c ≤ (∫ β in -R..R, waringOscillatoryIntegral 3 β ^ 9 * phase (-β * t)).re) :
    c * (P : ℝ) ^ 6 ≤ (truncatedSingularIntegral P N (H P)).re := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  have hleftR : (N : ℝ) ≤ (P : ℝ) ^ 3 := by exact_mod_cast hRatio.1.le
  have hrightR : (P : ℝ) ^ 3 ≤ 8 * (N : ℝ) := by exact_mod_cast hRatio.2
  have htlo : (1 / 8 : ℝ) ≤ (N : ℝ) / (P : ℝ) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hp _)]
    linarith
  have hthi : (N : ℝ) / (P : ℝ) ^ 3 ≤ 1 := (div_le_one (pow_pos hp _)).mpr hleftR
  have hratio : (P : ℝ) ^ 3 / H P = Q P := by
    rw [← Real.rpow_natCast]
    change _ / (P : ℝ) ^ ((59 : ℝ) / 20) = _
    rw [← Real.rpow_sub hp]
    norm_num [Q]
  rw [truncatedSingularIntegral_rescale hP, hratio,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hi (Q P) hR₀ _ htlo hthi) (pow_nonneg hp.le _)

private theorem representationIntegral_eq_fixed (P N : ℕ) (hP : 2 ≤ P) :
    let F := fun α => primeSum P α ^ 9 * phase (-(N : ℝ) * α)
    representationIntegral P N 0 =
      majorArcIntegralFixed F (Q P) (H P) + minorArcIntegralFixed F (Q P) (H P) := by
  let F (α : ℝ) := primeSum P α ^ 9 * phase (-(N : ℝ) * α)
  have hper : Function.Periodic F 1 := by
    intro α
    dsimp only [F]
    have ha : primeSum P (α + 1) = primeSum P α := periodic_weightedSum P primeWeight α
    have hb : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-(N : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [ha, hb, phase_add, phase_int, mul_one]
  have hcont : Continuous F :=
    ((continuous_primeSum P).pow 9).mul (continuous_phase.comp (by fun_prop))
  obtain ⟨hQ1, hQH⟩ := cubic_arc_scales hP
  simpa only [representationIntegral, AnalyticNumberTheory.AdditiveNumberTheory.representationIntegral,
    zero_add, F, Q, H] using
    (representationIntegral_eq_majorArcIntegralFixed_add_minorArcIntegralFixed hper hQ1 hQH
      hcont.continuousOn.integrableOn_Icc)

private theorem eventual_nine_prime_cubes_of_minor_bound
    (hminor : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ P : ℕ in atTop,
      ∀ α ∈ minorArcsFixed (Q P) (H P),
        ‖primeSum P α‖ ≤ C * (P : ℝ) ^ (1 - η)) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Nat.mod N 2 = 1 →
      ∃ ps : Fin 9 → ℕ, (∀ i, (ps i).Prime) ∧ (∑ i, (ps i) ^ 3) = N := by
  obtain ⟨C, η, hC, hη, hminor⟩ := hminor
  obtain ⟨cS, hcS, hs⟩ := eventually_truncated_singularSeries_re_lower
  obtain ⟨cI, R₀, hcI, hi⟩ := truncated_singularIntegral_uniform_lower
  let ε := cS * cI / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hQ : Tendsto Q atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun P : ℕ => (P : ℝ)) atTop atTop)
  obtain ⟨P₀, h₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℕ)).and
    ((hQ.eventually_ge_atTop R₀).and ((hQ.eventually hs).and
      ((majorArcIntegralEventuallySmall LFunction_eq_zero_re hε).and
        (eventually_minorIntegral_small hC hη hminor hε)))))
  refine ⟨max 1 (P₀ ^ 3), le_max_left _ _, fun N hN hodd => ?_⟩
  let P := Nat.nthRoot 3 N + 1
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hP : P₀ ≤ P :=
    ((Nat.le_nthRoot_iff (by decide)).mpr ((le_max_right _ _).trans hN)).trans (Nat.le_succ _)
  obtain ⟨hP2, hR₀, hseries, hmajor, hminorN⟩ := h₀ P hP
  have hp : 0 < (P : ℝ) := by exact_mod_cast zero_lt_two.trans_le hP2
  have hp6 : 0 < (P : ℝ) ^ 6 := pow_pos hp _
  let J := truncatedSingularIntegral P N (H P)
  have hJ : cI * (P : ℝ) ^ 6 ≤ J.re :=
    truncatedIntegral_lower (zero_lt_two.trans_le hP2) (cutoff_cube_bounds hn1) hR₀ hi
  let S := ∑ q ∈ majorArcDenoms (Q P), singularTerm q N
  have hS : cS ≤ S.re := hseries N hodd
  have hSJ : cS * cI * (P : ℝ) ^ 6 ≤ (S * J).re := by
    rw [Complex.mul_re, show J.im = 0 from truncatedSingularIntegral_im_eq_zero _ _ _, mul_zero,
      sub_zero, mul_assoc]
    exact mul_le_mul hS hJ (mul_nonneg hcI.le hp6.le) (hcS.le.trans hS)
  let F (α : ℝ) := primeSum P α ^ 9 * phase (-(N : ℝ) * α)
  have hsplit : representationIntegral P N 0 =
      majorArcIntegralFixed F (Q P) (H P) + minorArcIntegralFixed F (Q P) (H P) :=
    representationIntegral_eq_fixed P N hP2
  have hmajorRe := Complex.re_le_norm (S * J - majorArcIntegralFixed F (Q P) (H P))
  have hmajorRe' := hmajorRe.trans (by simpa only [norm_sub_rev, F, S, J, Q, H] using hmajor N)
  have hminorRe := Complex.re_le_norm (-minorArcIntegralFixed F (Q P) (H P))
  have hminorRe' := hminorRe.trans (by simpa only [norm_neg, minorArcIntegralFixed, F] using hminorN N)
  have hpos : 0 < (representationIntegral P N 0).re := by
    rw [hsplit, Complex.add_re]
    rw [Complex.sub_re] at hmajorRe'
    rw [Complex.neg_re] at hminorRe'
    have hsix : 0 < cS * cI * (P : ℝ) ^ 6 := by positivity
    dsimp only [ε] at hmajorRe' hminorRe'
    linarith
  exact exists_representation_of_integral_ne_zero (P := P) (a := 0) (fun h => by simp [h] at hpos)

private theorem primeSum_minor_power :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ P : ℕ in atTop, ∀ α ∈ minorArcsFixed (Q P) (H P),
      ‖primeSum P α‖ ≤ C * (P : ℝ) ^ (1 - η) := by
  let κ : ℝ := 1 / 2000
  obtain ⟨C, hC, htypeII⟩ := MinorArcs.cubic_typeII_hyperbola_power
    (show 0 < κ by norm_num [κ])
  have hlarge : ∀ᶠ P : ℕ in atTop, 2 ≤ (P : ℝ) ^ κ :=
    ((tendsto_rpow_atTop (show 0 < κ by norm_num [κ])).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun P : ℕ => (P : ℝ)) atTop atTop)).eventually_ge_atTop _
  have hII : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ P : ℕ in atTop, ∀ α : ℝ,
      (∀ r : ℚ, r.den ≤ ⌊Q P⌋₊ → 1 / (2 * H P) < |α - (r : ℝ)|) →
      let U := cubicVaughanCutoff P
      ‖∑ m ∈ Finset.Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Finset.Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
            phase (α * ((m * k : ℕ) : ℝ)^3)‖ ≤ C * (P : ℝ)^(1 - η) := by
    refine ⟨C, κ / 128, hC, by norm_num [κ], ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ), hlarge] with P hP hlarge α hminor
    let U := cubicVaughanCutoff P
    have hU : 1 ≤ U := (Nat.one_le_floor_iff _).mpr (one_le_two.trans hlarge)
    have hU2 : (P : ℝ) ^ κ ≤ 2 * (U : ℝ) := by
      have hh := Nat.lt_floor_add_one ((P : ℝ) ^ κ)
      change (P : ℝ) ^ κ < (U : ℝ) + 1 at hh
      have hU' : 1 ≤ (U : ℝ) := by exact_mod_cast hU
      linarith
    obtain ⟨a, q, hq, hcop, happrox, hlo, hhi⟩ := cubic_minor_approx hP hminor
    have hv (n : ℕ) (_hn : 1 ≤ n) : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ Real.log (n : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log
    have hu (n : ℕ) (_hn : 1 ≤ n) : ‖(vaughanCoeffB U n : ℂ)‖ ≤ (n.divisors.card : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_vaughanCoeffB_le U n
    have hph (x y : ℕ) : phase (α * ((x * y : ℕ) : ℝ)^3) =
        AnalyticNumberTheory.ExponentialSums.e (α * (x : ℝ)^3 * (y : ℝ)^3) := by
      rw [phase_eq_e, AnalyticNumberTheory.AdditiveNumberTheory.e_def,
        AnalyticNumberTheory.ExponentialSums.e]
      congr 1
      push_cast
      ring
    simpa only [hph] using
      htypeII P U U hP hU hU hU2 hU2 α a q hq hcop happrox hlo hhi
        (fun n => (vaughanCoeffB U n : ℂ)) (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) hu hv
  obtain ⟨C', η, hC', hη, hprime⟩ := norm_primeSum_minor_eventually_of_typeII
    (fun P => ⌊Q P⌋₊) (fun P => 1 / (2 * H P)) eventually_cubic_minor_scales hII
  refine ⟨C', η, hC', hη, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hprime] with P hP hp α hα
  obtain ⟨hQ, hH⟩ := cubic_arc_scales hP
  exact hp α (minorArcFixed_rat_sep hQ hH hα)

end NinePrimeCubes

theorem Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes : (letI := Classical.propDecidable;
∃ N0 : ℕ, 1 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N → N % 2 = 1 →
    ∃ ps : Fin 9 → ℕ, (∀ i : Fin 9, Nat.Prime (ps i)) ∧
      Finset.sum Finset.univ (fun i : Fin 9 => (ps i) ^ 3) = N) := by
  exact NinePrimeCubes.eventual_nine_prime_cubes_of_minor_bound NinePrimeCubes.primeSum_minor_power
