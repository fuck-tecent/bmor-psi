import Mathlib
-- Source: Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.RepresentationSeries (public goldbach repository).
section
namespace GoldbachJacobiFourSquares

open Complex Filter UpperHalfPlane
open scoped BigOperators Topology

def squareTotal {k : ℕ} (v : Fin k → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2

theorem squareTotal_cast {k : ℕ} (v : Fin k → ℤ) :
    (squareTotal v : ℤ) = ∑ i, (v i) ^ 2 := by
  simp [squareTotal]

noncomputable def representations (n : ℕ) : ℕ :=
  Nat.card {v : Fin 4 → ℤ // squareTotal v = n}

theorem representations_eq (n : ℕ) :
    representations n = Nat.card {v : Fin 4 → ℤ // (∑ i, (v i) ^ 2) = (n : ℤ)} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  rw [← squareTotal_cast, Int.natCast_inj]

private instance finite_squareTotal_fiber (n : ℕ) : Finite {v : Fin 4 → ℤ // squareTotal v = n} := by
  let f (v : {v : Fin 4 → ℤ // squareTotal v = n}) (i : Fin 4) :
      (Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) := by
    have hsq : ((v.1 i).natAbs) ^ 2 ≤ n := by
      have h : ((v.1 i).natAbs) ^ 2 ≤ squareTotal v.1 :=
        Finset.single_le_sum (f := fun k : Fin 4 => (v.1 k).natAbs ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact h.trans_eq v.2
    have ha : (v.1 i).natAbs ≤ n := (Nat.le_self_pow (by decide) _).trans hsq
    exact ⟨v.1 i, by
      rw [Finset.mem_Icc]
      have h1 := (Int.le_natAbs : v.1 i ≤ ((v.1 i).natAbs : ℤ))
      have h2 := (show -v.1 i ≤ ((v.1 i).natAbs : ℤ) by simpa using (Int.le_natAbs (a := -v.1 i)))
      have hh : ((v.1 i).natAbs : ℤ) ≤ n := by exact_mod_cast ha
      omega⟩
  refine Finite.of_injective f ?_
  intro v w hvw
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hvw i))

private theorem hasSum_squareTotal_of_hasSum (q a : ℂ)
    (ha : HasSum (fun t : ℤ => q ^ (t.natAbs ^ 2)) a) :
    ∀ k : ℕ, HasSum (fun v : Fin k → ℤ => q ^ squareTotal v) (a ^ k) := by
  intro k
  induction k with
  | zero =>
    convert hasSum_fintype (fun v : Fin 0 → ℤ => q ^ squareTotal v) using 1
    simp [squareTotal]
  | succ k ih =>
    have hb := summable_mul_of_summable_norm
      ((summable_norm_iff).mpr ha.summable) ((summable_norm_iff).mpr ih.summable)
    have hh := ha.mul ih hb
    let e : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) := (Fin.consEquiv (fun _ => ℤ)).symm
    rw [← e.hasSum_iff] at hh
    convert hh using 1
    · funext v
      rw [squareTotal, Fin.sum_univ_succ, pow_add]
      rfl
    · rw [pow_succ']

theorem hasSum_representations (z : ℍ) :
    HasSum (fun n => (representations n : ℂ) * Function.Periodic.qParam 2 z ^ n)
      (jacobiTheta z ^ 4) := by
  let q := Function.Periodic.qParam 2 z
  have ha : HasSum (fun t : ℤ => q ^ (t.natAbs ^ 2)) (jacobiTheta z) := by
    have h := hasSum_jacobiTheta₂_term 0 z.im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at h
    refine h.congr_fun fun n => ?_
    rw [jacobiTheta₂_term, mul_zero, zero_add]
    dsimp [q, Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul]
    push_cast
    have hs := congrArg (fun x : ℤ => (x : ℂ)) (Int.natAbs_sq n)
    simp only [Int.cast_pow, Int.cast_natCast] at hs
    rw [hs]
    congr 1
    ring
  have hh := hasSum_squareTotal_of_hasSum q (jacobiTheta z) ha 4
  refine (hh.tsum_fiberwise squareTotal).congr_fun fun n => ?_
  change (representations n : ℂ) * q ^ n = ∑' v : {v : Fin 4 → ℤ // squareTotal v = n}, q ^ squareTotal v.1
  let := Fintype.ofFinite {v : Fin 4 → ℤ // squareTotal v = n}
  simp only [show ∀ v : {v : Fin 4 → ℤ // squareTotal v = n}, squareTotal v.1 = n from
    fun v => v.2, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    representations, Nat.card_eq_fintype_card]

end GoldbachJacobiFourSquares
end

-- Source: Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.Transforms (public goldbach repository).
section
namespace GoldbachJacobiFourSquares

open Complex EisensteinSeries ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups

def dilate (r : ℝ) (hr : 0 < r) (z : ℍ) : ℍ :=
  ⟨(r : ℂ) * z, by simpa using mul_pos hr z.im_pos⟩

abbrev twice := dilate 2 (by norm_num)
noncomputable abbrev half := dilate (1 / 2) (by norm_num)

theorem holo_dilate (r : ℝ) (hr : 0 < r) : MDiff (dilate r hr) := by
  let f : ℍ → ℂ := fun z => (r : ℂ) * z
  have hf : MDiff f := mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe
  have he : ofComplex ∘ f = dilate r hr := by
    funext z
    exact ofComplex_apply (dilate r hr z)
  rw [← he]
  exact fun z => (mdifferentiableAt_ofComplex (dilate r hr z).im_pos).comp z (hf z)

noncomputable def eisensteinCombination (z : ℍ) : ℂ :=
  (4 * E2 (twice z) - E2 (half z)) / 3

noncomputable def jacobiDifference (z : ℍ) : ℂ :=
  jacobiTheta z ^ 4 - eisensteinCombination z

theorem holo_jacobiDifference : MDiff jacobiDifference := by
  change MDiff ((fun z : ℍ => jacobiTheta z) ^ 4 -
    ((4 : ℍ → ℂ) * (E2 ∘ twice) - (E2 ∘ half)) * fun _ : ℍ => (3 : ℂ)⁻¹)
  exact (mdifferentiable_jacobiTheta.pow _).sub
    (((mdifferentiable_const.mul (E2_mdifferentiable.comp (holo_dilate _ _))).sub
      (E2_mdifferentiable.comp (holo_dilate _ _))).mul mdifferentiable_const)

private theorem twice_S (z : ℍ) : twice (S • z) = S • half z := by
  apply UpperHalfPlane.ext
  simp only [twice, half, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num
  <;> ring

private theorem half_S (z : ℍ) : half (S • z) = S • twice z := by
  apply UpperHalfPlane.ext
  simp only [twice, half, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num
  <;> ring

private theorem E2_S_value (z : ℍ) : E2 (S • z) =
    (z : ℂ) ^ 2 * (E2 z - (1 / (2 * riemannZeta 2)) * (2 * Real.pi * I / z)) := by
  have h := congrFun (E2_slash_action S) z
  rw [SL_slash_apply] at h
  have hd : denom S z = (z : ℂ) := by simp [denom]
  rw [hd] at h
  have h' : E2 (S • z) * ((z : ℂ) ^ 2)⁻¹ =
      E2 z - (1 / (2 * riemannZeta 2)) * (2 * Real.pi * I / z) := by
    simpa [D2_S, zpow_neg, zpow_ofNat, Pi.smul_apply, smul_eq_mul] using h
  rw [← h']
  field_simp [UpperHalfPlane.ne_zero z]

private theorem eisensteinCombination_S (z : ℍ) :
    eisensteinCombination (S • z) = -(z : ℂ) ^ 2 * eisensteinCombination z := by
  unfold eisensteinCombination
  rw [twice_S, half_S, E2_S_value, E2_S_value]
  have hhalf : (half z : ℂ) = (1 / 2 : ℂ) * z := by norm_num [half, dilate]
  have htwice : (twice z : ℂ) = 2 * z := by norm_num [twice, dilate]
  rw [hhalf, htwice]
  generalize 1 / (2 * riemannZeta 2) = c
  field_simp [UpperHalfPlane.ne_zero z]
  ring

theorem jacobiDifference_S : jacobiDifference ∣[(2 : ℤ)] S = -jacobiDifference := by
  ext z
  rw [SL_slash_apply]
  have hd : denom S z = (z : ℂ) := by simp [denom]
  rw [hd]
  have hh : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = -I * z := by
    simp [one_div]
  have hfour : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = -(z : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hh, mul_pow, neg_sq, I_sq, neg_one_mul]
  simp only [jacobiDifference, Pi.neg_apply, jacobiTheta_S_smul, eisensteinCombination_S,
    mul_pow, hfour, zpow_neg, zpow_ofNat]
  field_simp [UpperHalfPlane.ne_zero z]
  ring

private theorem E2_add_nat (z : ℍ) (n : ℕ) : E2 ((n : ℝ) +ᵥ z) = E2 z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, add_vadd, ← modular_T_smul, E2_T_smul, ih]

theorem jacobiDifference_T_squared :
    (jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] T = jacobiDifference := by
  have hT (z : ℍ) : denom T z = 1 := by simp [denom]
  have hTT (z : ℍ) : T • (T • z) = (T ^ (2 : ℕ)) • z := by rw [pow_two, mul_smul]
  have hz (z : ℍ) : (T ^ (2 : ℕ)) • z = (2 : ℝ) +ᵥ z := by
    exact modular_T_zpow_smul z 2
  have htw (z : ℍ) : twice ((2 : ℝ) +ᵥ z) = ((4 : ℕ) : ℝ) +ᵥ twice z := by
    apply UpperHalfPlane.ext
    simp [twice, dilate, coe_vadd]
    ring
  have hha (z : ℍ) : half ((2 : ℝ) +ᵥ z) = ((1 : ℕ) : ℝ) +ᵥ half z := by
    apply UpperHalfPlane.ext
    simp [half, dilate, coe_vadd]
    ring
  ext z
  simp only [SL_slash_apply, hT, one_zpow, mul_one, hTT, jacobiDifference,
    eisensteinCombination, hz, htw, hha, E2_add_nat]
  rw [coe_vadd, Complex.ofReal_ofNat, jacobiTheta_two_add]

end GoldbachJacobiFourSquares
end

-- Source: Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.DivisorSeries (public goldbach repository).
section
namespace GoldbachJacobiFourSquares

open Complex Filter Function.Periodic UpperHalfPlane EisensteinSeries
open scoped BigOperators Topology ArithmeticFunction.sigma Real

noncomputable def divisorCoefficient (n : ℕ) : ℂ :=
  if n = 0 then 1 else 8 * ↑(∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d)

private theorem excludedDivisors (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => 4 ∣ d), d =
      if 4 ∣ n then 4 * (∑ d ∈ (n / 4).divisors, d) else 0 := by
  classical
  split_ifs with h
  · have hh : n / 4 ≠ 0 := by
      have hmul := Nat.mul_div_cancel' h
      omega
    let e : ℕ ↪ ℕ := ⟨fun d => 4 * d, fun a b hab => by change 4 * a = 4 * b at hab; omega⟩
    have hm : n.divisors.filter (fun d => 4 ∣ d) = (n / 4).divisors.map e := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map]
      constructor
      · rintro ⟨hd, ⟨b, rfl⟩⟩
        refine ⟨b, ⟨?_, hh⟩, rfl⟩
        rw [← mul_dvd_mul_iff_left (by decide : (4 : ℕ) ≠ 0), Nat.mul_div_cancel' h]
        exact hd.1
      · rintro ⟨b, hb, rfl⟩
        refine ⟨⟨?_, hn⟩, dvd_mul_right _ _⟩
        rw [← Nat.mul_div_cancel' h]
        exact Nat.mul_dvd_mul_left _ hb.1
    rw [hm, Finset.sum_map, Finset.mul_sum]
    rfl
  · apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact (h (hd.2.trans hd.1.1)).elim

private theorem qParam_half (z : ℍ) : qParam 1 (half z) = qParam 2 z := by
  unfold qParam
  congr 1
  change (2 * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ) * z) / 1 : ℂ) = _
  push_cast
  ring

private theorem qParam_twice (z : ℍ) : qParam 1 (twice z) = qParam 2 z ^ 4 := by
  unfold qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  change (2 * Real.pi * Complex.I * ((2 : ℂ) * z) / 1 : ℂ) = _
  ring_nf
  norm_num
  ring

set_option maxHeartbeats 1000000 in
theorem hasSum_divisorCoefficient (z : ℍ) :
    HasSum (fun n => divisorCoefficient n * qParam 2 z ^ n) (eisensteinCombination z) := by
  classical
  let q := qParam 2 z
  let c : ℕ → ℂ := fun n => if n = 0 then 1 else -24 * σ 1 n
  have hhalf : HasSum (fun n => c n * q ^ n) (E2 (half z)) := by
    have e (w : ℍ) : cexp (2 * π * Complex.I * w) = qParam 1 w := by simp [qParam]
    simpa only [c, q, ← qParam_half z, e, smul_eq_mul] using hasSum_qExpansion_E2 (half z)
  have htwice : HasSum (fun n => c n * q ^ (4 * n)) (E2 (twice z)) := by
    have e (w : ℍ) : cexp (2 * π * Complex.I * w) = qParam 1 w := by simp [qParam]
    simpa only [c, q, e, qParam_twice z, smul_eq_mul, pow_mul] using hasSum_qExpansion_E2 (twice z)
  let b : ℕ → ℂ := fun n => if 4 ∣ n then c (n / 4) * q ^ n else 0
  let f : ℕ → ℕ := fun n => 4 * n
  have hf : Function.Injective f := fun a b h => by dsimp [f] at h; omega
  have hb : HasSum b (E2 (twice z)) := by
    apply (hf.hasSum_iff (fun n hn => ?_)).mp
    · apply htwice.congr_fun
      intro n
      simp [b, f, Nat.mul_comm 4]
    · have hd : ¬ 4 ∣ n := by
        rintro ⟨l, rfl⟩
        exact hn ⟨l, rfl⟩
      simp [b, hd]
  have h := (((hb.mul_left 4).sub hhalf).mul_left (3 : ℂ)⁻¹)
  change HasSum (fun n => (3 : ℂ)⁻¹ * (4 * b n - c n * q ^ n))
    ((3 : ℂ)⁻¹ * (4 * E2 (twice z) - E2 (half z))) at h
  rw [← div_eq_inv_mul] at h
  apply h.congr_fun
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num [divisorCoefficient, b, c]
  · have hs := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 4 ∣ d) (fun d => d)
    have he := excludedDivisors n hn
    by_cases hd : 4 ∣ n
    · have ht : n / 4 ≠ 0 := by have := Nat.mul_div_cancel' hd; omega
      simp only [divisorCoefficient, hn, ite_false, b, hd, ite_true, c, ht,
        ArithmeticFunction.sigma_one_apply]
      simp only [hd, ite_true] at he
      rw [← hs, he]
      push_cast
      ring
    · simp only [divisorCoefficient, hn, ite_false, b, hd, c, ArithmeticFunction.sigma_one_apply]
      simp only [hd, ite_false] at he
      rw [← hs, he, zero_add]
      ring

theorem coefficients_unique_qParam_two {u v : ℕ → ℂ} {f : ℍ → ℂ}
    (hu : ∀ z : ℍ, HasSum (fun n => u n * qParam 2 z ^ n) (f z))
    (hv : ∀ z : ℍ, HasSum (fun n => v n * qParam 2 z ^ n) (f z)) :
    u = v := by
  let F : ℂ → ℂ := fun q => ∑' n, u n * q ^ n
  have euc : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ u) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    by_cases h0 : q = 0
    · subst q
      have hzero : HasSum (fun n => u n * (0 : ℂ) ^ n) (u 0) := by
        simpa only [smul_eq_mul, mul_comm] using HasSum.hasSum_at_zero (𝕜 := ℂ) u
      simpa [F, hzero.tsum_eq, mul_comm, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
        using hzero
    · let z : ℍ := ⟨invQParam 2 q, im_invQParam_pos_of_norm_lt_one (by norm_num) hq h0⟩
      have hz : qParam 2 z = q := qParam_right_inv (by norm_num) h0
      have ha := hu z
      rw [hz] at ha
      simpa [F, ha.tsum_eq, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
        using ha
  have hp : F =ᶠ[𝓝[≠] (0 : ℂ)] (fun q => ∑' n, v n * q ^ n) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball 0 1 ∩ {0}ᶜ, ?_, ?_⟩
    · exact inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin
    · intro q hq
      have hn : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq.1
      have h0 : q ≠ 0 := hq.2
      let z : ℍ := ⟨invQParam 2 q, im_invQParam_pos_of_norm_lt_one (by norm_num) hn h0⟩
      have hz : qParam 2 z = q := qParam_right_inv (by norm_num) h0
      simpa [F, hz] using (hu z).tsum_eq.trans (hv z).tsum_eq.symm
  have evc : HasFPowerSeriesAt (fun q => ∑' n, v n * q ^ n)
      (FormalMultilinearSeries.ofScalars ℂ v) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    by_cases h0 : q = 0
    · subst q
      have hzero : HasSum (fun n => v n * (0 : ℂ) ^ n) (v 0) := by
        simpa only [smul_eq_mul, mul_comm] using HasSum.hasSum_at_zero (𝕜 := ℂ) v
      simpa [hzero.tsum_eq, mul_comm, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
        using hzero
    · let z : ℍ := ⟨invQParam 2 q, im_invQParam_pos_of_norm_lt_one (by norm_num) hq h0⟩
      have hz : qParam 2 z = q := qParam_right_inv (by norm_num) h0
      have ha := hv z
      rw [hz] at ha
      simpa [ha.tsum_eq, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
        using ha
  have h0 : F 0 = ∑' n, v n * (0 : ℂ) ^ n := by
    have ha := euc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    have hb := evc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    exact tendsto_nhds_unique (ha.congr' hp) hb
  have hall : F =ᶠ[𝓝 (0 : ℂ)] (fun q => ∑' n, v n * q ^ n) := by
    have hp' : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ), q ∈ ({0}ᶜ : Set ℂ) →
        F q = ∑' n, v n * q ^ n := eventually_nhdsWithin_iff.mp hp
    filter_upwards [hp'] with q hq
    by_cases h : q = 0
    · simpa [h] using h0
    · exact hq h
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually euc evc hall)

end GoldbachJacobiFourSquares
end

-- Source: Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.OtherCusp (public goldbach repository).
section
namespace GoldbachJacobiFourSquares

open Complex EisensteinSeries Filter ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Topology Real

noncomputable abbrev quarter := dilate (1 / 4) (by norm_num)

private theorem theta_T (z : ℍ) : jacobiTheta ↑(T • z) = 2 * jacobiTheta (4 * z) - jacobiTheta z := by
  classical
  let a (n : ℤ) : ℂ := cexp (π * I * (n : ℂ) ^ 2 * z)
  let b (n : ℤ) : ℂ := if Even n then 2 * a n else 0
  let d (n : ℤ) : ℂ := cexp (π * I * (n : ℂ) ^ 2 * ↑(T • z))
  have ha : HasSum a (jacobiTheta z) := by
    have h := hasSum_jacobiTheta₂_term 0 z.im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at h
    exact h.congr_fun (fun n => by simp [a, jacobiTheta₂_term])
  have hd : HasSum d (jacobiTheta ↑(T • z)) := by
    have h := hasSum_jacobiTheta₂_term 0 (T • z).im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at h
    exact h.congr_fun (fun n => by simp [d, jacobiTheta₂_term])
  have hb := (hd.add ha).congr_fun (g := b) fun n => by
    have hshift : ↑(T • z) = (z : ℂ) + 1 := by
      rw [modular_T_smul, coe_vadd]
      push_cast
      ring
    have hphase : d n = a n * (-1 : ℂ) ^ (n ^ 2 : ℤ) := by
      unfold d a
      rw [hshift, mul_add, Complex.exp_add, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
      push_cast
      congr 2
      ring
    change (if Even n then 2 * a n else 0) = d n + a n
    rw [hphase]
    by_cases he : Even n
    · rw [ite_eq_left he, (he.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).neg_one_zpow]
      ring
    · have ho : Odd n := Int.not_even_iff_odd.mp he
      rw [ite_eq_right he, (ho.pow : Odd (n ^ 2)).neg_one_zpow]
      ring
  let e : ℤ → ℤ := fun n => 2 * n
  have he : Function.Injective e := fun m n h => by dsimp [e] at h; omega
  have hbe := (he.hasSum_iff (f := b) (fun n hn => ?_)).mpr hb
  · let w := dilate 4 (by norm_num) z
    have hw := hasSum_jacobiTheta₂_term 0 w.im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at hw
    have hc := (hw.mul_left 2).congr_fun (g := b ∘ e) fun n => by
      have hEven : Even (e n) := ⟨n, by simp [e, two_mul]⟩
      simp only [Function.comp_def, b, hEven, ite_true, a, e, jacobiTheta₂_term, mul_zero,
        zero_add, Int.cast_mul, Int.cast_ofNat]
      congr 2
      change (π * I * (2 * (n : ℂ)) ^ 2 * z : ℂ) = π * I * (n : ℂ) ^ 2 * (4 * z)
      ring
    change HasSum (b ∘ e) (2 * jacobiTheta (4 * z)) at hc
    have ee := hbe.unique hc
    linear_combination ee
  · have hn' : ¬ Even n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by simp [e, two_mul]⟩
    simp [b, hn']

private theorem quarter_S (z : ℍ) : dilate 4 (by norm_num) (S • z) = S • quarter z := by
  apply UpperHalfPlane.ext
  simp only [quarter, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num

private theorem theta_quarter_slash (z : ℍ) :
    jacobiTheta ↑(T • (S • z)) =
      (-I * z) ^ (1 / 2 : ℂ) * (jacobiTheta (quarter z) - jacobiTheta z) := by
  rw [theta_T, show (4 * ↑(S • z) : ℂ) = ↑(S • quarter z) from
    congrArg UpperHalfPlane.coe (quarter_S z), jacobiTheta_S_smul, jacobiTheta_S_smul]
  have hq : (quarter z : ℂ) = (1 / 4 : ℂ) * z := by norm_num [quarter, dilate]
  rw [hq, show (-I * ((1 / 4 : ℂ) * z)) = (1 / 4 : ℂ) * (-I * z) by ring]
  have hp : ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) = 1 / 2 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, show (1 / 2 : ℂ) =
      ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]
    norm_cast
    rw [← Real.sqrt_eq_rpow]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Complex.mul_cpow ?_, hp]
  · ring
  · have hm := Complex.arg_mem_Ioc (-I * (z : ℂ))
    have ha : Complex.arg (1 / 4 : ℂ) = 0 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (by norm_num)]
    simpa only [ha, zero_add] using hm

private def cuspMatrix : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.mk !![1, -1; 2, -1] (by norm_num [Matrix.det_fin_two_of])

private theorem half_T_S (z : ℍ) : half (T • (S • z)) = cuspMatrix • half (T • z) := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [modular_T_smul, modular_S_smul, coe_vadd, half, dilate,
    Matrix.SpecialLinearGroup.coe_mk, cuspMatrix]
  norm_num [num, denom]
  field_simp [UpperHalfPlane.ne_zero z]
  ring

private theorem twice_T (z : ℍ) : twice (T • z) = (2 : ℝ) +ᵥ twice z := by
  apply UpperHalfPlane.ext
  rw [modular_T_smul]
  simp [dilate, coe_vadd]
  ring

private theorem twice_S_for_cusp (z : ℍ) : twice (S • z) = S • half z := by
  apply UpperHalfPlane.ext
  simp only [twice, half, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num

private theorem E2_transform_value (A : SL(2, ℤ)) (z : ℍ) :
    E2 (A • z) = (denom A z) ^ 2 * (E2 z - (1 / (2 * riemannZeta 2)) * D2 A z) := by
  have h := congrFun (E2_slash_action A) z
  rw [SL_slash_apply] at h
  have h' : E2 (A • z) * (denom A z ^ (2 : ℕ))⁻¹ =
      E2 z - (1 / (2 * riemannZeta 2)) * D2 A z := by
    simpa [zpow_neg, zpow_ofNat, Pi.smul_apply, smul_eq_mul] using h
  rw [← h']
  field_simp [denom_ne_zero A z]

private theorem eisensteinCombination_TS (z : ℍ) :
    eisensteinCombination (T • (S • z)) * (z : ℂ) ^ (-2 : ℤ) =
      (E2 (half z) - E2 (half (T • z))) / 3 := by
  have ht (x : ℍ) : E2 ((2 : ℝ) +ᵥ x) = E2 x := by
    have h : (2 : ℝ) +ᵥ x = T • (T • x) := by
      simp only [modular_T_smul, ← add_vadd]
      norm_num
    rw [h, E2_T_smul, E2_T_smul]
  rw [eisensteinCombination, twice_T, ht, twice_S_for_cusp, half_T_S,
    E2_transform_value S, E2_transform_value cuspMatrix, D2_S]
  have hhalf : (half z : ℂ) = (1 / 2 : ℂ) * z := by norm_num [half, dilate]
  have hS : denom S (half z) = (half z : ℂ) := by simp [denom]
  have hc : denom cuspMatrix (half (T • z)) = (z : ℂ) := by
    have hT : ↑(T • z) = (z : ℂ) + 1 := by
      rw [modular_T_smul, coe_vadd]
      push_cast
      ring
    have hhalfT : (half (T • z) : ℂ) = (1 / 2 : ℂ) * ((z : ℂ) + 1) := by
      have htemp : (half (T • z) : ℂ) = (1 / 2 : ℂ) * ↑(T • z) := by norm_num [half, dilate]
      exact htemp.trans (congrArg (fun w : ℂ => (1 / 2 : ℂ) * w) hT)
    simp [denom, cuspMatrix]
    change 2 * (half (T • z) : ℂ) + (-1) = z
    rw [hhalfT]
    ring
  have hD : D2 cuspMatrix (half (T • z)) = 4 * π * I / z := by
    rw [D2, hc]
    change 2 * π * I * 2 / z = _
    ring
  rw [hS, hD, hc, hhalf]
  rw [zpow_neg]
  generalize 1 / (2 * riemannZeta 2) = c
  field_simp [UpperHalfPlane.ne_zero z]
  ring

theorem jacobiDifference_TS (z : ℍ) :
    ((jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) z =
      -(jacobiTheta (quarter z) - jacobiTheta z) ^ 4 -
        (E2 (half z) - E2 (half (T • z))) / 3 := by
  have hT (z : ℍ) : denom T z = 1 := by simp [denom]
  have hS : denom S z = (z : ℂ) := by simp [denom]
  have hPow : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = -(z : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    simp [one_div, mul_pow, I_sq]
  simp only [SL_slash_apply, hS, hT, one_zpow, mul_one, jacobiDifference,
    sub_mul, eisensteinCombination_TS, theta_quarter_slash, mul_pow, hPow]
  field_simp [UpperHalfPlane.ne_zero z]

end GoldbachJacobiFourSquares
end

-- Source: Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.WeightTwoVanishing (public goldbach repository).
section
namespace GoldbachJacobiFourSquares

open Complex Filter ModularForm ModularGroup UpperHalfPlane
open scoped MatrixGroups Manifold Topology

private theorem slash_two_neg_matrix (f : ℍ → ℂ) (A : SL(2, ℤ)) :
    f ∣[(2 : ℤ)] (-A) = f ∣[(2 : ℤ)] A := by
  ext z
  rw [SL_slash_apply, SL_slash_apply, SL_neg_smul]
  norm_num [denom, zpow_neg]
  exact Or.inl (by ring)

private theorem tst_relation : T * S * T = -(S * T⁻¹ * S) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem slash_two_S_squared (f : ℍ → ℂ) :
    (f ∣[(2 : ℤ)] S) ∣[(2 : ℤ)] S = f := by
  rw [← SlashAction.slash_mul, S_mul_S_eq, slash_two_neg_matrix, SlashAction.slash_one]

private theorem slash_two_eq_zero {f : ℍ → ℂ} {A : SL(2, ℤ)}
    (h : f ∣[(2 : ℤ)] A = 0) : f = 0 := by
  have e := congrArg (fun g : ℍ → ℂ => g ∣[(2 : ℤ)] A⁻¹) h
  simpa [← SlashAction.slash_mul] using e

private theorem weight_twelve_product_invariant
    (f : ℍ → ℂ) (hS : f ∣[(2 : ℤ)] S = -f)
    (hTT : (f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] T = f) :
    ∀ A : SL(2, ℤ),
      (((f * (f ∣[(2 : ℤ)] T)) * ((f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S)) ^ 2)
        ∣[(12 : ℤ)] A =
      (((f * (f ∣[(2 : ℤ)] T)) * ((f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S)) ^ 2) := by
  let g := f ∣[(2 : ℤ)] T
  let h := g ∣[(2 : ℤ)] S
  have hTinverse : f ∣[(2 : ℤ)] T⁻¹ = g := by
    have e := congrArg (fun u : ℍ → ℂ => u ∣[(2 : ℤ)] T⁻¹) hTT
    simpa [g, ← SlashAction.slash_mul, mul_assoc] using e.symm
  have hGS : g ∣[(2 : ℤ)] S = h := rfl
  have hGT : g ∣[(2 : ℤ)] T = f := hTT
  have hHS : h ∣[(2 : ℤ)] S = g := slash_two_S_squared g
  have hHT : h ∣[(2 : ℤ)] T = -h := by
    dsimp only [h, g]
    simp only [← SlashAction.slash_mul]
    rw [tst_relation, slash_two_neg_matrix,
      SlashAction.slash_mul, SlashAction.slash_mul, hS, SlashAction.neg_slash,
      SlashAction.neg_slash, hTinverse, SlashAction.slash_mul]
  change ∀ A : SL(2, ℤ), ((f * g * h) ^ 2) ∣[(12 : ℤ)] A = (f * g * h) ^ 2
  apply SlashInvariantForm.slash_action_generators_SL2Z
  · rw [show (12 : ℤ) = (2 : ℕ) * ((2 + 2) + 2 : ℤ) by norm_num,
      pow_slash_SL2, mul_slash_SL2, mul_slash_SL2, hS, hGS, hHS]
    ring
  · rw [show (12 : ℤ) = (2 : ℕ) * ((2 + 2) + 2 : ℤ) by norm_num,
      pow_slash_SL2, mul_slash_SL2, mul_slash_SL2, hGT, hHT]
    change (g * f * (-h)) ^ 2 = (f * g * h) ^ 2
    ring

theorem weight_two_vanishes
    (f : ℍ → ℂ) (hf : MDiff f)
    (hS : f ∣[(2 : ℤ)] S = -f)
    (hTT : (f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] T = f)
    (hlim : Tendsto (fun z : ℍ =>
      (f z * (f ∣[(2 : ℤ)] T) z * ((f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) z) ^ 2 /
        ModularForm.discriminant z) atImInfty (𝓝 0)) :
    f = 0 := by
  let g := f ∣[(2 : ℤ)] T
  let h := g ∣[(2 : ℤ)] S
  let P : ℍ → ℂ := (f * g * h) ^ 2
  have hg : MDiff g := hf.slash _ _
  have hh : MDiff h := hg.slash _ _
  have hP : MDiff P := ((hf.mul hg).mul hh).pow _
  have hslash : ∀ A : SL(2, ℤ), P ∣[(12 : ℤ)] A = P :=
    weight_twelve_product_invariant f hS hTT
  have hP0 : IsZeroAtImInfty P := by
    have hΔ := ModularForm.discriminant_isZeroAtImInfty
    have e := hlim.mul hΔ
    rw [mul_zero] at e
    refine e.congr (fun z => ?_)
    change (P z / ModularForm.discriminant z) * ModularForm.discriminant z = P z
    exact div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero z)
  let F : CuspForm 𝒮ℒ 12 :=
    { toFun := P
      slash_action_eq' := fun A hA => by
        obtain ⟨A, rfl⟩ := hA
        exact hslash A
      holo' := hP
      zero_at_cusps' := fun hc => by
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro A _
        rw [hslash]
        exact hP0 }
  let G : ModularForm 𝒮ℒ 0 := F.discriminantEquiv
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const G
  have hCG (z : ℍ) : P z / ModularForm.discriminant z = c := by
    have e := congrFun hc z
    exact e
  have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := c))
    (hlim.congr fun z => hCG z)
  have hp0 : f * g * h = 0 := by
    ext z
    have e := (hCG z).trans hc0
    have hz := (div_eq_zero_iff.mp e).resolve_right (ModularForm.discriminant_ne_zero z)
    simpa [P] using hz
  rcases (UpperHalfPlane.mul_eq_zero_iff (hf.mul hg) hh).mp hp0 with hp | hp
  · rcases (UpperHalfPlane.mul_eq_zero_iff hf hg).mp hp with hp | hp
    · exact hp
    · exact slash_two_eq_zero hp
  · exact slash_two_eq_zero (slash_two_eq_zero hp)

end GoldbachJacobiFourSquares
end

-- Source: Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.CuspDecay (public goldbach repository).
section
namespace GoldbachJacobiFourSquares

open Asymptotics Complex EisensteinSeries Filter ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

private theorem tendsto_dilate (r : ℝ) (hr : 0 < r) :
    Tendsto (dilate r hr) atImInfty atImInfty := by
  change Tendsto (dilate r hr) atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa [Function.comp_def, dilate, atImInfty] using
    (tendsto_const_mul_atTop_of_pos hr).mpr
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)

private theorem im_T (z : ℍ) : (T • z).im = z.im := by
  rw [modular_T_smul]
  simp

private theorem tendsto_T : Tendsto (fun z : ℍ => T • z) atImInfty atImInfty := by
  change Tendsto (fun z : ℍ => T • z) atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, im_T, atImInfty] using
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)

private noncomputable def decay (z : ℍ) : ℝ := Real.exp (-π * z.im)
private noncomputable def twiceDecay (z : ℍ) : ℝ := Real.exp (-2 * π * z.im)

private theorem tendsto_decay (c : ℝ) (hc : c < 0) :
    Tendsto (fun z : ℍ => Real.exp (c * z.im)) atImInfty (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg hc (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop))

private theorem theta_sub_one_bigO :
    (fun z : ℍ => jacobiTheta z - 1) =O[atImInfty] decay :=
  isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto tendsto_coe_atImInfty

private theorem theta_tendsto : Tendsto (fun z : ℍ => jacobiTheta z) atImInfty (𝓝 1) := by
  have h := theta_sub_one_bigO.trans_tendsto (tendsto_decay (-π) (by linarith [Real.pi_pos]))
  simpa using h.add_const (1 : ℂ)

set_option maxHeartbeats 600000 in
private theorem E2_sub_one_bigO :
    (fun z : ℍ => E2 z - 1) =O[atImInfty] twiceDecay := by
  have hzero : IsZeroAtImInfty (fun z : ℍ => E2 z - 1) := by
    change Tendsto (fun z : ℍ => E2 z - 1) atImInfty (𝓝 0)
    simpa only [sub_self] using tendsto_E2_atImInfty.sub_const (1 : ℂ)
  have hper : Function.Periodic ((fun z : ℍ => E2 z - 1) ∘ ofComplex) 1 :=
    fun z => congrArg (fun t : ℂ => t - 1) (E2_periodic z)
  have hhol : MDiff (fun z : ℍ => E2 z - 1) := E2_mdifferentiable.sub mdifferentiable_const
  change (fun z : ℍ => E2 z - 1) =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * z.im))
  simpa only [div_one] using hzero.exp_decay_atImInfty one_pos hper hhol (hzero.isBigO_one ℝ)

private theorem jacobiDifference_bigO : jacobiDifference =O[atImInfty] decay := by
  let t : ℍ → ℂ := fun z => jacobiTheta z
  have ht : Tendsto t atImInfty (𝓝 1) := theta_tendsto
  have th : (fun z : ℍ => t z ^ 3 + t z ^ 2 + t z + 1) =O[atImInfty] (fun _ => (1 : ℝ)) :=
    ((((ht.pow 3).add (ht.pow 2)).add ht).add_const 1).isBigO_one ℝ
  have th4 : (fun z : ℍ => t z ^ 4 - 1) =O[atImInfty] decay := by
    simpa only [mul_one] using
      (theta_sub_one_bigO.mul th).congr_left (fun z => by dsimp [t]; ring)
  have h2 : (fun z : ℍ => E2 (twice z) - 1) =O[atImInfty] decay := by
    refine (E2_sub_one_bigO.comp_tendsto (tendsto_dilate 2 (by norm_num))).trans ?_
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    change ‖Real.exp (-2 * π * (twice z).im)‖ ≤ 1 * ‖Real.exp (-π * z.im)‖
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    apply Real.exp_le_exp.mpr
    change -2 * π * (((2 : ℝ) : ℂ) * z).im ≤ -π * z.im
    norm_num [mul_im]
    nlinarith [mul_pos Real.pi_pos z.im_pos]
  have h1 : (fun z : ℍ => E2 (half z) - 1) =O[atImInfty] decay := by
    refine (E2_sub_one_bigO.comp_tendsto (tendsto_dilate (1 / 2) (by norm_num))).congr_right ?_
    intro z
    change Real.exp (-2 * π * (half z).im) = Real.exp (-π * z.im)
    congr 1
    change -2 * π * ((((1 / 2 : ℝ) : ℂ) * z).im) = -π * z.im
    simp [mul_im]
    ring
  have he : (fun z : ℍ => eisensteinCombination z - 1) =O[atImInfty] decay := by
    refine (((h2.const_mul_left (4 : ℂ)).sub h1).const_mul_left ((3 : ℂ)⁻¹)).congr_left ?_
    intro z
    simp only [eisensteinCombination]
    ring
  refine (th4.sub he).congr_left fun z => ?_
  simp [jacobiDifference, t]

private theorem slash_T_bigO :
    (jacobiDifference ∣[(2 : ℤ)] T) =O[atImInfty] decay := by
  have h := jacobiDifference_bigO.comp_tendsto tendsto_T
  refine (h.congr_right ?_).congr_left ?_
  · intro z
    change Real.exp (-π * (T • z).im) = Real.exp (-π * z.im)
    rw [im_T]
  · intro z
    have hz : denom T z = 1 := by simp [denom]
    simp [SL_slash_apply, hz]

private theorem slash_TS_tendsto :
    Tendsto ((jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) atImInfty (𝓝 0) := by
  have htheta := ((theta_tendsto.comp (tendsto_dilate (1 / 4) (by norm_num))).sub theta_tendsto).pow 4
  have hE := (tendsto_E2_atImInfty.comp (tendsto_dilate (1 / 2) (by norm_num))).sub
    (tendsto_E2_atImInfty.comp ((tendsto_dilate (1 / 2) (by norm_num)).comp tendsto_T))
  have h := (htheta.neg).sub (hE.div_const (3 : ℂ))
  rw [show (-((1 : ℂ) - 1) ^ 4 - ((1 : ℂ) - 1) / 3) = 0 by norm_num] at h
  exact h.congr (fun z => (jacobiDifference_TS z).symm)

theorem jacobiTheta_fourth (z : ℍ) : jacobiTheta z ^ 4 = eisensteinCombination z := by
  have hP : (fun w : ℍ => (jacobiDifference w * (jacobiDifference ∣[(2 : ℤ)] T) w *
      ((jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) w) ^ 2) =O[atImInfty]
      (fun w : ℍ => Real.exp (-4 * π * w.im)) := by
    refine (((jacobiDifference_bigO.mul slash_T_bigO).mul
      (slash_TS_tendsto.isBigO_one ℝ)).pow 2).congr_right ?_
    intro w
    change (Real.exp (-π * w.im) * Real.exp (-π * w.im) * 1) ^ 2 = _
    simp only [mul_one, ← Real.exp_add, pow_two]
    congr 1
    ring
  have hsmall : (fun w : ℍ => Real.exp (-4 * π * w.im)) =o[atImInfty] twiceDecay := by
    apply (isLittleO_iff_tendsto (fun w h => (Real.exp_pos _).ne' h |>.elim)).mpr
    refine (tendsto_decay (-2 * π) (by linarith [Real.pi_pos])).congr fun w => ?_
    change Real.exp (-2 * π * w.im) = Real.exp (-4 * π * w.im) / Real.exp (-2 * π * w.im)
    rw [← Real.exp_sub]
    congr 1
    ring
  have hΔ : twiceDecay =O[atImInfty] ModularForm.discriminant :=
    ModularForm.exp_isBigO_discriminant
  have hlim := (hP.trans_isLittleO (hsmall.trans_isBigO hΔ)).tendsto_div_nhds_zero
  have hvan := weight_two_vanishes _ holo_jacobiDifference jacobiDifference_S
    jacobiDifference_T_squared hlim
  exact sub_eq_zero.mp (congrFun hvan z)

end GoldbachJacobiFourSquares
end

-- Source: Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula (public goldbach repository).
section
open GoldbachJacobiFourSquares

private theorem jacobiVectorCount : (letI := Classical.propDecidable;
∀ n : ℕ, 1 ≤ n →
  Nat.card {v : Fin 4 → ℤ // Finset.sum Finset.univ (fun i : Fin 4 => (v i) ^ 2) = (n : ℤ)} =
    8 * Finset.sum ((Nat.divisors n).filter (fun d : ℕ => ¬(4 ∣ d))) (fun d : ℕ => d)) := by
  classical
  intro n hn
  have he := coefficients_unique_qParam_two hasSum_representations (fun z => by
    rw [jacobiTheta_fourth z]
    exact hasSum_divisorCoefficient z)
  have h := congrFun he n
  rw [GoldbachJacobiFourSquares.divisorCoefficient, ite_eq_right (by omega : n ≠ 0)] at h
  rw [← GoldbachJacobiFourSquares.representations_eq n]
  norm_cast at h
  convert h using 1
  congr 1
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_filter]
  · intro d hd
    rfl
end


theorem Conjectures.Goldbach.Jacobi1834FourSquareRepresentationFormula : (letI := Classical.propDecidable;
∀ n : ℕ, 1 ≤ n →
  let B : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ);
  let r4 : ℕ := (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun t =>
    t.1.1 ^ 2 + t.1.2 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ))).card;
  r4 = 8 * Finset.sum ((Nat.divisors n).filter (fun d => ¬ (4 ∣ d))) (fun d => d)) := by
  classical
  intro n hn
  letI := Classical.propDecidable
  let B := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let S := (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t =>
    t.1.1 ^ 2 + t.1.2 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ))
  let V := {v : Fin 4 → ℤ // ∑ i, v i ^ 2 = (n : ℤ)}
  change S.card = _
  have hcoords (v : V) : ∀ i, v.val i ∈ B := by
    have h := v.property
    rw [Fin.sum_univ_four] at h
    intro i
    change v.val i ∈ Finset.Icc _ _
    rw [Finset.mem_Icc]
    have hnn : (1:ℤ) ≤ n := by exact_mod_cast hn
    have bound : ∀ z : ℤ, z^2 ≤ (n:ℤ) → -(n:ℤ) ≤ z ∧ z ≤ n := by
      intro z hz
      constructor <;> by_contra! contra <;> first | nlinarith [mul_nonneg (show 0 ≤ -z by linarith) (show 0 ≤ -z-1 by linarith)] | nlinarith [mul_nonneg (show 0 ≤ z by linarith) (show 0 ≤ z-1 by linarith)]
    apply bound
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v.val 0), sq_nonneg (v.val 1), sq_nonneg (v.val 2), sq_nonneg (v.val 3)]
  let equiv : S ≃ V := {
    toFun := fun t => ⟨![t.val.1.1,t.val.1.2,t.val.2.1,t.val.2.2], by
      have h := (Finset.mem_filter.mp t.property).2
      simpa [Fin.sum_univ_four] using h⟩
    invFun := fun v => ⟨((v.val 0,v.val 1),(v.val 2,v.val 3)), by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hcoords v 0,hcoords v 1⟩,Finset.mem_product.mpr ⟨hcoords v 2,hcoords v 3⟩⟩,
        by simpa [Fin.sum_univ_four] using v.property⟩⟩
    left_inv := fun t => by apply Subtype.ext; rfl
    right_inv := fun v => by apply Subtype.ext; funext i; fin_cases i <;> rfl }
  calc
    S.card = Nat.card V := by simpa using Nat.card_congr equiv
    _ = _ := jacobiVectorCount n hn
