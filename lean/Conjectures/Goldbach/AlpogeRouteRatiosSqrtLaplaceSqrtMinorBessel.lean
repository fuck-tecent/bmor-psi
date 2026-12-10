import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorArc

/-!
# Bessel bound for the minor part of the square-root series

Apply the pointwise minor-arc theorem (47217c283) with a rounded cutoff.
The weights are dominated by the usual Laplace weights at twice the
scale. We use subfish-zhou's `nat_fourier_bessel`, `series_energy` and
`mangoldt_series_energy` from GrhGoldbachExceptionDensity (bda6b09d2).
-/

open MeasureTheory AddCircle GoldbachDensityCircle


namespace MinorBesselLaplace

private theorem floor_bound {X : ℝ} (hx : 1 ≤ X) :
    let Q := ⌊X^(1/10:ℝ)⌋₊
    X/(Q:ℝ)^(1/4:ℝ) + X^(7/8:ℝ)*(Q:ℝ)^(1/4:ℝ) ≤ 3 * X^(39/40:ℝ) := by
  intro Q
  have hx0 := zero_lt_one.trans_le hx
  have hq : 1 ≤ Q := (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hx (by norm_num))
  have hq1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have he : (X^(1/10:ℝ))^(1/4:ℝ) = X^(1/40:ℝ) := by
    rw [← Real.rpow_mul hx0.le]; norm_num
  have hu : (Q:ℝ)^(1/4:ℝ) ≤ X^(1/40:ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg Q) (Nat.floor_le (by positivity)) (by norm_num)).trans_eq he
  have hl : X^(1/40:ℝ) ≤ 2*(Q:ℝ)^(1/4:ℝ) := by
    have ht : X^(1/10:ℝ) ≤ 2*(Q:ℝ) := by
      have ht' : X^(1/10:ℝ) < (Q:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    rw [← he]
    refine (Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg Q)]
    gcongr
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/4:ℝ) ≤ 1))
  have h₁ : X/(Q:ℝ)^(1/4:ℝ) ≤ 2*X^(39/40:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      X = X^(39/40:ℝ)*X^(1/40:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ X^(39/40:ℝ)*(2*(Q:ℝ)^(1/4:ℝ)) := by gcongr
      _ = _ := by ring
  have h₂ : X^(7/8:ℝ)*(Q:ℝ)^(1/4:ℝ) ≤ X^(39/40:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ X^(7/8:ℝ))).trans ?_
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  linarith only [h₁,h₂]

private theorem energy_bound {w : ℕ → ℂ} {X : ℝ} (hx : 1 ≤ X)
    (hw : ∀ n, ‖w n‖ ≤ ‖mangoldtWeight (2*X) n‖) :
    Summable (fun n => ‖w n‖) ∧
    (∫ t, ‖positiveFrequencySeries w t‖^2 ∂haarAddCircle) ≤
      (84:ℝ)^2*3 * X^(1+1/40:ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  have ht : 1 ≤ 2*X := by linarith
  have hs := mangoldtWeight_summable ht
  have hs' := hs.of_nonneg_of_le (fun n => norm_nonneg _) hw
  have hsq : Summable (fun n => ‖mangoldtWeight (2*X) n‖^2) := by
    have h := hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    simpa only [sq, Function.comp_def] using
      (h.comp_injective (show Function.Injective (fun n : ℕ => (n,n)) from fun _ _ h => (Prod.mk.inj h).1))
  refine ⟨hs', ?_⟩
  have hle (n : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (hw n) 2
  have hlog : Real.log (2*X)+2 ≤ 84*X^(1/80:ℝ) := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith only [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
      Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1/80),
      Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/80)]
  have he : (X^(1/80:ℝ))^2 = X^(1/40:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  rw [series_energy hs']
  refine ((hsq.of_nonneg_of_le (fun _ => sq_nonneg _) hle).tsum_le_tsum hle hsq).trans ?_
  rw [← series_energy hs]
  refine (mangoldt_series_energy ht).trans ?_
  calc
    _ ≤ (84*X^(1/80:ℝ))^2 * (3*X) := by
      have hp := Real.log_nonneg ht
      have h : 2*X + 1 ≤ 3*X := by linarith
      gcongr
    _ = _ := by rw [mul_pow, he, Real.rpow_add hx0, Real.rpow_one]; ring

end MinorBesselLaplace

open MinorBesselLaplace

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorBessel : (by
  classical
  exact
    letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let Λ := ArithmeticFunction.vonMangoldt
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let w := fun (X : ℝ) (n : ℕ) =>
      (Real.sqrt ((n : ℝ)/X)*Λ n*Real.exp (-(n : ℝ)/X) : ℂ)
    let D := fun (Y t : ℝ) =>
      ∑' n : ℕ, (Λ n : ℂ)*(Real.exp (-(n : ℝ)/Y) : ℂ)*e (t*(n : ℝ))
    let minor := fun (X : ℝ) (Q : ℕ) (t : ℝ) =>
      ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
        (Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)|
    let W := fun (X : ℝ) (t : AddCircle (1 : ℝ)) =>
      ∑' n : ℕ, w X n*fourier (n : ℤ) t
    let F := fun (X : ℕ) (t : AddCircle (1 : ℝ)) =>
      if minor (X : ℝ) ⌊(X : ℝ)^(1/10 : ℝ)⌋₊
          (AddCircle.equivIco (1 : ℝ) 0 t) then (W (X : ℝ) t)^2 else 0
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((∑ N ∈ Finset.Icc X (2*X), ‖fourierCoeff (F X) (N : ℤ)‖^2)/(X : ℝ)^3) ≤
        C*(X : ℝ)^(-1/40 : ℝ)) := by

  classical
  intro Λ e w D minor W F hGRH
  obtain ⟨C,hC,HM⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorArc hGRH
  refine ⟨(C*3)^2 * (84^2*3), by positivity, ?_⟩
  intro X hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 := zero_lt_one.trans_le hx
  let Q := ⌊(X:ℝ)^(1/10:ℝ)⌋₊
  have hq : 0 < Q := Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))
  let r (t : AddCircle (1:ℝ)) : ℝ := AddCircle.equivIco (1:ℝ) 0 t
  let S := {t | minor X Q (r t)}
  let U := W (X:ℝ)
  let B := C*3*(X:ℝ)^(39/40:ℝ)
  have hS : MeasurableSet S := by
    have hr : Measurable r :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable
    dsimp only [S,minor]
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun a => ?_
    refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt measurable_const ((hr.sub measurable_const).abs)
  have hw (n : ℕ) : ‖w X n‖ ≤ ‖mangoldtWeight (2*(X:ℝ)) n‖ := by
    have hl : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hz : 0 ≤ (n:ℝ)/X := by positivity
    have hs : Real.sqrt ((n:ℝ)/X) ≤ Real.exp ((n:ℝ)/(2*X)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [sq, ← Real.exp_add, show (n:ℝ)/(2*X)+(n:ℝ)/(2*X)=(n:ℝ)/X by ring]
      linarith only [Real.add_one_le_exp ((n:ℝ)/X)]
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg hl, Complex.norm_of_nonneg (Real.exp_pos _).le,
      GoldbachDensity.damped_norm]
    calc
      _ ≤ Real.exp ((n:ℝ)/(2*X))*Λ n*Real.exp (-(n:ℝ)/X) := by gcongr
      _ = _ := by
        rw [mul_comm _ (Λ n), mul_assoc, ← Real.exp_add,
          show (n:ℝ)/(2*X) + -(n:ℝ)/X = -(n:ℝ)/(2*X) by ring]
  obtain ⟨hs, henergy⟩ := energy_bound hx hw
  have hcont : Continuous U := series_continuous hs
  have hU : MemLp U 2 haarAddCircle :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF (t : AddCircle (1:ℝ)) : F X t = S.indicator (fun t => (U t)^2) t := by
    simp only [Set.indicator, S, Set.mem_ofPred_eq, F, Q, r, U]
  have hF2 : MemLp (F X) 2 haarAddCircle := by
    rw [funext hF]
    exact ((hcont.pow 2).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hS.nullMeasurableSet
  have hsup (t : AddCircle (1:ℝ)) (ht : t ∈ S) : ‖U t‖ ≤ B := by
    have heq : U t = ∑' n : ℕ, w X n * e (r t * (n:ℝ)) := by
      apply tsum_congr
      intro n
      have hc : (r t : AddCircle (1:ℝ)) = t := AddCircle.coe_equivIco
      congr 1
      rw [← hc, fourier_coe_apply, hc]
      dsimp only [e]
      push_cast
      congr 1
      ring
    rw [heq]
    refine (HM X Q (r t) hx hq ht).trans ?_
    exact (mul_le_mul_of_nonneg_left (floor_bound hx) hC.le).trans_eq
      (mul_assoc C 3 ((X:ℝ)^(39/40:ℝ))).symm
  have hi : (∫ t, ‖F X t‖^2 ∂haarAddCircle) ≤
      B^2 * (∫ t, ‖U t‖^2 ∂haarAddCircle) := by
    rw [← integral_const_mul]
    apply integral_mono hF2.norm.integrable_sq (hU.norm.integrable_sq.const_mul _)
    intro t
    change ‖F X t‖^2 ≤ B^2*‖U t‖^2
    rw [hF]
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, norm_pow, sq (‖U t‖^2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hsup t ht) 2)
        (sq_nonneg _)
    · rw [Set.indicator_of_notMem ht, norm_zero, zero_pow two_ne_zero]
      positivity
  apply (div_le_iff₀ (by positivity)).2
  refine (nat_fourier_bessel _ _ hF2).trans (hi.trans ?_)
  refine (mul_le_mul_of_nonneg_left henergy (sq_nonneg B)).trans_eq ?_
  have hp : ((X:ℝ)^(39/40:ℝ))^2 * (X:ℝ)^(1+1/40:ℝ) =
      (X:ℝ)^(-1/40:ℝ)*(X:ℝ)^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
      ← Real.rpow_natCast (X:ℝ) 3, ← Real.rpow_add hx0]
    norm_num
  dsimp only [B]
  rw [mul_pow]
  linear_combination ((C*3)^2 * (84^2*3)) * hp
