import Mathlib

open scoped BigOperators Topology Classical
open MeasureTheory Filter Set

namespace ConcentratedDigammaSeries
noncomputable section

private theorem profile_norm_le {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    x ^ p * Real.exp (-84 * x) ≤ (p / (84 * Real.exp 1)) ^ p := by
  have h1 : 84 * x / p ≤ Real.exp (84 * x / p) / Real.exp 1 := by
    have h := Real.add_one_le_exp (84 * x / p - 1)
    rwa [sub_add_cancel, Real.exp_sub] at h
  have h2 : x ≤ (p / (84 * Real.exp 1)) * Real.exp (84 * x / p) := by
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ p / 84 by positivity)
    have hl : p / 84 * (84 * x / p) = x := by field_simp [hp.ne']
    have hr : p / 84 * (Real.exp (84 * x / p) / Real.exp 1) =
        (p / (84 * Real.exp 1)) * Real.exp (84 * x / p) := by ring
    rwa [hl, hr] at hm
  have h3 : x ^ p ≤ ((p / (84 * Real.exp 1)) * Real.exp (84 * x / p)) ^ p :=
    Real.rpow_le_rpow hx.le h2 hp.le
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    div_mul_cancel₀ _ hp.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-84 * x)).le
  rw [mul_assoc, ← Real.exp_add, show 84 * x + -84 * x = 0 by ring, Real.exp_zero, mul_one] at h4
  exact h4

private theorem exp_sub_le_mul {d b u : ℝ} (hdb : d ≤ b) (hu : 0 ≤ u) :
    0 ≤ Real.exp (-d * u) - Real.exp (-b * u) ∧
      Real.exp (-d * u) - Real.exp (-b * u) ≤ (b - d) * u * Real.exp (-d * u) := by
  have hdiff : Real.exp (-d * u) - Real.exp (-b * u) =
      Real.exp (-d * u) * (1 - Real.exp (-((b - d) * u))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have hnonneg : 0 ≤ 1 - Real.exp (-((b - d) * u)) := by
    have hle : Real.exp (-((b - d) * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hupper : 1 - Real.exp (-((b - d) * u)) ≤ (b - d) * u := by
    have h := Real.add_one_le_exp (-((b - d) * u))
    linarith
  rw [hdiff]
  exact ⟨mul_nonneg (Real.exp_pos _).le hnonneg, by
    rw [mul_comm ((b - d) * u)]
    exact mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le⟩

private theorem tendsto_exp_neg_mul_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x : ℝ => Real.exp (-θ * x)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hθ)
  refine h.congr fun x => ?_
  simp only [Function.comp_def, id_eq, neg_mul]

private theorem tendsto_id_mul_exp_neg_mul_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x : ℝ => x * Real.exp (-θ * x)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hθ)).div_const θ
  rw [zero_div] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_def, id_eq, pow_one, neg_mul]
  field_simp [hθ.ne']

private theorem integrableOn_exp_neg_mul_id {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * x) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ => (2 / θ) * Real.exp (-(θ / 2) * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(θ / 2) < 0) 0).const_mul (2 / θ)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hx0.le)]
  have hexp : θ / 2 * x ≤ Real.exp (θ / 2 * x) := by linarith [Real.add_one_le_exp (θ / 2 * x)]
  have hxle : x ≤ (2 / θ) * Real.exp (θ / 2 * x) := by
    have hm := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 2 / θ by positivity)
    have hl : 2 / θ * (θ / 2 * x) = x := by field_simp [hθ.ne']
    rwa [hl] at hm
  calc
    Real.exp (-θ * x) * x ≤ Real.exp (-θ * x) * ((2 / θ) * Real.exp (θ / 2 * x)) :=
      mul_le_mul_of_nonneg_left hxle (Real.exp_pos _).le
    _ = (2 / θ) * (Real.exp (-θ * x) * Real.exp (θ / 2 * x)) := by ring
    _ = (2 / θ) * Real.exp (-(θ / 2) * x) := by
        rw [← Real.exp_add]; congr 2; ring

private theorem integral_Ioi_exp_neg_mul_id {θ : ℝ} (hθ : 0 < θ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * x) = 1 / θ ^ 2 := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  let G : ℝ → ℝ := fun x => -(x / θ + 1 / θ ^ 2) * Real.exp (-θ * x)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (Real.exp (-θ * x) * x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(t / θ + 1 / θ ^ 2)) (-(1 / θ)) x :=
      (((hasDerivAt_id x).div_const θ).add_const (1 / θ ^ 2)).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * x) * (-θ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -θ * t) (-θ) x := by
        simpa using (hasDerivAt_id x).const_mul (-θ)
      exact h1.exp
    refine (hlin.mul hexp).congr_deriv ?_
    field_simp [hθ0]
    ring
  have hcont : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
    unfold G; fun_prop
  have htend : Tendsto G atTop (𝓝 0) := by
    have h1 := (tendsto_id_mul_exp_neg_mul_atTop hθ).const_mul (-(1 / θ))
    have h0 := (tendsto_exp_neg_mul_atTop hθ).const_mul (-(1 / θ ^ 2))
    have hsum := h1.add h0
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun x => ?_
    dsimp only [G]; ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (integrableOn_exp_neg_mul_id hθ) htend
  simp only [G, zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hres
  exact hres

private theorem telescoping_inv_sq_tail {d : ℝ} (hd : 0 < d) {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun m : ℕ => 1 / (d + 2 * ((K + m : ℕ) : ℝ)) ^ 2) ∧
      (∑' m : ℕ, 1 / (d + 2 * ((K + m : ℕ) : ℝ)) ^ 2) ≤ 1 / (2 * (d + 2 * ((K : ℝ) - 1))) := by
  let a : ℕ → ℝ := fun m => 1 / (2 * (d + 2 * ((K - 1 + m : ℕ) : ℝ)))
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => by dsimp only [a]; positivity)
      (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      (tendsto_const_div_atTop_nhds_zero_nat (1 / 4 : ℝ))
    dsimp only [a]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hle : (4 : ℝ) * m ≤ 2 * (d + 2 * ((K - 1 + m : ℕ) : ℝ)) := by
      have hkm : (m : ℝ) ≤ ((K - 1 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m (K - 1)
      linarith
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have htele : HasSum (fun m : ℕ => a m - a (m + 1)) (a 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ n : ℕ, ∑ m ∈ Finset.range n, (a m - a (m + 1)) = a 0 - a n := fun n =>
        Finset.sum_range_sub' a n
      simp_rw [hsum]
      simpa using tendsto_const_nhds.sub ha_tend
    · intro m
      dsimp only [a]
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hle : ((K - 1 + m : ℕ) : ℝ) ≤ ((K - 1 + (m + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
  have hle_term : ∀ m : ℕ, 1 / (d + 2 * ((K + m : ℕ) : ℝ)) ^ 2 ≤ a m - a (m + 1) := by
    intro m
    dsimp only [a]
    have hK1 : ((K - 1 + (m + 1) : ℕ) : ℝ) = ((K + m : ℕ) : ℝ) := by
      exact_mod_cast (show K - 1 + (m + 1) = K + m by omega)
    have hK0 : ((K - 1 + m : ℕ) : ℝ) = ((K + m : ℕ) : ℝ) - 1 := by
      have : K - 1 + m + 1 = K + m := by omega
      have hcast : ((K - 1 + m + 1 : ℕ) : ℝ) = ((K + m : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢; linarith
    rw [hK1, hK0]
    set c : ℝ := d + 2 * ((K + m : ℕ) : ℝ)
    have hc : 2 < c := by
      have h1 : (1 : ℝ) ≤ ((K + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K + m by omega)
      dsimp only [c]; linarith
    have hc2 : 0 < c - 2 := by linarith
    have heq : 1 / (2 * (d + 2 * (((K + m : ℕ) : ℝ) - 1))) - 1 / (2 * c) = 1 / ((c - 2) * c) := by
      have hrew : d + 2 * (((K + m : ℕ) : ℝ) - 1) = c - 2 := by dsimp only [c]; ring
      rw [hrew]
      field_simp [hc2.ne', (show c ≠ 0 by linarith)]
      ring
    rw [heq]
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hc2 (by linarith))
    nlinarith
  have hsum : Summable (fun m : ℕ => 1 / (d + 2 * ((K + m : ℕ) : ℝ)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle_term htele.summable
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hle_term htele.summable
  rw [htele.tsum_eq] at hle
  have ha0 : a 0 = 1 / (2 * (d + 2 * ((K : ℝ) - 1))) := by
    dsimp only [a]
    rw [add_zero, Nat.cast_sub hK, Nat.cast_one]
  rwa [ha0] at hle

end
end ConcentratedDigammaSeries

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDigammaMomentSeries : (by
  classical
  exact
    let F := fun (N j : ℕ) (η θ u : ℝ) =>
      let x := Real.exp u/(N : ℝ)
      let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
      ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))
    ∀ (N j K : ℕ) (η θ a : ℝ), 2 ≤ N → 1 ≤ K →
      0 < η → η ≤ 1/16 → 0 ≤ a →
      let p : ℝ := 1+η+(j : ℝ)
      let d : ℝ := 1/2+a+η
      let b : ℝ := 3+a
      let f := fun u : ℝ =>
        (((Real.exp (-d*u)-Real.exp (-b*u))/(1-Real.exp (-2*u)) : ℝ) : ℂ)*
          F N j η θ u
      let summand := fun k : ℕ =>
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          ((Real.exp (-(d+2*(k : ℝ))*u)-Real.exp (-(b+2*(k : ℝ))*u) : ℝ) : ℂ)*
            F N j η θ u
      MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
      HasSum summand (∫ u : ℝ in Set.Ioi (0 : ℝ), f u) ∧
      ‖(∫ u : ℝ in Set.Ioi (0 : ℝ), f u)-∑ k ∈ Finset.range K, summand k‖ ≤
        (p/(84*Real.exp 1))^p*(b-d)/(2*(d+2*((K : ℝ)-1)))) := by
  classical
  dsimp only
  intro N j K η θ a hN hK hη hη1 ha
  set p : ℝ := 1 + η + (j : ℝ)
  set d : ℝ := 1 / 2 + a + η
  set b : ℝ := 3 + a
  have hp : 0 < p := by dsimp only [p]; positivity
  have hd : 0 < d := by dsimp only [d]; linarith
  have hdb : d ≤ b := by dsimp only [d, b]; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let M : ℝ := (p / (84 * Real.exp 1)) ^ p
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let F : ℝ → ℂ := fun u =>
    let x := Real.exp u / (N : ℝ)
    let rate : ℂ := (84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I
    ((x ^ p : ℝ) : ℂ) * Complex.exp (-rate * (x : ℂ))
  let g : ℕ → ℝ → ℂ := fun k u =>
    ((Real.exp (-(d + 2 * (k : ℝ)) * u) - Real.exp (-(b + 2 * (k : ℝ)) * u) : ℝ) : ℂ) * F u
  let f : ℝ → ℂ := fun u =>
    (((Real.exp (-d * u) - Real.exp (-b * u)) / (1 - Real.exp (-2 * u)) : ℝ) : ℂ) * F u
  have hF_cont : Continuous F := by
    unfold F
    have hx : Continuous (fun u : ℝ => Real.exp u / (N : ℝ)) :=
      Real.continuous_exp.div_const (N : ℝ)
    have hpow : Continuous (fun u : ℝ => (Real.exp u / (N : ℝ)) ^ p) :=
      hx.rpow_const fun u => Or.inl (div_pos (Real.exp_pos u) hNpos).ne'
    have hexp : Continuous (fun u : ℝ => Complex.exp
        (-((84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hx))
    exact (Complex.continuous_ofReal.comp hpow).mul hexp
  have hF_norm : ∀ u : ℝ, ‖F u‖ ≤ M := by
    intro u
    dsimp only [F, M]
    set x : ℝ := Real.exp u / (N : ℝ)
    have hx : 0 < x := div_pos (Real.exp_pos u) hNpos
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le p),
      Complex.norm_exp]
    have hre : (-((84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) * (x : ℂ)).re = -84 * x := by
      simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
    exact ConcentratedDigammaSeries.profile_norm_le hp hx
  have hg_bound : ∀ (k : ℕ) (u : ℝ), u ∈ Ioi (0 : ℝ) →
      ‖g k u‖ ≤ M * (b - d) * (Real.exp (-(d + 2 * (k : ℝ)) * u) * u) := by
    intro k u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hkd : d + 2 * (k : ℝ) ≤ b + 2 * (k : ℝ) := by linarith
    have hsub := ConcentratedDigammaSeries.exp_sub_le_mul hkd hu0
    have hdiff_eq : b + 2 * (k : ℝ) - (d + 2 * (k : ℝ)) = b - d := by ring
    rw [hdiff_eq] at hsub
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub.1]
    calc
      (Real.exp (-(d + 2 * (k : ℝ)) * u) - Real.exp (-(b + 2 * (k : ℝ)) * u)) * ‖F u‖
        ≤ ((b - d) * u * Real.exp (-(d + 2 * (k : ℝ)) * u)) * M :=
          mul_le_mul hsub.2 (hF_norm u) (norm_nonneg _) (mul_nonneg (mul_nonneg (by linarith) hu0) (Real.exp_pos _).le)
      _ = M * (b - d) * (Real.exp (-(d + 2 * (k : ℝ)) * u) * u) := by ring
  have hg_int : ∀ k : ℕ, IntegrableOn (g k) (Ioi (0 : ℝ)) := by
    intro k
    have hθ : 0 < d + 2 * (k : ℝ) := by positivity
    have hdom : IntegrableOn (fun u : ℝ => M * (b - d) * (Real.exp (-(d + 2 * (k : ℝ)) * u) * u))
        (Ioi (0 : ℝ)) :=
      (ConcentratedDigammaSeries.integrableOn_exp_neg_mul_id hθ).const_mul (M * (b - d))
    refine hdom.mono' ?_ ?_
    · have hc : Continuous (g k) := by
        unfold g
        exact (Complex.continuous_ofReal.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul hF_cont
      exact hc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hg_bound k u hu
  have hg_norm_int : ∀ k : ℕ,
      (∫ u in Ioi (0 : ℝ), ‖g k u‖) ≤ M * (b - d) * (1 / (d + 2 * (k : ℝ)) ^ 2) := by
    intro k
    have hθ : 0 < d + 2 * (k : ℝ) := by positivity
    have hdom := (ConcentratedDigammaSeries.integrableOn_exp_neg_mul_id hθ).const_mul (M * (b - d))
    calc
      (∫ u in Ioi (0 : ℝ), ‖g k u‖)
        ≤ ∫ u in Ioi (0 : ℝ), M * (b - d) * (Real.exp (-(d + 2 * (k : ℝ)) * u) * u) := by
          refine integral_mono_ae (hg_int k).norm hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact hg_bound k u hu
      _ = M * (b - d) * (∫ u in Ioi (0 : ℝ), Real.exp (-(d + 2 * (k : ℝ)) * u) * u) :=
          integral_const_mul _ _
      _ = M * (b - d) * (1 / (d + 2 * (k : ℝ)) ^ 2) := by
          rw [ConcentratedDigammaSeries.integral_Ioi_exp_neg_mul_id hθ]
  have hsum_inv_sq : Summable (fun k : ℕ => 1 / (d + 2 * (k : ℝ)) ^ 2) := by
    have h1 := (ConcentratedDigammaSeries.telescoping_inv_sq_tail hd (K := 1) le_rfl).1
    exact (summable_nat_add_iff 1).mp (h1.congr fun m => by push_cast; ring_nf)
  have hsum_norm : Summable (fun k : ℕ => ∫ u in Ioi (0 : ℝ), ‖g k u‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      hg_norm_int (hsum_inv_sq.mul_left (M * (b - d)))
  have hpt_sum : ∀ u ∈ Ioi (0 : ℝ), HasSum (fun k : ℕ => g k u) (f u) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hr0 : 0 ≤ Real.exp (-2 * u) := (Real.exp_pos _).le
    have hr1 : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : HasSum (fun k : ℕ => (Real.exp (-2 * u)) ^ k) ((1 - Real.exp (-2 * u))⁻¹) :=
      hasSum_geometric_of_lt_one hr0 hr1
    have hreal : HasSum (fun k : ℕ => (Real.exp (-d * u) - Real.exp (-b * u)) * (Real.exp (-2 * u)) ^ k)
        ((Real.exp (-d * u) - Real.exp (-b * u)) / (1 - Real.exp (-2 * u))) := by
      rw [div_eq_mul_inv]
      exact hgeom.mul_left _
    have hC : HasSum (fun k : ℕ =>
        (((Real.exp (-d * u) - Real.exp (-b * u)) * (Real.exp (-2 * u)) ^ k : ℝ) : ℂ) * F u) (f u) :=
      (Complex.ofRealCLM.hasSum hreal).mul_right (F u)
    refine hC.congr_fun fun k => ?_
    dsimp only [g]
    congr 2
    rw [← Real.exp_nat_mul, sub_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring
  have htsum_eq : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), (∑' k : ℕ, g k u) = f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hpt_sum u hu).tsum_eq
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) := by
    let C0 : ℝ := M * max ((b - d) * Real.exp 2 / 2) 2
    have hdom : IntegrableOn (fun u : ℝ => C0 * Real.exp (-d * u)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -d < 0) 0).const_mul C0
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hnum : ContinuousOn (fun u : ℝ => Real.exp (-d * u) - Real.exp (-b * u)) (Ioi (0 : ℝ)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      have hden : ContinuousOn (fun u : ℝ => 1 - Real.exp (-2 * u)) (Ioi (0 : ℝ)) :=
        (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      have hne : ∀ u ∈ Ioi (0 : ℝ), 1 - Real.exp (-2 * u) ≠ 0 := fun u hu => by
        have hlt : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by have : 0 < u := hu; linarith)
        linarith
      exact (Complex.continuous_ofReal.comp_continuousOn (hnum.div hden hne)).mul hF_cont.continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hsub := ConcentratedDigammaSeries.exp_sub_le_mul hdb hu0.le
      have hden_pos : 0 < 1 - Real.exp (-2 * u) := by
        have hlt : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hsub.1 hden_pos.le)]
      have hfrac : (Real.exp (-d * u) - Real.exp (-b * u)) / (1 - Real.exp (-2 * u)) ≤
          max ((b - d) * Real.exp 2 / 2) 2 * Real.exp (-d * u) := by
        by_cases hu1 : u ≤ 1
        · have he1 : 2 * u ≤ Real.exp (2 * u) - 1 := by linarith [Real.add_one_le_exp (2 * u)]
          have he2 : 2 * u * Real.exp (-2 * u) ≤ 1 - Real.exp (-2 * u) := by
            have hm := mul_le_mul_of_nonneg_right he1 (Real.exp_pos (-2 * u)).le
            rw [sub_mul, one_mul, ← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero] at hm
            exact hm
          have he3 : Real.exp (-2) ≤ Real.exp (-2 * u) := Real.exp_le_exp.mpr (by linarith)
          have hden_lo : 2 * u * Real.exp (-2) ≤ 1 - Real.exp (-2 * u) :=
            (mul_le_mul_of_nonneg_left he3 (by linarith)).trans he2
          calc
            (Real.exp (-d * u) - Real.exp (-b * u)) / (1 - Real.exp (-2 * u))
              ≤ ((b - d) * u * Real.exp (-d * u)) / (2 * u * Real.exp (-2)) :=
                div_le_div₀ (mul_nonneg (mul_nonneg (by linarith) hu0.le) (Real.exp_pos _).le)
                  hsub.2 (by positivity) hden_lo
            _ = ((b - d) * Real.exp 2 / 2) * Real.exp (-d * u) := by
                rw [Real.exp_neg]; field_simp [hu0.ne', (Real.exp_pos 2).ne']
            _ ≤ max ((b - d) * Real.exp 2 / 2) 2 * Real.exp (-d * u) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        · have hu1' : 1 ≤ u := le_of_not_ge hu1
          have he2 : Real.exp (-2 * u) ≤ 1 / 2 := by
            have h1 : (2 : ℝ) ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
            have h2 : Real.exp (-2 * u) = (Real.exp (2 * u))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [h2, one_div]
            exact inv_anti₀ (by norm_num) h1
          have hden_lo : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * u) := by linarith
          calc
            (Real.exp (-d * u) - Real.exp (-b * u)) / (1 - Real.exp (-2 * u))
              ≤ Real.exp (-d * u) / (1 / 2) :=
                div_le_div₀ (Real.exp_pos _).le (by linarith [Real.exp_pos (-b * u)]) (by norm_num) hden_lo
            _ = 2 * Real.exp (-d * u) := by ring
            _ ≤ max ((b - d) * Real.exp 2 / 2) 2 * Real.exp (-d * u) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      calc
        (Real.exp (-d * u) - Real.exp (-b * u)) / (1 - Real.exp (-2 * u)) * ‖F u‖
          ≤ (max ((b - d) * Real.exp 2 / 2) 2 * Real.exp (-d * u)) * M :=
            mul_le_mul hfrac (hF_norm u) (norm_nonneg _)
              (mul_nonneg (le_trans (by norm_num) (le_max_right _ _)) (Real.exp_pos _).le)
        _ = C0 * Real.exp (-d * u) := by dsimp only [C0]; ring
  have hhasSum_tsum : HasSum (fun k : ℕ => ∫ u in Ioi (0 : ℝ), g k u)
      (∫ u in Ioi (0 : ℝ), ∑' k : ℕ, g k u) :=
    hasSum_integral_of_summable_integral_norm hg_int hsum_norm
  have hint_eq : (∫ u in Ioi (0 : ℝ), ∑' k : ℕ, g k u) = ∫ u in Ioi (0 : ℝ), f u :=
    integral_congr_ae htsum_eq
  rw [hint_eq] at hhasSum_tsum
  refine ⟨hf_int, hhasSum_tsum, ?_⟩
  have htail_hasSum : HasSum (fun m : ℕ => ∫ u in Ioi (0 : ℝ), g (K + m) u)
      ((∫ u in Ioi (0 : ℝ), f u) - ∑ k ∈ Finset.range K, ∫ u in Ioi (0 : ℝ), g k u) := by
    have h1 := (hasSum_nat_add_iff' K).mpr hhasSum_tsum
    refine h1.congr_fun fun m => ?_
    rw [add_comm]
  rw [← htail_hasSum.tsum_eq]
  have htail_norm_sum : Summable (fun m : ℕ => ‖∫ u in Ioi (0 : ℝ), g (K + m) u‖) := by
    have hshift : Summable (fun m : ℕ => ∫ u in Ioi (0 : ℝ), ‖g (K + m) u‖) :=
      ((summable_nat_add_iff K).mpr hsum_norm).congr fun m => by rw [add_comm]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => norm_integral_le_integral_norm _) hshift
  obtain ⟨htele_sum, htele_le⟩ := ConcentratedDigammaSeries.telescoping_inv_sq_tail hd hK
  calc
    ‖∑' m : ℕ, ∫ u in Ioi (0 : ℝ), g (K + m) u‖
      ≤ ∑' m : ℕ, ‖∫ u in Ioi (0 : ℝ), g (K + m) u‖ := norm_tsum_le_tsum_norm htail_norm_sum
    _ ≤ ∑' m : ℕ, M * (b - d) * (1 / (d + 2 * ((K + m : ℕ) : ℝ)) ^ 2) := by
        refine htail_norm_sum.tsum_le_tsum (fun m => ?_) (htele_sum.mul_left (M * (b - d)))
        exact (norm_integral_le_integral_norm _).trans (hg_norm_int (K + m))
    _ = M * (b - d) * ∑' m : ℕ, 1 / (d + 2 * ((K + m : ℕ) : ℝ)) ^ 2 := tsum_mul_left
    _ ≤ M * (b - d) * (1 / (2 * (d + 2 * ((K : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left htele_le (mul_nonneg hM (by linarith))
    _ = M * (b - d) / (2 * (d + 2 * ((K : ℝ) - 1))) := by ring
