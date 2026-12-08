import Mathlib

theorem Conjectures.Goldbach.KcOmegaEulerProductHolomorphic : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let sb : ℤ → ℝ := fun b => ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
    let Pb : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let Phi : ℤ → ℂ → ℕ → ℂ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℂ)-1)*ξ/(((p:ℂ)-2)*((p:ℂ)-ξ)) else if p = 2 then (if Even b then 1 else 1/(2-ξ)) else 1
    let Phib : ℤ → ℂ → ℕ → ℂ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℂ)-1)*ξ/(((p:ℂ)-2)*(p:ℂ)) else if p = 2 then (if Even b then 1 else 1/2) else 1
    let Gpart : ℤ → ℂ → ℕ → ℂ := fun b ξ y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Complex.exp (ξ * (Real.log (1 - 1/(p:ℝ)) : ℂ)) * Phi b ξ p
    let Gbpart : ℤ → ℂ → ℕ → ℂ := fun b ξ y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Complex.exp (ξ * (Real.log (1 - 1/(p:ℝ)) : ℂ)) * Phib b ξ p
    ∀ b : ℤ, b ≠ 0 →
      (∃ G : ℂ → ℂ, (∀ ξ : ℂ, ‖ξ‖ < (Pb b : ℝ) → Filter.Tendsto (fun y : ℕ => Gpart b ξ y) Filter.atTop (nhds (G ξ))) ∧
        DifferentiableOn ℂ G {ξ : ℂ | ‖ξ‖ < (Pb b : ℝ)} ∧
        DifferentiableOn ℂ (fun ξ => Complex.exp (ξ * (sb b : ℂ)) * G ξ / Complex.Gamma (1 + ξ)) {ξ : ℂ | ‖ξ‖ < (Pb b : ℝ)} ∧
        DifferentiableOn ℂ (fun ξ => (Sb b : ℂ) * G ξ / Complex.Gamma (1 + ξ)) {ξ : ℂ | ‖ξ‖ < (Pb b : ℝ)}) ∧
      (∃ Gb : ℂ → ℂ, (∀ ξ : ℂ, Filter.Tendsto (fun y : ℕ => Gbpart b ξ y) Filter.atTop (nhds (Gb ξ))) ∧
        Differentiable ℂ Gb ∧
        Differentiable ℂ (fun ξ => Complex.exp (ξ * (sb b : ℂ)) * Gb ξ / Complex.Gamma (1 + ξ)) ∧
        Differentiable ℂ (fun ξ => (Sb b : ℂ) * Gb ξ / Complex.Gamma (1 + ξ)))) := by
  classical
  -- With t = 1/p, taking w = z or w = 0 gives the two Euler factors.
  have kcScaled {R t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 1/4)
      (hst : R*t ≤ 1/2) (z w : ℂ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
      ‖Complex.exp (z * (Real.log (1 - t) : ℂ)) *
        (1 + (z*(t:ℂ)*(1-t)) / ((1-2*(t:ℂ))*(1-w*t))) - 1‖ ≤
        (4*R^2 + 2*R + 4*R*(1+2*R) + 16*R^2)*t^2 := by
    have hR := (norm_nonneg z).trans hz
    have ht1 : t < 1 := by linarith
    have hlog := Real.abs_log_sub_add_sum_range_le (x := t) (by rwa [abs_of_nonneg ht]) 1
    simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one,
      abs_of_nonneg ht] at hlog
    have hlog' : |t + Real.log (1-t)| ≤ 2*t^2 := by
      refine hlog.trans ?_
      apply (div_le_iff₀ (by linarith : 0 < 1-t)).2
      change t^2 ≤ 2*t^2*(1-t)
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
    have hlognorm : |Real.log (1-t)| ≤ 2*t := by
      rw [abs_le] at hlog' ⊢
      have htq := mul_nonneg ht (show 0 ≤ 1-2*t by linarith)
      constructor <;> nlinarith [hlog'.1, hlog'.2]
    let u := z * (Real.log (1 - t) : ℂ)
    let D := (1-2*(t:ℂ))*(1-w*t)
    let A := (z*(t:ℂ)*(1-t)) / D
    have hnt : ‖(t:ℂ)‖ = t := by simp [Complex.norm_real, abs_of_nonneg ht, Real.norm_eq_abs]
    have hnu : ‖u‖ ≤ 2*R*t := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z‖ * |Real.log (1-t)| ≤ R * (2*t) := mul_le_mul hz hlognorm (abs_nonneg _) hR
           _ = _ := by ring
    have hun : ‖u‖ ≤ 1 := by linarith
    have hexp := Complex.norm_exp_sub_one_sub_id_le hun
    have hexp1 := Complex.norm_exp_sub_one_le hun
    have hwt : ‖w*(t:ℂ)‖ ≤ R*t := by
      rw [norm_mul, hnt]
      gcongr
    have hD1 : ‖1-2*(t:ℂ)‖ = 1-2*t := by
      rw [show (1-2*(t:ℂ)) = ((1-2*t:ℝ):ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hD2 : 1/2 ≤ ‖1-w*(t:ℂ)‖ := by
      have h := norm_sub_norm_le (1:ℂ) (w*(t:ℂ))
      rw [norm_one] at h
      linarith
    have hD : 1/4 ≤ ‖D‖ := by
      dsimp [D]
      rw [norm_mul, hD1]
      calc (1/4:ℝ) = (1/2)*(1/2) := by norm_num
           _ ≤ _ := mul_le_mul (by linarith) hD2 (by norm_num) (by linarith)
    have hDn : 0 < ‖D‖ := by linarith
    have hDn' : D ≠ 0 := norm_pos_iff.mp hDn
    have h1t : ‖(1:ℂ)-t‖ ≤ 1 := by
      rw [show (1:ℂ)-t = ((1-t:ℝ):ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have hA : ‖A‖ ≤ 4*R*t := by
      dsimp only [A]
      rw [norm_div, norm_mul, norm_mul, hnt, div_le_iff₀ hDn]
      calc
        _ ≤ R*t*1 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hR ht) (show 0 ≤ 4*‖D‖-1 by linarith)]
    have hbrack : ‖1+w-2*(t:ℂ)*w‖ ≤ 1+2*R := by
      calc
        _ ≤ ‖(1:ℂ)+w‖ + ‖2*(t:ℂ)*w‖ := norm_sub_le _ _
        _ ≤ (‖(1:ℂ)‖ + ‖w‖) + ‖2*(t:ℂ)*w‖ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by
          rw [norm_one, norm_mul, norm_mul, hnt]
          norm_num
          nlinarith [mul_nonneg (norm_nonneg w) (show 0 ≤ 1-2*t by linarith)]
    have hAd : ‖A-z*t‖ ≤ (4*R*(1+2*R))*t^2 := by
      have hid : A-z*t = z*(t:ℂ)^2*(1+w-2*t*w)/D := by
        dsimp only [A]
        field_simp [hDn']
        dsimp [D]
        ring
      rw [hid, norm_div, norm_mul, norm_mul, norm_pow, hnt, div_le_iff₀ hDn]
      calc
        _ ≤ R*t^2*(1+2*R) := by gcongr
        _ ≤ _ := by
          nlinarith [mul_nonneg (show 0 ≤ R*t^2*(1+2*R) by positivity)
            (show 0 ≤ 4*‖D‖-1 by linarith)]
    have huadd : ‖u+z*t‖ ≤ R*(2*t^2) := by
      rw [show u+z*t = z*((t+Real.log (1-t):ℝ):ℂ) by dsimp [u]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hz hlog' (abs_nonneg _) hR
    change ‖Complex.exp u * (1+A)-1‖ ≤ _
    -- Split off the opposite linear terms in the exponential and the rational factor.
    have he : Complex.exp u * (1+A)-1 =
        (Complex.exp u - 1 - u) + (u+z*t) + (A-z*t) + (Complex.exp u-1)*A := by ring
    rw [he]
    calc
      _ ≤ ‖Complex.exp u - 1 - u‖ + ‖u+z*t‖ + ‖A-z*t‖ + ‖(Complex.exp u-1)*A‖ := by
        apply (norm_add_le _ _).trans
        gcongr
        apply (norm_add_le _ _).trans
        gcongr
        exact norm_add_le _ _
      _ ≤ (2*R*t)^2 + R*(2*t^2) + (4*R*(1+2*R))*t^2 + (2*(2*R*t))*(4*R*t) := by
        rw [norm_mul]
        gcongr
        · exact hexp.trans (by gcongr)
        · exact hexp1.trans (by gcongr)
      _ = _ := by ring

  have kcTail (R : ℝ) : ∃ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop,
      ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖Complex.exp (z * (Real.log (1 - 1 / (p:ℝ)) : ℂ)) *
        (1 + ((p:ℂ)-1)*z/(((p:ℂ)-2)*((p:ℂ)-w))) - 1‖ ≤ C * (1/(p:ℝ)^2) := by
    refine ⟨4*R^2 + 2*R + 4*R*(1+2*R) + 16*R^2, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (2*R))
    filter_upwards [Filter.eventually_ge_atTop N] with p hp
    have hp' : (N:ℝ) ≤ p := by exact_mod_cast hp
    have hp4 : 4 < (p:ℝ) := (le_max_left _ _).trans_lt (hN.trans_le hp')
    have hpR : 2*R < (p:ℝ) := (le_max_right _ _).trans_lt (hN.trans_le hp')
    have hp0 : 0 < (p:ℝ) := by linarith
    intro z w hz hw
    have h := kcScaled (R := R) (t := 1/(p:ℝ)) (by positivity)
      ((div_le_iff₀ hp0).2 (by linarith)) (by rw [mul_one_div, div_le_iff₀ hp0]; linarith)
      z w hz hw
    push_cast at h
    rw [div_pow, one_pow] at h
    have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hconv (v : ℂ) : 1-v*(1/(p:ℂ)) = ((p:ℂ)-v)/p := by
      field_simp [hpC]
    rw [hconv, hconv, show (1:ℂ)-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp [hpC]] at h
    rw [show z*(1/(p:ℂ))*(((p:ℂ)-1)/p) /
        ((((p:ℂ)-2)/p)*(((p:ℂ)-w)/p)) = ((p:ℂ)-1)*z/(((p:ℂ)-2)*((p:ℂ)-w)) by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      calc
        _ = (((p:ℂ)-1)*z*(((p:ℂ)-w)⁻¹*((p:ℂ)-2)⁻¹)) *
          (((p:ℂ)⁻¹*p)*((p:ℂ)⁻¹*p)) := by ring
        _ = _ := by simp [hpC]] at h
    exact h
  -- The compact-set product criterion gives locally uniform convergence of the holomorphic products.
  have kcProd (U : Set ℂ) (hU : IsOpen U) (f : ℕ → ℂ → ℂ)
      (hf : ∀ n, DifferentiableOn ℂ (f n) U)
      (hbound : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
        ∀ z : ℂ, z ∈ U → ‖z‖ ≤ R → ‖f n z - 1‖ ≤ C * (1 / (n : ℝ)^2)) :
      ∃ G : ℂ → ℂ, (∀ z ∈ U, Filter.Tendsto
        (fun y : ℕ => ∏ n ∈ Finset.range y, f n z) Filter.atTop (nhds (G z))) ∧
        DifferentiableOn ℂ G U := by
    have hprod : HasProdLocallyUniformlyOn f (fun z => ∏' n, f n z) U := by
      apply hasProdLocallyUniformlyOn_of_forall_compact hU
      intro K hKU hK
      obtain ⟨R, hR, hzR⟩ := hK.isBounded.exists_pos_norm_le
      obtain ⟨C, hC⟩ := hbound R hR.le
      have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
      have hb : ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ K,
          ‖f n z - 1‖ ≤ C * (1 / (n : ℝ)^2) := by
        filter_upwards [hC] with n hn z hz using hn z (hKU hz) (hzR z hz)
      have h := Summable.hasProdUniformlyOn_nat_one_add
        (f := fun n z => f n z - 1) hK hsum hb
        (fun n => ((hf n).continuousOn.mono hKU).sub continuousOn_const)
      simpa only [add_sub_assoc, add_comm (1 : ℂ), sub_add_cancel] using h
    have H := hprod.tendstoLocallyUniformlyOn_finsetRange
    refine ⟨_, fun _ hz => H.tendsto_at hz, H.differentiableOn ?_ hU⟩
    exact Filter.Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun n _ => hf n
  let kcRad (b : ℤ) : ℕ :=
    sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}

  let kcDom (b : ℤ) (bar : Bool) : Set ℂ :=
    if bar then Set.univ else {z | ‖z‖ < (kcRad b : ℝ)}

  let kcFactor (b : ℤ) (bar : Bool) (p : ℕ) (z : ℂ) : ℂ :=
    if Nat.Prime p then Complex.exp (z * (Real.log (1 - 1/(p:ℝ)) : ℂ)) *
      (if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then
        1 + ((p:ℂ)-1)*z/(((p:ℂ)-2)*(if bar then (p:ℂ) else (p:ℂ)-z))
      else if p = 2 then (if Even b then 1 else if bar then 1/2 else 1/(2-z)) else 1)
    else 1

  -- The least omitted prime bounds every possible pole from below.
  have kcPole (b : ℤ) (p : ℕ) (hp : Nat.Prime p) (hd : ¬ ((p : ℤ) ∣ b))
      {z : ℂ} (hz : z ∈ kcDom b false) : (p : ℂ) - z ≠ 0 := by
    have hr : kcRad b ≤ p := Nat.sInf_le (show p ∈ {q : ℕ | Nat.Prime q ∧ ¬ ((q : ℤ) ∣ b)} from ⟨hp, hd⟩)
    change ‖z‖ < (kcRad b : ℝ) at hz
    intro h
    rw [← sub_eq_zero.mp h, Complex.norm_natCast] at hz
    exact (not_lt_of_ge (Nat.cast_le.mpr hr)) hz

  have kcDiffFactor (b : ℤ) (bar : Bool) (p : ℕ) :
      DifferentiableOn ℂ (kcFactor b bar p) (kcDom b bar) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun w => kcFactor b bar p w) z
    by_cases hp : Nat.Prime p
    · by_cases h : Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b)
      · have h2 : (p : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt h.2.1)
        have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        cases bar with
        | false =>
          have hden := mul_ne_zero h2 (kcPole b p hp h.2.2 hz)
          simp only [kcFactor, ite_eq_left hp, ite_eq_left h, Bool.false_eq_true, ite_false]
          fun_prop (disch := assumption)
        | true =>
          have hden := mul_ne_zero h2 h0
          simp only [kcFactor, ite_eq_left hp, ite_eq_left h, ite_true]
          fun_prop (disch := assumption)
      · by_cases h2 : p = 2
        · by_cases he : Even b
          · simp only [kcFactor, ite_eq_left hp, ite_eq_right h, ite_eq_left h2, ite_eq_left he]
            fun_prop
          · cases bar with
            | false =>
              have hden : (2 : ℂ) - z ≠ 0 := by
                simpa using kcPole b 2 Nat.prime_two (by simpa [even_iff_two_dvd] using he) hz
              simp only [kcFactor, ite_eq_left hp, ite_eq_right h, ite_eq_left h2, ite_eq_right he,
                Bool.false_eq_true, ite_false]
              fun_prop (disch := assumption)
            | true =>
              simp only [kcFactor, ite_eq_left hp, ite_eq_right h, ite_eq_left h2, ite_eq_right he, ite_true]
              fun_prop
        · simp only [kcFactor, ite_eq_left hp, ite_eq_right h, ite_eq_right h2]
          fun_prop
    · simp only [kcFactor, ite_eq_right hp]
      fun_prop

  have kcFactors (b : ℤ) (hb : b ≠ 0) (bar : Bool) : ∃ G : ℂ → ℂ,
      (∀ z ∈ kcDom b bar, Filter.Tendsto (fun y : ℕ => ∏ p ∈ Finset.range y,
        kcFactor b bar p z) Filter.atTop (nhds (G z))) ∧ DifferentiableOn ℂ G (kcDom b bar) := by
    apply kcProd _ _ _ (kcDiffFactor b bar)
    · intro R hR
      obtain ⟨C, hC⟩ := kcTail R
      refine ⟨max C 0, ?_⟩
      filter_upwards [hC, Filter.eventually_gt_atTop b.natAbs, Filter.eventually_gt_atTop 2] with p hC hpabs hp2
      intro z _ hz
      have hq : 0 ≤ 1 / (p : ℝ)^2 := by positivity
      by_cases hp : Nat.Prime p
      · have hd : ¬ ((p : ℤ) ∣ b) := fun h =>
          (not_le.mpr hpabs) (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp h))
        have hgood : Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) := ⟨hp, hp2, hd⟩
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C 0) hq)
        cases bar with
        | false =>
          simpa only [kcFactor, ite_eq_left hp, ite_eq_left hgood, Bool.false_eq_true, ite_false] using
            hC z z hz hz
        | true =>
          simpa only [kcFactor, ite_eq_left hp, ite_eq_left hgood, ite_true, sub_zero] using
            hC z 0 hz (by simpa using hR)
      · simpa only [kcFactor, ite_eq_right hp, sub_self, norm_zero] using
          mul_nonneg (le_max_right C 0) hq
    · cases bar with
      | false => exact isOpen_lt continuous_norm continuous_const
      | true => exact isOpen_univ
  intro C₂ Sb sb Pb Phi Phib Gpart Gbpart b hb
  have hΓ : Differentiable ℂ (fun z : ℂ => (Complex.Gamma (1 + z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_const (1 : ℂ)).add differentiable_id)
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp (z * (sb b : ℂ))) := by fun_prop
  constructor
  · obtain ⟨G, hlim, hdiff⟩ := kcFactors b hb false
    change DifferentiableOn ℂ G {z : ℂ | ‖z‖ < (Pb b : ℝ)} at hdiff
    refine ⟨G, ?_, hdiff, ?_, ?_⟩
    · intro z hz
      simpa only [Gpart, Phi, Finset.prod_filter, kcFactor, Bool.false_eq_true, ite_false] using
        hlim z hz
    · simpa only [div_eq_mul_inv, Pi.mul_def] using (he.differentiableOn.mul hdiff).mul hΓ.differentiableOn
    · simpa only [div_eq_mul_inv, Pi.mul_def] using
        ((differentiableOn_const (c := (Sb b : ℂ))).mul hdiff).mul hΓ.differentiableOn
  · obtain ⟨G, hlim, hdiff⟩ := kcFactors b hb true
    have hd : Differentiable ℂ G := differentiableOn_univ.mp hdiff
    refine ⟨G, ?_, hd, ?_, ?_⟩
    · intro z
      simpa only [Gbpart, Phib, Finset.prod_filter, kcFactor, ite_true] using
        hlim z (Set.mem_univ z)
    · simpa only [div_eq_mul_inv, Pi.mul_def] using (he.mul hd).mul hΓ
    · simpa only [div_eq_mul_inv, Pi.mul_def] using ((differentiable_const (c := (Sb b : ℂ))).mul hd).mul hΓ
