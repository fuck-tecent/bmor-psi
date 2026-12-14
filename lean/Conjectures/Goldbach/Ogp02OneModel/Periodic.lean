import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4PeriodicMajor

/- Adapted from the verified Ogp07ReplaceDistinct.L4PeriodicMajor.
   Use arbitrary periodic contractions and variable endpoints.
   A smaller Rankin cutoff reserves a factor of Y in the endpoint. -/
noncomputable section
namespace SingleApprox
open Finset Conjectures.Goldbach.Ogp07.Common Conjectures.Goldbach.Ogp07.L4
open scoped BigOperators Classical

private lemma sum_Icc_eq_sum_smooth_rough (B : ℝ) (M : ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 M, F n =
      ∑ d ∈ (Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ B),
        ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, B < (p : ℝ)),
          F (d * a) := by
  let S_sm := (Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ B)
  let R_of : ℕ → Finset ℕ := fun d =>
    (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, B < (p : ℝ))
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun n _ => ⟨smoothPart B n, roughPart B n⟩) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    have hd_pos := smoothPart_pos B n
    have ha_pos := roughPart_pos B n
    have hmul := smoothPart_mul_roughPart B hn1
    have hd_leM : smoothPart B n ≤ M := (Nat.le_mul_of_pos_right _ ha_pos).trans (hmul.le.trans hnM)
    have ha_le : roughPart B n ≤ M / smoothPart B n :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact hnM)
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_leM⟩, smoothPart_primeFactors_le B n⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, roughPart_primeFactors_gt B n⟩⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := smoothPart_mul_roughPart B (Finset.mem_Icc.mp hn₁).1
    have h2 := smoothPart_mul_roughPart B (Finset.mem_Icc.mp hn₂).1
    have hd : smoothPart B n₁ = smoothPart B n₂ := congrArg Sigma.fst heq
    have ha : roughPart B n₁ = roughPart B n₂ := by simpa using congrArg Sigma.snd heq
    rw [← h1, ← h2, hd, ha]
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hd, ha⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, hds⟩
    rcases Finset.mem_filter.mp ha with ⟨haI, har⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, _⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, ha_hi⟩
    have hpos : 0 < x.1 * x.2 := Nat.mul_pos hd1 ha1
    have hle : x.1 * x.2 ≤ M := by
      have := (Nat.le_div_iff_mul_le hd1).mp ha_hi
      linarith [mul_comm x.2 x.1]
    have huniq := smoothPart_roughPart_unique B hd1 ha1 hds har
    refine ⟨x.1 * x.2, Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
    exact Sigma.ext huniq.1 (by simpa using huniq.2)
  · intro n hn
    dsimp only
    rw [smoothPart_mul_roughPart B (Finset.mem_Icc.mp hn).1]

private lemma major_arc_inner_d_rew
    {X M q d : ℕ} {f g : ℕ → ℂ} {χ : DirichletCharacter ℂ q} {t : ℝ} (W : ℕ → ℂ)
    (hf : IsBoundedMult f) (hM_leX : M ≤ X) (hq_pos : 0 < q) (hq_le : (q : ℝ) ≤ 2 * calY X)
    (hY_pos : 0 < calY X) (hd_pos : 0 < d)
    (hds : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * calY X)
    (hg_eq : ∀ d' a : ℕ, 0 < d' → a ∈ calS X → d' * a ≤ X →
      (∀ p ∈ d'.primeFactors, (p : ℝ) ≤ 4 * calY X) →
      g (d' * a) = f d' * calB X f q χ t * χ a * Complex.exp (Complex.I * t * Real.log (a : ℝ))) :
    ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * calY X < (p : ℝ)),
      (f (d * a) - g (d * a)) * W (d * a) =
    f d * ∑ a ∈ Finset.Icc 1 (M / d),
      (calH X f q χ t a - calB X f q χ t * roughInd X a) *
        (χ (a : ZMod q) * W (d * a)) *
        oscWeight t 0 a := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haI := Finset.mem_Icc.mp ha
  have ha_pos : 0 < a := haI.1
  split_ifs with har
  · have ha_calS : a ∈ calS X := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha_pos, (haI.2.trans (Nat.div_le_self M d)).trans hM_leX⟩, har⟩
    have hda_leX : d * a ≤ X := by
      have := (Nat.le_div_iff_mul_le hd_pos).mp haI.2
      have hM : d * a ≤ M := by linarith [mul_comm a d]
      exact hM.trans hM_leX
    have hcop_da : Nat.Coprime d a := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd d a).minFac
      have hp := Nat.minFac_prime hne
      have hpd := Nat.minFac_dvd (Nat.gcd d a)
      have h1 := hds p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), hd_pos.ne'⟩)
      have h2 := har p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), ha_pos.ne'⟩)
      linarith
    have hcop_aq : Nat.Coprime a q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd a q).minFac
      have hp := Nat.minFac_prime hne
      have hpd := Nat.minFac_dvd (Nat.gcd a q)
      have h1 := har p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), ha_pos.ne'⟩)
      have h2 : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq_pos (hpd.trans (Nat.gcd_dvd_right _ _))
      linarith
    have hχ_unit : star (χ (a : ZMod q)) * χ (a : ZMod q) = 1 := by
      have : NeZero q := ⟨hq_pos.ne'⟩
      let ua : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop_aq
      have hua : (ua : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a hcop_aq
      have hn : ‖χ (a : ZMod q)‖ = 1 := by rw [← hua]; exact norm_dirichletChar_unit_eq_one q χ ua
      rw [mul_comm]
      change χ (a : ZMod q) * (starRingEnd ℂ) (χ (a : ZMod q)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    have hexp_cancel : Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) *
        Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ)) = 1 := by
      rw [← Complex.exp_add]; have : -Complex.I * (t : ℂ) * Real.log (a : ℝ) +
        Complex.I * (t : ℂ) * Real.log (a : ℝ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hfda : f (d * a) = f d * f a := hf.2 d a hd_pos ha_pos hcop_da
    have hgda : g (d * a) = f d * calB X f q χ t * χ (a : ZMod q) *
        Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ)) := hg_eq d a hd_pos ha_calS hda_leX hds
    have hR1 : roughInd X a = 1 := roughInd_eq_one ha_pos har
    have hcalH_eq : calH X f q χ t a = f a * star (χ (a : ZMod q)) *
        Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) := by
      unfold calH; rw [hR1, one_mul]
    rw [hfda, hgda, hcalH_eq, hR1]
    have he : eC4 (0 * (a : ℝ)) = 1 := by simp [eC4]
    unfold oscWeight
    rw [he]
    linear_combination (norm := ring) -f d * f a * W (d*a) * (Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) *
      Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ))) * hχ_unit - f d * f a * W (d*a) * hexp_cancel
  · have hR0 : roughInd X a = 0 := by unfold roughInd calRough; simp only [har, and_false, ↓reduceIte]
    have hH0 : calH X f q χ t a = 0 := by unfold calH; rw [hR0]; ring
    rw [hH0, hR0]; ring

private lemma major_arc_smooth_tail_bound
    {X M : ℕ} {f g : ℕ → ℂ} {W : ℕ → ℂ} (hw : ∀ n, ‖W n‖ ≤ 1)
    (hf : IsBoundedMult f) (hg_bdd : ∀ n : ℕ, 1 ≤ n → n ≤ X → ‖g n‖ ≤ 1)
    (hM_leX : M ≤ X) (hlogX_pos : 0 < Real.log (X : ℝ)) (hY4 : 4 ≤ calY X) :
    ‖∑ d ∈ ((Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * calY X)).filter
          (fun d : ℕ => Real.exp (18 * (Real.log (4 * calY X)) ^ 2) < (d : ℝ)),
        ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * calY X < (p : ℝ)),
          (f (d * a) - g (d * a)) * W (d * a)‖ ≤
      (M : ℝ) * (8 * Real.exp 4) * (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) := by
  set Y : ℝ := calY X
  set Z : ℝ := Real.exp (18 * (Real.log (4 * Y)) ^ 2)
  have hZ_ge1 : 1 ≤ Z := Real.one_le_exp (by positivity)
  let S_hi : Finset ℕ := ((Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * Y)).filter
    (fun d : ℕ => Z < (d : ℝ))
  have hhi_eq : S_hi = (Finset.Icc 1 M).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * Y) ∧ Z < (d : ℝ)) := by
    ext d; simp only [S_hi, Finset.mem_filter, and_assoc]
  have hrankin := sum_inv_smooth_tail_le (B := 4 * Y) (Z := Z) (by linarith) hZ_ge1 M
  have hZ_pow : Z ^ (-(1 / (2 * Real.log (4 * Y)))) = (4 * Y) ^ (-9 : ℝ) := by
    have h4Y_pos : 0 < 4 * Y := by linarith
    have hlog_pos : 0 < Real.log (4 * Y) := Real.log_pos (by linarith)
    dsimp only [Z]
    rw [← Real.exp_mul, Real.rpow_def_of_pos h4Y_pos]
    congr 1; field_simp [hlog_pos.ne']; ring
  have h4Y_bd : (4 * Y) ^ (4 : ℝ) * Z ^ (-(1 / (2 * Real.log (4 * Y)))) ≤ (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) := by
    rw [hZ_pow, ← Real.rpow_add (by linarith : 0 < 4 * Y)]
    have h1 : (4 * Y) ^ (4 + (-9 : ℝ)) ≤ Y ^ (-5 : ℝ) := by
      have h4Y_ge_Y : Y ≤ 4 * Y := by linarith
      calc (4 * Y) ^ (4 + (-9 : ℝ)) = (4 * Y) ^ (-5 : ℝ) := by norm_num
        _ ≤ Y ^ (-5 : ℝ) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) h4Y_ge_Y (by norm_num))
        _ ≤ Y ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : Y ^ (-5 : ℝ) = (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) := by
      dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]; congr 1; norm_num
    exact h1.trans h2.le
  calc ‖∑ d ∈ S_hi, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
          (f (d * a) - g (d * a)) * W (d * a)‖
      ≤ ∑ d ∈ S_hi, ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
          (f (d * a) - g (d * a)) * W (d * a)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ S_hi, 2 * ((M : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
        calc ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter _, _‖
            ≤ ∑ a ∈ (Finset.Icc 1 (M / d)).filter _, ‖(f (d * a) - g (d * a)) * W (d * a)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _a ∈ (Finset.Icc 1 (M / d)).filter _, (2 : ℝ) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
              have hda1 : 1 ≤ d * a := Nat.mul_pos hd1 haI.1
              have hdaM : d * a ≤ M := by
                have := (Nat.le_div_iff_mul_le hd1).mp haI.2; linarith [mul_comm a d]
              rw [norm_mul]
              refine (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans ?_
              exact (norm_sub_le _ _).trans (by linarith [hf.1 (d * a) hda1, hg_bdd (d * a) hda1 (hdaM.trans hM_leX)])
          _ ≤ ((M / d : ℕ) : ℝ) * 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
              have hc := Finset.card_filter_le (Finset.Icc 1 (M / d)) (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ))
              rw [Nat.card_Icc] at hc; simp only [Nat.add_sub_cancel] at hc; exact_mod_cast hc
          _ ≤ 2 * ((M : ℝ) / (d : ℝ)) := by linarith [show ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) from Nat.cast_div_le]
    _ = 2 * (M : ℝ) * ∑ d ∈ S_hi, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * (M : ℝ) * (4 * Real.exp 4 * (4 * Y) ^ (4 : ℝ) * Z ^ (-(1 / (2 * Real.log (4 * Y))))) := by
        rw [hhi_eq]; exact mul_le_mul_of_nonneg_left hrankin (by positivity)
    _ = (M : ℝ) * (8 * Real.exp 4) * ((4 * Y) ^ (4 : ℝ) * Z ^ (-(1 / (2 * Real.log (4 * Y))))) := by ring
    _ ≤ (M : ℝ) * (8 * Real.exp 4) * (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4Y_bd (by positivity)

def errorK := 10002 * Real.exp 2 + 8 * Real.exp 4

set_option maxHeartbeats 1600000 in
theorem periodic :
    ∃ N : ℕ, 16 ≤ N ∧ ∀ {X M q q₀ : ℕ} {f g : ℕ → ℂ} {χ : DirichletCharacter ℂ q} {t : ℝ},
    N ≤ X → M ≤ X → (X : ℝ) / calY X ≤ M → IsBoundedMult f → f 1 = 1 →
    (∀ n : ℕ, 1 ≤ n → n ≤ X → ‖g n‖ ≤ 1) →
    0 < q → (q : ℝ) ≤ 2 * calY X → |t| ≤ Real.log X →
    calDistRough X f q χ t ≤ 48 * Real.log (calY X) →
    (∀ d' a : ℕ, 0 < d' → a ∈ calS X → d' * a ≤ X →
      (∀ p ∈ d'.primeFactors, (p : ℝ) ≤ 4 * calY X) →
      g (d' * a) = f d' * calB X f q χ t * χ a * Complex.exp (Complex.I * t * Real.log (a : ℝ))) →
    0 < q₀ → (q₀ : ℝ) ≤ calY X → ∀ W : ℕ → ℂ, (∀ n, ‖W n‖ ≤ 1) →
    (∀ n m : ℕ, q₀ ∣ m → W (n + m) = W n) →
    ‖∑ n ∈ Icc 1 M, (f n - g n) * W n‖ ≤
      (M : ℝ) * errorK * (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) := by
  obtain ⟨X₂, hX2_16, hDiff_bd⟩ := periodic_rough_diff_bound
  let C₀ := errorK
  let c₀ : ℝ := 5 / 1000000
  refine ⟨max X₂ (⌈Real.exp (Real.exp 20000000)⌉₊ + 100), by omega, ?_⟩
  intro X M q q₀ f g χ t hX hM_leX hM hf hf1 hg_bdd hq_pos hq_le ht_le hDR hg_eq hq0_1 hq0_leY W hw hper
  have hXX2 : X₂ ≤ X := (le_max_left _ _).trans hX
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X by
      have := (le_max_right _ _).trans hX; omega))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  set Y : ℝ := calY X
  obtain ⟨hY_ge_e20, hY_ge16, _h2Y2, h20log, _h4loglog, _hE_le, h12Y_le, _hD_ge_sqrt, _h13Y⟩ :=
    rough_scale_bounds hX_big
  have hY4 : 4 ≤ Y := by linarith
  -- Factor Icc 1 M into smooth d_s × rough a and split d_s at Z = exp(20 * (log(4Y))^2)
  set Z : ℝ := Real.exp (18 * (Real.log (4 * Y)) ^ 2)
  have hZ_ge1 : 1 ≤ Z := Real.one_le_exp (by positivity)
  have hZ_pos : 0 < Z := by linarith
  let S_sm : Finset ℕ := (Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * Y)
  let S_lo : Finset ℕ := S_sm.filter (fun d : ℕ => (d : ℝ) ≤ Z)
  let S_hi : Finset ℕ := S_sm.filter (fun d : ℕ => Z < (d : ℝ))
  have hS_split : ∑ d ∈ S_sm, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * W (d * a) =
      (∑ d ∈ S_lo, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * W (d * a)) +
      (∑ d ∈ S_hi, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * W (d * a)) := by
    rw [← Finset.sum_union]
    · congr 1; ext d; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        by_cases hle : (d : ℝ) ≤ Z
        · exact Or.inl ⟨hd, hle⟩
        · exact Or.inr ⟨hd, lt_of_not_ge hle⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]; intro d h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  rw [sum_Icc_eq_sum_smooth_rough (4 * Y) M (fun n => (f n - g n) * W n), hS_split]
  -- Part A: Tail d > Z via major_arc_smooth_tail_bound
  have htail_Z :
      ‖∑ d ∈ S_hi, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * W (d * a)‖ ≤
      (M : ℝ) * (8 * Real.exp 4) * (Real.log (X : ℝ)) ^ (-c₀) := by
    exact major_arc_smooth_tail_bound hw hf hg_bdd hM_leX hlogX_pos hY4
  -- Part B: Small d ≤ Z via periodic_rough_diff_bound with Q = q * q₀
  have hmain_Z :
      ‖∑ d ∈ S_lo, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * W (d * a)‖ ≤
      (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-c₀) := by
    set Q : ℕ := q * q₀
    have hQ_pos : 0 < Q := Nat.mul_pos hq_pos hq0_1
    have hQ_le : (Q : ℝ) ≤ 2 * Y ^ 2 := by
      calc (Q : ℝ) = (q : ℝ) * (q₀ : ℝ) := by exact_mod_cast rfl
        _ ≤ (2 * Y) * Y := mul_le_mul hq_le hq0_leY (Nat.cast_nonneg q₀) (by linarith)
        _ = 2 * Y ^ 2 := by ring
    have hQ_sm : ∀ p ∈ Q.primeFactors, (p : ℝ) ≤ 4 * Y := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hpq | hpq0
      · exact (Nat.cast_le.mpr (Nat.le_of_dvd hq_pos hpq)).trans (by linarith)
      · exact (Nat.cast_le.mpr (Nat.le_of_dvd hq0_1 hpq0)).trans (by linarith)
    have hinner_d : ∀ d ∈ S_lo,
        ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
          (f (d * a) - g (d * a)) * W (d * a)‖ ≤
        10002 * Real.exp 2 * ((M : ℝ) / (d : ℝ)) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_sm, hd_leZ⟩
      rcases Finset.mem_filter.mp hd_sm with ⟨hdI, hds⟩
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hdI).1
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      let Wd : ℕ → ℂ := fun a => χ (a : ZMod q) * W (d * a)
      have hWd_per : ∀ a, Wd (a + Q * primorial4Y X) = Wd a := fun a => by
        dsimp only [Wd]
        have hq_dvd : q ∣ Q * primorial4Y X := ⟨q₀ * primorial4Y X, by dsimp only [Q]; ring⟩
        rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd, add_zero, Nat.mul_add,
          hper _ _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left q₀ q) _) _)]
      have hWd_bdd : ∀ a, ‖Wd a‖ ≤ 1 := fun a => by
        dsimp only [Wd]
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (norm_dirichletChar_le_one χ _)
      let T := Real.exp (20 * (Real.log (4 * Y)) ^ 2)
      have hYT : Y * Z ≤ T := by
        have h1 : 1 ≤ Real.log (4 * Y) := (Real.le_log_iff_exp_le (by linarith)).mpr
          (by linarith [Real.exp_one_lt_d9])
        have hp : 0 < Y := by linarith
        rw [← Real.log_le_log_iff (mul_pos hp hZ_pos) (Real.exp_pos _), Real.log_mul hp.ne' hZ_pos.ne']
        dsimp only [Z,T]
        rw [Real.log_exp, Real.log_exp]
        nlinarith [Real.log_le_log hp (show Y ≤ 4 * Y by linarith)]
      have hu_lo : (X : ℝ) / (4 * T) ≤ ((M / d : ℕ) : ℝ) := by
        have hdm := (mem_Icc.mp hdI).2
        have hfl : (M : ℝ) ≤ 2 * ((M / d : ℕ) : ℝ) * (d : ℝ) := by
          have h1 : 1 ≤ M / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa using hdm)
          have h2 : M < (M / d + 1) * d := by
            have := Nat.lt_div_mul_add hd_pos (a := M)
            linarith
          exact_mod_cast h2.le.trans (Nat.mul_le_mul_right d (show M / d + 1 ≤ 2 * (M / d) by omega))
        have hy : 0 < Y := by linarith
        have hxm := (div_le_iff₀ hy).mp hM
        rw [div_le_iff₀ (show 0 < 4*T by unfold T; positivity)]
        calc
          _ ≤ (2 * ((M / d : ℕ) : ℝ) * (d : ℝ)) * Y :=
            hxm.trans (mul_le_mul_of_nonneg_right hfl hy.le)
          _ = ((M / d : ℕ) : ℝ) * (2 * (Y * d)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by
            have := (mul_le_mul_of_nonneg_left hd_leZ hy.le).trans hYT
            linarith [show 0 < T from Real.exp_pos _]) (by positivity)
      have hγu : |(0:ℝ)| * ((M / d : ℕ) : ℝ) ≤ 2 * Y := by rw [abs_zero, zero_mul]; linarith
      have hrew_sum :
          ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
            (f (d * a) - g (d * a)) * W (d * a) =
          f d * ∑ a ∈ Finset.Icc 1 (M / d),
            (calH X f q χ t a - calB X f q χ t * roughInd X a) * Wd a * oscWeight t 0 a :=
        major_arc_inner_d_rew W hf hM_leX hq_pos hq_le (by linarith) hd_pos hds hg_eq
      rw [hrew_sum, norm_mul]
      have hbd := hDiff_bd X hXX2 f q χ t hf hf1 hDR Q hQ_pos hQ_le hQ_sm Wd hWd_per hWd_bdd
        (M / d) t 0 hu_lo ((Nat.div_le_self M d).trans hM_leX) ht_le hγu
      calc ‖f d‖ * ‖∑ a ∈ Finset.Icc 1 (M / d), _‖
          ≤ 1 * (10002 * Real.exp 2 * ((M / d : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ))) :=
            mul_le_mul (hf.1 d hd_pos) hbd (norm_nonneg _) zero_le_one
        _ ≤ 10002 * Real.exp 2 * ((M : ℝ) / (d : ℝ)) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
            rw [one_mul]; gcongr; exact Nat.cast_div_le
    have hharm_lo : ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
      have hsub : S_lo ⊆ Finset.Icc 1 ⌊Z⌋₊ := fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hd_sm, hd_leZ⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd_sm).1).1, Nat.le_floor hd_leZ⟩
      have hfl1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor hZ_ge1
      have h1 : ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ) ≤ Real.log Z + 1 := by
        calc ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ)
            ≤ ∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ Real.log (⌊Z⌋₊ : ℝ) + 1 := sum_inv_Icc_le_log_add_one hfl1
          _ ≤ Real.log Z + 1 := by
              have hfl_pos : (0 : ℝ) < (⌊Z⌋₊ : ℝ) := by exact_mod_cast hfl1
              linarith [Real.log_le_log hfl_pos (Nat.floor_le hZ_pos.le)]
      have h2 : Real.log Z + 1 ≤ 2 * Y := by
        dsimp only [Z]; rw [Real.log_exp]; linarith [sq_nonneg (Real.log (4*Y))]
      have h3 : 2 * Y ≤ (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
        have hY2 : Y ^ (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
          dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000])
            (by norm_num : (1 / 1000000 : ℝ) * 2 ≤ 1 / 10)
        have hsq : Y ^ (2 : ℝ) = Y * Y := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        rw [hsq] at hY2
        nlinarith
      linarith
    have hpow_drop : (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) ≤
        (Real.log (X : ℝ)) ^ (-c₀) := by
      rw [← Real.rpow_add hlogX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000])
        (by dsimp only [c₀]; norm_num)
    calc ‖∑ d ∈ S_lo, _‖
        ≤ ∑ d ∈ S_lo, ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter _, _‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ S_lo, 10002 * Real.exp 2 * ((M : ℝ) / (d : ℝ)) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) :=
          Finset.sum_le_sum hinner_d
      _ = (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) *
            ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) *
            (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hharm_lo (by positivity)
      _ = (M : ℝ) * (10002 * Real.exp 2) *
            ((Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 10 : ℝ)) := by ring
      _ ≤ (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-c₀) :=
          mul_le_mul_of_nonneg_left hpow_drop (by positivity)
  calc ‖(∑ d ∈ S_lo, _) + (∑ d ∈ S_hi, _)‖
      ≤ ‖∑ d ∈ S_lo, _‖ + ‖∑ d ∈ S_hi, _‖ := norm_add_le _ _
    _ ≤ (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-c₀) +
          (M : ℝ) * (8 * Real.exp 4) * (Real.log (X : ℝ)) ^ (-c₀) := add_le_add hmain_Z htail_Z
    _ = (M : ℝ) * C₀ * (Real.log (X : ℝ)) ^ (-c₀) := by dsimp only [C₀,errorK]; ring

end SingleApprox
