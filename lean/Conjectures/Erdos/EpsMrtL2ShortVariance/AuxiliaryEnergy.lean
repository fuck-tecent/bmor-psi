import Conjectures.Erdos.EpsMrtL2ShortVariance.WideBandEnergy

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def auxiliaryResolution (L : ℝ) : ℝ := L ^ (1 / 50 : ℝ)

def auxiliaryPrimes (L : ℝ) : Finset ℕ :=
  mrtPrimeBand (auxiliaryLower L) (auxiliaryUpper L)

private theorem auxiliary_large_lower :
    ∀ᶠ L : ℝ in atTop, L ^ (9 / 10 : ℝ) + 1 ≤ L ^ auxiliaryAlpha := by
  have hs := (tendsto_rpow_atTop (show 0 < auxiliaryAlpha - 9 / 10 by
    norm_num [auxiliaryAlpha])).eventually_ge_atTop 2
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with L hs hL
  have hL₀ : 0 < L := by linarith
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ L ^ (9 / 10 : ℝ) by positivity)
  rw [← Real.rpow_add hL₀, add_sub_cancel] at hh
  linarith [Real.one_le_rpow hL (show 0 ≤ (9 / 10 : ℝ) by norm_num)]

private theorem auxiliary_energy_budget {s R θ v C b y : ℝ}
    (hR : 2 ≤ R) (_hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s ≤ 2 / R) (hv₀ : 0 ≤ v) (hv : v ≤ 2 / R)
    (hC : 0 ≤ C)
    (hy : y ≤ 2816 * Real.exp 1 * (θ + 1) * (s + s ^ 2 + v) +
      2 * ((10 ^ 7 + 16 * C * b ^ 2) / R)) :
    y ≤ (45056 * Real.exp 1 + 2 * (10 : ℝ) ^ 7 + 32 * C) * (1 + b ^ 2) / R := by
  have hR₀ : 0 < R := by linarith
  have hsq := pow_le_pow_left₀ hs₀ hs 2
  have hb' : (2 / R) ^ 2 ≤ 4 / R := by
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) hR₀
      (by nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ R by linarith) hR₀.le])
  have herr : s + s ^ 2 + v ≤ 8 / R := by
    linarith only [hsq.trans hb', hs, hv, show 2 / R + 4 / R + 2 / R = 8 / R by ring]
  have hcap : 2816 * Real.exp 1 * (θ + 1) * (s + s ^ 2 + v) ≤ 45056 * Real.exp 1 / R := by
    calc
      _ ≤ 2816 * Real.exp 1 * 2 * (8 / R) := by
        apply mul_le_mul _ herr (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  apply hy.trans ((add_le_add hcap le_rfl).trans ?_)
  apply (le_div_iff₀ hR₀).mpr
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ 45056 * Real.exp 1 + 2 * (10 : ℝ) ^ 7 by positivity) (sq_nonneg b),
    show 0 ≤ 32 * C by positivity]

set_option maxHeartbeats 1500000 in
private theorem auxiliary_geometry :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N : ℝ)
      let R := auxiliaryResolution L
      let P := auxiliaryPrimes L
      let K := mrtLogBins R (auxiliaryLower L) (auxiliaryUpper L)
      let a := mrtPrimeLogLower R
      let bin := mrtPrimeLogBin R
      let w := fun k => (Real.log (a k))⁻¹ ^ 3
      0 < N ∧ 1 ≤ L ∧ 2 ≤ R ∧
      (∀ p ∈ P, bin p ∈ K) ∧
      (∀ k ∈ K, Real.exp (L ^ (9 / 10 : ℝ)) ≤ a k ∧ a k ≤ (N : ℝ) ^ (1 / 60 : ℝ) ∧
        2 ≤ (N : ℝ) / a k) ∧
      (K.card : ℝ) ≤ 2 * L ^ 2 ∧
      (∑ k ∈ K, w k) ≤ 4 * R / (L ^ auxiliaryAlpha) ^ 2 ∧
      (∑ k ∈ K, ∑ p ∈ P.filter (fun p => bin p = k), 1 / (p : ℝ)) ≤ 2 * Real.log L ∧
      (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / R := by
  obtain ⟨D, _, hDensity⟩ := mrt_prime_band_mertens
  have hLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp hLog
  have hNpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 59 / 60)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually auxiliary_ranges,
    hLog.eventually auxiliary_large_lower, hLog.eventually_ge_atTop 1,
    hR.eventually_ge_atTop 2, hNpow.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hLog).eventually_ge_atTop D,
    eventually_gt_atTop (0 : ℕ)] with N hRange hlow hL hR hNpow hLogLog hN
  dsimp only
  let L := Real.log (N : ℝ)
  let R := auxiliaryResolution L
  let P₀ := auxiliaryLower L
  let Q₀ := auxiliaryUpper L
  let P := auxiliaryPrimes L
  let K := mrtLogBins R P₀ Q₀
  let a := mrtPrimeLogLower R
  let bin := mrtPrimeLogBin R
  change D ≤ Real.log L at hLogLog
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL₀ : 0 < L := by linarith
  change 2 ≤ R at hR
  have hR₀ : 0 < R := by linarith
  have hRhi : R ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)
  have hQ₀ : 1 ≤ Q₀ := by linarith [hRange.1, hRange.2.1]
  have hQ₀' : 0 < Q₀ := by linarith
  have hP₀ : 0 < P₀ := by linarith [hRange.1]
  have hQₙ : Q₀ ≤ (N : ℝ) ^ (1 / 60 : ℝ) := hRange.2.2.trans_eq (by
    rw [Real.rpow_def_of_pos hNr]; congr 1; ring)
  have hQlog : Real.log Q₀ ≤ L := Real.log_le_log hQ₀'
    (hQₙ.trans (Real.rpow_le_self_of_one_le hN₁ (by norm_num)))
  have hbin (p : ℕ) (hp : p ∈ P) : bin p ∈ K := by
    have ⟨h₁, h₂⟩ := mrtPrimeBand_bounds hP₀.le hQ₀'.le hp
    exact mrt_prime_log_bin_range hR₀.le hP₀ h₁.le h₂
  have hq (k : ℕ) (hk : k ∈ K) :
      Real.exp (L ^ (9 / 10 : ℝ)) ≤ a k ∧ a k ≤ (N : ℝ) ^ (1 / 60 : ℝ) ∧
        2 ≤ (N : ℝ) / (a k) := by
    have hEnds := mrt_log_bin_endpoints (by linarith : 1 ≤ R) hP₀ hQ₀ hk
    have hlo : Real.exp (L ^ (9 / 10 : ℝ)) ≤ a k := by
      apply le_trans _ hEnds.1
      dsimp only [P₀, auxiliaryLower]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hhi := hEnds.2.trans hQₙ
    refine ⟨hlo, hhi, (le_div_iff₀ ((Real.exp_pos _).trans_le hlo)).mpr ?_⟩
    calc
      _ ≤ (N : ℝ) ^ (59 / 60 : ℝ) * (N : ℝ) ^ (1 / 60 : ℝ) :=
        mul_le_mul hNpow hhi ((Real.exp_pos _).trans_le hlo).le (by positivity)
      _ = _ := by rw [← Real.rpow_add hNr]; norm_num
  have hcard : (K.card : ℝ) ≤ 2 * L ^ 2 := by
    apply (mrt_log_bin_card (P := P₀) hR₀.le hQ₀).trans
    have hh := mul_le_mul hRhi hQlog (Real.log_nonneg hQ₀) (by positivity)
    nlinarith [one_le_pow₀ hL (n := 2)]
  let w := fun k => (Real.log (a k))⁻¹ ^ 3
  have hweight : (∑ k ∈ K, w k) ≤ 4 * R / (L ^ auxiliaryAlpha) ^ 2 := by
    have hRL : 4 ≤ R * L ^ auxiliaryAlpha := by
      have ha := Real.one_le_rpow hL (show 0 ≤ (9 / 10 : ℝ) by norm_num)
      have hh : 2 ≤ L ^ auxiliaryAlpha := by linarith
      nlinarith only [mul_le_mul hR hh (show 0 ≤ (2 : ℝ) by norm_num) hR₀.le]
    simpa only [w, a, mrtPrimeLogLower, Real.log_exp, K, mrtLogBins, P₀, auxiliaryLower,
      R, auxiliaryResolution] using
      auxiliary_bin_weight_bound hR₀ (Real.rpow_pos_of_pos hL₀ auxiliaryAlpha)
        (V := Real.log Q₀) hRL
  have hmass : (∑ k ∈ K, ∑ p ∈ P.filter (fun p => bin p = k), 1 / (p : ℝ)) ≤ 2 * Real.log L := by
    rw [sum_fiberwise_of_maps_to hbin]
    have hh := (abs_le.mp (hDensity P₀ Q₀ hRange.1 hRange.2.1)).2
    have hlogQ₀ : 0 < Real.log Q₀ := Real.log_pos (by linarith [hRange.1, hRange.2.1])
    have hu := Real.log_le_log hlogQ₀ hQlog
    have hz : 0 ≤ Real.log (Real.log P₀) := by
      dsimp only [P₀, auxiliaryLower]
      rw [Real.log_exp]
      exact Real.log_nonneg (Real.one_le_rpow hL (by norm_num [auxiliaryAlpha]))
    change (∑ p ∈ mrtPrimeBand P₀ Q₀, 1 / (p : ℝ)) ≤ 2 * Real.log L
    linarith only [hh, hLogLog, hu, hz]
  have hPbig : R ≤ P₀ := by
    have hh : R ≤ L ^ auxiliaryAlpha := Real.rpow_le_rpow_of_exponent_le hL
      (by norm_num [auxiliaryResolution, auxiliaryAlpha])
    exact hh.trans (by
      unfold P₀ auxiliaryLower
      linarith [Real.add_one_le_exp (L ^ auxiliaryAlpha)])
  have hsquare : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / R :=
    (primeBand_square_mass_le hRange.1 hRange.2.1).trans
      (div_le_div_of_nonneg_left (by norm_num) hR₀ hPbig)
  exact ⟨hN, hL, hR, hbin, hq, hcard, hweight, hmass, hsquare⟩

set_option maxHeartbeats 600000 in
theorem auxiliary_typical_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N : ℝ)
      let R := auxiliaryResolution L
      let P := auxiliaryPrimes L
      let K := mrtLogBins R (auxiliaryLower L) (auxiliaryUpper L)
      ∀ (J : Finset ℕ) (pSet : ℕ → Finset ℕ) (j : ℕ), j ∈ J → pSet j = P →
      (∀ i ∈ J, ∀ p ∈ pSet i, p.Prime) →
      Set.PairwiseDisjoint (J : Set ℕ) pSet →
      ∀ (f : ℕ → ℂ), Multiplicative f → OneBounded f →
      ∀ (E : Set ℝ) (T b : ℝ), MeasurableSet E → 0 < T → T ≤ N → 0 ≤ b →
      E ⊆ Set.Ioc (-T) T →
      (∀ U : Finset ℝ, (∀ t ∈ U, t ∈ E) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x - y|) → (U.card : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ)) →
      (∀ k ∈ K, ∀ t ∈ E,
        ‖mrtCofactorPolynomial P (mrtTypicalCoefficient (J.erase j) pSet f)
          N (mrtPrimeLogLower R k) t‖ ≤ b * L ^ (-(809 / 20000 : ℝ))) →
      (∫ t in E, ‖angularMellinPolynomial (Ioc N (2 * N)) (mrtTypicalCoefficient J pSet f) t‖ ^ 2) ≤
        C * (1 + b ^ 2) / L ^ (1 / 50 : ℝ) := by
  obtain ⟨C, hC, hWide⟩ := wide_band_products_energy
  let C₀ := 45056 * Real.exp 1 + 2 * (10 : ℝ) ^ 7 + 32 * C
  refine ⟨C₀, by unfold C₀; positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hWide, auxiliary_geometry] with N hWide hgeom
  dsimp only
  let L := Real.log (N : ℝ)
  let R := auxiliaryResolution L
  let P₀ := auxiliaryLower L
  let Q₀ := auxiliaryUpper L
  let P := auxiliaryPrimes L
  let K := mrtLogBins R P₀ Q₀
  let a := mrtPrimeLogLower R
  let bin := mrtPrimeLogBin R
  obtain ⟨hN, hL, hR, hbin, hq, hcard, hweight, hmass, hsquare⟩ := hgeom
  intro J pSet j hj hjP hP hdis f hfm hf E T b hEm hT hTN hb hET hsample hcof
  change pSet j = P at hjP
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR₀ : 0 < R := by linarith
  let w := fun k => (Real.log (a k))⁻¹ ^ 3
  have hw (k : ℕ) (hk : k ∈ K) : 0 < w k := by
    have hh := Real.log_le_log (Real.exp_pos _) (hq k hk).1
    rw [Real.log_exp] at hh
    have hL₀ : 0 < L := by linarith
    exact pow_pos (inv_pos.mpr ((Real.rpow_pos_of_pos hL₀ _).trans_le hh)) 3
  let F := mrtTypicalCoefficient (J.erase j) pSet f
  have hFb : OneBounded F := mrtTypicalCoefficient_oneBounded _ _ _ hf
  have hWidth := mrt_prime_log_width hR
  have hPbin (p : ℕ) (hp : p ∈ pSet j) :
      a (bin p) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (1 / R) * a (bin p) :=
    mrt_prime_log_bin_bounds hR₀ (hP j hj p hp).one_le
  have hWide' := hWide N (by linarith) P K (fun k => P.filter (fun p => bin p = k)) a F f hFb hf
    hcard hweight hmass hq (fun k _ p hp => by
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      have hpj : p ∈ pSet j := by simpa only [hjP] using hp
      have h := hPbin p hpj
      rw [he] at h
      exact ⟨mrtPrimeBand_prime hp, h.1, h.2.trans
        (mul_le_mul_of_nonneg_right hWidth.2.1 (Real.exp_pos _).le)⟩)
    E T b hEm hT.le hTN hb hET hsample hcof
  have hBinJ (p : ℕ) (hp : p ∈ pSet j) : bin p ∈ K := by
    apply hbin
    change p ∈ P
    rw [hjP] at hp
    exact hp
  let s := ∑ p ∈ P, 1 / (p : ℝ) ^ 2
  let Z := (∫ t in E, ‖angularMellinPolynomial (Ioc N (2 * N)) (mrtTypicalCoefficient J pSet f) t‖ ^ 2)
  let U := (∑ k ∈ K, w k) * ∑ k ∈ K,
    (∫ t in E, ‖mrtExponentialPolynomial (P.filter (fun p => bin p = k)) (fun p => f p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t * mrtCofactorPolynomial P F N (a k) t‖ ^ 2) / w k
  have hWideBound : U ≤ (10 ^ 7 + 16 * C * b ^ 2) / R := hWide'
  have hMainBound : Z ≤ 2816 * Real.exp 1 * (T / (N : ℝ) + 1) *
      (s + s ^ 2 + (Real.exp (1 / R) - 1)) + 2 * U := by
    have hh := weighted_ramare_energy J pSet hP hdis hj K bin a w hw
      hBinJ hN hWidth.1 hWidth.2.1 hPbin f hfm hf hT hET
    dsimp only at hh
    rw [hjP] at hh
    have hErase : @Finset.erase ℕ (Classical.decEq ℕ) J j = J.erase j := by
      ext n
      simp only [mem_erase]
    have hFilter (k : ℕ) :
        @Finset.filter ℕ (fun p => bin p = k)
          (fun p => Classical.propDecidable (bin p = k)) P = P.filter (fun p => bin p = k) :=
      filter_congr_decidable _ _ _
    simp only [hErase, hFilter] at hh
    exact hh
  have hy : Z ≤ 2816 * Real.exp 1 * (T / (N : ℝ) + 1) *
      (s + s ^ 2 + (Real.exp (1 / R) - 1)) + 2 * ((10 ^ 7 + 16 * C * b ^ 2) / R) :=
    hMainBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hWideBound (by norm_num)))
  exact auxiliary_energy_budget (θ := T / (N : ℝ)) (b := b) (C := C) (s := s)
    (v := Real.exp (1 / R) - 1) (y := Z) hR (by positivity) ((div_le_one hNr).mpr hTN)
    (sum_nonneg (fun _ _ => by positivity)) hsquare (sub_nonneg.mpr hWidth.1) hWidth.2.2 hC.le hy

end

end MrtShortVariance
