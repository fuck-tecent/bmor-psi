import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.VariableRemainder

-- Adapted from the Goldbach community proof Greaves1982WeightedSieveRoughP2Goldbach.
namespace VariableSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

lemma gKernel_le_64 (isLower : Bool) {r : ℝ} (hr : αg ≤ r) :
    0 ≤ gKernel isLower r ∧ gKernel isLower r ≤ 64 := by
  have hα : 0 < αg := by unfold αg; norm_num
  have hr_pos : 0 < r := lt_of_lt_of_le hα hr
  have hs1 : 1 ≤ r / αg := (one_le_div hα).mpr hr
  have hu : 0 ≤ (if isLower then u_f (r / αg) else u_F (r / αg)) ∧
      (if isLower then u_f (r / αg) else u_F (r / αg)) ≤ r / αg := by
    cases isLower
    · exact ⟨u_F_nonneg (by linarith), u_F_le_self hs1⟩
    · exact ⟨u_f_nonneg _, u_f_le_self hs1⟩
  unfold gKernel
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hu.1) hr_pos.le, ?_⟩
  calc 4 * (if isLower then u_f (r / αg) else u_F (r / αg)) / r
      ≤ 4 * (r / αg) / r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (by norm_num)) hr_pos.le
    _ = 4 / αg := by field_simp [hr_pos.ne', hα.ne']
    _ ≤ 64 := by unfold αg; norm_num

lemma gKernel_eq_buchstab_scale (isLower : Bool) {r : ℝ} (hr : 0 < r) :
    gKernel isLower r =
      (if isLower then buchstabf cBuchstab (r / αg) else buchstabF cBuchstab (r / αg)) *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / αg) := by
  have hα : 0 < αg := by unfold αg; norm_num
  unfold gKernel
  cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h := buchstabF_cBuchstab_mul_exp_neg_gamma (s := r / αg) (div_pos hr hα).ne'
    rw [show buchstabF cBuchstab (r / αg) * (2 * Real.exp (-Real.eulerMascheroniConstant) / αg) =
      (buchstabF cBuchstab (r / αg) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / αg) by ring, h]
    field_simp [hα.ne', hr.ne']; ring
  · have h := buchstabf_cBuchstab_mul_exp_neg_gamma (s := r / αg) (div_pos hr hα).ne'
    rw [show buchstabf cBuchstab (r / αg) * (2 * Real.exp (-Real.eulerMascheroniConstant) / αg) =
      (buchstabf cBuchstab (r / αg) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / αg) by ring, h]
    field_simp [hα.ne', hr.ne']; ring

lemma bjs_coeff_err_bounds {K Ks LV sc err δ_LV δ_k : ℝ}
    (hKs_nn : 0 ≤ Ks) (hKs_64 : Ks ≤ 64) (hLV_nn : 0 ≤ LV) (hLV_2 : LV ≤ 2)
    (hLV_err : |LV - 1| ≤ 3 * δ_LV) (h64 : 64 * (3 * δ_LV) ≤ δ_k / 4)
    (hkdiff : |Ks - K| ≤ δ_k / 4) (_hsc_nn : 0 ≤ sc) (hsc_64 : sc ≤ 64)
    (herr_nn : 0 ≤ err) (herr_bd : 130 * err ≤ δ_k / 4) :
    |LV * Ks - K| ≤ δ_k / 2 ∧ err * (LV * sc) ≤ δ_k / 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : |LV * Ks - Ks| ≤ 64 * (3 * δ_LV) := by
      rw [show LV * Ks - Ks = (LV - 1) * Ks by ring, abs_mul, abs_of_nonneg hKs_nn]
      have := abs_nonneg (LV - 1)
      nlinarith
    have htri := abs_add_le (LV * Ks - Ks) (Ks - K)
    rw [sub_add_sub_cancel] at htri
    linarith
  · have hprod : LV * sc ≤ 128 := by nlinarith
    have := mul_le_mul_of_nonneg_left hprod herr_nn
    linarith

set_option maxHeartbeats 1600000 in
lemma greaves_sieve_eval (isLower : Bool) {δ_k : ℝ} (hδk : 0 < δ_k) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (θg : ℝ), θg ≤ 1 → ∀ (N e : ℕ) (I : Finset ℕ) (X : ℝ), 0 ≤ X →
      (∀ p ∈ e.primeFactors, (N : ℝ) ^ αg ≤ (p : ℝ)) →
      N₀ ≤ N → Even N → 1 ≤ e → Nat.Coprime N e →
      (∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ p ∣ e) →
      (if isLower then 2 * αg + 1 / 100 else αg + 1 / 100) ≤
        θg - Real.log (e : ℝ) / Real.log (N : ℝ) →
      θg - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θg →
      let rem := θg - Real.log (e : ℝ) / Real.log (N : ℝ)
      if isLower then
        (gKernel true rem - δ_k) * scale N X / (e.totient : ℝ) - gRemSum θg I X N e ≤
          sieveCount (I.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
            (siftPrimes N 1 ((N : ℝ) ^ αg))
      else
        sieveCount (I.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
          (siftPrimes N 1 ((N : ℝ) ^ αg)) ≤
          (gKernel false rem + δ_k) * scale N X / (e.totient : ℝ) + gRemSum θg I X N e := by
  set ε : ℝ := min (1 / 74) (δ_k / (520 * (bjsLyapBound + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : 130 * (ε * bjsLyapBound) ≤ δ_k / 4 := by
    have hb := bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left (min_le_right _ _ : ε ≤ δ_k / (520 * (bjsLyapBound + 1)))
      (by positivity : 0 ≤ 130 * bjsLyapBound)
    have hle : 130 * bjsLyapBound * (δ_k / (520 * (bjsLyapBound + 1))) ≤ δ_k / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := chen_allLevelsMertensCond hε0
  have hα_pos : 0 < αg := by unfold αg; norm_num
  have huc : UniformContinuousOn (gKernel isLower) (Set.Icc αg 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((gKernel_continuousOn_Ioi isLower).mono fun x hx => lt_of_lt_of_le hα_pos hx.1)
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ_k / 4) (by positivity)
  set δ_LV : ℝ := min (1 / 4) (δ_k / 1024)
  have hδLV : 0 < δ_LV := lt_min (by norm_num) (by positivity)
  obtain ⟨N_li, hNli4, hNli⟩ := li2_ratio_asymp hδLV
  obtain ⟨N_V, hNV⟩ := chen_eulerProd_asymp δ_LV hδLV
  set Δ_lim : ℝ := min (1 / 200) (δ_uc / 2)
  have hΔlim : 0 < Δ_lim := lt_min (by norm_num) (by positivity)
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (prodSmallPrimes u₀) + 1) / Δ_lim)))
  refine ⟨max N_li (max N_V N_Q), le_trans hNli4 (le_max_left _ _),
    fun θg hθg N e I X hX he_tag hN hEven he1 hNe he_sift hrem_lo hrem_hi => ?_⟩
  dsimp only
  set rem := θg - Real.log (e : ℝ) / Real.log (N : ℝ)
  have hN_li : N_li ≤ N := (le_max_left _ _).trans hN
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNli4.trans hN_li
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hCQ_pos := prodSmallPrimes_pos u₀
  set Δ_Q : ℝ := Real.log (prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogN]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim.le
    rw [mul_div_cancel₀ _ hΔlim.ne'] at h
    linarith
  have hΔQ_200 : Δ_Q < 1 / 200 := lt_of_lt_of_le hΔQ_lt (min_le_left _ _)
  have hΔQ_uc : Δ_Q < δ_uc := lt_of_lt_of_le hΔQ_lt ((min_le_right _ _).trans (by linarith))
  set z : ℝ := (N : ℝ) ^ αg
  have hz1 : 1 < z := Real.one_lt_rpow hN1 hα_pos
  have hz_lo : (N : ℝ) ^ (t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold t0 αg; norm_num)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold αg; norm_num : αg ≤ 1)
  set D_sieve : ℝ := (N : ℝ) ^ θg / ((e : ℝ) * prodSmallPrimes u₀)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; positivity
  set rem_s : ℝ := rem - Δ_Q
  have hlogD : Real.log D_sieve = rem_s * Real.log (N : ℝ) := by
    dsimp [D_sieve, rem_s, rem, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos θg).ne' (mul_pos he_pos hCQ_pos).ne',
      Real.log_rpow hNpos θg, Real.log_mul he_pos.ne' hCQ_pos.ne']
    field_simp [hlogN.ne']; ring
  have hlogz : Real.log z = αg * Real.log (N : ℝ) := Real.log_rpow hNpos αg
  have hs_eq : Real.log D_sieve / Real.log z = rem_s / αg := by
    rw [hlogD, hlogz]; field_simp [hlogN.ne', hα_pos.ne']
  have hrem_ge_base : αg + 1 / 100 ≤ rem := by
    cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrem_lo
    · exact hrem_lo
    · unfold αg at *; linarith
  have hrems_ge : αg ≤ rem_s := by dsimp [rem_s]; linarith
  have hrems_le : rem_s ≤ θg := by dsimp [rem_s]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right hrems_ge hlogN.le
  set Q : Finset ℕ := (siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := disjoint_left.mpr fun p h1 h2 => by
    linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
  have hQP : Q ∪ P' = siftPrimes N 1 z := by
    ext p; simp only [Q, P', mem_union, mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ smallPrimeSet u₀ := fun p hp => by
    rcases mem_filter.mp hp with ⟨hs, hpu⟩; rcases mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd chenG Q := prod_nonneg fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ chenG p ∧ chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set I_e : Finset ℕ := I.filter (fun n => e ∣ n)
  set X_e : ℝ := X / (e.totient : ℝ)
  have hX_nn : 0 ≤ X_e := div_nonneg hX (by positivity)
  let L_rat : ℝ := 1
  set V_base : ℝ := 2 * singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  set V_rat : ℝ := eulerProd chenG (siftPrimes N 1 z) / V_base
  have hVbase_pos : 0 < V_base :=
    div_pos (mul_pos (mul_pos (by norm_num) (singularFactor_pos N 1)) (Real.exp_pos _)) (Real.log_pos hz1)
  have hV_err : |V_rat - 1| ≤ δ_LV := hNV N 1 z hN_V hEven le_rfl (by omega) hz_lo hz_hi
  have hLV_err : |L_rat * V_rat - 1| ≤ 3 * δ_LV := by
    simp only [L_rat, one_mul]
    linarith only [hV_err, hδLV]
  have hLV_nn : 0 ≤ L_rat * V_rat := by
    have := (abs_le.mp hLV_err).1; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  have hLV_2 : L_rat * V_rat ≤ 2 := by
    have := (abs_le.mp hLV_err).2; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  set sc2 : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / αg
  have hsc2_64 : sc2 ≤ 64 := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    dsimp [sc2]; unfold αg; linarith
  have hXeV : X_e * eulerProd chenG (Q ∪ P') = (L_rat * V_rat) * sc2 * (scale N X / (e.totient : ℝ)) := by
    rw [hQP]
    have hV : eulerProd chenG (siftPrimes N 1 z) = V_rat * V_base := by
      dsimp [V_rat]; field_simp [hVbase_pos.ne']
    have hetot : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    dsimp [X_e, sc2, L_rat]; rw [hV]; dsimp [V_base]; rw [hlogz]
    unfold scale
    field_simp [hetot, hlogN.ne', hα_pos.ne']
  have hscale_nn : 0 ≤ scale N X / (e.totient : ℝ) :=
    div_nonneg (div_nonneg (mul_nonneg (singularFactor_pos N 1).le hX) hlogN.le) (by positivity)
  have hkern_diff : |gKernel isLower rem_s - gKernel isLower rem| ≤ δ_k / 4 := by
    have hdist : dist rem_s rem < δ_uc := by
      rw [Real.dist_eq, show rem_s - rem = -Δ_Q by dsimp [rem_s]; ring, abs_neg, abs_of_nonneg hΔQ_nn]
      exact hΔQ_uc
    exact (Real.dist_eq _ _ ▸ hδuc rem_s ⟨hrems_ge, hrems_le.trans hθg⟩ rem ⟨by linarith, hrem_hi.trans hθg⟩ hdist).le
  have h64LV : 64 * (3 * δ_LV) ≤ δ_k / 4 := by have : δ_LV ≤ δ_k / 1024 := min_le_right _ _; linarith
  have hh_le := exp_two_mul_h_bjs_le_one (div_nonneg (lt_of_lt_of_le hα_pos hrems_ge).le hα_pos.le)
  cases isLower
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes N 1 z) ≤
      (gKernel false rem + δ_k) * scale N X / (e.totient : ℝ) + gRemSum θg I X N e
    have hub := upper_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) chenG hX_nn
      hz1 hDz hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
    dsimp only at hub; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hub
    have hrem_bd : riRemX I_e (fun _ => (1 : ℝ)) (gProd chenG) X_e Q P' (DPlus D_sieve) ≤ gRemSum θg I X N e :=
      riRem_le_gRemSum I X hdisj hQP hQ_sub hN4 he1 hNe he_sift he_tag rfl (DPlus D_sieve)
        fun S hS T hT => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS hT).2.2
    have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    set err1 : ℝ := ε * C1_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / αg))
    have herr_nn : 0 ≤ err1 := by dsimp [err1]; have := h_bjs_nonneg (rem_s / αg); positivity
    have herr_le : err1 ≤ ε * bjsLyapBound :=
      (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (C1_bjs_le_lyapBound hε0 hε74) hε0.le)
    have hce := bjs_coeff_err_bounds (err := err1)
      (gKernel_le_64 false hrems_ge).1 (gKernel_le_64 false hrems_ge).2
      hLV_nn hLV_2 hLV_err h64LV hkern_diff (by dsimp [sc2]; positivity) hsc2_64
      herr_nn (by linarith)
    have h1 : buchstabF cBuchstab (rem_s / αg) * (L_rat * V_rat * sc2) =
        L_rat * V_rat * gKernel false rem_s := by
      rw [gKernel_eq_buchstab_scale false (lt_of_lt_of_le hα_pos hrems_ge)]
      simp only [Bool.false_eq_true, ↓reduceIte]; dsimp [sc2]; ring
    have hcoeff : (buchstabF cBuchstab (rem_s / αg) +
          ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
        (L_rat * V_rat * sc2) ≤ gKernel false rem + δ_k := by
      rw [add_mul, h1, show ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg) = err1 by
        dsimp [err1]; ring]
      linarith [(abs_le.mp hce.1).2, hce.2]
    have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
    have hassoc1 : (buchstabF cBuchstab (rem_s / αg) +
          ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
        (L_rat * V_rat * sc2 * (scale N X / (e.totient : ℝ))) =
        ((buchstabF cBuchstab (rem_s / αg) +
          ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
          (L_rat * V_rat * sc2)) * (scale N X / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
    have hassoc2 : (gKernel false rem + δ_k) * scale N X / (e.totient : ℝ) =
        (gKernel false rem + δ_k) * (scale N X / (e.totient : ℝ)) := mul_div_assoc _ _ _
    rw [hassoc1] at hub; rw [hassoc2]; linarith
  · simp only [↓reduceIte] at hrem_lo ⊢
    change (gKernel true rem - δ_k) * scale N X / (e.totient : ℝ) - gRemSum θg I X N e ≤
      sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes N 1 z)
    have hDz2 : z ^ 2 ≤ D_sieve := by
      rw [← Real.log_le_log_iff (by positivity) hD_pos, Real.log_pow, hlogz, hlogD]
      have : 2 * αg ≤ rem_s := by dsimp [rem_s]; linarith
      push_cast
      nlinarith
    have hlb := lower_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) chenG hX_nn
      hz1 hDz2 hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
    dsimp only at hlb; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hlb
    have hrem_bd : riRemX I_e (fun _ => (1 : ℝ)) (gProd chenG) X_e Q P' (DMinus D_sieve) ≤ gRemSum θg I X N e :=
      riRem_le_gRemSum I X hdisj hQP hQ_sub hN4 he1 hNe he_sift he_tag rfl (DMinus D_sieve)
        fun S hS T hT => (riRemMinus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz)
          (fun p hp => lt_of_lt_of_le (hP'_lt p hp) hDz) hS hT).2.2
    have hC2_nn : 0 ≤ C2_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    set err2 : ℝ := ε * C2_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / αg))
    have herr_nn : 0 ≤ err2 := by dsimp [err2]; have := h_bjs_nonneg (rem_s / αg); positivity
    have herr_le : err2 ≤ ε * bjsLyapBound :=
      (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (C2_bjs_le_lyapBound hε0 hε74) hε0.le)
    have hce := bjs_coeff_err_bounds (err := err2)
      (gKernel_le_64 true hrems_ge).1 (gKernel_le_64 true hrems_ge).2
      hLV_nn hLV_2 hLV_err h64LV hkern_diff (by dsimp [sc2]; positivity) hsc2_64
      herr_nn (by linarith)
    have h1 : buchstabf cBuchstab (rem_s / αg) * (L_rat * V_rat * sc2) =
        L_rat * V_rat * gKernel true rem_s := by
      rw [gKernel_eq_buchstab_scale true (lt_of_lt_of_le hα_pos hrems_ge)]
      simp only [↓reduceIte]; dsimp [sc2]; ring
    have hcoeff : gKernel true rem - δ_k ≤
        (buchstabf cBuchstab (rem_s / αg) -
          ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
          (L_rat * V_rat * sc2) := by
      rw [sub_mul, h1, show ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg) = err2 by
        dsimp [err2]; ring]
      linarith [(abs_le.mp hce.1).1, hce.2]
    have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
    have hassoc1 : (buchstabf cBuchstab (rem_s / αg) -
          ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
        (L_rat * V_rat * sc2 * (scale N X / (e.totient : ℝ))) =
        ((buchstabf cBuchstab (rem_s / αg) -
          ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
          (L_rat * V_rat * sc2)) * (scale N X / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
    have hassoc2 : (gKernel true rem - δ_k) * scale N X / (e.totient : ℝ) =
        (gKernel true rem - δ_k) * (scale N X / (e.totient : ℝ)) := mul_div_assoc _ _ _
    rw [hassoc1] at hlb; rw [hassoc2]; linarith


end
end VariableSieve
