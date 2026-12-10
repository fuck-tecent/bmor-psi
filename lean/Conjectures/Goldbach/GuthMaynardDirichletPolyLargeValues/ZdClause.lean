import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.Defs

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric ZetaZeroDensityFoundation
open scoped BigOperators

private lemma zd_zero_re_eq_half {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) : ρ.re = (1 : ℝ) / 2 := by
  apply riemannZeta_eq_zero_re ρ hz
  · rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith
  · intro h
    rw [h, Complex.one_re] at h1
    linarith

private lemma zd_local_mult_sum_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ γ ∈ criticalLineZerosFinset T (T + 1),
      ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))).toNat : ℝ) ≤
      Real.log (132 * T) / Real.log (31 / 30) := by
  let c : ℂ := (2 : ℂ) + Complex.I * (T : ℂ)
  let B : Set ℂ := closedBall c (15 / 8)
  let D : Function.locallyFinsuppWithin B ℤ := MeromorphicOn.divisor riemannZeta B
  let φ : ℝ → ℂ := fun γ => (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have h1 : Complex.I * (γ₁ : ℂ) = Complex.I * (γ₂ : ℂ) := add_left_cancel h
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
  have han3 : AnalyticOnNhd ℂ riemannZeta (closedBall c 3) :=
    riemannZeta_analyticOnNhd_jensen_ball hT
  have hanR : AnalyticOnNhd ℂ riemannZeta (closedBall c |(31 / 16 : ℝ)|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16)]
    exact han3.mono (closedBall_subset_closedBall (by norm_num))
  have hanB : AnalyticOnNhd ℂ riemannZeta B :=
    han3.mono (closedBall_subset_closedBall (by norm_num))
  have hne : riemannZeta c ≠ 0 := riemannZeta_ne_zero_re_two T
  have hM : (1 : ℝ) ≤ 33 * T := by linarith
  have hjensen := hanR.sum_divisor_le (r := (15 / 8 : ℝ)) (R := (31 / 16 : ℝ)) (M := 33 * T)
    (by norm_num) (by norm_num) hM hne
    (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16)]
      exact fun z hz => riemannZeta_norm_le_on_jensen_sphere hT hz)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)] at hjensen
  have hratio : (31 / 16 : ℝ) / (15 / 8 : ℝ) = 31 / 30 := by norm_num
  rw [hratio] at hjensen
  have hge := riemannZeta_norm_ge_quarter_re_two T
  have hnorm_pos : 0 < ‖riemannZeta c‖ := by linarith
  have hdiv_le : (33 * T) / ‖riemannZeta c‖ ≤ 132 * T := by
    rw [div_le_iff₀ hnorm_pos]; nlinarith
  have hlog_le : Real.log ((33 * T) / ‖riemannZeta c‖) ≤ Real.log (132 * T) :=
    Real.log_le_log (div_pos (by linarith) hnorm_pos) hdiv_le
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have hjensen' : ((∑ᶠ u, D u : ℤ) : ℝ) ≤ Real.log (132 * T) / Real.log (31 / 30) :=
    le_trans hjensen (div_le_div_of_nonneg_right hlog_le (le_of_lt hlog31))
  have hD_nonneg : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ B
    · change 0 ≤ (MeromorphicOn.divisor riemannZeta B) u
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hu]
      cases analyticOrderAt riemannZeta u <;> simp
    · rw [D.apply_eq_zero_of_notMem hu]
  have hD_eq : ∀ γ ∈ criticalLineZerosFinset T (T + 1),
      ((analyticOrderAt riemannZeta (φ γ)).toNat : ℤ) = D (φ γ) ∧ (1 : ℤ) ≤ D (φ γ) := by
    intro γ hγ
    have hmem : T ≤ γ ∧ γ ≤ T + 1 ∧ riemannZeta (φ γ) = 0 := by
      simpa [criticalLineZerosFinset, criticalLineZerosIn, φ] using hγ
    have hφB : φ γ ∈ B := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsq : ‖φ γ - c‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (φ γ - c).re = -3 / 2 := by simp [φ, c]; norm_num
        have him : (φ γ - c).im = γ - T := by simp [φ, c]
        rw [hre, him]
        nlinarith [hmem.1, hmem.2.1]
      nlinarith [norm_nonneg (φ γ - c)]
    have hdiv_app : D (φ γ) = ((analyticOrderAt riemannZeta (φ γ)).map Nat.cast).untop₀ := by
      change (MeromorphicOn.divisor riemannZeta B) (φ γ) = _
      exact MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hφB
    have han_pt : AnalyticAt ℂ riemannZeta (φ γ) := hanB (φ γ) hφB
    have hnot_zero : ¬ riemannZeta =ᶠ[𝓝 (φ γ)] 0 := by
      intro hzero
      have hconn : IsConnected (({1}ᶜ : Set ℂ)) :=
        isConnected_compl_singleton_of_one_lt_rank (by simp) 1
      have hdiff_compl : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
      have han_compl : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => hdiff_compl.analyticAt (isOpen_compl_singleton.mem_nhds hw)
      have hφ_ne1 : φ γ ≠ 1 := by
        intro h1; have hre := congrArg Complex.re h1; simp [φ] at hre
      have heq0 : Set.EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
        han_compl.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected hφ_ne1 hzero
      have hc_ne1 : c ∈ ({1}ᶜ : Set ℂ) := by
        intro h1; have hre := congrArg Complex.re h1; simp [c] at hre
      exact hne (heq0 hc_ne1)
    have hord_ne_top : analyticOrderAt riemannZeta (φ γ) ≠ ⊤ :=
      analyticOrderAt_eq_top.not.mpr hnot_zero
    have hord_ne_zero : analyticOrderAt riemannZeta (φ γ) ≠ 0 := by
      intro h0; exact ((han_pt.analyticOrderAt_eq_zero).mp h0) hmem.2.2
    cases h : analyticOrderAt riemannZeta (φ γ) with
    | top => exact absurd h hord_ne_top
    | coe n =>
      rw [hdiv_app, h]
      simp only [ENat.toNat_natCast, ENat.map_natCast, WithTop.untop₀_coe]
      refine ⟨trivial, ?_⟩
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      exact hord_ne_zero h
  have hsupp_fin : (Function.support (D : ℂ → ℤ)).Finite :=
    D.finiteSupport (isCompact_closedBall c (15 / 8))
  let S_img : Finset ℂ := (criticalLineZerosFinset T (T + 1)).image φ
  have hsum_int :
      (∑ γ ∈ criticalLineZerosFinset T (T + 1), ((analyticOrderAt riemannZeta (φ γ)).toNat : ℤ)) ≤
        ∑ᶠ u, D u := by
    have h1 : (∑ γ ∈ criticalLineZerosFinset T (T + 1), ((analyticOrderAt riemannZeta (φ γ)).toNat : ℤ)) =
        ∑ u ∈ S_img, D u := by
      rw [Finset.sum_image (fun a _ b _ hab => hφ_inj hab)]
      exact Finset.sum_congr rfl (fun γ hγ => (hD_eq γ hγ).1)
    have hsub : (S_img : Set ℂ) ⊆ Function.support (D : ℂ → ℤ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ, hγ, rfl⟩
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hD_eq γ hγ).2)
    have h2 : ∑ u ∈ S_img, D u ≤ ∑ u ∈ hsupp_fin.toFinset, D u :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hsupp_fin.mem_toFinset.mpr (hsub hz))
        (fun u _ _ => hD_nonneg u)
    have h3 : ∑ u ∈ hsupp_fin.toFinset, D u = ∑ᶠ u, D u :=
      (finsum_eq_sum_of_support_subset _ fun u hu => hsupp_fin.mem_toFinset.mpr hu).symm
    linarith
  have hsum_real :
      (∑ γ ∈ criticalLineZerosFinset T (T + 1), ((analyticOrderAt riemannZeta (φ γ)).toNat : ℝ)) ≤
        ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hsum_int
  exact le_trans hsum_real hjensen'

private lemma zd_global_mult_sum_le (T : ℝ) (hT : 2 ≤ T) :
    ∑ γ ∈ criticalLineZerosFinset 0 T,
      ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))).toNat : ℝ) ≤
      (∑ γ ∈ criticalLineZerosFinset 0 4,
        ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))).toNat : ℝ)) +
      (T + 1) * Real.log (132 * (T + 2)) / Real.log (31 / 30) := by
  let M : ℕ := max 4 (Nat.ceil T)
  let g : ℝ → ℝ := fun γ =>
    ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))).toNat : ℝ)
  have hg_nn : ∀ γ : ℝ, 0 ≤ g γ := fun _ => Nat.cast_nonneg _
  have hcover : criticalLineZerosFinset 0 T ⊆
      criticalLineZerosFinset 0 4 ∪
        (Finset.Ico 4 M).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
    intro γ hγ
    simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
      Set.mem_ofPred_eq] at hγ
    rw [Finset.mem_union]
    by_cases hle4 : γ ≤ 4
    · left
      simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
        Set.mem_ofPred_eq]
      exact ⟨hγ.1, hle4, hγ.2.2⟩
    · right
      push Not at hle4
      have hM_ge_T : T ≤ (M : ℝ) := by
        have h1 : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
        have h2 : (Nat.ceil T : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 4 (Nat.ceil T)
        linarith
      have h4M : 4 < M := by
        have : (4 : ℝ) < (M : ℝ) := by linarith
        exact_mod_cast this
      rw [Finset.mem_biUnion]
      by_cases htop : γ = (M : ℝ)
      · refine ⟨M - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
          Set.mem_ofPred_eq]
        have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        exact ⟨by linarith, by linarith, hγ.2.2⟩
      · have hlt : γ < (M : ℝ) := lt_of_le_of_ne (hγ.2.1.trans hM_ge_T) htop
        let k : ℕ := Nat.floor γ
        have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast hle4.le)
        have hkM : k < M := (Nat.floor_lt (by linarith)).mpr hlt
        refine ⟨k, Finset.mem_Ico.mpr ⟨hk4, hkM⟩, ?_⟩
        simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
          Set.mem_ofPred_eq]
        exact ⟨Nat.floor_le (by linarith), le_of_lt (Nat.lt_floor_add_one γ), hγ.2.2⟩
  have hsum_union_le : ∀ A B : Finset ℝ,
      ∑ γ ∈ A ∪ B, g γ ≤ ∑ γ ∈ A, g γ + ∑ γ ∈ B, g γ := by
    intro A B
    have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
    have hi : 0 ≤ ∑ γ ∈ A ∩ B, g γ := Finset.sum_nonneg (fun _ _ => hg_nn _)
    linarith
  have h1 : ∑ γ ∈ criticalLineZerosFinset 0 T, g γ ≤
      ∑ γ ∈ criticalLineZerosFinset 0 4, g γ +
        ∑ γ ∈ (Finset.Ico 4 M).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)), g γ := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => hg_nn _)).trans
      (hsum_union_le _ _)
  have h2 : ∑ γ ∈ (Finset.Ico 4 M).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)), g γ ≤
      ∑ k ∈ Finset.Ico 4 M, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), g γ := by
    induction (Finset.Ico 4 M) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hsum_union_le _ _).trans (by linarith)
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have h3 : ∑ k ∈ Finset.Ico 4 M, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), g γ ≤
      ((M - 4 : ℕ) : ℝ) * Real.log (132 * (T + 2)) / Real.log (31 / 30) := by
    have hM_le : ∀ k ∈ Finset.Ico 4 M, (k : ℝ) ≤ T + 2 := by
      intro k hk
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkM : k < M := (Finset.mem_Ico.mp hk).2
      have hceil : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      have hM_nat : M = Nat.ceil T := by
        have h4 : 4 < M := by omega
        dsimp [M] at h4 ⊢
        omega
      have hk_le : (k : ℝ) ≤ (Nat.ceil T : ℝ) := by exact_mod_cast (by omega : k ≤ Nat.ceil T)
      linarith
    calc ∑ k ∈ Finset.Ico 4 M, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), g γ
        ≤ ∑ _k ∈ Finset.Ico 4 M, Real.log (132 * (T + 2)) / Real.log (31 / 30) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
          have hloc := zd_local_mult_sum_le (by exact_mod_cast hk4 : (4 : ℝ) ≤ (k : ℝ))
          have hlm : Real.log (132 * (k : ℝ)) ≤ Real.log (132 * (T + 2)) :=
            Real.log_le_log (by positivity) (by nlinarith [hM_le k hk])
          exact hloc.trans (div_le_div_of_nonneg_right hlm hlog31.le)
      _ = ((M - 4 : ℕ) : ℝ) * Real.log (132 * (T + 2)) / Real.log (31 / 30) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  have hMsub : ((M - 4 : ℕ) : ℝ) ≤ T + 1 := by
    by_cases h4 : M ≤ 4
    · have : M - 4 = 0 := by omega
      rw [this, Nat.cast_zero]; linarith
    · have hM_eq : M = Nat.ceil T := by dsimp [M] at h4 ⊢; omega
      have hceil : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      have hle : ((M - 4 : ℕ) : ℝ) ≤ (Nat.ceil T : ℝ) := by exact_mod_cast (by omega : M - 4 ≤ Nat.ceil T)
      linarith
  have hlog_nn : 0 ≤ Real.log (132 * (T + 2)) / Real.log (31 / 30) :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog31.le
  have h4 : ((M - 4 : ℕ) : ℝ) * Real.log (132 * (T + 2)) / Real.log (31 / 30) ≤
      (T + 1) * Real.log (132 * (T + 2)) / Real.log (31 / 30) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hMsub hlog_nn
  linarith

theorem zd_clause :
    ∀ ε : ℝ, 0 < ε → ∃ C_ZD : ℝ, 0 < C_ZD ∧ ∀ (σ T : ℝ),
      (1 : ℝ) / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      tsum (fun ρ : {ρ : ℂ // σ ≤ ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} =>
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)) ≤
        C_ZD * T ^ ((30 : ℝ) * (1 - σ) / 13 + ε) := by
  intro ε hε
  let M₀ : ℝ := ∑ γ ∈ criticalLineZerosFinset 0 4,
    ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))).toNat : ℝ)
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let K : ℝ := (2 * (13 / 2 : ℝ) * (264 : ℝ) ^ ((2 : ℝ) / 13)) / Real.log (31 / 30)
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have hKpos : 0 < K := by positivity
  let C_ZD : ℝ := M₀ + K + 1
  refine ⟨C_ZD, by positivity, ?_⟩
  intro σ T hσ1 hσ2 hT
  by_cases hgt : (1 : ℝ) / 2 < σ
  · have hempty : IsEmpty {ρ : ℂ // σ ≤ ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} := by
      refine ⟨fun ρ => ?_⟩
      have hre := zd_zero_re_eq_half (by linarith [ρ.2.1]) ρ.2.2.1 ρ.2.2.2.2.2
      linarith [ρ.2.1]
    rw [tsum_empty]
    positivity
  · have hσ_eq : σ = (1 : ℝ) / 2 := by linarith
    let S := {ρ : ℂ // σ ≤ ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}
    let f : S → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)
    let emb : S → ℝ := fun ρ => ρ.1.im
    have hemb_mem : ∀ ρ : S, emb ρ ∈ criticalLineZerosFinset 0 T := by
      intro ρ
      have hre := zd_zero_re_eq_half (by linarith [ρ.2.1]) ρ.2.2.1 ρ.2.2.2.2.2
      have hρ_eq : ρ.1 = (1 / 2 : ℂ) + Complex.I * (ρ.1.im : ℂ) := by
        apply Complex.ext
        · simp [hre]
        · simp
      simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
        Set.mem_ofPred_eq, emb]
      refine ⟨ρ.2.2.2.1.le, ρ.2.2.2.2.1, ?_⟩
      rw [← hρ_eq]
      exact ρ.2.2.2.2.2
    have hemb_inj : Function.Injective emb := by
      intro ρ₁ ρ₂ h
      have hre₁ := zd_zero_re_eq_half (by linarith [ρ₁.2.1]) ρ₁.2.2.1 ρ₁.2.2.2.2.2
      have hre₂ := zd_zero_re_eq_half (by linarith [ρ₂.2.1]) ρ₂.2.2.1 ρ₂.2.2.2.2.2
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · exact h
    have hfin : Finite S := Finite.of_injective (fun ρ : S => (⟨emb ρ, hemb_mem ρ⟩ : criticalLineZerosFinset 0 T))
      (fun a b h => hemb_inj (congrArg Subtype.val h))
    let _ : Fintype S := Fintype.ofFinite S
    rw [tsum_fintype]
    have hsum_le : ∑ ρ : S, f ρ ≤
        ∑ γ ∈ criticalLineZerosFinset 0 T,
          ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))).toNat : ℝ) := by
      have hrew : ∑ ρ : S, f ρ =
          ∑ ρ : S, ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (emb ρ : ℂ))).toNat : ℝ) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hre := zd_zero_re_eq_half (by linarith [ρ.2.1]) ρ.2.2.1 ρ.2.2.2.2.2
        have hρ_eq : ρ.1 = (1 / 2 : ℂ) + Complex.I * (emb ρ : ℂ) := by
          apply Complex.ext <;> simp [hre, emb]
        dsimp [f]; rw [hρ_eq]
      rw [hrew]
      have himg : ∑ γ ∈ Finset.univ.image emb,
          ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))).toNat : ℝ) =
          ∑ ρ : S, ((analyticOrderAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (emb ρ : ℂ))).toNat : ℝ) :=
        Finset.sum_image (fun a _ b _ hab => hemb_inj hab)
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨ρ, _, rfl⟩; exact hemb_mem ρ)
        (fun _ _ _ => Nat.cast_nonneg _)
    have hglob := zd_global_mult_sum_le T hT
    have hTpos : 0 < T := by linarith
    have hlog_bd : Real.log (132 * (T + 2)) ≤ (13 / 2 : ℝ) * (264 : ℝ) ^ ((2 : ℝ) / 13) * T ^ ((2 : ℝ) / 13) := by
      have hle264 : 132 * (T + 2) ≤ 264 * T := by linarith
      have h1 : Real.log (132 * (T + 2)) ≤ Real.log (264 * T) :=
        Real.log_le_log (by positivity) hle264
      have h2 : Real.log ((264 * T) ^ ((2 : ℝ) / 13)) ≤ (264 * T) ^ ((2 : ℝ) / 13) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 264 * T) (2 / 13))
        linarith
      rw [Real.log_rpow (by positivity : 0 < 264 * T)] at h2
      have h3 : Real.log (264 * T) ≤ (13 / 2 : ℝ) * (264 * T) ^ ((2 : ℝ) / 13) := by linarith
      rw [Real.mul_rpow (by norm_num) hTpos.le] at h3
      linarith
    have hT15 : T ^ ((15 : ℝ) / 13) ≤ T ^ ((30 : ℝ) * (1 - σ) / 13 + ε) := by
      rw [hσ_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hT15_ge1 : 1 ≤ T ^ ((15 : ℝ) / 13) := Real.one_le_rpow (by linarith) (by norm_num)
    have hprod : (T + 1) * Real.log (132 * (T + 2)) / Real.log (31 / 30) ≤ K * T ^ ((15 : ℝ) / 13) := by
      have hT1 : T + 1 ≤ 2 * T := by linarith
      have hmul : (T + 1) * Real.log (132 * (T + 2)) ≤
          (2 * T) * ((13 / 2 : ℝ) * (264 : ℝ) ^ ((2 : ℝ) / 13) * T ^ ((2 : ℝ) / 13)) :=
        mul_le_mul hT1 hlog_bd (Real.log_nonneg (by linarith)) (by positivity)
      have hpow : T * T ^ ((2 : ℝ) / 13) = T ^ ((15 : ℝ) / 13) := by
        conv_lhs => arg 1; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hTpos]; congr 1; norm_num
      have hdiv := div_le_div_of_nonneg_right hmul hlog31.le
      calc (T + 1) * Real.log (132 * (T + 2)) / Real.log (31 / 30)
          ≤ (2 * T) * ((13 / 2 : ℝ) * (264 : ℝ) ^ ((2 : ℝ) / 13) * T ^ ((2 : ℝ) / 13)) /
              Real.log (31 / 30) := hdiv
        _ = K * (T * T ^ ((2 : ℝ) / 13)) := by dsimp [K]; ring
        _ = K * T ^ ((15 : ℝ) / 13) := by rw [hpow]
    calc ∑ ρ : S, f ρ
        ≤ M₀ + (T + 1) * Real.log (132 * (T + 2)) / Real.log (31 / 30) := hsum_le.trans hglob
      _ ≤ M₀ + K * T ^ ((15 : ℝ) / 13) := by linarith [hprod]
      _ ≤ (M₀ + K + 1) * T ^ ((15 : ℝ) / 13) := by nlinarith
      _ ≤ C_ZD * T ^ ((30 : ℝ) * (1 - σ) / 13 + ε) :=
          mul_le_mul_of_nonneg_left hT15 (by positivity)

end
end GMProof
