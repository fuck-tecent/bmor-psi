import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneLogDerivMultiplicity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneSummabilityMultiplicity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneQuotientCancellation
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneOrderFromMaxModulus
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardZeroSetMultiplicity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardTheorem
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardGeneralFactorizationBase

/- Adapted from the linnik-69-slab reference proof by JiangZhexin. Copyright (c) 2026 Nicholas Bulka. All rights reserved. Apache-2.0. -/
open scoped BigOperators
open Complex Real Filter Topology
namespace Hadamard
namespace General
set_option maxHeartbeats 4000000 in

theorem order_Q_le_lam_of_factorization
    {f Q : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (hQ_entire : Differentiable ℂ Q) (hQ_ne : ∀ z : ℂ, Q z ≠ 0)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    {p : ℕ} (hp : p = Nat.floor lam)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_inj : Function.Injective Z.z)
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ)
    (hfact : ∀ z : ℂ,
      f z = canonicalProductZeroSetMultiplicityRank Z p z * Q z) :
    hasFiniteOrder Q ∧ order Q ≤ lam := by

  suffices key : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : ℝ in Filter.atTop,
        maxModulus Q r ≤ Real.exp (r ^ (lam + ε)) by
    constructor
    · 
      obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (key 1 one_pos)
      refine ⟨hQ_entire, lam + 2, max R₀ 2, fun z hz => ?_⟩
      have hr_ge : R₀ ≤ ‖z‖ := le_trans (le_max_left _ _) hz
      have h2_le : (2 : ℝ) ≤ ‖z‖ := le_trans (le_max_right _ _) hz
      have hr_pos : (0 : ℝ) < ‖z‖ := by linarith
      calc ‖Q z‖
          ≤ maxModulus Q ‖z‖ := norm_le_maxModulus_of_norm_le Q hQ_entire hr_pos (le_refl _)
        _ ≤ Real.exp (‖z‖ ^ (lam + 1)) := hR₀ ‖z‖ hr_ge
        _ < Real.exp (‖z‖ ^ (lam + 2)) := by
            apply Real.exp_lt_exp.mpr
            exact Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < ‖z‖) (by linarith)
    · 
      exact order_le_of_forall_pos_eventually_maxModulus_le_exp_rpow_add
        Q lam hlam hQ_entire key
  
  intro ε hε
  set P := canonicalProductZeroSetMultiplicityRank Z p
  have h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ := by
    intro s
    constructor
    · intro hs
      have hP_zero : canonicalProductZeroSetMultiplicityRank Z p s = 0 := by
        by_contra hP_nonzero
        have hfs_nonzero : f s ≠ 0 := by
          rw [hfact s]
          exact mul_ne_zero hP_nonzero (hQ_ne s)
        exact hfs_nonzero hs
      exact
        (canonicalProductZeroSetMultiplicityRank_eq_zero_iff Z hsum h_inj h_z_ne_zero s).mp
          hP_zero
    · rintro ⟨ρ, rfl⟩
      rw [hfact]
      exact mul_eq_zero_of_left
        ((canonicalProductZeroSetMultiplicityRank_eq_zero_iff Z hsum h_inj h_z_ne_zero _).mpr
          ⟨ρ, rfl⟩) _
  
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨R₁, hR₁⟩ :=
    Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le f hf_finite hf_order_le (ε / 3) hε3

  have hP_lower :
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ R₂ : ℝ, ∀ r : ℝ, R₂ ≤ r →
        ∃ R : ℝ, r ≤ R ∧ R ≤ 2 * r ∧
          ∀ z : ℂ, ‖z‖ = R →
            Real.exp (-(C₀ * R ^ (lam + ε / 3))) ≤ ‖P z‖ := by

    have hf0 : f 0 ≠ 0 := by
      rw [hfact 0]; apply mul_ne_zero _ (hQ_ne 0)
      
      simp only [P, canonicalProductZeroSetMultiplicityRank]
      have h_all_one : ∀ i : Z.ZeroWithMultiplicity,
          weierstrass_E p (0 / Z.zWithMultiplicity i) = 1 := by
        intro i; simp [weierstrass_E]
      simp only [h_all_one, tprod_one]; exact one_ne_zero

    have hcount : ∃ C_n : ℝ, 0 < C_n ∧ ∃ R_n : ℝ, 0 < R_n ∧
        ∀ r : ℝ, R_n ≤ r →
          ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero).ncard ≤ C_n * r ^ (lam + ε / 9) := by
      
      have hε9 : 0 < ε / 9 := by linarith
      obtain ⟨R₀', hR₀'⟩ :=
        Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le
          f hf_finite hf_order_le (ε / 9) hε9
      
      have hf_zero : ∀ ρ, f (Z.z ρ) = 0 := by
        intro ρ; rw [hfact]; exact mul_eq_zero_of_left
          ((canonicalProductZeroSetMultiplicityRank_eq_zero_iff Z hsum h_inj h_z_ne_zero _).mpr
            ⟨ρ, rfl⟩) _

      have hZ_in_supp : ∀ ρ (R : ℝ), ‖Z.z ρ‖ ≤ R →
          Z.z ρ ∈ (MeromorphicOn.divisor f (Metric.closedBall 0 |R|)).support := by
        intro ρ R hρR
        
        have hmem : Z.z ρ ∈ Metric.closedBall (0 : ℂ) |R| := by
          simpa [Metric.mem_closedBall] using le_trans hρR (le_abs_self R)
        
        have hmer : MeromorphicOn f (Metric.closedBall (0 : ℂ) |R|) :=
          fun z _ => (hf_entire.analyticAt z).meromorphicAt
        
        have hdiv_val := MeromorphicOn.divisor_apply hmer hmem
        
        have hmer_eq := (hf_entire.analyticAt (Z.z ρ)).meromorphicOrderAt_eq
        
        have hord_ne_top : analyticOrderAt f (Z.z ρ) ≠ ⊤ := by
          intro htop
          have : analyticOrderNatAt f (Z.z ρ) = 0 := by simp [analyticOrderNatAt, htop]
          rw [h_mult ρ] at this; exact (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)) this
        
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hord_ne_top
        
        have hn_val : n = Z.mult ρ := by
          have h1 : analyticOrderNatAt f (Z.z ρ) = n := by
            unfold analyticOrderNatAt; rw [← hn]; rfl
          linarith [h_mult ρ, h1]
        
        have hdiv_ne : (MeromorphicOn.divisor f (Metric.closedBall 0 |R|)) (Z.z ρ) ≠ 0 := by
          rw [hdiv_val, hmer_eq, ← hn]
          have hn_int_ne_zero : (n : ℤ) ≠ 0 := by
            exact_mod_cast Nat.pos_iff_ne_zero.mp (hn_val ▸ Z.mult_pos ρ)
          exact hn_int_ne_zero
        exact Function.mem_support.mpr hdiv_ne
      
      set C_n := (2 ^ (lam + ε / 9) + |Real.log ‖f 0‖| + 1) / Real.log 2 + 1
      refine ⟨C_n, by positivity, max (R₀' / 2 + 1) 1, by positivity, fun r hr => ?_⟩
      have hr1 : (1 : ℝ) ≤ r := le_trans (le_max_right _ _) hr
      have hr_pos : (0 : ℝ) < r := by linarith
      have h2r_ge : R₀' ≤ 2 * r := by
        have := le_max_left (R₀' / 2 + 1) (1 : ℝ)
        linarith [le_trans this hr]

      have himage_sub : Z.z '' {ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} ⊆
          {u : ℂ | u ∈ (MeromorphicOn.divisor f (Metric.closedBall 0 |2 * r|)).support ∧
           ‖u‖ ≤ (2 * r) / 2} := by
        rintro u ⟨ρ, hρ, rfl⟩
        simp only [Set.mem_ofPred_eq] at hρ ⊢
        exact ⟨hZ_in_supp ρ (2 * r) (by linarith [hρ]), by linarith [hρ]⟩
      
      have hfin : ({u : ℂ | u ∈ (MeromorphicOn.divisor f
          (Metric.closedBall 0 |2 * r|)).support ∧ ‖u‖ ≤ (2 * r) / 2}).Finite :=
        Set.Finite.subset ((MeromorphicOn.divisor f _).finiteSupport
          (isCompact_closedBall _ _)) fun u ⟨hu, _⟩ => hu
      
      have hjensen := Hadamard.ZeroCounting.card_zeros_le_of_max_one_maxModulus
        f (by linarith : (0 : ℝ) < 2 * r) hf_entire hf0
      
      have hlog_bound : Real.log (max 1 (maxModulus f (2 * r))) ≤ (2 * r) ^ (lam + ε / 9) := by
        by_cases h : maxModulus f (2 * r) ≤ 1
        · rw [max_eq_left h, Real.log_one]
          exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * r) _
        · push Not at h; rw [max_eq_right h.le]
          exact le_trans (Real.log_le_log (by linarith) (hR₀' _ h2r_ge)) (by rw [Real.log_exp])
      
      have hr_rpow : (1 : ℝ) ≤ r ^ (lam + ε / 9) := by
        calc (1 : ℝ) = r ^ (0 : ℝ) := (rpow_zero r).symm
          _ ≤ r ^ (lam + ε / 9) := rpow_le_rpow_of_exponent_le hr1 (by linarith)
      
      calc (↑({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r}).ncard : ℝ)
          = ↑(Z.z '' {ρ : Z.Zero | ‖Z.z ρ‖ ≤ r}).ncard :=
            by rw [Set.ncard_image_of_injective _ h_inj]
        _ ≤
            ↑({u : ℂ |
                u ∈ (MeromorphicOn.divisor f (Metric.closedBall 0 |2 * r|)).support ∧
                  ‖u‖ ≤ (2 * r) / 2}).ncard :=
            by exact_mod_cast Set.ncard_le_ncard himage_sub hfin
        _ ≤
            (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2 := hjensen
        _ ≤ ((2 * r) ^ (lam + ε / 9) + |Real.log ‖f 0‖|) / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith [hlog_bound, neg_abs_le (Real.log ‖f 0‖)]
        _ ≤
            (2 ^ (lam + ε / 9) * r ^ (lam + ε / 9) + |Real.log ‖f 0‖| * r ^ (lam + ε / 9)) /
              Real.log 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have h2r : (2 * r) ^ (lam + ε / 9) = 2 ^ (lam + ε / 9) * r ^ (lam + ε / 9) :=
              mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith)
            linarith [mul_le_mul_of_nonneg_left hr_rpow (abs_nonneg (Real.log ‖f 0‖))]
        _ = (2 ^ (lam + ε / 9) + |Real.log ‖f 0‖|) / Real.log 2 * r ^ (lam + ε / 9) := by
            ring
        _ ≤ C_n * r ^ (lam + ε / 9) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simp only [C_n]
            have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
            have := div_le_div_of_nonneg_right
              (show (2 : ℝ) ^ (lam + ε / 9) + |Real.log ‖f 0‖| ≤
                    2 ^ (lam + ε / 9) + |Real.log ‖f 0‖| + 1 by linarith)
              hlog2.le
            linarith
    obtain ⟨C_n, hCn_pos, R_n, hRn_pos, hcount_le⟩ := hcount

    have hgood : ∃ R_g : ℝ, 0 < R_g ∧ ∀ r : ℝ, R_g ≤ r →
        ∃ R δ₀ : ℝ, r ≤ R ∧ R ≤ 2 * r ∧ 0 < δ₀ ∧
          δ₀ ≤ r ∧
          (∀ ρ : Z.Zero, δ₀ ≤ |‖Z.z ρ‖ - R|) ∧
          r / (2 * (C_n * (3 * r) ^ (lam + ε / 9) + 2)) ≤ δ₀ := by
      
      have hsum_unit : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ (p + 1)) := by
        exact hsum.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)))
      
      have hfin_ball : ∀ R : ℝ, 0 < R →
          ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ R} : Set Z.Zero).Finite :=
        fun R hR => Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_pow
          h_z_ne_zero hsum_unit hR

      refine ⟨max R_n 1, by positivity, fun r hr => ?_⟩
      have hr1 : (1 : ℝ) ≤ r := le_trans (le_max_right _ _) hr
      have hr_pos : (0 : ℝ) < r := by linarith
      set S := {ρ : Z.Zero | ‖Z.z ρ‖ ≤ 3 * r}
      have hS_fin := hfin_ball (3 * r) (by linarith)
      set N := S.ncard
      set δ₀ := r / (2 * ((N : ℝ) + 1)) with hδ₀_def
      have hδ₀_pos : (0 : ℝ) < δ₀ := by positivity
      have hN_cast_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hδ₀_le_r : δ₀ ≤ r := div_le_self hr_pos.le (by linarith)
      
      set Rk := fun k : Fin (N + 1) => r + (2 * (↑↑k : ℝ) + 1) * δ₀
      have hk_cast_nn : ∀ k : Fin (N + 1), (0 : ℝ) ≤ (↑↑k : ℝ) :=
        fun k => Nat.cast_nonneg _
      have hRk_lo : ∀ k, r ≤ Rk k := fun k => by
        have hk_term_nonneg : 0 ≤ (2 * (↑↑k : ℝ) + 1) * δ₀ := by
          nlinarith [hk_cast_nn k, hδ₀_pos.le]
        nlinarith
      have hRk_hi : ∀ k, Rk k ≤ 2 * r := by
        intro k
        have hk_le : (↑↑k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
        have h1 : (2 * (↑↑k : ℝ) + 1) * δ₀ ≤ (2 * (N : ℝ) + 1) * δ₀ := by nlinarith
        have h2 : (2 * (N : ℝ) + 1) * δ₀ ≤ r := by
          have hδ₀_cancel : δ₀ * (2 * ((N : ℝ) + 1)) = r := by
            rw [hδ₀_def]; field_simp
          nlinarith [mul_le_mul_of_nonneg_right
            (show (2 * (N:ℝ) + 1) ≤ 2 * ((N:ℝ) + 1) by linarith) hδ₀_pos.le]
        linarith
      
      have hRk_sp :
          ∀ k₁ k₂ : Fin (N + 1), k₁ ≠ k₂ → 2 * δ₀ ≤ |Rk k₁ - Rk k₂| := by
        intro k₁ k₂ hne
        have hval_ne : (↑↑k₁ : ℕ) ≠ ↑↑k₂ := Fin.val_ne_of_ne hne
        
        have heq :
            r + (2 * (↑↑k₁ : ℝ) + 1) * δ₀ - (r + (2 * ↑↑k₂ + 1) * δ₀) =
              2 * ((↑↑k₁ : ℝ) - ↑↑k₂) * δ₀ := by
          ring
        rw [heq, abs_mul, abs_mul, abs_of_pos hδ₀_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        suffices (1 : ℝ) ≤ |(↑↑k₁ : ℝ) - ↑↑k₂| by nlinarith
        have hcast_ne : (↑↑k₁ : ℤ) ≠ ↑↑k₂ := by
          exact_mod_cast hval_ne
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hcast_ne)
      
      suffices ∃ k : Fin (N + 1), ∀ ρ ∈ S, δ₀ ≤ |‖Z.z ρ‖ - Rk k| by
        obtain ⟨k, hk⟩ := this
        refine ⟨Rk k, δ₀, hRk_lo k, hRk_hi k, hδ₀_pos, hδ₀_le_r, ?_, ?_⟩
        · intro ρ
          by_cases hρS : ρ ∈ S
          · exact hk ρ hρS
          · 
            have hρ_large : 3 * r < ‖Z.z ρ‖ := by
              change ¬(‖Z.z ρ‖ ≤ 3 * r) at hρS
              linarith
            calc
              δ₀ ≤ r := hδ₀_le_r
              _ ≤ ‖Z.z ρ‖ - Rk k := by linarith [hRk_hi k]
              _ ≤ |‖Z.z ρ‖ - Rk k| := le_abs_self _
        · have hN_le : (N : ℝ) ≤ C_n * (3 * r) ^ (lam + ε / 9) := by
            have hRn_le_r : R_n ≤ r := le_trans (le_max_left _ _) hr
            have h3r_ge : R_n ≤ 3 * r := by linarith
            exact_mod_cast hcount_le (3 * r) h3r_ge
          have hden_le :
              2 * ((N : ℝ) + 1) ≤ 2 * (C_n * (3 * r) ^ (lam + ε / 9) + 2) := by
            nlinarith
          have hnum_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hden_pos : 0 < 2 * ((N : ℝ) + 1) := by positivity
          have hdiv :
              r / (2 * (C_n * (3 * r) ^ (lam + ε / 9) + 2))
                ≤ r / (2 * ((N : ℝ) + 1)) := by
            exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
          simpa [hδ₀_def] using hdiv
      
      by_contra h_no_good; push Not at h_no_good
      
      choose g hg_mem hg_close using h_no_good
      
      have g_inj : Function.Injective g := by
        intro k₁ k₂ hgk; by_contra hne
        have h_sp := hRk_sp k₁ k₂ hne
        have h1 : |‖Z.z (g k₂)‖ - Rk k₁| < δ₀ := hgk ▸ hg_close k₁
        have h2 := hg_close k₂
        
        set v := ‖Z.z (g k₂)‖
        have htri : |Rk k₁ - Rk k₂| ≤ |Rk k₁ - v| + |v - Rk k₂| := by
          have h := norm_add_le (Rk k₁ - v) (v - Rk k₂)
          simp only [Real.norm_eq_abs] at h
          rwa [show Rk k₁ - v + (v - Rk k₂) = Rk k₁ - Rk k₂ from by ring] at h
        rw [abs_sub_comm] at h1  
        linarith [le_trans h_sp htri, add_lt_add h1 h2]
      
      have : N + 1 ≤ N := calc
        N + 1 = Set.ncard (Set.range g) := by
          rw [Set.ncard_range_of_injective g_inj, Nat.card_fin]
        _ ≤ S.ncard := Set.ncard_le_ncard (fun _ ⟨k, hk⟩ => hk ▸ hg_mem k) hS_fin
      omega
    obtain ⟨R_g, hRg_pos, hgood_radius⟩ := hgood

    have hcircle_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ R_c : ℝ, ∀ r : ℝ, R_c ≤ r →
        ∀ R δ₀ : ℝ, r ≤ R → R ≤ 2 * r → 0 < δ₀ →
        δ₀ ≤ r →
        r / (2 * (C_n * (3 * r) ^ (lam + ε / 9) + 2)) ≤ δ₀ →
        (∀ ρ : Z.Zero, δ₀ ≤ |‖Z.z ρ‖ - R|) →
        ∀ z : ℂ, ‖z‖ = R →
          Real.exp (-(C₀ * R ^ (lam + ε / 3))) ≤ ‖P z‖ := by

      set ZWM := Z.ZeroWithMultiplicity
      set zw := Z.zWithMultiplicity
      have hzw_ne : ∀ i : ZWM, zw i ≠ 0 := fun i => h_z_ne_zero i.1
      have hsum_zwm : Summable (fun i : ZWM => (1 : ℝ) / ‖zw i‖ ^ (p + 1)) :=
        summable_inv_norm_pow_zWithMultiplicity Z hsum
      
      obtain ⟨C_far, hC_far⟩ := weierstrass_E_small_disk_lower_bound p
      set C_far' := max C_far 0
      have hCf_nn : 0 ≤ C_far' := le_max_right _ _
      
      set S := ∑' i : ZWM, (1 : ℝ) / ‖zw i‖ ^ (p + 1)

      have hp_le_lam : (p : ℝ) ≤ lam := by
        simpa [hp] using Nat.floor_le hlam
      have hlam_lt_p1 : lam < (p : ℝ) + 1 := by
        simpa [hp] using Nat.lt_floor_add_one lam
      set δcount : ℝ := min (ε / 9) (((p : ℝ) + 1 - lam) / 2)
      have hδcount_pos : 0 < δcount := by
        have hgap_pos : 0 < (((p : ℝ) + 1 - lam) / 2) := by
          have : 0 < (p : ℝ) + 1 - lam := sub_pos.mpr hlam_lt_p1
          simpa using half_pos this
        exact lt_min (by linarith) hgap_pos
      have hδcount_le_eps9 : δcount ≤ ε / 9 := min_le_left _ _
      have hlamδ_lt_p1 : lam + δcount < (p : ℝ) + 1 := by
        have hδcount_le_gap : δcount ≤ (((p : ℝ) + 1 - lam) / 2) := min_le_right _ _
        linarith
      obtain ⟨n_ball, C_ball, hCball_nonneg, hball_weighted⟩ :=
        sum_mult_div_norm_pow_le_rpow_of_two_pow
          (f := f) hf_entire hf_finite hlam hf_order_le Z h_zeros_only h_inj
          h_z_ne_zero h_mult hp_le_lam hδcount_pos
      obtain ⟨n_tail, C_tail, hCtail_nonneg, htail_weighted⟩ :=
        tsum_mult_div_norm_pow_tail_le_rpow_of_two_pow
          (f := f) hf_entire hf_finite hlam hf_order_le Z h_zeros_only h_inj
          h_z_ne_zero h_mult hδcount_pos hlamδ_lt_p1
      set s_exp : ℝ := lam + ε / 9
      set αnear : ℝ := lam + δcount - p
      set qtail : ℝ := (2 : ℝ) ^ (lam + δcount - ((p : ℝ) + 1))
      have hαnear_pos : 0 < αnear := by
        linarith
      have hαnear_nonneg : 0 ≤ αnear := le_of_lt hαnear_pos
      set Rdyad_ball : ℝ := (2 : ℝ) ^ n_ball
      set Rdyad_tail : ℝ := (2 : ℝ) ^ n_tail
      set K0 : ℝ := 8 * (C_n * 3 ^ s_exp + 2)
      have hK0_gt1 : 1 < K0 := by
        have hpow_nonneg : 0 ≤ (3 : ℝ) ^ s_exp := by
          positivity
        nlinarith [hCn_pos.le, hpow_nonneg]
      have hK0_pos : 0 < K0 := lt_trans zero_lt_one hK0_gt1
      set KnearBase : ℝ :=
        (2 : ℝ) ^ p * (((p : ℝ) + Real.log K0) + s_exp / (ε / 9))
      set Knear : ℝ := KnearBase * C_ball * 4 ^ αnear
      have hqtail_pos : 0 < qtail := by
        dsimp [qtail]
        positivity
      set Kfar : ℝ := C_far' * C_tail * qtail⁻¹
      set Ksum : ℝ := Knear + Kfar
      have hε9 : 0 < ε / 9 := by linarith
      have hRabs_exists : ∃ Rabs : ℝ, ∀ x : ℝ, Rabs ≤ x → Ksum ≤ x ^ (ε / 9) := by
        have hpow := Filter.Tendsto.eventually_ge_atTop (tendsto_rpow_atTop hε9) Ksum
        obtain ⟨Rabs, hRabs⟩ := Filter.eventually_atTop.mp hpow
        exact ⟨Rabs, fun x hx => hRabs x hx⟩
      obtain ⟨Rabs, hRabs⟩ := hRabs_exists
      set R_c : ℝ := max 2 (max Rdyad_ball (max Rdyad_tail Rabs))
      
      refine
        ⟨1, one_pos, R_c,
          fun r hr R δ₀ hrR hR2r hδ₀_pos hδ₀_le_r hδ₀_lb hsep z hz => ?_⟩
      have hr_pos : 0 < r := by linarith
      have hR_pos : 0 < R := by linarith
      have hmul : Multipliable (fun i : ZWM => weierstrass_E p (z / zw i)) :=
        Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow hzw_ne hsum_zwm z
      have hz_ne : ∀ i : ZWM, z ≠ zw i := by
        intro i hEq
        have hsep_i := hsep i.1
        have hnorm_eq : ‖Z.z i.1‖ = R := by
          calc
            ‖Z.z i.1‖ = ‖zw i‖ := by rfl
            _ = ‖z‖ := by simpa using congrArg norm hEq.symm
            _ = R := hz
        have habs_eq : |‖Z.z i.1‖ - R| = 0 := by simp [hnorm_eq]
        linarith
      have hfac_ne : ∀ i : ZWM, weierstrass_E p (z / zw i) ≠ 0 :=
        fun i => weierstrass_E_ne_zero_general p (by
          intro h; exact hz_ne i (by field_simp [hzw_ne i] at h; exact h))

      have hδ₁_pos : 0 < δ₀ / (4 * r) := by positivity
      set C_near : ℝ := (2 : ℝ) ^ p * ((p : ℝ) + |Real.log (δ₀ / (4 * r))|)
      have hCn_nn : 0 ≤ C_near := by
        dsimp [C_near]
        positivity
      have hC_near : ∀ w : ℂ, (1 : ℝ) / 2 ≤ ‖w‖ → δ₀ / (4 * r) ≤ ‖w - 1‖ →
          Real.log ‖weierstrass_E p w‖ ≥ -C_near * ‖w‖ ^ p := by
        intro w hw hd
        simpa [C_near, mul_assoc, mul_left_comm, mul_comm] using
          weierstrass_E_away_from_one_lower_bound_explicit p (δ₀ / (4 * r)) hδ₁_pos w hw hd
      let a : ZWM → ℝ := fun i =>
        if ‖zw i‖ ≤ 2 * R then C_near * ‖z / zw i‖ ^ p
        else C_far' * ‖z / zw i‖ ^ (p + 1)

      have hfac_bound : ∀ i : ZWM, Real.exp (-(a i)) ≤ ‖weierstrass_E p (z / zw i)‖ := by
        intro i
        by_cases hsmall : ‖zw i‖ ≤ 2 * R
        · 
          have hw_big : (1 / 2 : ℝ) ≤ ‖z / zw i‖ := by
            have hzi_pos : 0 < ‖zw i‖ := norm_pos_iff.2 (hzw_ne i)
            have hzi_le : ‖zw i‖ ≤ 2 * ‖z‖ := by simpa [hz] using hsmall
            have hmul : (1 / 2 : ℝ) * ‖zw i‖ ≤ ‖z‖ := by
              have := mul_le_mul_of_nonneg_left hzi_le (by positivity : 0 ≤ (1 / 2 : ℝ))
              simpa using (le_trans this (le_of_eq (by nlinarith)))
            have : (1 / 2 : ℝ) ≤ ‖z‖ / ‖zw i‖ := (le_div_iff₀ hzi_pos).2 hmul
            simpa [norm_div] using this
          have hdist : δ₀ / (4 * r) ≤ ‖z / zw i - 1‖ := by
            have hzi_pos : 0 < ‖zw i‖ := norm_pos_iff.2 (hzw_ne i)
            have hδ0_le : δ₀ ≤ ‖z - zw i‖ := by
              have hsep_i : δ₀ ≤ |‖Z.z i.1‖ - R| := hsep i.1
              have habs : |‖Z.z i.1‖ - R| ≤ ‖Z.z i.1 - z‖ := by
                have := abs_norm_sub_norm_le (Z.z i.1) z
                simpa [hz] using this
              have : δ₀ ≤ ‖Z.z i.1 - z‖ := le_trans hsep_i habs
              rw [norm_sub_rev]; exact this
            have hden_le : ‖zw i‖ ≤ 4 * r := by
              have : ‖zw i‖ ≤ 2 * R := hsmall
              nlinarith [this, hR2r]
            have hδ1_le : δ₀ / (4 * r) ≤ δ₀ / ‖zw i‖ := by
              have hδ0_nonneg : 0 ≤ δ₀ := le_of_lt hδ₀_pos
              exact div_le_div_of_nonneg_left hδ0_nonneg hzi_pos hden_le
            have hδ0_div : δ₀ / ‖zw i‖ ≤ ‖z - zw i‖ / ‖zw i‖ :=
              div_le_div_of_nonneg_right hδ0_le (le_of_lt hzi_pos)
            have hmain : δ₀ / (4 * r) ≤ ‖z - zw i‖ / ‖zw i‖ := by
              exact le_trans hδ1_le hδ0_div
            have hne : zw i ≠ 0 := hzw_ne i
            have hz_div : ‖z / zw i - (1 : ℂ)‖ = ‖z - zw i‖ / ‖zw i‖ := by
              have : z / zw i - (1 : ℂ) = (z - zw i) / zw i := by
                calc
                  z / zw i - (1 : ℂ) = z / zw i - (zw i / zw i) := by simp [div_self hne]
                  _ = (z - zw i) / zw i := by simpa using (div_sub_div_same z (zw i) (zw i))
              simp [this]
            simpa [hz_div] using hmain
          have hlog := hC_near (z / zw i) hw_big (by simpa using hdist)
          have hpos : 0 < ‖weierstrass_E p (z / zw i)‖ := norm_pos_iff.2 (hfac_ne i)
          have hneg :
              -(C_near * ‖z / zw i‖ ^ p) ≤ Real.log ‖weierstrass_E p (z / zw i)‖ := by
            simpa using hlog
          have := (Real.exp_le_exp).2 hneg
          simpa [a, hsmall, Real.exp_log hpos] using this
        · 
          have hw_small : ‖z / zw i‖ ≤ (1 / 2 : ℝ) := by
            have hzi_pos : 0 < ‖zw i‖ := norm_pos_iff.2 (hzw_ne i)
            have hzi_large : 2 * ‖z‖ ≤ ‖zw i‖ := by
              have : 2 * R < ‖zw i‖ := lt_of_not_ge hsmall
              have : 2 * R ≤ ‖zw i‖ := le_of_lt this
              simpa [hz] using this
            have hmul : ‖z‖ ≤ (1 / 2 : ℝ) * ‖zw i‖ := by
              have := mul_le_mul_of_nonneg_left hzi_large (by positivity : 0 ≤ (1 / 2 : ℝ))
              simpa using (le_trans this (le_of_eq (by nlinarith)))
            have : ‖z‖ / ‖zw i‖ ≤ (1 / 2 : ℝ) := (div_le_iff₀ hzi_pos).2 hmul
            simpa [norm_div] using this
          have hCfar :
              Real.log ‖weierstrass_E p (z / zw i)‖ ≥ -C_far' * ‖z / zw i‖ ^ (p + 1) := by
            have hbase := hC_far (z / zw i) hw_small
            have hle : C_far ≤ C_far' := le_max_left _ _
            have hw_nonneg : 0 ≤ ‖z / zw i‖ ^ (p + 1) := by positivity
            have hmul :
                C_far * ‖z / zw i‖ ^ (p + 1) ≤ C_far' * ‖z / zw i‖ ^ (p + 1) :=
              mul_le_mul_of_nonneg_right hle hw_nonneg
            have hneg :
                -C_far' * ‖z / zw i‖ ^ (p + 1) ≤ -C_far * ‖z / zw i‖ ^ (p + 1) := by
              have : -(C_far' * ‖z / zw i‖ ^ (p + 1)) ≤ -(C_far * ‖z / zw i‖ ^ (p + 1)) :=
                neg_le_neg hmul
              simpa [neg_mul, mul_assoc] using this
            exact le_trans hneg hbase
          have hpos : 0 < ‖weierstrass_E p (z / zw i)‖ := norm_pos_iff.2 (hfac_ne i)
          have := (Real.exp_le_exp).2 hCfar
          simpa [a, hsmall, Real.exp_log hpos] using this

      have ha_nn : ∀ i, 0 ≤ a i := by
        intro i; dsimp only [a]; split_ifs with h
        · exact mul_nonneg hCn_nn (pow_nonneg (norm_nonneg _) _)
        · exact mul_nonneg hCf_nn (pow_nonneg (norm_nonneg _) _)
      have ha_sum : Summable a := by
        have hS_finite :
            ({i : ZWM | ‖zw i‖ ≤ 2 * R} : Set ZWM).Finite :=
          Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_pow
            (z := zw) (p := p) hzw_ne hsum_zwm (R := 2 * R) (by positivity)
        let S : Set ZWM := {i : ZWM | ‖zw i‖ ≤ 2 * R}
        have hS_part :
            Summable (fun i : ZWM => if i ∈ S then a i else 0) := by
          refine summable_of_hasFiniteSupport ?_
          have hsupp :
              Function.support (fun i : ZWM => if i ∈ S then a i else 0) ⊆ S := by
            intro i hi
            by_contra hnot
            have : (if i ∈ S then a i else 0) ≠ 0 := by
              simpa [Function.support] using hi
            simp [hnot] at this
          exact hS_finite.subset hsupp
        have hTail :
            Summable (fun i : ZWM => if i ∈ S then 0 else a i) := by
          have hdom :
              ∀ i : ZWM,
                (if i ∈ S then 0 else a i) ≤
                  (C_far' * ‖z‖ ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)) := by
            intro i
            by_cases hiS : i ∈ S
            · have : 0 ≤ (C_far' * ‖z‖ ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)) := by
                have : 0 ≤ C_far' * ‖z‖ ^ (p + 1) :=
                  mul_nonneg hCf_nn (pow_nonneg (norm_nonneg _) _)
                exact mul_nonneg this (by positivity)
              simpa [hiS] using this
            · have hlarge : ¬ ‖zw i‖ ≤ 2 * R := by
                have : ¬ i ∈ S := hiS
                simpa [S] using this
              have :
                  (if i ∈ S then 0 else a i) =
                    (C_far' * ‖z‖ ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)) := by
                have h1 : (if i ∈ S then 0 else a i) = C_far' * ‖z / zw i‖ ^ (p + 1) := by
                  simp [a, hiS, hlarge]
                have h2 :
                    C_far' * ‖z / zw i‖ ^ (p + 1) =
                      (C_far' * ‖z‖ ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)) := by
                  rw [norm_div, div_eq_mul_inv, mul_pow]
                  ring_nf
                simpa [h1] using h2
              simp [this]
          have hsum_dom :
              Summable (fun i : ZWM =>
                (C_far' * ‖z‖ ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1))) :=
            hsum_zwm.mul_left (C_far' * ‖z‖ ^ (p + 1))
          refine Summable.of_nonneg_of_le
              (f := fun i : ZWM =>
                (C_far' * ‖z‖ ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)))
              (g := fun i : ZWM => if i ∈ S then 0 else a i) ?_ ?_ hsum_dom
          · intro i
            by_cases hiS : i ∈ S <;> simp [hiS, ha_nn]
          · intro i
            exact hdom i
        have :
            Summable (fun i : ZWM =>
              (if i ∈ S then a i else 0) + (if i ∈ S then 0 else a i)) :=
          hS_part.add hTail
        have hsimp :
            (fun i : ZWM => (if i ∈ S then a i else 0) + (if i ∈ S then 0 else a i)) = a := by
          funext i
          by_cases hiS : i ∈ S <;> simp [hiS]
        simpa [hsimp] using this

      have hprod_lb : Real.exp (-∑' i, a i) ≤ ‖P z‖ := by

        have hpartial : ∀ s : Finset ZWM,
            Real.exp (-∑' i, a i) ≤ ‖∏ i ∈ s, weierstrass_E p (z / zw i)‖ := by
          intro s
          calc Real.exp (-∑' i, a i)
              ≤ Real.exp (-∑ i ∈ s, a i) :=
                Real.exp_le_exp.mpr (neg_le_neg (ha_sum.sum_le_tsum s (fun i _ => ha_nn i)))
            _ = ∏ i ∈ s, Real.exp (-(a i)) := by
                have : -∑ i ∈ s, a i = ∑ i ∈ s, -(a i) := by simp [Finset.sum_neg_distrib]
                rw [this]; exact Real.exp_sum s fun i => -(a i)
            _ ≤ ∏ i ∈ s, ‖weierstrass_E p (z / zw i)‖ :=
                Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => hfac_bound i)
            _ = ‖∏ i ∈ s, weierstrass_E p (z / zw i)‖ := (norm_prod s _).symm
        exact ge_of_tendsto ((continuous_norm.tendsto _).comp hmul.hasProd)
          (Filter.Eventually.of_forall hpartial)

      have hsum_tight : ∑' i, a i ≤ 1 * R ^ (lam + ε / 3) := by
        have hRc_ge2 : (2 : ℝ) ≤ R_c := le_max_left _ _
        have hRc_ge_inner :
            max Rdyad_ball (max Rdyad_tail Rabs) ≤ R_c := le_max_right _ _
        have hRc_ge_ball : Rdyad_ball ≤ R_c := le_trans (le_max_left _ _) hRc_ge_inner
        have hRc_ge_tail : Rdyad_tail ≤ R_c := by
          exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRc_ge_inner
        have hRc_ge_Rabs : Rabs ≤ R_c := by
          exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRc_ge_inner
        have hr_ge2 : (2 : ℝ) ≤ r := le_trans hRc_ge2 hr
        have hR_ge2 : (2 : ℝ) ≤ R := le_trans hr_ge2 hrR
        have hR_ge1 : (1 : ℝ) ≤ R := by linarith
        have hKnearBase_nonneg : 0 ≤ KnearBase := by
          have hs_nonneg : 0 ≤ s_exp := by
            dsimp [s_exp]
            linarith
          have hdiv_nonneg : 0 ≤ s_exp / (ε / 9) := div_nonneg hs_nonneg hε9.le
          have hinner_nonneg : 0 ≤ ((p : ℝ) + Real.log K0) + s_exp / (ε / 9) := by
            have hp_nonneg : 0 ≤ (p : ℝ) := by positivity
            have hlog_nonneg : 0 ≤ Real.log K0 := Real.log_nonneg (le_of_lt hK0_gt1)
            linarith
          exact mul_nonneg (by positivity) hinner_nonneg
        have hKnear_nonneg : 0 ≤ Knear := by
          dsimp [Knear]
          exact mul_nonneg (mul_nonneg hKnearBase_nonneg hCball_nonneg) (by positivity)
        have hKfar_nonneg : 0 ≤ Kfar := by
          dsimp [Kfar]
          exact mul_nonneg (mul_nonneg hCf_nn hCtail_nonneg) (inv_nonneg.2 hqtail_pos.le)
        obtain ⟨n, hr_lt, hn_le⟩ := exists_pow_two_lt_and_le_two_mul R hR_ge2
        have hball_lt : (2 : ℝ) ^ n_ball < (2 : ℝ) ^ n := by
          calc
            (2 : ℝ) ^ n_ball = Rdyad_ball := by rfl
            _ ≤ R := le_trans hRc_ge_ball (le_trans hr hrR)
            _ < (2 : ℝ) ^ n := hr_lt
        have htail_lt : (2 : ℝ) ^ n_tail < (2 : ℝ) ^ n := by
          calc
            (2 : ℝ) ^ n_tail = Rdyad_tail := by rfl
            _ ≤ R := le_trans hRc_ge_tail (le_trans hr hrR)
            _ < (2 : ℝ) ^ n := hr_lt
        have hmono_pow : StrictMono (fun x : ℝ => (2 : ℝ) ^ x) :=
          Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)
        have hn_ball_le : n_ball ≤ n := by
          have hlt : (n_ball : ℝ) < (n : ℝ) := by
            have : (2 : ℝ) ^ (n_ball : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
              simpa [Real.rpow_natCast] using hball_lt
            exact (StrictMono.lt_iff_lt hmono_pow).1 this
          exact Nat.le_of_lt (by exact_mod_cast hlt)
        have hn_tail_le : n_tail ≤ n := by
          have hlt : (n_tail : ℝ) < (n : ℝ) := by
            have : (2 : ℝ) ^ (n_tail : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
              simpa [Real.rpow_natCast] using htail_lt
            exact (StrictMono.lt_iff_lt hmono_pow).1 this
          exact Nat.le_of_lt (by exact_mod_cast hlt)
        have hn_tail_lt : n_tail < n := by
          have hlt : (n_tail : ℝ) < (n : ℝ) := by
            have : (2 : ℝ) ^ (n_tail : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
              simpa [Real.rpow_natCast] using htail_lt
            exact (StrictMono.lt_iff_lt hmono_pow).1 this
          exact by exact_mod_cast hlt
        have hn_pos : 0 < n := by
          by_contra hn0
          have hn_eq0 : n = 0 := Nat.eq_zero_of_not_pos hn0
          have : R < (1 : ℝ) := by simpa [hn_eq0] using hr_lt
          linarith [hR_ge2]
        have hn_ball_succ : n_ball ≤ n + 1 := le_trans hn_ball_le (Nat.le_succ _)
        have hR_ge_Rabs : Rabs ≤ R := le_trans hRc_ge_Rabs (le_trans hr hrR)
        have hRpow_eps9_ge : Ksum ≤ R ^ (ε / 9) := hRabs R hR_ge_Rabs
        let ballD : ℕ → Finset Z.Zero := fun m =>
          Hadamard.OrderOne.zerosBallFinset_of_entire
            (hf_entire := hf_entire) (Z := Z.toZeroSet)
            (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) m
        let nearBase : ZWM → ℝ := fun i =>
          if ‖zw i‖ ≤ (2 : ℝ) ^ (n + 1) then (1 : ℝ) / ‖zw i‖ ^ p else 0
        let farBase : ZWM → ℝ := fun i =>
          if (2 : ℝ) ^ n < ‖zw i‖ then (1 : ℝ) / ‖zw i‖ ^ (p + 1) else 0
        let nearBall : ZWM → ℝ := fun i => (C_near * R ^ p) * nearBase i
        let farTail : ZWM → ℝ := fun i => (C_far' * R ^ (p + 1)) * farBase i
        have hnearBase_summ : Summable nearBase := by
          refine summable_of_hasFiniteSupport ?_
          have hsupp :
              Function.support nearBase ⊆ {i : ZWM | ‖zw i‖ ≤ (2 : ℝ) ^ (n + 1)} := by
            intro i hi
            by_contra hnot
            have hnot' : ¬ ‖zw i‖ ≤ (2 : ℝ) ^ (n + 1) := by
              simpa using hnot
            have hi' : nearBase i ≠ 0 := Function.mem_support.1 hi
            have : nearBase i = 0 := by
              simp [nearBase, hnot']
            exact hi' this
          exact
            (Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_pow
              (z := zw) (p := p) hzw_ne hsum_zwm (R := (2 : ℝ) ^ (n + 1))
              (by positivity)).subset hsupp
        have hfarBase_summ : Summable farBase := by
          have hdom : ∀ i : ZWM, farBase i ≤ (1 : ℝ) / ‖zw i‖ ^ (p + 1) := by
            intro i
            by_cases hlt : (2 : ℝ) ^ n < ‖zw i‖ <;> simp [farBase, hlt]
          refine Summable.of_nonneg_of_le
              (f := fun i : ZWM => (1 : ℝ) / ‖zw i‖ ^ (p + 1))
              (g := farBase) ?_ ?_ hsum_zwm
          · intro i
            by_cases hlt : (2 : ℝ) ^ n < ‖zw i‖ <;> simp [farBase, hlt]
          · intro i
            exact hdom i
        have hnearBall_summ : Summable nearBall :=
          hnearBase_summ.mul_left (C_near * R ^ p)
        have hfarTail_summ : Summable farTail :=
          hfarBase_summ.mul_left (C_far' * R ^ (p + 1))
        have hnearBall_nn : ∀ i, 0 ≤ nearBall i := by
          intro i
          by_cases hi : ‖zw i‖ ≤ (2 : ℝ) ^ (n + 1)
          · have hcoeff_nonneg : 0 ≤ C_near * R ^ p := mul_nonneg hCn_nn (by positivity)
            have hbase_nonneg : 0 ≤ (1 : ℝ) / ‖zw i‖ ^ p := by positivity
            simpa [nearBall, nearBase, hi] using mul_nonneg hcoeff_nonneg hbase_nonneg
          · simp [nearBall, nearBase, hi]
        have hfarTail_nn : ∀ i, 0 ≤ farTail i := by
          intro i
          by_cases hi : (2 : ℝ) ^ n < ‖zw i‖
          · have hcoeff_nonneg : 0 ≤ C_far' * R ^ (p + 1) := mul_nonneg hCf_nn (by positivity)
            have hbase_nonneg : 0 ≤ (1 : ℝ) / ‖zw i‖ ^ (p + 1) := by positivity
            simpa [farTail, farBase, hi] using mul_nonneg hcoeff_nonneg hbase_nonneg
          · simp [farTail, farBase, hi]
        have h2R_lt_pow : 2 * R < (2 : ℝ) ^ (n + 1) := by
          have := mul_lt_mul_of_pos_left hr_lt (by positivity : (0 : ℝ) < 2)
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
        have hmajor : ∀ i : ZWM, a i ≤ nearBall i + farTail i := by
          intro i
          by_cases hsmall : ‖zw i‖ ≤ 2 * R
          · have hball_i : ‖zw i‖ ≤ (2 : ℝ) ^ (n + 1) := by
              linarith
            have hpow_eq :
                C_near * ‖z / zw i‖ ^ p =
                  (C_near * R ^ p) * ((1 : ℝ) / ‖zw i‖ ^ p) := by
              rw [norm_div, hz, div_eq_mul_inv, mul_pow]
              ring_nf
            have hnear_eq :
                nearBall i = (C_near * R ^ p) * ((1 : ℝ) / ‖zw i‖ ^ p) := by
              simp [nearBall, nearBase, hball_i]
            calc
              a i = C_near * ‖z / zw i‖ ^ p := by simp [a, hsmall]
              _ = (C_near * R ^ p) * ((1 : ℝ) / ‖zw i‖ ^ p) := hpow_eq
              _ ≤ nearBall i + farTail i := by
                  rw [hnear_eq]
                  linarith [hfarTail_nn i]
          · have htail_i : (2 : ℝ) ^ n < ‖zw i‖ := by
              have h2R_lt_norm : 2 * R < ‖zw i‖ := lt_of_not_ge hsmall
              exact lt_of_le_of_lt hn_le h2R_lt_norm
            have hpow_eq :
                C_far' * ‖z / zw i‖ ^ (p + 1) =
                  (C_far' * R ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)) := by
              rw [norm_div, hz, div_eq_mul_inv, mul_pow]
              ring_nf
            have hfar_eq :
                farTail i = (C_far' * R ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)) := by
              simp [farTail, farBase, htail_i]
            calc
              a i = C_far' * ‖z / zw i‖ ^ (p + 1) := by simp [a, hsmall]
              _ = (C_far' * R ^ (p + 1)) * ((1 : ℝ) / ‖zw i‖ ^ (p + 1)) := hpow_eq
              _ ≤ nearBall i + farTail i := by
                  rw [hfar_eq]
                  linarith [hnearBall_nn i]
        have hsum_major :
            ∑' i, a i ≤ (∑' i, nearBall i) + (∑' i, farTail i) := by
          have hmaj_summ : Summable (fun i : ZWM => nearBall i + farTail i) :=
            hnearBall_summ.add hfarTail_summ
          have hle := Summable.tsum_le_tsum hmajor ha_sum hmaj_summ
          simpa [Summable.tsum_add hnearBall_summ hfarTail_summ] using hle
        let gNear : Z.Zero → ℝ := fun ρ =>
          if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1) then (1 : ℝ) / ‖Z.z ρ‖ ^ p else 0
        have hgNear_nonneg : ∀ ρ : Z.Zero, 0 ≤ gNear ρ := by
          intro ρ
          by_cases hρ : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1) <;> simp [gNear, hρ]
        have hgNear_summ :
            Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) * gNear ρ) := by
          refine summable_of_hasFiniteSupport ?_
          have hsupp :
              Function.support (fun ρ : Z.Zero => (Z.mult ρ : ℝ) * gNear ρ) ⊆
                {ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1)} := by
            intro ρ hρ
            have hne : (Z.mult ρ : ℝ) * gNear ρ ≠ 0 := Function.mem_support.1 hρ
            have hle : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1) := by
              by_contra hle
              apply hne
              simp [gNear, hle]
            exact hle
          exact
            (Hadamard.OrderOne.zerosBallFinite_of_entire
              (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
              (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (n + 1)).subset hsupp
        have hnearBase_sigma :
            (∑' i : ZWM, nearBase i) =
              ∑' ρ : Z.Zero, (Z.mult ρ : ℝ) * gNear ρ := by
          exact
            (tsum_zeroWithMultiplicity_eq_weighted_tsum_of_nonneg Z gNear hgNear_nonneg hgNear_summ)
        have hnearDistinct :
            (∑' ρ : Z.Zero, (Z.mult ρ : ℝ) * gNear ρ) =
              ∑ ρ ∈ ballD (n + 1), (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ p := by
          have hzero :
              ∀ ρ : Z.Zero, ρ ∉ ballD (n + 1) → (Z.mult ρ : ℝ) * gNear ρ = 0 := by
            intro ρ hρ
            have hle : ¬ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1) := by
              intro hle
              exact hρ <|
                (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
                  (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
                  (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (n + 1) ρ).2 hle
            simp [gNear, hle]
          have hraw :=
            tsum_eq_sum (L := SummationFilter.unconditional Z.Zero) (s := ballD (n + 1)) hzero
          have hsum_if :
              (∑ ρ ∈ ballD (n + 1), (Z.mult ρ : ℝ) * gNear ρ) =
                ∑ ρ ∈ ballD (n + 1), (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ p := by
            refine Finset.sum_congr rfl ?_
            intro ρ hρ
            have hle : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1) :=
              (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
                (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
                (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (n + 1) ρ).1 hρ
            simp [gNear, hle, div_eq_mul_inv]
          simpa [hsum_if] using hraw
        have hnearBase_bound :
            (∑' i : ZWM, nearBase i) ≤ C_ball * ((2 : ℝ) ^ (n + 1)) ^ αnear := by
          rw [hnearBase_sigma, hnearDistinct]
          have hball := hball_weighted (n + 1) hn_ball_succ
          simpa [αnear] using hball
        have hK0_log_nonneg : 0 ≤ Real.log K0 := by
          exact Real.log_nonneg (by linarith [hK0_gt1])
        have hδratio_le_one : δ₀ / (4 * r) ≤ 1 := by
          have : δ₀ ≤ 4 * r := by linarith [hδ₀_le_r]
          have h' : δ₀ ≤ 1 * (4 * r) := by simpa using this
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * r)).2 h'
        have hδratio_lower :
            1 / (K0 * r ^ s_exp) ≤ δ₀ / (4 * r) := by
          have h3r_bound :
              C_n * (3 * r) ^ (lam + ε / 9) + 2 ≤
                (C_n * 3 ^ s_exp + 2) * r ^ s_exp := by
            have hr_ge1 : (1 : ℝ) ≤ r := le_trans (by norm_num : (1 : ℝ) ≤ 2) hr_ge2
            have hs_nonneg : 0 ≤ s_exp := by
              dsimp [s_exp]
              linarith
            have hmul_rpow :
                (3 * r) ^ (lam + ε / 9) = 3 ^ s_exp * r ^ s_exp := by
              dsimp [s_exp]
              simpa using
                (Real.mul_rpow (x := (3 : ℝ)) (y := r) (z := lam + ε / 9)
                  (by positivity : (0 : ℝ) ≤ 3) (le_of_lt hr_pos))
            have hrpow_ge1 : (1 : ℝ) ≤ r ^ s_exp := Real.one_le_rpow hr_ge1 hs_nonneg
            have h2le :
                (2 : ℝ) ≤ 2 * r ^ s_exp := by
              nlinarith
            calc
              C_n * (3 * r) ^ (lam + ε / 9) + 2
                  = C_n * (3 ^ s_exp * r ^ s_exp) + 2 := by
                      rw [hmul_rpow]
              _ = C_n * 3 ^ s_exp * r ^ s_exp + 2 := by
                      ring
              _ ≤ C_n * 3 ^ s_exp * r ^ s_exp + 2 * r ^ s_exp := by
                      gcongr
              _ = (C_n * 3 ^ s_exp + 2) * r ^ s_exp := by ring
          have hbase :
              (1 : ℝ) / (8 * (C_n * (3 * r) ^ (lam + ε / 9) + 2)) ≤ δ₀ / (4 * r) := by
            have h := hδ₀_lb
            have hr_pos' : 0 < r := hr_pos
            have hden_pos : 0 < 8 * (C_n * (3 * r) ^ (lam + ε / 9) + 2) := by
              have : 0 < C_n * (3 * r) ^ (lam + ε / 9) + 2 := by positivity
              positivity
            have hden_eq :
                r / (2 * (C_n * (3 * r) ^ (lam + ε / 9) + 2)) / (4 * r) =
                  (1 : ℝ) / (8 * (C_n * (3 * r) ^ (lam + ε / 9) + 2)) := by
              field_simp [hr_pos.ne']
              ring
            have hdiv :
                r / (2 * (C_n * (3 * r) ^ (lam + ε / 9) + 2)) / (4 * r) ≤
                  δ₀ / (4 * r) :=
              div_le_div_of_nonneg_right h (show 0 ≤ 4 * r by positivity)
            rw [hden_eq] at hdiv
            exact hdiv
          have hK0_mul :
              K0 * r ^ s_exp = 8 * ((C_n * 3 ^ s_exp + 2) * r ^ s_exp) := by
            ring
          have hden_le :
              8 * (C_n * (3 * r) ^ (lam + ε / 9) + 2) ≤ K0 * r ^ s_exp := by
            rw [hK0_mul]
            gcongr
          have hK0r_pos : 0 < K0 * r ^ s_exp := by positivity
          have hden_small_pos : 0 < 8 * (C_n * (3 * r) ^ (lam + ε / 9) + 2) := by
            have : 0 < C_n * (3 * r) ^ (lam + ε / 9) + 2 := by positivity
            positivity
          calc
            1 / (K0 * r ^ s_exp) ≤ 1 / (8 * (C_n * (3 * r) ^ (lam + ε / 9) + 2)) := by
                exact one_div_le_one_div_of_le hden_small_pos hden_le
            _ ≤ δ₀ / (4 * r) := hbase
        have hCnear_bound :
            C_near ≤ KnearBase * R ^ (ε / 9) := by
          have hδratio_pos : 0 < δ₀ / (4 * r) := hδ₁_pos
          have hlog_nonpos : Real.log (δ₀ / (4 * r)) ≤ 0 :=
            Real.log_nonpos hδratio_pos.le hδratio_le_one
          have hK0r_pos : 0 < K0 * r ^ s_exp := by positivity [hK0_pos]
          have hlog_lower :
              Real.log (1 / (K0 * r ^ s_exp)) ≤ Real.log (δ₀ / (4 * r)) := by
            exact Real.log_le_log (by positivity) hδratio_lower
          have habs_log_le :
              |Real.log (δ₀ / (4 * r))| ≤ Real.log K0 + s_exp * Real.log r := by
            have hlog_inv :
                -Real.log (1 / (K0 * r ^ s_exp)) = Real.log (K0 * r ^ s_exp) := by
              rw [show (1 / (K0 * r ^ s_exp)) = (K0 * r ^ s_exp)⁻¹ by field_simp]
              rw [Real.log_inv, neg_neg]
            have hlog_mul :
                Real.log (K0 * r ^ s_exp) = Real.log K0 + s_exp * Real.log r := by
              rw [Real.log_mul hK0_pos.ne' (by positivity), Real.log_rpow hr_pos]
            calc
              |Real.log (δ₀ / (4 * r))| = -Real.log (δ₀ / (4 * r)) := by
                  rw [abs_of_nonpos hlog_nonpos]
              _ ≤ -Real.log (1 / (K0 * r ^ s_exp)) := by linarith
              _ = Real.log (K0 * r ^ s_exp) := hlog_inv
              _ = Real.log K0 + s_exp * Real.log r := hlog_mul
          have hlogr_le : Real.log r ≤ r ^ (ε / 9) / (ε / 9) :=
            Real.log_le_rpow_div hr_pos.le hε9
          have hrpow_le_Rpow : r ^ (ε / 9) ≤ R ^ (ε / 9) := by
            exact Real.rpow_le_rpow (le_of_lt hr_pos) hrR (le_of_lt hε9)
          have hRpow_ge1 : (1 : ℝ) ≤ R ^ (ε / 9) :=
            Real.one_le_rpow (by linarith : (1 : ℝ) ≤ R) (le_of_lt hε9)
          have hconst_le :
              (p : ℝ) + Real.log K0 ≤ ((p : ℝ) + Real.log K0) * R ^ (ε / 9) := by
            exact le_mul_of_one_le_right (by positivity) hRpow_ge1
          have hslog_le :
              s_exp * Real.log r ≤ (s_exp / (ε / 9)) * R ^ (ε / 9) := by
            have hs_nonneg : 0 ≤ s_exp := by
              dsimp [s_exp]
              linarith
            have h1 : s_exp * Real.log r ≤ s_exp * (r ^ (ε / 9) / (ε / 9)) :=
              mul_le_mul_of_nonneg_left hlogr_le hs_nonneg
            have h2 : s_exp * (r ^ (ε / 9) / (ε / 9)) ≤ (s_exp / (ε / 9)) * R ^ (ε / 9) := by
              have hfrac_nonneg : 0 ≤ s_exp / (ε / 9) := by positivity
              simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
                mul_le_mul_of_nonneg_left hrpow_le_Rpow hfrac_nonneg
            exact le_trans h1 h2
          calc
            C_near = (2 : ℝ) ^ p * ((p : ℝ) + |Real.log (δ₀ / (4 * r))|) := by
                simp [C_near]
            _ ≤ (2 : ℝ) ^ p * (((p : ℝ) + Real.log K0) * R ^ (ε / 9) +
                  (s_exp / (ε / 9)) * R ^ (ε / 9)) := by
                have hinner_le :
                    (p : ℝ) + |Real.log (δ₀ / (4 * r))| ≤
                      ((p : ℝ) + Real.log K0) * R ^ (ε / 9) +
                        (s_exp / (ε / 9)) * R ^ (ε / 9) := by
                  linarith [habs_log_le, hconst_le, hslog_le]
                exact mul_le_mul_of_nonneg_left hinner_le (by positivity)
            _ = KnearBase * R ^ (ε / 9) := by
                simp [KnearBase]
                ring
        have hpow_n1_le :
            ((2 : ℝ) ^ (n + 1)) ^ αnear ≤ (4 : ℝ) ^ αnear * R ^ αnear := by
          have hbase : (2 : ℝ) ^ (n + 1) ≤ 4 * R := by
            have : 2 * (2 : ℝ) ^ n ≤ 4 * R := by nlinarith [hn_le]
            simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
          have hR4_nonneg : 0 ≤ 4 * R := by positivity
          have :=
            Real.rpow_le_rpow
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)) hbase hαnear_nonneg
          simpa using
            (show ((2 : ℝ) ^ (n + 1)) ^ αnear ≤ (4 * R) ^ αnear from this).trans_eq (by
              rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4) hR_pos.le])
        have hnearBound :
            (∑' i : ZWM, nearBall i) ≤ Knear * R ^ (lam + 2 * ε / 9) := by
          have hconst_nonneg : 0 ≤ C_near * R ^ p := mul_nonneg hCn_nn (by positivity)
          calc
            (∑' i : ZWM, nearBall i)
                = (C_near * R ^ p) * (∑' i : ZWM, nearBase i) := by
                    simp [nearBall, tsum_mul_left, mul_assoc]
            _ ≤ (C_near * R ^ p) * (C_ball * ((2 : ℝ) ^ (n + 1)) ^ αnear) := by
                    exact mul_le_mul_of_nonneg_left hnearBase_bound hconst_nonneg
            _ ≤ (C_near * R ^ p) * (C_ball * ((4 : ℝ) ^ αnear * R ^ αnear)) := by
                    gcongr
            _ ≤
                (KnearBase * R ^ (ε / 9) * R ^ p) *
                  (C_ball * ((4 : ℝ) ^ αnear * R ^ αnear)) := by
                    gcongr
            _ = Knear * (R ^ (ε / 9) * (R ^ p * R ^ αnear)) := by
                    dsimp [Knear]
                    ring_nf
            _ = Knear * (R ^ (lam + δcount + ε / 9)) := by
                    have hnat : R ^ p = R ^ ((p : ℕ) : ℝ) := by
                      rw [Real.rpow_natCast]
                    rw [hnat]
                    rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
                    dsimp [αnear]
                    congr 2
                    ring
            _ ≤ Knear * R ^ (lam + 2 * ε / 9) := by
                    have hexp_le : lam + δcount + ε / 9 ≤ lam + 2 * ε / 9 := by
                      linarith [hδcount_le_eps9]
                    have hpow_le :
                        R ^ (lam + δcount + ε / 9) ≤ R ^ (lam + 2 * ε / 9) :=
                      Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le
                    exact mul_le_mul_of_nonneg_left hpow_le hKnear_nonneg
        let gFar : Z.Zero → ℝ := fun ρ =>
          if (2 : ℝ) ^ n < ‖Z.z ρ‖ then (1 : ℝ) / ‖Z.z ρ‖ ^ (p + 1) else 0
        have hgFar_nonneg : ∀ ρ : Z.Zero, 0 ≤ gFar ρ := by
          intro ρ
          dsimp [gFar]
          split_ifs <;> positivity
        have hgFar_summ :
            Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) * gFar ρ) := by
          refine Summable.of_nonneg_of_le
              (f := fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1))
              (g := fun ρ : Z.Zero => (Z.mult ρ : ℝ) * gFar ρ) ?_ ?_
              (by
                simpa [hp] using
                  (summable_mult_div_norm_pow_of_order_le hf_entire hf_finite hlam hf_order_le Z
                    h_zeros_only h_inj h_z_ne_zero h_mult))
          · intro ρ
            by_cases hρ : (2 : ℝ) ^ n < ‖Z.z ρ‖
            · have hm_nonneg : 0 ≤ (Z.mult ρ : ℝ) := by positivity
              have hg_nonneg : 0 ≤ gFar ρ := by simp [gFar, hρ]
              exact mul_nonneg hm_nonneg hg_nonneg
            · simp [gFar, hρ]
          · intro ρ
            by_cases hρ : (2 : ℝ) ^ n < ‖Z.z ρ‖
            · simp [gFar, hρ, div_eq_mul_inv]
            · have hnonneg : 0 ≤ (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1) := by positivity
              simpa [gFar, hρ] using hnonneg
        have hfarBase_sigma :
            (∑' i : ZWM, farBase i) =
              ∑' ρ : Z.Zero, (Z.mult ρ : ℝ) * gFar ρ := by
          exact
            (tsum_zeroWithMultiplicity_eq_weighted_tsum_of_nonneg Z gFar hgFar_nonneg hgFar_summ)
        have hfarBase_bound :
            (∑' i : ZWM, farBase i) ≤
              (C_tail * qtail⁻¹) * ((2 : ℝ) ^ n) ^ (lam + δcount - ((p : ℝ) + 1)) := by
          rw [hfarBase_sigma]
          let efar : ℝ := lam + δcount - ((p : ℝ) + 1)
          have hn_sub : (n - 1) + 1 = n :=
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn_pos.ne')
          have hsub :
              (∑' ρ : Z.Zero, (Z.mult ρ : ℝ) * gFar ρ) =
                ∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ ((n - 1) + 1) < ‖Z.z ρ‖} : Set Z.Zero),
                  (Z.mult ρ.val : ℝ) / ‖Z.z ρ.val‖ ^ (p + 1) := by
            simpa [gFar, Set.indicator, Set.mem_ofPred_eq, hn_sub, div_eq_mul_inv] using
              (tsum_subtype
                (s := ({ρ : Z.Zero | (2 : ℝ) ^ ((n - 1) + 1) < ‖Z.z ρ‖} : Set Z.Zero))
                (f := fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1))).symm
          rw [hsub]
          have htail_prev :
              (∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ ((n - 1) + 1) < ‖Z.z ρ‖} : Set Z.Zero),
                  (Z.mult ρ.val : ℝ) / ‖Z.z ρ.val‖ ^ (p + 1)) ≤
                C_tail * ((2 : ℝ) ^ (n - 1)) ^ efar := by
            simpa [Set.mem_ofPred_eq, efar] using
              htail_weighted (n - 1) (Nat.le_pred_of_lt hn_tail_lt)
          have hshift_eq :
              ((2 : ℝ) ^ (n - 1)) ^ efar =
                qtail⁻¹ * ((2 : ℝ) ^ n) ^ efar := by
            have hsplit :
                ((2 : ℝ) ^ n) ^ efar = qtail * (((2 : ℝ) ^ (n - 1)) ^ efar) := by
              calc
                ((2 : ℝ) ^ n) ^ efar = ((2 : ℝ) ^ ((n - 1) + 1)) ^ efar := by
                    rw [hn_sub]
                _ = (2 * (2 : ℝ) ^ (n - 1)) ^ efar := by
                    simp [pow_succ, mul_comm]
                _ = (2 : ℝ) ^ efar * (((2 : ℝ) ^ (n - 1)) ^ efar) := by
                    rw [Real.mul_rpow
                      (x := (2 : ℝ))
                      (y := (2 : ℝ) ^ (n - 1))
                      (z := efar)
                      (by positivity : (0 : ℝ) ≤ 2)
                      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1))]
                _ = qtail * (((2 : ℝ) ^ (n - 1)) ^ efar) := by
                    simp [qtail, efar]
            have hsplit' := congrArg (fun t : ℝ => qtail⁻¹ * t) hsplit
            simpa [mul_assoc, hqtail_pos.ne', qtail] using hsplit'.symm
          calc
            (∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ ((n - 1) + 1) < ‖Z.z ρ‖} : Set Z.Zero),
                (Z.mult ρ.val : ℝ) / ‖Z.z ρ.val‖ ^ (p + 1))
                ≤ C_tail * ((2 : ℝ) ^ (n - 1)) ^ efar := htail_prev
            _ = (C_tail * qtail⁻¹) * ((2 : ℝ) ^ n) ^ efar := by
                rw [hshift_eq]
                ring
        have hfarBound :
            (∑' i : ZWM, farTail i) ≤ Kfar * R ^ (lam + 2 * ε / 9) := by
          calc
            (∑' i : ZWM, farTail i)
                = (C_far' * R ^ (p + 1)) * (∑' i : ZWM, farBase i) := by
                    simp [farTail, tsum_mul_left, mul_assoc]
            _ ≤
                (C_far' * R ^ (p + 1)) *
                  ((C_tail * qtail⁻¹) *
                    ((2 : ℝ) ^ n) ^ (lam + δcount - ((p : ℝ) + 1))) := by
                    have hconst_nonneg : 0 ≤ C_far' * R ^ (p + 1) := by positivity
                    exact mul_le_mul_of_nonneg_left hfarBase_bound hconst_nonneg
            _ ≤ (C_far' * R ^ (p + 1)) *
                  ((C_tail * qtail⁻¹) * R ^ (lam + δcount - ((p : ℝ) + 1))) := by
                    have hnegexp : lam + δcount - ((p : ℝ) + 1) < 0 := by
                      linarith [hlamδ_lt_p1]
                    have hpow_le :
                        ((2 : ℝ) ^ n) ^ (lam + δcount - ((p : ℝ) + 1))
                          ≤ R ^ (lam + δcount - ((p : ℝ) + 1)) := by
                      exact Real.rpow_le_rpow_of_nonpos hR_pos hr_lt.le hnegexp.le
                    gcongr
            _ = Kfar * R ^ (lam + δcount) := by
                    have hnat : R ^ (p + 1) = R ^ (((p + 1 : ℕ)) : ℝ) := by
                      simpa using (Real.rpow_natCast R (p + 1)).symm
                    calc
                      (C_far' * R ^ (p + 1)) *
                          ((C_tail * qtail⁻¹) * R ^ (lam + δcount - ((p : ℝ) + 1)))
                          = Kfar * (R ^ (p + 1) * R ^ (lam + δcount - ((p : ℝ) + 1))) := by
                              simp [Kfar, mul_assoc, mul_left_comm, mul_comm]
                      _ =
                          Kfar *
                            (R ^ (((p + 1 : ℕ) : ℝ)) *
                              R ^ (lam + δcount - ((p : ℝ) + 1))) := by
                              rw [hnat]
                      _ = Kfar * R ^ (lam + δcount) := by
                              rw [← Real.rpow_add hR_pos]
                              congr 2
                              norm_num
            _ ≤ Kfar * R ^ (lam + 2 * ε / 9) := by
                    have hexp_le : lam + δcount ≤ lam + 2 * ε / 9 := by
                      linarith
                    have hpow_le :
                        R ^ (lam + δcount) ≤ R ^ (lam + 2 * ε / 9) :=
                      Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le
                    exact mul_le_mul_of_nonneg_left hpow_le hKfar_nonneg
        calc
          ∑' i, a i ≤ (∑' i, nearBall i) + (∑' i, farTail i) := hsum_major
          _ ≤ Knear * R ^ (lam + 2 * ε / 9) + Kfar * R ^ (lam + 2 * ε / 9) := by
                gcongr
          _ = Ksum * R ^ (lam + 2 * ε / 9) := by
                simp [Ksum]
                ring
          _ ≤ R ^ (ε / 9) * R ^ (lam + 2 * ε / 9) := by
                have hpow_nonneg : 0 ≤ R ^ (lam + 2 * ε / 9) := by positivity
                exact mul_le_mul_of_nonneg_right hRpow_eps9_ge hpow_nonneg
          _ = 1 * R ^ (lam + ε / 3) := by
                rw [← Real.rpow_add hR_pos]
                ring_nf

      calc Real.exp (-(1 * R ^ (lam + ε / 3)))
          ≤ Real.exp (-∑' i, a i) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ ‖P z‖ := hprod_lb
    obtain ⟨C₀, hC₀_pos, R_c, hcircle⟩ := hcircle_bound

    refine ⟨C₀, hC₀_pos, max (max R_n R_g) R_c, fun r hr => ?_⟩
    have hrn : R_n ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
    have hrg : R_g ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
    have hrc : R_c ≤ r := le_trans (le_max_right _ _) hr
    obtain ⟨R, δ₀, hrR, hR2r, hδ₀_pos, hδ₀_le_r, hsep, hδ₀_lb⟩ := hgood_radius r hrg
    exact ⟨R, hrR, hR2r, hcircle r hrc R δ₀ hrR hR2r hδ₀_pos hδ₀_le_r hδ₀_lb hsep⟩
  obtain ⟨C₀, hC₀_pos, R₂, hP_lb⟩ := hP_lower

  have hR₃_exists : ∃ R₃ : ℝ, ∀ r : ℝ, R₃ ≤ r →
      (1 + C₀) * (2 * r) ^ (lam + ε / 3) ≤ r ^ (lam + ε) := by

    have h2ε3 : (0 : ℝ) < 2 * ε / 3 := by linarith
    
    have := Filter.Tendsto.eventually_ge_atTop
      (tendsto_rpow_atTop h2ε3) ((1 + C₀) * 2 ^ (lam + ε / 3))
    obtain ⟨R₃, hR₃⟩ := Filter.eventually_atTop.mp this
    refine ⟨max R₃ 1, fun r hr => ?_⟩
    have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
    have hr_pos : 0 < r := by linarith
    have hrR₃ : R₃ ≤ r := le_trans (le_max_left _ _) hr
    
    have h2r_rpow : (2 * r) ^ (lam + ε / 3) = 2 ^ (lam + ε / 3) * r ^ (lam + ε / 3) := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ r)]
    
    have hr_split : r ^ (lam + ε) = r ^ (lam + ε / 3) * r ^ (2 * ε / 3) := by
      rw [← Real.rpow_add hr_pos]; ring_nf
    rw [h2r_rpow, hr_split]
    have hr_rpow_pos : 0 < r ^ (lam + ε / 3) :=
      Real.rpow_pos_of_pos hr_pos _

    calc (1 + C₀) * (2 ^ (lam + ε / 3) * r ^ (lam + ε / 3))
        = (1 + C₀) * 2 ^ (lam + ε / 3) * r ^ (lam + ε / 3) := by ring
      _ ≤ r ^ (2 * ε / 3) * r ^ (lam + ε / 3) := by
          apply mul_le_mul_of_nonneg_right (hR₃ r hrR₃) (le_of_lt hr_rpow_pos)
      _ = r ^ (lam + ε / 3) * r ^ (2 * ε / 3) := by ring
  obtain ⟨R₃, hR₃⟩ := hR₃_exists
  
  rw [Filter.eventually_atTop]
  refine ⟨max (max R₁ R₂) (max R₃ 1), fun r hr => ?_⟩
  have hr1 : R₁ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
  have hr2 : R₂ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hr3 : R₃ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
  
  obtain ⟨R, hrR, hR2r, hP_bound⟩ := hP_lb r hr2
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hrR
  
  have hQrR : maxModulus Q r ≤ maxModulus Q R :=
    maxModulus_mono_of_differentiable Q hQ_entire hR_pos (le_of_lt hr_pos) hrR
  
  have hQR : maxModulus Q R ≤ Real.exp (r ^ (lam + ε)) := by
    apply maxModulus_le_of_forall_norm_le Q hQ_entire.continuous (le_of_lt hR_pos)
    intro z hz
    
    have hPz_lb := hP_bound z hz
    have hP_ne : P z ≠ 0 := by
      intro h; rw [h, norm_zero] at hPz_lb
      linarith [Real.exp_pos (-(C₀ * R ^ (lam + ε / 3)))]
    
    have hQ_eq : Q z = f z / P z := by
      have hfz := hfact z
      rw [hfz, mul_div_cancel_left₀ _ hP_ne]
    rw [hQ_eq, norm_div]
    
    have hfz : ‖f z‖ ≤ Real.exp (R ^ (lam + ε / 3)) :=
      le_trans (norm_le_maxModulus_on_circle f hf_entire.continuous hz)
        (hR₁ R (le_trans hr1 hrR))

    calc ‖f z‖ / ‖P z‖
        ≤ Real.exp (R ^ (lam + ε / 3)) /
          Real.exp (-(C₀ * R ^ (lam + ε / 3))) := by
          exact div_le_div₀ (Real.exp_nonneg _) hfz (Real.exp_pos _) hPz_lb
      _ = Real.exp ((1 + C₀) * R ^ (lam + ε / 3)) := by
          rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp ((1 + C₀) * (2 * r) ^ (lam + ε / 3)) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 1 + C₀)
          exact Real.rpow_le_rpow (by linarith : 0 ≤ R) hR2r (by linarith : 0 ≤ lam + ε / 3)
      _ ≤ Real.exp (r ^ (lam + ε)) := by
          exact Real.exp_le_exp.mpr (hR₃ r hr3)
  linarith [hQrR, hQR]

theorem hadamard_factorization_general
    (f : ℂ → ℂ)
    (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ) :
    ∃ (g : Polynomial ℂ),
      g.natDegree ≤ Nat.floor lam ∧
      ∀ z : ℂ,
        f z = Complex.exp (g.eval z) *
              canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z := by
  classical
  
  have hsum :
      Summable (fun ρ : Z.Zero =>
        (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (Nat.floor lam + 1)) :=
    summable_mult_div_norm_pow_of_order_le hf_entire hf_finite hlam hf_order_le Z
      h_zeros_only h_inj h_z_ne_zero h_mult
  
  obtain ⟨Q, hQ_entire, hQ_ne, hfact⟩ :=
    exists_quotient_entire hf_entire Z (p := Nat.floor lam) hsum h_zeros_only
      h_inj h_z_ne_zero h_mult
  
  obtain ⟨hQ_finite, hQ_order_le⟩ :=
    order_Q_le_lam_of_factorization hf_entire hf_finite hlam hf_order_le
      hQ_entire hQ_ne (Z := Z) (p := Nat.floor lam) rfl h_z_ne_zero h_inj hsum h_mult hfact

  obtain ⟨poly, hpoly_eq, hpoly_deg_le⟩ :=
    entire_no_zeros_is_exp_polynomial Q (order Q) hQ_finite rfl hQ_ne
  
  have hpoly_deg : poly.natDegree ≤ Nat.floor lam := by
    have h1 : (poly.natDegree : ℝ) ≤ order Q := hpoly_deg_le
    have h2 : order Q ≤ lam := hQ_order_le
    have h3 : (poly.natDegree : ℝ) ≤ lam := le_trans h1 h2
    exact Nat.le_floor h3
  refine ⟨poly, hpoly_deg, ?_⟩
  intro z
  
  have hexp : Complex.exp (poly.eval z) = Q z := (hpoly_eq z).symm
  calc f z
      = canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z * Q z :=
        hfact z
    _ = canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z *
          Complex.exp (poly.eval z) := by
        rw [hexp]
    _ = Complex.exp (poly.eval z) *
          canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z := by
        ring

end General
end Hadamard
