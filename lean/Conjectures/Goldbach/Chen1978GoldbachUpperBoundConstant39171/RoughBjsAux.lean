import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRoughAux

/-!
# BJS Linear-Sieve Upper Bounds for `roughCount`

Defines `roughCount` and proves the general BJS linear-sieve upper bound `roughCount_bjs_upper`
and the trivial `2 + ε` bound `roughCount_le_two`.
-/

namespace Chen1978

open Filter MeasureTheory Topology Finset
open scoped BigOperators Classical

/-! ### 2. Zero-ODE Rough-Number Upper Bounds (`roughCount`) -/

/-- Count of `y`-rough positive integers up to `x`: `Φ(x, y)`. -/
noncomputable def roughCount (x y : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → y ≤ (p : ℝ))).card : ℝ)

lemma roughCount_nonneg (x y : ℝ) : 0 ≤ roughCount x y := by
  unfold roughCount; positivity

private lemma card_Icc_filter_dvd_1978 {n d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have hbij : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = (Finset.Icc 1 (n / d)).card := by
    refine (Finset.card_bij (fun m _ => d * m) ?_ ?_ ?_).symm
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · exact (Nat.mul_le_mul_left d hmd).trans (Nat.mul_div_le n d)
    · intro m₁ _ m₂ _ h; exact mul_left_cancel₀ (by omega : d ≠ 0) h
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, m, rfl⟩
      rcases Finset.mem_Icc.mp hkI with ⟨h1, hle⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        subst hm0; simp at h1
      have hmd : m ≤ n / d :=
        (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by simpa [mul_comm] using hle)
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmd⟩, rfl⟩
  rw [hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel (n / d) 1

private lemma allLevelsMertensCond_inv_prime {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℝ, Real.exp 10.1 ≤ u₀ ∧ ∀ y : ℝ,
      BuchstabSwitching.AllLevelsMertensCond (fun p : ℕ => (1 : ℝ) / (p : ℝ))
        ((Finset.Ico (Nat.ceil u₀) (Nat.ceil y)).filter Nat.Prime) (1 + ε) := by
  set δ : ℝ := Real.log (1 + ε)
  have hδ : 0 < δ := Real.log_pos (by linarith)
  set C' : ℝ := ChenMertens.mertensC + 1
  have hC' : 0 < C' := by linarith [ChenMertens.mertensC_pos]
  set u₀ : ℝ := max (Real.exp 10.1) (max (4.0004 / δ) (Real.exp (4 * C' / δ)))
  have hu_exp : Real.exp 10.1 ≤ u₀ := le_max_left _ _
  have hu_div : 4.0004 / δ ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hu_log_exp : Real.exp (4 * C' / δ) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hu_pos : 0 < u₀ := lt_of_lt_of_le (Real.exp_pos 10.1) hu_exp
  have hu_gt3 : 3 < u₀ := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
    have h3 : Real.exp 2 ≤ Real.exp 10.1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hlog_u₀_ge : 4 * C' / δ ≤ Real.log u₀ := by
    calc 4 * C' / δ = Real.log (Real.exp (4 * C' / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log u₀ := Real.log_le_log (Real.exp_pos _) hu_log_exp
  have hlog_u₀_pos : 0 < Real.log u₀ := Real.log_pos (by linarith)
  set E_bd : ℝ := C' / Real.log u₀
  have h2u_le : 2.0002 / u₀ ≤ δ / 2 := by
    rw [div_le_iff₀ hu_pos]
    have h1 : (4.0004 / δ) * (δ / 2) = 2.0002 := by field_simp [hδ.ne']; ring
    nlinarith
  have hE_le : E_bd ≤ δ / 4 := by
    dsimp only [E_bd]
    rw [div_le_iff₀ hlog_u₀_pos]
    have h1 : (4 * C' / δ) * (δ / 4) = C' := by field_simp [hδ.ne']
    nlinarith
  have hK_le : Real.exp (2.0002 / u₀ + E_bd + E_bd) ≤ 1 + ε := by
    calc Real.exp (2.0002 / u₀ + E_bd + E_bd)
        ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      _ = 1 + ε := Real.exp_log (by linarith)
  refine ⟨u₀, hu_exp, fun y => ?_⟩
  set P' : Finset ℕ := (Finset.Ico (Nat.ceil u₀) (Nat.ceil y)).filter Nat.Prime
  have hP'_ge : ∀ p ∈ P', u₀ ≤ (p : ℝ) := fun p hp =>
    Nat.ceil_le.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have hfrom : BuchstabSwitching.AllLevelsMertensCondFrom (fun p : ℕ => (1 : ℝ) / (p : ℝ)) P' u₀ (1 + ε) := by
    refine BuchstabSwitching.allLevelsMertensCondFrom_of_prod_bound (u₀ := u₀) (by linarith) (by linarith)
      (fun p hp => by
        have hp3 : (3 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt3 (hP'_ge p hp)
        exact ⟨by positivity, by rw [one_div_lt (by linarith) zero_lt_one]; linarith⟩)
      hP'_ge fun w z₁ hw hwz => ?_
    have huw : u₀ ≤ w := (le_max_left _ _).trans hw
    have hsub : P'.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) ⊆
        (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter (fun p => p.Prime ∧ ¬ p ∣ 1) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP', hpw, hpz⟩
      have hpp := (Finset.mem_filter.mp hpP').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hpw, Nat.lt_ceil.mpr hpz⟩,
        hpp, hpp.not_dvd_one⟩
    have hstep1 : ∏ p ∈ P'.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / (p : ℝ))⁻¹ ≤
        ∏ p ∈ P'.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : (3 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt3 (hP'_ge p (Finset.filter_subset _ _ hp))
        have : 1 / (p : ℝ) < 1 := by rw [one_div_lt (by linarith) zero_lt_one]; linarith
        exact (inv_pos.mpr (by linarith)).le
      · have hp3 : (3 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt3 (hP'_ge p (Finset.filter_subset _ _ hp))
        have h1 : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have h2 : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt (by linarith) zero_lt_one]; linarith
        exact inv_anti₀ (by linarith) (by linarith)
    have hstep2 : ∏ p ∈ P'.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        ∏ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter (fun p => p.Prime ∧ ¬ p ∣ 1),
          (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp => ?_) (fun p hp _ => ?_)
      · have hp3 : (3 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt3 (huw.trans (Finset.mem_filter.mp hp).2.1)
        have : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt (by linarith) zero_lt_one]; linarith
        exact (inv_pos.mpr (by linarith)).le
      · have hp3 : (3 : ℝ) < (p : ℝ) :=
          lt_of_lt_of_le hu_gt3 (huw.trans (Nat.ceil_le.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1))
        have hlt1 : 1 / ((p : ℝ) - 1) < 1 := by rw [one_div_lt (by linarith) zero_lt_one]; linarith
        have hnn : 0 ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hsound := (BuchstabSwitching.eps_large_u_two_var_sound ChenMertens.chen_mertensSumBounds hu_exp huw hwz 1).2
    have hE_mono : ∀ x : ℝ, u₀ ≤ x → C' / Real.log x ≤ E_bd := fun x hx =>
      div_le_div_of_nonneg_left hC'.le hlog_u₀_pos (Real.log_le_log hu_pos hx)
    have hexp_le : Real.exp (2.0002 / u₀ + C' / Real.log z₁ + C' / Real.log w) ≤ 1 + ε :=
      (Real.exp_le_exp.mpr (by linarith [hE_mono z₁ (huw.trans hwz.le), hE_mono w huw])).trans hK_le
    have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlogz : 0 < Real.log z₁ := Real.log_pos (by linarith)
    exact (hstep1.trans hstep2).trans
      (hsound.trans (mul_le_mul_of_nonneg_right hexp_le (div_nonneg hlogz.le hlogw.le)))
  exact BjsBridge.allLevelsMertensCond_of_from_and_ge
    (fun p hp => by
      have hp3 : (3 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt3 (hP'_ge p hp)
      rw [div_le_one (by linarith)]; linarith)
    hP'_ge (by linarith) hfrom

private lemma riRemX_Icc_le {x D : ℝ} (hx : 0 ≤ x) (hD : 1 < D)
    {Q P' : Finset ℕ} (_hdisj : Disjoint Q P') (hprime : ∀ p ∈ Q ∪ P', p.Prime) :
    SieveDirect.riRemX (Finset.Icc 1 ⌊x⌋₊) (fun _ => (1 : ℝ))
      (BuchstabSwitching.gProd (fun p : ℕ => (1 : ℝ) / (p : ℝ))) x Q P' (BuchstabSwitching.DPlus D) ≤
      (2 : ℝ) ^ Q.card * D := by
  unfold SieveDirect.riRemX
  have hterm : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter (BuchstabSwitching.DPlus D),
      |BuchstabSwitching.sieveDivMass (Finset.Icc 1 ⌊x⌋₊) (fun _ => (1 : ℝ)) (∏ p ∈ S ∪ T, p) -
        BuchstabSwitching.gProd (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (∏ p ∈ S ∪ T, p) * x| ≤ 1 := by
    intro S hS T hT
    have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp =>
      hprime p (Finset.union_subset_union (Finset.mem_powerset.mp hS)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)
    set m : ℕ := ∏ p ∈ S ∪ T, p
    have hm1 : 1 ≤ m := by
      have hpos : 0 < m := Finset.prod_pos fun p hp => (hST_pr p hp).pos
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hdm : BuchstabSwitching.sieveDivMass (Finset.Icc 1 ⌊x⌋₊) (fun _ => (1 : ℝ)) m =
        ((⌊x⌋₊ / m : ℕ) : ℝ) := by
      unfold BuchstabSwitching.sieveDivMass
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_filter_dvd_1978 hm1]
    have hgp : BuchstabSwitching.gProd (fun p : ℕ => (1 : ℝ) / (p : ℝ)) m = 1 / (m : ℝ) := by
      unfold BuchstabSwitching.gProd
      rw [SieveDirect.primeFactors_prod_of_prime_sd hST_pr, Finset.prod_div_distrib,
        Finset.prod_const_one, ← Nat.cast_prod]
    rw [hdm, hgp, one_div_mul_eq_div]
    have hlo : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤ x / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have h1 : (⌊x⌋₊ / m) * m ≤ ⌊x⌋₊ := by rw [mul_comm]; exact Nat.mul_div_le ⌊x⌋₊ m
      exact (by exact_mod_cast h1 : ((⌊x⌋₊ / m : ℕ) : ℝ) * (m : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
    have hhi : x / (m : ℝ) ≤ ((⌊x⌋₊ / m : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hm_pos]
      have h1 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / m + 1) * m := by
        have := Nat.lt_mul_div_succ ⌊x⌋₊ hm1
        rw [mul_comm] at this; omega
      have h1R : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one x]
    rw [abs_le]; constructor <;> linarith
  have hTcard : (P'.powerset.filter (BuchstabSwitching.DPlus D)).card ≤ ⌊D⌋₊ := by
    have hle := Finset.card_le_card_of_injOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (s := P'.powerset.filter (BuchstabSwitching.DPlus D)) (t := Finset.Icc 1 ⌊D⌋₊)
      (fun T hT => by
        have hTsub : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hTpr : ∀ p ∈ T, p.Prime := fun p hp => hprime p (Finset.mem_union_right Q (hTsub hp))
        have h1 : 1 ≤ ∏ p ∈ T, p := by
          have := Finset.prod_pos fun p hp => (hTpr p hp).pos; omega
        have hlt : ((∏ p ∈ T, p : ℕ) : ℝ) < D := by
          rw [Nat.cast_prod]
          exact BuchstabSwitching.DPlus_prod_lt D T hD (Finset.mem_filter.mp hT).2
        exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor hlt.le⟩)
      (fun T₁ hT₁ T₂ hT₂ heq => by
        have hpr1 : ∀ p ∈ T₁, p.Prime := fun p hp =>
          hprime p (Finset.mem_union_right Q (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1 hp))
        have hpr2 : ∀ p ∈ T₂, p.Prime := fun p hp =>
          hprime p (Finset.mem_union_right Q (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1 hp))
        have hpf := congrArg Nat.primeFactors heq
        rwa [SieveDirect.primeFactors_prod_of_prime_sd hpr1,
          SieveDirect.primeFactors_prod_of_prime_sd hpr2] at hpf)
    simpa [Nat.card_Icc] using hle
  calc ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter (BuchstabSwitching.DPlus D),
        |BuchstabSwitching.sieveDivMass (Finset.Icc 1 ⌊x⌋₊) (fun _ => (1 : ℝ)) (∏ p ∈ S ∪ T, p) -
          BuchstabSwitching.gProd (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (∏ p ∈ S ∪ T, p) * x|
      ≤ ∑ _S ∈ Q.powerset, ∑ _T ∈ P'.powerset.filter (BuchstabSwitching.DPlus D), (1 : ℝ) :=
        Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => hterm S hS T hT
    _ = (Q.powerset.card : ℝ) * ((P'.powerset.filter (BuchstabSwitching.DPlus D)).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Q.card * D := by
        rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (by exact_mod_cast hTcard : ((P'.powerset.filter (BuchstabSwitching.DPlus D)).card : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))

/-- General BJS linear-sieve upper bound for `roughCount x y` when `y^s₀ ≤ x ≤ N` (`s₀ > 1`). -/
theorem roughCount_bjs_upper {α s₀ ε : ℝ} (hα : 0 < α) (hs₀ : 1 < s₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ x y : ℝ,
      (N : ℝ) ^ α ≤ y → y ^ s₀ ≤ x → x ≤ (N : ℝ) →
      roughCount x y ≤
        (BuchstabSwitching.buchstabF 2 (max 1 (s₀ - ε)) + ε) * x / Real.log y := by
  set s_tgt : ℝ := max 1 (s₀ - ε)
  have hs_tgt_ge1 : 1 ≤ s_tgt := le_max_left _ _
  have hs_tgt_lt : s_tgt < s₀ := max_lt hs₀ (by linarith)
  set gap : ℝ := s₀ - s_tgt
  have hgap_pos : 0 < gap := sub_pos.mpr hs_tgt_lt
  set egNeg : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have heg_pos : 0 < egNeg := Real.exp_pos _
  set ε_sieve : ℝ := min (1 / 74) (ε / (6 * (SieveDirect.bjsLyapBound + 1) * (egNeg + 1)))
  have hε_sieve0 : 0 < ε_sieve :=
    lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε_sieve74 : ε_sieve ≤ 1 / 74 := min_le_left _ _
  obtain ⟨u₀, hu₀_exp, hCond_all⟩ := allLevelsMertensCond_inv_prime hε_sieve0
  have hu₀_ge1 : 1 ≤ u₀ :=
    (by linarith [Real.add_one_le_exp (10.1 : ℝ)] : (1 : ℝ) ≤ Real.exp 10.1).trans hu₀_exp
  set Q : Finset ℕ := (Finset.range (Nat.ceil u₀)).filter Nat.Prime
  set δ_mert : ℝ := min 1 (ε / (6 * (2 + ε)))
  have hδ_mert : 0 < δ_mert := lt_min zero_lt_one (by positivity)
  have hmert_lim := ChenMertens.mertens_third_asymptotic
  rw [Metric.tendsto_atTop] at hmert_lim
  obtain ⟨Y_mert, hY_mert⟩ := hmert_lim (δ_mert * egNeg) (mul_pos hδ_mert heg_pos)
  set Y₀ : ℝ := max 4 (max u₀ Y_mert)
  have hY0_pos : 0 < Y₀ := by linarith [le_max_left 4 (max u₀ Y_mert)]
  set L₀ : ℝ := max (max 2 (2 * (2 : ℝ) ^ Q.card / ε)) ((4 / (α * gap)) ^ 2 + 1)
  set N₁ : ℕ := max 4 (Nat.ceil (Y₀ ^ (α⁻¹)))
  set N₂ : ℕ := Nat.ceil (Real.exp L₀)
  set N₀ : ℕ := max N₁ N₂
  refine ⟨N₀, le_trans (le_max_left 4 _) (le_max_left _ _), fun N hN x y hYlo hyx hxN => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left 4 _).trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge_L0 : L₀ ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := ((le_max_left 2 _).trans (le_max_left _ _)).trans hlogN_ge_L0
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hY0_le : Y₀ ≤ y := by
    have h1 : Y₀ ^ (α⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN))
    calc Y₀ = (Y₀ ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul hY0_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
      _ ≤ y := hYlo
  have hy4 : 4 ≤ y := (le_max_left _ _).trans hY0_le
  have hu₀_le_y : u₀ ≤ y := ((le_max_left u₀ Y_mert).trans (le_max_right _ _)).trans hY0_le
  have hYmert_le : Y_mert ≤ y := ((le_max_right u₀ Y_mert).trans (le_max_right _ _)).trans hY0_le
  have hy_gt1 : 1 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlog_y_ge : α * Real.log (N : ℝ) ≤ Real.log y := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
      _ ≤ Real.log y := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hYlo
  have hx_ge_y : y ≤ x := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ s₀ := Real.rpow_le_rpow_of_exponent_le hy_gt1.le hs₀.le
      _ ≤ x := hyx
  have hx_pos : 0 < x := by linarith
  have hlog_y_le_N : Real.log y ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) (hx_ge_y.trans hxN)
  set D : ℝ := x / (Real.log (N : ℝ)) ^ 2
  have hD_pos : 0 < D := div_pos hx_pos (sq_pos_of_pos hlogN_pos)
  have hlog_D : Real.log D = Real.log x - 2 * Real.log (Real.log (N : ℝ)) := by
    dsimp only [D]
    rw [Real.log_div hx_pos.ne' (sq_pos_of_pos hlogN_pos).ne', Real.log_pow]; push_cast; ring
  have hlog_log_le : 2 * Real.log (Real.log (N : ℝ)) / Real.log y ≤ gap := by
    have hlog_sqrt : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
      have hsq : Real.log (N : ℝ) = (Real.sqrt (Real.log (N : ℝ))) ^ 2 := (Real.sq_sqrt hlogN_pos.le).symm
      have h1 : Real.log (Real.log (N : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (N : ℝ))) := by
        conv_lhs => rw [hsq]
        rw [Real.log_pow]
        ring
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogN_pos)
      linarith
    have hsqrt_ge : 4 / (α * gap) ≤ Real.sqrt (Real.log (N : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := (le_max_right _ _).trans hlogN_ge_L0
      linarith
    have h4le : 4 * Real.sqrt (Real.log (N : ℝ)) ≤ gap * (α * Real.log (N : ℝ)) := by
      have hsq : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) = Real.log (N : ℝ) :=
        Real.mul_self_sqrt hlogN_pos.le
      have h1 : 4 ≤ (α * gap) * Real.sqrt (Real.log (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hsqrt_ge (mul_pos hα hgap_pos).le
        rwa [mul_div_cancel₀ _ (mul_pos hα hgap_pos).ne'] at this
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (N : ℝ)))
      linarith [show (α * gap) * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) =
        gap * (α * Real.log (N : ℝ)) by rw [mul_assoc, hsq]; ring]
    rw [div_le_iff₀ hlog_y_pos]
    have hmul : gap * (α * Real.log (N : ℝ)) ≤ gap * Real.log y :=
      mul_le_mul_of_nonneg_left hlog_y_ge hgap_pos.le
    linarith
  have hs_ge : s_tgt ≤ Real.log D / Real.log y := by
    have hlogx : s₀ * Real.log y ≤ Real.log x := by
      calc s₀ * Real.log y = Real.log (y ^ s₀) := (Real.log_rpow (by linarith) s₀).symm
        _ ≤ Real.log x := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) s₀) hyx
    have h1 : s₀ ≤ Real.log x / Real.log y := (le_div_iff₀ hlog_y_pos).mpr hlogx
    rw [hlog_D, sub_div]
    dsimp only [gap] at hlog_log_le
    linarith
  have hy_le_D : y ≤ D := by
    have hlog_le : Real.log y ≤ Real.log D := by
      have := (le_div_iff₀ hlog_y_pos).mp (hs_tgt_ge1.trans hs_ge)
      linarith
    exact (Real.log_le_log_iff (by linarith) hD_pos).mp hlog_le
  set P' : Finset ℕ := (Finset.Ico (Nat.ceil u₀) (Nat.ceil y)).filter Nat.Prime
  have hdisj : Disjoint Q P' := by
    rw [Finset.disjoint_left]
    intro p hQ hP'
    have h1 : p < Nat.ceil u₀ := Finset.mem_range.mp (Finset.mem_filter.mp hQ).1
    have h2 : Nat.ceil u₀ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hP').1).1
    omega
  have hunion : Q ∪ P' = (Finset.range (Nat.ceil y)).filter Nat.Prime := by
    ext p
    simp only [Q, P', Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hceil : Nat.ceil u₀ ≤ Nat.ceil y := Nat.ceil_mono hu₀_le_y
    constructor
    · rintro (⟨h1, hpp⟩ | ⟨⟨_, h2⟩, hpp⟩)
      · exact ⟨lt_of_lt_of_le h1 hceil, hpp⟩
      · exact ⟨h2, hpp⟩
    · rintro ⟨h2, hpp⟩
      rcases lt_or_ge p (Nat.ceil u₀) with hlt | hge
      · exact Or.inl ⟨hlt, hpp⟩
      · exact Or.inr ⟨⟨hge, h2⟩, hpp⟩
  have hrough_eq : roughCount x y =
      BuchstabSwitching.sieveCount (Finset.Icc 1 ⌊x⌋₊) (fun _ => (1 : ℝ)) (Q ∪ P') := by
    unfold roughCount BuchstabSwitching.sieveCount
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hunion]
    congr 2; ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hrough⟩
      refine ⟨⟨hn1, hnx⟩, fun p ⟨hplt, hpp⟩ hpn => ?_⟩
      have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩
      linarith [hrough p hpf, Nat.lt_ceil.mp (Finset.mem_range.mp hplt)]
    · rintro ⟨⟨hn1, hnx⟩, hsift⟩
      refine ⟨⟨hn1, hnx⟩, fun p hp => ?_⟩
      rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpn, _⟩
      by_contra hlt; push Not at hlt
      exact hsift p ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hpp⟩ hpn
  have hprime_QP : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => by rw [hunion] at hp; exact (Finset.mem_filter.mp hp).2
  have hQ_V : 0 ≤ BuchstabSwitching.eulerProd (fun p : ℕ => (1 : ℝ) / (p : ℝ)) Q := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < y := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
  have hg_P' : ∀ p ∈ P', 0 ≤ (1 : ℝ) / (p : ℝ) ∧ (1 : ℝ) / (p : ℝ) ≤ 1 := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  have hupper := SieveDirect.upper_explicit_with_X (I := Finset.Icc 1 ⌊x⌋₊) hdisj
    (fun _ => (1 : ℝ)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))
    hx_pos.le hy_gt1 hy_le_D hε_sieve0 hε_sieve74 (fun _ _ => zero_le_one) hprime_QP hQ_V hP'_lt hg_P'
    (hCond_all y)
  rw [← hrough_eq] at hupper
  set s : ℝ := Real.log D / Real.log y
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (hs_tgt_ge1.trans hs_ge)
  have hrem_bd : SieveDirect.riRemX (Finset.Icc 1 ⌊x⌋₊) (fun _ => (1 : ℝ))
      (BuchstabSwitching.gProd (fun p : ℕ => (1 : ℝ) / (p : ℝ))) x Q P' (BuchstabSwitching.DPlus D) ≤
      (ε / 2) * x / Real.log y := by
    have h1 := riRemX_Icc_le hx_pos.le (by linarith : 1 < D) hdisj hprime_QP
    refine h1.trans ?_
    have h2Q : 2 * (2 : ℝ) ^ Q.card / ε ≤ Real.log (N : ℝ) :=
      ((le_max_right 2 _).trans (le_max_left _ _)).trans hlogN_ge_L0
    have hQdiv : (2 : ℝ) ^ Q.card / Real.log (N : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hlogN_pos]
      have := mul_le_mul_of_nonneg_left h2Q (half_pos hε).le
      have hsimp : (ε / 2) * (2 * (2 : ℝ) ^ Q.card / ε) = (2 : ℝ) ^ Q.card := by field_simp [hε.ne']
      linarith
    calc (2 : ℝ) ^ Q.card * D
        = ((2 : ℝ) ^ Q.card / Real.log (N : ℝ)) * (x / Real.log (N : ℝ)) := by dsimp only [D]; ring
      _ ≤ (ε / 2) * (x / Real.log y) :=
          mul_le_mul hQdiv (div_le_div_of_nonneg_left hx_pos.le hlog_y_pos hlog_y_le_N) (by positivity) (by positivity)
      _ = (ε / 2) * x / Real.log y := by ring
  have heuler_bd : BuchstabSwitching.eulerProd (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (Q ∪ P') ≤
      (1 + δ_mert) * egNeg / Real.log y := by
    unfold BuchstabSwitching.eulerProd
    rw [hunion]
    have hm := hY_mert y hYmert_le
    rw [Real.dist_eq] at hm
    have hle := (abs_le.mp hm.le).2
    rw [le_div_iff₀ hlog_y_pos]
    dsimp only [egNeg] at hle ⊢
    linarith
  have heuler_nn : 0 ≤ BuchstabSwitching.eulerProd (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (Q ∪ P') := by
    unfold BuchstabSwitching.eulerProd
    rw [hunion]
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hF_le : BuchstabSwitching.buchstabF 2 s ≤ BuchstabSwitching.buchstabF 2 s_tgt :=
    BuchstabSwitching.buchstabF_antitoneOn (c := 2) (by norm_num)
      (by simp; linarith : s_tgt ∈ Set.Ioi 0) (by simp; linarith : s ∈ Set.Ioi 0) hs_ge
  have hF_tgt_le2 : BuchstabSwitching.buchstabF 2 s_tgt ≤ 2 := by
    have h1 := BuchstabSwitching.buchstabF_antitoneOn (c := 2) (by norm_num)
      (by simp : (1 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : s_tgt ∈ Set.Ioi 0) hs_tgt_ge1
    have hF1 : BuchstabSwitching.buchstabF 2 1 = 2 := by
      rw [BuchstabSwitching.buchstabF_on_zero_two 2 (by norm_num) (by norm_num)]; norm_num
    linarith
  have hF_s_nn : 0 ≤ BuchstabSwitching.buchstabF 2 s := by
    rw [BjsBridge.buchstabF_two_eq hs_pos.ne']
    exact div_nonneg (mul_nonneg (by norm_num) (BjsBridge.u_F_nonneg hs_pos)) hs_pos.le
  have hlyap_err : ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
      Real.exp 2 * BuchstabSwitching.h_bjs s * egNeg ≤ ε / 6 := by
    have hC1 := SieveDirect.C1_bjs_le_lyapBound hε_sieve0 hε_sieve74
    have hh := SieveDirect.exp_two_mul_h_bjs_le_one hs_pos.le
    have hC1_nn : 0 ≤ BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve :=
      tsum_nonneg fun k => BuchstabSwitching.tauBJS_nonneg hε_sieve0.le
        (fun m hm => (BuchstabSwitching.validDecaySeq_const.1 m hm).1.le) _
    have hh_nn : 0 ≤ Real.exp 2 * BuchstabSwitching.h_bjs s :=
      mul_nonneg (Real.exp_pos 2).le (BuchstabSwitching.h_bjs_nonneg s)
    have hstep1 : ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
        Real.exp 2 * BuchstabSwitching.h_bjs s * egNeg ≤
        ε_sieve * (SieveDirect.bjsLyapBound + 1) * (egNeg + 1) := by
      have ha1 : ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
          (Real.exp 2 * BuchstabSwitching.h_bjs s) ≤ ε_sieve * SieveDirect.bjsLyapBound := by
        calc ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
              (Real.exp 2 * BuchstabSwitching.h_bjs s)
            ≤ ε_sieve * SieveDirect.bjsLyapBound * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hC1 hε_sieve0.le) hh hh_nn
                (mul_nonneg hε_sieve0.le SieveDirect.bjsLyapBound_nonneg)
          _ = ε_sieve * SieveDirect.bjsLyapBound := mul_one _
      have ha2 : ε_sieve * SieveDirect.bjsLyapBound ≤ ε_sieve * (SieveDirect.bjsLyapBound + 1) := by
        nlinarith [SieveDirect.bjsLyapBound_nonneg]
      have ha3 : (ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
          (Real.exp 2 * BuchstabSwitching.h_bjs s)) * egNeg ≤
          (ε_sieve * (SieveDirect.bjsLyapBound + 1)) * (egNeg + 1) :=
        mul_le_mul (ha1.trans ha2) (by linarith) heg_pos.le (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
      linarith [show ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
        Real.exp 2 * BuchstabSwitching.h_bjs s * egNeg =
        (ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
          (Real.exp 2 * BuchstabSwitching.h_bjs s)) * egNeg by ring]
    have hε_le : ε_sieve ≤ ε / (6 * (SieveDirect.bjsLyapBound + 1) * (egNeg + 1)) := min_le_right _ _
    have hden_pos : 0 < (SieveDirect.bjsLyapBound + 1) * (egNeg + 1) := by
      have := SieveDirect.bjsLyapBound_nonneg; positivity
    have hstep2 : ε_sieve * ((SieveDirect.bjsLyapBound + 1) * (egNeg + 1)) ≤ ε / 6 := by
      have h := mul_le_mul_of_nonneg_right hε_le hden_pos.le
      refine h.trans_eq ?_
      have hb1 : SieveDirect.bjsLyapBound + 1 ≠ 0 := by linarith [SieveDirect.bjsLyapBound_nonneg]
      have he1 : egNeg + 1 ≠ 0 := by linarith
      field_simp [hb1, he1]
    linarith [show ε_sieve * (SieveDirect.bjsLyapBound + 1) * (egNeg + 1) =
      ε_sieve * ((SieveDirect.bjsLyapBound + 1) * (egNeg + 1)) by ring]
  have hmain_coeff : (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
        ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
          Real.exp 2 * BuchstabSwitching.h_bjs s) * ((1 + δ_mert) * egNeg) ≤
      BuchstabSwitching.buchstabF 2 s_tgt + ε / 2 := by
    have hF_conv : BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s * egNeg =
        BuchstabSwitching.buchstabF 2 s := by
      dsimp only [egNeg]
      rw [BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma hs_pos.ne', BjsBridge.buchstabF_two_eq hs_pos.ne']
    have h1 : (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
          ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
            Real.exp 2 * BuchstabSwitching.h_bjs s) * egNeg ≤
        BuchstabSwitching.buchstabF 2 s_tgt + ε / 6 := by
      rw [add_mul, hF_conv]
      linarith
    have h2 : (BuchstabSwitching.buchstabF 2 s_tgt + ε / 6) * (1 + δ_mert) ≤
        BuchstabSwitching.buchstabF 2 s_tgt + ε / 2 := by
      have hδ_le : δ_mert ≤ ε / (6 * (2 + ε)) := min_le_right _ _
      have hprod : (2 + ε) * δ_mert ≤ ε / 6 := by
        have h := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 2 + ε)
        refine h.trans_eq ?_
        field_simp [show (2 : ℝ) + ε ≠ 0 by positivity]
      have hδ0 : 0 ≤ δ_mert := by linarith
      have hmul_le : (BuchstabSwitching.buchstabF 2 s_tgt + ε / 6) * δ_mert ≤ (2 + ε) * δ_mert :=
        mul_le_mul_of_nonneg_right (by linarith) hδ0
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + δ_mert)
    linarith [show (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
        ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
          Real.exp 2 * BuchstabSwitching.h_bjs s) * ((1 + δ_mert) * egNeg) =
      (1 + δ_mert) * ((BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
        ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
          Real.exp 2 * BuchstabSwitching.h_bjs s) * egNeg) by ring]
  have hmain_nn : 0 ≤ BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
      ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
        Real.exp 2 * BuchstabSwitching.h_bjs s := by
    have hF_nn : 0 ≤ BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s := by
      rw [BjsBridge.buchstabF_cBuchstab_eq]
      exact mul_nonneg (Real.exp_pos _).le hF_s_nn
    have hC1_nn : 0 ≤ BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve :=
      tsum_nonneg fun k => BuchstabSwitching.tauBJS_nonneg hε_sieve0.le
        (fun m hm => (BuchstabSwitching.validDecaySeq_const.1 m hm).1.le) _
    have hh_nn := BuchstabSwitching.h_bjs_nonneg s
    positivity
  have hmain_bd : (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
        ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
          Real.exp 2 * BuchstabSwitching.h_bjs s) * x *
        BuchstabSwitching.eulerProd (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (Q ∪ P') ≤
      (BuchstabSwitching.buchstabF 2 s_tgt + ε / 2) * x / Real.log y := by
    calc _ ≤ (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
              ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
                Real.exp 2 * BuchstabSwitching.h_bjs s) * x * ((1 + δ_mert) * egNeg / Real.log y) :=
            mul_le_mul_of_nonneg_left heuler_bd (mul_nonneg hmain_nn hx_pos.le)
      _ = ((BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s +
              ε_sieve * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_sieve *
                Real.exp 2 * BuchstabSwitching.h_bjs s) * ((1 + δ_mert) * egNeg)) *
            (x / Real.log y) := by ring
      _ ≤ (BuchstabSwitching.buchstabF 2 s_tgt + ε / 2) * (x / Real.log y) :=
            mul_le_mul_of_nonneg_right hmain_coeff (div_nonneg hx_pos.le hlog_y_pos.le)
      _ = (BuchstabSwitching.buchstabF 2 s_tgt + ε / 2) * x / Real.log y := by ring
  have hcomb : (BuchstabSwitching.buchstabF 2 s_tgt + ε / 2) * x / Real.log y + (ε / 2) * x / Real.log y =
      (BuchstabSwitching.buchstabF 2 s_tgt + ε) * x / Real.log y := by ring
  change roughCount x y ≤ _ at hupper
  linarith

lemma roughCount_le_two_add_primeCount_of_le_sq {x y : ℝ} (hy : 2 ≤ y) (hxy : x ≤ y ^ (2 : ℝ)) :
    roughCount x y ≤ 2 + primeCount x := by
  unfold roughCount primeCount
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → y ≤ (p : ℝ))
  set P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  have hsub : S ⊆ P ∪ {1, ⌊x⌋₊} := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hrough⟩
    rcases Finset.mem_Icc.mp hI with ⟨hn1, hnx⟩
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases hp : n.Prime
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hp⟩)
      · have hn2 : 2 ≤ n := by omega
        have hfac_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hfac_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hfac_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
        have hy_le : y ≤ (n.minFac : ℝ) :=
          hrough n.minFac (Nat.mem_primeFactors.mpr ⟨hfac_pr, hfac_dvd, by omega⟩)
        have hsq_le : y ^ (2 : ℝ) ≤ (n : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          have h1R : y * y ≤ (n.minFac : ℝ) * (n.minFac : ℝ) :=
            mul_le_mul hy_le hy_le (by linarith) (by linarith)
          have h2R : (n.minFac : ℝ) * (n.minFac : ℝ) ≤ (n : ℝ) := by
            rw [← sq]; exact_mod_cast hfac_sq
          exact h1R.trans h2R
        have hx_nn : 0 ≤ x := by
          by_contra hx0; push Not at hx0
          have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have hn_le_x : (n : ℝ) ≤ x :=
          (by exact_mod_cast hnx : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_nn)
        have hnx_eq : (n : ℝ) = x := le_antisymm hn_le_x (hxy.trans hsq_le)
        have hfl_eq : n = ⌊x⌋₊ := by
          rw [← hnx_eq, Nat.floor_natCast]
        exact Finset.mem_union_right _ (by simp [hfl_eq])
  have hcard : S.card ≤ P.card + 2 := by
    calc S.card ≤ (P ∪ {1, ⌊x⌋₊}).card := Finset.card_le_card hsub
      _ ≤ P.card + ({1, ⌊x⌋₊} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ P.card + 2 := Nat.add_le_add_left Finset.card_le_two _
  have hR : (S.card : ℝ) ≤ (P.card : ℝ) + 2 := by exact_mod_cast hcard
  linarith

/-- Required Theorem 4a: Trivial `2 + ε` upper bound on `roughCount x y` for `y ≤ x ≤ N`. -/
theorem roughCount_le_two {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ x y : ℝ,
      (N : ℝ) ^ α ≤ y → y ≤ x → x ≤ (N : ℝ) →
      roughCount x y ≤ (2 + ε) * x / Real.log y := by
  obtain ⟨N₁, hN₁4, hpnt⟩ := primeCount_le_asymp hα (half_pos hε)
  obtain ⟨N₂, hN₂4, hbjs⟩ := roughCount_bjs_upper hα (s₀ := 2) (by norm_num) (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hε)
  obtain ⟨N₃, hN₃4, hlog3⟩ := SieveDirect.exists_nat_log_pow_le_rpow (c := ε / 4) (α := α) (by positivity) hα 1
  set N₄ : ℕ := Nat.ceil ((2 : ℝ) ^ (α⁻¹))
  set N₀ : ℕ := max N₁ (max N₂ (max N₃ N₄))
  refine ⟨N₀, le_trans hN₁4 (le_max_left _ _), fun N hN x y hYlo hyx hxN => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hy2 : 2 ≤ y := by
    have h1 : (2 : ℝ) ^ (α⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    calc (2 : ℝ) = ((2 : ℝ) ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
      _ ≤ y := hYlo
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_x_ge : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hlog_x_pos : 0 < Real.log x := lt_of_lt_of_le hlog_y_pos hlog_x_ge
  rcases le_or_gt x (y ^ (2 : ℝ)) with hle | hgt
  · have h1 := roughCount_le_two_add_primeCount_of_le_sq hy2 hle
    have h2 := hpnt N ((le_max_left _ _).trans hN) x (hYlo.trans hyx)
    have h3 : (2 : ℝ) ≤ (ε / 2) * (x / Real.log y) := by
      have hl := hlog3 N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
      rw [pow_one] at hl
      have hlog_y_leN : Real.log y ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) (hyx.trans hxN)
      have hdiv : Real.log y ≤ (ε / 4) * x := hlog_y_leN.trans (hl.trans (mul_le_mul_of_nonneg_left (hYlo.trans hyx) (by positivity)))
      rw [show (ε / 2) * (x / Real.log y) = ((ε / 2) * x) / Real.log y by ring, le_div_iff₀ hlog_y_pos]
      linarith
    have hdiv_le : x / Real.log x ≤ x / Real.log y :=
      div_le_div_of_nonneg_left (by linarith) hlog_y_pos hlog_x_ge
    have h4 : (1 + ε / 2) * (x / Real.log x) ≤ (1 + ε / 2) * (x / Real.log y) :=
      mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have h5 : (1 + ε) * (x / Real.log y) ≤ (2 + ε) * x / Real.log y := by
      rw [show (2 + ε) * x / Real.log y = (2 + ε) * (x / Real.log y) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) hlog_y_pos.le)
    linarith
  · have hb := hbjs N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) x y hYlo hgt.le hxN
    set ε' : ℝ := min (1 / 2) ε
    have hs_ge : (3 / 2 : ℝ) ≤ max 1 (2 - ε') := le_trans (by have := min_le_left (1 / 2 : ℝ) ε; linarith) (le_max_right _ _)
    have hF_le : BuchstabSwitching.buchstabF 2 (max 1 (2 - ε')) ≤ 4 / 3 := by
      have h1 := BuchstabSwitching.buchstabF_antitoneOn (c := 2) (by norm_num)
        (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3 / 2))
        (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < max 1 (2 - ε'))) hs_ge
      have h2 : BuchstabSwitching.buchstabF 2 (3 / 2) = 4 / 3 := by
        rw [BuchstabSwitching.buchstabF_on_zero_two 2 (by norm_num) (by norm_num)]; norm_num
      linarith
    have hε'_le : ε' ≤ ε := min_le_right _ _
    refine hb.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hlog_y_pos.le


end Chen1978
