import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaBeyondPbClt.PoissonClt
import Conjectures.Goldbach.KcOmegaBeyondPbClt.Common
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceSieveTail
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeak

namespace KcBeyondPbCltTop

open Real Filter Finset Topology
open KcBeyondPbClt
open scoped BigOperators Classical

noncomputable section

set_option maxHeartbeats 600000 in
lemma beyond_pb_clt_of_parts (hTail : SliceTailStmt) (hPeak : SliceMainPeakStmt) :
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, (KcSatheShift.Pb b : ℝ) < C →
      ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
        let L2 : ℝ := Real.log (Real.log (x : ℝ))
        let r : ℕ := j - 1
        |(r : ℝ) - (KcSatheShift.Pb b : ℝ) * L2| ≤ M * Real.sqrt ((KcSatheShift.Pb b : ℝ) * L2) →
        (r : ℝ) ≤ C * L2 →
        let u : ℝ := ((r : ℝ) - (KcSatheShift.Pb b : ℝ) * L2) / Real.sqrt ((KcSatheShift.Pb b : ℝ) * L2)
        let PhiU : ℝ := (1 / Real.sqrt (2 * Real.pi)) *
          MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Iic u))
            (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
        ∃ G : ℝ, Filter.Tendsto
          (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b),
            Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (p : ℝ))) *
              PhiFrozen b (KcSatheShift.Pb b : ℝ) p)
          Filter.atTop (nhds G) ∧
        let main : ℝ := gP b * (KcSatheShift.Sb b / Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) *
          Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) * G) *
          (x : ℝ) * (Real.log (x : ℝ)) ^ (KcSatheShift.Pb b - 2) / ((KcSatheShift.Pb b : ℝ) ^ r) * PhiU
        |(KcSatheShift.pib b j x : ℝ) - main| ≤ ε * main := by
  intro b hb heven C hC M hM ε hε
  let P : ℕ := KcSatheShift.Pb b
  have hP_gt2 : 2 < P := Pb_gt_two hb heven
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  have hP_gt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hcM_pos : 0 < mainCoeff b := mainCoeff_pos hb heven
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_leε : ε₁ ≤ ε := min_le_left _ _
  let φ_lo : ℝ := PoissonClt.normalCdf (-M)
  have hφ_pos : 0 < φ_lo := PoissonClt.normalCdf_pos (-M)
  rcases hTail b hb heven with ⟨K0, hK0_pos, x_t, hx_t16, hx_t⟩
  -- Choose cutoff M0 so both K0 / M0^2 and mainCoeff / M0^2 are ≤ (ε₁ / 8) * mainCoeff * φ_lo
  let M0 : ℝ := max (M + 2) (Real.sqrt (8 * (K0 + mainCoeff b) / (ε₁ * mainCoeff b * φ_lo)) + 2)
  have hM0_pos : 0 < M0 := by positivity
  have hM0_inv : (K0 + mainCoeff b) / M0 ^ 2 ≤ (ε₁ / 8) * mainCoeff b * φ_lo := by
    have h1 : Real.sqrt (8 * (K0 + mainCoeff b) / (ε₁ * mainCoeff b * φ_lo)) ≤ M0 := by
      have := le_max_right (M + 2) (Real.sqrt (8 * (K0 + mainCoeff b) / (ε₁ * mainCoeff b * φ_lo)) + 2)
      linarith
    have h2 : 8 * (K0 + mainCoeff b) / (ε₁ * mainCoeff b * φ_lo) ≤ M0 ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hden_pos : 0 < ε₁ * mainCoeff b * φ_lo := by positivity
    have h3 := (div_le_iff₀ hden_pos).mp h2
    rw [div_le_iff₀ (sq_pos_of_pos hM0_pos)]
    nlinarith only [h3, hM0_pos]
  have hδ_pos : (0 : ℝ) < ε₁ / 16 := by linarith
  rcases hPeak b hb heven M hM M0 hM0_pos (ε₁ / 16) hδ_pos with ⟨x_p, hx_p16, hx_p⟩
  rcases PoissonClt.poisson_clt_uniform hM (show 0 < (ε₁ / 8) * φ_lo by positivity) with ⟨lam_clt, hlam_clt1, hclt⟩
  rcases PoissonClt.poisson_local_limit hM zero_lt_one with ⟨lam_loc, hlam_loc1, hloc⟩
  -- Asymptotic thresholds for large x
  have hL_top : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2_top : Filter.Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL_top
  let lam_req : ℝ := max (max lam_clt lam_loc)
    (max ((M + 1) ^ 2 * (P : ℝ) ^ 2) ((16 * K0 / (ε₁ * mainCoeff b * φ_lo)) ^ 2))
  have hev_lam : ∀ᶠ x : ℕ in Filter.atTop, max lam_req (4 * (P : ℝ)) ≤ (P : ℝ) * Real.log (Real.log (x : ℝ)) :=
    (hL2_top.const_mul_atTop hP_pos).eventually_ge_atTop _
  have hev_top : ∀ᶠ x : ℕ in Filter.atTop,
      (Real.log (x : ℝ)) ^ (C * Real.log (P : ℝ)) / (x : ℝ) < (ε₁ / 16) * mainCoeff b * φ_lo := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (C * Real.log (P : ℝ)) zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hpos_rhs : (0 : ℝ) < (ε₁ / 16) * mainCoeff b * φ_lo := by positivity
    refine (h1.eventually (gt_mem_nhds hpos_rhs)).mono fun x hx => ?_
    dsimp only [Function.comp_apply] at hx
    rwa [Real.rpow_one] at hx
  have hall := (hev_lam.and hev_top).and (Filter.eventually_ge_atTop (max (max x_t x_p) 16))
  rcases Filter.eventually_atTop.mp hall with ⟨x₀, hx₀⟩
  refine ⟨x₀, fun x hx j hj => ?_⟩
  rcases hx₀ x hx with ⟨⟨hlam_ge, htop_lt⟩, hx_ge⟩
  have hx_t' : x_t ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_ge
  have hx_p' : x_p ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx_ge
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  dsimp only
  intro hr_win hr_C
  set L : ℝ := Real.log (x : ℝ)
  set L2 : ℝ := Real.log L
  set r : ℕ := j - 1
  set lam : ℝ := (P : ℝ) * L2
  have hj_eq : j = r + 1 := by omega
  have hlam_clt' : lam_clt ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hlam_ge)
  have hlam_loc' : lam_loc ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hlam_ge)
  have hlam_MP : (M + 1) ^ 2 * (P : ℝ) ^ 2 ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hlam_ge)
  have hlam_K0 : (16 * K0 / (ε₁ * mainCoeff b * φ_lo)) ^ 2 ≤ lam :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hlam_ge)
  have hL2_ge4 : 4 ≤ L2 := by
    have h4P : 4 * (P : ℝ) ≤ (P : ℝ) * L2 := le_trans (le_max_right _ _) hlam_ge
    nlinarith only [h4P, hP_pos]
  have hL_ge1 : 1 ≤ L := by
    have : Real.exp 4 ≤ L := by have := Real.exp_le_exp.mpr hL2_ge4; rwa [Real.exp_log hLpos] at this
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlam_pos : 0 < lam := by positivity
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  -- Provide G := Gfrozen b and prove Tendsto
  refine ⟨Gfrozen b, GpartFrozen_tendsto hb heven, ?_⟩
  set u : ℝ := ((r : ℝ) - lam) / Real.sqrt lam
  set Scale : ℝ := (x : ℝ) * L ^ (P - 2) / ((P : ℝ) ^ r)
  have hScale_pos : 0 < Scale := by positivity
  have hu_ge : -M ≤ u := by
    dsimp only [u]; rw [le_div_iff₀ hsq_pos]; linarith [(abs_le.mp hr_win).1]
  have hφ_le : φ_lo ≤ PoissonClt.normalCdf u := PoissonClt.normalCdf_mono hu_ge
  have hmain_eq : gP b * (KcSatheShift.Sb b / Real.Gamma (1 + (P : ℝ)) *
      Real.exp ((P : ℝ) * Real.log (1 - 1 / (P : ℝ))) * Gfrozen b) *
      (x : ℝ) * L ^ (P - 2) / ((P : ℝ) ^ r) * PoissonClt.normalCdf u =
      mainCoeff b * Scale * PoissonClt.normalCdf u := by
    unfold mainCoeff; dsimp only [Scale, P]; ring
  have hPhiU_eq : (1 / Real.sqrt (2 * Real.pi)) *
      MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Iic u))
        (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) = PoissonClt.normalCdf u := rfl
  rw [hPhiU_eq, hmain_eq]
  set M_val : ℝ := mainCoeff b * Scale * PoissonClt.normalCdf u
  have hM_lb : mainCoeff b * φ_lo * Scale ≤ M_val := by
    dsimp only [M_val]
    have h1 := mul_le_mul_of_nonneg_left hφ_le (mul_nonneg hcM_pos.le hScale_pos.le)
    linarith only [h1]
  have hM_pos : 0 < M_val := lt_of_lt_of_le (by positivity) hM_lb
  -- Verify r ≤ (P + 1) * L2 so hTail applies for all i ≤ r
  have hr_le_P1 : (r : ℝ) ≤ ((P : ℝ) + 1) * L2 := by
    have hMsq : M * Real.sqrt lam ≤ L2 := by
      have h1 : M ^ 2 * (P : ℝ) ≤ L2 := by
        have hP2 : (M + 1) ^ 2 * (P : ℝ) ≤ L2 := by
          have : ((M + 1) ^ 2 * (P : ℝ)) * (P : ℝ) ≤ L2 * (P : ℝ) := by
            calc ((M + 1) ^ 2 * (P : ℝ)) * (P : ℝ) = (M + 1) ^ 2 * (P : ℝ) ^ 2 := by ring
              _ ≤ lam := hlam_MP
              _ = L2 * (P : ℝ) := by dsimp only [lam]; ring
          nlinarith only [this, hP_pos]
        have hMlt : M ^ 2 ≤ (M + 1) ^ 2 := by nlinarith only [hM]
        nlinarith only [hP2, hMlt, hP_pos]
      have h2 : (M * Real.sqrt lam) ^ 2 ≤ L2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlam_pos.le]
        dsimp only [lam]
        have hL2_pos : 0 < L2 := by linarith only [hL2_ge4]
        calc M ^ 2 * ((P : ℝ) * L2) = (M ^ 2 * (P : ℝ)) * L2 := by ring
          _ ≤ L2 * L2 := mul_le_mul_of_nonneg_right h1 hL2_pos.le
          _ = L2 ^ 2 := (sq L2).symm
      nlinarith only [h2, sq_nonneg (L2 - M * Real.sqrt lam), hM, hsq_pos, hL2_ge4]
    linarith [(abs_le.mp hr_win).2]
  -- Helper identity: exp(P * L2) / (P^r * L^2) = L^(P - 2) / P^r
  have hexp_Scale : Real.exp lam * (x : ℝ) / ((P : ℝ) ^ r * L ^ 2) = Scale := by
    have hexp_PL2 : Real.exp lam = L ^ P := by
      dsimp only [lam]; rw [mul_comm, Real.exp_mul, Real.exp_log hLpos, Real.rpow_natCast]
    have hL_pow : L ^ P / L ^ 2 = L ^ (P - 2) := by
      have hsplit : L ^ P = L ^ (P - 2) * L ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero 2 hLpos.ne')]
    rw [hexp_PL2]; dsimp only [Scale]
    calc L ^ P * (x : ℝ) / ((P : ℝ) ^ r * L ^ 2)
        = (x : ℝ) * (L ^ P / L ^ 2) / (P : ℝ) ^ r := by ring
      _ = (x : ℝ) * L ^ (P - 2) / (P : ℝ) ^ r := by rw [hL_pow]
  -- 1. Top remainder h = r + 1: 0 ≤ E_top ≤ 2 ≤ (ε₁ / 8) * M_val
  have htop_bds := pib_sub_sum_sliceCount_bounds hb r x
  have h2_le : (2 : ℝ) ≤ (ε₁ / 8) * M_val := by
    have hPr_le : (P : ℝ) ^ r ≤ L ^ (C * Real.log (P : ℝ)) := by
      have hrP : (P : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log (P : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hP_pos, mul_comm]
      have hLC : L ^ (C * Real.log (P : ℝ)) = Real.exp ((C * Real.log (P : ℝ)) * L2) := by
        rw [Real.rpow_def_of_pos hLpos, mul_comm]
      rw [hrP, hLC]
      refine Real.exp_le_exp.mpr ?_
      have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos hP_gt1
      have hmul := mul_le_mul_of_nonneg_right hr_C hlogP.le
      exact hmul.trans_eq (by ring)
    have hLP2_ge1 : (1 : ℝ) ≤ L ^ (P - 2) := one_le_pow₀ hL_ge1
    have hScale_lb : (x : ℝ) / L ^ (C * Real.log (P : ℝ)) ≤ Scale := by
      dsimp only [Scale]
      calc (x : ℝ) / L ^ (C * Real.log (P : ℝ))
          ≤ (x : ℝ) / (P : ℝ) ^ r := div_le_div_of_nonneg_left hxpos.le (by positivity) hPr_le
        _ ≤ ((x : ℝ) * L ^ (P - 2)) / (P : ℝ) ^ r :=
            div_le_div_of_nonneg_right (by nlinarith only [hxpos, hLP2_ge1]) (by positivity)
    have h1' := (div_lt_iff₀ hxpos).mp htop_lt
    have h2' : (2 : ℝ) ≤ (ε₁ / 8) * (mainCoeff b * φ_lo * ((x : ℝ) / L ^ (C * Real.log (P : ℝ)))) := by
      have hden_pos : 0 < L ^ (C * Real.log (P : ℝ)) := Real.rpow_pos_of_pos hLpos _
      rw [show (ε₁ / 8) * (mainCoeff b * φ_lo * ((x : ℝ) / L ^ (C * Real.log (P : ℝ)))) =
        ((ε₁ / 8) * mainCoeff b * φ_lo * (x : ℝ)) / L ^ (C * Real.log (P : ℝ)) by ring,
        le_div_iff₀ hden_pos]
      nlinarith only [h1']
    exact h2'.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hScale_lb (by positivity)).trans hM_lb) (by positivity))
  -- 2. Split range (r + 1) = {0} ∪ Peak ∪ Far
  let Peak : Finset ℕ := (Finset.Icc 1 r).filter (fun h => |((r - h : ℕ) : ℝ) - lam| ≤ M0 * Real.sqrt lam)
  let Far : Finset ℕ := (Finset.Icc 1 r).filter (fun h => M0 * Real.sqrt lam < |((r - h : ℕ) : ℝ) - lam|)
  have hrange_split : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hIcc_split : Finset.Icc 1 r = Peak ∪ Far := by
    ext h; simp only [Peak, Far, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hh; by_cases hle : |((r - h : ℕ) : ℝ) - lam| ≤ M0 * Real.sqrt lam
      · exact Or.inl ⟨hh, hle⟩
      · exact Or.inr ⟨hh, lt_of_not_ge hle⟩
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
  have hdisj_PF : Disjoint Peak Far := by
    rw [Finset.disjoint_left]; intro h h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    linarith
  -- 3. Bound h = 0 slice ≤ (ε₁ / 8) * M_val
  have hh0_le : (sliceCount b 0 r x : ℝ) ≤ (ε₁ / 8) * M_val := by
    have h0_le : ((0 : ℕ) : ℝ) ≤ ((P : ℝ) + 1) * L2 := by positivity
    have ht0 := hx_t x hx_t' 0 r h0_le hr_le_P1
    have hrew : K0 * (x : ℝ) * L2 ^ r / ((P : ℝ) ^ 0 * (Nat.factorial r : ℝ) * L ^ 2) =
        K0 * Scale * PoissonClt.poissonProb lam r := by
      unfold PoissonClt.poissonProb
      rw [← hexp_Scale, pow_zero, one_mul, mul_pow]
      have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
      have hexp_inv : Real.exp lam * Real.exp (-lam) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hPr_ne : (P : ℝ) ^ r ≠ 0 := pow_ne_zero r hP_pos.ne'
      have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
      have hfac_ne : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      calc K0 * (x : ℝ) * L2 ^ r / ((Nat.factorial r : ℝ) * L ^ 2)
          = (Real.exp lam * Real.exp (-lam)) * (K0 * (x : ℝ) * L2 ^ r / ((Nat.factorial r : ℝ) * L ^ 2)) := by
              rw [hexp_inv, one_mul]
        _ = K0 * (Real.exp lam * (x : ℝ) / ((P : ℝ) ^ r * L ^ 2)) *
              (Real.exp (-lam) * ((P : ℝ) ^ r * L2 ^ r) / (Nat.factorial r : ℝ)) := by
              field_simp [hPr_ne, hL2_ne, hfac_ne]
    rw [hrew] at ht0
    have hprob_le : PoissonClt.poissonProb lam r ≤ 2 / Real.sqrt lam := by
      have hl := hloc lam hlam_loc' r hr_win
      have hhi := (abs_le.mp hl).2
      have hexp_le1 : Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((r : ℝ) - lam) / Real.sqrt lam)])
      have h2pi_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
      have hG_le : (1 / Real.sqrt (2 * Real.pi * lam)) *
          Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2) ≤ 1 / Real.sqrt lam := by
        rw [Real.sqrt_mul (by positivity) lam]
        calc (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam)) *
                Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2)
            ≤ (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam)) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          _ = (1 / Real.sqrt lam) / Real.sqrt (2 * Real.pi) := by ring
          _ ≤ 1 / Real.sqrt lam := div_le_self (by positivity) h2pi_ge1
      have hG2 : 2 * ((1 / Real.sqrt (2 * Real.pi * lam)) *
          Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2)) ≤ 2 / Real.sqrt lam := by
        have heq2 : 2 * (1 / Real.sqrt lam) = 2 / Real.sqrt lam := by ring
        linarith only [hG_le, heq2]
      linarith only [hhi, hG2]
    have hK0_div : K0 * (2 / Real.sqrt lam) ≤ (ε₁ / 8) * mainCoeff b * φ_lo := by
      have h1' : 16 * K0 / (ε₁ * mainCoeff b * φ_lo) ≤ Real.sqrt lam := by
        rw [Real.le_sqrt (by positivity) hlam_pos.le]; exact hlam_K0
      have hden_pos : 0 < ε₁ * mainCoeff b * φ_lo := by positivity
      have h2' := (div_le_iff₀ hden_pos).mp h1'
      rw [show K0 * (2 / Real.sqrt lam) = 2 * K0 / Real.sqrt lam by ring, div_le_iff₀ hsq_pos]
      nlinarith only [h2']
    calc (sliceCount b 0 r x : ℝ)
        ≤ K0 * Scale * PoissonClt.poissonProb lam r := ht0
      _ ≤ K0 * Scale * (2 / Real.sqrt lam) := mul_le_mul_of_nonneg_left hprob_le (by positivity)
      _ = (K0 * (2 / Real.sqrt lam)) * Scale := by ring
      _ ≤ ((ε₁ / 8) * mainCoeff b * φ_lo) * Scale := mul_le_mul_of_nonneg_right hK0_div hScale_pos.le
      _ = (ε₁ / 8) * (mainCoeff b * φ_lo * Scale) := by ring
      _ ≤ (ε₁ / 8) * M_val := mul_le_mul_of_nonneg_left hM_lb (by positivity)
  -- 4. Bound Far slice counts and Far sliceMain via poisson_slice_tail_bound
  have hFar_sub : Far ⊆ (Finset.range (r + 1)).filter (fun h => M0 * Real.sqrt lam ≤ |((r - h : ℕ) : ℝ) - lam|) := by
    intro h hh
    have hh' := Finset.mem_filter.mp hh
    have hI := Finset.mem_Icc.mp hh'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh'.2.le⟩
  have hFar_raw : (∑ h ∈ Far, ((P : ℝ) ^ h)⁻¹ * L2 ^ (r - h) / (Nat.factorial (r - h) : ℝ)) ≤
      Real.exp lam / ((P : ℝ) ^ r * M0 ^ 2) := by
    have hL2_pos : 0 < L2 := by linarith only [hL2_ge4]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun h : ℕ => ((P : ℝ) ^ h)⁻¹ * L2 ^ (r - h) / (Nat.factorial (r - h) : ℝ))
      hFar_sub (fun h _ _ => by positivity)
    exact h1.trans (PoissonClt.poisson_slice_tail_bound hL2_pos hP_pos hM0_pos r)
  have hFar_cnt : (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) ≤ (ε₁ / 8) * M_val := by
    have h1 : (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) ≤
        (K0 * (x : ℝ) / L ^ 2) * ∑ h ∈ Far, ((P : ℝ) ^ h)⁻¹ * L2 ^ (r - h) / (Nat.factorial (r - h) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      have hh_le : (h : ℝ) ≤ ((P : ℝ) + 1) * L2 :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2 : (h : ℝ) ≤ (r : ℝ)).trans hr_le_P1
      have hi_le : ((r - h : ℕ) : ℝ) ≤ ((P : ℝ) + 1) * L2 :=
        (by exact_mod_cast Nat.sub_le r h : ((r - h : ℕ) : ℝ) ≤ (r : ℝ)).trans hr_le_P1
      have ht := hx_t x hx_t' h (r - h) hh_le hi_le
      refine ht.trans_eq ?_
      have hPh : (P : ℝ) ^ h ≠ 0 := pow_ne_zero h hP_pos.ne'
      have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
      have hfac_ne : (Nat.factorial (r - h) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - h)
      dsimp only [P, L, L2] at hPh hL2_ne ⊢
      field_simp [hPh, hL2_ne, hfac_ne]
    have hK0_M0 : K0 / M0 ^ 2 ≤ (ε₁ / 8) * mainCoeff b * φ_lo := by
      have hnn : 0 ≤ mainCoeff b / M0 ^ 2 := by positivity
      have heq : (K0 + mainCoeff b) / M0 ^ 2 = K0 / M0 ^ 2 + mainCoeff b / M0 ^ 2 := by ring
      linarith only [hM0_inv, hnn, heq]
    calc (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ))
        ≤ (K0 * (x : ℝ) / L ^ 2) * (Real.exp lam / ((P : ℝ) ^ r * M0 ^ 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left hFar_raw (by positivity))
      _ = (K0 / M0 ^ 2) * (Real.exp lam * (x : ℝ) / ((P : ℝ) ^ r * L ^ 2)) := by ring
      _ = (K0 / M0 ^ 2) * Scale := by rw [hexp_Scale]
      _ ≤ ((ε₁ / 8) * mainCoeff b * φ_lo) * Scale := mul_le_mul_of_nonneg_right hK0_M0 hScale_pos.le
      _ = (ε₁ / 8) * (mainCoeff b * φ_lo * Scale) := by ring
      _ ≤ (ε₁ / 8) * M_val := mul_le_mul_of_nonneg_left hM_lb (by positivity)
  have hFar_main : (∑ h ∈ Far, sliceMain b h (r - h) x) ≤ (ε₁ / 8) * M_val := by
    have h1 : (∑ h ∈ Far, sliceMain b h (r - h) x) =
        (mainCoeff b * (x : ℝ) / L ^ 2) * ∑ h ∈ Far, ((P : ℝ) ^ h)⁻¹ * L2 ^ (r - h) / (Nat.factorial (r - h) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      unfold sliceMain
      have hPh : (P : ℝ) ^ h ≠ 0 := pow_ne_zero h hP_pos.ne'
      have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
      have hfac_ne : (Nat.factorial (r - h) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - h)
      dsimp only [P, L, L2] at hPh hL2_ne ⊢
      field_simp [hPh, hL2_ne, hfac_ne]
    have hcM_M0 : mainCoeff b / M0 ^ 2 ≤ (ε₁ / 8) * mainCoeff b * φ_lo := by
      have hnn : 0 ≤ K0 / M0 ^ 2 := by positivity
      have heq : (K0 + mainCoeff b) / M0 ^ 2 = K0 / M0 ^ 2 + mainCoeff b / M0 ^ 2 := by ring
      linarith only [hM0_inv, hnn, heq]
    calc (∑ h ∈ Far, sliceMain b h (r - h) x)
        ≤ (mainCoeff b * (x : ℝ) / L ^ 2) * (Real.exp lam / ((P : ℝ) ^ r * M0 ^ 2)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left hFar_raw (by positivity)
      _ = (mainCoeff b / M0 ^ 2) * Scale := by rw [← hexp_Scale]; ring
      _ ≤ ((ε₁ / 8) * mainCoeff b * φ_lo) * Scale := mul_le_mul_of_nonneg_right hcM_M0 hScale_pos.le
      _ = (ε₁ / 8) * (mainCoeff b * φ_lo * Scale) := by ring
      _ ≤ (ε₁ / 8) * M_val := mul_le_mul_of_nonneg_left hM_lb (by positivity)
  -- 5. Full sliceMain sum vs M_val via Poisson CLT
  have hclt_diff : |(∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) - M_val| ≤ (ε₁ / 8) * M_val := by
    rw [sum_sliceMain_eq_poissonCdf hb heven hx16 r]
    have hpref_eq : mainCoeff b * (x : ℝ) * (Real.log (x : ℝ)) ^ (KcSatheShift.Pb b - 2) /
        ((KcSatheShift.Pb b : ℝ) ^ r) = mainCoeff b * Scale := by
      dsimp only [Scale, P, L]; ring
    have hlam_eq : (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ)) = lam := rfl
    rw [hpref_eq, hlam_eq]
    dsimp only [M_val]
    rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hcM_pos hScale_pos)]
    have hc := hclt lam hlam_clt' r hr_win
    calc mainCoeff b * Scale * |PoissonClt.poissonCdf lam r - PoissonClt.normalCdf u|
        ≤ mainCoeff b * Scale * ((ε₁ / 8) * φ_lo) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (ε₁ / 8) * (mainCoeff b * φ_lo * Scale) := by ring
      _ ≤ (ε₁ / 8) * M_val := mul_le_mul_of_nonneg_left hM_lb (by positivity)
  -- 6. Main peak error via hPeak
  have hPeak_diff : |(∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) - (∑ h ∈ Peak, sliceMain b h (r - h) x)| ≤
      (ε₁ / 8) * M_val := by
    rw [← Finset.sum_sub_distrib]
    have hsum_nn : ∀ h ∈ Finset.Icc 1 r, 0 ≤ sliceMain b h (r - h) x := fun h _ => by
      unfold sliceMain; positivity
    have hPeak_le_all : (∑ h ∈ Peak, sliceMain b h (r - h) x) ≤ ∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h hh _ => hsum_nn h hh
    have hall_le_2M : (∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) ≤ 2 * M_val := by
      have hhi := (abs_le.mp hclt_diff).2
      nlinarith only [hhi, hε₁_le1, hM_pos]
    calc |∑ h ∈ Peak, ((sliceCount b h (r - h) x : ℝ) - sliceMain b h (r - h) x)|
        ≤ ∑ h ∈ Peak, |(sliceCount b h (r - h) x : ℝ) - sliceMain b h (r - h) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Peak, (ε₁ / 16) * sliceMain b h (r - h) x := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh' := Finset.mem_filter.mp hh
          have hI := Finset.mem_Icc.mp hh'.1
          exact hx_p x hx_p' r hr_win h hI.1 hI.2 hh'.2
      _ = (ε₁ / 16) * ∑ h ∈ Peak, sliceMain b h (r - h) x := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε₁ / 16) * (2 * M_val) := mul_le_mul_of_nonneg_left (hPeak_le_all.trans hall_le_2M) (by positivity)
      _ = (ε₁ / 8) * M_val := by ring
  -- 7. Combine all pieces
  have hsum_cnt_split : (∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)) =
      (sliceCount b 0 r x : ℝ) + (∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) +
      (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) := by
    rw [hrange_split, Finset.sum_insert (by simp), Nat.sub_zero, hIcc_split, Finset.sum_union hdisj_PF]
    ring
  have hsum_main_split : (∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) =
      (∑ h ∈ Peak, sliceMain b h (r - h) x) + (∑ h ∈ Far, sliceMain b h (r - h) x) := by
    rw [hIcc_split, Finset.sum_union hdisj_PF]
  set E_top : ℝ := (KcSatheShift.pib b j x : ℝ) - ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)
  have hE_top_abs : |E_top| ≤ (ε₁ / 8) * M_val := by
    dsimp only [E_top]
    have h1 := htop_bds.1
    have h2 := htop_bds.2
    have heq_pib : KcSatheShift.pib b j x = KcSatheShift.pib b (r + 1) x := by rw [hj_eq]
    rw [heq_pib, abs_of_nonneg h1]
    exact h2.trans h2_le
  have hdecomp : (KcSatheShift.pib b j x : ℝ) - M_val =
      E_top + (sliceCount b 0 r x : ℝ) + (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) +
      ((∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) - (∑ h ∈ Peak, sliceMain b h (r - h) x)) -
      (∑ h ∈ Far, sliceMain b h (r - h) x) +
      ((∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) - M_val) := by
    dsimp only [E_top]; rw [hsum_cnt_split, hsum_main_split]; ring
  rw [hdecomp]
  have hFar_cnt_nn : 0 ≤ ∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hFar_main_nn : 0 ≤ ∑ h ∈ Far, sliceMain b h (r - h) x :=
    Finset.sum_nonneg fun _ _ => by unfold sliceMain; positivity
  have hfinal_abs : |E_top + (sliceCount b 0 r x : ℝ) + (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) +
      ((∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) - (∑ h ∈ Peak, sliceMain b h (r - h) x)) -
      (∑ h ∈ Far, sliceMain b h (r - h) x) +
      ((∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) - M_val)| ≤
      |E_top| + (sliceCount b 0 r x : ℝ) + (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) +
      |(∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) - (∑ h ∈ Peak, sliceMain b h (r - h) x)| +
      (∑ h ∈ Far, sliceMain b h (r - h) x) +
      |(∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) - M_val| := by
    have t1 := abs_add_le
      (E_top + (sliceCount b 0 r x : ℝ) + (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) +
        ((∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) - (∑ h ∈ Peak, sliceMain b h (r - h) x)) -
        (∑ h ∈ Far, sliceMain b h (r - h) x))
      ((∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) - M_val)
    have t2 := abs_sub
      (E_top + (sliceCount b 0 r x : ℝ) + (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)) +
        ((∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) - (∑ h ∈ Peak, sliceMain b h (r - h) x)))
      (∑ h ∈ Far, sliceMain b h (r - h) x)
    have t3 := abs_add_le
      (E_top + (sliceCount b 0 r x : ℝ) + (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ)))
      ((∑ h ∈ Peak, (sliceCount b h (r - h) x : ℝ)) - (∑ h ∈ Peak, sliceMain b h (r - h) x))
    have t4 := abs_add_le (E_top + (sliceCount b 0 r x : ℝ)) (∑ h ∈ Far, (sliceCount b h (r - h) x : ℝ))
    have t5 := abs_add_le E_top (sliceCount b 0 r x : ℝ)
    rw [abs_of_nonneg hFar_main_nn] at t2
    rw [abs_of_nonneg hFar_cnt_nn] at t4
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sliceCount b 0 r x))] at t5
    linarith only [t1, t2, t3, t4, t5]
  have hε1_le : ε₁ * M_val ≤ ε * M_val := mul_le_mul_of_nonneg_right hε₁_leε hM_pos.le
  linarith only [hfinal_abs, hE_top_abs, hh0_le, hFar_cnt, hPeak_diff, hFar_main, hclt_diff, hε1_le]

end

end KcBeyondPbCltTop

theorem Conjectures.Goldbach.KcOmegaBeyondPbClt : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let gP : ℤ → ℝ := fun b => ((P b : ℝ) - 1)/((P b : ℝ) - 2)
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let w : ℤ → ℕ → ℝ := fun b h => if h = 0 then 1 else gP b
    let Sr : ℤ → ℕ → ℕ → ℝ := fun b x r => ∑ h ∈ Finset.range (r+1), w b h * ((P b : ℝ)^h)⁻¹ * (Real.log (Real.log (x:ℝ)))^(r-h) / ((Nat.factorial (r-h) : ℝ))
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, (P b : ℝ) < C → ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      let r : ℕ := j - 1
      |(r : ℝ) - (P b : ℝ) * L2| ≤ M * Real.sqrt ((P b : ℝ) * L2) → (r : ℝ) ≤ C * L2 →
      let u : ℝ := ((r : ℝ) - (P b : ℝ) * L2) / Real.sqrt ((P b : ℝ) * L2)
      let PhiU : ℝ := (1 / Real.sqrt (2 * Real.pi)) * MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Iic u)) (fun t : ℝ => Real.exp (-(t^2)/2))
      ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ P b), Real.exp ((P b : ℝ) * Real.log (1 - 1/(p:ℝ))) * Phi b (P b : ℝ) p) Filter.atTop (nhds G) ∧
      let main : ℝ := gP b * (Sb b / Real.Gamma (1 + (P b:ℝ)) * Real.exp ((P b:ℝ) * Real.log (1 - 1/(P b:ℝ))) * G) * (x:ℝ) * (Real.log (x:ℝ))^((P b) - 2) / ((P b : ℝ)^(r)) * PhiU
      |(pib b j x : ℝ) - main| ≤ ε * main) := by
  classical
  dsimp only
  exact KcBeyondPbCltTop.beyond_pb_clt_of_parts
    KcBeyondPbClt.sliceTail_proof
    KcBeyondPbClt.sliceMainPeak_proof
