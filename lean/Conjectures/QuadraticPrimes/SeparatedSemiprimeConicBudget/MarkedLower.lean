import Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudget.MarkedSieve

namespace Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux
open Finset Filter Dyadic2k.RI
open Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open scoped BigOperators Classical
noncomputable section

/- The presieve and Rosser weights follow the construction in
   RedBHarmonicSemiprimeTotalMass. A shorter interval of marker primes leaves
   enough bilinear level to sieve past the fifth-root cutoff. -/
set_option maxHeartbeats 3800000 in
theorem marked_tally_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, Even x →
    c*(x:ℝ)/Real.log (x:ℝ) ≤ markedTally x := by
  have hApos := suzukiLowerSieveAmplitude_pos
  obtain ⟨cV, hcV, hV_lo⟩ := quadEvenProduct_ge_inv_log
  let ε_brun : ℝ := 1 / 100000
  have hε_brun : 0 < ε_brun := by norm_num [ε_brun]
  obtain ⟨L_brun, hBrun⟩ := quadBrun_presieve hε_brun
  obtain ⟨R_rosser, hR_eq⟩ : ∃ R : ℕ, R = 6000 * (L_brun + 1) := ⟨_, rfl⟩
  have hR_pos : 0 < R_rosser := by rw [hR_eq]; positivity
  let b_rosser : ℝ := 1 / (R_rosser : ℝ)
  have hb_pos : 0 < b_rosser := by dsimp [b_rosser]; positivity
  have hR_ceil : ⌈1 / b_rosser⌉₊ ≤ R_rosser := by
    dsimp [b_rosser]; rw [one_div_one_div, Nat.ceil_natCast]
  obtain ⟨Ccost, hCcost, hCost_dyadic⟩ := rosserWholeCost_dyadic R_rosser
  have hBil := even_bilinear_remainder_bound (1 + R_rosser + 1)
  -- Suzuki lower and upper error margins (scaled by `suzukiLowerSieveAmplitude`)
  let ε_lo : ℝ := suzukiLowerSieveAmplitude / 100000
  let ε_up : ℝ := suzukiLowerSieveAmplitude / 100000
  have hε_lo : 0 < ε_lo := by dsimp [ε_lo]; positivity
  have hε_up : 0 < ε_up := by dsimp [ε_up]; positivity
  have hRosLo := quadEvenSieve_lower_density (s := 8030 / 4001) (by norm_num) hε_lo
  have hRosUp := quadEvenSieve_upper_density hε_up
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have htD_lo : Tendsto (fun x : ℕ => ⌈(x : ℝ) ^ conicTheta⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num [conicTheta] : (0 : ℝ) < conicTheta)).comp hcast)
  have hRosLo_x := htD_lo.eventually hRosLo
  have hRosUp_x := htD_lo.eventually hRosUp
  let c₀ : ℝ := cV * suzukiLowerSieveAmplitude / 1000000000
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hEv := block_semiprime_thresholds 1 L_brun R_rosser hR_eq 1 1 Ccost c₀
    (by norm_num) (by norm_num) hCcost hc₀
  refine ⟨c₀,hc₀,?_⟩
  filter_upwards [hEv,hBil,hRosLo_x,hRosUp_x,conic_level R_rosser,conic_marker_mass,
    htD_lo.eventually_ge_atTop 2] with x hth hBil_x hRLo_x hRUp_x hLev_AB hmarker_mass hD2
  intro hxev
  obtain ⟨hx1000,hz0_3,hz_old,hBrun_bud,_,hb_z0,_,huB_A,_,_,hErr_tot⟩ := hth
  have hxpos : 0 < x := by omega
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith only [hx1]
  set A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
  set B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
  set U := ⌊(x : ℝ) ^ (1 / 200 : ℝ)⌋₊
  set z₀ := ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊
  set z := ⌊(x : ℝ) ^ conicAlpha⌋₊
  set D_lo := ⌈(x : ℝ) ^ conicTheta⌉₊
  set N_dyad := 2 ^ (Nat.log 2 (x ^ 2) + 1)
  have hCost_bd : (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) ≤
      Ccost * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
    simpa [N_dyad] using hCost_dyadic (Nat.log 2 (x ^ 2) + 1)
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Real.one_le_rpow (by linarith only [hx1]) (by norm_num)
    exact Nat.le_floor this
  have hN_ge_x2 : x ^ 2 ≤ N_dyad := (Nat.lt_pow_succ_log_self (by decide) (x ^ 2)).le
  -- Obtain Brun presieve weights `sL, sU` on `P_small = quadPrimesBelow z₀`
  obtain ⟨sL, sU, hsL_ps, hsU_ps, hs_supp, hs_abs, hs_pt, hs_aL, hs_aU, hs_V, hs_LU⟩ :=
    hBrun z₀ U hz0_3 hBrun_bud
  set P_small := quadPrimesBelow z₀
  set Q_large := quadPrimesIco z₀ z
  have hz_incr : ⌊(x:ℝ)^richertAlpha⌋₊ ≤ z := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha,conicAlpha]))
  have hz_230 := hz_old.trans hz_incr
  have hz0_le_z : z₀ ≤ z := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by
    have h1 : 1 / (2000 * ((L_brun : ℝ) + 1)) ≤ 1 / 2000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) L_brun])
    exact h1.trans (by norm_num [conicAlpha])))
  have hPQ_disj : Disjoint P_small Q_large := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
  have hPQ_union : P_small ∪ Q_large = quadPrimesBelow z := by
    ext p
    simp only [Finset.mem_union, P_small, Q_large, quadPrimesBelow, quadPrimesIco,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨h1.trans_le hz0_le_z, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : p < z₀
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  have hQ_hp : ∀ p ∈ Q_large, p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => (Finset.mem_filter.mp h).2
  have hQ_odd : ∀ p ∈ Q_large, p.Prime ∧ Odd p := fun p h =>
    ⟨(hQ_hp p h).1, Nat.odd_iff.mpr ((hQ_hp p h).1.eq_two_or_odd.resolve_left (by have := (hQ_hp p h).2.1; omega))⟩
  have hV_split : quadEvenProduct (quadPrimesBelow z) = quadEvenProduct P_small * quadEvenProduct Q_large := by
    unfold quadEvenProduct; rw [← hPQ_union, Finset.prod_union hPQ_disj]
  have hVz_ge : cV / Real.log (x : ℝ) ≤ quadEvenProduct (quadPrimesBelow z) := by
    have hz_le_x : (z : ℝ) ≤ (x : ℝ) := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [conicAlpha])).trans_eq (Real.rpow_one _))
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlog_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hz_le_x
    exact (div_le_div_of_nonneg_left hcV.le hlogz_pos hlog_le).trans (hV_lo z (by omega))
  have hVz_pos : 0 < quadEvenProduct (quadPrimesBelow z) :=
    lt_of_lt_of_le (div_pos hcV (Real.log_pos (by exact_mod_cast (show 1 < x by omega)))) hVz_ge
  -- Pointwise equivalence between `roughSet` and `sieveSetIndicator (P_small ∪ Q_large) (Fq k)`
  set roughSet := (Finset.Ioc (x / 2) x).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p)
  have hrough_ind : ∀ k ∈ Finset.Ioc (x / 2) x,
      sieveSetIndicator (P_small ∪ Q_large) (Fq k) = if k ∈ roughSet then 1 else 0 := by
    intro k hk
    rw [hPQ_union]; unfold sieveSetIndicator
    have hiff : (∀ p ∈ quadPrimesBelow z, ¬ p ∣ Fq k) ↔ k ∈ roughSet := by
      simp only [roughSet, quadPrimesBelow, Finset.mem_filter, Finset.mem_range, hk, true_and]
      constructor
      · intro h p hp hdvd; by_contra hlt; push Not at hlt
        exact h p ⟨hlt, hp, rho_pos_of_dvd_Fq hp hdvd⟩ hdvd
      · intro h p ⟨hlt, hp, _, _⟩ hdvd; exact absurd (h p hp hdvd) (by omega)
    by_cases h : k ∈ roughSet
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  let w (k : ℕ) : ℝ := (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re
  have hw_unit : ∀ k, 0 ≤ w k ∧ w k ≤ 1 := fun k => fixedWindow_re_mem_unit _
  -- Step 1: Lower bound on `∑ k ∈ roughSet, w k`
  set lL := rosserArithmeticWeight Q_large D_lo false
  set lU := rosserArithmeticWeight Q_large D_lo true
  set c_lo := presievedLower sL sU lL lU
  have hDlo_ge2 : 2 ≤ D_lo := hD2
  have hDlo_le_N : D_lo ≤ N_dyad := by
    have h : (x:ℝ)^conicTheta ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [conicTheta] : conicTheta ≤ 1)).trans_eq (Real.rpow_one _)
    exact (Nat.ceil_le.mpr h).trans ((Nat.le_self_pow (by decide) x).trans hN_ge_x2)
  set M := conicMarkers x
  set Pmax := ⌊(x:ℝ)^conicGamma⌋₊
  set S := Pmax*U
  have hmP (p : ℕ) (hp : p ∈ M) : p.Prime ∧ Odd p ∧ p ≤ Pmax := by
    obtain ⟨hr,hpr,hp2,_⟩ := Finset.mem_filter.mp hp
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),(Finset.mem_Ioc.mp hr).2⟩
  have hMdis : Disjoint M (P_small ∪ Q_large) := by
    rw [hPQ_union]
    apply Finset.disjoint_left.mpr
    intro p hp hs
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have h3 : z ≤ ⌊(x:ℝ)^conicBeta⌋₊ := Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [conicAlpha,conicBeta]))
    omega
  have hS_A : S ≤ A := by
    have h1 : (S:ℝ) ≤ (x:ℝ)^(1/200:ℝ)*(x:ℝ)^richertBeta := by
      rw [Nat.cast_mul,mul_comm]
      exact mul_le_mul (Nat.floor_le (by positivity))
        ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1
          (by norm_num [conicGamma,richertBeta]))) (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast h1.trans huB_A
  have hDle : (D_lo:ℝ) ≤ 2*(x:ℝ)^conicTheta := by
    have h := Real.one_le_rpow hx1 (show 0 ≤ conicTheta by norm_num [conicTheta])
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (x:ℝ)^conicTheta),h]
  have hlevel : S*(2^(R_rosser+2)*D_lo) ≤ A*B := by
    have hR : ((S*(2^(R_rosser+2)*D_lo):ℕ):ℝ) ≤ ((A*B:ℕ):ℝ) := by
      dsimp only [S]; push_cast
      calc (Pmax:ℝ) * U * (2 ^ (R_rosser+2) * D_lo)
          ≤ (x:ℝ)^conicGamma * (x:ℝ)^(1/200:ℝ) * (2 ^ (R_rosser+2) * (2 * (x:ℝ)^conicTheta)) := by
            gcongr
            · exact Nat.floor_le (by positivity)
            · exact Nat.floor_le (by positivity)
        _ = 2 ^ (R_rosser+2) * ((x:ℝ)^conicGamma * (x:ℝ)^(1/200:ℝ) * (x:ℝ)^conicTheta) * 2 := by ring
        _ = 2 ^ (R_rosser+2) * (x:ℝ)^(12083/10000:ℝ) * 2 := by
            rw [← Real.rpow_add hx0,← Real.rpow_add hx0]; congr 3; norm_num [conicGamma,conicTheta]
        _ ≤ _ := hLev_AB
    exact_mod_cast hR
  have hlevel' : Pmax*(U*D_lo) ≤ A*B := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left S (Nat.le_mul_of_pos_left D_lo (by positivity))).trans hlevel
  have hhead_x := Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num [conicAlpha,conicTheta] : 2*conicAlpha ≤ conicTheta)
  have hQ_N : ∀ p ∈ Q_large, p.Prime ∧ (N_dyad : ℝ) ^ b_rosser ≤ (p : ℝ) ∧ p ≤ N_dyad := fun p hp => by
    have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    refine ⟨(hQ_hp p hp).1, hb_z0.trans (by exact_mod_cast hpI.1), ?_⟩
    have hz_le_x : z ≤ x := by
      have : (z : ℝ) ≤ (x : ℝ) := (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [conicAlpha])).trans_eq (Real.rpow_one _))
      exact_mod_cast this
    exact (hpI.2.le.trans hz_le_x).trans ((Nat.le_self_pow (by decide) x).trans hN_ge_x2)
  have hQ_head : ∀ p ∈ Q_large, p ^ 2 ≤ D_lo := fun p hp => by
    have hp_lt : (p : ℝ) ≤ (x : ℝ) ^ conicAlpha :=
      (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.le).trans (Nat.floor_le (by positivity))
    have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ conicTheta := by
      rw [Nat.cast_pow]
      calc (p : ℝ) ^ 2 ≤ ((x : ℝ) ^ conicAlpha) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_lt 2
        _ = (x : ℝ) ^ (2 * conicAlpha) := by rw [← Real.rpow_natCast ((x : ℝ) ^ conicAlpha) 2, ← Real.rpow_mul hx0.le, mul_comm]; push_cast; rfl
        _ ≤ (x : ℝ) ^ conicTheta := hhead_x
    exact_mod_cast hp2.trans (Nat.le_ceil _)
  have hRosPS (side : Bool) : HasPrimeSupport Q_large (rosserArithmeticWeight Q_large D_lo side) :=
    fun _ h => (rosserArithmeticWeight_support Q_large D_lo side hQ_odd h).2.2.2
  have hRosSupp (side : Bool) (n : ℕ) (hn : ¬(Odd n ∧ n ≤ D_lo)) :
      rosserArithmeticWeight Q_large D_lo side n = 0 := by
    by_contra h
    exact hn ⟨(rosserArithmeticWeight_support Q_large D_lo side hQ_odd h).2.1,
      (rosserArithmeticWeight_support Q_large D_lo side hQ_odd h).2.2.1.le⟩
  have hcs : ∀ n, ¬(Odd n ∧ n ≤ U*D_lo) → c_lo n = 0 := fun n hn =>
    (presievedRosser_support sL sU lL lU le_rfl (fun m hm => (hs_supp m hm).1)
      (fun m hm => (hs_supp m hm).2) (hRosSupp false) (hRosSupp true) n hn).1
  have hcps := conic_support_lower hsL_ps hsU_ps (hRosPS false) (hRosPS true)
  have hmps := primeBinIndicator_hasPrimeSupport (fun p hp => (hmP p hp).1)
  have hcop (a b : ℕ) (ha : primeBinIndicator M a ≠ 0) (hb : c_lo b ≠ 0) :
      a.Coprime b := coprime_of_disjoint_prime_support hMdis hmps hcps ha hb
  set cf := primeBinIndicator M * c_lo
  have hwSum := weighted_divisorSum_eq_main_add_error hxpos hxev cf
    (conic_odd_support_mul hlevel' (conic_marker_support hmP) hcs)
  have hpoint : (∑ k ∈ Ioc (x/2) x, w k * divisorSum cf (Fq k)) ≤ markedTally x := by
    apply Finset.sum_le_sum
    intro k hk
    have hrough := (presievedRosser_pointwise hPQ_disj sL sU lL lU hsL_ps hsU_ps
      (hRosPS false) (hRosPS true) (Fq_pos k).ne' (hs_pt _ (Fq_pos k).ne')
      (rosser_divisor_sum_sandwich Q_large D_lo (Fq_pos k).ne' (fun p h => (hQ_hp p h).1)
        (fun p h => lt_of_lt_of_le (by have := (hQ_hp p h).2.1; nlinarith) (hQ_head p h)) (by omega))).1
    rw [hrough_ind k hk] at hrough
    have hmark : divisorSum (primeBinIndicator M) (Fq k) =
        ((M.filter (· ∣ Fq k)).card:ℝ) := by
      rw [primeBinIndicator_divisorSum (fun p hp => (hmP p hp).1) (Fq_pos k).ne',← Finset.sum_filter]
      simp
    rw [show divisorSum cf (Fq k) = _ from divisorSum_convolution_of_coprime hcop (Fq_pos k).ne',hmark]
    have hn : 0 ≤ ((M.filter (· ∣ Fq k)).card:ℝ) := by positivity
    by_cases hg : ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p
    · have hmem : k ∈ roughSet := mem_filter.mpr ⟨hk,hg⟩
      rw [ite_eq_left hmem] at hrough
      rw [ite_eq_left hg]
      apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn hrough) (hw_unit k).1).trans
      exact mul_le_of_le_one_left hn (hw_unit k).2
    · have hmem : k ∉ roughSet := fun h => hg (mem_filter.mp h).2
      rw [ite_eq_right hmem] at hrough
      rw [ite_eq_right hg]
      exact mul_nonpos_of_nonneg_of_nonpos (hw_unit k).1 (mul_nonpos_of_nonneg_of_nonpos hn hrough)
  have hmass_lo := (presievedRosser_quadEvenMass hPQ_disj sL sU lL lU hsL_ps hsU_ps
    (hRosPS false) (hRosPS true) (le_refl (U*D_lo))
    (fun m hm => (hs_supp m hm).1) (fun m hm => (hs_supp m hm).2) (hRosSupp false) (hRosSupp true)).1
  have hcut_lo : ∀ p ∈ Q_large, p < ⌈(D_lo : ℝ) ^ (1 / (8030 / 4001 : ℝ))⌉₊ := fun p hp => by
    have hpz : p < z := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
    have hz_le : z ≤ ⌈(D_lo : ℝ) ^ (1 / (8030 / 4001 : ℝ))⌉₊ := by
      have h1 : (z : ℝ) ≤ (x : ℝ) ^ conicAlpha := Nat.floor_le (by positivity)
      have h2 : (x : ℝ) ^ conicAlpha = ((x : ℝ) ^ conicTheta) ^ (1 / (8030 / 4001 : ℝ)) := by
        rw [← Real.rpow_mul hx0.le]; congr 1; norm_num [conicAlpha, conicTheta]
      have h3 : ((x : ℝ) ^ conicTheta) ^ (1 / (8030 / 4001 : ℝ)) ≤ (D_lo : ℝ) ^ (1 / (8030 / 4001 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by norm_num)
      exact_mod_cast (h1.trans (h2.le.trans h3)).trans (Nat.le_ceil _)
    exact hpz.trans_le hz_le
  have hbL := hRLo_x Q_large hQ_hp hcut_lo
  have hcut_lo3 : ∀ p ∈ Q_large, p < ⌈(D_lo : ℝ) ^ (1 / (2 : ℝ))⌉₊ := fun p hp => by
    have hpz : p < z := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
    have hz_le : z ≤ ⌈(D_lo : ℝ) ^ (1 / (2 : ℝ))⌉₊ := by
      have h1 : (z : ℝ) ≤ (x : ℝ) ^ conicAlpha := Nat.floor_le (by positivity)
      have h2 : (x : ℝ) ^ conicAlpha ≤ ((x : ℝ) ^ conicTheta) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hx0.le]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [conicAlpha, conicTheta])
      have h3 : ((x : ℝ) ^ conicTheta) ^ (1 / (2 : ℝ)) ≤ (D_lo : ℝ) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by norm_num)
      exact_mod_cast (h1.trans (h2.trans h3)).trans (Nat.le_ceil _)
    exact hpz.trans_le hz_le
  have hbU := hRUp_x 2 (by norm_num) (by norm_num) Q_large hQ_hp hcut_lo3
  have hf_val : suzukiLowerSieveAmplitude * (3/1000) < suzukiContinuousLowerFactor (8030/4001) := by
    rw [suzuki_lower_first_interval (by norm_num) (by norm_num),mul_div_assoc]
    apply mul_lt_mul_of_pos_left _ hApos
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((8030/4001 - 1 : ℝ))⁻¹)
    rw [Real.log_inv] at hh
    linarith only [hh]
  have hF_val : suzukiContinuousUpperFactor 2 + ε_up ≤ suzukiLowerSieveAmplitude := by
    rw [suzuki_upper_first_interval (by norm_num) (by norm_num)]
    dsimp [ε_up]; linarith only [hApos]
  have hVP_nn : 0 ≤ quadEvenProduct P_small := Finset.prod_nonneg fun p h => by
    have hp := (Finset.mem_filter.mp h).2
    linarith only [quadEvenDensity_prime_le_two_fifths hp.1 hp.2.1]
  have hVQ_nn : 0 ≤ quadEvenProduct Q_large := Finset.prod_nonneg fun p h => by
    linarith only [quadEvenDensity_prime_le_two_fifths (hQ_hp p h).1 (hQ_hp p h).2.1]
  have hexp_eb : Real.exp ε_brun ≤ 1 + 1 / 5000 := by
    have h1 := Real.add_one_le_exp (-ε_brun)
    have h2 : 1 - ε_brun ≤ Real.exp (-ε_brun) := by linarith only [h1]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ε_brun).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    dsimp [ε_brun] at h3 ⊢; linarith only [h3]
  have hdens_lo := (presievedRosser_density_bounds hVP_nn hVQ_nn
    (show 0 ≤ suzukiLowerSieveAmplitude * (2 / 1000) by positivity) hApos.le
    hs_aL hs_aU hs_V hs_LU
    (le_trans (mul_le_mul_of_nonneg_left (by dsimp [ε_lo]; linarith only [hf_val, hApos]) hVQ_nn) hbL)
    (hbU.trans (mul_le_mul_of_nonneg_left hF_val hVQ_nn))).1
  rw [← hmass_lo, ← hV_split] at hdens_lo
  have hmass_lo_bd : quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (1 / 1000) ≤
      quadEvenMass (U * D_lo) c_lo := by
    refine (mul_le_mul_of_nonneg_left ?_ hVz_pos.le).trans (hdens_lo.trans_eq rfl) |> fun h => by
      rw [mul_assoc]; exact h
    have herr_eb : Real.exp ε_brun - 1 + ε_brun * Real.exp ε_brun ≤ 1 / 1000 := by
      dsimp [ε_brun]; linarith only [hexp_eb]
    nlinarith only [herr_eb, hApos]
  have hcMass : quadEvenMass (A*B) cf = (∑ p ∈ M, quadEvenDensity p)* quadEvenMass (U*D_lo) c_lo := by
    change quadEvenMass (A*B) (primeBinIndicator M * c_lo) = _
    rw [quadEvenMass_convolution hlevel' (conic_marker_support hmP) hcs hcop,primeBinIndicator_quadEvenMass hmP]
  have hMass : (1/10000:ℝ)*(cV/Real.log (x:ℝ)*suzukiLowerSieveAmplitude*(1/1000)) ≤ quadEvenMass (A*B) cf := by
    rw [hcMass]
    have hlog := Real.log_pos (by exact_mod_cast (show 1<x by omega) : (1:ℝ)<x)
    exact mul_le_mul hmarker_mass ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hVz_ge hApos.le) (by norm_num)).trans hmass_lo_bd)
      (by positivity) (hmarker_mass.trans' (by norm_num))
  let halfDiff : ArithmeticFunction ℝ := ⟨fun n => (sL n - sU n) / 2, by simp⟩
  have hHalf (n : ℕ) : |halfDiff n| ≤ 1 := by
    change |(sL n-sU n)/2| ≤ 1
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (sL n) (sU n),(hs_abs n).1,(hs_abs n).2]
  have hhs (n : ℕ) (hn : ¬(Odd n ∧ n ≤ U)) : halfDiff n = 0 := by
    change (sL n - sU n)/2 = 0
    rw [(hs_supp n hn).1,(hs_supp n hn).2]; norm_num
  let m := primeBinIndicator M
  have hexp1 := seeded_rosser_real_split (N := N_dyad) (D := D_lo) (R := R_rosser) (A := A) (B := B)
    (u := S) (J := 1) hb_pos hDlo_ge2 hDlo_le_N hR_ceil false Q_large hQ_N (fun _ => hQ_head)
    hlevel (m*sU) (Ioc 0 (A*B)) hS_A hB1
    (fun n hn => conic_odd_support_mul le_rfl (conic_marker_support hmP) (fun i hi => (hs_supp i hi).2) n (fun h => by omega))
    (conic_seed_bound M sU (fun i => (hs_abs i).2))
  have hexp2 := seeded_rosser_real_split (N := N_dyad) (D := D_lo) (R := R_rosser) (A := A) (B := B)
    (u := S) (J := 1) hb_pos hDlo_ge2 hDlo_le_N hR_ceil true Q_large hQ_N (fun h => by cases h)
    hlevel (m*halfDiff) (Ioc 0 (A*B)) hS_A hB1
    (fun n hn => conic_odd_support_mul le_rfl (conic_marker_support hmP) hhs n (fun h => by omega))
    (conic_seed_bound M halfDiff hHalf)
  have HD : sL-sU = 2 • halfDiff := by
    ext d; change sL d-sU d = (2:ℕ) • ((sL d-sU d)/2); rw [two_nsmul]; ring
  have hxs := hexp2.scale 2
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at hxs
  have hexp := hexp1.add hxs
  have hcost : (∑ r : Fin (R_rosser+1), rosserExpansionCost N_dyad r.val) +
      2*(∑ r : Fin (R_rosser+1), rosserExpansionCost N_dyad r.val) ≤
      3*(Ccost+1)*(1+(Nat.log 2 (x^2)+1:ℝ))^((R_rosser+1)^2) := by
    have hn : 0 ≤ (1+(Nat.log 2 (x^2)+1:ℝ))^((R_rosser+1)^2) := by positivity
    nlinarith only [hCost_bd,hn]
  have hbilCF := (hexp.cost_mono hcost).congr (c' := (↑cf : ℕ → ℝ)) (by
    intro n _
    change (m*(sU*lL + (sL-sU)*lU)) n = ((m*sU)*lL) n + 2* ((m*halfDiff)*lU) n
    rw [HD, two_nsmul,add_mul,mul_add,mul_add,← mul_assoc,← mul_assoc]
    simp only [add_apply]; ring)
  have herr := hBil_x (↑cf : ℕ → ℝ) _ (by positivity) hbilCF
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hI := fixedIntegral_bounds.1
  have hwin : (0:ℝ) ≤ fixedIntegral*x/2 := by positivity
  have hmain : 2*(c₀ * (x:ℝ) /Real.log x) ≤ (fixedIntegral*x/2)*quadEvenMass (A*B) cf := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hMass hwin)
    dsimp only [c₀]
    field_simp
    linarith only [hI]
  have hE : (3*(Ccost+1)*(1+(Nat.log 2 (x^2)+1:ℝ))^((R_rosser+1)^2))*(x:ℝ)^(1-1/20000:ℝ) ≤
      c₀*(x:ℝ)/Real.log x := by
    apply le_trans _ hErr_tot
    have hp : 0 ≤ (Ccost+1)*(1+(Nat.log 2 (x^2)+1:ℝ))^((R_rosser+1)^2)*(x:ℝ)^(1-1/20000:ℝ) := by positivity
    have ht : 0 ≤ (x:ℝ) / ((⌊(x:ℝ)^richertAlpha⌋₊ - 1 : ℕ):ℝ) + (x:ℝ)^(2/3:ℝ) := by positivity
    linarith only [ht,hp]
  change (∑ k ∈ Ioc (x/2) x, w k * divisorSum cf (Fq k)) = _ at hwSum
  linarith only [hpoint,hwSum,hmain,neg_le_of_abs_le herr,hE]

end
end Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux
