import Conjectures.TwinPrimes.ChenAllRangeGrh.EngineE

namespace MidZoneSwCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto SwitchedSourceAndSieveProto SwitchedPrincipalAssemblyProto
open SwitchedMasterGlueProto SwitchedPrincipalBridgeProto SwitchedCertCoreProto SwitchedLinearCheckProto
open Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open MidZoneAnalytic MidZoneOrdCell MidZoneSwCell MidZoneNatLib MidZoneStreamCheck MidZoneOrdCheck
open scoped Classical
private theorem coprime_M19_of_prime_gt_19 {q : ℕ} (hq : q.Prime) (h19 : 19 < q) :
    q.Coprime M19 := by
  have hM : M19 = 3 * 5 * 7 * 11 * 13 * 17 * 19 := by decide
  rw [hM]
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;>
  exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
private theorem evalFamNonprinNat12_alg
    {x step16 lo16 hi16 K_sw m0 d0 m1 d1 Vz_lb facNum facDen qExp64 q0_12 q1hat_12 P0_12 P1_12 e0_12 e1_12 : ℕ}
    {P0R P1R term : ℝ}
    (hS12 : (0 : ℝ) < (S12 : ℝ)) (hS : (0 : ℝ) < (S : ℝ))
    (hx : 0 < x) (hfd : 0 < facDen) (hVp : 0 < Vz_lb)
    (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi16 : ℝ) / 16)
    (hP0_nn : 0 ≤ P0R) (hP1_nn : 0 ≤ P1R)
    (hP0_le : P0R ≤ (P0_12 : ℝ) / (S12 : ℝ))
    (hP1_le : P1R ≤ (P1_12 : ℝ) / (S12 : ℝ))
    (he0_le : Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)) * Real.exp (-(lo16 : ℝ) / 32) ≤ (e0_12 : ℝ) / (S12 : ℝ))
    (he1_le : Real.exp ((qExp64 : ℝ) / 64) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)) * Real.exp (-(lo16 : ℝ) / 32) ≤
      (e1_12 : ℝ) / (S12 : ℝ))
    (hbase : term ≤ (Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) *
      (((q0_12 : ℝ) / (S12 : ℝ)) * (P0R * (((m0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16))) +
        P1R * ((step16 : ℝ) / 16) * (((d0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)))) +
      (((q1hat_12 : ℝ) / (S12 : ℝ)) * Real.exp ((qExp64 : ℝ) / 64)) *
        (P0R * (((m1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32))) +
        P1R * ((step16 : ℝ) / 16) * (((d1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)))))) :
    let M0_12 := divCeil (m0 * S12) S
    let hL0_12 := divCeil (step16 * d0 * S12) (16 * S)
    let b0_12 := divCeil (P0_12 * M0_12 + P1_12 * hL0_12) S12
    let t0_12 := divCeil (divCeil (q0_12 * b0_12) S12 * e0_12) S12
    let M1_12 := divCeil (m1 * S12) S
    let hL1_12 := divCeil (step16 * d1 * S12) (16 * S)
    let b1_12 := divCeil (P0_12 * M1_12 + P1_12 * hL1_12) S12
    let t1_12 := divCeil (divCeil (q1hat_12 * b1_12) S12 * e1_12) S12
    ((facNum : ℝ) / (facDen : ℝ)) * term ≤
      ((divCeil (facNum * 955 * hi16 * (t0_12 + t1_12) * S12) (facDen * 16000 * Vz_lb) : ℕ) : ℝ) / (S12 : ℝ) *
        (((x : ℝ) / 6) * ((Vz_lb : ℝ) / (S12 : ℝ))) := by
  intro M0_12 hL0_12 b0_12 t0_12 M1_12 hL1_12 b1_12 t1_12
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hsq_div : Real.sqrt (x : ℝ) / ((x : ℝ) / 6) ≤ 6 * Real.exp (-(lo16 : ℝ) / 32) := by
    have hsq_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxR
    have hexp_x : Real.exp ((lo16 : ℝ) / 16) ≤ (x : ℝ) := (Real.le_log_iff_exp_le hxR).mp hlo
    have hsq_ge : Real.exp ((lo16 : ℝ) / 32) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (Real.exp_pos _).le hxR.le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * ((lo16 : ℝ) / 32) = (lo16 : ℝ) / 16 := by push_cast; ring
      rw [this]; exact hexp_x
    have h1 : Real.sqrt (x : ℝ) / ((x : ℝ) / 6) = 6 / Real.sqrt (x : ℝ) := by
      rw [div_div_eq_mul_div, div_eq_div_iff hxR.ne' hsq_pos.ne']
      calc Real.sqrt (x : ℝ) * 6 * Real.sqrt (x : ℝ)
          = 6 * (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) := by ring
        _ = 6 * (x : ℝ) := by rw [Real.mul_self_sqrt hxR.le]
    rw [h1, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hsq_ge
  have hpi_le : (6 : ℝ) / (2 * Real.pi) ≤ 955 / 1000 := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm_ceil : ∀ n : ℕ, (n : ℝ) / (S : ℝ) ≤ (divCeil (n * S12) S : ℝ) / (S12 : ℝ) := fun n => by
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := n * S12) (b := S) S_pos) hS12.le
    exact (le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc
  have hl_ceil : ∀ n : ℕ, ((step16 : ℝ) / 16) * ((n : ℝ) / (S : ℝ)) ≤ (divCeil (step16 * n * S12) (16 * S) : ℝ) / (S12 : ℝ) := fun n => by
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := step16 * n * S12) (b := 16 * S) (Nat.mul_pos (by decide) S_pos)) hS12.le
    exact (le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc
  have hb0 : P0R * ((m0 : ℝ) / (S : ℝ)) + P1R * ((step16 : ℝ) / 16) * ((d0 : ℝ) / (S : ℝ)) ≤ (b0_12 : ℝ) / (S12 : ℝ) := by
    have h1 := mul_le_mul hP0_le (hm_ceil m0) (by positivity) (by positivity)
    have h2 := mul_le_mul hP1_le (hl_ceil d0) (by positivity) (by positivity)
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := P0_12 * M0_12 + P1_12 * hL0_12) (b := S12) (by unfold S12; omega)) hS12.le
    refine (by linarith [show P1R * ((step16 : ℝ) / 16) * ((d0 : ℝ) / (S : ℝ)) = P1R * (((step16 : ℝ) / 16) * ((d0 : ℝ) / (S : ℝ))) by ring] :
      P0R * ((m0 : ℝ) / (S : ℝ)) + P1R * ((step16 : ℝ) / 16) * ((d0 : ℝ) / (S : ℝ)) ≤
        ((P0_12 : ℝ) / (S12 : ℝ)) * ((M0_12 : ℝ) / (S12 : ℝ)) + ((P1_12 : ℝ) / (S12 : ℝ)) * ((hL0_12 : ℝ) / (S12 : ℝ))).trans ?_
    exact (le_of_eq (by push_cast; ring)).trans hc
  have hb1 : P0R * ((m1 : ℝ) / (S : ℝ)) + P1R * ((step16 : ℝ) / 16) * ((d1 : ℝ) / (S : ℝ)) ≤ (b1_12 : ℝ) / (S12 : ℝ) := by
    have h1 := mul_le_mul hP0_le (hm_ceil m1) (by positivity) (by positivity)
    have h2 := mul_le_mul hP1_le (hl_ceil d1) (by positivity) (by positivity)
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := P0_12 * M1_12 + P1_12 * hL1_12) (b := S12) (by unfold S12; omega)) hS12.le
    refine (by linarith [show P1R * ((step16 : ℝ) / 16) * ((d1 : ℝ) / (S : ℝ)) = P1R * (((step16 : ℝ) / 16) * ((d1 : ℝ) / (S : ℝ))) by ring] :
      P0R * ((m1 : ℝ) / (S : ℝ)) + P1R * ((step16 : ℝ) / 16) * ((d1 : ℝ) / (S : ℝ)) ≤
        ((P0_12 : ℝ) / (S12 : ℝ)) * ((M1_12 : ℝ) / (S12 : ℝ)) + ((P1_12 : ℝ) / (S12 : ℝ)) * ((hL1_12 : ℝ) / (S12 : ℝ))).trans ?_
    exact (le_of_eq (by push_cast; ring)).trans hc
  set A0 : ℝ := ((q0_12 : ℝ) / (S12 : ℝ)) * (P0R * (((m0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16))) +
    P1R * ((step16 : ℝ) / 16) * (((d0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16))))
  set A1 : ℝ := (((q1hat_12 : ℝ) / (S12 : ℝ)) * Real.exp ((qExp64 : ℝ) / 64)) *
    (P0R * (((m1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32))) +
      P1R * ((step16 : ℝ) / 16) * (((d1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32))))
  have hA0_nn : 0 ≤ A0 := by dsimp only [A0]; positivity
  have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
  have ht0 : A0 * Real.exp (-(lo16 : ℝ) / 32) ≤ (t0_12 : ℝ) / (S12 : ℝ) := by
    have hrew : A0 * Real.exp (-(lo16 : ℝ) / 32) =
        (((q0_12 : ℝ) / (S12 : ℝ)) * (P0R * ((m0 : ℝ) / (S : ℝ)) + P1R * ((step16 : ℝ) / 16) * ((d0 : ℝ) / (S : ℝ)))) *
          (Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)) * Real.exp (-(lo16 : ℝ) / 32)) := by dsimp only [A0]; ring
    rw [hrew]
    have h1 := mul12_ceil_le (na := q0_12) (nb := b0_12) (by positivity) (by positivity) le_rfl hb0
    exact mul12_ceil_le (na := divCeil (q0_12 * b0_12) S12) (nb := e0_12) (by positivity) (by positivity) h1 he0_le
  have ht1 : A1 * Real.exp (-(lo16 : ℝ) / 32) ≤ (t1_12 : ℝ) / (S12 : ℝ) := by
    have hrew : A1 * Real.exp (-(lo16 : ℝ) / 32) =
        (((q1hat_12 : ℝ) / (S12 : ℝ)) * (P0R * ((m1 : ℝ) / (S : ℝ)) + P1R * ((step16 : ℝ) / 16) * ((d1 : ℝ) / (S : ℝ)))) *
          (Real.exp ((qExp64 : ℝ) / 64) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)) * Real.exp (-(lo16 : ℝ) / 32)) := by dsimp only [A1]; ring
    rw [hrew]
    have h1 := mul12_ceil_le (na := q1hat_12) (nb := b1_12) (by positivity) (by positivity) le_rfl hb1
    exact mul12_ceil_le (na := divCeil (q1hat_12 * b1_12) S12) (nb := e1_12) (by positivity) (by positivity) h1 he1_le
  have hWV_pos : (0 : ℝ) < ((x : ℝ) / 6) * ((Vz_lb : ℝ) / (S12 : ℝ)) := by positivity
  rw [← div_le_iff₀ hWV_pos]
  have hfac_nn : 0 ≤ (facNum : ℝ) / (facDen : ℝ) := by positivity
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hfac_nn) hWV_pos.le
  refine h1.trans ?_
  have hKpf_ratio : (Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) / ((x : ℝ) / 6) ≤
      ((955 : ℝ) / 16000) * (hi16 : ℝ) * Real.exp (-(lo16 : ℝ) / 32) := by
    have hrew : (Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) / ((x : ℝ) / 6) =
        (1 / (2 * Real.pi)) * Real.log (x : ℝ) * (Real.sqrt (x : ℝ) / ((x : ℝ) / 6)) := by ring
    rw [hrew]
    have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)))
      hsq_div (by positivity) (by positivity)
    refine h2.trans ?_
    have h3 : (1 / (2 * Real.pi)) * ((hi16 : ℝ) / 16) * (6 * Real.exp (-(lo16 : ℝ) / 32)) =
        ((6 : ℝ) / (2 * Real.pi)) * (((hi16 : ℝ) / 16) * Real.exp (-(lo16 : ℝ) / 32)) := by ring
    rw [h3]
    exact (mul_le_mul_of_nonneg_right hpi_le (by positivity)).trans_eq (by ring)
  have hbr_nn : 0 ≤ A0 + A1 := add_nonneg hA0_nn hA1_nn
  have hVposR : (0 : ℝ) < (Vz_lb : ℝ) / (S12 : ℝ) := div_pos (by exact_mod_cast hVp) hS12
  have hrew2 : (facNum : ℝ) / (facDen : ℝ) * ((Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) * (A0 + A1)) /
        (((x : ℝ) / 6) * ((Vz_lb : ℝ) / (S12 : ℝ))) =
      ((facNum : ℝ) / (facDen : ℝ)) * (((Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) / ((x : ℝ) / 6)) * (A0 + A1)) /
        ((Vz_lb : ℝ) / (S12 : ℝ)) := by ring
  rw [hrew2]
  have hnum_le : ((Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) / ((x : ℝ) / 6)) * (A0 + A1) ≤
      ((955 : ℝ) / 16000) * (hi16 : ℝ) * (((t0_12 + t1_12 : ℕ) : ℝ) / (S12 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hKpf_ratio hbr_nn
    refine hm.trans ?_
    have hdist : ((955 : ℝ) / 16000) * (hi16 : ℝ) * Real.exp (-(lo16 : ℝ) / 32) * (A0 + A1) =
        ((955 : ℝ) / 16000) * (hi16 : ℝ) * (A0 * Real.exp (-(lo16 : ℝ) / 32) + A1 * Real.exp (-(lo16 : ℝ) / 32)) := by ring
    rw [hdist, Nat.cast_add, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add ht0 ht1) (by positivity)
  have hstep2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le hfac_nn) hVposR.le
  refine hstep2.trans ?_
  have hc := div_le_div_of_nonneg_right
    (divCeil_sound (a := facNum * 955 * hi16 * (t0_12 + t1_12) * S12) (b := facDen * 16000 * Vz_lb)
      (Nat.mul_pos (Nat.mul_pos hfd (by omega)) hVp)) hS12.le
  refine (le_of_eq ?_).trans hc
  have hfdR : (0 : ℝ) < (facDen : ℝ) := by exact_mod_cast hfd
  have hVpR : (0 : ℝ) < (Vz_lb : ℝ) := by exact_mod_cast hVp
  push_cast; field_simp [hS12.ne', hfdR.ne', hVpR.ne']
private theorem even_LFunction_logDeriv_pole_at_zero_local {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine)
    (heven : ψ (-1) = 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ s in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
        deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
          (1 : ℂ) / (s - 0) + g s := by
  obtain ⟨g0, hg0, hev⟩ :=
    BuchstabSwitchingK2.FiniteSlabs.ordQuad_LFunction_pole_at_zero_even ψ hprim hψ hPrimLine heven
      (x := 1) one_pos
  refine ⟨fun s => (s + 3) / 2 - (s + 1) * (s + 2) * g0 s, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun s : ℂ => (s + 3) / 2) 0 :=
      (analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero
    have h2 : AnalyticAt ℂ (fun s : ℂ => (s + 1) * (s + 2) * g0 s) 0 :=
      ((analyticAt_id.add analyticAt_const).mul (analyticAt_id.add analyticAt_const)).mul hg0
    exact h1.sub h2
  · have hU : IsOpen ({s : ℂ | s + 1 ≠ 0} ∩ {s : ℂ | s + 2 ≠ 0}) :=
      (isOpen_ne.preimage (continuous_id.add continuous_const)).inter
        (isOpen_ne.preimage (continuous_id.add continuous_const))
    have hmem : (0 : ℂ) ∈ {s : ℂ | s + 1 ≠ 0} ∩ {s : ℂ | s + 2 ≠ 0} := by
      constructor <;> norm_num
    filter_upwards [hev, nhdsWithin_le_nhds (hU.mem_nhds hmem), self_mem_nhdsWithin] with s hs ⟨hs1, hs2⟩ hs0
    have hs0' : s ≠ 0 := hs0
    have hW : BuchstabSwitchingK2.FiniteSlabs.ordQuadWeight 1 s = 1 / ((s + 1) * (s + 2)) := by
      unfold BuchstabSwitchingK2.FiniteSlabs.ordQuadWeight BuchstabSwitchingK2.FiniteSlabs.ordMellinQuad
      simp
    rw [hW] at hs
    have hmul := congrArg (fun z : ℂ => -((s + 1) * (s + 2)) * z) hs
    have hL : -((s + 1) * (s + 2)) *
        (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s) *
          (1 / ((s + 1) * (s + 2)))) =
        deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s := by
      have hne12 : (s + 1) * (s + 2) ≠ 0 := mul_ne_zero hs1 hs2
      calc -((s + 1) * (s + 2)) *
            (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s) *
              (1 / ((s + 1) * (s + 2))))
          = ((s + 1) * (s + 2)) * (1 / ((s + 1) * (s + 2))) *
              (deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s) := by ring
        _ = deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s := by
            rw [mul_one_div_cancel hne12, one_mul]
    have hR : -((s + 1) * (s + 2)) * (-(1 / 2 : ℂ) / (s - 0) + g0 s) =
        (1 : ℂ) / (s - 0) + ((s + 3) / 2 - (s + 1) * (s + 2) * g0 s) := by
      field_simp [hs0']; ring
    rw [hL, hR] at hmul; exact hmul
private theorem smoothPrimeSum_cs_eq_local {f : ℕ} [NeZero f] (lo a b hi t : ℝ) (ψ : DirichletCharacter ℂ f) :
    SwitchedContourProto.smoothPrimeSum lo a b hi t ψ =
    SwitchedSpectralCoreProto.smoothPrimeSum lo a b hi t ψ := by
  unfold SwitchedContourProto.smoothPrimeSum SwitchedSpectralCoreProto.smoothPrimeSum
  have hsub : Finset.Icc 2 ⌊Real.exp hi⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp hi⌋₊ :=
    Finset.Icc_subset_Icc (by decide) le_rfl
  have hbody : ∀ n : ℕ,
      ψ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((SwitchedContourProto.trapW lo a b hi (Real.log (n : ℝ)) / Real.log (n : ℝ) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      ψ n * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) *
        SwitchedSpectralCoreProto.trapW lo a b hi (Real.log (n : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) := fun n => by
    have htw : SwitchedContourProto.trapW lo a b hi (Real.log (n : ℝ)) =
        SwitchedSpectralCoreProto.trapW lo a b hi (Real.log (n : ℝ)) := rfl
    rw [htw]
    have hmul : (ArithmeticFunction.vonMangoldt n : ℝ) *
        (SwitchedSpectralCoreProto.trapW lo a b hi (Real.log (n : ℝ)) / Real.log (n : ℝ)) =
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) *
        SwitchedSpectralCoreProto.trapW lo a b hi (Real.log (n : ℝ)) := by ring
    rw [mul_assoc (ψ n), ← Complex.ofReal_mul, hmul]
  refine (Finset.sum_congr rfl fun n _ => hbody n).trans ?_
  symm
  refine Finset.sum_subset hsub fun n hn1 hn2 => ?_
  have h1 := Finset.mem_Icc.mp hn1
  have h2 : ¬ (2 ≤ n ∧ n ≤ ⌊Real.exp hi⌋₊) := fun h => hn2 (Finset.mem_Icc.mpr h)
  have hn_eq : n = 1 := by omega
  subst hn_eq
  simp [ArithmeticFunction.vonMangoldt_apply_one]
private theorem smoothPurePrimeSum_grh_exact_lin (hGRH : ChenMidRange.GRH)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {lo a b hi : ℚ} (h14 : 14 ≤ lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) (t : ℝ) :
    ‖SwitchedSpectralCoreProto.smoothPurePrimeSum (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) t ψ‖ ≤
      linA_exact (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) * (Real.log (f : ℝ) + Real.log (4 + |t|)) +
      linB_exact (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) := by
  have hPrimLine := grh_to_primLine hGRH
  have hRH := grh_to_riemannZeta_ne_zero hGRH
  have h14R : (14 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h14
  have h0R : (0 : ℝ) < (lo : ℝ) := by linarith
  have h1R : (lo : ℝ) < (a : ℝ) := by exact_mod_cast h1
  have h2R : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
  have h3R : (b : ℝ) < (hi : ℝ) := by exact_mod_cast h3
  have hI0_nn : 0 ≤ SwitchedSpectralCoreProto.trapI0 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) :=
    SwitchedSpectralCoreProto.trapI0_nonneg h0R h1R h2R h3R
  have hV2_nn : 0 ≤ SwitchedSpectralCoreProto.trapV2 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) :=
    SwitchedSpectralCoreProto.trapV2_nonneg h0R h1R h2R h3R
  have hPrimeDiff :=
    SwitchedSpectralCoreProto.smoothPurePrimeSum_sub_smoothPrimeSum_le
      (lo := (lo : ℝ)) (a := (a : ℝ)) (b := (b : ℝ)) (hi := (hi : ℝ)) (t := t) ψ
      h14R h1R h2R h3R (fun N1 N2 hN1 hN12 => SwitchedAbelPrimeProto.sum_vonMangoldt_div_mul_log_le hRH hN1 hN12)
  have hContour : ∀ ε : ℝ, 0 < ε → ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖SwitchedSpectralCoreProto.smoothPrimeSum (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) t ψ‖ ≤
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            SwitchedSpectralCoreProto.trapPieceEnv (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) |ρ.im - t|) +
        (if ψ (-1) = 1 then
            SwitchedSpectralCoreProto.trapI0 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) *
              Real.exp (-(1 / 2 : ℝ) * (lo : ℝ))
          else 0) +
        (1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * (lo : ℝ)) *
          ((Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) *
              (2 * (SwitchedSpectralCoreProto.trapI0 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) +
                SwitchedSpectralCoreProto.trapV2 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ))) +
           5 * (2 * (SwitchedSpectralCoreProto.trapI0 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) * Real.log 3 +
                3 * SwitchedSpectralCoreProto.trapV2 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ)))) + ε := by
    intro ε hε
    obtain ⟨S, hS, hbd⟩ := norm_smoothPrimeSum_le_zeroSum_explicit
      ψ hprim hψ hPrimLine (lo := (lo : ℝ)) (a := (a : ℝ)) (b := (b : ℝ)) (hi := (hi : ℝ)) (t := t)
      h0R h1R h2R h3R hε hI0_nn hV2_nn
      (E := SwitchedSpectralCoreProto.trapPieceEnv (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ))
      (fun s => SwitchedWindowProto.norm_smoothH_le_pieceEnv h0R h1R h2R h3R s)
      (fun τ hτ => SwitchedSpectralCoreProto.trapPieceEnv_le_V2_div_sq h0R h1R h2R h3R hτ)
      (fun τ _ => SwitchedSpectralCoreProto.trapPieceEnv_le_I0 τ)
      (fun M hM => BuchstabSwitchingK2.FiniteSlabs.horizontal_LFunction_neg_quarter_bound ψ hprim hψ hPrimLine hM)
      (fun hev => even_LFunction_logDeriv_pole_at_zero_local ψ hprim hψ hPrimLine hev)
    rw [smoothPrimeSum_cs_eq_local] at hbd
    refine ⟨S, hS, hbd.trans ?_⟩
    have hzero_le :
        (if ψ (-1) = 1 then
            ‖SwitchedContourProto.smoothH (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖
          else 0) ≤
        (if ψ (-1) = 1 then
            SwitchedSpectralCoreProto.trapI0 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) *
              Real.exp (-(1 / 2 : ℝ) * (lo : ℝ))
          else 0) := by
      split_ifs with hev
      · have hsh := SwitchedWindowProto.norm_smoothH_le_pieceEnv h0R h1R h2R h3R (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)
        have hre : (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) := by simp
        have hE_le : SwitchedWindowProto.trapPieceEnv (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ)
            ‖-(1 / 2 : ℂ) - (t : ℂ) * Complex.I‖ ≤
            SwitchedSpectralCoreProto.trapI0 (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ) :=
          SwitchedSpectralCoreProto.trapPieceEnv_le_I0 _
        have hmax : max (Real.exp ((-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re * (lo : ℝ)))
            (Real.exp ((-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re * (hi : ℝ))) =
            Real.exp (-(1 / 2 : ℝ) * (lo : ℝ)) := by
          rw [hre]; exact max_eq_left (Real.exp_le_exp.mpr (by nlinarith))
        rw [hmax] at hsh
        exact hsh.trans (mul_le_mul_of_nonneg_right hE_le (Real.exp_pos _).le)
      · exact le_rfl
    linarith
  have hT_info : (abelNodeAt 0).T = 0 ∧
      (∀ k < 40, (abelNodeAt k).T ≤ (abelNodeAt (k + 1)).T) ∧
      (8 : ℚ) ≤ (abelNodeAt 40).T := by
    refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    have hall : (List.range 40).all (fun k =>
        decide ((abelNodeAt k).T ≤ (abelNodeAt (k + 1)).T)) = true := by decide +kernel
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_range.mpr hk))
  exact SwitchedSpectralCoreProto.norm_smoothPurePrimeSum_le_linear
    ψ hprim hψ h14R h1R h2R h3R hPrimeDiff hContour
    (fun S hS u => SwitchedExplicitProto.hadamard_poisson_sigma_two ψ hprim hψ hPrimLine u S hS)
    40
    (fun k => ((abelNodeAt k).T : ℝ))
    (fun k => ((abelNodeAt k).cN : ℝ))
    (fun k => ((abelNodeAt k).bN : ℝ))
    (by rw [hT_info.1]; norm_num)
    (fun k hk => by exact_mod_cast hT_info.2.1 k hk)
    (by exact_mod_cast hT_info.2.2)
    (fun S _ hPois k hk => abelGrid41_zero_count S
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ))
      (fun t' T' hT' => SwitchedAbelPrimeProto.local_zero_count_pointwise S _ (fun _ _ => Nat.cast_nonneg _) hPois t' hT')
      (fun t' T' ext hT' hext hden =>
        SwitchedAbelPrimeProto.local_zero_count_integral S _ (fun _ _ => Nat.cast_nonneg _) hPois
          (fun t0 T0 ext0 γ hT0 hext0 hγ => by
            have hp := SwitchedWindowProto.poisson_integral_ge_of_mem (α := 3 / 2) (by norm_num) hT0 hext0 hγ
            simpa only [show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num] using hp)
          t' hT' hext hden)
      t k hk)
    (fun S _ hPois => SwitchedAbelPrimeProto.zero_tail_sum_le S _
      (SwitchedSpectralCoreProto.trapPieceEnv (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hPois hV2_nn (by exact_mod_cast hT_info.2.2)
      (fun τ hτ => SwitchedSpectralCoreProto.trapPieceEnv_le_V2_div_sq h0R h1R h2R h3R hτ) t)
    (fun S N tail hN htail => SwitchedWindowProto.abel_sum_le_grid S
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ))
      (fun ρ => |ρ.im - t|)
      (SwitchedSpectralCoreProto.trapPieceEnv (lo : ℝ) (a : ℝ) (b : ℝ) (hi : ℝ))
      40
      (fun k => ((abelNodeAt k).T : ℝ))
      N tail
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => abs_nonneg _)
      (fun u hu => SwitchedSpectralCoreProto.trapPieceEnv_nonneg h0R h1R h2R h3R hu)
      (SwitchedSpectralCoreProto.trapPieceEnv_antitone h0R h1R h2R h3R)
      (by rw [hT_info.1]; norm_num)
      (fun k hk => by exact_mod_cast hT_info.2.1 k hk)
      hN htail)
private theorem triple_family_grh_bound_smooth_exact (hGRH : ChenMidRange.GRH)
    {x d r : ℕ} [NeZero d] [NeZero r] (hx : 1 < x) (hd_odd : Odd d) (hd_sq : Squarefree d)
    (hrd : r ∣ d) (hr1 : 1 < r) {b : ℝ} (hb : 2 / 3 ≤ b)
    (F : SmoothTripleFam)
    {qLo qHi Hq : ℝ} (hq_width : qLo ≤ qHi)
    (hc0 : ∀ q ∈ F.Q_set, 0 ≤ F.c1 q) (hc1 : ∀ q ∈ F.Q_set, F.c1 q ≤ 1)
    (hQ_odd : ∀ q ∈ F.Q_set, Odd q ∧ qLo ≤ (q : ℝ) ∧ (q : ℝ) ≤ qHi ∧ q.Coprime r)
    (hQ_pos : ∀ q ∈ F.Q_set, 0 < q)
    (hHq : ∑ q ∈ F.Q_set, (1 / (q : ℝ)) ≤ Hq)
    {lo2 a2 b2 hi2 lo3 a3 b3 hi3 : ℚ}
    (hF2 : F.lo2 = (lo2 : ℝ) ∧ F.a2 = (a2 : ℝ) ∧ F.b2 = (b2 : ℝ) ∧ F.hi2 = (hi2 : ℝ))
    (hF3 : F.lo3 = (lo3 : ℝ) ∧ F.a3 = (a3 : ℝ) ∧ F.b3 = (b3 : ℝ) ∧ F.hi3 = (hi3 : ℝ))
    (h2_14 : 14 ≤ lo2) (h2_1 : lo2 < a2) (h2_2 : a2 ≤ b2) (h2_3 : b2 < hi2)
    (h3_14 : 14 ≤ lo3) (h3_1 : lo3 < a3) (h3_2 : a3 ≤ b3) (h3_3 : b3 < hi3)
    (hsm2 : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp (lo2 : ℝ))
    (hsm3 : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp (lo3 : ℝ))
    {A2 B2 A3 B3 : ℝ}
    (hA2_nn : 0 ≤ A2) (hB2_nn : 0 ≤ B2) (hA3_nn : 0 ≤ A3) (hB3_nn : 0 ≤ B3)
    (hA2_le : linA_exact (lo2 : ℝ) (a2 : ℝ) (b2 : ℝ) (hi2 : ℝ) ≤ A2)
    (hB2_le : linB_exact (lo2 : ℝ) (a2 : ℝ) (b2 : ℝ) (hi2 : ℝ) ≤ B2)
    (hA3_le : linA_exact (lo3 : ℝ) (a3 : ℝ) (b3 : ℝ) (hi3 : ℝ) ≤ A3)
    (hB3_le : linB_exact (lo3 : ℝ) (a3 : ℝ) (b3 : ℝ) (hi3 : ℝ) ≤ B3) :
    let C2 := A2 * Real.log (r : ℝ) + B2
    let C3 := A3 * Real.log (r : ℝ) + B3
    let qFac := ChenSections.SharedWindows.density r * Real.sqrt Hq +
      Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) *
        Real.sqrt (Hq * (qHi - qLo) / 2)
    ‖∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r,
      famTripleChar x d b (ChenSections.TailConductor.induce r d ξ) F‖ ≤
      (Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) * (r.totient : ℝ) * qFac *
        ((163 / 100 : ℝ) * (C2 * C3) + (343 / 100 : ℝ) * (A2 * C3 + C2 * A3) + (815 / 100 : ℝ) * (A2 * A3)) := by
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_natCast_nonneg r
  have hbd_prim : ∀ (lo a b' hi : ℚ) (h14 : 14 ≤ lo) (h1 : lo < a) (h2 : a ≤ b') (h3 : b' < hi)
      (hsm : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp (lo : ℝ))
      (A B : ℝ) (hA : linA_exact (lo : ℝ) (a : ℝ) (b' : ℝ) (hi : ℝ) ≤ A)
      (hB : linB_exact (lo : ℝ) (a : ℝ) (b' : ℝ) (hi : ℝ) ≤ B)
      (ξ : DirichletCharacter ℂ r) (hξ : ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r) (t : ℝ),
      ‖SwitchedSpectralCoreProto.smoothPurePrimeSum (lo : ℝ) (a : ℝ) (b' : ℝ) (hi : ℝ) t
        (ChenSections.TailConductor.induce r d ξ)‖ ≤
        A * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B := by
    intro lo a b' hi h14 h1 h2 h3 hsm A B hA hB ξ hξ t
    rw [smoothPurePrimeSum_induce_eq_of_smooth hrd ξ hsm]
    have hprim : ξ.IsPrimitive := (Finset.mem_filter.mp hξ).2
    have hξ_ne : ξ ≠ 1 := by
      intro h1eq; have hcond : ξ.conductor = r := hprim
      rw [h1eq, DirichletCharacter.conductor_one] at hcond; omega
    exact (smoothPurePrimeSum_grh_exact_lin hGRH ξ hprim hξ_ne h14 h1 h2 h3 t).trans
      (add_le_add (mul_le_mul_of_nonneg_right hA (add_nonneg hlogr_nn (Real.log_nonneg (by linarith [abs_nonneg t])))) hB)
  have hcore := SwitchedSpectralCoreProto.triple_family_primitive_conductor_bound
    hx hd_odd hd_sq hrd hr1 hb F.Q_set F.c1 hc0 hc1 hq_width hQ_odd hQ_pos hHq
    (by exact_mod_cast h2_1) (by exact_mod_cast h2_2) (by exact_mod_cast h2_3)
    (by exact_mod_cast h3_1) (by exact_mod_cast h3_2) (by exact_mod_cast h3_3)
    hA2_nn hB2_nn hA3_nn hB3_nn
    (hbd_prim lo2 a2 b2 hi2 h2_14 h2_1 h2_2 h2_3 hsm2 A2 B2 hA2_le hB2_le)
    (hbd_prim lo3 a3 b3 hi3 h3_14 h3_1 h3_2 h3_3 hsm3 A3 B3 hA3_le hB3_le)
    SwitchedMomentsProto.moment_M0_le
    SwitchedMomentsProto.moment_M1_le
    SwitchedMomentsProto.moment_M2_le
  have hterm_eq : ∀ ξ : DirichletCharacter ℂ r,
      famTripleChar x d b (ChenSections.TailConductor.induce r d ξ) F =
      ∑ q ∈ F.Q_set, ∑ p2 ∈ (Finset.Icc 2 ⌊Real.exp (hi2 : ℝ)⌋₊).filter Nat.Prime,
        ∑ p3 ∈ (Finset.Icc 2 ⌊Real.exp (hi3 : ℝ)⌋₊).filter Nat.Prime,
        (((F.c1 q * SwitchedSpectralCoreProto.trapW (lo2 : ℝ) (a2 : ℝ) (b2 : ℝ) (hi2 : ℝ) (Real.log (p2 : ℝ)) *
            SwitchedSpectralCoreProto.trapW (lo3 : ℝ) (a3 : ℝ) (b3 : ℝ) (hi3 : ℝ) (Real.log (p3 : ℝ)) *
            ChenMidRange.profile x b (q * p2 * p3)) : ℝ) : ℂ) *
          (star (ChenSections.TailConductor.induce r d ξ (2 : ZMod d)) *
            ChenSections.TailConductor.induce r d ξ ((q * p2 * p3 : ℕ) : ZMod d)) := fun ξ => by
    unfold famTripleChar SmoothTripleFam.P2 SmoothTripleFam.P3
    rw [hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2, hF3.1, hF3.2.1, hF3.2.2.1, hF3.2.2.2]; rfl
  simpa only [hterm_eq] using hcore
private theorem famTripleChar_filter_coprime_local {x d r : ℕ} [NeZero d] [NeZero r]
    (hrd : r ∣ d) (b : ℝ) (ξ : DirichletCharacter ℂ r) (F : SmoothTripleFam) :
    famTripleChar x d b (ChenSections.TailConductor.induce r d ξ) F =
    famTripleChar x d b (ChenSections.TailConductor.induce r d ξ)
      { F with Q_set := F.Q_set.filter (fun q => q.Coprime r) } := by
  unfold famTripleChar
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
  have hncop_r : ¬ q.Coprime r := fun h => hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
  refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
  have hncop_d : ¬ (q * p2 * p3).Coprime d := fun h =>
    hncop_r ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp h).1).1.coprime_dvd_right hrd)
  have hnu : ¬ IsUnit ((q * p2 * p3 : ℕ) : ZMod d) := fun hu =>
    hncop_d ((ZMod.isUnit_iff_coprime (q * p2 * p3) d).mp hu)
  rw [MulChar.map_nonunit _ hnu, mul_zero, mul_zero]
private theorem famTripleChar_induce_M19_invar_local {x d1 r1 r2 d2 : ℕ}
    [NeZero (d1 * d2)] [NeZero (d1 * r2)] [NeZero (r1 * r2)]
    (hr1 : r1 ∣ d1) (hr2 : r2 ∣ d2) (hd2 : d2 ∣ M19)
    {b : ℝ} {F : SmoothTripleFam}
    (hQ_cop : ∀ q ∈ F.Q_set, q.Coprime M19)
    (hlo2 : Real.log 19 < F.lo2) (hlo3 : Real.log 19 < F.lo3)
    (ξ : DirichletCharacter ℂ (r1 * r2)) :
    famTripleChar x (d1 * d2) b (ChenSections.TailConductor.induce (r1 * r2) (d1 * d2) ξ) F =
    famTripleChar x (d1 * r2) b (ChenSections.TailConductor.induce (r1 * r2) (d1 * r2) ξ) F := by
  obtain ⟨k1, hk1⟩ := hr1
  obtain ⟨k2, hk2⟩ := hr2
  have h1 : d1 * d2 = (r1 * r2) * (k1 * k2) := by rw [hk1, hk2]; ring
  have h2 : d1 * r2 = (r1 * r2) * k1 := by rw [hk1]; ring
  have hind_eq : ∀ a : ℕ, a.Coprime M19 →
      ChenSections.TailConductor.induce (r1 * r2) (d1 * d2) ξ (a : ZMod (d1 * d2)) =
      ChenSections.TailConductor.induce (r1 * r2) (d1 * r2) ξ (a : ZMod (d1 * r2)) := by
    intro a haM
    have hak2 : a.Coprime k2 := haM.coprime_dvd_right (dvd_trans ⟨r2, by rw [mul_comm]; exact hk2⟩ hd2)
    have heq_cop : a.Coprime (k1 * k2) ↔ a.Coprime k1 := by
      rw [Nat.coprime_mul_iff_right]; exact ⟨fun h => h.1, fun h => ⟨h, hak2⟩⟩
    have : NeZero ((r1 * r2) * (k1 * k2)) := ⟨by rw [← h1]; exact NeZero.ne _⟩
    have : NeZero ((r1 * r2) * k1) := ⟨by rw [← h2]; exact NeZero.ne _⟩
    have cast_ind : ∀ {m1 m2 : ℕ} [NeZero m1] [NeZero m2] (hm : m1 = m2) (n : ℕ),
        ChenSections.TailConductor.induce (r1 * r2) m1 ξ (n : ZMod m1) =
        ChenSections.TailConductor.induce (r1 * r2) m2 ξ (n : ZMod m2) := by
      intro m1 m2 _ _ hm n; subst hm; rfl
    rw [cast_ind h1 a, cast_ind h2 a]
    have hL := ChenSections.TailConductor.induce_apply (r := r1 * r2) (s := k1 * k2) ξ (a : ℤ)
    have hR := ChenSections.TailConductor.induce_apply (r := r1 * r2) (s := k1) ξ (a : ℤ)
    have hL' : ChenSections.TailConductor.induce (r1 * r2) ((r1 * r2) * (k1 * k2)) ξ
        ((a : ℕ) : ZMod ((r1 * r2) * (k1 * k2))) =
        if IsCoprime (a : ℤ) ((k1 * k2 : ℕ) : ℤ) then ξ (a : ZMod (r1 * r2)) else 0 := by simpa using hL
    have hR' : ChenSections.TailConductor.induce (r1 * r2) ((r1 * r2) * k1) ξ
        ((a : ℕ) : ZMod ((r1 * r2) * k1)) =
        if IsCoprime (a : ℤ) ((k1 : ℕ) : ℤ) then ξ (a : ZMod (r1 * r2)) else 0 := by simpa using hR
    rw [hL', hR']
    simp only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, heq_cop]
  have h2M : (2 : ℕ).Coprime M19 := by decide
  have hp_cop_M19 : ∀ p : ℕ, p.Prime → Real.log 19 < Real.log (p : ℝ) → p.Coprime M19 := fun p hp hlp => by
    have h19p : (19 : ℝ) < (p : ℝ) := (Real.log_lt_log_iff (by norm_num) (by exact_mod_cast hp.pos)).mp hlp
    have h19p_nat : 19 < p := by exact_mod_cast h19p
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    rw [← smallPs19_prod] at hd
    have hmem := prime_dvd_list_product p hp smallPs19 smallPs19_prime hd
    have hle19 : smallPs19.all (fun q => decide (q ≤ 19)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp hle19 p hmem); omega
  unfold famTripleChar
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p2 hp2 => Finset.sum_congr rfl fun p3 hp3 => ?_
  by_cases h2le : Real.log (p2 : ℝ) ≤ F.lo2
  · rw [SwitchedSourceAndSieveProto.trapW_eq_zero_of_le h2le]; simp
  · by_cases h3le : Real.log (p3 : ℝ) ≤ F.lo3
    · rw [SwitchedSourceAndSieveProto.trapW_eq_zero_of_le h3le]; simp
    · have hp2_cop := hp_cop_M19 p2 (Finset.mem_filter.mp hp2).2 (hlo2.trans (not_le.mp h2le))
      have hp3_cop := hp_cop_M19 p3 (Finset.mem_filter.mp hp3).2 (hlo3.trans (not_le.mp h3le))
      have hprod_cop : (q * p2 * p3).Coprime M19 :=
        ((hQ_cop q hq).mul_left hp2_cop).mul_left hp3_cop
      have h2eq : ChenSections.TailConductor.induce (r1 * r2) (d1 * d2) ξ (2 : ZMod (d1 * d2)) =
          ChenSections.TailConductor.induce (r1 * r2) (d1 * r2) ξ (2 : ZMod (d1 * r2)) := by
        simpa using hind_eq 2 h2M
      rw [h2eq, hind_eq (q * p2 * p3) hprod_cop]
private theorem fam_folded19_nonprincipal_bound_exact {hGRH : ChenMidRange.GRH}
    (deg : ℕ → ℕ) {h : ℝ} (hh : 0 ≤ h)
    {x K z_cut : ℕ} (hx : 1 < x) (hz19 : 19 ≤ z_cut)
    (hanti : ((sievePrimes z_cut).map deg).Pairwise (· ≥ ·))
    (hlog_all : ∀ p ∈ sievePrimes z_cut, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    {b : ℝ} (hb : 2 / 3 ≤ b)
    (F : SmoothTripleFam)
    {qLo qHi Hq q0 q1 : ℝ} (hq_width : qLo ≤ qHi) (hq0_nn : 0 ≤ q0) (hq1_nn : 0 ≤ q1)
    (hq0_le : Real.sqrt Hq ≤ q0) (hq1_le : Real.sqrt (Hq * (qHi - qLo) / 2) ≤ q1)
    (hc0 : ∀ q ∈ F.Q_set, 0 ≤ F.c1 q) (hc1 : ∀ q ∈ F.Q_set, F.c1 q ≤ 1)
    (hQ_arith : ∀ q ∈ F.Q_set, Odd q ∧ qLo ≤ (q : ℝ) ∧ (q : ℝ) ≤ qHi ∧ 0 < q ∧ q.Coprime M19)
    (hHq : ∑ q ∈ F.Q_set, (1 / (q : ℝ)) ≤ Hq)
    {lo2 a2 b2 hi2 lo3 a3 b3 hi3 : ℚ}
    (hF2 : F.lo2 = (lo2 : ℝ) ∧ F.a2 = (a2 : ℝ) ∧ F.b2 = (b2 : ℝ) ∧ F.hi2 = (hi2 : ℝ))
    (hF3 : F.lo3 = (lo3 : ℝ) ∧ F.a3 = (a3 : ℝ) ∧ F.b3 = (b3 : ℝ) ∧ F.hi3 = (hi3 : ℝ))
    (h2_14 : 14 ≤ lo2) (h2_1 : lo2 < a2) (h2_2 : a2 ≤ b2) (h2_3 : b2 < hi2)
    (h3_14 : 14 ≤ lo3) (h3_1 : lo3 < a3) (h3_2 : a3 ≤ b3) (h3_3 : b3 < hi3)
    (hz_sm2 : (z_cut : ℝ) ≤ Real.exp (lo2 : ℝ))
    (hz_sm3 : (z_cut : ℝ) ≤ Real.exp (lo3 : ℝ))
    {A2 B2 A3 B3 : ℝ} (hA2_nn : 0 ≤ A2) (hB2_nn : 0 ≤ B2) (hA3_nn : 0 ≤ A3) (hB3_nn : 0 ≤ B3)
    (hA2_le : linA_exact (lo2 : ℝ) (a2 : ℝ) (b2 : ℝ) (hi2 : ℝ) ≤ A2)
    (hB2_le : linB_exact (lo2 : ℝ) (a2 : ℝ) (b2 : ℝ) (hi2 : ℝ) ≤ B2)
    (hA3_le : linA_exact (lo3 : ℝ) (a3 : ℝ) (b3 : ℝ) (hi3 : ℝ) ≤ A3)
    (hB3_le : linB_exact (lo3 : ℝ) (a3 : ℝ) (b3 : ℝ) (hi3 : ℝ) ≤ B3)
    {M0 L0 M1 L1 : ℝ}
    (hM0 : tailMassSum deg K (fun _ => 1) (headMass19 deg wSmall0) true []
      (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) ≤ M0)
    (hL0 : tailLogSum deg K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) true []
      (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) ≤ L0)
    (hM1 : tailMassSum deg K SwitchedFold19Proto.g_q1 (headMass19 deg wSmall1) true []
      (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) ≤ M1)
    (hL1 : tailLogSum deg K SwitchedFold19Proto.g_q1 (headMass19 deg wSmall1) (headDeg19 deg wSmall1) true []
      (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) ≤ L1) :
    let R := stoppedRow (binGate deg K) true z_cut
    let Dmax : ℝ := (K : ℝ) * h
    let P0 : ℝ := (163 / 100 : ℝ) * (B2 * B3) + (343 / 100 : ℝ) * (A2 * B3 + B2 * A3) +
      (815 / 100 : ℝ) * (A2 * A3)
    let P1 : ℝ := (163 / 100 : ℝ) * (A2 * B3 + B2 * A3) + (686 / 100 : ℝ) * (A2 * A3) +
      (163 / 100 : ℝ) * (A2 * A3) * Dmax
    |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x b F d| ≤
      (Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) *
        (q0 * (P0 * M0 + P1 * h * L0) + q1 * (P0 * M1 + P1 * h * L1)) := by
  intro R Dmax P0 P1
  have hP0_nn : 0 ≤ P0 := by dsimp [P0]; positivity
  have hP1_nn : 0 ≤ P1 := by dsimp [P1, Dmax]; positivity
  have hKpf_nn : 0 ≤ Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (Real.log_natCast_nonneg x) (Real.sqrt_nonneg _)) (by positivity)
  have hlog19_lt : ∀ {q : ℚ}, 14 ≤ q → Real.log (19 : ℝ) < (q : ℝ) := fun {q} hq => by
    have h19 : (19 : ℝ) < Real.exp 14 := by
      have h2 := Real.sum_le_exp_of_nonneg (x := (14 : ℝ)) (by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h2; linarith
    have hqR : (14 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h19).trans_le hqR
  let T_wrap : (d r : ℕ) → DirichletCharacter ℂ r → ℂ := fun d r ξ =>
    if hd0 : d ≠ 0 then
      if (∀ p ∈ d.primeFactors, p ≤ z_cut) ∧ Real.log (r : ℝ) ≤ Dmax then
        letI : NeZero d := ⟨hd0⟩
        famTripleChar x d b (ChenSections.TailConductor.induce r d ξ) F
      else 0
    else 0
  have hwrap_eq : ∀ d ∈ R.divisors,
      famNonprincipal x b F d =
      ∑ r ∈ d.divisors.erase 1,
        (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r, T_wrap d r ξ).re / (d.totient : ℝ) := by
    intro d hd
    obtain ⟨hlog_d, _, _, hd_pos, hd_sm, _⟩ :=
      stoppedRow_arith_gen deg K z_cut true hh hanti hlog_all (fun hc => by simp at hc) hd
    have hd0 : d ≠ 0 := hd_pos.ne'
    unfold famNonprincipal
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_dvd : r ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hr)
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hd_pos
    have hlog_r : Real.log (r : ℝ) ≤ Dmax :=
      (Real.log_le_log (by exact_mod_cast hr_pos) (by exact_mod_cast Nat.le_of_dvd hd_pos hr_dvd)).trans hlog_d
    congr 1; congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp only [T_wrap]
    rw [dite_eq_left hd0, ite_eq_left ⟨hd_sm, hlog_r⟩]
  have hsum_eq : (∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x b F d) =
      ∑ d ∈ R.divisors, R.coefficient d *
        (∑ r ∈ d.divisors.erase 1, (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r, T_wrap d r ξ).re / (d.totient : ℝ)) :=
    Finset.sum_congr rfl fun d hd => by rw [hwrap_eq d hd]
  rw [hsum_eq]
  have hinvar : ∀ d1 r1 r2 d2 : ℕ, d1.Coprime M19 →
      r1 ∣ d1 → r2 ∣ d2 → d2 ∣ M19 →
      ∀ ξ : DirichletCharacter ℂ (r1 * r2),
        T_wrap (d1 * d2) (r1 * r2) ξ = T_wrap (d1 * r2) (r1 * r2) ξ := by
    intro d1 r1 r2 d2 _ hr1 hr2 hd2 ξ
    have hd2_ne : d2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2; exact absurd hd2 (by decide)
    have hr2_ne : r2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hr2; exact hd2_ne hr2
    have hM19_le : ∀ q ∈ M19.primeFactors, q ≤ z_cut := fun q hq => by
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hdvd := Nat.dvd_of_mem_primeFactors hq
      rw [← smallPs19_prod] at hdvd
      have hmem := prime_dvd_list_product q hpr smallPs19 smallPs19_prime hdvd
      have h19 : smallPs19.all (fun p => decide (p ≤ 19)) = true := by decide
      exact (of_decide_eq_true (List.all_eq_true.mp h19 q hmem)).trans hz19
    by_cases hd1_0 : d1 = 0
    · subst hd1_0; simp [T_wrap]
    · have hdd_ne : d1 * d2 ≠ 0 := mul_ne_zero hd1_0 hd2_ne
      have hdr_ne : d1 * r2 ≠ 0 := mul_ne_zero hd1_0 hr2_ne
      have hsm_iff : (∀ p ∈ (d1 * d2).primeFactors, p ≤ z_cut) ↔
          (∀ p ∈ (d1 * r2).primeFactors, p ≤ z_cut) := by
        rw [Nat.primeFactors_mul hd1_0 hd2_ne, Nat.primeFactors_mul hd1_0 hr2_ne]
        constructor
        · intro h p hp
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact h p (Finset.mem_union_left _ h1)
          · exact hM19_le p (Nat.primeFactors_mono (dvd_trans hr2 hd2) (by decide) h2)
        · intro h p hp
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact h p (Finset.mem_union_left _ h1)
          · exact hM19_le p (Nat.primeFactors_mono hd2 (by decide) h2)
      dsimp only [T_wrap]
      rw [dite_eq_left hdd_ne, dite_eq_left hdr_ne]
      by_cases hcond : (∀ p ∈ (d1 * r2).primeFactors, p ≤ z_cut) ∧ Real.log ((r1 * r2 : ℕ) : ℝ) ≤ Dmax
      · rw [ite_eq_left ⟨hsm_iff.mpr hcond.1, hcond.2⟩, ite_eq_left hcond]
        have hr1_ne : r1 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hr1; exact hd1_0 hr1
        have : NeZero (d1 * d2) := ⟨hdd_ne⟩
        have : NeZero (d1 * r2) := ⟨hdr_ne⟩
        have : NeZero (r1 * r2) := ⟨mul_ne_zero hr1_ne hr2_ne⟩
        exact famTripleChar_induce_M19_invar_local hr1 hr2 hd2
          (fun q hq => (hQ_arith q hq).2.2.2.2)
          (hF2.1 ▸ hlog19_lt h2_14) (hF3.1 ▸ hlog19_lt h3_14) ξ
      · have hnot1 : ¬ ((∀ p ∈ (d1 * d2).primeFactors, p ≤ z_cut) ∧ Real.log ((r1 * r2 : ℕ) : ℝ) ≤ Dmax) :=
          fun h => hcond ⟨hsm_iff.mp h.1, h.2⟩
        rw [ite_eq_right hnot1, ite_eq_right hcond]
  have hprim : ∀ d1 r1 r2 : ℕ, Odd d1 → Squarefree d1 → d1.Coprime M19 →
      r1 ∣ d1 → r2 ∣ M19 → r1 * r2 ≠ 1 →
      ‖∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T_wrap (d1 * r2) (r1 * r2) ξ‖ ≤
        (Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) * ((r1 * r2).totient : ℝ) *
          (ChenSections.SharedWindows.density (r1 * r2) * q0 +
           Real.sqrt (ChenSections.SharedWindows.density (r1 * r2) *
             ChenSections.SharedWindows.correction (r1 * r2)) * q1) *
          (P0 + P1 * Real.log ((r1 * r2 : ℕ) : ℝ)) := by
    intro d1 r1 r2 hd1_odd hd1_sq hd1_cop hr1 hr2 hr_ne1
    have hd1_ne : d1 ≠ 0 := hd1_sq.ne_zero
    have hr2_ne : r2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hr2; exact absurd hr2 (by decide)
    have hr1_ne : r1 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hr1; exact hd1_ne hr1
    have hdr_ne : d1 * r2 ≠ 0 := mul_ne_zero hd1_ne hr2_ne
    have hrr_ne : r1 * r2 ≠ 0 := mul_ne_zero hr1_ne hr2_ne
    have hr_gt1 : 1 < r1 * r2 := by omega
    by_cases hcond : (∀ p ∈ (d1 * r2).primeFactors, p ≤ z_cut) ∧ Real.log ((r1 * r2 : ℕ) : ℝ) ≤ Dmax
    · have : NeZero (d1 * r2) := ⟨hdr_ne⟩
      have : NeZero (r1 * r2) := ⟨hrr_ne⟩
      have hdr_odd : Odd (d1 * r2) := hd1_odd.mul (M19_odd.of_dvd_nat hr2)
      have hdr_sq : Squarefree (d1 * r2) :=
        (Nat.squarefree_mul (hd1_cop.coprime_dvd_right hr2)).mpr
          ⟨hd1_sq, M19_sqfree.squarefree_of_dvd hr2⟩
      have hrd : r1 * r2 ∣ d1 * r2 := Nat.mul_dvd_mul hr1 dvd_rfl
      set F_cop : SmoothTripleFam := { F with Q_set := F.Q_set.filter (fun q => q.Coprime (r1 * r2)) }
      have hT_eq : ∀ ξ : DirichletCharacter ℂ (r1 * r2),
          T_wrap (d1 * r2) (r1 * r2) ξ =
          famTripleChar x (d1 * r2) b (ChenSections.TailConductor.induce (r1 * r2) (d1 * r2) ξ) F_cop := fun ξ => by
        dsimp only [T_wrap]
        rw [dite_eq_left hdr_ne, ite_eq_left hcond]
        exact famTripleChar_filter_coprime_local hrd b ξ F
      simp_rw [hT_eq]
      have hHq_cop : ∑ q ∈ F_cop.Q_set, (1 / (q : ℝ)) ≤ Hq :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => by positivity).trans hHq
      have htr := triple_family_grh_bound_smooth_exact hGRH (x := x) (d := d1 * r2) (r := r1 * r2)
        hx hdr_odd hdr_sq hrd hr_gt1 hb F_cop hq_width
        (fun q hq => hc0 q (Finset.mem_filter.mp hq).1)
        (fun q hq => hc1 q (Finset.mem_filter.mp hq).1)
        (fun q hq => by
          have hm := Finset.mem_filter.mp hq
          have ha := hQ_arith q hm.1
          exact ⟨ha.1, ha.2.1, ha.2.2.1, hm.2⟩)
        (fun q hq => (hQ_arith q (Finset.mem_filter.mp hq).1).2.2.2.1)
        hHq_cop hF2 hF3 h2_14 h2_1 h2_2 h2_3 h3_14 h3_1 h3_2 h3_3
        (fun p hp => (by exact_mod_cast hcond.1 p hp : (p : ℝ) ≤ (z_cut : ℝ)).trans hz_sm2)
        (fun p hp => (by exact_mod_cast hcond.1 p hp : (p : ℝ) ≤ (z_cut : ℝ)).trans hz_sm3)
        hA2_nn hB2_nn hA3_nn hB3_nn hA2_le hB2_le hA3_le hB3_le
      refine htr.trans ?_
      have hrr_odd : Odd (r1 * r2) := hdr_odd.of_dvd_nat hrd
      have hdens_nn : 0 ≤ ChenSections.SharedWindows.density (r1 * r2) := by
        unfold ChenSections.SharedWindows.density
        refine Finset.prod_nonneg fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpo := hrr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨k, hk⟩ := hpo; have := hpr.two_le
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        exact div_nonneg (by linarith) (by linarith)
      have hqfac_le := add_le_add (mul_le_mul_of_nonneg_left hq0_le hdens_nn)
        (mul_le_mul_of_nonneg_left hq1_le (Real.sqrt_nonneg (ChenSections.SharedWindows.density (r1 * r2) *
          ChenSections.SharedWindows.correction (r1 * r2))))
      have hlogr_nn : 0 ≤ Real.log ((r1 * r2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      have hpoly_le :
          (163 / 100 : ℝ) * ((A2 * Real.log ((r1 * r2 : ℕ) : ℝ) + B2) * (A3 * Real.log ((r1 * r2 : ℕ) : ℝ) + B3)) +
          (343 / 100 : ℝ) * (A2 * (A3 * Real.log ((r1 * r2 : ℕ) : ℝ) + B3) +
            (A2 * Real.log ((r1 * r2 : ℕ) : ℝ) + B2) * A3) +
          (815 / 100 : ℝ) * (A2 * A3) ≤ P0 + P1 * Real.log ((r1 * r2 : ℕ) : ℝ) := by
        have hsq_le := mul_le_mul_of_nonneg_right hcond.2 hlogr_nn
        have hquad := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (163 / 100 : ℝ) * (A2 * A3))
        dsimp only [P0, P1]; linarith
      have hleft_le := mul_le_mul_of_nonneg_left hqfac_le (mul_nonneg hKpf_nn (Nat.cast_nonneg ((r1 * r2).totient)))
      exact mul_le_mul hleft_le hpoly_le (by positivity) (by positivity)
    · have hzero : (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T_wrap (d1 * r2) (r1 * r2) ξ) = 0 :=
        Finset.sum_eq_zero fun ξ _ => by dsimp only [T_wrap]; rw [dite_eq_left hdr_ne, ite_eq_right hcond]
      rw [hzero, norm_zero]
      have hrr_odd : Odd (r1 * r2) := (hd1_odd.of_dvd_nat hr1).mul (M19_odd.of_dvd_nat hr2)
      have hdens_nn : 0 ≤ ChenSections.SharedWindows.density (r1 * r2) := by
        unfold ChenSections.SharedWindows.density
        refine Finset.prod_nonneg fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpo := hrr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨k, hk⟩ := hpo; have := hpr.two_le
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        exact div_nonneg (by linarith) (by linarith)
      have hlogr_nn : 0 ≤ Real.log ((r1 * r2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      positivity
  have hfold := folded19_stoppedRow_nonprincipal_bound
    deg K z_cut hz19 (h := h)
    (K_pf := Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi))
    (q0 := q0) (q1 := q1) (P0 := P0) (P1 := P1)
    hh hKpf_nn hq0_nn hq1_nn hP0_nn hP1_nn
    hlog_all T_wrap hinvar hprim
    sum_all_div_density_le_one sum_all_div_sqrt_density_corr_le_prod
  refine hfold.trans ?_
  have hp0_nn : 0 ≤ |foldedCoeff19 deg true K 1| := abs_nonneg _
  have h1 : P0 * (tailMassSum deg K (fun _ => 1) (headMass19 deg wSmall0) true []
        (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) -
        |foldedCoeff19 deg true K 1|) +
      P1 * h * tailLogSum deg K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) true []
        (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) ≤
      P0 * M0 + P1 * h * L0 := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hP0_nn)
      (mul_le_mul_of_nonneg_left hL0 (by positivity))
  have h2 : P0 * (tailMassSum deg K SwitchedFold19Proto.g_q1 (headMass19 deg wSmall1) true []
        (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) -
        |foldedCoeff19 deg true K 1|) +
      P1 * h * tailLogSum deg K SwitchedFold19Proto.g_q1 (headMass19 deg wSmall1) (headDeg19 deg wSmall1) true []
        (retainedWords (binGate deg K) true ((sievePrimes z_cut).filter (fun p => decide (19 < p))) []) ≤
      P0 * M1 + P1 * h * L1 := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hP0_nn)
      (mul_le_mul_of_nonneg_left hL1 (by positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hq0_nn)
    (mul_le_mul_of_nonneg_left h2 hq1_nn)) hKpf_nn
theorem evalFamNonprinNat12_sound (H : ChenMidRange.GRH)
    {x step16 lo16 hi16 K_sw kzsw16 m0 d0 m1 d1 Vz_lb facNum facDen Hq12 qExp64 val : ℕ}
    {w2 w3 : LinWinCert} (F : SmoothTripleFam)
    (hx : 4 * 10 ^ 20 ≤ x) (hstep : 0 < step16) (hkz72 : 72 ≤ kzsw16)
    (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi16 : ℝ) / 16)
    (hfac_eq : F.fac = (facNum : ℝ) / (facDen : ℝ))
    (hc0 : ∀ q ∈ F.Q_set, 0 ≤ F.c1 q) (hc1 : ∀ q ∈ F.Q_set, F.c1 q ≤ 1)
    (hQ_arith : ∀ q ∈ F.Q_set, Odd q ∧ (q : ℝ) ≤ Real.exp ((qExp64 : ℝ) / 32) ∧ 0 < q ∧ q.Coprime M19)
    (hHq : ∑ q ∈ F.Q_set, (1 : ℝ) / (q : ℝ) ≤ (Hq12 : ℝ) / (S12 : ℝ))
    (hw2 : LinWinValid w2) (hw3 : LinWinValid w3)
    (hF2 : F.lo2 = (((w2.lo256 : ℚ) / 256 : ℚ) : ℝ) ∧ F.a2 = (((w2.a256 : ℚ) / 256 : ℚ) : ℝ) ∧
           F.b2 = (((w2.b256 : ℚ) / 256 : ℚ) : ℝ) ∧ F.hi2 = (((w2.hi256 : ℚ) / 256 : ℚ) : ℝ))
    (hF3 : F.lo3 = (((w3.lo256 : ℚ) / 256 : ℚ) : ℝ) ∧ F.a3 = (((w3.a256 : ℚ) / 256 : ℚ) : ℝ) ∧
           F.b3 = (((w3.b256 : ℚ) / 256 : ℚ) : ℝ) ∧ F.hi3 = (((w3.hi256 : ℚ) / 256 : ℚ) : ℝ))
    (hz2 : 16 * kzsw16 ≤ w2.lo256) (hz3 : 16 * kzsw16 ≤ w3.lo256)
    (hM0 : tailMassSum (exactDeg step16) K_sw (fun _ => (1 : ℝ)) (headMass19 (exactDeg step16) wSmall0) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((m0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)))
    (hL0 : tailLogSum (exactDeg step16) K_sw (fun _ => (1 : ℝ)) (headMass19 (exactDeg step16) wSmall0) (headDeg19 (exactDeg step16) wSmall0) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((d0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)))
    (hM1 : tailMassSum (exactDeg step16) K_sw SwitchedFold19Proto.g_q1 (headMass19 (exactDeg step16) wSmall1) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((m1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)))
    (hL1 : tailLogSum (exactDeg step16) K_sw SwitchedFold19Proto.g_q1 (headMass19 (exactDeg step16) wSmall1) (headDeg19 (exactDeg step16) wSmall1) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((d1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)))
    (heval : evalFamNonprinNat12 step16 lo16 hi16 K_sw m0 d0 m1 d1 Vz_lb facNum facDen Hq12 qExp64 w2 w3 = some val) :
    let R := stoppedRow (binGate (exactDeg step16) K_sw) true (CellSpec.cut kzsw16)
    F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F d| ≤
      ((val : ℝ) / (S12 : ℝ)) * (((x : ℝ) / 6) * ((Vz_lb : ℝ) / (S12 : ℝ))) := by
  intro R
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  unfold evalFamNonprinNat12 at heval; dsimp only at heval
  set kh16 := K_sw * step16
  by_cases hc : 0 < facDen ∧ 0 < Vz_lb ∧ 4 * kh16 < 2 * lo16 + 65536 ∧ 2 * kh16 + qExp64 < 2 * lo16 + 65536
  · rw [show (!(decide (0 < facDen ∧ 0 < Vz_lb ∧ 4 * kh16 < 2 * lo16 + 65536 ∧ 2 * kh16 + qExp64 < 2 * lo16 + 65536))) = false by simp [hc],
      ite_eq_right (by decide)] at heval
    have hv := (Option.some.inj heval).symm; subst hv
    obtain ⟨hfd, hVp, hcap0, hcap1⟩ := hc
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hhi23 : (2 / 3 : ℝ) ≤ (hi16 : ℝ) / 16 := by
      have hlog10 : (2 : ℝ) ≤ Real.log (x : ℝ) := by
        rw [Real.le_log_iff_exp_le hxR]
        have h1 : Real.exp 2 < 10 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
        have : (4 * 10 ^ 20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        linarith
      linarith
    have hz19 : 19 ≤ CellSpec.cut kzsw16 := by
      have h72 : CellSpec.cut 72 = 90 := by
        rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
      have hm : CellSpec.cut 72 ≤ CellSpec.cut kzsw16 := by
        unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hkz72) (by norm_num)))
      omega
    have hz_sm : ∀ w : LinWinCert, 16 * kzsw16 ≤ w.lo256 →
        (CellSpec.cut kzsw16 : ℝ) ≤ Real.exp ((((w.lo256 : ℚ) / 256 : ℚ) : ℝ)) := fun w hle => by
      have hfl : (CellSpec.cut kzsw16 : ℝ) ≤ Real.exp ((kzsw16 : ℝ) / 16) := by
        unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
      refine hfl.trans (Real.exp_le_exp.mpr ?_)
      have : (16 * kzsw16 : ℝ) ≤ (w.lo256 : ℝ) := by exact_mod_cast hle
      push_cast; linarith
    set q0_12 := sqrtCeil (Hq12 * S12)
    set q1hat_12 := sqrtCeil (divCeil (Hq12 * S12) 2)
    have hq0_le : Real.sqrt ((Hq12 : ℝ) / (S12 : ℝ)) ≤ (q0_12 : ℝ) / (S12 : ℝ) := by
      have h1 : (Hq12 : ℝ) / (S12 : ℝ) = ((Hq12 * S12 : ℕ) : ℝ) / ((S12 : ℝ) ^ 2) := by push_cast; field_simp [hS12.ne']
      rw [h1, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hS12.le]
      exact div_le_div_of_nonneg_right (sqrtCeil_sound _) hS12.le
    have hq1_le : Real.sqrt (((Hq12 : ℝ) / (S12 : ℝ)) * (Real.exp ((qExp64 : ℝ) / 32) - 0) / 2) ≤
        ((q1hat_12 : ℝ) / (S12 : ℝ)) * Real.exp ((qExp64 : ℝ) / 64) := by
      rw [sub_zero]
      have hrew : ((Hq12 : ℝ) / (S12 : ℝ)) * Real.exp ((qExp64 : ℝ) / 32) / 2 =
          (((Hq12 : ℝ) / (S12 : ℝ)) / 2) * Real.exp ((qExp64 : ℝ) / 32) := by ring
      rw [hrew, Real.sqrt_mul (by positivity)]
      have hexp_sq : Real.sqrt (Real.exp ((qExp64 : ℝ) / 32)) = Real.exp ((qExp64 : ℝ) / 64) := by
        rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hexp_sq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hrad : ((Hq12 : ℝ) / (S12 : ℝ)) / 2 ≤ (divCeil (Hq12 * S12) 2 : ℝ) / ((S12 : ℝ) ^ 2) := by
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := Hq12 * S12) (b := 2) (by decide)) (sq_nonneg (S12 : ℝ))
        refine (le_of_eq ?_).trans hc; push_cast; field_simp [hS12.ne']
      exact (Real.sqrt_le_sqrt hrad).trans ((le_of_eq (by rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hS12.le])).trans
        (div_le_div_of_nonneg_right (sqrtCeil_sound _) hS12.le))
    have hbase := fam_folded19_nonprincipal_bound_exact (hGRH := H) (exactDeg step16)
      (h := (step16 : ℝ) / 16) (by positivity) (x := x) (K := K_sw) (z_cut := CellSpec.cut kzsw16)
      (by omega) hz19 (exactDeg_sievePrimes_anti _ _) (fun _ _ => exactDeg_log_le hstep) hhi23 F
      (qLo := 0) (qHi := Real.exp ((qExp64 : ℝ) / 32)) (Hq := (Hq12 : ℝ) / (S12 : ℝ))
      (q0 := (q0_12 : ℝ) / (S12 : ℝ))
      (q1 := ((q1hat_12 : ℝ) / (S12 : ℝ)) * Real.exp ((qExp64 : ℝ) / 64))
      (Real.exp_pos _).le (by positivity) (by positivity) hq0_le hq1_le hc0 hc1
      (fun q hq => let t := hQ_arith q hq; ⟨t.1, Nat.cast_nonneg q, t.2.1, t.2.2.1, t.2.2.2⟩)
      hHq hF2 hF3 hw2.1 hw2.2.1 hw2.2.2.1 hw2.2.2.2.1 hw3.1 hw3.2.1 hw3.2.2.1 hw3.2.2.2.1
      (hz_sm w2 hz2) (hz_sm w3 hz3) (by positivity) (by positivity) (by positivity) (by positivity)
      hw2.2.2.2.2.1 hw2.2.2.2.2.2 hw3.2.2.2.2.1 hw3.2.2.2.2.2 hM0 hL0 hM1 hL1
    set bb := w2.B6 * w3.B6
    set ab := w2.A6 * w3.B6 + w2.B6 * w3.A6
    set aa := w2.A6 * w3.A6
    set P0_12 := divCeil (163 * bb + 343 * ab + 815 * aa) 100
    set P1_12 := divCeil (163 * 16 * ab + 686 * 16 * aa + 163 * kh16 * aa) 1600
    set P0R := (163 / 100 : ℝ) * (((w2.B6 : ℝ) / 1000000) * ((w3.B6 : ℝ) / 1000000)) +
      (343 / 100 : ℝ) * (((w2.A6 : ℝ) / 1000000) * ((w3.B6 : ℝ) / 1000000) + ((w2.B6 : ℝ) / 1000000) * ((w3.A6 : ℝ) / 1000000)) +
      (815 / 100 : ℝ) * (((w2.A6 : ℝ) / 1000000) * ((w3.A6 : ℝ) / 1000000))
    set P1R := (163 / 100 : ℝ) * (((w2.A6 : ℝ) / 1000000) * ((w3.B6 : ℝ) / 1000000) + ((w2.B6 : ℝ) / 1000000) * ((w3.A6 : ℝ) / 1000000)) +
      (686 / 100 : ℝ) * (((w2.A6 : ℝ) / 1000000) * ((w3.A6 : ℝ) / 1000000)) +
      (163 / 100 : ℝ) * (((w2.A6 : ℝ) / 1000000) * ((w3.A6 : ℝ) / 1000000)) * ((K_sw : ℝ) * ((step16 : ℝ) / 16))
    have hP0_le : P0R ≤ (P0_12 : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 163 * bb + 343 * ab + 815 * aa) (b := 100) (by decide)) hS12.le
      refine (le_of_eq ?_).trans hc
      dsimp [P0R, bb, ab, aa]; unfold S12; push_cast; ring
    have hP1_le : P1R ≤ (P1_12 : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 163 * 16 * ab + 686 * 16 * aa + 163 * kh16 * aa) (b := 1600) (by decide)) hS12.le
      refine (le_of_eq ?_).trans hc
      dsimp [P1R, ab, aa, kh16]; unfold S12; push_cast; ring
    have he0_le : Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)) * Real.exp (-(lo16 : ℝ) / 32) ≤
        (expSigned64UB (4 * kh16) (2 * lo16) : ℝ) / (S12 : ℝ) := by
      rw [← Real.exp_add]
      have : (K_sw : ℝ) * ((step16 : ℝ) / 16) + -(lo16 : ℝ) / 32 = (((4 * kh16 : ℕ) : ℝ) - ((2 * lo16 : ℕ) : ℝ)) / 64 := by
        dsimp [kh16]; push_cast; ring
      rw [this]; exact expSigned64UB_sound (by omega)
    have he1_le : Real.exp ((qExp64 : ℝ) / 64) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)) * Real.exp (-(lo16 : ℝ) / 32) ≤
        (expSigned64UB (2 * kh16 + qExp64) (2 * lo16) : ℝ) / (S12 : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : (qExp64 : ℝ) / 64 + (K_sw : ℝ) * ((step16 : ℝ) / 32) + -(lo16 : ℝ) / 32 =
          (((2 * kh16 + qExp64 : ℕ) : ℝ) - ((2 * lo16 : ℕ) : ℝ)) / 64 := by
        dsimp [kh16]; push_cast; ring
      rw [this]; exact expSigned64UB_sound (by omega)
    dsimp only at hbase
    rw [hfac_eq]
    exact evalFamNonprinNat12_alg (q0_12 := q0_12) (q1hat_12 := q1hat_12) (P0_12 := P0_12) (P1_12 := P1_12)
      (e0_12 := expSigned64UB (4 * kh16) (2 * lo16)) (e1_12 := expSigned64UB (2 * kh16 + qExp64) (2 * lo16))
      hS12 hS (by omega) hfd hVp hlo hhi (by dsimp only [P0R]; positivity) (by dsimp only [P1R]; positivity)
      hP0_le hP1_le he0_le he1_le hbase
  · rw [show (!(decide (0 < facDen ∧ 0 < Vz_lb ∧ 4 * kh16 < 2 * lo16 + 65536 ∧ 2 * kh16 + qExp64 < 2 * lo16 + 65536))) = true by simp [hc],
      ite_eq_left rfl] at heval; simp at heval
private theorem winMatches_eq {w : LinWinCert} {lo256 a256 b256 hi256 : ℕ}
    (h : winMatches w lo256 a256 b256 hi256 = true) :
    w.lo256 = lo256 ∧ w.a256 = a256 ∧ w.b256 = b256 ∧ w.hi256 = hi256 := by
  unfold winMatches at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
private theorem cut_T_bound_of_le {kzsw16 kz16 ky16 : ℕ}
    (hkzsw : 72 ≤ kzsw16) (hle : kzsw16 + 1 ≤ kz16 + 2 * ky16) :
    ((CellSpec.cut kzsw16 + 1 : ℕ) : ℝ) + 2 ≤
      (((CellSpec.cut kz16 + 1) * (CellSpec.cut ky16 + 1) ^ 2 : ℕ) : ℝ) := by
  have hfl : (CellSpec.cut kzsw16 : ℝ) ≤ Real.exp ((kzsw16 : ℝ) / 16) := by
    unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
  have hzgt : Real.exp ((kz16 : ℝ) / 16) < ((CellSpec.cut kz16 + 1 : ℕ) : ℝ) := by
    unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
  have hygt : Real.exp ((ky16 : ℝ) / 16) < ((CellSpec.cut ky16 + 1 : ℕ) : ℝ) := by
    unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
  have hprod : Real.exp (((kz16 + 2 * ky16 : ℕ) : ℝ) / 16) ≤
      (((CellSpec.cut kz16 + 1) * (CellSpec.cut ky16 + 1) ^ 2 : ℕ) : ℝ) := by
    have h1' : Real.exp (((kz16 + 2 * ky16 : ℕ) : ℝ) / 16) =
        Real.exp ((kz16 : ℝ) / 16) * (Real.exp ((ky16 : ℝ) / 16)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [Nat.cast_add, Nat.cast_mul]; norm_num; ring
    rw [h1']; conv_rhs => rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul hzgt.le (pow_le_pow_left₀ (Real.exp_pos _).le hygt.le 2) (by positivity) (by positivity)
  have he16 : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
  have h90e : (90 : ℝ) ≤ Real.exp ((kzsw16 : ℝ) / 16) := by
    have h72 : CellSpec.cut 72 = 90 := by
      rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
    have hm : CellSpec.cut 72 ≤ CellSpec.cut kzsw16 := by
      unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hkzsw) (by norm_num)))
    exact (by exact_mod_cast (show 90 ≤ CellSpec.cut kzsw16 by omega) : (90 : ℝ) ≤ _).trans hfl
  have hstep_e : Real.exp ((kzsw16 : ℝ) / 16) * (1 + 1 / 16) ≤ Real.exp (((kz16 + 2 * ky16 : ℕ) : ℝ) / 16) := by
    refine (mul_le_mul_of_nonneg_left he16 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h3R : ((kzsw16 + 1 : ℕ) : ℝ) ≤ ((kz16 + 2 * ky16 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_add, Nat.cast_one] at h3R
    exact Real.exp_le_exp.mpr (by linarith)
  push_cast at hstep_e hprod ⊢; linarith
private theorem evalSwBreakLoop_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    {winTbl : WinTree} (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x kz16 ky16 lo16 hi16 d256 w256 u256 nQ nP Vz_lb : ℕ}
    (hx : 4 * 10 ^ 20 ≤ x) (hhi_cap : hi16 ≤ 73600)
    (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi16 : ℝ) / 16)
    (hD : 0 < d256) (hW : 0 < w256) (hU : 0 < u256)
    (h4352 : 4352 ≤ 16 * ky16 - d256)
    (hVz : (Vz_lb : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut kz16)) (hVp : 0 < Vz_lb) :
    ∀ (brs : List SwBreakCert) (curQ endQ tot12 : ℕ),
      evalSwBreakLoop cfg kz16 ky16 lo16 hi16 d256 w256 u256 nQ nP Vz_lb winTbl curQ brs =
        some (endQ, tot12) →
      let realBrs := brs.map fun br => (((br.ql16 : ℝ) / 16), ((br.qr16 : ℝ) / 16))
      let fams := realBrs.flatMap fun br =>
        makeMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256) br.1 br.2
      curQ ≤ endQ ∧
      (∀ br ∈ realBrs, (ky16 : ℝ) / 16 < ((hi16 : ℝ) / 16 - br.1) / 2) ∧
      (∀ v : ℝ, (curQ : ℝ) / 16 < v → v ≤ (endQ : ℝ) / 16 → ∃ br ∈ realBrs, br.1 < v ∧ v ≤ br.2) ∧
      ∃ pairs : List (SmoothTripleFam × ℝ × ChenSections.UpperBranchWeights.DivisorRow),
        pairs.map Prod.fst = fams ∧
        (∀ t ∈ pairs,
          t.1.Valid ∧
          t.2.1 + 2 ≤ (((CellSpec.cut kz16 + 1) * (CellSpec.cut ky16 + 1) ^ 2 : ℕ) : ℝ) ∧
          ∀ n : ℕ, (if ∀ q ∈ eligiblePrimes 2 t.2.1, ¬ q ∣ n then 1 else 0) ≤ t.2.2.value n) ∧
        (pairs.map fun t => t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d * famAP x ((hi16 : ℝ) / 16) t.1 d).sum ≤
          ((tot12 : ℝ) / (S12 : ℝ)) * (((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hyl2 : Real.log 2 + (d256 : ℝ) / 256 < (ky16 : ℝ) / 16 := by
    have h1 : (17 : ℝ) ≤ ((16 * ky16 - d256 : ℕ) : ℝ) / 256 := by
      have : (4352 : ℝ) ≤ ((16 * ky16 - d256 : ℕ) : ℝ) := by exact_mod_cast h4352
      linarith
    rw [Nat.cast_sub (by omega : d256 ≤ 16 * ky16)] at h1; push_cast at h1
    linarith [Real.log_two_lt_d9]
  intro brs
  induction brs with
  | nil =>
    intro curQ endQ tot12 h
    unfold evalSwBreakLoop at h
    have hp := Prod.mk.inj (Option.some.inj h)
    rw [← hp.1, ← hp.2]
    exact ⟨le_rfl, (fun _ hm => nomatch hm), (fun v hv1 hv2 => by linarith), [], rfl, (fun _ hm => nomatch hm), by simp⟩
  | cons br rest ih =>
    intro curQ endQ tot12 h
    unfold evalSwBreakLoop at h; dsimp only at h
    set kzsw16 := br.jzSw * cfg.step16
    set M256 := 8 * (hi16 - br.ql16)
    set W256 := min w256 (4 * (hi16 - br.ql16 - 2 * ky16))
    set lo2 := 16 * ky16 - d256
    set a2 := 16 * ky16
    set b3 := 16 * (hi16 - br.ql16 - ky16)
    by_cases hc1 : br.ql16 = curQ ∧ 72 ≤ br.ql16 ∧ br.ql16 < br.qr16 ∧ 2 * ky16 < hi16 - br.ql16 ∧
        72 ≤ kzsw16 ∧ 16 * kzsw16 + d256 < 16 * ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * ky16
    · rw [show (!(decide (br.ql16 = curQ ∧ 72 ≤ br.ql16 ∧ br.ql16 < br.qr16 ∧ 2 * ky16 < hi16 - br.ql16 ∧
            72 ≤ kzsw16 ∧ 16 * kzsw16 + d256 < 16 * ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * ky16))) = false by
          rw [decide_eq_true hc1]; rfl, ite_eq_right (by decide)] at h
      cases hsnS : lookupSnap? cfg br.jzSw with
      | none => simp [hsnS] at h
      | some snSw =>
        simp only [hsnS] at h
        cases hgp : lookupGap? snSw true br.K_sw with
        | none => simp [hgp] at h
        | some gU_sw =>
          cases hm0 : lookupM0? snSw true br.K_sw with
          | none => simp [hgp, hm0] at h
          | some p0 =>
            rcases p0 with ⟨m0, d0⟩
            cases hm1 : lookupM1? snSw true br.K_sw with
            | none => simp [hgp, hm0, hm1] at h
            | some p1 =>
              rcases p1 with ⟨m1, d1⟩
              cases hpr : evalSwMedPrinNat12 kzsw16 ky16 lo16 hi16 d256 nQ nP br.ql16 br.qr16 with
              | none => simp [hgp, hm0, hm1, hpr] at h
              | some prin1 =>
                cases hhq : recipPrimeUB12 (16 * br.ql16) (16 * br.qr16) with
                | none => simp [hgp, hm0, hm1, hpr, hhq] at h
                | some hQ12 =>
                  cases hw1 : lookupWin? winTbl br.wPhi with
                  | none => simp [hgp, hm0, hm1, hpr, hhq, hw1] at h
                  | some wPhi =>
                    cases hw2 : lookupWin? winTbl br.wPsi with
                    | none => simp [hgp, hm0, hm1, hpr, hhq, hw1, hw2] at h
                    | some wPsi =>
                      simp only [hgp, hm0, hm1, hpr, hhq, hw1, hw2] at h
                      by_cases hwm : winMatches wPhi lo2 a2 M256 (M256 + W256) = true ∧
                          winMatches wPsi M256 (M256 + W256) b3 (b3 + u256) = true
                      · rw [show (!(winMatches wPhi lo2 a2 M256 (M256 + W256) && winMatches wPsi M256 (M256 + W256) b3 (b3 + u256))) = false by simp [hwm],
                          ite_eq_right (by decide)] at h
                        cases hnp1 : evalFamNonprinNat12 cfg.step16 lo16 hi16 br.K_sw m0 d0 m1 d1 Vz_lb 1 4 hQ12 (2 * br.qr16) wPhi wPhi with
                        | none => simp [hnp1] at h
                        | some np1 =>
                          cases hnp2 : evalFamNonprinNat12 cfg.step16 lo16 hi16 br.K_sw m0 d0 m1 d1 Vz_lb 1 2 hQ12 (2 * br.qr16) wPhi wPsi with
                          | none => simp [hnp1, hnp2] at h
                          | some np2 =>
                            cases hrec : evalSwBreakLoop cfg kz16 ky16 lo16 hi16 d256 w256 u256 nQ nP Vz_lb winTbl br.qr16 rest with
                            | none => simp [hnp1, hnp2, hrec] at h
                            | some rT =>
                              rcases rT with ⟨eR, totR⟩
                              simp only [hnp1, hnp2, hrec] at h
                              have hp := Prod.mk.inj (Option.some.inj h)
                              have h1 : eR = endQ := hp.1
                              set vRatio12 := divCeil (snSw.volUB12 * S12) Vz_lb
                              set onePlusG12 := S12 + divCeil (gU_sw * S12) S
                              set prinScaled12 := divCeil (divCeil (vRatio12 * onePlusG12) S12 * prin1) S12
                              have h2 : prinScaled12 + np1 + np2 + totR = tot12 := hp.2
                              subst h1; subst h2
                              obtain ⟨hsnS_m, hsnS_jz⟩ := lookupSnap_mem hsnS
                              have hvS := hreg.2 snSw hsnS_m; rw [hsnS_jz] at hvS
                              obtain ⟨qg, hqg_m, hqg_u, hqg_k, hqg_l⟩ := lookupGap_mem hgp
                              obtain ⟨q0, hq0_m, hq0_u, hq0_k, hq0_M, hq0_D⟩ := lookupM0_mem hm0
                              obtain ⟨q1, hq1_m, hq1_u, hq1_k, hq1_M, hq1_D⟩ := lookupM1_mem hm1
                              have hgU := hvS.2.2.1 qg hqg_m; rw [hqg_u, hqg_k, hqg_l] at hgU
                              have hM0b := hvS.2.2.2.1 q0 hq0_m; rw [hq0_u, hq0_k, hq0_M, hq0_D] at hM0b
                              have hM1b := hvS.2.2.2.2 q1 hq1_m; rw [hq1_u, hq1_k, hq1_M, hq1_D] at hM1b
                              obtain ⟨hr_le, hr_val, hr_cov, pairsR, hpR_map, hpR_ok, hpR_ap⟩ := ih br.qr16 eR totR hrec
                              have hM_real : (ky16 : ℝ) / 16 < ((hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16) / 2 := by
                                have : (2 * ky16 : ℝ) < ((hi16 - br.ql16 : ℕ) : ℝ) := by exact_mod_cast hc1.2.2.2.1
                                rw [Nat.cast_sub (by omega : br.ql16 ≤ hi16)] at this; linarith
                              have hprin1 := evalSwMedPrinNat12_sound H (w256 := w256) (u256 := u256) (by omega) hlo hhi hD hW hU hc1.2.2.2.2.2.1 hpr (binGate (exactDeg cfg.step16) br.K_sw)
                              have hwm1 := winMatches_eq hwm.1
                              have hwm2 := winMatches_eq hwm.2
                              have hM_eq : (((hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16) / 2) = (((wPhi.b256 : ℚ) / 256 : ℚ) : ℝ) := by
                                rw [hwm1.2.2.1]; dsimp [M256]; rw [Nat.cast_mul, Nat.cast_sub (by omega : br.ql16 ≤ hi16)]; push_cast; ring
                              have hW_eq : min ((w256 : ℝ) / 256) ((((hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2) =
                                  (W256 : ℝ) / 256 := by
                                dsimp [W256]
                                have hsub : ((((hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2) =
                                    ((4 * (hi16 - br.ql16 - 2 * ky16) : ℕ) : ℝ) / 256 := by
                                  rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 * ky16 ≤ hi16 - br.ql16), Nat.cast_sub (by omega : br.ql16 ≤ hi16)]
                                  push_cast; ring
                                rw [hsub, Nat.cast_min, min_div_div_right (by norm_num : (0 : ℝ) ≤ 256)]
                              have hMW_eq : ((hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16) / 2 +
                                    min ((w256 : ℝ) / 256) ((((hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2) =
                                  (((wPhi.hi256 : ℚ) / 256 : ℚ) : ℝ) := by
                                rw [hwm1.2.2.2, hW_eq, hM_eq, hwm1.2.2.1]; push_cast; ring
                              have hlo2_eq : (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 = (((wPhi.lo256 : ℚ) / 256 : ℚ) : ℝ) := by
                                rw [hwm1.1]; dsimp [lo2]; rw [Nat.cast_sub (by omega : d256 ≤ 16 * ky16)]; push_cast; ring
                              have ha2_eq : (ky16 : ℝ) / 16 = (((wPhi.a256 : ℚ) / 256 : ℚ) : ℝ) := by
                                rw [hwm1.2.1]; dsimp [a2]; push_cast; ring
                              have hb3_eq : (hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16 - (ky16 : ℝ) / 16 = (((wPsi.b256 : ℚ) / 256 : ℚ) : ℝ) := by
                                rw [hwm2.2.2.1]; dsimp [b3]; rw [Nat.cast_mul, Nat.cast_sub (by omega : ky16 ≤ hi16 - br.ql16), Nat.cast_sub (by omega : br.ql16 ≤ hi16)]
                                push_cast; ring
                              have hhi3_eq : (hi16 : ℝ) / 16 - (br.ql16 : ℝ) / 16 - (ky16 : ℝ) / 16 + (u256 : ℝ) / 256 =
                                  (((wPsi.hi256 : ℚ) / 256 : ℚ) : ℝ) := by
                                rw [hwm2.2.2.2, hb3_eq, hwm2.2.2.1]; push_cast; ring
                              have hQ_sub : primeLogBand ((br.ql16 : ℝ) / 16) ((br.qr16 : ℝ) / 16) ⊆
                                  (Finset.Ioc (cut256 (16 * br.ql16)) (cut256 (16 * br.qr16))).filter Nat.Prime := by
                                have h1' : (br.ql16 : ℝ) / 16 = ((16 * br.ql16 : ℕ) : ℝ) / 256 := by push_cast; ring
                                have h2' : (br.qr16 : ℝ) / 16 = ((16 * br.qr16 : ℕ) : ℝ) / 256 := by push_cast; ring
                                rw [h1', h2']; exact primeLogBand_subset_cut256
                              have hqr_cap : br.qr16 ≤ hi16 := by
                                unfold evalSwMedPrinNat12 at hpr; dsimp only at hpr
                                by_cases hc_p : 72 ≤ br.ql16 ∧ br.ql16 < br.qr16 ∧ 272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧
                                    4 * ky16 < 2 * (hi16 - br.ql16) ∧ 4 * br.qr16 + 4 * ky16 + 1024 ≤ 4 * lo16 ∧ 4 * hi16 ≤ 294400
                                · have hlo_hi : lo16 ≤ hi16 := by
                                    have hleR : (lo16 : ℝ) ≤ (hi16 : ℝ) := by linarith
                                    exact_mod_cast hleR
                                  omega
                                · rw [show (!(decide (72 ≤ br.ql16 ∧ br.ql16 < br.qr16 ∧ 272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧
                                      4 * ky16 < 2 * (hi16 - br.ql16) ∧ 4 * br.qr16 + 4 * ky16 + 1024 ≤ 4 * lo16 ∧ 4 * hi16 ≤ 294400))) = true by
                                      rw [decide_eq_false hc_p]; rfl, ite_eq_left rfl] at hpr; simp at hpr
                              have hHq_b : (∑ q ∈ primeLogBand ((br.ql16 : ℝ) / 16) ((br.qr16 : ℝ) / 16), (1 : ℝ) / (q : ℝ)) ≤
                                  (hQ12 : ℝ) / (S12 : ℝ) :=
                                (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ => by positivity).trans
                                  (recipPrimeUB12_sound H ((show 16 * br.qr16 ≤ 2 ^ 25 by omega).trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))) hhq)
                              have hQ_ar : ∀ q ∈ primeLogBand ((br.ql16 : ℝ) / 16) ((br.qr16 : ℝ) / 16),
                                  Odd q ∧ (q : ℝ) ≤ Real.exp (((2 * br.qr16 : ℕ) : ℝ) / 32) ∧ 0 < q ∧ q.Coprime M19 := fun q hq => by
                                have hm := Finset.mem_filter.mp hq
                                have hq19 : 19 < q := by
                                  have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hQ_sub hq)).1).1
                                  have h72 : CellSpec.cut 72 = 90 := by
                                    rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
                                  have h1' : cut256 (16 * 72) ≤ cut256 (16 * br.ql16) := cut256_mono (by omega)
                                  rw [cut256_mul16] at h1'; omega
                                have harg : ((2 * br.qr16 : ℕ) : ℝ) / 32 = (br.qr16 : ℝ) / 16 := by push_cast; ring
                                exact ⟨hm.2.1.odd_of_ne_two (by omega),
                                  harg ▸ (Real.log_le_iff_le_exp (by exact_mod_cast hm.2.1.pos)).mp hm.2.2.2,
                                  hm.2.1.pos, coprime_M19_of_prime_gt_19 hm.2.1 hq19⟩
                              set medB := makeMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256) ((br.ql16 : ℝ) / 16) ((br.qr16 : ℝ) / 16)
                              set F1 : SmoothTripleFam := medB[0]'(by simp [medB, makeMedPair])
                              set F2 : SmoothTripleFam := medB[1]'(by simp [medB, makeMedPair])
                              have hnp1_b := evalFamNonprinNat12_sound H F1 hx hreg.1 hc1.2.2.2.2.1 hlo hhi
                                (by dsimp [F1, medB, makeMedPair]; norm_num) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
                                hQ_ar hHq_b (lookupWin_valid hwin hw1) (lookupWin_valid hwin hw1)
                                ⟨hlo2_eq, ha2_eq, hM_eq, hMW_eq⟩ ⟨hlo2_eq, ha2_eq, hM_eq, hMW_eq⟩
                                (by rw [hwm1.1]; dsimp [lo2]; omega) (by rw [hwm1.1]; dsimp [lo2]; omega) hM0b.1 hM0b.2 hM1b.1 hM1b.2 hnp1
                              have hnp2_b := evalFamNonprinNat12_sound H F2 hx hreg.1 hc1.2.2.2.2.1 hlo hhi
                                (by dsimp [F2, medB, makeMedPair]; norm_num) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
                                hQ_ar hHq_b (lookupWin_valid hwin hw1) (lookupWin_valid hwin hw2)
                                ⟨hlo2_eq, ha2_eq, hM_eq, hMW_eq⟩
                                ⟨by rw [hwm2.1, ← hwm1.2.2.1]; exact hM_eq, by rw [hwm2.2.1, ← hwm1.2.2.2]; exact hMW_eq, hb3_eq, hhi3_eq⟩
                                (by rw [hwm1.1]; dsimp [lo2]; omega) (by rw [hwm2.1]; dsimp [M256]; omega) hM0b.1 hM0b.2 hM1b.1 hM1b.2 hnp2
                              set R_br := stoppedRow (binGate (exactDeg cfg.step16) br.K_sw) true (CellSpec.cut kzsw16)
                              have hmedB_val : ∀ F ∈ medB, F.Valid :=
                                makeMedPair_valid (by positivity) (by positivity) (by positivity) hyl2 hM_real
                              have hnp_sum : (medB.map fun F => F.fac * |∑ d ∈ R_br.divisors, R_br.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F d|).sum ≤
                                  (((np1 + np2 : ℕ) : ℝ) / (S12 : ℝ)) * (((x : ℝ) / 6) * ((Vz_lb : ℝ) / (S12 : ℝ))) := by
                                have hpair : (medB.map fun F => F.fac * |∑ d ∈ R_br.divisors, R_br.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F d|).sum =
                                    F1.fac * |∑ d ∈ R_br.divisors, R_br.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F1 d| +
                                    F2.fac * |∑ d ∈ R_br.divisors, R_br.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F2 d| := by
                                  dsimp only [F1, F2, medB, makeMedPair]; simp
                                rw [hpair, Nat.cast_add, add_div, add_mul]
                                exact add_le_add hnp1_b hnp2_b
                              have hap_br := switched_subfams_ap_le (exactDeg cfg.step16) (z := CellSpec.cut kz16)
                                (z_sw := CellSpec.cut kzsw16) (K_sw := br.K_sw) (hi := (hi16 : ℝ) / 16)
                                (Vz_lb := (Vz_lb : ℝ) / (S12 : ℝ)) (Vzsw_ub := (snSw.volUB12 : ℝ) / (S12 : ℝ))
                                (gU_sw := (gU_sw : ℝ) / (S : ℝ)) (I_ub := (prin1 : ℝ) / (S12 : ℝ))
                                (np_ub := ((np1 + np2 : ℕ) : ℝ) / (S12 : ℝ))
                                hx medB hmedB_val hVz (div_pos (by exact_mod_cast hVp) hS12) hvS.2.1 hgU
                                (by positivity) (by positivity) hprin1 hnp_sum
                              have hvRat : ((snSw.volUB12 : ℝ) / (S12 : ℝ)) / ((Vz_lb : ℝ) / (S12 : ℝ)) ≤
                                  (vRatio12 : ℝ) / (S12 : ℝ) :=
                                div12_ceil_le (by positivity) hVp le_rfl le_rfl
                              have h1g : 1 + (gU_sw : ℝ) / (S : ℝ) ≤ (onePlusG12 : ℝ) / (S12 : ℝ) := by
                                dsimp only [onePlusG12]; rw [Nat.cast_add, add_div, div_self hS12.ne']
                                have hc := div_le_div_of_nonneg_right (divCeil_sound (a := gU_sw * S12) (b := S) S_pos) hS12.le
                                exact add_le_add le_rfl ((le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc)
                              have hsc_le : (((snSw.volUB12 : ℝ) / (S12 : ℝ)) / ((Vz_lb : ℝ) / (S12 : ℝ))) *
                                    (1 + (gU_sw : ℝ) / (S : ℝ)) * ((prin1 : ℝ) / (S12 : ℝ)) ≤
                                  (prinScaled12 : ℝ) / (S12 : ℝ) :=
                                mul12_ceil_le (by positivity) (by positivity)
                                  (mul12_ceil_le (by positivity) (by positivity) hvRat h1g) le_rfl
                              have hWV_nn : 0 ≤ ((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16) :=
                                mul_nonneg (by positivity) (le_trans (by positivity) hVz)
                              have hap_br' : (medB.map fun F => F.fac * ∑ d ∈ R_br.divisors, R_br.coefficient d * famAP x ((hi16 : ℝ) / 16) F d).sum ≤
                                  (((prinScaled12 + np1 + np2 : ℕ) : ℝ) / (S12 : ℝ)) * (((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16)) := by
                                refine hap_br.trans (mul_le_mul_of_nonneg_right ?_ hWV_nn)
                                simp only [Nat.cast_add, add_div] at hsc_le ⊢; linarith
                              set pairsB : List (SmoothTripleFam × ℝ × ChenSections.UpperBranchWeights.DivisorRow) :=
                                medB.map fun F => (F, ((CellSpec.cut kzsw16 + 1 : ℕ) : ℝ), R_br)
                              refine ⟨by omega, fun b hb => ?_, fun v hv1 hv2 => ?_, pairsB ++ pairsR, ?_, ?_, ?_⟩
                              · rcases List.mem_cons.mp hb with rfl | hb'
                                · exact hM_real
                                · exact hr_val b hb'
                              · by_cases hvr : v ≤ (br.qr16 : ℝ) / 16
                                · exact ⟨((br.ql16 : ℝ) / 16, (br.qr16 : ℝ) / 16), List.mem_cons_self, by rw [hc1.1]; exact hv1, hvr⟩
                                · obtain ⟨b, hb, h1', h2'⟩ := hr_cov v (not_le.mp hvr) hv2
                                  exact ⟨b, List.mem_cons_of_mem _ hb, h1', h2'⟩
                              · simp only [List.map_append, hpR_map, List.map_cons, List.flatMap_cons]
                                congr 1
                              · intro t ht
                                rcases List.mem_append.mp ht with htB | htR
                                · obtain ⟨F, hFm, rfl⟩ := List.mem_map.mp htB
                                  exact ⟨hmedB_val F hFm, cut_T_bound_of_le hc1.2.2.2.2.1 hc1.2.2.2.2.2.2,
                                    fun n => by convert (stoppedRow_pointwise (binGate (exactDeg cfg.step16) br.K_sw) (CellSpec.cut kzsw16) n).2⟩
                                · exact hpR_ok t htR
                              · simp only [List.map_append, List.sum_append]
                                have hB_eq : (pairsB.map fun t => t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d * famAP x ((hi16 : ℝ) / 16) t.1 d).sum =
                                    (medB.map fun F => F.fac * ∑ d ∈ R_br.divisors, R_br.coefficient d * famAP x ((hi16 : ℝ) / 16) F d).sum := by
                                  dsimp only [pairsB]; rw [List.map_map]; rfl
                                rw [hB_eq, Nat.cast_add, add_div, add_mul]
                                exact add_le_add hap_br' hpR_ap
                      · rw [show (!(winMatches wPhi lo2 a2 M256 (M256 + W256) && winMatches wPsi M256 (M256 + W256) b3 (b3 + u256))) = true by
                          cases h1 : winMatches wPhi lo2 a2 M256 (M256 + W256) <;> cases h2 : winMatches wPsi M256 (M256 + W256) b3 (b3 + u256) <;> simp_all,
                          ite_eq_left rfl] at h; simp at h
    · rw [show (!(decide (br.ql16 = curQ ∧ 72 ≤ br.ql16 ∧ br.ql16 < br.qr16 ∧ 2 * ky16 < hi16 - br.ql16 ∧
            72 ≤ kzsw16 ∧ 16 * kzsw16 + d256 < 16 * ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * ky16))) = true by
          rw [decide_eq_false hc1]; rfl, ite_eq_left rfl] at h; simp at h
private theorem evalSwZeroNonprinNat12_sound (H : ChenMidRange.GRH)
    {x step16 kzsw16 ky16 lo16 hi16 d256 w256 u256 K_sw m0 d0 m1 d1 Vz_lb zPhiId zPsiId val : ℕ}
    {winTbl : WinTree} (hwin : winTbl.AllValid)
    (hx : 4 * 10 ^ 20 ≤ x) (hstep : 0 < step16) (hkz72 : 72 ≤ kzsw16)
    (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi16 : ℝ) / 16)
    (hD : 0 < d256) (hW : 0 < w256) (hU : 0 < u256) (hz_y : 16 * kzsw16 + d256 < 16 * ky16)
    (hM0 : tailMassSum (exactDeg step16) K_sw (fun _ => (1 : ℝ)) (headMass19 (exactDeg step16) wSmall0) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((m0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)))
    (hL0 : tailLogSum (exactDeg step16) K_sw (fun _ => (1 : ℝ)) (headMass19 (exactDeg step16) wSmall0) (headDeg19 (exactDeg step16) wSmall0) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((d0 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 16)))
    (hM1 : tailMassSum (exactDeg step16) K_sw SwitchedFold19Proto.g_q1 (headMass19 (exactDeg step16) wSmall1) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((m1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)))
    (hL1 : tailLogSum (exactDeg step16) K_sw SwitchedFold19Proto.g_q1 (headMass19 (exactDeg step16) wSmall1) (headDeg19 (exactDeg step16) wSmall1) true []
      (retainedWords (binGate (exactDeg step16) K_sw) true ((sievePrimes (CellSpec.cut kzsw16)).filter (fun p => decide (19 < p))) []) ≤
      ((d1 : ℝ) / (S : ℝ)) * Real.exp ((K_sw : ℝ) * ((step16 : ℝ) / 32)))
    (heval : evalSwZeroNonprinNat12 step16 ky16 lo16 hi16 d256 w256 u256 K_sw m0 d0 m1 d1 Vz_lb zPhiId zPsiId winTbl = some val) :
    let R := stoppedRow (binGate (exactDeg step16) K_sw) true (CellSpec.cut kzsw16)
    let fams := if 3 * ((ky16 : ℝ) / 16) < (hi16 : ℝ) / 16
      then makeZeroMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256)
      else []
    (fams.map fun F => F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F d|).sum ≤
      ((val : ℝ) / (S12 : ℝ)) * (((x : ℝ) / 6) * ((Vz_lb : ℝ) / (S12 : ℝ))) := by
  intro R fams
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold evalSwZeroNonprinNat12 at heval; dsimp only at heval
  by_cases h3y : 3 * ky16 < hi16
  · have h3yR : 3 * ((ky16 : ℝ) / 16) < (hi16 : ℝ) / 16 := by
      have : (3 * ky16 : ℝ) < (hi16 : ℝ) := by exact_mod_cast h3y
      linarith
    have hlo_hi : lo16 ≤ hi16 := by
      have : (lo16 : ℝ) ≤ (hi16 : ℝ) := by linarith
      exact_mod_cast this
    rw [show (!(decide (3 * ky16 < hi16))) = false by rw [decide_eq_true h3y]; rfl, ite_eq_right (by decide)] at heval
    dsimp only [fams]; rw [ite_eq_left h3yR]
    set M0_256 := 8 * (hi16 - ky16)
    set W0_256 := min w256 (4 * (hi16 - 3 * ky16))
    set lo2 := 16 * ky16 - d256
    set a2 := 16 * ky16
    set b3 := 16 * (hi16 - 2 * ky16)
    set qExp64 := divCeil (M0_256 + W0_256) 8
    by_cases hc : 4352 ≤ lo2 ∧ M0_256 + W0_256 ≤ 2000000
    · rw [show (!(decide (4352 ≤ lo2 ∧ M0_256 + W0_256 ≤ 2000000))) = false by simp [hc], ite_eq_right (by decide)] at heval
      cases hhq : recipPrimeUB12 lo2 (M0_256 + W0_256) with
      | none => simp [hhq] at heval
      | some hQ0_12 =>
        cases hw1 : lookupWin? winTbl zPhiId with
        | none => simp [hhq, hw1] at heval
        | some wPhi =>
          cases hw2 : lookupWin? winTbl zPsiId with
          | none => simp [hhq, hw1, hw2] at heval
          | some wPsi =>
            simp only [hhq, hw1, hw2] at heval
            by_cases hwm : winMatches wPhi lo2 a2 M0_256 (M0_256 + W0_256) = true ∧
                winMatches wPsi M0_256 (M0_256 + W0_256) b3 (b3 + u256) = true
            · rw [show (!(winMatches wPhi lo2 a2 M0_256 (M0_256 + W0_256) && winMatches wPsi M0_256 (M0_256 + W0_256) b3 (b3 + u256))) = false by simp [hwm],
                ite_eq_right (by decide)] at heval
              cases hnp1 : evalFamNonprinNat12 step16 lo16 hi16 K_sw m0 d0 m1 d1 Vz_lb 1 6 hQ0_12 qExp64 wPhi wPhi with
              | none => simp [hnp1] at heval
              | some np1 =>
                cases hnp2 : evalFamNonprinNat12 step16 lo16 hi16 K_sw m0 d0 m1 d1 Vz_lb 1 2 hQ0_12 qExp64 wPhi wPsi with
                | none => simp [hnp1, hnp2] at heval
                | some np2 =>
                  simp only [hnp1, hnp2] at heval
                  have hv := (Option.some.inj heval).symm; subst hv
                  have hwm1 := winMatches_eq hwm.1
                  have hwm2 := winMatches_eq hwm.2
                  have hM0_eq : (((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2) = (((wPhi.b256 : ℚ) / 256 : ℚ) : ℝ) := by
                    rw [hwm1.2.2.1]; dsimp [M0_256]; rw [Nat.cast_mul, Nat.cast_sub (by omega : ky16 ≤ hi16)]; push_cast; ring
                  have hW0_eq : min ((w256 : ℝ) / 256) ((((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2) =
                      (W0_256 : ℝ) / 256 := by
                    dsimp [W0_256]
                    have hsub : ((((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2) =
                        ((4 * (hi16 - 3 * ky16) : ℕ) : ℝ) / 256 := by
                      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 * ky16 ≤ hi16)]; push_cast; ring
                    rw [hsub, Nat.cast_min, min_div_div_right (by norm_num : (0 : ℝ) ≤ 256)]
                  have hMW0_eq : ((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 +
                        min ((w256 : ℝ) / 256) ((((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2) =
                      (((wPhi.hi256 : ℚ) / 256 : ℚ) : ℝ) := by
                    rw [hwm1.2.2.2, hW0_eq, hM0_eq, hwm1.2.2.1]; push_cast; ring
                  have hlo2_eq : (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 = (((wPhi.lo256 : ℚ) / 256 : ℚ) : ℝ) := by
                    rw [hwm1.1]; dsimp [lo2]; rw [Nat.cast_sub (by omega : d256 ≤ 16 * ky16)]; push_cast; ring
                  have ha2_eq : (ky16 : ℝ) / 16 = (((wPhi.a256 : ℚ) / 256 : ℚ) : ℝ) := by
                    rw [hwm1.2.1]; dsimp [a2]; push_cast; ring
                  have hb3_eq : (hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) = (((wPsi.b256 : ℚ) / 256 : ℚ) : ℝ) := by
                    rw [hwm2.2.2.1]; dsimp [b3]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 * ky16 ≤ hi16)]; push_cast; ring
                  have hhi3_eq : (hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256 =
                      (((wPsi.hi256 : ℚ) / 256 : ℚ) : ℝ) := by
                    rw [hwm2.2.2.2, hb3_eq, hwm2.2.2.1]; push_cast; ring
                  set Qs0 := primeLogOpen ((ky16 : ℝ) / 16 - (d256 : ℝ) / 256)
                    (((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 + min ((w256 : ℝ) / 256) ((((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2))
                  have hQ0_sub : Qs0 ⊆ (Finset.Ioc (cut256 lo2) (cut256 (M0_256 + W0_256))).filter Nat.Prime := by
                    have h1 : (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 = (lo2 : ℝ) / 256 := by rw [hlo2_eq, hwm1.1]; push_cast; ring
                    have h2 : ((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 + min ((w256 : ℝ) / 256) ((((hi16 : ℝ) / 16 - (ky16 : ℝ) / 16) / 2 - (ky16 : ℝ) / 16) / 2) =
                        ((M0_256 + W0_256 : ℕ) : ℝ) / 256 := by rw [hMW0_eq, hwm1.2.2.2]; push_cast; ring
                    dsimp only [Qs0]; rw [h1, h2]; exact primeLogOpen_subset_cut256
                  have hHq0_b : (∑ q ∈ Qs0, (1 : ℝ) / (q : ℝ)) ≤ (hQ0_12 : ℝ) / (S12 : ℝ) :=
                    (Finset.sum_le_sum_of_subset_of_nonneg hQ0_sub fun _ _ _ => by positivity).trans
                      (recipPrimeUB12_sound H ((show M0_256 + W0_256 ≤ 2 ^ 25 by omega).trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))) hhq)
                  have hQ0_ar : ∀ q ∈ Qs0, Odd q ∧ (q : ℝ) ≤ Real.exp ((qExp64 : ℝ) / 32) ∧ 0 < q ∧ q.Coprime M19 := fun q hq => by
                    have hm := Finset.mem_filter.mp hq
                    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hQ0_sub hq)).1
                    have hq24 := cut256_ge_24M hc.1
                    have hq_exp : (q : ℝ) ≤ Real.exp ((qExp64 : ℝ) / 32) := by
                      have h1 : Real.log (q : ℝ) ≤ ((M0_256 + W0_256 : ℕ) : ℝ) / 256 := by
                        have := (log_mem_Ioc_cut256 (Finset.mem_filter.mp (hQ0_sub hq)).1).2; exact this
                      have h2 : ((M0_256 + W0_256 : ℕ) : ℝ) / 256 ≤ (qExp64 : ℝ) / 32 := by
                        have hceil := div_le_div_of_nonneg_right (divCeil_sound (a := M0_256 + W0_256) (b := 8) (by decide)) (by norm_num : (0 : ℝ) ≤ 32)
                        exact (le_of_eq (by ring)).trans hceil
                      exact (Real.log_le_iff_le_exp (by exact_mod_cast hm.2.1.pos)).mp (h1.trans h2)
                    exact ⟨hm.2.1.odd_of_ne_two (by omega), hq_exp, hm.2.1.pos, coprime_M19_of_prime_gt_19 hm.2.1 (by omega)⟩
                  have hval0 := makeZeroMedPair_valid (yl := (ky16 : ℝ) / 16) (b := (hi16 : ℝ) / 16)
                    (Delta := (d256 : ℝ) / 256) (W_cap := (w256 : ℝ) / 256) (U := (u256 : ℝ) / 256)
                    (by positivity) (by positivity) (by positivity)
                    (by have h4352 : (4352 : ℝ) ≤ (lo2 : ℝ) := by exact_mod_cast hc.1
                        have h1 : (17 : ℝ) ≤ (lo2 : ℝ) / 256 := by linarith
                        have h2 : (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 = (lo2 : ℝ) / 256 := by rw [hlo2_eq, hwm1.1]; push_cast; ring
                        linarith [Real.log_two_lt_d9]) h3yR
                  set F1 : SmoothTripleFam := (makeZeroMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256))[0]'(by simp [makeZeroMedPair])
                  set F2 : SmoothTripleFam := (makeZeroMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256))[1]'(by simp [makeZeroMedPair])
                  have hF1v := hval0 F1 (List.getElem_mem _)
                  have hF2v := hval0 F2 (List.getElem_mem _)
                  have hnp1_b := evalFamNonprinNat12_sound H F1 hx hstep hkz72 hlo hhi
                    (by dsimp [F1, makeZeroMedPair]; norm_num)
                    (fun q hq => (hF1v.2.1 q hq).1) (fun q hq => (hF1v.2.1 q hq).2.1)
                    hQ0_ar hHq0_b (lookupWin_valid hwin hw1) (lookupWin_valid hwin hw1)
                    ⟨hlo2_eq, ha2_eq, hM0_eq, hMW0_eq⟩ ⟨hlo2_eq, ha2_eq, hM0_eq, hMW0_eq⟩
                    (by rw [hwm1.1]; dsimp [lo2]; omega) (by rw [hwm1.1]; dsimp [lo2]; omega) hM0 hL0 hM1 hL1 hnp1
                  have hnp2_b := evalFamNonprinNat12_sound H F2 hx hstep hkz72 hlo hhi
                    (by dsimp [F2, makeZeroMedPair]; norm_num)
                    (fun q hq => (hF2v.2.1 q hq).1) (fun q hq => (hF2v.2.1 q hq).2.1)
                    hQ0_ar hHq0_b (lookupWin_valid hwin hw1) (lookupWin_valid hwin hw2)
                    ⟨hlo2_eq, ha2_eq, hM0_eq, hMW0_eq⟩
                    ⟨by rw [hwm2.1, ← hwm1.2.2.1]; exact hM0_eq, by rw [hwm2.2.1, ← hwm1.2.2.2]; exact hMW0_eq, hb3_eq, hhi3_eq⟩
                    (by rw [hwm1.1]; dsimp [lo2]; omega) (by rw [hwm2.1]; dsimp [M0_256]; omega) hM0 hL0 hM1 hL1 hnp2
                  have hpair : ((makeZeroMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256)).map
                      fun F => F.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F d|).sum =
                      F1.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F1 d| +
                      F2.fac * |∑ d ∈ R.divisors, R.coefficient d * famNonprincipal x ((hi16 : ℝ) / 16) F2 d| := by
                    dsimp only [F1, F2, makeZeroMedPair]; simp
                  rw [hpair]; simp only [Nat.cast_add, add_div, add_mul]
                  exact add_le_add hnp1_b hnp2_b
            · rw [show (!(winMatches wPhi lo2 a2 M0_256 (M0_256 + W0_256) && winMatches wPsi M0_256 (M0_256 + W0_256) b3 (b3 + u256))) = true by
                cases h1 : winMatches wPhi lo2 a2 M0_256 (M0_256 + W0_256) <;> cases h2 : winMatches wPsi M0_256 (M0_256 + W0_256) b3 (b3 + u256) <;> simp_all,
                ite_eq_left rfl] at heval; simp at heval
    · rw [show (!(decide (4352 ≤ lo2 ∧ M0_256 + W0_256 ≤ 2000000))) = true by simp [hc], ite_eq_left rfl] at heval; simp at heval
  · rw [show (!(decide (3 * ky16 < hi16))) = true by simp [h3y], ite_eq_left rfl] at heval
    have hv := (Option.some.inj heval).symm; subst hv
    have h3y_not : ¬ (3 * ((ky16 : ℝ) / 16) < (hi16 : ℝ) / 16) := by
      have : (hi16 : ℝ) ≤ 3 * (ky16 : ℝ) := by exact_mod_cast (show hi16 ≤ 3 * ky16 by omega)
      linarith
    dsimp only [fams]; rw [ite_eq_right h3y_not]; simp
private theorem evalSwZeroTotNat12_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    {winTbl : WinTree} (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x kz16 Vz_lb zeroTot12 : ℕ} {c : SwCellCert}
    (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (c.lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (c.hi16 : ℝ) / 16)
    (hD : 0 < c.d256) (hW : 0 < c.w256) (hU : 0 < c.u256) (h4352 : 4352 ≤ 16 * c.ky16 - c.d256)
    (hVz : (Vz_lb : ℝ) / (S12 : ℝ) ≤ CellSpec.volume (CellSpec.cut kz16)) (hVp : 0 < Vz_lb)
    (heval : evalSwZeroTotNat12 cfg winTbl kz16 Vz_lb c = some zeroTot12) :
    let fams0 := if 3 * ((c.ky16 : ℝ) / 16) < (c.hi16 : ℝ) / 16
      then makeZeroMedPair ((c.ky16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) ((c.d256 : ℝ) / 256) ((c.w256 : ℝ) / 256) ((c.u256 : ℝ) / 256)
      else []
    ∃ pairs0 : List (SmoothTripleFam × ℝ × ChenSections.UpperBranchWeights.DivisorRow),
      pairs0.map Prod.fst = fams0 ∧
      (∀ t ∈ pairs0,
        t.1.Valid ∧
        t.2.1 + 2 ≤ (((CellSpec.cut kz16 + 1) * (CellSpec.cut c.ky16 + 1) ^ 2 : ℕ) : ℝ) ∧
        ∀ n : ℕ, (if ∀ q ∈ eligiblePrimes 2 t.2.1, ¬ q ∣ n then 1 else 0) ≤ t.2.2.value n) ∧
      (pairs0.map fun t => t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d * famAP x ((c.hi16 : ℝ) / 16) t.1 d).sum ≤
        ((zeroTot12 : ℝ) / (S12 : ℝ)) * (((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16)) := by
  intro fams0
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hyl2 : Real.log 2 + (c.d256 : ℝ) / 256 < (c.ky16 : ℝ) / 16 := by
    have h1 : (17 : ℝ) ≤ ((16 * c.ky16 - c.d256 : ℕ) : ℝ) / 256 := by
      have : (4352 : ℝ) ≤ ((16 * c.ky16 - c.d256 : ℕ) : ℝ) := by exact_mod_cast h4352
      linarith
    rw [Nat.cast_sub (by omega : c.d256 ≤ 16 * c.ky16)] at h1; push_cast at h1
    linarith [Real.log_two_lt_d9]
  unfold evalSwZeroTotNat12 at heval; dsimp only at heval
  by_cases h3y : 3 * c.ky16 < c.hi16
  · have h3yR : 3 * ((c.ky16 : ℝ) / 16) < (c.hi16 : ℝ) / 16 := by
      have : (3 * c.ky16 : ℝ) < (c.hi16 : ℝ) := by exact_mod_cast h3y
      linarith
    rw [show (!(decide (3 * c.ky16 < c.hi16))) = false by rw [decide_eq_true h3y]; rfl, ite_eq_right (by decide)] at heval
    dsimp only [fams0]; rw [ite_eq_left h3yR]
    set kzsw16 := c.jzSw * cfg.step16
    by_cases hc : 72 ≤ kzsw16 ∧ 16 * kzsw16 + c.d256 < 16 * c.ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * c.ky16
    · rw [show (!(decide (72 ≤ kzsw16 ∧ 16 * kzsw16 + c.d256 < 16 * c.ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * c.ky16))) = false by
          rw [decide_eq_true hc]; rfl, ite_eq_right (by decide)] at heval
      cases hsnS : lookupSnap? cfg c.jzSw with
      | none => simp [hsnS] at heval
      | some snSw =>
        simp only [hsnS] at heval
        cases hgp : lookupGap? snSw true c.K_sw with
        | none => simp [hgp] at heval
        | some gU_sw =>
          cases hm0 : lookupM0? snSw true c.K_sw with
          | none => simp [hgp, hm0] at heval
          | some p0 =>
            rcases p0 with ⟨m0, d0⟩
            cases hm1 : lookupM1? snSw true c.K_sw with
            | none => simp [hgp, hm0, hm1] at heval
            | some p1 =>
              rcases p1 with ⟨m1, d1⟩
              cases hzp : evalSwZeroPrinNat12 c.ky16 c.lo16 c.hi16 c.d256 c.u256 c.n0 with
              | none => simp [hgp, hm0, hm1, hzp] at heval
              | some zeroPrin12 =>
                simp only [hgp, hm0, hm1, hzp] at heval
                cases hznp : evalSwZeroNonprinNat12 cfg.step16 c.ky16 c.lo16 c.hi16 c.d256 c.w256 c.u256
                    c.K_sw m0 d0 m1 d1 Vz_lb c.zPhi c.zPsi winTbl with
                | none => simp [hznp] at heval
                | some zeroNp12 =>
                  simp only [hznp] at heval
                  have hv := (Option.some.inj heval).symm; subst hv
                  obtain ⟨hsnS_m, hsnS_jz⟩ := lookupSnap_mem hsnS
                  have hvS := hreg.2 snSw hsnS_m; rw [hsnS_jz] at hvS
                  obtain ⟨qg, hqg_m, hqg_u, hqg_k, hqg_l⟩ := lookupGap_mem hgp
                  obtain ⟨q0, hq0_m, hq0_u, hq0_k, hq0_M, hq0_D⟩ := lookupM0_mem hm0
                  obtain ⟨q1, hq1_m, hq1_u, hq1_k, hq1_M, hq1_D⟩ := lookupM1_mem hm1
                  have hgU := hvS.2.2.1 qg hqg_m; rw [hqg_u, hqg_k, hqg_l] at hgU
                  have hM0b := hvS.2.2.2.1 q0 hq0_m; rw [hq0_u, hq0_k, hq0_M, hq0_D] at hM0b
                  have hM1b := hvS.2.2.2.2 q1 hq1_m; rw [hq1_u, hq1_k, hq1_M, hq1_D] at hM1b
                  have hz_pr := evalSwZeroPrinNat12_sound H (w256 := c.w256) (by omega) hlo hhi hD hW hU hc.2.1 hzp (binGate (exactDeg cfg.step16) c.K_sw)
                  have hz_np := evalSwZeroNonprinNat12_sound H hwin hx hreg.1 hc.1 hlo hhi hD hW hU hc.2.1 hM0b.1 hM0b.2 hM1b.1 hM1b.2 hznp
                  dsimp only at hz_pr hz_np
                  rw [ite_eq_left h3yR] at hz_pr hz_np
                  set zFams := makeZeroMedPair ((c.ky16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) ((c.d256 : ℝ) / 256) ((c.w256 : ℝ) / 256) ((c.u256 : ℝ) / 256)
                  have hz_val : ∀ F ∈ zFams, F.Valid :=
                    makeZeroMedPair_valid (by positivity) (by positivity) (by positivity) hyl2 h3yR
                  set R0 := stoppedRow (binGate (exactDeg cfg.step16) c.K_sw) true (CellSpec.cut kzsw16)
                  have hap0 := switched_subfams_ap_le (exactDeg cfg.step16) (z := CellSpec.cut kz16)
                    (z_sw := CellSpec.cut kzsw16) (K_sw := c.K_sw) (hi := (c.hi16 : ℝ) / 16)
                    (Vz_lb := (Vz_lb : ℝ) / (S12 : ℝ)) (Vzsw_ub := (snSw.volUB12 : ℝ) / (S12 : ℝ))
                    (gU_sw := (gU_sw : ℝ) / (S : ℝ)) (I_ub := (zeroPrin12 : ℝ) / (S12 : ℝ))
                    (np_ub := (zeroNp12 : ℝ) / (S12 : ℝ))
                    hx zFams hz_val hVz (div_pos (by exact_mod_cast hVp) hS12) hvS.2.1 hgU
                    (by positivity) (by positivity) hz_pr hz_np
                  set vRatio12 := divCeil (snSw.volUB12 * S12) Vz_lb
                  set onePlusG12 := S12 + divCeil (gU_sw * S12) S
                  set prinScaled12 := divCeil (divCeil (vRatio12 * onePlusG12) S12 * zeroPrin12) S12
                  have hvRat : ((snSw.volUB12 : ℝ) / (S12 : ℝ)) / ((Vz_lb : ℝ) / (S12 : ℝ)) ≤ (vRatio12 : ℝ) / (S12 : ℝ) :=
                    div12_ceil_le (by positivity) hVp le_rfl le_rfl
                  have h1g : 1 + (gU_sw : ℝ) / (S : ℝ) ≤ (onePlusG12 : ℝ) / (S12 : ℝ) := by
                    dsimp only [onePlusG12]; rw [Nat.cast_add, add_div, div_self hS12.ne']
                    have hc' := div_le_div_of_nonneg_right (divCeil_sound (a := gU_sw * S12) (b := S) S_pos) hS12.le
                    exact add_le_add le_rfl ((le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc')
                  have hsc_le : (((snSw.volUB12 : ℝ) / (S12 : ℝ)) / ((Vz_lb : ℝ) / (S12 : ℝ))) *
                        (1 + (gU_sw : ℝ) / (S : ℝ)) * ((zeroPrin12 : ℝ) / (S12 : ℝ)) ≤ (prinScaled12 : ℝ) / (S12 : ℝ) :=
                    mul12_ceil_le (by positivity) (by positivity) (mul12_ceil_le (by positivity) (by positivity) hvRat h1g) le_rfl
                  have hWV_nn : 0 ≤ ((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16) :=
                    mul_nonneg (by positivity) (le_trans (by positivity) hVz)
                  set pairs0 : List (SmoothTripleFam × ℝ × ChenSections.UpperBranchWeights.DivisorRow) :=
                    zFams.map fun F => (F, ((CellSpec.cut kzsw16 + 1 : ℕ) : ℝ), R0)
                  refine ⟨pairs0, ?_, ?_, ?_⟩
                  · dsimp only [pairs0]; rw [List.map_map]; exact List.map_id _
                  · intro t ht
                    obtain ⟨F, hFm, rfl⟩ := List.mem_map.mp ht
                    exact ⟨hz_val F hFm, cut_T_bound_of_le hc.1 hc.2.2,
                      fun n => by convert (stoppedRow_pointwise (binGate (exactDeg cfg.step16) c.K_sw) (CellSpec.cut kzsw16) n).2⟩
                  · have h0_eq : (pairs0.map fun t => t.1.fac * ∑ d ∈ t.2.2.divisors, t.2.2.coefficient d * famAP x ((c.hi16 : ℝ) / 16) t.1 d).sum =
                        (zFams.map fun F => F.fac * ∑ d ∈ R0.divisors, R0.coefficient d * famAP x ((c.hi16 : ℝ) / 16) F d).sum := by
                      dsimp only [pairs0]; rw [List.map_map]; rfl
                    rw [h0_eq]
                    refine hap0.trans (mul_le_mul_of_nonneg_right ?_ hWV_nn)
                    rw [Nat.cast_add, add_div]; linarith
    · rw [show (!(decide (72 ≤ kzsw16 ∧ 16 * kzsw16 + c.d256 < 16 * c.ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * c.ky16))) = true by
          rw [decide_eq_false hc]; rfl, ite_eq_left rfl] at heval; simp at heval
  · rw [show (!(decide (3 * c.ky16 < c.hi16))) = true by simp [h3y], ite_eq_left rfl] at heval
    have hv := (Option.some.inj heval).symm; subst hv
    have h3y_not : ¬ (3 * ((c.ky16 : ℝ) / 16) < (c.hi16 : ℝ) / 16) := by
      have : (c.hi16 : ℝ) ≤ 3 * (c.ky16 : ℝ) := by exact_mod_cast (show c.hi16 ≤ 3 * c.ky16 by omega)
      linarith
    dsimp only [fams0]; rw [ite_eq_right h3y_not]
    exact ⟨[], rfl, (fun _ hm => nomatch hm), by simp⟩
theorem checkSwCellNat_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    {winTbl : WinTree} (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {c : SwCellCert} (hchk : checkSwCellNat cfg winTbl c = true)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (c.lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (c.hi16 : ℝ) / 16) :
    (∑ p ∈ sifted x (CellSpec.cut (c.jzOrd * cfg.step16)),
      switchedWeight (CellSpec.cut c.ky16) (p + 2) (profile x ((c.hi16 : ℝ) / 16) (p + 2))) ≤
      ((c.swUB8 : ℝ) / (S8 : ℝ)) * ((x : ℝ) / 6 * CellSpec.volume (CellSpec.cut (c.jzOrd * cfg.step16))) - 3 := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  unfold checkSwCellNat at hchk; dsimp only at hchk
  set kz16 := c.jzOrd * cfg.step16
  by_cases h1 : 72 ≤ kz16 ∧ 272 ≤ c.ky16 ∧ c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600
  · rw [show (!(decide (72 ≤ kz16 ∧ 272 ≤ c.ky16 ∧ c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600))) = false by simp [h1], ite_eq_right (by decide)] at hchk
    by_cases h2 : 0 < c.d256 ∧ 0 < c.w256 ∧ 0 < c.u256 ∧ 4352 ≤ 16 * c.ky16 - c.d256
    · rw [show (!(decide (0 < c.d256 ∧ 0 < c.w256 ∧ 0 < c.u256 ∧ 4352 ≤ 16 * c.ky16 - c.d256))) = false by simp [h2], ite_eq_right (by decide)] at hchk
      cases hsnO : lookupSnap? cfg c.jzOrd with
      | none => simp [hsnO] at hchk
      | some snOrd =>
        simp only [hsnO] at hchk
        by_cases hVp : 0 < snOrd.volLB12
        · rw [show (!(decide (0 < snOrd.volLB12))) = false by simp [hVp], ite_eq_right (by decide)] at hchk
          cases hbr : evalSwBreakLoop cfg kz16 c.ky16 c.lo16 c.hi16 c.d256 c.w256 c.u256 c.nQ c.nP
              snOrd.volLB12 winTbl kz16 c.breaks with
          | none => simp [hbr] at hchk
          | some brRes =>
            rcases brRes with ⟨endQ, medTot12⟩
            cases hz0 : evalSwZeroTotNat12 cfg winTbl kz16 snOrd.volLB12 c with
            | none => simp [hbr, hz0] at hchk
            | some zeroTot12 =>
              simp only [hbr, hz0] at hchk
              by_cases hcov : min c.ky16 (c.hi16 - 2 * c.ky16) ≤ endQ
              · rw [show (!(decide (min c.ky16 (c.hi16 - 2 * c.ky16) ≤ endQ))) = false by simp [hcov], ite_eq_right (by decide)] at hchk
                rw [decide_eq_true_eq] at hchk
                obtain ⟨hsnO_m, hsnO_jz⟩ := lookupSnap_mem hsnO
                have hvO := hreg.2 snOrd hsnO_m; rw [hsnO_jz] at hvO
                obtain ⟨_, hbr_val, hbr_cov, pairsMed, hpM_map, hpM_ok, hpM_ap⟩ :=
                  evalSwBreakLoop_sound H hreg hwin hx h1.2.2.2 hlo hhi h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 hvO.1 hVp
                    c.breaks kz16 endQ medTot12 hbr
                obtain ⟨pairs0, hp0_map, hp0_ok, hp0_ap⟩ :=
                  evalSwZeroTotNat12_sound H hreg hwin hx hlo hhi h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 hvO.1 hVp hz0
                have hz90 : 90 ≤ CellSpec.cut kz16 := by
                  have h72 : CellSpec.cut 72 = 90 := by
                    rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
                  have hm : CellSpec.cut 72 ≤ CellSpec.cut kz16 := by
                    unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h1.1) (by norm_num)))
                  omega
                have hzl_gt : (kz16 : ℝ) / 16 < Real.log ((CellSpec.cut kz16 + 1 : ℕ) : ℝ) := by
                  have hgt : Real.exp ((kz16 : ℝ) / 16) < ((CellSpec.cut kz16 + 1 : ℕ) : ℝ) := by
                    unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
                  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hgt
                have hyl_lo : Real.log (CellSpec.cut c.ky16 : ℝ) ≤ (c.ky16 : ℝ) / 16 :=
                  (SwitchedPrincipalBridgeProto.cut_log_bounds (by omega)).2
                have hyl_hi : (c.ky16 : ℝ) / 16 ≤ Real.log ((CellSpec.cut c.ky16 + 1 : ℕ) : ℝ) := by
                  have hlt : Real.exp ((c.ky16 : ℝ) / 16) < ((CellSpec.cut c.ky16 + 1 : ℕ) : ℝ) := by
                    unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
                  exact ((Real.lt_log_iff_exp_lt (by positivity)).mpr hlt).le
                have hyl2 : Real.log 2 + (c.d256 : ℝ) / 256 < (c.ky16 : ℝ) / 16 := by
                  have h1' : (17 : ℝ) ≤ ((16 * c.ky16 - c.d256 : ℕ) : ℝ) / 256 := by
                    have : (4352 : ℝ) ≤ ((16 * c.ky16 - c.d256 : ℕ) : ℝ) := by exact_mod_cast h2.2.2.2
                    linarith
                  rw [Nat.cast_sub (by omega : c.d256 ≤ 16 * c.ky16)] at h1'; push_cast at h1'
                  linarith [Real.log_two_lt_d9]
                have hkz_pos : (0 : ℝ) < (kz16 : ℝ) / 16 := by
                  have h72R : (72 : ℝ) ≤ (kz16 : ℝ) := by exact_mod_cast h1.1
                  linarith
                have hcd_pos : 0 < c.d256 := h2.1
                have hcw_pos : 0 < c.w256 := h2.2.1
                have hcu_pos : 0 < c.u256 := h2.2.2.1
                set pairs := pairsMed ++ pairs0
                have hp_map : pairs.map Prod.fst =
                    buildSwitchedFams ((c.ky16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) ((c.d256 : ℝ) / 256)
                      ((c.w256 : ℝ) / 256) ((c.u256 : ℝ) / 256)
                      (c.breaks.map fun br => (((br.ql16 : ℝ) / 16), ((br.qr16 : ℝ) / 16))) := by
                  dsimp only [pairs, buildSwitchedFams]; rw [List.map_append, hpM_map, hp0_map]
                have hsift := switched_sifted_le_multi_rows (x := x) (z := CellSpec.cut kz16)
                  (y := CellSpec.cut c.ky16) (b := (c.hi16 : ℝ) / 16) (by omega) hhi pairs
                  (fun t ht => by
                    rcases List.mem_append.mp ht with hm | h0
                    · exact hpM_ok t hm
                    · exact hp0_ok t h0)
                  (fun p hp => by
                    have hsrc := switched_source_le_families (W_cap := (c.w256 : ℝ) / 256) (U := (c.u256 : ℝ) / 256)
                      (by omega) hhi (by omega) le_rfl hyl_lo hyl_hi
                      (by positivity) (by positivity) (by positivity) hyl2 hbr_val
                      (fun v hv1 hv2 hv3 => hbr_cov v (hzl_gt.trans_le hv1) (by
                        by_cases h2y : 2 * c.ky16 ≤ c.hi16
                        · have hmin : min ((c.ky16 : ℝ) / 16) ((c.hi16 : ℝ) / 16 - 2 * ((c.ky16 : ℝ) / 16)) ≤ (endQ : ℝ) / 16 := by
                            by_cases hle : c.ky16 ≤ c.hi16 - 2 * c.ky16
                            · have h1R : (c.ky16 : ℝ) ≤ (endQ : ℝ) := by exact_mod_cast (show c.ky16 ≤ endQ by omega)
                              exact (min_le_left _ _).trans (by linarith)
                            · have h2R : ((c.hi16 - 2 * c.ky16 : ℕ) : ℝ) ≤ (endQ : ℝ) := by exact_mod_cast (show c.hi16 - 2 * c.ky16 ≤ endQ by omega)
                              rw [Nat.cast_sub h2y] at h2R; push_cast at h2R
                              exact (min_le_right _ _).trans (by linarith)
                          exact (le_min hv2 hv3).trans hmin
                        · have hneg : (c.hi16 : ℝ) / 16 - 2 * ((c.ky16 : ℝ) / 16) < 0 := by
                            have : (c.hi16 : ℝ) < 2 * (c.ky16 : ℝ) := by exact_mod_cast (show c.hi16 < 2 * c.ky16 by omega)
                            linarith
                          have hpos_v : 0 < v := lt_trans hkz_pos (hzl_gt.trans_le hv1)
                          linarith)) hp
                    have hrew : (pairs.map fun t => t.1.fac * famWeight x ((c.hi16 : ℝ) / 16) t.1 (p + 2)).sum =
                        ((pairs.map Prod.fst).map fun F => F.fac * famWeight x ((c.hi16 : ℝ) / 16) F (p + 2)).sum := by
                      rw [List.map_map]; rfl
                    rw [hrew, hp_map]; exact hsrc)
                have hW_pos : (0 : ℝ) < (x : ℝ) / 6 := by positivity
                have hVz_lb_pos : (0 : ℝ) < (snOrd.volLB12 : ℝ) / (S12 : ℝ) := div_pos (by exact_mod_cast hVp) hS12
                have hWV_pos : 0 < ((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16) :=
                  mul_pos hW_pos (hVz_lb_pos.trans_le hvO.1)
                have hfee3 : (3 : ℝ) ≤ ((divCeil (18 * expUB64 (4 * c.lo16) * S12) snOrd.volLB12 : ℕ) : ℝ) / (S12 : ℝ) *
                    (((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16)) := by
                  have hexp_x : Real.exp ((c.lo16 : ℝ) / 16) ≤ (x : ℝ) :=
                    (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < x by omega))).mp hlo
                  have h18 : 3 / ((x : ℝ) / 6) ≤ 18 * ((expUB64 (4 * c.lo16) : ℝ) / (S12 : ℝ)) := by
                    have h1' : 3 / ((x : ℝ) / 6) = 18 / (x : ℝ) := by ring
                    rw [h1']
                    have h2' : 18 / (x : ℝ) ≤ 18 * Real.exp (-(c.lo16 : ℝ) / 16) := by
                      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
                      exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hexp_x
                    have he := expUB64_sound (4 * c.lo16)
                    have harg : -((4 * c.lo16 : ℕ) : ℝ) / 64 = -(c.lo16 : ℝ) / 16 := by push_cast; ring
                    rw [harg] at he
                    exact h2'.trans (mul_le_mul_of_nonneg_left he (by norm_num))
                  have h3div : 3 / (((x : ℝ) / 6) * ((snOrd.volLB12 : ℝ) / (S12 : ℝ))) ≤
                      (divCeil (18 * expUB64 (4 * c.lo16) * S12) snOrd.volLB12 : ℝ) / (S12 : ℝ) := by
                    rw [← div_div]
                    exact div12_ceil_le (by positivity) hVp (h18.trans_eq (by push_cast; ring)) le_rfl
                  have h3_le : (3 : ℝ) ≤ (3 / (((x : ℝ) / 6) * ((snOrd.volLB12 : ℝ) / (S12 : ℝ)))) *
                      (((x : ℝ) / 6) * CellSpec.volume (CellSpec.cut kz16)) := by
                    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hW_pos hVz_lb_pos)]
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvO.1 hW_pos.le) (by norm_num)
                  exact h3_le.trans (mul_le_mul_of_nonneg_right h3div hWV_pos.le)
                have hsw_eq : (c.swUB8 : ℝ) / (S8 : ℝ) = ((c.swUB8 * 10000 : ℕ) : ℝ) / (S12 : ℝ) := by
                  unfold S12 S8; push_cast; ring
                have hchkR : ((medTot12 : ℝ) / (S12 : ℝ) + (zeroTot12 : ℝ) / (S12 : ℝ) +
                    (divCeil (18 * expUB64 (4 * c.lo16) * S12) snOrd.volLB12 : ℝ) / (S12 : ℝ)) ≤
                    (c.swUB8 : ℝ) / (S8 : ℝ) := by
                  rw [hsw_eq]
                  have h1' := div_le_div_of_nonneg_right (by exact_mod_cast hchk :
                    ((medTot12 + zeroTot12 + divCeil (18 * expUB64 (4 * c.lo16) * S12) snOrd.volLB12 : ℕ) : ℝ) ≤
                      ((c.swUB8 * 10000 : ℕ) : ℝ)) hS12.le
                  simp only [Nat.cast_add, add_div] at h1'; exact h1'
                have hmul_b := mul_le_mul_of_nonneg_right hchkR hWV_pos.le
                dsimp only [pairs] at hsift
                rw [List.map_append, List.sum_append] at hsift
                linarith [hsift, hpM_ap, hp0_ap, hfee3, hmul_b]
              · rw [show (!(decide (min c.ky16 (c.hi16 - 2 * c.ky16) ≤ endQ))) = true by simp [hcov], ite_eq_left rfl] at hchk; simp at hchk
        · rw [show (!(decide (0 < snOrd.volLB12))) = true by simp [hVp], ite_eq_left rfl] at hchk; simp at hchk
    · rw [show (!(decide (0 < c.d256 ∧ 0 < c.w256 ∧ 0 < c.u256 ∧ 4352 ≤ 16 * c.ky16 - c.d256))) = true by simp [h2], ite_eq_left rfl] at hchk; simp at hchk
  · rw [show (!(decide (72 ≤ kz16 ∧ 272 ≤ c.ky16 ∧ c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600))) = true by simp [h1], ite_eq_left rfl] at hchk; simp at hchk
end MidZoneSwCheck
