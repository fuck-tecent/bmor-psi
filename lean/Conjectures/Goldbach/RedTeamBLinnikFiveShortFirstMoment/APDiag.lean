import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDiagLog
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair

/-!
The multiplicative mean and fourth moment below are adapted from the #2753
authors' BlueLinnikSubpowerTripleVariance.SieveMoment, parts ShiftDispMultSum
and ShiftDispFourth. We keep the fixed progression throughout the unweighted
sum and put the reciprocal totient in the leading constant only after fixing
the modulus. The exponent and all other constants are independent of it.
-/

noncomputable section
open MeasureTheory Finset Filter GBLin.ShiftDisp GBLin.ShiftSel
open scoped ContDiff
namespace Five.AP

private def progression (M s N : ℕ) := (Icc 1 N).filter fun n : ℕ => (n : ZMod M) = s

private theorem ap_product :
    ∃ C : ℝ, ∃ K : ℕ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, s.Coprime M → ∀ R : ℕ, 2 ≤ R → R ≤ N →
      ∀ A : ℝ, 0 ≤ A →
        (∑ n ∈ progression M s N, ∏ p ∈ (Nat.primesLE R).filter (fun p => p ∣ n),
            (mw A (Real.log R) p) ^ 4) ≤
          (C / M.totient) * N / Real.log R * (1 + A) ^ K := by
  obtain ⟨C3, hC3, hG3a⟩ := pieceG3a
  obtain ⟨C4, K, hC4, hG3b⟩ := pieceG3b
  refine ⟨66 * C3 * C4, K, by positivity, ?_⟩
  intro M hM
  have hp : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  let C1 : ℝ := 66 / M.totient
  have hC1 : 0 < C1 := by unfold C1; positivity
  filter_upwards [ap_log M hM] with N hG1 s hs R hR hRN A hA
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hLpos : 0 < Real.log R := Real.log_pos hR1
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  set L := Real.log R with hL
  set h : ℕ → ℝ := fun p => if p ≤ R then (mw A L p) ^ 4 else 1 with hh
  have h0 : ∀ p, 0 ≤ h p := by
    intro p
    simp only [hh]
    split_ifs
    · exact pow_nonneg (sdms_mw_nonneg hA hLpos.le p) 4
    · norm_num
  have h16 : ∀ p, h p ≤ 16 := by
    intro p
    simp only [hh]
    split_ifs
    · have h0' := sdms_mw_nonneg hA hLpos.le p
      have h2' := sdms_mw_le_two A L p
      calc (mw A L p) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h0' h2' 4
        _ = 16 := by norm_num
    · norm_num
  have hrw : ∀ n ∈ progression M s N, ∏ p ∈ (Nat.primesLE R).filter (fun p => p ∣ n), (mw A L p) ^ 4 =
      ∏ p ∈ n.primeFactors, h p := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (mem_filter.mp hn).1).1; omega
    exact sdms_prod_filter_dvd R n hn0 (fun p => (mw A L p) ^ 4)
  rw [Finset.sum_congr rfl hrw]
  have hP3a := hG3a R N hR hRN
  have hP3b := hG3b R hR A hA
  have hnn1 : 0 ≤ ∏ p ∈ Nat.primesLE R, (1 + (mw A L p) ^ 4 / ((p : ℝ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 0 ≤ (mw A L p) ^ 4 / ((p : ℝ) - 1) :=
      div_nonneg (pow_nonneg (sdms_mw_nonneg hA hLpos.le p) 4) (by linarith)
    linarith
  have hnn2 : 0 ≤ ∏ p ∈ (Nat.primesLE N).filter (fun p => R < p), ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
    exact div_nonneg (by linarith) (by linarith)
  have hpre : 0 ≤ C1 * (N : ℝ) / Real.log N := by positivity
  calc ∑ n ∈ progression M s N, ∏ p ∈ n.primeFactors, h p
      ≤ C1 * N / Real.log N * ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / m :=
        hG1 s hs h h0 h16
    _ ≤ C1 * N / Real.log N * ∏ p ∈ Nat.primesLE N, (1 + h p / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (pieceG2 h h0 N) hpre
    _ = C1 * N / Real.log N * ((∏ p ∈ Nat.primesLE R, (1 + (mw A L p) ^ 4 / ((p : ℝ) - 1))) *
          ∏ p ∈ (Nat.primesLE N).filter (fun p => R < p), ((p : ℝ) / ((p : ℝ) - 1))) := by
        rw [← sdms_prod_split R N hRN (fun p => (mw A L p) ^ 4)]
    _ ≤ C1 * N / Real.log N * ((C4 * (1 + A) ^ K) * (C3 * Real.log N / L)) := by
        apply mul_le_mul_of_nonneg_left _ hpre
        exact mul_le_mul hP3b hP3a hnn2 (by positivity)
    _ = C1 * C3 * C4 * N / L * (1 + A) ^ K := by
        field_simp
    _ = _ := by unfold C1; ring

private theorem fourth_ap (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u)
    (hu1 : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 1 ≤ Q →
      ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, s.Coprime Q → ∀ R : ℕ, 2 ≤ R → R ≤ N →
        (∑ n ∈ progression Q s N, |Bsum u R n| ^ 4) ≤ C / Q.totient * N * Real.log N ^ 3 := by
  obtain ⟨ψ, hψc, hψint, hψrep⟩ := pieceC u hu hsupp
  obtain ⟨C, K, hC, hG⟩ := ap_product
  obtain ⟨CH, hCH, hHb⟩ := pieceH
  have hψn : Integrable (fun v => ‖ψ v‖) := by simpa using hψint 0
  have hψi : Integrable ψ := (integrable_norm_iff hψc.aestronglyMeasurable).mp hψn
  set K0 : ℝ := ∫ v, ‖ψ v‖ with hK0
  set JK : ℝ := ∫ v, ‖ψ v‖ * (1 + |v|) ^ K with hJK
  have hK0n : 0 ≤ K0 := integral_nonneg fun v => norm_nonneg _
  have hJKn : 0 ≤ JK :=
    integral_nonneg fun v => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
  refine ⟨CH ^ 4 * K0 ^ 3 * (C * (2 * Real.pi) ^ K * JK), by positivity, ?_⟩
  intro Q hQ
  have hp : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  let CG : ℝ := C / Q.totient
  have hCG : 0 < CG := by unfold CG; positivity
  filter_upwards [hG Q hQ] with N hGb s hs R hR hRN
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  have hLpos : 0 < Real.log R := Real.log_pos hR1
  have hLN : Real.log R ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast hRN)
  set L := Real.log R with hL
  set P := Nat.primesLE R with hP
  set M : ℝ := ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) with hM
  have hPprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hMn : 0 ≤ M := prod_nonneg fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPprime p hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hGabs : ∀ (S : Finset ℕ) (v : ℝ), |sdfG L S v| ≤ 2 ^ S.card := fun S v => by
    rw [abs_of_nonneg (sdfG_nonneg hLpos.le S v)]; exact sdfG_le hLpos.le S v
  have hGabs4 : ∀ (S : Finset ℕ) (v : ℝ), |sdfG L S v ^ 4| ≤ (2 ^ S.card) ^ 4 := fun S v => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGabs S v) 4
  -- pointwise bound for `|B(n)|`
  have hstep : ∀ n ∈ progression Q s N,
      |Bsum u R n| ≤ M * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have h1 : Bsum u R n =
        ∑ T ∈ P.powerset, (∏ p ∈ T, aloc p n) * u ((∑ p ∈ T, Real.log p) / L) := by
      rw [← pieceB R hR u hu1 (fun T => ∏ p ∈ T, aloc p n)]
      unfold Bsum
      apply sum_congr rfl
      intro q _
      by_cases hsq : Squarefree q
      · rw [ite_eq_left hsq, ← pieceA q n hn1 hsq]
        ring
      · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    have h2 := pieceD u ψ hψi hψrep P L (fun p => aloc p n)
    rw [← h1] at h2
    have hcont : Continuous (fun v => M * sdfG L (P.filter (fun p => p ∣ n)) v) :=
      continuous_const.mul (sdfG_cont L (P.filter (fun p => p ∣ n)))
    have hint : Integrable (fun v => ‖ψ v‖ * (M * sdfG L (P.filter (fun p => p ∣ n)) v)) := by
      refine sdf_integrable_mul hψn hcont
        (c := M * 2 ^ (P.filter (fun p => p ∣ n)).card) fun v => ?_
      rw [abs_mul, abs_of_nonneg hMn]
      exact mul_le_mul_of_nonneg_left (hGabs _ v) hMn
    calc |Bsum u R n| = ‖((Bsum u R n : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∫ v : ℝ, ψ v * ∏ p ∈ P, (1 + ((aloc p n : ℝ) : ℂ) * ee (v * (Real.log p / L)))‖ := by
          rw [h2]
      _ ≤ ∫ v, ‖ψ v‖ * (M * sdfG L (P.filter (fun p => p ∣ n)) v) := by
          refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun v => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (pieceE P hPprime n v L hLpos) (norm_nonneg _)
      _ = M * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v := by
          rw [← integral_const_mul]
          congr 1
          funext v
          ring
  -- fourth power via Hölder
  have hstep4 : ∀ n ∈ progression Q s N, |Bsum u R n| ^ 4 ≤
      M ^ 4 * (K0 ^ 3 * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) := by
    intro n hn
    have hI := pieceF (fun v => ‖ψ v‖) (sdfG L (P.filter (fun p => p ∣ n)))
      (fun v => norm_nonneg _) (sdfG_nonneg hLpos.le _) hψn (sdfG_cont L _)
      ⟨_, sdfG_le hLpos.le _⟩
    have hIn : 0 ≤ ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v :=
      integral_nonneg fun v => mul_nonneg (norm_nonneg _) (sdfG_nonneg hLpos.le _ v)
    calc |Bsum u R n| ^ 4 ≤ (M * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hstep n hn) 4
      _ = M ^ 4 * (∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v) ^ 4 := by ring
      _ ≤ M ^ 4 * (K0 ^ 3 * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) :=
          mul_le_mul_of_nonneg_left hI (pow_nonneg hMn 4)
  -- integrability of the summands
  have hintn : ∀ n ∈ progression Q s N,
      Integrable (fun v => ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) := fun n _ =>
    sdf_integrable_mul hψn ((sdfG_cont L _).pow 4) (hGabs4 _)
  -- the multiplicative mean
  have hmean : ∀ v : ℝ, ∑ n ∈ progression Q s N, sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 ≤
      CG * N / L * (2 * Real.pi) ^ K * (1 + |v|) ^ K := by
    intro v
    have h0 : 0 ≤ 2 * Real.pi * |v| := by positivity
    have hb := hGb s hs R hR hRN (2 * Real.pi * |v|) h0
    have hpow : ∀ n ∈ progression Q s N, sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 =
        ∏ p ∈ (Nat.primesLE R).filter (fun p => p ∣ n), (mw (2 * Real.pi * |v|) (Real.log R) p) ^ 4 :=
      fun n _ => by unfold sdfG; rw [prod_pow]
    rw [sum_congr rfl hpow]
    refine hb.trans ?_
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hbase : 1 + 2 * Real.pi * |v| ≤ 2 * Real.pi * (1 + |v|) := by
      nlinarith [abs_nonneg v]
    have hcoef : 0 ≤ CG * N / L := by positivity
    calc CG * N / Real.log R * (1 + 2 * Real.pi * |v|) ^ K
        ≤ CG * N / L * (2 * Real.pi * (1 + |v|)) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase K) hcoef
      _ = CG * N / L * (2 * Real.pi) ^ K * (1 + |v|) ^ K := by rw [mul_pow]; ring
  have hsumint : ∫ v, ∑ n ∈ progression Q s N, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 ≤
      CG * N / L * (2 * Real.pi) ^ K * JK := by
    have hJint : Integrable (fun v => ‖ψ v‖ * (1 + |v|) ^ K) := hψint K
    calc ∫ v, ∑ n ∈ progression Q s N, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4
        ≤ ∫ v, CG * N / L * (2 * Real.pi) ^ K * (‖ψ v‖ * (1 + |v|) ^ K) := by
          refine integral_mono (integrable_finsetSum _ hintn) (hJint.const_mul _) fun v => ?_
          simp only
          rw [← mul_sum]
          calc ‖ψ v‖ * ∑ n ∈ progression Q s N, sdfG L (P.filter (fun p => p ∣ n)) v ^ 4
              ≤ ‖ψ v‖ * (CG * N / L * (2 * Real.pi) ^ K * (1 + |v|) ^ K) :=
                mul_le_mul_of_nonneg_left (hmean v) (norm_nonneg _)
            _ = CG * N / L * (2 * Real.pi) ^ K * (‖ψ v‖ * (1 + |v|) ^ K) := by ring
      _ = CG * N / L * (2 * Real.pi) ^ K * JK := integral_const_mul _ _
  have hMb : M ≤ CH * L := hHb R hR
  calc ∑ n ∈ progression Q s N, |Bsum u R n| ^ 4
      ≤ ∑ n ∈ progression Q s N, M ^ 4 * (K0 ^ 3 * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) :=
        sum_le_sum hstep4
    _ = M ^ 4 * K0 ^ 3 * ∫ v, ∑ n ∈ progression Q s N, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 := by
        rw [integral_finsetSum _ hintn, mul_sum]
        apply sum_congr rfl
        intro n _
        ring
    _ ≤ M ^ 4 * K0 ^ 3 * (CG * N / L * (2 * Real.pi) ^ K * JK) :=
        mul_le_mul_of_nonneg_left hsumint (by positivity)
    _ ≤ (CH * L) ^ 4 * K0 ^ 3 * (CG * N / L * (2 * Real.pi) ^ K * JK) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hMn hMb 4) (by positivity)
    _ = CH ^ 4 * K0 ^ 3 * (CG * (2 * Real.pi) ^ K * JK) * N * L ^ 3 := by
        field_simp
    _ ≤ CH ^ 4 * K0 ^ 3 * (CG * (2 * Real.pi) ^ K * JK) * N * Real.log N ^ 3 := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos.le hLN 3) (by positivity)
    _ = _ := by unfold CG; ring

/-- A fixed reduced progression has a fourth-moment bound with uniform constant. -/
theorem diagonal (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hz : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, s.Coprime M → ∀ R : ℕ,
        (N : ℝ) ^ (0.28 : ℝ) ≤ R → R ≤ N → 0.28 * Real.log N ≤ G u R 2 →
        (∑ n ∈ Icc 1 N, if ((n : ℕ) : ZMod M) = (s : ZMod M) then (F u R (n : ℤ))^2 else 0) ≤
          C * N * Real.log N / (M.totient : ℝ) := by
  obtain ⟨C, hC, hb⟩ := fourth_ap u hu hc hz
  refine ⟨C / 0.28 ^ 2 + 1, by positivity, ?_⟩
  intro M hM
  filter_upwards [hb M hM, eventually_ge_atTop 16] with N hN h16 s hs R hNR hRN hG
  have hφ : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hh : (2 : ℝ) ≤ R := (sdfin_two_le_rpow h16 (θ := 0.28) (by norm_num)).trans hNR
  have h2 : 2 ≤ R := by exact_mod_cast hh
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    _ = (∑ n ∈ progression M s N, |Bsum u R n| ^ 4) / G u R 2 ^ 2 := by
      rw [← sum_filter, sum_div]
      refine sum_congr rfl fun n _ => ?_
      simp only [F, Int.natAbs_natCast, div_pow, ← pow_mul, Even.pow_abs (by decide : Even 4)]
    _ ≤ (C / M.totient * N * Real.log N ^ 3) / (0.28 * Real.log N) ^ 2 := by
      exact div_le_div₀ (by positivity) (hN s hs R h2 hRN) (by positivity)
        (pow_le_pow_left₀ (by positivity) hG 2)
    _ = (C / 0.28 ^ 2) * N * Real.log N / M.totient := by
      field_simp
    _ ≤ _ := by gcongr; linarith

end Five.AP
