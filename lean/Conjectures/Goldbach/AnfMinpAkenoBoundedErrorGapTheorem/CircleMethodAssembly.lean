import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.CircleMethodArcs

open Finset BigOperators MeasureTheory TZPS MaynardExpCluster

namespace AkenoGap

/-!
Final circle-method assembly: dyadic exception transfer, positivity witness extraction
(`good_of_R_pos`), pointwise error assembly (`M0_err`, `M1_err`, `Mnsqf`), Bessel `L^2`
Chebyshev bound (`M1_main`, `Minor`), and `akeno_main_of_grh`.
-/

/-- The bounded-error bounded-gap Goldbach predicate for `H = akenoHConst = 56250000`. -/
def AkenoGood (n : ℕ) : Prop :=
  ∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p < p' ∧ p' ≤ 2 * n ∧ p' - p ≤ akenoHConst ∧
    (∃ q : ℕ, q.Prime ∧ (|(2 * (n : ℤ) - (p : ℤ) - (q : ℤ))| ≤ (akenoHConst : ℤ))) ∧
    (∃ q' : ℕ, q'.Prime ∧ (|(2 * (n : ℤ) - (p' : ℤ) - (q' : ℤ))| ≤ (akenoHConst : ℤ)))

lemma good_of_R_pos {D R M n : ℕ} (hMH : akenoHConst < M) (hn1 : 2 * M ≤ n)
    (hR : ¬ (∑ m ∈ Finset.Icc M (2 * M), wSigned D R M m * thetaPrime (2 * n - m)) ≤ 0) :
    AkenoGood n := by
  have hex : ∃ m ∈ Finset.Icc M (2 * M), ¬ (wSigned D R M m * thetaPrime (2 * n - m) ≤ 0) := by
    by_contra hall
    push Not at hall
    exact hR (Finset.sum_nonpos hall)
  obtain ⟨m, hm, hprod⟩ := hex
  have hmI := mem_Icc.mp hm
  have hth_nn : 0 ≤ thetaPrime (2 * n - m) := thetaPrime_nonneg _
  have hth_ne0 : thetaPrime (2 * n - m) ≠ 0 := fun h0 => hprod (by rw [h0, mul_zero])
  have hq_prime : (2 * n - m).Prime := by
    by_contra hnp
    exact hth_ne0 (by simp [thetaPrime, hnp])
  have hw_not_le : ¬ wSigned D R M m ≤ 0 := fun hw =>
    hprod (mul_nonpos_of_nonpos_of_nonneg hw hth_nn)
  rcases two_primes_of_wSigned_pos (D := D) (R := R) (M := M) (m := m) (by omega) hm with hle | ⟨p, p', hp, hp', hlt, hmp, hp'le⟩
  · exact absurd hle hw_not_le
  · refine ⟨p, p', hp, hp', hlt, by omega, by omega,
      ⟨2 * n - m, hq_prime, ?_⟩, ⟨2 * n - m, hq_prime, ?_⟩⟩
    · have heq : 2 * (n : ℤ) - (p : ℤ) - ((2 * n - m : ℕ) : ℤ) = (m : ℤ) - (p : ℤ) := by
        have hsub : ((2 * n - m : ℕ) : ℤ) = 2 * (n : ℤ) - (m : ℤ) := by omega
        linarith
      rw [heq, abs_le]
      constructor <;> omega
    · have heq : 2 * (n : ℤ) - (p' : ℤ) - ((2 * n - m : ℕ) : ℤ) = (m : ℤ) - (p' : ℤ) := by
        have hsub : ((2 * n - m : ℕ) : ℤ) = 2 * (n : ℤ) - (m : ℤ) := by omega
        linarith
      rw [heq, abs_le]
      constructor <;> omega

lemma dyadic_exceptions_to_prefix {Bad : ℕ → Prop} [DecidablePred Bad]
    {ε : ℝ} (hε : 0 < ε) {M0 : ℕ} (hM0 : 2 ≤ M0)
    (hdyad : ∀ M : ℕ, M0 ≤ M →
      (((Finset.Ico (2 * M) (4 * M)).filter Bad).card : ℝ) ≤ (ε / 4) * ((2 * M : ℕ) : ℝ)) :
    ∃ X0 : ℕ, 2 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (((Finset.Icc 2 X).filter Bad).card : ℝ) ≤ ε * (X : ℝ) := by
  set X0 : ℕ := max (4 * M0) (Nat.ceil (4 * (M0 : ℝ) / ε) + 2)
  refine ⟨X0, le_trans (by omega) (le_max_left _ _), fun X hX => ?_⟩
  have hX_4M0 : 4 * M0 ≤ X := le_trans (le_max_left _ _) hX
  have hX_ceil : (4 * (M0 : ℝ) / ε) ≤ (X : ℝ) := by
    have h1 : Nat.ceil (4 * (M0 : ℝ) / ε) ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set j : ℕ := Nat.log 2 (X / (2 * M0))
  have hq_pos : 1 ≤ X / (2 * M0) := Nat.div_pos (by omega) (by omega)
  have hpow_le : 2 ^ j * (2 * M0) ≤ X := by
    have h1 : 2 ^ j ≤ X / (2 * M0) := Nat.pow_log_le_self 2 (by omega)
    exact (Nat.mul_le_mul_right (2 * M0) h1).trans (Nat.div_mul_le_self X (2 * M0))
  have hX_lt : X < 2 ^ (j + 1) * (2 * M0) := by
    have h1 : X / (2 * M0) < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have h2 : (X / (2 * M0) + 1) * (2 * M0) ≤ 2 ^ (j + 1) * (2 * M0) :=
      Nat.mul_le_mul_right (2 * M0) h1
    have h3 : X < (X / (2 * M0) + 1) * (2 * M0) := by
      have hd := Nat.div_add_mod X (2 * M0)
      have hm := Nat.mod_lt X (show 0 < 2 * M0 by omega)
      nlinarith
    exact lt_of_lt_of_le h3 h2
  have hcov : (Finset.Icc 2 X).filter Bad ⊆
      Finset.Ico 0 (2 * M0) ∪
        (Finset.range (j + 1)).biUnion (fun i => (Finset.Ico (2 * (2 ^ i * M0)) (4 * (2 ^ i * M0))).filter Bad) := by
    intro n hn
    have hnI := mem_Icc.mp (mem_filter.mp hn).1
    have hBad : Bad n := (mem_filter.mp hn).2
    by_cases hlt : n < 2 * M0
    · exact mem_union_left _ (mem_Ico.mpr ⟨Nat.zero_le n, hlt⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ?_)
      set i := Nat.log 2 (n / (2 * M0))
      have hnq_pos : 1 ≤ n / (2 * M0) := Nat.div_pos (by omega) (by omega)
      have hi_le_j : i ≤ j := Nat.log_mono_right (Nat.div_le_div_right hnI.2)
      have hlo : 2 * (2 ^ i * M0) ≤ n := by
        have h1 : 2 ^ i ≤ n / (2 * M0) := Nat.pow_log_le_self 2 (by omega)
        have h2 := (Nat.mul_le_mul_right (2 * M0) h1).trans (Nat.div_mul_le_self n (2 * M0))
        linarith
      have hhi : n < 4 * (2 ^ i * M0) := by
        have h1 : n / (2 * M0) < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by omega) _
        have h2 : (n / (2 * M0) + 1) * (2 * M0) ≤ 2 ^ (i + 1) * (2 * M0) :=
          Nat.mul_le_mul_right (2 * M0) h1
        have h3 : n < (n / (2 * M0) + 1) * (2 * M0) := by
          have hd := Nat.div_add_mod n (2 * M0)
          have hm := Nat.mod_lt n (show 0 < 2 * M0 by omega)
          nlinarith
        have h4 : 2 ^ (i + 1) * (2 * M0) = 4 * (2 ^ i * M0) := by rw [pow_succ]; ring
        omega
      exact ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hBad⟩⟩
  have hcard_nat : ((Finset.Icc 2 X).filter Bad).card ≤
      2 * M0 + ∑ i ∈ Finset.range (j + 1), ((Finset.Ico (2 * (2 ^ i * M0)) (4 * (2 ^ i * M0))).filter Bad).card := by
    refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Nat.card_Ico, Nat.sub_zero]
    exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hcard_R : (((Finset.Icc 2 X).filter Bad).card : ℝ) ≤
      (2 * M0 : ℝ) + ∑ i ∈ Finset.range (j + 1),
        (((Finset.Ico (2 * (2 ^ i * M0)) (4 * (2 ^ i * M0))).filter Bad).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_dyad : (∑ i ∈ Finset.range (j + 1),
        (((Finset.Ico (2 * (2 ^ i * M0)) (4 * (2 ^ i * M0))).filter Bad).card : ℝ)) ≤
      (ε / 2) * (X : ℝ) := by
    have h1 : (∑ i ∈ Finset.range (j + 1),
          (((Finset.Ico (2 * (2 ^ i * M0)) (4 * (2 ^ i * M0))).filter Bad).card : ℝ)) ≤
        ∑ i ∈ Finset.range (j + 1), (ε / 4) * ((2 * (2 ^ i * M0) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun i _ => hdyad (2 ^ i * M0) ?_
      have h1pow : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
      nlinarith
    have hgeom : (∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ i)) = (2 : ℝ) ^ (j + 1) - 1 := by
      have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (j + 1)
      linarith
    have hcalc : (∑ i ∈ Finset.range (j + 1), (ε / 4) * ((2 * (2 ^ i * M0) : ℕ) : ℝ)) =
        (ε / 4) * (2 * (M0 : ℝ)) * ((2 : ℝ) ^ (j + 1) - 1) := by
      have hrew : ∀ i : ℕ, (ε / 4) * ((2 * (2 ^ i * M0) : ℕ) : ℝ) = ((ε / 4) * (2 * (M0 : ℝ))) * (2 : ℝ) ^ i := by
        intro i; push_cast; ring
      simp_rw [hrew, ← Finset.mul_sum, hgeom]
    have hpow_R : (2 : ℝ) ^ j * (2 * (M0 : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hpow_le
    have h2 : (ε / 4) * (2 * (M0 : ℝ)) * ((2 : ℝ) ^ (j + 1) - 1) ≤ (ε / 2) * (X : ℝ) := by
      have hle1 : (2 : ℝ) ^ (j + 1) - 1 ≤ 2 * (2 : ℝ) ^ j := by rw [pow_succ]; linarith
      have hm1 := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (ε / 4) * (2 * (M0 : ℝ)))
      have hm2 := mul_le_mul_of_nonneg_left hpow_R (by positivity : 0 ≤ ε / 2)
      linarith [show (ε / 4) * (2 * (M0 : ℝ)) * (2 * (2 : ℝ) ^ j) = (ε / 2) * ((2 : ℝ) ^ j * (2 * (M0 : ℝ))) by ring]
    linarith
  have hprefix : (2 * M0 : ℝ) ≤ (ε / 2) * (X : ℝ) := by
    have h1 := (div_le_iff₀ hε).mp hX_ceil
    linarith
  linarith

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- Helper: combined pointwise error bound on `M0_err`, `M1_err`, and `Mnsqf` summed over
their arcs for a fixed `D`, `C_grh`, `C0`, `C_F_sup`, `E_F`, `B`, when `M` is in the basic range. -/
private lemma pointwise_major_errors_le
    {D R M Q E_F : ℕ} {C_grh C0 C_F_sup P_Q : ℝ}
    (hD_H : akenoHConst ≤ D) (hDK : 100 * (akenoK * akenoK + 1) ≤ D)
    (hR2 : 2 ≤ R) (hRM : R < M) (hM_H : akenoHConst ≤ M)
    (hR_le_Ma : (R : ℝ) ≤ (M : ℝ) ^ akenoAlpha)
    (hQ1 : 1 ≤ Q) (hQM : Q < M) (hQN : 2 * Q * Q < 7 * M)
    (hQ_le : (Q : ℝ) ≤ 2 * (Real.log ((7 * M : ℕ) : ℝ)) ^ P_Q) (hPQ_nn : 0 ≤ P_Q)
    (hlog3M_ge1 : 1 ≤ Real.log (3 * (M : ℝ)))
    (hlog7M_ge1 : 1 ≤ Real.log ((7 * M : ℕ) : ℝ))
    (hlog_C0 : Real.log (3 * (M : ℝ)) + C0 + 2 ≤ 2 * Real.log ((7 * M : ℕ) : ℝ))
    (hlog_W4 : Real.log (6 * (TZPS.primorial D : ℝ) * (M : ℝ) ^ 4) ≤ 5 * Real.log ((7 * M : ℕ) : ℝ))
    (hlog_14 : Real.log (14 * (M : ℝ) ^ 2) ≤ 3 * Real.log ((7 * M : ℕ) : ℝ))
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    (hC_F_sup : 0 < C_F_sup)
    (hF_sup : ∀ α : ℝ, ‖F_wSigned D R M α‖ ≤ C_F_sup * (M : ℝ) * (Real.log (3 * (M : ℝ)) + C0 + 2) ^ E_F)
    (cF : ℕ × ℕ → ℂ)
    (hcF_approx : ∀ ra ∈ idxM1 D Q, ∀ β : ℝ,
      let W := TZPS.primorial D
      let r_perp := ra.1 / Nat.gcd ra.1 W
      ‖F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) - cF ra * V_F M β‖ ≤
        (1 + 2 * Real.pi * (M : ℝ) * |β|) * (r_perp : ℝ) *
          ((W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) *
            ((akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
                (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
              4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))))
    (n : ℕ) :
    let N := 7 * M
    let W := TZPS.primorial D
    let L := Real.log ((7 * M : ℕ) : ℝ)
    let kap := akenoKappa W R M
    let I_M0_err := ∑ ra ∈ idxM0 D Q,
      ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
        (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
          ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
    let I_M1_err := ∑ ra ∈ idxM1 D Q,
      ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
        (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
          (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
    let I_Mnsqf := ∑ ra ∈ idxMnsqf Q,
      ∫ α in majorArc N Q ra.1 ra.2,
        F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)
    let C_err := 3 * 16 * (C_F_sup * (2 : ℝ) ^ E_F * (16 * (C_grh + 12) * 27 * 4) +
      7 * (32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2)))
    let P_tot := 5 * P_Q + (E_F : ℝ) + (6 * akenoK : ℝ) + 2
    ‖I_M0_err + I_M1_err + I_Mnsqf‖ ≤ C_err * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by
  intro N W L kap I_M0_err I_M1_err I_Mnsqf C_err P_tot
  have hM_pos : (0 : ℝ) < (M : ℝ) := by unfold akenoHConst at hM_H; exact_mod_cast (show 0 < M by omega)
  have hM1_r : (1 : ℝ) ≤ (M : ℝ) := by unfold akenoHConst at hM_H; exact_mod_cast (show 1 ≤ M by omega)
  have hN4 : 4 ≤ N := by unfold akenoHConst at hM_H; dsimp only [N]; omega
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hlog7M_ge1
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  -- Common bounds valid for EVERY arc `ra ∈ majorIdx Q` and `β ∈ Icc (-δ) δ`
  have hpi_fac : ∀ r : ℕ, 1 ≤ r → ∀ β : ℝ, |β| ≤ (Q : ℝ) / ((r : ℝ) * (N : ℝ)) →
      1 + 2 * Real.pi * (N : ℝ) * |β| ≤ 8 * (Q : ℝ) ∧ 1 + 2 * Real.pi * (M : ℝ) * |β| ≤ 8 * (Q : ℝ) := by
    intro r hr β hβ
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
    have hMN : (M : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    have h1 : 2 * Real.pi * (N : ℝ) * |β| ≤ 2 * Real.pi * (Q : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2 * Real.pi * (N : ℝ))
      have hcan : 2 * Real.pi * (N : ℝ) * ((Q : ℝ) / ((r : ℝ) * (N : ℝ))) = 2 * Real.pi * (Q : ℝ) / (r : ℝ) := by
        field_simp [hN_pos.ne', (show (r : ℝ) ≠ 0 by linarith)]
      rw [hcan] at hm
      exact hm.trans (div_le_self (by positivity) hr1)
    have h2 : 2 * Real.pi * (M : ℝ) * |β| ≤ 2 * Real.pi * (N : ℝ) * |β| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN (by positivity)) (abs_nonneg β)
    have hpi7 : 2 * Real.pi * (Q : ℝ) ≤ 7 * (Q : ℝ) := by
      have : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have hsqrt7 : Real.sqrt (N : ℝ) ≤ 3 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hN_eq : (N : ℝ) = 7 * (M : ℝ) := by dsimp only [N]; push_cast; ring
    rw [hN_eq, Real.sqrt_mul (by norm_num)]
    have hs7 : Real.sqrt 7 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hs7 (Real.sqrt_nonneg _)
  have hsqrt3 : Real.sqrt (3 * (M : ℝ)) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hs3 (Real.sqrt_nonneg _)
  have hM_half_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) ^ (992 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM1_r (by norm_num)
  have h1_le_half : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hM1_r (by norm_num)
  have hR2_le : (R : ℝ) ^ 2 ≤ (M : ℝ) ^ (492 / 1000 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_Ma 2
    rw [← Real.rpow_natCast ((M : ℝ) ^ akenoAlpha) 2, ← Real.rpow_mul hM_pos.le] at hsq
    refine hsq.trans_eq ?_; congr 1; unfold akenoAlpha; push_cast; ring
  have hR2_sqrt : (R : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) ^ (992 / 1000 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hR2_le (Real.rpow_nonneg hM_pos.le (1 / 2 : ℝ))
    refine hm.trans_eq ?_; rw [← Real.rpow_add hM_pos]; congr 1; norm_num
  have hlogR_le : Real.log (R : ℝ) + C0 + 1 ≤ 2 * L := by
    have h1 : Real.log (R : ℝ) ≤ Real.log (3 * (M : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by exact_mod_cast (show R ≤ 3 * M by omega))
    linarith
  have hlog3M_le_L : Real.log (3 * (M : ℝ)) ≤ L :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show 3 * M ≤ 7 * M by omega))
  -- Uniform per-arc upper bounds `C_F_bd`, `E_S_bd`, `C_S_bd`, `E_F_bd`
  set C_F_bd : ℝ := C_F_sup * (2 : ℝ) ^ E_F * (M : ℝ) * L ^ (E_F : ℝ)
  set E_S_bd : ℝ := 16 * (C_grh + 12) * 27 * 4 * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ (2 * P_Q + 2)
  set C_S_bd : ℝ := 7 * (M : ℝ)
  set E_F_bd : ℝ := 32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2) *
    (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ (2 * P_Q + (6 * akenoK : ℝ) + 2)
  have hCF_nn : 0 ≤ C_F_bd := by dsimp only [C_F_bd]; positivity
  have hES_nn : 0 ≤ E_S_bd := by dsimp only [E_S_bd]; positivity
  have hCS_nn : 0 ≤ C_S_bd := by dsimp only [C_S_bd]; positivity
  have hEF_nn : 0 ≤ E_F_bd := by dsimp only [E_F_bd]; positivity
  have hF_all : ∀ α : ℝ, ‖F_wSigned D R M α‖ ≤ C_F_bd := fun α => by
    refine (hF_sup α).trans ?_
    have hpow : (Real.log (3 * (M : ℝ)) + C0 + 2) ^ E_F ≤ (2 * L) ^ E_F :=
      pow_le_pow_left₀ (by linarith) hlog_C0 E_F
    rw [mul_pow, ← Real.rpow_natCast L E_F] at hpow
    have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C_F_sup * (M : ℝ))
    dsimp only [C_F_bd]; linarith [show C_F_sup * (M : ℝ) * ((2 : ℝ) ^ E_F * L ^ (E_F : ℝ)) =
      C_F_sup * (2 : ℝ) ^ E_F * (M : ℝ) * L ^ (E_F : ℝ) by ring]
  have hS_err_all : ∀ ra ∈ majorIdx Q, ∀ β ∈ Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
      ‖S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
        (((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β‖ ≤ E_S_bd := by
    intro ra hra β hβ
    obtain ⟨hr1, hrQ, _, _, hcop⟩ := mem_majorIdx_iff.mp hra
    have hβ_abs : |β| ≤ (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)) := abs_le.mpr hβ
    have hst := S_theta_major_approx hC_grh hgrh hN4 hr1 hcop β
    refine hst.trans ?_
    have h1 := (hpi_fac ra.1 hr1 β hβ_abs).1
    have hr_leQ : (ra.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
    have hlog2rN : Real.log (2 * (ra.1 : ℝ) * (N : ℝ)) ≤ 3 * L := by
      refine (Real.log_le_log (by positivity) ?_).trans hlog_14
      have hrM : (ra.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hrQ.trans hQM.le)
      have hN_eq : (N : ℝ) = 7 * (M : ℝ) := by dsimp only [N]; push_cast; ring
      rw [hN_eq]; nlinarith only [hrM, hM_pos]
    have hlog2rN_nn : 0 ≤ Real.log (2 * (ra.1 : ℝ) * (N : ℝ)) := by
      refine Real.log_nonneg ?_
      have hr1r : (1 : ℝ) ≤ (ra.1 : ℝ) := by exact_mod_cast hr1
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      nlinarith only [hr1r, hN4r]
    have hlog_sq : (Real.log (2 * (ra.1 : ℝ) * (N : ℝ))) ^ 2 ≤ 9 * L ^ 2 := by
      have hs := pow_le_pow_left₀ hlog2rN_nn hlog2rN 2
      linarith [show (3 * L) ^ 2 = 9 * L ^ 2 by ring]
    have hQ2 : (Q : ℝ) ^ 2 ≤ 4 * L ^ (2 * P_Q) := by
      have hs := pow_le_pow_left₀ hQ_posR.le hQ_le 2
      rw [mul_pow, ← Real.rpow_natCast (L ^ P_Q) 2, ← Real.rpow_mul hL_pos.le] at hs
      refine hs.trans_eq ?_
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, show P_Q * ((2 : ℕ) : ℝ) = 2 * P_Q by push_cast; ring]
    have hstep1 : (1 + 2 * Real.pi * (N : ℝ) * |β|) *
          ((C_grh + 12) * (ra.1 : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (ra.1 : ℝ) * (N : ℝ))) ^ 2) ≤
        (8 * (Q : ℝ)) * ((C_grh + 12) * (Q : ℝ) * (3 * (M : ℝ) ^ (1 / 2 : ℝ)) * (9 * L ^ 2)) := by
      refine mul_le_mul h1 ?_ (by positivity) (by positivity)
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr_leQ (by positivity)) hsqrt7 (Real.sqrt_nonneg _) (by positivity))
        hlog_sq (sq_nonneg _) (by positivity)
    refine hstep1.trans ?_
    have hre1 : (8 * (Q : ℝ)) * ((C_grh + 12) * (Q : ℝ) * (3 * (M : ℝ) ^ (1 / 2 : ℝ)) * (9 * L ^ 2)) =
        8 * (C_grh + 12) * 27 * (M : ℝ) ^ (1 / 2 : ℝ) * ((Q : ℝ) ^ 2 * L ^ 2) := by ring
    rw [hre1]
    have hQL : (Q : ℝ) ^ 2 * L ^ 2 ≤ 4 * L ^ (2 * P_Q + 2) := by
      have hm := mul_le_mul_of_nonneg_right hQ2 (sq_nonneg L)
      refine hm.trans_eq ?_
      rw [mul_assoc, ← Real.rpow_two L, ← Real.rpow_add hL_pos]
    have hm := mul_le_mul_of_nonneg_left hQL (by positivity : 0 ≤ 8 * (C_grh + 12) * 27 * (M : ℝ) ^ (1 / 2 : ℝ))
    dsimp only [E_S_bd]
    have hnn : 0 ≤ (C_grh + 12) * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ (2 * P_Q + 2) := by positivity
    linarith [show 8 * (C_grh + 12) * 27 * (M : ℝ) ^ (1 / 2 : ℝ) * (4 * L ^ (2 * P_Q + 2)) =
        8 * 27 * 4 * ((C_grh + 12) * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ (2 * P_Q + 2)) by ring,
      show 16 * (C_grh + 12) * 27 * 4 * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ (2 * P_Q + 2) =
        16 * 27 * 4 * ((C_grh + 12) * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ (2 * P_Q + 2)) by ring]
  have hS0_all : ∀ ra ∈ majorIdx Q, ∀ β : ℝ,
      ‖(((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β‖ ≤ C_S_bd := by
    intro ra hra β
    have hr1 := (mem_majorIdx_iff.mp hra).1
    have hrt_pos : (0 : ℝ) < (ra.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hrt_pos]
    have hmu : |(ArithmeticFunction.moebius ra.1 : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := ra.1)
    have hphi1 : (1 : ℝ) ≤ (ra.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
    have hrat : |(ArithmeticFunction.moebius ra.1 : ℝ)| / (ra.1.totient : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hvs : ‖V_S N β‖ ≤ C_S_bd := (norm_V_S_le_card N β).trans_eq (by dsimp only [N, C_S_bd]; push_cast; ring)
    exact (mul_le_mul hrat hvs (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- Helper bounding `E_inter(r_perp)` (and `E_low`, which is `r_perp = 1`) by `E_F_bd`
  have hEF_helper : ∀ r_perp : ℕ, 1 ≤ r_perp → r_perp ≤ Q → ∀ r : ℕ, 1 ≤ r →
      ∀ β ∈ Set.Icc (-((Q : ℝ) / ((r : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((r : ℝ) * (N : ℝ))),
      (1 + 2 * Real.pi * (M : ℝ) * |β|) * (r_perp : ℝ) *
        ((W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) *
          ((akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
              (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
            4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))) ≤ E_F_bd := by
    intro r_perp hrp1 hrpQ r hr1 β hβ
    have hβ_abs : |β| ≤ (Q : ℝ) / ((r : ℝ) * (N : ℝ)) := abs_le.mpr hβ
    have h1 := (hpi_fac r hr1 β hβ_abs).2
    have hrp_leQ : (r_perp : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrpQ
    have hlog6 : Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ)) ≤ 5 * L := by
      refine (Real.log_le_log (by have := TZPS.primorial_pos D; positivity) ?_).trans hlog_W4
      have hR_leM : (R : ℝ) ≤ (M : ℝ) := by exact_mod_cast hRM.le
      have hrp_leM : (r_perp : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hrpQ.trans hQM.le)
      have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
      have hR2M2 : (R : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_leM 2
      have hm1 : (R : ℝ) ^ 2 * (r_perp : ℝ) ≤ (M : ℝ) ^ 2 * (M : ℝ) :=
        mul_le_mul hR2M2 hrp_leM (Nat.cast_nonneg _) (sq_nonneg _)
      have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 hM_pos.le) (by positivity : 0 ≤ 6 * (W : ℝ))
      linarith [show 6 * (W : ℝ) * ((R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ)) = 6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ) by ring,
        show 6 * (W : ℝ) * ((M : ℝ) ^ 2 * (M : ℝ) * (M : ℝ)) = 6 * (W : ℝ) * (M : ℝ) ^ 4 by ring]
    have hlog6_nn : 0 ≤ Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ)) := by
      refine Real.log_nonneg ?_
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast TZPS.primorial_pos D
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
      have hrp1r : (1 : ℝ) ≤ (r_perp : ℝ) := by exact_mod_cast hrp1
      have hR2_1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
      have h1' : (1 : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hW1 hR2_1
      have h2' : (1 : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) := one_le_mul_of_one_le_of_one_le h1' hrp1r
      have h3' : (1 : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ) := one_le_mul_of_one_le_of_one_le h2' hM1_r
      linarith only [h3', show 6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ) =
        6 * ((W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ)) by ring]
    have hlog6_sq : (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 ≤ 25 * L ^ 2 := by
      have hs := pow_le_pow_left₀ hlog6_nn hlog6 2
      linarith [show (5 * L) ^ 2 = 25 * L ^ 2 by ring]
    have hlog3_sq : (Real.log (3 * (M : ℝ))) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hlog3M_le_L 2
    have hL_le_L2 : L ≤ L ^ 2 := by
      have hL1 : 1 ≤ L := hlog7M_ge1
      nlinarith only [hL1]
    have hinner : (akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
            (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)) ≤
        ((akenoK : ℝ) * (100 * C_grh + 8) + 2) * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 := by
      have ht1 : 2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 ≤
          100 * C_grh * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt3 (by positivity : 0 ≤ 2 * C_grh)) hlog6_sq (sq_nonneg _) (by positivity)
        linarith [show 2 * C_grh * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) * (25 * L ^ 2) = 100 * C_grh * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 by ring]
      have ht2 : 4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2 ≤ 8 * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt3 (by norm_num : (0 : ℝ) ≤ 4)) hlog3_sq (sq_nonneg _) (by positivity)
        linarith [show 4 * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) * L ^ 2 = 8 * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 by ring]
      have ht3 : 2 * Real.log (3 * (M : ℝ)) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 := by
        have h1' : Real.log (3 * (M : ℝ)) ≤ (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 := by
          have := mul_le_mul h1_le_half (hlog3M_le_L.trans hL_le_L2) (by linarith) (Real.rpow_nonneg hM_pos.le _)
          linarith
        linarith
      have hK_nn : (0 : ℝ) ≤ (akenoK : ℝ) := Nat.cast_nonneg _
      have hsum_k := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hK_nn
      linarith [show (akenoK : ℝ) * (100 * C_grh * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 + 8 * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2) +
          2 * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 = ((akenoK : ℝ) * (100 * C_grh + 8) + 2) * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 by ring]
    have hpow6 : (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) ≤ (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * L ^ ((6 * akenoK : ℕ) : ℝ) := by
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
      have hp := pow_le_pow_left₀ (by linarith) hlogR_le (6 * akenoK)
      rwa [mul_pow, ← Real.rpow_natCast (2 : ℝ) (6 * akenoK), ← Real.rpow_natCast L (6 * akenoK)] at hp
    have hQ2 : (Q : ℝ) ^ 2 ≤ 4 * L ^ (2 * P_Q) := by
      have hs := pow_le_pow_left₀ hQ_posR.le hQ_le 2
      rw [mul_pow, ← Real.rpow_natCast (L ^ P_Q) 2, ← Real.rpow_mul hL_pos.le] at hs
      refine hs.trans_eq ?_
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, show P_Q * ((2 : ℕ) : ℝ) = 2 * P_Q by push_cast; ring]
    have hpref : (1 + 2 * Real.pi * (M : ℝ) * |β|) * (r_perp : ℝ) ≤ 8 * (Q : ℝ) ^ 2 := by
      have hm := mul_le_mul h1 hrp_leQ (Nat.cast_nonneg _) (by positivity)
      linarith [show 8 * (Q : ℝ) * (Q : ℝ) = 8 * (Q : ℝ) ^ 2 by ring]
    have hmid : (W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) *
          ((akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
              (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (r_perp : ℝ) * (M : ℝ))) ^ 2 +
            4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ))) ≤
        (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2) *
          (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ ((6 * akenoK : ℝ) + 2) := by
      have h1' := mul_le_mul (mul_le_mul_of_nonneg_left hpow6 (by positivity : 0 ≤ (W : ℝ) * (R : ℝ) ^ 2)) hinner
        (by positivity) (by positivity)
      refine h1'.trans ?_
      have hre : (W : ℝ) * (R : ℝ) ^ 2 * ((2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * L ^ ((6 * akenoK : ℕ) : ℝ)) *
            (((akenoK : ℝ) * (100 * C_grh + 8) + 2) * (M : ℝ) ^ (1 / 2 : ℝ) * L ^ 2) =
          (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2) *
            ((R : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) * (L ^ ((6 * akenoK : ℕ) : ℝ) * L ^ 2) := by ring
      rw [hre]
      have hL_comb : L ^ ((6 * akenoK : ℕ) : ℝ) * L ^ 2 = L ^ ((6 * akenoK : ℝ) + 2) := by
        rw [← Real.rpow_two L, ← Real.rpow_add hL_pos]; push_cast; rfl
      rw [hL_comb]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2_sqrt (by positivity)) (Real.rpow_nonneg hL_pos.le _)
    have hcomb := mul_le_mul (hpref.trans (by linarith [hQ2] : 8 * (Q : ℝ) ^ 2 ≤ 32 * L ^ (2 * P_Q))) hmid (by positivity) (by positivity)
    refine hcomb.trans_eq ?_
    dsimp only [E_F_bd]
    have hL_comb2 : L ^ (2 * P_Q) * L ^ ((6 * akenoK : ℝ) + 2) = L ^ (2 * P_Q + (6 * akenoK : ℝ) + 2) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    calc 32 * L ^ (2 * P_Q) * ((W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2) *
            (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ ((6 * akenoK : ℝ) + 2))
        = 32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2) *
            (M : ℝ) ^ (992 / 1000 : ℝ) * (L ^ (2 * P_Q) * L ^ ((6 * akenoK : ℝ) + 2)) := by ring
      _ = _ := by rw [hL_comb2]
  -- Bound each of `I_M0_err`, `I_M1_err`, `I_Mnsqf` by `(C_err / 3) * M^(992/1000) * L^P_tot`
  have hper_arc_total : (2 * (Q : ℝ) / (M : ℝ)) * (C_F_bd * E_S_bd + C_S_bd * E_F_bd) * ((Q : ℝ) ^ 2) ≤
      (C_err / 3) * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by
    have hQ3 : (Q : ℝ) ^ 3 ≤ 8 * L ^ (3 * P_Q) := by
      have hs := pow_le_pow_left₀ hQ_posR.le hQ_le 3
      rw [mul_pow, ← Real.rpow_natCast (L ^ P_Q) 3, ← Real.rpow_mul hL_pos.le] at hs
      refine hs.trans_eq ?_
      rw [show (2 : ℝ) ^ 3 = 8 by norm_num, show P_Q * ((3 : ℕ) : ℝ) = 3 * P_Q by push_cast; ring]
    have htermA : (2 * (Q : ℝ) / (M : ℝ)) * (C_F_bd * E_S_bd) * (Q : ℝ) ^ 2 ≤
        16 * (C_F_sup * (2 : ℝ) ^ E_F * (16 * (C_grh + 12) * 27 * 4)) *
          (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by
      have hre : (2 * (Q : ℝ) / (M : ℝ)) * (C_F_bd * E_S_bd) * (Q : ℝ) ^ 2 =
          2 * (C_F_sup * (2 : ℝ) ^ E_F * (16 * (C_grh + 12) * 27 * 4)) *
            (M : ℝ) ^ (1 / 2 : ℝ) * ((Q : ℝ) ^ 3 * (L ^ (E_F : ℝ) * L ^ (2 * P_Q + 2))) := by
        dsimp only [C_F_bd, E_S_bd]; field_simp [hM_pos.ne']
      rw [hre]
      have hL_le : (Q : ℝ) ^ 3 * (L ^ (E_F : ℝ) * L ^ (2 * P_Q + 2)) ≤ 8 * L ^ P_tot := by
        have hm := mul_le_mul_of_nonneg_right hQ3
          (mul_nonneg (Real.rpow_nonneg hL_pos.le (E_F : ℝ)) (Real.rpow_nonneg hL_pos.le (2 * P_Q + 2)))
        refine hm.trans ?_
        rw [mul_assoc, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog7M_ge1 ?_) (by norm_num)
        dsimp only [P_tot]
        have : (0 : ℝ) ≤ (6 * akenoK : ℝ) := by positivity
        linarith
      have hm := mul_le_mul hM_half_le hL_le (by positivity) (Real.rpow_nonneg hM_pos.le _)
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (C_F_sup * (2 : ℝ) ^ E_F * (16 * (C_grh + 12) * 27 * 4)))
      linarith [show 2 * (C_F_sup * (2 : ℝ) ^ E_F * (16 * (C_grh + 12) * 27 * 4)) * ((M : ℝ) ^ (992 / 1000 : ℝ) * (8 * L ^ P_tot)) =
        16 * (C_F_sup * (2 : ℝ) ^ E_F * (16 * (C_grh + 12) * 27 * 4)) * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot by ring]
    have htermB : (2 * (Q : ℝ) / (M : ℝ)) * (C_S_bd * E_F_bd) * (Q : ℝ) ^ 2 ≤
        16 * (7 * (32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2))) *
          (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by
      have hre : (2 * (Q : ℝ) / (M : ℝ)) * (C_S_bd * E_F_bd) * (Q : ℝ) ^ 2 =
          2 * (7 * (32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2))) *
            (M : ℝ) ^ (992 / 1000 : ℝ) * ((Q : ℝ) ^ 3 * L ^ (2 * P_Q + (6 * akenoK : ℝ) + 2)) := by
        dsimp only [C_S_bd, E_F_bd]; field_simp [hM_pos.ne']
      rw [hre]
      have hL_le : (Q : ℝ) ^ 3 * L ^ (2 * P_Q + (6 * akenoK : ℝ) + 2) ≤ 8 * L ^ P_tot := by
        have hm := mul_le_mul_of_nonneg_right hQ3 (Real.rpow_nonneg hL_pos.le (2 * P_Q + (6 * akenoK : ℝ) + 2))
        refine hm.trans ?_
        rw [mul_assoc, ← Real.rpow_add hL_pos]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog7M_ge1 ?_) (by norm_num)
        dsimp only [P_tot]
        have : (0 : ℝ) ≤ (E_F : ℝ) := by positivity
        linarith
      have hm := mul_le_mul_of_nonneg_left hL_le
        (by positivity : 0 ≤ 2 * (7 * (32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2))) * (M : ℝ) ^ (992 / 1000 : ℝ))
      linarith [show 2 * (7 * (32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2))) *
          (M : ℝ) ^ (992 / 1000 : ℝ) * (8 * L ^ P_tot) =
        16 * (7 * (32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2))) *
          (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot by ring]
    dsimp only [C_err]; linarith
  have hcard_idx : ∀ S : Finset (ℕ × ℕ), S ⊆ majorIdx Q → (S.card : ℝ) ≤ (Q : ℝ) ^ 2 := fun S hS => by
    have h1 : S.card ≤ (majorIdx Q).card := Finset.card_le_card hS
    have h2 : (majorIdx Q).card ≤ Q * Q := by
      unfold majorIdx
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_product, Nat.card_Icc]; simp)
    have h3 : (S.card : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by exact_mod_cast (h1.trans h2)
    exact h3.trans_eq (by push_cast; ring)
  have h2delta_le : ∀ r : ℕ, 1 ≤ r → 2 * ((Q : ℝ) / ((r : ℝ) * (N : ℝ))) ≤ 2 * (Q : ℝ) / (M : ℝ) := fun r hr => by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hN_geM : (M : ℝ) ≤ (r : ℝ) * (N : ℝ) := by dsimp only [N]; push_cast; nlinarith only [hr1, hM_pos]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_left (by positivity) hM_pos hN_geM
  have hM0_bd : ‖I_M0_err‖ ≤ (C_err / 3) * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by
    dsimp only [I_M0_err]
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ ra ∈ idxM0 D Q,
        ‖∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
          (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
            ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
              ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))‖ ≤
          (2 * (Q : ℝ) / (M : ℝ)) * (C_F_bd * E_S_bd + C_S_bd * E_F_bd) := by
      intro ra hra
      have hra_m := (mem_filter.mp hra).1
      have hr_dvd : ra.1 ∣ W := (mem_filter.mp hra).2
      have hr1 := (mem_majorIdx_iff.mp hra_m).1
      set δ := (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))
      have hphase_out : ∀ β : ℝ, ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β)) =
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ))) * ee (-((2 * n : ℕ) : ℝ) * β) := fun β => by
        rw [← ee_add]; congr 1; ring
      have hrew : (∫ β in Set.Icc (-δ) δ,
            (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
              ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
                ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
              ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))) =
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ))) *
            ∫ β in Set.Icc (-δ) δ,
              (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
                ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
                  ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
                ee (-((2 * n : ℕ) : ℝ) * β) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
        rw [hphase_out β]; ring
      rw [hrew, norm_mul, norm_ee, one_mul]
      have hFc : Continuous (fun β : ℝ => F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β)) :=
        (F_wSigned_continuous D R M).comp (continuous_const.add continuous_id)
      have hSc : Continuous (fun β : ℝ => S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β)) :=
        (S_theta_continuous N).comp (continuous_const.add continuous_id)
      have hF0c : Continuous (fun β : ℝ => (∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) := by
        generalize ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ)) = c0
        exact continuous_const.mul (V_F_continuous M)
      have hS0c : Continuous (fun β : ℝ => (((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β) :=
        continuous_const.mul (V_S_continuous N)
      have hab := arc_diff_bound (δ := δ) (C_F := C_F_bd) (C_S := C_S_bd) (E_F := E_F_bd) (E_S := E_S_bd) (n := n)
        (F := fun β => F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
        (S := fun β => S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
        (F0 := fun β => (∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β)
        (S0 := fun β => (((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)
        (by dsimp only [δ]; positivity) hCF_nn hCS_nn hEF_nn hES_nn
        hFc hSc hF0c hS0c
        (fun β _ => hF_all _) (fun β _ => hS0_all ra hra_m β)
        (fun β hβ => (F_major_low_approx (a := ra.2) hD_H hR2 hRM hM_H hC_grh hgrh hC0 hsqf1 hdiv_tot hr_dvd hr1 β).trans
          (by
            have hh := hEF_helper 1 le_rfl hQ1 ra.1 hr1 β hβ
            simpa only [Nat.cast_one, mul_one] using hh))
        (fun β hβ => hS_err_all ra hra_m β hβ)
      exact hab.trans (mul_le_mul_of_nonneg_right (h2delta_le ra.1 hr1) (by positivity))
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hcard_idx _ (Finset.filter_subset _ _)) (by positivity)).trans hper_arc_total
  have hM1_bd : ‖I_M1_err‖ ≤ (C_err / 3) * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by
    dsimp only [I_M1_err]
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ ra ∈ idxM1 D Q,
        ‖∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
          (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
            (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))‖ ≤
          (2 * (Q : ℝ) / (M : ℝ)) * (C_F_bd * E_S_bd + C_S_bd * E_F_bd) := by
      intro ra hra
      have hra_m := (mem_filter.mp hra).1
      obtain ⟨hr1, hrQ, _, _, _⟩ := mem_majorIdx_iff.mp hra_m
      set δ := (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))
      have hphase_out : ∀ β : ℝ, ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β)) =
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ))) * ee (-((2 * n : ℕ) : ℝ) * β) := fun β => by
        rw [← ee_add]; congr 1; ring
      have hrew : (∫ β in Set.Icc (-δ) δ,
            (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
              (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
              ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))) =
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ))) *
            ∫ β in Set.Icc (-δ) δ,
              (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
                (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
                ee (-((2 * n : ℕ) : ℝ) * β) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
        rw [hphase_out β]; ring
      rw [hrew, norm_mul, norm_ee, one_mul]
      set r_perp := ra.1 / Nat.gcd ra.1 W
      have hrp1 : 1 ≤ r_perp := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left W hr1)
      have hrpQ : r_perp ≤ Q := (Nat.div_le_self ra.1 _).trans hrQ
      have hab := arc_diff_bound (δ := δ) (n := n) (by dsimp only [δ]; positivity) hCF_nn hCS_nn hEF_nn hES_nn
        ((F_wSigned_continuous D R M).comp (continuous_const.add continuous_id))
        ((S_theta_continuous N).comp (continuous_const.add continuous_id))
        (continuous_const.mul (V_F_continuous M))
        (continuous_const.mul (V_S_continuous N))
        (fun β _ => hF_all _) (fun β _ => hS0_all ra hra_m β)
        (fun β hβ => (hcF_approx ra hra β).trans (hEF_helper r_perp hrp1 hrpQ ra.1 hr1 β hβ))
        (fun β hβ => hS_err_all ra hra_m β hβ)
      exact hab.trans (mul_le_mul_of_nonneg_right (h2delta_le ra.1 hr1) (by positivity))
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hcard_idx _ (Finset.filter_subset _ _)) (by positivity)).trans hper_arc_total
  have hMnsqf_bd : ‖I_Mnsqf‖ ≤ (C_err / 3) * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by
    dsimp only [I_Mnsqf]
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ ra ∈ idxMnsqf Q,
        ‖∫ α in majorArc N Q ra.1 ra.2, F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)‖ ≤
          (2 * (Q : ℝ) / (M : ℝ)) * (C_F_bd * E_S_bd + C_S_bd * E_F_bd) := by
      intro ra hra
      have hra_m := (mem_filter.mp hra).1
      have hnsqf : ¬ Squarefree ra.1 := (mem_filter.mp hra).2
      have hmu0 : ArithmeticFunction.moebius ra.1 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsqf
      have hr1 := (mem_majorIdx_iff.mp hra_m).1
      rw [integral_majorArc_shift N Q ra.1 ra.2]
      set δ := (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))
      have hphase_out : ∀ β : ℝ, ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β)) =
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ))) * ee (-((2 * n : ℕ) : ℝ) * β) := fun β => by
        rw [← ee_add]; congr 1; ring
      have hrew : (∫ β in Set.Icc (-δ) δ,
            F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) *
              ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))) =
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ))) *
            ∫ β in Set.Icc (-δ) δ,
              (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
                F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * (0 : ℂ)) * ee (-((2 * n : ℕ) : ℝ) * β) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
        rw [hphase_out β]; ring
      rw [hrew, norm_mul, norm_ee, one_mul]
      have hab := arc_diff_bound (δ := δ) (C_F := C_F_bd) (C_S := 0) (E_F := 0) (E_S := E_S_bd) (n := n)
        (F := fun β => F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
        (S := fun β => S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
        (F0 := fun β => F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
        (S0 := fun _ => (0 : ℂ))
        (by dsimp only [δ]; positivity) hCF_nn le_rfl le_rfl hES_nn
        ((F_wSigned_continuous D R M).comp (continuous_const.add continuous_id))
        ((S_theta_continuous N).comp (continuous_const.add continuous_id))
        ((F_wSigned_continuous D R M).comp (continuous_const.add continuous_id))
        continuous_const
        (fun β _ => hF_all _) (fun _ _ => by simp)
        (fun _ _ => by simp)
        (fun β hβ => by
          have hs := hS_err_all ra hra_m β hβ
          simpa only [hmu0, Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul] using hs)
      refine hab.trans ?_
      have h1 : C_F_bd * E_S_bd + 0 * 0 ≤ C_F_bd * E_S_bd + C_S_bd * E_F_bd := by
        have : 0 ≤ C_S_bd * E_F_bd := mul_nonneg hCS_nn hEF_nn; linarith
      exact mul_le_mul (h2delta_le ra.1 hr1) h1 (by positivity) (by positivity)
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hcard_idx _ (Finset.filter_subset _ _)) (by positivity)).trans hper_arc_total
  have htri := (norm_add_le (I_M0_err + I_M1_err) I_Mnsqf).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
open scoped Classical in
/-- Dyadic exception bound under `GrhProgHyp`: for any `ε > 0`, there is `M0 ≥ 2` such that for
every `M ≥ M0`, at most `(ε / 4) * (2 * M)` indices `n ∈ [2M, 4M)` fail `AkenoGood n`. -/
lemma dyadic_exception_bound (hgrh : TZPS.GrhProgHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ M0 : ℕ, 2 ≤ M0 ∧ ∀ M : ℕ, M0 ≤ M →
      (((Finset.Ico (2 * M) (4 * M)).filter (fun n => ¬ AkenoGood n)).card : ℝ) ≤
        (ε / 4) * ((2 * M : ℕ) : ℝ) := by
  classical
  -- Step 1: unpack all global constants
  obtain ⟨C_grh, hC_grh, hgrh_bd⟩ := hgrh
  obtain ⟨C0, hC0, hsqf1, hdiv_tot⟩ := TZPS.exists_sqf_div_totient_bound
  obtain ⟨E_L2, C_L2, hC_L2, hL2_bd⟩ := exists_wSigned_L2_bound
  obtain ⟨E_F, C_F_sup, hC_F_sup, hF_sup_bd⟩ := exists_norm_F_wSigned_le
  obtain ⟨C_V, hC_V, hV_rat⟩ := VSet_div_VGood_le
  obtain ⟨C_M, hC_M, D_M, hD_M, hMert⟩ := primorial_div_totient_mertens
  obtain ⟨D0_sieve, hD0_sieve, hsieve⟩ := exists_D0_akeno_sieve_density_bounds
  -- Step 2: fix `B` and get the minor-arc saving `C_min`
  set B : ℝ := (E_L2 : ℝ) / 2 + 10
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  obtain ⟨C_min, hC_min, N0_min, hN0_min, hmin_bd⟩ := S_theta_minor_bound B hB_pos
  -- Step 3: choose fixed `D` large enough to crush the `M1_main` Bessel ratio below `ε / 4`
  set K_M1_const : ℝ := 400 * 300 ^ 2 * 80 ^ 2 * C_V ^ 2 * 3000 * (akenoK : ℝ) ^ 2 * C_M ^ 3 * 4
  have hKM1_pos : 0 < K_M1_const := by dsimp only [K_M1_const, akenoK]; positivity
  have ho_D := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < (ε / 2) / K_M1_const by positivity)
  obtain ⟨U_D, hU_D⟩ := Filter.eventually_atTop.mp ho_D
  obtain ⟨D_eps, hD_eps⟩ := exists_nat_gt (max U_D 10)
  set D : ℕ := max (max D0_sieve D_M) (max (max akenoHConst (100 * (akenoK * akenoK + 1))) D_eps)
  have hD_sieve : D0_sieve ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD_M_le : D_M ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hD_H : akenoHConst ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hDK : 100 * (akenoK * akenoK + 1) ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hD_eps_le : D_eps ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD10 : 10 ≤ D := by unfold akenoHConst at hD_H; omega
  have hD_gt_UD : U_D ≤ (D : ℝ) :=
    (le_max_left _ _).trans (lt_of_lt_of_le hD_eps (by exact_mod_cast hD_eps_le)).le
  set W : ℕ := TZPS.primorial D
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hW_tot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  have hV_pos : (0 : ℝ) < ((VSet D).card : ℝ) := by exact_mod_cast VSet_card_pos D
  have hMert_D : (W : ℝ) / (W.totient : ℝ) ≤ C_M * Real.log (D : ℝ) := hMert D hD_M_le
  have hM1_ratio_D : 400 * 300 ^ 2 * 80 ^ 2 * C_V ^ 2 * ((W : ℝ) / (W.totient : ℝ)) ^ 3 *
      (3000 * (akenoK : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) ≤ ε / 2 := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
    have hbD := hU_D (D : ℝ) hD_gt_UD
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogD_nn _),
        Real.rpow_one, abs_of_pos hD_pos] at hbD
    have hD3_ge : (D : ℝ) / 2 ≤ (D : ℝ) - 3 := by
      have : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
      linarith
    have hD3_sq : (D : ℝ) ^ 2 / 4 ≤ ((D : ℝ) - 3) ^ 2 := by
      have hs := pow_le_pow_left₀ (by positivity) hD3_ge 2
      linarith [show ((D : ℝ) / 2) ^ 2 = (D : ℝ) ^ 2 / 4 by ring]
    have hD_le_D2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
      nlinarith only [hD1]
    have hinv_D3 : 1 / ((D : ℝ) - 3) ^ 2 ≤ 4 / (D : ℝ) := by
      have hD3p : (0 : ℝ) < (D : ℝ) - 3 := by linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos hD3p) hD_pos]
      linarith
    have hW3 : ((W : ℝ) / (W.totient : ℝ)) ^ 3 ≤ C_M ^ 3 * (Real.log (D : ℝ)) ^ (3 : ℝ) := by
      have hp := pow_le_pow_left₀ (by positivity) hMert_D 3
      rw [mul_pow, ← Real.rpow_natCast (Real.log (D : ℝ)) 3] at hp
      exact hp
    have h1 : ((W : ℝ) / (W.totient : ℝ)) ^ 3 * (1 / ((D : ℝ) - 3) ^ 2) ≤
        C_M ^ 3 * 4 * ((Real.log (D : ℝ)) ^ (3 : ℝ) / (D : ℝ)) := by
      have hm := mul_le_mul hW3 hinv_D3 (by positivity) (by positivity)
      linarith [show C_M ^ 3 * Real.log (D : ℝ) ^ (3 : ℝ) * (4 / (D : ℝ)) =
        C_M ^ 3 * 4 * (Real.log (D : ℝ) ^ (3 : ℝ) / (D : ℝ)) by ring]
    have h2 : (Real.log (D : ℝ)) ^ (3 : ℝ) / (D : ℝ) ≤ (ε / 2) / K_M1_const :=
      (div_le_iff₀ hD_pos).mpr (by linarith)
    have h3 : 400 * 300 ^ 2 * 80 ^ 2 * C_V ^ 2 * ((W : ℝ) / (W.totient : ℝ)) ^ 3 *
          (3000 * (akenoK : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) =
        (400 * 300 ^ 2 * 80 ^ 2 * C_V ^ 2 * 3000 * (akenoK : ℝ) ^ 2) *
          (((W : ℝ) / (W.totient : ℝ)) ^ 3 * (1 / ((D : ℝ) - 3) ^ 2)) := by ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (by positivity : 0 ≤ 400 * 300 ^ 2 * 80 ^ 2 * C_V ^ 2 * 3000 * (akenoK : ℝ) ^ 2)
    refine h4.trans_eq ?_
    have hmul_eq : (400 * 300 ^ 2 * 80 ^ 2 * C_V ^ 2 * 3000 * (akenoK : ℝ) ^ 2) * (C_M ^ 3 * 4) = K_M1_const := by
      dsimp only [K_M1_const]; ring
    rw [← mul_assoc, hmul_eq, ← mul_div_assoc, mul_div_cancel_left₀ _ hKM1_pos.ne']
  -- Step 4: unpack sieve bounds for this fixed `D`, then choose `M0`
  obtain ⟨M0_sieve, hM0_sieve, hsieve_M⟩ := hsieve D hD_sieve
  obtain ⟨c_D, hcD_eq⟩ : ∃ x : ℝ, x = (1 / (20 * C_V)) * (((VSet D).card : ℝ) / (W : ℝ)) / ((W : ℝ) / (W.totient : ℝ)) := ⟨_, rfl⟩
  have hcD_pos : 0 < c_D := by rw [hcD_eq]; positivity
  set P_Q : ℝ := 2 * B + 10
  have hPQ_pos : 0 < P_Q := by dsimp only [P_Q]; positivity
  set C_err : ℝ := 3 * 16 * (C_F_sup * (2 : ℝ) ^ E_F * (16 * (C_grh + 12) * 27 * 4) +
    7 * (32 * (W : ℝ) * (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) * ((akenoK : ℝ) * (100 * C_grh + 8) + 2)))
  have hCerr_pos : 0 < C_err := by
    have hK_pos : (0 : ℝ) < (akenoK : ℝ) := by unfold akenoK; norm_num
    have h2p : (0 : ℝ) < (2 : ℝ) ^ ((6 * akenoK : ℕ) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2E : (0 : ℝ) < (2 : ℝ) ^ E_F := pow_pos (by norm_num) E_F
    dsimp only [C_err]
    exact mul_pos (by norm_num) (add_pos
      (mul_pos (mul_pos hC_F_sup h2E) (by linarith))
      (mul_pos (by norm_num) (mul_pos (mul_pos (mul_pos (by norm_num) hW_posR) h2p)
        (add_pos (mul_pos hK_pos (by linarith)) (by norm_num)))))
  set P_tot : ℝ := 5 * P_Q + (E_F : ℝ) + (6 * akenoK : ℝ) + 2
  have hc_err_pos : 0 < ((3 / 8) * c_D) / (C_err * (7 : ℝ) ^ (8 / 1000 : ℝ)) :=
    div_pos (mul_pos (show (0 : ℝ) < 3 / 8 by norm_num) hcD_pos)
      (mul_pos hCerr_pos (Real.rpow_pos_of_pos (show (0 : ℝ) < 7 by norm_num) (8 / 1000 : ℝ)))
  have ho_err := (isLittleO_log_rpow_rpow_atTop P_tot (show (0 : ℝ) < 8 / 1000 by norm_num)).bound hc_err_pos
  obtain ⟨U_err, hU_err⟩ := Filter.eventually_atTop.mp ho_err
  -- Also ensure `L = log(7*M)` is large enough for all fixed-`D` logarithmic thresholds + Minor L2
  set K_min_const : ℝ := 49 * C_min ^ 2 * C_L2 * (2 : ℝ) ^ E_L2 / ((ε / 32) * c_D ^ 2)
  have hKmin_pos : 0 < K_min_const := by dsimp only [K_min_const]; positivity
  set L_req : ℝ := max (max (max (56 * (W : ℝ) ^ 3 + 10) (C0 + 10)) (Real.log (6 * (W : ℝ)) + 10))
    (max ((4 * akenoB * ((W : ℝ) / (W.totient : ℝ))) / akenoAlpha + 10) (K_min_const + 10))
  obtain ⟨M_big, hM_big⟩ := exists_nat_gt (max (max U_err (Real.exp L_req)) (max ((N0_min : ℝ) + 10) ((akenoHConst : ℝ) + 10)))
  set M0 : ℕ := max (max M0_sieve M_big) (max (akenoHConst + 2) 1000)
  refine ⟨M0, le_trans (by omega) (le_max_right _ _), fun M hM => ?_⟩
  have hM_sieve : M0_sieve ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  have hM_big_le : M_big ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
  have hM_H_lt : akenoHConst < M := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM))
  have hM1000 : 1000 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_gt_max : max (max U_err (Real.exp L_req)) (max ((N0_min : ℝ) + 10) ((akenoHConst : ℝ) + 10)) < (M : ℝ) :=
    lt_of_lt_of_le hM_big (by exact_mod_cast hM_big_le)
  set N := 7 * M
  set R := Nat.floor ((M : ℝ) ^ akenoAlpha)
  set Q := Nat.floor ((Real.log (N : ℝ)) ^ P_Q) + 1
  set I := mI1 W akenoB akenoTau R
  set J := mJ1 W akenoB akenoTau R
  set L := Real.log (N : ℝ)
  have hN_ge_N0 : N0_min ≤ N := by
    have h1 : (N0_min : ℝ) < (M : ℝ) := by
      linarith [le_max_left ((N0_min : ℝ) + 10) ((akenoHConst : ℝ) + 10),
        le_max_right (max U_err (Real.exp L_req)) (max ((N0_min : ℝ) + 10) ((akenoHConst : ℝ) + 10))]
    have h2 : N0_min < M := by exact_mod_cast h1
    dsimp only [N]; omega
  obtain ⟨hR2, hRM, hI_lo, hI_hi, hJ_hi, hI_pos, _, hkap_lo⟩ := hsieve_M M hM_sieve
  obtain ⟨hQ1, h2QQ, hS_minor⟩ := hmin_bd N hN_ge_N0
  have hQ_eq : Q = Nat.floor ((Real.log (N : ℝ)) ^ (2 * B + 10)) + 1 := rfl
  have hQM : Q < M := by
    by_contra hge
    have hMQ : M ≤ Q := Nat.le_of_not_lt hge
    have h1 : 1000 * M ≤ Q * Q := Nat.mul_le_mul (hM1000.trans hMQ) hMQ
    have h2QQ' : 2 * Q * Q < 7 * M := h2QQ
    have h2 : 2 * (1000 * M) ≤ 2 * Q * Q := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h1
    omega
  have hR_le_Ma : (R : ℝ) ≤ (M : ℝ) ^ akenoAlpha := Nat.floor_le (by positivity)
  -- Establish `L_req ≤ L` and all consequences
  have hL_ge_req : L_req ≤ L := by
    have h1 : Real.exp L_req < (M : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_left _ _) hM_gt_max)
    have h2 : Real.exp L_req < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    exact ((Real.lt_log_iff_exp_lt (by dsimp only [N]; positivity)).mpr h2).le
  have hL_ge10 : 10 ≤ L := by
    have h1 : (10 : ℝ) ≤ 56 * (W : ℝ) ^ 3 + 10 := le_add_of_nonneg_left (by positivity)
    have h2 : 56 * (W : ℝ) ^ 3 + 10 ≤ L_req :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hlog3M_ge1 : 1 ≤ Real.log (3 * (M : ℝ)) := by
    have h1 : Real.exp 1 ≤ 3 * (M : ℝ) := by
      have : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1000
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  have hQ_ge_L : L ≤ (Q : ℝ) := by
    have hPQ1 : (1 : ℝ) ≤ P_Q := by
      dsimp only [P_Q, B]
      have : (0 : ℝ) ≤ (E_L2 : ℝ) := Nat.cast_nonneg E_L2
      linarith
    have h1 : L ≤ L ^ P_Q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL_ge1 hPQ1
    have h2 : L ^ P_Q ≤ (Q : ℝ) := by dsimp only [Q, L]; push_cast; linarith [Nat.lt_floor_add_one (L ^ P_Q)]
    linarith
  have hQ_le : (Q : ℝ) ≤ 2 * L ^ P_Q := by
    have hfl : (Nat.floor (L ^ P_Q) : ℝ) ≤ L ^ P_Q := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ L ^ P_Q := Real.one_le_rpow hL_ge1 hPQ_pos.le
    dsimp only [Q, L]; push_cast; linarith
  have h56W3_le_Q : 56 * (W : ℝ) ^ 3 ≤ (Q : ℝ) := by
    have h1 : 56 * (W : ℝ) ^ 3 + 10 ≤ L_req :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hWQ : W ≤ Q := by
    have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
    have hW_le : (W : ℝ) ≤ 56 * (W : ℝ) ^ 3 := by nlinarith only [hW1, sq_nonneg (W : ℝ)]
    exact_mod_cast (hW_le.trans h56W3_le_Q)
  have hlog_C0 : Real.log (3 * (M : ℝ)) + C0 + 2 ≤ 2 * L := by
    have h1 : C0 + 10 ≤ L_req := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : Real.log (3 * (M : ℝ)) ≤ L := Real.log_le_log (by positivity) (by dsimp only [N]; push_cast; linarith)
    linarith
  have hlog_W4 : Real.log (6 * (W : ℝ) * (M : ℝ) ^ 4) ≤ 5 * L := by
    have h1 : Real.log (6 * (W : ℝ)) + 10 ≤ L_req := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [Real.log_mul (by positivity) (pow_ne_zero 4 hM_pos.ne'), Real.log_pow]
    have hlogM_le : Real.log (M : ℝ) ≤ L := Real.log_le_log hM_pos (by dsimp only [N]; push_cast; linarith)
    push_cast; linarith
  have hlog_14 : Real.log (14 * (M : ℝ) ^ 2) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hM_pos.ne'), Real.log_pow]
    have hlog14 : Real.log 14 ≤ 10 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 by norm_num)
      have : Real.log 14 ≤ 4 := by
        have h1 : (14 : ℝ) ≤ Real.exp 4 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
          rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
      linarith
    have hlogM_le : Real.log (M : ℝ) ≤ L := Real.log_le_log hM_pos (by dsimp only [N]; push_cast; linarith)
    push_cast; linarith
  have hI_ge1 : 1 ≤ I := by
    have h1 : (4 * akenoB * ((W : ℝ) / (W.totient : ℝ))) / akenoAlpha + 10 ≤ L_req :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hα_pos : 0 < akenoAlpha := by unfold akenoAlpha; norm_num
    have hR_half : (M : ℝ) ^ akenoAlpha / 2 ≤ (R : ℝ) := by
      have h1' : (M : ℝ) ^ akenoAlpha - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
      have hM_big' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
      linarith
    have hlogR_lo : akenoAlpha * Real.log (M : ℝ) - 1 ≤ Real.log (R : ℝ) := by
      have hl := Real.log_le_log (by positivity) hR_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hM_pos] at hl
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlogM_lo : L - 2 ≤ Real.log (M : ℝ) := by
      have hN_log : L = Real.log 7 + Real.log (M : ℝ) := by
        dsimp only [L, N]; rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hM_pos.ne']
      have hlog7 : Real.log 7 ≤ 2 := by
        have h7 : (7 : ℝ) ≤ Real.exp 2 := by
          have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hs := pow_le_pow_left₀ (by norm_num) he 2
          rw [← Real.exp_nat_mul] at hs; norm_num at hs; linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h7
      linarith
    have hlogR_ge : 2 * akenoB * ((W : ℝ) / (W.totient : ℝ)) ≤ Real.log (R : ℝ) := by
      have hL_ge' : (4 * akenoB * ((W : ℝ) / (W.totient : ℝ))) / akenoAlpha + 10 ≤ L := by linarith
      have hm := (div_le_iff₀ hα_pos).mp (show (4 * akenoB * ((W : ℝ) / (W.totient : ℝ))) / akenoAlpha ≤ L - 10 by linarith)
      have hα_lt1 : akenoAlpha ≤ 1 := by unfold akenoAlpha; norm_num
      have hB_ge : 1 ≤ akenoB * ((W : ℝ) / (W.totient : ℝ)) := by
        have hWt : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
        have hrat1 : (1 : ℝ) ≤ (W : ℝ) / (W.totient : ℝ) := (one_le_div hW_tot_pos).mpr hWt
        unfold akenoB; nlinarith only [hrat1]
      nlinarith only [hm, hlogR_lo, hlogM_lo, hα_pos, hα_lt1, hB_ge]
    have hI_ge' : 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / (2 * akenoB) := by
      rw [one_le_div (by have := akenoB_pos; positivity)]
      have hm := mul_le_mul_of_nonneg_left hlogR_ge (div_nonneg hW_tot_pos.le hW_posR.le)
      refine le_trans ?_ hm
      field_simp [hW_tot_pos.ne', hW_posR.ne']; linarith
    linarith
  -- Step 5: extract `cF` for all `ra ∈ idxM1 D Q` via `F_major_inter_approx`
  have hcF_ex : ∀ ra : ℕ × ℕ, ra ∈ idxM1 D Q →
      ∃ c_F : ℂ,
        ‖c_F‖ ≤ 300 * ((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) *
          (∏ p ∈ (ra.1 / Nat.gcd ra.1 W).primeFactors, 19 * (akenoK : ℝ) / ((p : ℝ) - 2)) * I ^ akenoK ∧
        ∀ β : ℝ,
          ‖F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) - c_F * V_F M β‖ ≤
            (1 + 2 * Real.pi * (M : ℝ) * |β|) * ((ra.1 / Nat.gcd ra.1 W : ℕ) : ℝ) *
              ((W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) *
                ((akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
                    (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * ((ra.1 / Nat.gcd ra.1 W : ℕ) : ℝ) * (M : ℝ))) ^ 2 +
                  4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))) := by
    intro ra hra
    have hf := mem_filter.mp hra
    obtain ⟨hr1, hrQ, _, _, ha_cop⟩ := mem_majorIdx_iff.mp hf.1
    have hsq := hf.2.1
    set r_W := Nat.gcd ra.1 W
    set r_perp := ra.1 / r_W
    have hmul : r_W * r_perp = ra.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ra.1 W)
    have hsq_mul : Squarefree (r_W * r_perp) := hmul.symm ▸ hsq
    obtain ⟨hcop_io, _, hsq_p⟩ := Nat.squarefree_mul_iff.mp hsq_mul
    have hrW_pos : 1 ≤ r_W := Nat.gcd_pos_of_pos_left W hr1
    have hrp_pos : 1 ≤ r_perp := Nat.pos_of_ne_zero hsq_p.ne_zero
    have hrp_ltM : r_perp < M := lt_of_le_of_lt ((Nat.div_le_self ra.1 _).trans hrQ) hQM
    have hrp_copW : Nat.Coprime r_perp W := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd r_perp W).minFac
      have hpp := Nat.minFac_prime hne
      have hp_p : p ∣ r_perp := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp_W : p ∣ W := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hp_r : p ∣ ra.1 := hp_p.trans ⟨r_W, by rw [mul_comm, hmul]⟩
      exact hpp.not_dvd_one (hcop_io.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd hp_r hp_W) hp_p)
    obtain ⟨c_F, hc1, hc2⟩ := F_major_inter_approx hD_H hDK hR2 hRM (by omega) hC_grh hgrh_bd hC0 hsqf1 hdiv_tot
      hI_lo hJ_hi (Nat.gcd_dvd_right ra.1 W) hrW_pos hrp_copW hsq_p hrp_pos hrp_ltM (hmul.symm ▸ ha_cop)
    refine ⟨c_F, hc1, fun β => ?_⟩
    have hβ := hc2 β
    rwa [hmul] at hβ
  let cF : ℕ × ℕ → ℂ := fun ra => if h : ra ∈ idxM1 D Q then Classical.choose (hcF_ex ra h) else 0
  have hcF_norm : ∀ ra ∈ idxM1 D Q,
      ‖cF ra‖ ≤ (300 * ((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * I ^ akenoK) *
        (∏ p ∈ (ra.1 / Nat.gcd ra.1 W).primeFactors, 19 * (akenoK : ℝ) / ((p : ℝ) - 2)) := fun ra hra => by
    dsimp only [cF]; rw [dif_pos hra]
    exact (Classical.choose_spec (hcF_ex ra hra)).1.trans_eq (by ring)
  have hcF_approx : ∀ ra ∈ idxM1 D Q, ∀ β : ℝ,
      ‖F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) - cF ra * V_F M β‖ ≤
        (1 + 2 * Real.pi * (M : ℝ) * |β|) * ((ra.1 / Nat.gcd ra.1 W : ℕ) : ℝ) *
          ((W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) *
            ((akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) *
                (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * ((ra.1 / Nat.gcd ra.1 W : ℕ) : ℝ) * (M : ℝ))) ^ 2 +
              4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))) :=
    fun ra hra β => by dsimp only [cF]; rw [dif_pos hra]; exact (Classical.choose_spec (hcF_ex ra hra)).2 β
  -- Step 6: assemble `MainTerm_unif` and verify the 4 circle-method inequalities
  obtain ⟨IK, hIK_eq⟩ : ∃ x : ℝ, x = I ^ akenoK := ⟨I ^ akenoK, rfl⟩
  have hIK_ge1 : 1 ≤ IK := by rw [hIK_eq]; exact one_le_pow₀ hI_ge1
  have hIK_pos : 0 < IK := lt_of_lt_of_le zero_lt_one hIK_ge1
  obtain ⟨MainTerm_unif, hMT_eq⟩ : ∃ x : ℝ, x = c_D * (M : ℝ) * Real.log (3 * (M : ℝ)) * IK := ⟨_, rfl⟩
  have hMT_pos : 0 < MainTerm_unif := by
    rw [hMT_eq]
    exact mul_pos (mul_pos (mul_pos hcD_pos hM_pos) (lt_of_lt_of_le zero_lt_one hlog3M_ge1)) hIK_pos
  have hMT_ge_cDM : c_D * (M : ℝ) ≤ MainTerm_unif := by
    rw [hMT_eq]
    have hprod1 : 1 ≤ Real.log (3 * (M : ℝ)) * IK := one_le_mul_of_one_le_of_one_le hlog3M_ge1 hIK_ge1
    have hm := mul_le_mul_of_nonneg_left hprod1 (mul_nonneg hcD_pos.le hM_pos.le)
    linarith only [hm, show c_D * (M : ℝ) * (Real.log (3 * (M : ℝ)) * IK) =
      c_D * (M : ℝ) * Real.log (3 * (M : ℝ)) * IK by ring]
  -- (6a) Pointwise error bound `≤ (3/8) * MainTerm_unif`
  have hCerr_M : C_err * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot ≤ (3 / 8 : ℝ) * MainTerm_unif := by
    have hN_ge_Uerr : U_err ≤ (N : ℝ) := by
      have h1 : U_err < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_left _ _) hM_gt_max)
      dsimp only [N]; push_cast; linarith
    have hb := hU_err (N : ℝ) hN_ge_Uerr
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := hL_pos.le
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogN_nn _),
        abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hb
    change L ^ P_tot ≤ _ at hb
    have hN_rpow : (N : ℝ) ^ (8 / 1000 : ℝ) = (7 : ℝ) ^ (8 / 1000 : ℝ) * (M : ℝ) ^ (8 / 1000 : ℝ) := by
      dsimp only [N]; rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hM_pos.le]
    rw [hN_rpow] at hb
    have hLP : C_err * L ^ P_tot ≤ (3 / 8 : ℝ) * c_D * (M : ℝ) ^ (8 / 1000 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hb hCerr_pos.le
      have hcan : C_err * ((3 / 8 * c_D) / (C_err * (7 : ℝ) ^ (8 / 1000 : ℝ)) *
          ((7 : ℝ) ^ (8 / 1000 : ℝ) * (M : ℝ) ^ (8 / 1000 : ℝ))) = (3 / 8 : ℝ) * c_D * (M : ℝ) ^ (8 / 1000 : ℝ) := by
        have h7ne : (7 : ℝ) ^ (8 / 1000 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hCerr_pos.ne', h7ne]
      linarith only [hm, hcan]
    have hm := mul_le_mul_of_nonneg_left hLP (Real.rpow_nonneg hM_pos.le (992 / 1000 : ℝ))
    have hM_comb : (M : ℝ) ^ (992 / 1000 : ℝ) * (M : ℝ) ^ (8 / 1000 : ℝ) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have hle1 : C_err * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot ≤ (3 / 8 : ℝ) * (c_D * (M : ℝ)) := by
      have hm1 : (M : ℝ) ^ (992 / 1000 : ℝ) * (C_err * L ^ P_tot) = C_err * (M : ℝ) ^ (992 / 1000 : ℝ) * L ^ P_tot := by ring
      have hm2 : (M : ℝ) ^ (992 / 1000 : ℝ) * ((3 / 8 : ℝ) * c_D * (M : ℝ) ^ (8 / 1000 : ℝ)) = (3 / 8 : ℝ) * (c_D * (M : ℝ)) := by
        calc (M : ℝ) ^ (992 / 1000 : ℝ) * ((3 / 8 : ℝ) * c_D * (M : ℝ) ^ (8 / 1000 : ℝ))
            = (3 / 8 : ℝ) * (c_D * ((M : ℝ) ^ (992 / 1000 : ℝ) * (M : ℝ) ^ (8 / 1000 : ℝ))) := by ring
          _ = (3 / 8 : ℝ) * (c_D * (M : ℝ)) := by rw [hM_comb]
      linarith only [hm, hm1, hm2]
    linarith only [hle1, hMT_ge_cDM]
  -- (6b) `M1_main` L2 bound `≤ (ε / 4) * (2 * M) * (MainTerm_unif / 4)^2`
  have hM1_L2 : (∑ n ∈ Finset.Ico (2 * M) (4 * M),
        ‖∑ ra ∈ idxM1 D Q,
          ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
            (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β) *
              ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))‖ ^ 2) ≤
      (ε / 4) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 := by
    have hCcoeff_nn : 0 ≤ 300 * ((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) hW_posR.le)) hIK_pos.le
    have hcF_norm' : ∀ ra ∈ idxM1 D Q,
        ‖cF ra‖ ≤ (300 * ((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK) *
          (∏ p ∈ (ra.1 / Nat.gcd ra.1 W).primeFactors, 19 * (akenoK : ℝ) / ((p : ℝ) - 2)) := by
      intro ra hra; rw [hIK_eq]; exact hcF_norm ra hra
    have h1 := M1_main_L2_bound (D := D) (M := M) (Q := Q) (K := akenoK)
      (by unfold akenoK; omega) hD10 hDK (by omega) hQ1 h2QQ hCcoeff_nn cF hcF_norm'
    refine h1.trans ?_
    have hMT_sq : ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 =
        2 * (M : ℝ) ^ 3 * (1 / (80 * C_V) ^ 2) *
          (((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK) ^ 2 /
          ((W : ℝ) / (W.totient : ℝ)) ^ 2 := by
      rw [hMT_eq, hcD_eq]; push_cast
      generalize ((VSet D).card : ℝ) = vC
      generalize Real.log (3 * (M : ℝ)) = lM
      have hWne : (W : ℝ) ≠ 0 := hW_posR.ne'
      have hWtne : (W.totient : ℝ) ≠ 0 := hW_tot_pos.ne'
      generalize (W : ℝ) = wR at hWne ⊢
      generalize (W.totient : ℝ) = wtR at hWtne ⊢
      field_simp [hC_V.ne', hWne, hWtne]; ring
    rw [mul_assoc (ε / 4), hMT_sq]
    have hW_rat_ne : ((W : ℝ) / (W.totient : ℝ)) ≠ 0 := (div_pos hW_posR hW_tot_pos).ne'
    have hfac_nn : 0 ≤ (M : ℝ) ^ 3 * (((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK) ^ 2 /
        ((W : ℝ) / (W.totient : ℝ)) ^ 2 / (80 * C_V) ^ 2 := by
      exact div_nonneg (div_nonneg (mul_nonneg (pow_nonneg hM_pos.le 3) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hM1_ratio_D hfac_nn
    refine (le_trans (le_of_eq ?_) hmul).trans_eq ?_
    · change 400 * (M : ℝ) ^ 3 * (300 * ((VSet D).card : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK) ^ 2 *
          ((W : ℝ) / (W.totient : ℝ)) * (3000 * (akenoK : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) = _
      generalize ((VSet D).card : ℝ) = vC
      generalize Real.log (3 * (M : ℝ)) = lM
      have hWr_ne := hW_rat_ne
      generalize ((W : ℝ) / (W.totient : ℝ)) = wRat at hWr_ne ⊢
      generalize (W : ℝ) = wR
      generalize (akenoK : ℝ) = kR
      generalize (D : ℝ) = dR
      field_simp [hC_V.ne', hWr_ne]
    · generalize ((VSet D).card : ℝ) = vC
      generalize Real.log (3 * (M : ℝ)) = lM
      have hWr_ne := hW_rat_ne
      generalize ((W : ℝ) / (W.totient : ℝ)) = wRat at hWr_ne ⊢
      generalize (W : ℝ) = wR
      field_simp [hC_V.ne', hWr_ne]; ring
  -- (6c) `Minor` L2 bound `≤ (ε / 4) * (2 * M) * (MainTerm_unif / 4)^2`
  have hMin_L2 : (∑ n ∈ Finset.Ico (2 * M) (4 * M),
        ‖∫ α in minorSet N Q, F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)‖ ^ 2) ≤
      (ε / 4) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 := by
    have hS_on_min : ∀ α ∈ minorSet N Q, ‖S_theta N α‖ ≤ C_min * (N : ℝ) / L ^ B := by
      intro α hα
      refine hS_minor α hα.1 fun r hr a ha hmem => hα.2 ?_
      have hrI := mem_Icc.mp hr; have ha_f := mem_filter.mp ha; have haI := mem_Icc.mp ha_f.1
      exact Set.mem_iUnion₂.mpr ⟨(r, a), mem_majorIdx_iff.mpr ⟨hrI.1, hrI.2, haI.1, haI.2, ha_f.2⟩, hmem⟩
    have h1 := Minor_L2_bound (D := D) (R := R) (M := M) (Q := Q) (by omega) (by positivity) hS_on_min
    have hL2 := hL2_bd (D := D) hR2 hRM.le (by omega) hC0 hsqf1 hdiv_tot
    refine (h1.trans (mul_le_mul_of_nonneg_left hL2 (sq_nonneg _))).trans ?_
    have hpowE : (Real.log (3 * (M : ℝ)) + C0 + 2) ^ E_L2 ≤ (2 : ℝ) ^ E_L2 * L ^ (E_L2 : ℝ) := by
      have hp := pow_le_pow_left₀ (by linarith) hlog_C0 E_L2
      rwa [mul_pow, ← Real.rpow_natCast L E_L2] at hp
    have hL2B : (L ^ B) ^ 2 = L ^ (E_L2 : ℝ) * L ^ (20 : ℝ) := by
      rw [← Real.rpow_natCast (L ^ B) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
      exact congrArg (fun e : ℝ => L ^ e) (by dsimp only [B]; push_cast; ring)
    have hstep : (C_min * (N : ℝ) / L ^ B) ^ 2 * (C_L2 * (M : ℝ) * (Real.log (3 * (M : ℝ)) + C0 + 2) ^ E_L2) ≤
        (49 * C_min ^ 2 * C_L2 * (2 : ℝ) ^ E_L2 / L ^ (20 : ℝ)) * (M : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowE (by positivity : 0 ≤ C_L2 * (M : ℝ)))
        (sq_nonneg (C_min * (N : ℝ) / L ^ B))
      refine hm.trans_eq ?_
      rw [div_pow, hL2B]
      have hLE_ne : L ^ (E_L2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
      have hL20_ne : L ^ (20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
      dsimp only [N]; push_cast; field_simp [hLE_ne, hL20_ne]; ring
    refine hstep.trans ?_
    have hL20_ge : K_min_const ≤ L ^ (20 : ℝ) := by
      have h1' : K_min_const + 10 ≤ L_req := le_trans (le_max_right _ _) (le_max_right _ _)
      have hL1_20 : L ≤ L ^ (20 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 : ℝ) ≤ 20)
      linarith
    have hcoef_le : 49 * C_min ^ 2 * C_L2 * (2 : ℝ) ^ E_L2 / L ^ (20 : ℝ) ≤ (ε / 32) * c_D ^ 2 := by
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 49 * C_min ^ 2 * C_L2 * (2 : ℝ) ^ E_L2) hKmin_pos hL20_ge
      refine hdiv.trans_eq ?_
      have hnum_ne : 49 * C_min ^ 2 * C_L2 * (2 : ℝ) ^ E_L2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC_min.ne')) hC_L2.ne') (pow_ne_zero E_L2 (by norm_num))
      dsimp only [K_min_const]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum_ne]
    have hMT_sq_lo : (c_D * (M : ℝ)) ^ 2 ≤ MainTerm_unif ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hcD_pos.le hM_pos.le) hMT_ge_cDM 2
    have hcomb1 := mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hM_pos.le 3)
    have hcomb2 : (ε / 32) * c_D ^ 2 * (M : ℝ) ^ 3 ≤ (ε / 4) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 := by
      have hre : (ε / 4) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 = (ε / 32) * (M : ℝ) * MainTerm_unif ^ 2 := by
        push_cast; ring
      rw [hre]
      have hm := mul_le_mul_of_nonneg_left hMT_sq_lo (by positivity : 0 ≤ (ε / 32) * (M : ℝ))
      linarith [show (ε / 32) * (M : ℝ) * (c_D * (M : ℝ)) ^ 2 = (ε / 32) * c_D ^ 2 * (M : ℝ) ^ 3 by ring]
    linarith
  -- Step 7: Chebyshev on `BadI := (Finset.Ico (2 * M) (4 * M)).filter (fun n => ¬ AkenoGood n)`
  set BadI := (Finset.Ico (2 * M) (4 * M)).filter (fun n => ¬ AkenoGood n)
  let IM1_main : ℕ → ℂ := fun n => ∑ ra ∈ idxM1 D Q,
    ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
      (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β) *
        ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
  let IMin : ℕ → ℂ := fun n => ∫ α in minorSet N Q, F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)
  have hcheb_pt : ∀ n ∈ BadI, 2 * (MainTerm_unif / 4) ^ 2 ≤ ‖IM1_main n‖ ^ 2 + ‖IMin n‖ ^ 2 := by
    intro n hn
    have hnI := mem_Ico.mp (mem_filter.mp hn).1
    have hbad : ¬ AkenoGood n := (mem_filter.mp hn).2
    have hR_le0 : (∑ m ∈ Finset.Icc M (2 * M), wSigned D R M m * thetaPrime (2 * n - m)) ≤ 0 := by
      by_contra hnot; exact hbad (good_of_R_pos hM_H_lt hnI.1 hnot)
    set Δ : ℝ := (Q : ℝ) / (N : ℝ)
    have hcont : Continuous (fun α : ℝ => F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)) :=
      ((F_wSigned_continuous D R M).mul (S_theta_continuous N)).mul (ee_continuous.comp (continuous_const.mul continuous_id))
    have hR_int := R_eq_integral D R M n hnI.1 hnI.2 Δ
    have hsplit := setIntegral_Ioc_major_minor_split (D := D) hQ1 h2QQ hcont
    -- Decompose `M0` into `IM0_main + IM0_err` and `M1` into `IM1_main + IM1_err`
    set kap := akenoKappa W R M
    let IM0_main : ℂ := ∑ ra ∈ idxM0 D Q,
      ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
        ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
          ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β) *
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
    let IM0_err : ℂ := ∑ ra ∈ idxM0 D Q,
      ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
        (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
          ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
    let IM1_err : ℂ := ∑ ra ∈ idxM1 D Q,
      ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
        (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
          (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
          ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))
    let IMnsqf : ℂ := ∑ ra ∈ idxMnsqf Q,
      ∫ α in majorArc N Q ra.1 ra.2, F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)
    have hM0_add : (∑ ra ∈ idxM0 D Q, ∫ α in majorArc N Q ra.1 ra.2,
          F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)) = IM0_main + IM0_err := by
      dsimp only [IM0_main, IM0_err]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ra _ => ?_
      rw [integral_majorArc_shift N Q ra.1 ra.2]
      have hi1 : IntegrableOn (fun β => ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β)))
          (Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) volume :=
        (((continuous_const.mul (V_F_continuous M)).mul (continuous_const.mul (V_S_continuous N))).mul
          (ee_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).integrableOn_Icc
      have hi2 : IntegrableOn (fun β => (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
            ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
              ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β)))
          (Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) volume :=
        ((((((F_wSigned_continuous D R M).comp (continuous_const.add continuous_id)).mul
            ((S_theta_continuous N).comp (continuous_const.add continuous_id))).sub
          ((continuous_const.mul (V_F_continuous M)).mul (continuous_const.mul (V_S_continuous N)))).mul
          (ee_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))))).integrableOn_Icc
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Icc fun β _ => by ring
    have hM1_add : (∑ ra ∈ idxM1 D Q, ∫ α in majorArc N Q ra.1 ra.2,
          F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)) = IM1_main n + IM1_err := by
      dsimp only [IM1_main, IM1_err]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ra _ => ?_
      rw [integral_majorArc_shift N Q ra.1 ra.2]
      have hi1 : IntegrableOn (fun β => (cF ra * V_F M β) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β)))
          (Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) volume :=
        (((continuous_const.mul (V_F_continuous M)).mul (continuous_const.mul (V_S_continuous N))).mul
          (ee_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).integrableOn_Icc
      have hi2 : IntegrableOn (fun β => (F_wSigned D R M ((ra.2 : ℝ) / (ra.1 : ℝ) + β) * S_theta N ((ra.2 : ℝ) / (ra.1 : ℝ) + β) -
            (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β)) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β)))
          (Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) volume :=
        ((((((F_wSigned_continuous D R M).comp (continuous_const.add continuous_id)).mul
            ((S_theta_continuous N).comp (continuous_const.add continuous_id))).sub
          ((continuous_const.mul (V_F_continuous M)).mul (continuous_const.mul (V_S_continuous N)))).mul
          (ee_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))))).integrableOn_Icc
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Icc fun β _ => by ring
    have hR_decomp : ((∑ m ∈ Finset.Icc M (2 * M), wSigned D R M m * thetaPrime (2 * n - m) : ℝ) : ℂ) =
        IM0_main + IM1_main n + IMin n + (IM0_err + IM1_err + IMnsqf) := by
      have hR_int' : (∫ α in Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ)),
            F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)) =
          ((∑ m ∈ Finset.Icc M (2 * M), wSigned D R M m * thetaPrime (2 * n - m) : ℝ) : ℂ) := by
        simpa only [Δ, add_comm (1 : ℝ)] using hR_int
      have h1 := hR_int'.symm.trans hsplit
      rw [hM0_add, hM1_add] at h1
      dsimp only [IMin, IMnsqf]
      linear_combination h1
    -- Lower bound `(IM0_main).re ≥ (7 / 8) * MainTerm_unif`
    have hIM0_re : (7 / 8 : ℝ) * MainTerm_unif ≤ IM0_main.re := by
      set Exact_n : ℝ := ((M + 1 : ℕ) : ℝ) * kap * ((W : ℝ) / (W.totient : ℝ)) * ((VGood D n).card : ℝ)
      have hkap_lo' : (1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK ≤ kap := by
        rw [hIK_eq]; exact hkap_lo
      have hkap_nn : 0 ≤ kap :=
        le_trans (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by linarith) hW_posR.le)) hIK_pos.le) hkap_lo'
      have hM0_app := M0_main_approx (D := D) (R := R) (M := M) (Q := Q) (n := n) (by omega) hQ1 hWQ h2QQ hnI.1 hnI.2
      have htrunc : ((W : ℝ) ^ 3 * |kap| * (N : ℝ)) / (2 * (Q : ℝ)) ≤ (1 / 8 : ℝ) * Exact_n := by
        rw [abs_of_nonneg hkap_nn]
        have h1 : (W : ℝ) ^ 3 * (N : ℝ) / (2 * (Q : ℝ)) ≤ (1 / 8 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          dsimp only [N]; push_cast
          have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
          have h56 : 56 * (W : ℝ) ^ 3 * (M : ℝ) ≤ (Q : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right h56W3_le_Q hM_pos.le
          have hW3M_nn : 0 ≤ (W : ℝ) ^ 3 * (M : ℝ) := mul_nonneg (pow_nonneg hW_posR.le 3) hM_pos.le
          linarith only [h56, hQ_posR, hW3M_nn]
        have hW_rat1 : (1 : ℝ) ≤ (W : ℝ) / (W.totient : ℝ) :=
          (one_le_div hW_tot_pos).mpr (by exact_mod_cast Nat.totient_le W)
        have hVG1 : (1 : ℝ) ≤ ((VGood D n).card : ℝ) := by exact_mod_cast VGood_card_pos D n
        have hfac1 : (1 : ℝ) ≤ ((W : ℝ) / (W.totient : ℝ)) * ((VGood D n).card : ℝ) :=
          one_le_mul_of_one_le_of_one_le hW_rat1 hVG1
        have h2 := mul_le_mul_of_nonneg_right h1 hkap_nn
        have h3 := mul_le_mul_of_nonneg_left hfac1 (show 0 ≤ (1 / 8 : ℝ) * ((M + 1 : ℕ) : ℝ) * kap by positivity)
        dsimp only [Exact_n]
        linarith [show (W : ℝ) ^ 3 * kap * (N : ℝ) / (2 * (Q : ℝ)) = (W : ℝ) ^ 3 * (N : ℝ) / (2 * (Q : ℝ)) * kap by ring]
      have hExact_ge : MainTerm_unif ≤ Exact_n := by
        have hVG_pos : (0 : ℝ) < ((VGood D n).card : ℝ) := by exact_mod_cast VGood_card_pos D n
        have hVG_lo : ((VSet D).card : ℝ) / (C_V * ((W : ℝ) / (W.totient : ℝ)) ^ 2) ≤ ((VGood D n).card : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have h := (div_le_iff₀ hVG_pos).mp (hV_rat D n)
          linarith
        have hM1_le : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlo_nn : 0 ≤ (1 / 20 : ℝ) * (Real.log (3 * (M : ℝ)) / (W : ℝ)) * IK :=
          mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by linarith) hW_posR.le)) hIK_pos.le
        have h1 := mul_le_mul hM1_le hkap_lo' hlo_nn (by positivity)
        have hVGlo_nn : 0 ≤ ((VSet D).card : ℝ) / (C_V * ((W : ℝ) / (W.totient : ℝ)) ^ 2) :=
          div_nonneg (Nat.cast_nonneg _) (mul_nonneg hC_V.le (sq_nonneg _))
        have h2 := mul_le_mul h1 hVG_lo hVGlo_nn (mul_nonneg (Nat.cast_nonneg _) hkap_nn)
        have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg hW_posR.le hW_tot_pos.le)
        refine (le_of_eq ?_).trans (h3.trans_eq ?_)
        · rw [hMT_eq, hcD_eq]
          generalize ((VSet D).card : ℝ) = vC
          generalize Real.log (3 * (M : ℝ)) = lM
          have hWne : (W : ℝ) ≠ 0 := hW_posR.ne'
          have hWtne : (W.totient : ℝ) ≠ 0 := hW_tot_pos.ne'
          generalize (W : ℝ) = wR at hWne ⊢
          generalize (W.totient : ℝ) = wtR at hWtne ⊢
          field_simp [hC_V.ne', hWne, hWtne]
        · dsimp only [Exact_n]; ring
      have hre_diff : |IM0_main.re - Exact_n| ≤ ((W : ℝ) ^ 3 * |kap| * (N : ℝ)) / (2 * (Q : ℝ)) := by
        have h := (Complex.abs_re_le_norm (IM0_main - (Exact_n : ℂ))).trans hM0_app
        simpa only [Complex.sub_re, Complex.ofReal_re] using h
      rw [abs_le] at hre_diff
      linarith
    have herr_bd : ‖IM0_err + IM1_err + IMnsqf‖ ≤ (3 / 8 : ℝ) * MainTerm_unif :=
      (pointwise_major_errors_le hD_H hDK hR2 hRM (by omega) hR_le_Ma hQ1 hQM h2QQ hQ_le hPQ_pos.le
        hlog3M_ge1 hL_ge1 hlog_C0 hlog_W4 hlog_14 hC_grh hgrh_bd hC0 hsqf1 hdiv_tot hC_F_sup
        (fun α => hF_sup_bd (D := D) hR2 hRM.le (by omega) hC0 hsqf1 hdiv_tot α) cF hcF_approx n).trans hCerr_M
    have hre_eq : (∑ m ∈ Finset.Icc M (2 * M), wSigned D R M m * thetaPrime (2 * n - m)) =
        IM0_main.re + (IM1_main n).re + (IMin n).re + (IM0_err + IM1_err + IMnsqf).re := by
      have h := congrArg Complex.re hR_decomp
      simpa only [Complex.ofReal_re, Complex.add_re] using h
    have herr_re : |(IM0_err + IM1_err + IMnsqf).re| ≤ (3 / 8 : ℝ) * MainTerm_unif :=
      (Complex.abs_re_le_norm _).trans herr_bd
    have hM1_re : |(IM1_main n).re| ≤ ‖IM1_main n‖ := Complex.abs_re_le_norm _
    have hMin_re : |(IMin n).re| ≤ ‖IMin n‖ := Complex.abs_re_le_norm _
    rw [abs_le] at herr_re hM1_re hMin_re
    have hsum_ge : MainTerm_unif / 2 ≤ ‖IM1_main n‖ + ‖IMin n‖ := by linarith
    have hsq := pow_le_pow_left₀ (div_nonneg hMT_pos.le (by norm_num)) hsum_ge 2
    nlinarith only [hsq, sq_nonneg (‖IM1_main n‖ - ‖IMin n‖)]
  have hsum_bad : (BadI.card : ℝ) * (2 * (MainTerm_unif / 4) ^ 2) ≤
      (ε / 2) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 := by
    calc (BadI.card : ℝ) * (2 * (MainTerm_unif / 4) ^ 2)
        = ∑ _n ∈ BadI, (2 * (MainTerm_unif / 4) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ BadI, (‖IM1_main n‖ ^ 2 + ‖IMin n‖ ^ 2) := Finset.sum_le_sum hcheb_pt
      _ ≤ ∑ n ∈ Finset.Ico (2 * M) (4 * M), (‖IM1_main n‖ ^ 2 + ‖IMin n‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ n ∈ Finset.Ico (2 * M) (4 * M), ‖IM1_main n‖ ^ 2) +
          (∑ n ∈ Finset.Ico (2 * M) (4 * M), ‖IMin n‖ ^ 2) := Finset.sum_add_distrib
      _ ≤ (ε / 4) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 +
          (ε / 4) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 := add_le_add hM1_L2 hMin_L2
      _ = _ := by ring
  have hden_pos : 0 < 2 * (MainTerm_unif / 4) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (div_pos hMT_pos (by norm_num)))
  have hrew : (ε / 2) * ((2 * M : ℕ) : ℝ) * (MainTerm_unif / 4) ^ 2 =
      ((ε / 4) * ((2 * M : ℕ) : ℝ)) * (2 * (MainTerm_unif / 4) ^ 2) := by ring
  rw [hrew] at hsum_bad
  exact le_of_mul_le_mul_right hsum_bad hden_pos

/-- Main theorem conditional only on `TZPS.GrhProgHyp`, matching the exact frozen statement. -/
theorem akeno_main_of_grh (hgrh : TZPS.GrhProgHyp) : (by
  classical
  let H : ℕ := 56250000
  exact
    ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, 2 ≤ X₀ ∧
        ∀ X : ℕ, X₀ ≤ X →
          (((Finset.Icc 2 X).filter (fun n =>
            ¬ ∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p < p' ∧ p' ≤ 2 * n ∧ p' - p ≤ H ∧
              (∃ q : ℕ, q.Prime ∧ (|(2 * (n : ℤ) - (p : ℤ) - (q : ℤ))| ≤ (H : ℤ))) ∧
              (∃ q' : ℕ, q'.Prime ∧ (|(2 * (n : ℤ) - (p' : ℤ) - (q' : ℤ))| ≤ (H : ℤ))))).card : ℝ) ≤
            ε * (X : ℝ)) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨M0, hM0, hdyad⟩ := dyadic_exception_bound hgrh hε
  obtain ⟨X0, hX0, hprefix⟩ := dyadic_exceptions_to_prefix hε hM0 hdyad
  refine ⟨X0, hX0, fun X hX => ?_⟩
  have hfilt : (Finset.Icc 2 X).filter (fun n =>
      ¬ ∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p < p' ∧ p' ≤ 2 * n ∧ p' - p ≤ 56250000 ∧
        (∃ q : ℕ, q.Prime ∧ (|(2 * (n : ℤ) - (p : ℤ) - (q : ℤ))| ≤ ((56250000 : ℕ) : ℤ))) ∧
        (∃ q' : ℕ, q'.Prime ∧ (|(2 * (n : ℤ) - (p' : ℤ) - (q' : ℤ))| ≤ ((56250000 : ℕ) : ℤ)))) =
      (Finset.Icc 2 X).filter (fun n => ¬ AkenoGood n) := by
    ext n; simp only [mem_filter]; simp only [AkenoGood, akenoHConst]
  rw [hfilt]
  exact hprefix X hX

end AkenoGap
