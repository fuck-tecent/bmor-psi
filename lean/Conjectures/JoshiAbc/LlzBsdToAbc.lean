import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.JoshiAbc.LlzBsdToAbc : (∀ (N : ℕ → ℕ → ℝ)
    (Nd L Sha Omega Tam T : ℕ → ℕ → ℤ → ℝ),
  (∀ η : ℝ, 0 < η → η < 1/6 →
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
        let R : ℝ := (∏ p ∈ (a*b*c).primeFactors, (p : ℝ))
        1 ≤ N a b ∧ N a b ≤ K * R ∧
        ∃ d : ℤ, d ≠ 0 ∧ Squarefree d.natAbs ∧
          let D : ℝ := d.natAbs
          D ≤ K * (N a b)^η ∧ (N a b)^(-η) / K ≤ L a b d ∧
          1 ≤ Nd a b d ∧ Nd a b d ≤ K * N a b * D^2 ∧
          0 ≤ Sha a b d ∧ Sha a b d ≤ K * (Nd a b d)^(1/2+η) ∧
          0 ≤ Omega a b d * Tam a b d ∧
          Omega a b d * Tam a b d ≤ K * (D * (c : ℝ))^(-1/2+η) ∧
          1 ≤ T a b d ∧ L a b d * (T a b d)^2 = Sha a b d * (Omega a b d * Tam a b d)) →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (∏ p ∈ (a*b*c).primeFactors, (p : ℝ))^(1+ε)) := by
  intro N Nd L Sha Omega Tam T H ε hε
  set eta : ℝ := 2*ε/(195+52*ε) with heta
  have heta_pos : 0 < eta := by
    rw [heta]
    positivity
  have heta_le12 : eta ≤ 1/12 := by
    rw [heta, div_le_iff₀ (by positivity : (0:ℝ) < 195+52*ε)]
    nlinarith [hε]
  have heta_lt : eta < 1/6 := lt_of_le_of_lt heta_le12 (by norm_num)
  have heta_small : eta*(7+2*ε) + 6*eta^2 ≤ ε := by
    have h1 : (2*ε/(195+52*ε))*(15+4*ε) = 2*ε/13 := by
      field_simp
      ring
    rw [heta]
    nlinarith [h1, heta_le12, heta_pos, hε]
  obtain ⟨K, hK1, hK⟩ := H eta heta_pos heta_lt
  have hKpos : (0:ℝ) < K := by linarith
  have hbeta : 0 < 1/2 - eta := by linarith
  refine ⟨K ^ ((4+4*eta+(1/2+2*eta+eta*(1/2+3*eta)))/(1/2-eta)), Real.rpow_pos_of_pos hKpos _, ?_⟩
  intro a b c ha hb hc hcop
  obtain ⟨hN1, hN2, d, hd0, hdsq, htail⟩ := hK a b c ha hb hc hcop
  obtain ⟨hDle, hLge, hNd1, hNd2, hSha0, hSha, hOm0, hOm, hT1, hLT⟩ := htail
  have hprodpos : 0 < ∏ p ∈ (a*b*c).primeFactors, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  let P : ℝ := ∏ p ∈ (a*b*c).primeFactors, (p : ℝ)
  have hPpos : 0 < P := hprodpos
  have hP1 : 1 ≤ P := by
    have hnat : 0 < ∏ p ∈ (a*b*c).primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have h1 : (1:ℝ) ≤ ((∏ p ∈ (a*b*c).primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_prod] at h1
    exact h1
  have hN2' : N a b ≤ K * P := hN2
  have hDle' : (d.natAbs : ℝ) ≤ K * (N a b)^eta := hDle
  have hc0 : (0:ℝ) < (c:ℝ) := by
    have hcpos : 0 < c := by omega
    exact_mod_cast hcpos
  have hNpos : (0:ℝ) < N a b := lt_of_lt_of_le zero_lt_one hN1
  have hD1 : (1:ℝ) ≤ (d.natAbs : ℝ) := by
    have : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    exact_mod_cast this
  have hDpos : (0:ℝ) < (d.natAbs : ℝ) := lt_of_lt_of_le zero_lt_one hD1
  have hD0 : (0:ℝ) ≤ (d.natAbs : ℝ) := le_of_lt hDpos
  have hT2 : 1 ≤ (T a b d)^2 := by nlinarith [hT1]
  have hLle1 : L a b d ≤ Sha a b d * (Omega a b d * Tam a b d) := by
    have hLeq : L a b d = Sha a b d * (Omega a b d * Tam a b d) / (T a b d)^2 := by
      rw [← hLT]
      field_simp
    rw [hLeq]
    exact div_le_self (mul_nonneg hSha0 hOm0) hT2
  have hLle2 : L a b d ≤ K * (Nd a b d)^(1/2+eta) * (K * ((d.natAbs : ℝ) * (c:ℝ))^(-1/2+eta)) := by
    refine hLle1.trans ?_
    exact mul_le_mul hSha hOm hOm0 (by positivity)
  have hNd0 : (0:ℝ) ≤ Nd a b d := by linarith
  have hpowNd : (Nd a b d)^(1/2+eta) ≤ (K * N a b * (d.natAbs : ℝ)^2)^(1/2+eta) :=
    Real.rpow_le_rpow hNd0 hNd2 (by linarith)
  have hLle3 : L a b d ≤ K * (K * N a b * ((d.natAbs : ℝ)^2))^(1/2+eta) * (K * ((d.natAbs : ℝ) * (c:ℝ))^(-1/2+eta)) := by
    refine hLle2.trans ?_
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowNd (by positivity)) (by positivity)
  have hexpand : K * (K * N a b * ((d.natAbs : ℝ)^2))^(1/2+eta) * (K * ((d.natAbs : ℝ) * (c:ℝ))^(-1/2+eta))
      = K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * (c:ℝ)^(-1/2+eta) := by
    have hN0 : (0:ℝ) ≤ N a b := le_of_lt hNpos
    have hc0' : (0:ℝ) ≤ (c:ℝ) := le_of_lt hc0
    have h1 : (K * N a b * ((d.natAbs : ℝ)^2))^(1/2+eta)
        = K^(1/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1+2*eta) := by
      rw [Real.mul_rpow (mul_nonneg hKpos.le hN0) (by positivity : (0:ℝ) ≤ (d.natAbs : ℝ)^2)]
      rw [Real.mul_rpow hKpos.le hN0]
      rw [show ((d.natAbs : ℝ)^2)^(1/2+eta) = ((d.natAbs : ℝ))^(1+2*eta) from by
        rw [← Real.rpow_natCast (x := (d.natAbs : ℝ)) (n := 2), ← Real.rpow_mul hD0]
        congr 1
        ring]
    have h2 : ((d.natAbs : ℝ) * (c:ℝ))^(-1/2+eta)
        = ((d.natAbs : ℝ))^(-1/2+eta) * (c:ℝ)^(-1/2+eta) :=
      Real.mul_rpow hD0 hc0'
    have hKc : K * K^(1/2+eta) * K = K^(5/2+eta) := by
      have hh := Real.rpow_add hKpos (2:ℝ) (1/2+eta)
      rw [show (2:ℝ) + (1/2+eta) = 5/2+eta by ring] at hh
      have h2 : K^2 = K^(2:ℝ) := (Real.rpow_natCast (x := K) (n := 2)).symm
      calc K * K^(1/2+eta) * K = K^2 * K^(1/2+eta) := by ring
        _ = K^(2:ℝ) * K^(1/2+eta) := by rw [h2]
        _ = K^(5/2+eta) := hh.symm
    have hDc : ((d.natAbs : ℝ))^(1+2*eta) * ((d.natAbs : ℝ))^(-1/2+eta)
        = ((d.natAbs : ℝ))^(1/2+3*eta) := by
      rw [← Real.rpow_add hDpos]
      congr 1
      ring
    calc K * (K * N a b * ((d.natAbs : ℝ)^2))^(1/2+eta) * (K * ((d.natAbs : ℝ) * (c:ℝ))^(-1/2+eta))
        = K * (K^(1/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1+2*eta))
          * (K * (((d.natAbs : ℝ))^(-1/2+eta) * (c:ℝ)^(-1/2+eta))) := by rw [h1, h2]
      _ = (K * K^(1/2+eta) * K) * ((N a b)^(1/2+eta) * (((d.natAbs : ℝ))^(1+2*eta) * ((d.natAbs : ℝ))^(-1/2+eta)))
          * (c:ℝ)^(-1/2+eta) := by ring
      _ = K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * (c:ℝ)^(-1/2+eta) := by
          rw [hKc, hDc]
          ring
  have hbound1 : (N a b)^(-eta)/K ≤ K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * (c:ℝ)^(-1/2+eta) :=
    hLge.trans (hLle3.trans_eq hexpand)
  have hc1 : (c:ℝ)^(-1/2+eta) * (c:ℝ)^(1/2-eta) = 1 := by
    rw [← Real.rpow_add hc0]
    have hsum : (-1/2+eta) + (1/2-eta) = 0 := by ring
    rw [hsum, Real.rpow_zero]
  have hm1 : ((N a b)^(-eta) * (c:ℝ)^(1/2-eta))/K
      ≤ K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := by
    have h0 : (N a b)^(-eta)/K * (c:ℝ)^(1/2-eta) = ((N a b)^(-eta) * (c:ℝ)^(1/2-eta))/K := by ring
    rw [← h0]
    have hstep := mul_le_mul_of_nonneg_right hbound1 (Real.rpow_nonneg hc0.le (1/2-eta))
    refine hstep.trans_eq ?_
    calc (K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * (c:ℝ)^(-1/2+eta)) * (c:ℝ)^(1/2-eta)
        = (K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta)) * ((c:ℝ)^(-1/2+eta) * (c:ℝ)^(1/2-eta)) := by ring
      _ = K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := by rw [hc1, mul_one]
  have hNN : (N a b)^(-eta) * (N a b)^eta = 1 := by
    rw [← Real.rpow_add hNpos]
    have hsum : (-eta) + eta = 0 := by ring
    rw [hsum, Real.rpow_zero]
  have hm2 : (c:ℝ)^(1/2-eta) ≤ K^(7/2+eta) * (N a b)^(1/2+2*eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := by
    have h1 : (N a b)^(-eta) * (c:ℝ)^(1/2-eta)
        ≤ K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * K :=
      (div_le_iff₀ hKpos).mp hm1
    have hKK : K^(5/2+eta) * K = K^(7/2+eta) := by
      have hh := Real.rpow_add hKpos (5/2+eta) (1:ℝ)
      rw [show (5/2+eta) + 1 = 7/2+eta by ring, Real.rpow_one] at hh
      exact hh.symm
    have hK2 : K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * K
        = K^(7/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := by
      calc K^(5/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * K
          = (K^(5/2+eta) * K) * ((N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta)) := by ring
        _ = K^(7/2+eta) * ((N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta)) := by rw [hKK]
        _ = K^(7/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := by ring
    have h2 : (N a b)^(-eta) * (c:ℝ)^(1/2-eta)
        ≤ K^(7/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := h1.trans_eq hK2
    calc (c:ℝ)^(1/2-eta)
        = (N a b)^(-eta) * (N a b)^eta * (c:ℝ)^(1/2-eta) := by rw [hNN, one_mul]
      _ = ((N a b)^(-eta) * (c:ℝ)^(1/2-eta)) * (N a b)^eta := by ring
      _ ≤ (K^(7/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta)) * (N a b)^eta :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le eta)
      _ = K^(7/2+eta) * (N a b)^(1/2+2*eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := by
          have hNN2 : (N a b)^(1/2+eta) * (N a b)^eta = (N a b)^(1/2+2*eta) := by
            have hh := Real.rpow_add hNpos (1/2+eta) eta
            rw [show (1/2+eta) + eta = 1/2+2*eta by ring] at hh
            exact hh.symm
          calc K^(7/2+eta) * (N a b)^(1/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta) * (N a b)^eta
              = (K^(7/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta)) * ((N a b)^(1/2+eta) * (N a b)^eta) := by ring
            _ = (K^(7/2+eta) * ((d.natAbs : ℝ))^(1/2+3*eta)) * (N a b)^(1/2+2*eta) := by rw [hNN2]
            _ = K^(7/2+eta) * (N a b)^(1/2+2*eta) * ((d.natAbs : ℝ))^(1/2+3*eta) := by ring
  have hDpow2 : ((d.natAbs : ℝ))^(1/2+3*eta) ≤ (K * (N a b)^eta)^(1/2+3*eta) :=
    Real.rpow_le_rpow hD0 hDle' (by linarith)
  have hm3 : (c:ℝ)^(1/2-eta) ≤ K^(4+4*eta) * (N a b)^(1/2+2*eta+eta*(1/2+3*eta)) := by
    refine hm2.trans ?_
    calc K^(7/2+eta) * (N a b)^(1/2+2*eta) * ((d.natAbs : ℝ))^(1/2+3*eta)
        ≤ K^(7/2+eta) * (N a b)^(1/2+2*eta) * (K * (N a b)^eta)^(1/2+3*eta) := by
          apply mul_le_mul_of_nonneg_left hDpow2
          positivity
      _ = K^(4+4*eta) * (N a b)^(1/2+2*eta+eta*(1/2+3*eta)) := by
          rw [Real.mul_rpow hKpos.le (Real.rpow_nonneg hNpos.le eta)]
          rw [← Real.rpow_mul hNpos.le]
          have hKK2 : K^(7/2+eta) * K^(1/2+3*eta) = K^(4+4*eta) := by
            have hh := Real.rpow_add hKpos (7/2+eta) (1/2+3*eta)
            rw [show (7/2+eta) + (1/2+3*eta) = 4+4*eta by ring] at hh
            exact hh.symm
          have hNN3 : (N a b)^(1/2+2*eta) * (N a b)^(eta*(1/2+3*eta))
              = (N a b)^(1/2+2*eta+eta*(1/2+3*eta)) := by
            have hh := Real.rpow_add hNpos (1/2+2*eta) (eta*(1/2+3*eta))
            rw [show (1/2+2*eta) + eta*(1/2+3*eta) = 1/2+2*eta+eta*(1/2+3*eta) by ring] at hh
            exact hh.symm
          calc K^(7/2+eta) * (N a b)^(1/2+2*eta) * (K^(1/2+3*eta) * (N a b)^(eta*(1/2+3*eta)))
              = (K^(7/2+eta) * K^(1/2+3*eta)) * ((N a b)^(1/2+2*eta) * (N a b)^(eta*(1/2+3*eta))) := by ring
            _ = K^(4+4*eta) * ((N a b)^(1/2+2*eta) * (N a b)^(eta*(1/2+3*eta))) := by rw [hKK2]
            _ = K^(4+4*eta) * (N a b)^(1/2+2*eta+eta*(1/2+3*eta)) := by rw [hNN3]
  have hEx : (0:ℝ) ≤ 1/2+2*eta+eta*(1/2+3*eta) := by nlinarith [heta_pos]
  have hNP : (N a b)^(1/2+2*eta+eta*(1/2+3*eta)) ≤ (K*P)^(1/2+2*eta+eta*(1/2+3*eta)) :=
    Real.rpow_le_rpow hNpos.le hN2' hEx
  have hm4 : (c:ℝ)^(1/2-eta) ≤ K^(4+4*eta+ (1/2+2*eta+eta*(1/2+3*eta))) * P^(1/2+2*eta+eta*(1/2+3*eta)) := by
    refine hm3.trans ?_
    have hstep := mul_le_mul_of_nonneg_left hNP (by positivity : (0:ℝ) ≤ K^(4+4*eta))
    refine hstep.trans_eq ?_
    rw [Real.mul_rpow hKpos.le hPpos.le]
    calc K^(4+4*eta) * (K^(1/2+2*eta+eta*(1/2+3*eta)) * P^(1/2+2*eta+eta*(1/2+3*eta)))
        = (K^(4+4*eta) * K^(1/2+2*eta+eta*(1/2+3*eta))) * P^(1/2+2*eta+eta*(1/2+3*eta)) := by ring
      _ = K^(4+4*eta+ (1/2+2*eta+eta*(1/2+3*eta))) * P^(1/2+2*eta+eta*(1/2+3*eta)) := by
          rw [← Real.rpow_add hKpos]
  have hexpE : (1/2+2*eta+eta*(1/2+3*eta))/(1/2-eta) ≤ 1+ε := by
    rw [div_le_iff₀ hbeta]
    nlinarith [heta_small, heta_le12, heta_pos, hε]
  have hpow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (c:ℝ)^(1/2-eta)) hm4
    (by positivity : (0:ℝ) ≤ 1/(1/2-eta))
  have hcl : ((c:ℝ)^(1/2-eta))^(1/(1/2-eta)) = (c:ℝ) := by
    rw [← Real.rpow_mul hc0.le]
    have hone : (1/2-eta) * (1/(1/2-eta)) = 1 := by
      rw [mul_one_div]
      exact div_self (ne_of_gt hbeta)
    rw [hone, Real.rpow_one]
  have hrhs : (K^(4+4*eta+ (1/2+2*eta+eta*(1/2+3*eta))) * P^(1/2+2*eta+eta*(1/2+3*eta)))^(1/(1/2-eta))
      = K^((4+4*eta+ (1/2+2*eta+eta*(1/2+3*eta)))*(1/(1/2-eta)))
        * P^((1/2+2*eta+eta*(1/2+3*eta))*(1/(1/2-eta))) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hKpos.le _) (Real.rpow_nonneg hPpos.le _)]
    rw [← Real.rpow_mul hKpos.le, ← Real.rpow_mul hPpos.le]
  calc (c:ℝ)
      = ((c:ℝ)^(1/2-eta))^(1/(1/2-eta)) := hcl.symm
    _ ≤ (K^(4+4*eta+ (1/2+2*eta+eta*(1/2+3*eta))) * P^(1/2+2*eta+eta*(1/2+3*eta)))^(1/(1/2-eta)) := hpow
    _ = K^((4+4*eta+ (1/2+2*eta+eta*(1/2+3*eta)))*(1/(1/2-eta)))
          * P^((1/2+2*eta+eta*(1/2+3*eta))*(1/(1/2-eta))) := hrhs
    _ = K^((4+4*eta+(1/2+2*eta+eta*(1/2+3*eta)))/(1/2-eta)) * P^((1/2+2*eta+eta*(1/2+3*eta))/(1/2-eta)) := by
        simp only [div_eq_mul_inv, one_mul]
    _ ≤ K^((4+4*eta+(1/2+2*eta+eta*(1/2+3*eta)))/(1/2-eta)) * P^(1+ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hP1 hexpE
