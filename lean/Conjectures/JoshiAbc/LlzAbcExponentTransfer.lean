import Mathlib

theorem Conjectures.JoshiAbc.LlzAbcExponentTransfer : (∀ (θ : ℝ), 0 ≤ θ →
  (∀ η : ℝ, 0 < η → η < 1/6 →
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
        let R : ℝ := (∏ p ∈ (a*b*c).primeFactors, (p : ℝ))
        ∃ D : ℝ, 1 ≤ D ∧ D ≤ K * R ^ (2*θ+η) ∧
          (c : ℝ) ^ (1/2-η) ≤ K * R ^ (1/2+2*η) * D ^ (1/2+3*η)) →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (∏ p ∈ (a*b*c).primeFactors, (p : ℝ)) ^ (1+2*θ+ε)) := by
  intro θ hθ H ε hε
  have hDpos : 0 < 13 + 16*θ + 2*ε + 12*ε*(13+16*θ+2*ε) := by positivity
  set eta : ℝ := ε/(13 + 16*θ + 2*ε + 12*ε*(13+16*θ+2*ε)) with heta
  have hη_pos : 0 < eta := by
    rw [heta]
    positivity
  have hη_le12 : eta ≤ 1/12 := by
    rw [heta, div_le_iff₀ hDpos]
    nlinarith [hε, hθ, mul_pos hε (by positivity : (0:ℝ) < 13+16*θ+2*ε)]
  have hη_lt : eta < 1/6 := lt_of_le_of_lt hη_le12 (by norm_num)
  have hη_le_eps : eta * (13+16*θ+2*ε) ≤ ε := by
    have hle : (13+16*θ+2*ε) ≤ 13 + 16*θ + 2*ε + 12*ε*(13+16*θ+2*ε) := by
      nlinarith [hε, hθ, mul_pos hε (by positivity : (0:ℝ) < 13+16*θ+2*ε)]
    have hdiff : 0 ≤ (13 + 16*θ + 2*ε + 12*ε*(13+16*θ+2*ε)) - (13+16*θ+2*ε) := by
      nlinarith [hε, hθ, mul_pos hε (by positivity : (0:ℝ) < 13+16*θ+2*ε)]
    have hmul : eta * (13+16*θ+2*ε) ≤ eta * (13 + 16*θ + 2*ε + 12*ε*(13+16*θ+2*ε)) := by
      have hh := mul_nonneg hη_pos.le hdiff
      nlinarith [hh]
    have heq : eta * (13 + 16*θ + 2*ε + 12*ε*(13+16*θ+2*ε)) = ε := by
      rw [heta]
      field_simp
    linarith
  obtain ⟨K, hKpos, hK⟩ := H eta hη_pos hη_lt
  have hbeta : 0 < 1/2 - eta := by linarith
  refine ⟨K ^ ((1 + (1/2+3*eta))/(1/2 - eta)), Real.rpow_pos_of_pos hKpos _, ?_⟩
  intro a b c ha hb hc hcop
  obtain ⟨D, hD1, hDK, hDc⟩ := hK a b c ha hb hc hcop
  set R : ℝ := ∏ p ∈ (a*b*c).primeFactors, (p : ℝ) with hR
  have hRpos : 0 < R := by
    rw [hR]
    apply Finset.prod_pos
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast hpp.pos
  have hR0 : 0 ≤ R := hRpos.le
  have hR1 : 1 ≤ R := by
    rw [hR, ← Nat.cast_prod]
    have hnat : 0 < ∏ p ∈ (a*b*c).primeFactors, p := by
      apply Finset.prod_pos
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast hnat
  have hc0 : (0:ℝ) ≤ (c:ℝ) := by positivity
  have hexp : (1/2 + 2*eta + (2*θ + eta)*(1/2+3*eta)) / (1/2 - eta) ≤ 1 + 2*θ + ε := by
    rw [div_le_iff₀ hbeta]
    nlinarith [hη_le_eps, hη_le12, hη_pos, hθ, hε]
  have hDpow : D ^ (1/2+3*eta) ≤ (K * R ^ (2*θ+eta)) ^ (1/2+3*eta) :=
    Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ D) hDK (by linarith [hη_pos])
  have hstep : (c:ℝ) ^ (1/2 - eta)
      ≤ K ^ (1 + (1/2+3*eta)) * R ^ (1/2 + 2*eta + (2*θ+eta)*(1/2+3*eta)) := by
    have hmid := mul_le_mul_of_nonneg_left hDpow
      (by positivity : (0:ℝ) ≤ K * R ^ (1/2+2*eta))
    refine hDc.trans (hmid.trans_eq ?_)
    rw [Real.mul_rpow hKpos.le (Real.rpow_nonneg hR0 _)]
    rw [← Real.rpow_mul hR0]
    have hKpart : K * K ^ (1/2+3*eta) = K ^ (1 + (1/2+3*eta)) := by
      nth_rewrite 1 [← Real.rpow_one K]
      rw [← Real.rpow_add hKpos]
    have hRpart : R ^ (1/2+2*eta) * R ^ ((2*θ+eta)*(1/2+3*eta))
        = R ^ (1/2 + 2*eta + (2*θ+eta)*(1/2+3*eta)) := by
      rw [← Real.rpow_add hRpos]
    calc K * R ^ (1/2+2*eta) * (K ^ (1/2+3*eta) * R ^ ((2*θ+eta)*(1/2+3*eta)))
        = (K * K ^ (1/2+3*eta)) * (R ^ (1/2+2*eta) * R ^ ((2*θ+eta)*(1/2+3*eta))) := by
          ring
      _ = K ^ (1 + (1/2+3*eta)) * R ^ (1/2 + 2*eta + (2*θ+eta)*(1/2+3*eta)) := by
          rw [hKpart, hRpart]
  have hpow := Real.rpow_le_rpow
    (by positivity : (0:ℝ) ≤ (c:ℝ) ^ (1/2 - eta)) hstep
    (by positivity : (0:ℝ) ≤ 1/(1/2 - eta))
  have hcl : ((c:ℝ) ^ (1/2 - eta)) ^ (1/(1/2 - eta)) = (c:ℝ) := by
    rw [← Real.rpow_mul hc0]
    have hone : (1/2 - eta) * (1/(1/2 - eta)) = 1 := by
      rw [mul_one_div]
      exact div_self (ne_of_gt hbeta)
    rw [hone, Real.rpow_one]
  have hrhs : (K ^ (1 + (1/2+3*eta)) * R ^ (1/2 + 2*eta + (2*θ+eta)*(1/2+3*eta)))
        ^ (1/(1/2 - eta))
      = K ^ ((1 + (1/2+3*eta))/(1/2 - eta))
        * R ^ ((1/2 + 2*eta + (2*θ+eta)*(1/2+3*eta))/(1/2 - eta)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hKpos.le _) (Real.rpow_nonneg hR0 _)]
    rw [← Real.rpow_mul hKpos.le, ← Real.rpow_mul hR0]
    simp only [div_eq_mul_inv, one_mul]
  calc (c:ℝ)
      = ((c:ℝ) ^ (1/2 - eta)) ^ (1/(1/2 - eta)) := hcl.symm
    _ ≤ (K ^ (1 + (1/2+3*eta)) * R ^ (1/2 + 2*eta + (2*θ+eta)*(1/2+3*eta)))
        ^ (1/(1/2 - eta)) := hpow
    _ = K ^ ((1 + (1/2+3*eta))/(1/2 - eta))
          * R ^ ((1/2 + 2*eta + (2*θ+eta)*(1/2+3*eta))/(1/2 - eta)) := hrhs
    _ ≤ K ^ ((1 + (1/2+3*eta))/(1/2 - eta)) * R ^ (1+2*θ+ε) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hKpos.le _)
        exact Real.rpow_le_rpow_of_exponent_le hR1 hexp
