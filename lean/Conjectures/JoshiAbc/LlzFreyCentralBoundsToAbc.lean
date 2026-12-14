import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.JoshiAbc.LlzFreyCentralBoundsToAbc : (let twist : ℕ → ℕ → ℤ → WeierstrassCurve ℚ := fun a b d =>
    ⟨0, (d : ℚ)*((b : ℚ)-(a : ℚ)), 0, -(d : ℚ)^2*(a : ℚ)*(b : ℚ), 0⟩
  let continues : ℕ → ℕ → ℤ → (ℂ → ℂ) → Prop := fun a b d F =>
    Differentiable ℂ F ∧ ∀ s : ℂ, 2 < s.re → F s = (twist a b d).LSeries s
  let rad : ℕ → ℕ → ℕ → ℝ := fun a b c => ∏ p ∈ (a*b*c).primeFactors, (p : ℝ)
  (∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      ∃ (d : ℤ) (F : ℂ → ℂ), d ≠ 0 ∧ Squarefree d.natAbs ∧ continues a b d F ∧
        (d.natAbs : ℝ) ≤ K*(rad a b c)^η ∧ (rad a b c)^(-η)/K ≤ (F 1).re) →
  (∀ η : ℝ, 0 < η → η < 1/6 → ∃ K : ℝ, 1 ≤ K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      ∀ (d : ℤ) (F : ℂ → ℂ), d ≠ 0 → Squarefree d.natAbs → continues a b d F →
        (F 1).re ≤ K*(rad a b c)^(1/2+η)*(d.natAbs : ℝ)^(1/2+3*η)*(c : ℝ)^(-1/2+η)) →
  (∀ (θ : ℝ), 0 ≤ θ →
  (∀ η : ℝ, 0 < η → η < 1/6 →
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
        let R : ℝ := (∏ p ∈ (a*b*c).primeFactors, (p : ℝ))
        ∃ D : ℝ, 1 ≤ D ∧ D ≤ K * R ^ (2*θ+η) ∧
          (c : ℝ) ^ (1/2-η) ≤ K * R ^ (1/2+2*η) * D ^ (1/2+3*η)) →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (∏ p ∈ (a*b*c).primeFactors, (p : ℝ)) ^ (1+2*θ+ε)) →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      (c : ℝ) ≤ C*(rad a b c)^(1+ε)) := by
  intro twist continues rad H1 H2 H3 ε hε
  have hkey : ∀ η : ℝ, 0 < η → η < 1/6 →
      ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
          let R : ℝ := (∏ p ∈ (a*b*c).primeFactors, (p : ℝ))
          ∃ D : ℝ, 1 ≤ D ∧ D ≤ K * R ^ (2*(0:ℝ)+η) ∧
            (c : ℝ) ^ (1/2-η) ≤ K * R ^ (1/2+2*η) * D ^ (1/2+3*η) := by
    intro η hη hη6
    obtain ⟨K1, hK1, hH1⟩ := H1 η hη
    obtain ⟨K2, hK2, hH2⟩ := H2 η hη hη6
    have hK1pos : (0:ℝ) < K1 := by linarith
    have hK2pos : (0:ℝ) < K2 := by linarith
    refine ⟨K1 * K2, by positivity, ?_⟩
    intro a b c ha hb hc hcop
    obtain ⟨d, F, hd0, hdsq, hcont, hDle, hLle⟩ := hH1 a b c ha hb hc hcop
    have hprodpos : 0 < ∏ p ∈ (a*b*c).primeFactors, (p : ℝ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    let P : ℝ := ∏ p ∈ (a*b*c).primeFactors, (p : ℝ)
    have hPpos : 0 < P := hprodpos
    have hDle' : (d.natAbs : ℝ) ≤ K1 * P ^ η := hDle
    have hLle' : (P^η)⁻¹/K1 ≤ (F 1).re := by
      have h : P^(-η) = (P^η)⁻¹ := Real.rpow_neg hPpos.le η
      rw [← h]
      exact hLle
    have hD1 : (1:ℝ) ≤ (d.natAbs:ℝ) := by
      have : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
      exact_mod_cast this
    have hD0 : (0:ℝ) ≤ (d.natAbs:ℝ) := le_trans zero_le_one hD1
    have hc0 : (0:ℝ) < (c:ℝ) := by
      have hcpos : 0 < c := by omega
      exact_mod_cast hcpos
    have hup : (F 1).re ≤ K2 * P ^ (1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η) :=
      hH2 a b c ha hb hc hcop d F hd0 hdsq hcont
    have hchain : (P^η)⁻¹/K1 ≤ K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η) :=
      hLle'.trans hup
    refine ⟨(d.natAbs:ℝ), hD1, ?_, ?_⟩
    · have hzero : 2*(0:ℝ)+η = η := by ring
      rw [hzero]
      have hKle : K1 ≤ K1 * K2 := by nlinarith
      have hPeta : 0 ≤ P^η := Real.rpow_nonneg hPpos.le η
      nlinarith [hDle', hKle, hPeta]
    · -- main exponent step
      have hcc : (c:ℝ)^(-1/2+η) * (c:ℝ)^(1/2-η) = 1 := by
        rw [← Real.rpow_add hc0]
        have hsum : (-1/2+η) + (1/2-η) = 0 := by ring
        rw [hsum, Real.rpow_zero]
      have hPeta_pos : 0 < P^η := Real.rpow_pos_of_pos hPpos η
      -- multiply by c^(1/2-η) and K1
      have hc1 : (P^η)⁻¹/K1 ≤ K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η) := hchain
      have hstep1 : (P^η)⁻¹ * (c:ℝ)^(1/2-η)
          ≤ K1 * (K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η)) * (c:ℝ)^(1/2-η) := by
        have h2 := (div_le_iff₀ hK1pos).mp hc1
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hc0.le (1/2-η))
        calc (P^η)⁻¹ * (c:ℝ)^(1/2-η)
            ≤ (K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η)) * K1 * (c:ℝ)^(1/2-η) := h3
          _ = K1 * (K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η)) * (c:ℝ)^(1/2-η) := by ring
      have hstep2 : K1 * (K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η)) * (c:ℝ)^(1/2-η)
          = K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) := by
        calc K1 * (K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) * (c:ℝ)^(-1/2+η)) * (c:ℝ)^(1/2-η)
            = (K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η))
              * ((c:ℝ)^(-1/2+η) * (c:ℝ)^(1/2-η)) := by ring
          _ = K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) := by rw [hcc, mul_one]
      have hstep3 : (P^η)⁻¹ * (c:ℝ)^(1/2-η) ≤ K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η) := by
        rw [← hstep2]
        exact hstep1
      have hstep4 : (c:ℝ)^(1/2-η) ≤ (K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η)) * P^η := by
        have := mul_le_mul_of_nonneg_right hstep3 hPeta_pos.le
        calc (c:ℝ)^(1/2-η)
            = (P^η)⁻¹ * P^η * (c:ℝ)^(1/2-η) := by
              rw [inv_mul_cancel₀ (ne_of_gt hPeta_pos), one_mul]
          _ = ((P^η)⁻¹ * (c:ℝ)^(1/2-η)) * P^η := by ring
          _ ≤ (K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η)) * P^η := this
      have hpc : P^(1/2+η) * P^η = P^(1/2+2*η) := by
        rw [← Real.rpow_add hPpos]
        congr 1
        ring
      have hcombine : (K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η)) * P^η
          = K1 * K2 * P^(1/2+2*η) * (d.natAbs:ℝ)^(1/2+3*η) := by
        calc (K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η)) * P^η
            = (K1 * K2 * (d.natAbs:ℝ)^(1/2+3*η)) * (P^(1/2+η) * P^η) := by ring
          _ = (K1 * K2 * (d.natAbs:ℝ)^(1/2+3*η)) * P^(1/2+2*η) := by rw [hpc]
          _ = K1 * K2 * P^(1/2+2*η) * (d.natAbs:ℝ)^(1/2+3*η) := by ring
      calc (c:ℝ)^(1/2-η) ≤ (K1 * K2 * P^(1/2+η) * (d.natAbs:ℝ)^(1/2+3*η)) * P^η := hstep4
        _ = K1 * K2 * P^(1/2+2*η) * (d.natAbs:ℝ)^(1/2+3*η) := hcombine
  obtain ⟨C, hCpos, hC⟩ := H3 0 (le_refl 0) hkey ε hε
  refine ⟨C, hCpos, ?_⟩
  intro a b c ha hb hc hcop
  have h := hC a b c ha hb hc hcop
  have h2 : (1:ℝ) + 2*0 + ε = 1 + ε := by ring
  rw [h2] at h
  have hrad : rad a b c = ∏ p ∈ (a*b*c).primeFactors, (p : ℝ) := rfl
  rwa [hrad]
