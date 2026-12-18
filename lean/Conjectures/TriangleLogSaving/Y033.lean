import Mathlib
import Conjectures.TriangleLogSaving.Y032

theorem Conjectures.TriangleLogSaving.Y033 : (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (T : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ N →
      Real.rpow (N : ℝ) (1 / 3 : ℝ) ≤ T → T ≤ Real.rpow (N : ℝ) (2 / 3 : ℝ) →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ 4 * T ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (N : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      |2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n =>
            T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T ∧
            (γ p.1 + γ p.2) / 4 ≤ min (γ p.1) (γ p.2)),
        let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.1 : ℂ)
        let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.2 : ℂ)
        (Real.exp (-(γ p.1 + γ p.2) / U) : ℂ) * G ρ ρ' *
          Complex.exp (Complex.I * ((γ p.1 + γ p.2 : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))).re|
        ≤ C * (Real.log (N : ℝ)) ^ 2) := by
  intro _
  refine ⟨24 * 10^50 * 20^2, by positivity, ?_⟩
  intro N T n γ hN ht₁ ht₂ hg hd
  have ht : 1 ≤ T := (Real.one_le_rpow
    (show 1 ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega))
    (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans ht₁
  have hg' (i : Fin n) : 0 < γ i ∧ γ i ≤ 4 * T := ⟨(hg i).1, (hg i).2.1⟩
  let Mb : ℝ := 10^50 * (20 * Real.log N)^2
  let c0 : Fin n → Fin n → Prop :=
    fun i j => T ≤ (γ i + γ j) / 2 ∧ (γ i + γ j) / 2 < 2 * T
  let Sfull : ℂ := ∑ i : Fin n, ∑ j : Fin n,
    if c0 i j then WaveY.Beta.f N (γ i) (γ j) else 0
  let Sslant : ℂ := ∑ i : Fin n, ∑ j : Fin n,
    if c0 i j ∧ min (γ i) (γ j) < (γ i + γ j) / 4 then
      WaveY.Beta.f N (γ i) (γ j) else 0
  let Scentral : ℂ := ∑ i : Fin n, ∑ j : Fin n,
    if c0 i j ∧ (γ i + γ j) / 4 ≤ min (γ i) (γ j) then
      WaveY.Beta.f N (γ i) (γ j) else 0
  let U := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
    T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T ∧
    (γ p.1 + γ p.2) / 4 ≤ min (γ p.1) (γ p.2))
  have htailFull : ∀ c : ℝ, 2 * T ≤ c → c ≤ 4 * T →
      ‖∑ i : Fin n, ∑ j : Fin n,
        if c ≤ γ i + γ j then WaveY.Beta.f N (γ i) (γ j) else 0‖ ≤ 2 * Mb := by
    intro c hc hc'
    exact (WaveY.Beta.tails WaveY.Beta.upper
      (WaveY.Beta.slant (WaveY.Beta.mask_ratio WaveY.Beta.edge))
      hN ht ht₂ hg' hd Finset.univ hc hc').1
  have hfull : ‖Sfull‖ ≤ 4 * Mb := by
    have h := WaveY.Beta.full_band (γ := γ) (T := T) (N := N)
      (A := Finset.univ) (P := fun _ _ : Fin n => True) (M := 2 * Mb)
      (fun c hc hc' => by simpa using htailFull c hc hc') ht
    have h' : ‖Sfull‖ ≤ 2 * (2 * Mb) := by
      simpa only [Sfull, c0, and_true] using h
    linarith
  have htailSlant : ∀ c : ℝ, 2 * T ≤ c → c ≤ 4 * T →
      ‖∑ i : Fin n, ∑ j : Fin n,
        if c ≤ γ i + γ j ∧ min (γ i) (γ j) < (γ i + γ j) / 4 then
          WaveY.Beta.f N (γ i) (γ j) else 0‖ ≤ 4 * Mb := by
    intro c hc hc'
    exact WaveY.Beta.far_tail WaveY.Beta.upper
      (WaveY.Beta.slant (WaveY.Beta.mask_ratio WaveY.Beta.edge))
      hN ht ht₂ hg' hd Finset.univ hc hc'
  have hslant : ‖Sslant‖ ≤ 8 * Mb := by
    have h := WaveY.Beta.full_band (γ := γ) (T := T) (N := N)
      (A := Finset.univ)
      (P := fun i j : Fin n => min (γ i) (γ j) < (γ i + γ j) / 4) (M := 4 * Mb)
      (fun c hc hc' => htailSlant c hc hc') ht
    have h' : ‖Sslant‖ ≤ 2 * (4 * Mb) := by
      simpa only [Sslant, c0, and_assoc] using h
    linarith
  have hUeq : (∑ p ∈ U, WaveY.Beta.f N (γ p.1) (γ p.2)) = Scentral := by
    simp only [U, Finset.sum_filter]
    rw [Finset.sum_product]
    simp [Scentral, c0, and_assoc]
  have hsplit : Scentral = Sfull - Sslant := by
    dsimp [Scentral, Sfull, Sslant]
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : c0 i j
    · by_cases h2 : min (γ i) (γ j) < (γ i + γ j) / 4
      · have hle : ¬ (γ i + γ j) / 4 ≤ min (γ i) (γ j) := by linarith
        simp [h1, h2, hle]
      · have hle : (γ i + γ j) / 4 ≤ min (γ i) (γ j) := le_of_not_gt h2
        simp [h1, h2, hle]
    · simp [h1]
  have hcentral : ‖∑ p ∈ U, WaveY.Beta.f N (γ p.1) (γ p.2)‖ ≤ 12 * Mb := by
    rw [hUeq, hsplit]
    calc
      ‖Sfull - Sslant‖ ≤ ‖Sfull‖ + ‖Sslant‖ := norm_sub_le _ _
      _ ≤ 4 * Mb + 8 * Mb := add_le_add hfull hslant
      _ = 12 * Mb := by ring
  change |2 * (∑ p ∈ U, WaveY.Beta.f N (γ p.1) (γ p.2)).re| ≤
    (24 * 10^50 * 20^2) * (Real.log N)^2
  calc
    |2 * (∑ p ∈ U, WaveY.Beta.f N (γ p.1) (γ p.2)).re|
        = 2 * |(∑ p ∈ U, WaveY.Beta.f N (γ p.1) (γ p.2)).re| := by
            rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 2 * ‖∑ p ∈ U, WaveY.Beta.f N (γ p.1) (γ p.2)‖ := by
            gcongr
            exact Complex.abs_re_le_norm _
    _ ≤ 2 * (12 * Mb) := by gcongr
    _ = (24 * 10^50 * 20^2) * (Real.log N)^2 := by
            dsimp [Mb]
            ring
