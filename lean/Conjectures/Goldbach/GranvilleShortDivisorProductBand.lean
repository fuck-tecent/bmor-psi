import Mathlib

theorem Conjectures.Goldbach.GranvilleShortDivisorProductBand : (by
  classical
  exact ∀ (m ℓ : ℕ) (M : ℝ), 0 < m → 0 < ℓ → 0 < M →
    M ≤ (m : ℝ) → (m : ℝ) ≤ 3 * M / 2 →
    let Δ := fun u : ℕ => sSup {k : ℕ | ∃ t : ℝ,
      k = (u.divisors.filter (fun g : ℕ => Real.exp t < (g : ℝ) ∧
        (g : ℝ) ≤ Real.exp (t + 1))).card}
    (((m * ℓ).divisors.filter (fun z : ℕ => M ≤ (z : ℝ) ∧ (z : ℝ) ≤ 3 * M / 2)).card)
      ≤ Δ m * ℓ.divisors.card) := by
  classical
  intro m ℓ M hm hl hM _ _ Δ
  let t (d : ℕ) := Real.log ((3*M/4)/(d:ℝ))
  let W (d : ℕ) := m.divisors.filter (fun g : ℕ =>
    Real.exp (t d) < (g:ℝ) ∧ (g:ℝ) ≤ Real.exp (t d+1))
  let S (d : ℕ) := (W d).image (fun g => g*d)
  apply le_trans (b := (ℓ.divisors.biUnion S).card)
  · apply Finset.card_le_card
    intro z hz
    obtain ⟨a,lo,hi⟩ := Finset.mem_filter.mp hz
    obtain ⟨g,d,hg,hd,e⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp a).1
    refine Finset.mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨hd,hl.ne'⟩,
      Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg,hm.ne'⟩,?_⟩,e.symm⟩⟩
    have pd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hl
    rw [e,Nat.cast_mul] at lo hi
    unfold t
    rw [Real.exp_add,Real.exp_log (by positivity),div_mul_eq_mul_div]
    constructor
    · exact (div_lt_iff₀ pd).mpr (by linarith)
    apply (le_div_iff₀ pd).mpr
    have h := Real.add_one_le_exp 1
    nlinarith
  apply le_trans Finset.card_biUnion_le
  rw [mul_comm (Δ m),← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro d _
  apply le_trans Finset.card_image_le
  unfold Δ
  apply le_csSup
  · refine ⟨m.divisors.card,?_⟩
    rintro k ⟨u,rfl⟩
    exact Finset.card_filter_le _ _
  exact ⟨t d,rfl⟩
