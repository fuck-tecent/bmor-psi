import Conjectures.Goldbach.BloomMaynard2022SarkozyNoSquareDifferences.Main

/- Reuses the verified square-difference power saving module, adapted from the
   OpenAI math preprint A power saving for square-difference-free sets. -/

open Filter Finset

theorem Conjectures.BenGreen.SquareGapPower : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) → (N : ℝ)^(1-c) ≤ A.card → ∃ x ∈ A, ∃ y ∈ A, ∃ n : ℕ, n ≠ 0 ∧ x-y=(n : ℤ)^2) := by
  classical
  obtain ⟨c₀, C, hc₀, hcount⟩ := OAI.SquareDifference.power_saving
  let c : ℝ := min (c₀ / 2) (1 / 2)
  have hcpos : 0 < c := lt_min (half_pos hc₀) (by norm_num)
  have hclt : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨c, hcpos, hclt, ?_⟩
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hc_lt : c < c₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc₀)
  have hδ : 0 < c₀ - c := sub_pos.mpr hc_lt
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (c₀ - c)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hevpow : ∀ᶠ N : ℕ in atTop, C' + 1 ≤ (N : ℝ) ^ (c₀ - c) :=
    ht.eventually (eventually_ge_atTop (C' + 1))
  filter_upwards [hevpow, eventually_ge_atTop (1 : ℕ)] with N hpow hN1
  intro A hA hlarge
  by_contra hno
  have hfree : OAI.SquareDifference.IsSquareDifferenceFree A := by
    intro a ha b hb m hm
    have hm0 : m ≠ 0 := by omega
    exact fun h => hno ⟨a, ha, b, hb, m, hm0, h⟩
  have hbound := hcount N hN1 A hA hfree
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ (1 - c₀) := Real.rpow_nonneg hNpos.le _
  have hpow_pos : 0 < (N : ℝ) ^ (1 - c₀) := Real.rpow_pos_of_pos hNpos _
  have hC_le : C ≤ C' := le_max_left C 1
  have hstep1 : (A.card : ℝ) ≤ C' * (N : ℝ) ^ (1 - c₀) :=
    hbound.trans (mul_le_mul_of_nonneg_right hC_le hpow_nonneg)
  have hltC : C' < (N : ℝ) ^ (c₀ - c) := by linarith
  have hstep2 : C' * (N : ℝ) ^ (1 - c₀) < (N : ℝ) ^ (1 - c) := by
    have hmul := mul_lt_mul_of_pos_right hltC hpow_pos
    calc
      C' * (N : ℝ) ^ (1 - c₀)
          < (N : ℝ) ^ (c₀ - c) * (N : ℝ) ^ (1 - c₀) := hmul
      _ = (N : ℝ) ^ ((c₀ - c) + (1 - c₀)) := by rw [Real.rpow_add hNpos]
      _ = (N : ℝ) ^ (1 - c) := by ring_nf
  have hcontra : (A.card : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (hstep1.trans_lt hstep2) hlarge
  exact (lt_irrefl _ hcontra).elim
