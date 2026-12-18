import Mathlib
import Conjectures.Erdos.P142

/- Deduction of Ben Green Problem 9 (ii) (`L-ben-green-five-ap-log`) from the
verified theorem `Conjectures.Erdos.P142` in this repository (itself ported from
OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
`OAI.Erdos3.manuscriptQuantitativeDensityTheorem`). -/

private theorem five_ap_from_p142
    (hp142 : ((
      letI := Classical.propDecidable;
      let APFree (B : Finset ℕ) (k : ℕ) : Prop :=
        ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B;
      let r (k N : ℕ) : ℕ :=
        sSup {m : ℕ | ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m};
      ∀ k : ℕ, 1 < k →
        Asymptotics.IsLittleO Filter.atTop (fun N : ℕ => (r k N : ℝ))
          (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
    ))) :
    (by
      classical
      exact
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ,
          S ⊆ Finset.Icc 1 N →
          (∀ x d : ℕ, 0 < d → ¬ ∀ i : ℕ, i < 5 → x+i*d ∈ S) →
          (S.card : ℝ) ≤ K*N*(Real.log N)^(-c)) := by
  classical
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  have h5 := Asymptotics.isLittleO_iff.mp (hp142 5 (by decide)) zero_lt_one
  filter_upwards [Filter.eventually_ge_atTop 2, h5] with N hN hbound S hS hfree
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let M : Set ℕ := {m : ℕ | ∃ B : Finset ℕ,
      (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 5 → a + i * d ∈ B) ∧ B.card = m}
  have hmem : S.card ∈ M := by
    refine ⟨S, fun b hb => Finset.mem_Icc.mp (hS hb), ?_, rfl⟩
    rintro ⟨a, d, hd, hap⟩
    exact hfree a d hd hap
  have hbdd : BddAbove M := by
    refine ⟨N, ?_⟩
    rintro m ⟨B, hB, -, rfl⟩
    have hsub : B ⊆ Finset.Icc 1 N := fun b hb => Finset.mem_Icc.mpr (hB b hb)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hle_real : (S.card : ℝ) ≤ ((sSup M : ℕ) : ℝ) := by
    exact_mod_cast le_csSup hbdd hmem
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlog_pos.le)] at hbound
  calc
    (S.card : ℝ) ≤ ((sSup M : ℕ) : ℝ) := hle_real
    _ ≤ 1 * ((N : ℝ) / Real.log (N : ℝ)) := hbound
    _ = 1 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]

theorem Conjectures.BenGreen.FiveApLog : (by
  classical
  exact
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (∀ x d : ℕ, 0 < d → ¬ ∀ i : ℕ, i < 5 → x+i*d ∈ S) → (S.card : ℝ) ≤ K*N*(Real.log N)^(-c)) :=
  five_ap_from_p142 Conjectures.Erdos.P142
