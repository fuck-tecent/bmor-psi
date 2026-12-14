import Mathlib

namespace MsDyadAux

theorem hasSum_budget :
    HasSum (fun l : ℕ => (((2 * (l + 2) : ℕ) : ℝ)) * ((2 : ℝ) ^ (- (l : ℤ)))) 12 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * ((1 : ℝ) / 2) ^ n) (((1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
  have h2 : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := hasSum_geometric_two
  have h3 := (h1.mul_left 2).add (h2.mul_left 4)
  have e : (2 : ℝ) * (((1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) ^ 2) + 4 * 2 = 12 := by norm_num
  rw [e] at h3
  refine h3.congr_fun ?_
  intro l
  have : ((2 : ℝ) ^ (- (l : ℤ))) = ((1 : ℝ) / 2) ^ l := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [this]
  push_cast
  ring

theorem stopping (n : ℕ) (N_f : Fin n → ℝ) (B : ℝ) (hB : 1 < B) :
    ∀ (I : Finset (Fin n)), (∀ i ∈ I, 1 ≤ N_f i ∧ N_f i ≤ B) → B < I.prod N_f →
      ∃ D : Finset (Fin n), D ⊆ I ∧ B < D.prod N_f ∧ D.prod N_f ≤ B ^ 2 := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ h
    rw [Finset.prod_empty] at h
    linarith
  | insert a s ha ih =>
    intro hI hprod
    have hs : ∀ i ∈ s, 1 ≤ N_f i ∧ N_f i ≤ B := fun i hi => hI i (Finset.mem_insert_of_mem hi)
    by_cases hc : B < s.prod N_f
    · obtain ⟨D, hD, h1, h2⟩ := ih hs hc
      exact ⟨D, hD.trans (Finset.subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, le_refl _, hprod, ?_⟩
      rw [Finset.prod_insert ha]
      have hc' : s.prod N_f ≤ B := not_lt.mp hc
      have ha' := hI a (Finset.mem_insert_self a s)
      have hpos : 0 ≤ s.prod N_f := Finset.prod_nonneg (fun i hi => by linarith [(hs i hi).1])
      have : N_f a * s.prod N_f ≤ B * B :=
        mul_le_mul ha'.2 hc' hpos (by linarith)
      nlinarith [this]

theorem expbound (w : ℝ) (P : ℕ) (hw : Real.exp 2 ≤ w) (hP : 2 ≤ P) (hPw : (P : ℝ) ≤ w) :
    0 < (P : ℝ) - (P : ℝ) ^ (1 / Real.log w) ∧
    1 + 2 * ((P : ℝ) ^ (1 / Real.log w) - 1) / ((P : ℝ) - (P : ℝ) ^ (1 / Real.log w)) ≤
      Real.exp (24 * Real.log (P : ℝ) / ((P : ℝ) * Real.log w)) := by
  have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < (P : ℝ) := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (Real.exp_pos 2) hw
  have hlw : 2 ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos 2) hw
    rwa [Real.log_exp] at this
  have hlw0 : 0 < Real.log w := by linarith
  have hlP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by linarith)
  have hlPw : Real.log (P : ℝ) ≤ Real.log w := Real.log_le_log hP0 hPw
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log (P : ℝ) / Real.log w := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg hlP0 hlw0.le
  have hu1 : u ≤ 1 := by rw [hu]; exact (div_le_one hlw0).mpr hlPw
  have hpow : (P : ℝ) ^ (1 / Real.log w) = Real.exp u := by
    rw [Real.rpow_def_of_pos hP0, hu]
    congr 1
    ring
  have hexp : Real.exp u - 1 ≤ 2 * u := by
    have h := Real.abs_exp_sub_one_le (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
    rw [abs_of_nonneg hu0] at h
    exact (le_abs_self _).trans h
  have hexp0 : 0 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  -- P^s ≤ sqrt P ≤ 3P/4
  have hs2 : 1 / Real.log w ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlw
  have hle : (P : ℝ) ^ (1 / Real.log w) ≤ (P : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hs2
  have hsq : (P : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (P : ℝ) := (Real.sqrt_eq_rpow (P : ℝ)).symm
  have ht0 : 0 ≤ Real.sqrt (P : ℝ) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (P : ℝ) * Real.sqrt (P : ℝ) = (P : ℝ) := Real.mul_self_sqrt hP0.le
  have ht43 : 4 / 3 ≤ Real.sqrt (P : ℝ) := by
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith
  have hsqrt : Real.sqrt (P : ℝ) ≤ 3 / 4 * (P : ℝ) := by nlinarith
  have hden : (P : ℝ) / 4 ≤ (P : ℝ) - Real.exp u := by
    rw [← hpow]
    linarith
  have hden0 : 0 < (P : ℝ) - Real.exp u := by linarith
  rw [hpow]
  refine ⟨hden0, ?_⟩
  have hfrac : 2 * (Real.exp u - 1) / ((P : ℝ) - Real.exp u) ≤ 24 * u / (P : ℝ) := by
    rw [div_le_div_iff₀ hden0 hP0]
    have h1 : 2 * (Real.exp u - 1) * (P : ℝ) ≤ 4 * u * (P : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0.le
    have h2 : 24 * u * ((P : ℝ) / 4) ≤ 24 * u * ((P : ℝ) - Real.exp u) :=
      mul_le_mul_of_nonneg_left hden (by linarith)
    nlinarith
  have harg : 24 * Real.log (P : ℝ) / ((P : ℝ) * Real.log w) = 24 * u / (P : ℝ) := by
    rw [hu]
    field_simp
  rw [harg]
  have := Real.add_one_le_exp (24 * u / (P : ℝ))
  linarith

end MsDyadAux

theorem Conjectures.Goldbach.Ms04MultiscaleDyadicBudgetAndStoppingWitness : (letI := Classical.propDecidable;
(Summable (fun l : ℕ => (((2 * (l + 2) : ℕ) : ℝ)) * ((2 : ℝ) ^ (- (l : ℤ)))) ∧
 (∑' l : ℕ, (((2 * (l + 2) : ℕ) : ℝ)) * ((2 : ℝ) ^ (- (l : ℤ)))) = 12) ∧
(∀ (n : ℕ) (I : Finset (Fin n)) (N_f : Fin n → ℝ) (B : ℝ),
  1 < B →
  (∀ i ∈ I, 1 ≤ N_f i ∧ N_f i ≤ B) →
  B < I.prod N_f →
  ∃ D : Finset (Fin n), D ⊆ I ∧ B < D.prod N_f ∧ D.prod N_f ≤ B ^ 2) ∧
(∀ (w : ℝ) (P : ℕ),
  Real.exp 2 ≤ w → 2 ≤ P → (P : ℝ) ≤ w →
  let s : ℝ := 1 / Real.log w
  0 < (P : ℝ) - (P : ℝ) ^ s ∧
  1 + 2 * ((P : ℝ) ^ s - 1) / ((P : ℝ) - (P : ℝ) ^ s) ≤
    Real.exp (24 * Real.log (P : ℝ) / ((P : ℝ) * Real.log w)))) := by
  exact ⟨⟨MsDyadAux.hasSum_budget.summable, MsDyadAux.hasSum_budget.tsum_eq⟩,
    fun n I N_f B hB hI hprod => MsDyadAux.stopping n N_f B hB I hI hprod,
    fun w P hw hP hPw => MsDyadAux.expbound w P hw hP hPw⟩
