import Mathlib

theorem Conjectures.Goldbach.SynthMertensChebyshevGoldbachMajorArcDensityFloor :
    (letI := Classical.propDecidable;
∀ (P : Finset ℕ) (C₂ c₁ c₂ lam x S_diff sing R E_err : ℝ), (∀ p ∈ P, 2 ≤ p) → 0 < C₂ → 0 < c₁ → c₁ ≤ c₂ → c₂ / c₁ < lam → 0 < x → (c₁ * lam - c₂) * x ≤ S_diff → 2 * C₂ * Finset.prod P (fun p => 1 - 1 / (p : ℝ)) ≤ sing → sing * S_diff - E_err ≤ R → let floor := 2 * C₂ * (c₁ * lam - c₂) * x * Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)); floor - E_err ≤ R ∧ (E_err ≤ (1 / 2) * floor → (1 / 2) * floor ≤ R ∧ 0 < R)) := by
  intro P C₂ c₁ c₂ lam x S_diff sing R E_err hP hC₂ hc₁ hc12 hlam hx hS hsing hR
  dsimp only
  have hterm : ∀ p ∈ P, Real.exp (-(1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    set t : ℝ := 1 / (p : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht12 : t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hu0 : 0 ≤ t + t ^ 2 := by positivity
    have hexp_ge : 1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2 ≤ Real.exp (t + t ^ 2) := by
      have hsum := Real.sum_le_exp_of_nonneg hu0 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have h1mt : 0 < 1 - t := by linarith
    have hpoly : 1 ≤ (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) * (1 - t) := by
      have hfac : (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) * (1 - t) - 1 =
          t ^ 2 / 2 * (1 - t - t ^ 2 - t ^ 3) := by ring
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
      have ht3 : t ^ 3 ≤ 1 / 8 := by nlinarith
      have hinner : 0 ≤ 1 - t - t ^ 2 - t ^ 3 := by linarith
      have hprod : 0 ≤ t ^ 2 / 2 * (1 - t - t ^ 2 - t ^ 3) := by positivity
      linarith
    have hmul : 1 ≤ Real.exp (t + t ^ 2) * (1 - t) :=
      hpoly.trans (mul_le_mul_of_nonneg_right hexp_ge h1mt.le)
    have hgoal : Real.exp (-(t + t ^ 2)) ≤ 1 - t := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have ht_sq : 1 / (p : ℝ) ^ 2 = t ^ 2 := by
      simp [t]
    rw [ht_sq]
    exact hgoal
  have hprod_le : Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤
      Finset.prod P (fun p => 1 - 1 / (p : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    clear hsing hP
    induction P using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha' := hterm a (Finset.mem_insert_self a s)
      have hs' := ih (fun p hp => hterm p (Finset.mem_insert_of_mem hp))
      have ha_pos : 0 ≤ Real.exp (-(1 / (a : ℝ) + 1 / (a : ℝ) ^ 2)) := (Real.exp_pos _).le
      have hs_pos : 0 ≤ Finset.prod s (fun p => Real.exp (-(1 / (p : ℝ) + 1 / (p : ℝ) ^ 2))) :=
        Finset.prod_nonneg (fun p _ => (Real.exp_pos _).le)
      exact mul_le_mul ha' hs' hs_pos (ha_pos.trans ha')
  have hcl : 0 < c₁ * lam - c₂ := by
    have : c₂ < c₁ * lam := by
      rwa [div_lt_iff₀ hc₁, mul_comm] at hlam
    linarith
  have hS_pos : 0 < (c₁ * lam - c₂) * x := mul_pos hcl hx
  have hsing_lb : 2 * C₂ * Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤ sing := by
    have h1 : 2 * C₂ * Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤
        2 * C₂ * Finset.prod P (fun p => 1 - 1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    exact h1.trans hsing
  have hsing_nonneg : 0 ≤ sing :=
    (by positivity : (0 : ℝ) ≤ 2 * C₂ * Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2))).trans hsing_lb
  have hfloor_pos : 0 < 2 * C₂ * (c₁ * lam - c₂) * x *
      Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) := by
    positivity
  have hmul_S : 2 * C₂ * (c₁ * lam - c₂) * x *
      Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤ sing * S_diff := by
    have h1 : 2 * C₂ * Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) *
        ((c₁ * lam - c₂) * x) ≤ sing * S_diff :=
      mul_le_mul hsing_lb hS hS_pos.le hsing_nonneg
    linarith
  have hmain : 2 * C₂ * (c₁ * lam - c₂) * x *
      Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) - E_err ≤ R := by
    linarith
  refine ⟨hmain, ?_⟩
  intro hE
  constructor
  · linarith
  · linarith
