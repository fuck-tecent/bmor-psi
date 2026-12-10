import Conjectures.Cuts.Task847f14d53a396a2f89b41671
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Exec3Lo45
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Exec3LoA
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Exec3LoB

noncomputable section

namespace M69c.Exec3LoTail

open M847f.Const M847f.MonotonicityBridge
open M69c.PsiSubTheta M69c.ThetaCommon M69c.ThetaTileLo M69c.ThetaTileLoStep1
open M69c.Exec3Lo45 M69c.Exec3LoA M69c.Exec3LoB

private theorem node_step1_start_le :
    node (jMin + 2 * 3638480 - 1) ≤ 1873000000000 := by
  have hb := (expHalf_node_bounds (j := jMin + 2 * 3638480 - 1) (by decide)).2
  have hdec : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor
      (jMin + 2 * 3638480 - 1)).2 ≤ 1873000000000 := by decide
  exact hb.trans hdec

private theorem node_tail_end_ge :
    20000000000000 ≤ node (jMin + 2 * 17385692) := by
  have hb := (expHalf_node_bounds (j := jMin + 2 * 17385692) (by decide)).1
  have hdec : 20000000000000 ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor
      (jMin + 2 * 17385692)).1 := by decide
  exact hdec.trans hb

private theorem sum_range_vonMangoldt_eq_psi (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k = Chebyshev.psi (n : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  have hset : Finset.range (n + 1) = insert 0 (Finset.Ioc 0 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hset, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

private theorem exists_min_bracket_aux (f : ℕ → ℕ) (n a : ℕ) :
    ∀ d, 0 < d → f a ≤ n → n ≤ f (a + d) →
      ∃ k, a ≤ k ∧ k < a + d ∧ f k ≤ n ∧ n ≤ f (k + 1)
  | 0, hd, _, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, ha, hb => ⟨a, le_rfl, Nat.lt_succ_self a, ha, hb⟩
  | d + 2, _, ha, hb => by
    by_cases h1 : n ≤ f (a + 1)
    · exact ⟨a, le_rfl, by omega, ha, h1⟩
    · have hb' : n ≤ f (a + 1 + (d + 1)) := by rwa [show a + 1 + (d + 1) = a + (d + 2) by omega]
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
        exists_min_bracket_aux f n (a + 1) (d + 1) (Nat.succ_pos _) (Nat.le_of_lt (Nat.lt_of_not_le h1)) hb'
      exact ⟨k, by omega, by omega, hk3, hk4⟩

private theorem exists_min_bracket (f : ℕ → ℕ) (n a b : ℕ)
    (hab : a < b) (ha : f a ≤ n) (hb : n ≤ f b) :
    ∃ k, a ≤ k ∧ k < b ∧ f k ≤ n ∧ n ≤ f (k + 1) := by
  have h1 : 0 < b - a := by omega
  have h2 : n ≤ f (a + (b - a)) := by rwa [Nat.add_sub_cancel' hab.le]
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_min_bracket_aux f n a (b - a) h1 ha h2
  exact ⟨k, hk1, by omega, hk3, hk4⟩

private theorem psi_lower_tail (n : ℕ) (hn : 1873000000000 ≤ n) :
    (n : ℝ) - (thetaBudget (n : ℝ) - (1023 / 1000 : ℝ) * Real.sqrt (n : ℝ)) ≤
      Chebyshev.psi (n : ℝ) := by
  have hn_1e12 : (10 : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast (show 10 ^ 12 ≤ n by omega)
  by_cases h20 : n ≤ 20000000000000
  · by_cases hsplit : n ≤ node (jMin + 2 * 5478155)
    · have hstart : node (jMin + 2 * 3638480 - 1) ≤ n := node_step1_start_le.trans hn
      obtain ⟨j, hj1, hj2, hcur_le, hnext_ge⟩ :=
        exists_min_bracket node n (jMin + 2 * 3638480 - 1) (jMin + 2 * 5478155)
          (by dsimp [jMin]; omega) hstart hsplit
      have hpsi : Chebyshev.psi (node j : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
        Chebyshev.psi_mono (Nat.cast_le.mpr hcur_le)
      have hcell := theta_lower_grid_step1_4_6 j hj1 hj2
      unfold thetaGridIneqLoStep1 at hcell
      have hrhs := rhs_theta_lo_mono hn_1e12 (Nat.cast_le.mpr hnext_ge)
      linarith
    · have hgrid6_12 := theta_lower_grid_6_12 cpLo_6_valid
      have hgrid12_19 := theta_lower_grid_12_19 hgrid6_12.1
      obtain ⟨r, hr1, hr2, hcur_le, hnext_ge⟩ :=
        exists_min_bracket (fun r => node (jMin + 2 * r)) n 5478155 17385692
          (by omega) (Nat.le_of_not_le hsplit) (h20.trans node_tail_end_ge)
      have hnext_ge' : n ≤ node (jMin + 2 * r + 2) := by
        simpa [show jMin + 2 * (r + 1) = jMin + 2 * r + 2 by ring] using hnext_ge
      have hpsi : Chebyshev.psi (node (jMin + 2 * r) : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
        Chebyshev.psi_mono (Nat.cast_le.mpr hcur_le)
      have hcell : thetaGridIneqLo r := by
        by_cases h12 : r < 10987601
        · exact hgrid6_12.2 r hr1 h12
        · exact hgrid12_19 r (by omega) hr2
      unfold thetaGridIneqLo at hcell
      have hrhs := rhs_theta_lo_mono hn_1e12 (Nat.cast_le.mpr hnext_ge')
      linarith
  · have h847f := Conjectures.Cuts.Task847f14d53a396a2f89b41671 n (by omega)
    rw [sum_range_vonMangoldt_eq_psi] at h847f
    have hlo := (abs_le.mp h847f).1
    have hcross := crossover_lo (x := (n : ℝ)) (by exact_mod_cast (show 20000000000000 ≤ n by omega))
    linarith

theorem theta_lower_tail (n : ℕ) (hn : 1873000000000 ≤ n) :
    (n : ℝ) - thetaBudget (n : ℝ) ≤ Chebyshev.theta (n : ℝ) := by
  have hpsi := psi_lower_tail n hn
  have hgap := (psi_sub_theta_tight (x := (n : ℝ))
    (by exact_mod_cast (show 10 ^ 12 ≤ n by omega))).2
  linarith

end M69c.Exec3LoTail
