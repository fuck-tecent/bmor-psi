import Mathlib
import Conjectures.Goldbach.Fgkmt2018ErdosLargePrimeGaps

namespace Conjectures.Goldbach.Westzynthius1931Erdos1935Rankin1938LargePrimeGapsAux

theorem le_log_of_exp_le {a x : ℝ} (h : Real.exp a ≤ x) : a ≤ Real.log x :=
  (Real.le_log_iff_exp_le ((Real.exp_pos a).trans_le h)).mpr h

theorem chain (c l1 l2 l3 l4 L1 L2 L3 L4 : ℝ) (hc : 0 < c) (h1 : 0 ≤ l1) (h11 : l1 ≤ L1)
    (hl2 : 0 < l2) (h3 : 1 ≤ l3) (hL3 : 0 < L3) (h4 : 0 ≤ l4) (h44 : l4 ≤ L4)
    (hr : l2 * L3 ≤ L2 * l3) :
    c * l1 * l2 * l4 / l3 ^ 2 ≤ c * L1 * L2 * L4 / L3 := by
  have hl3 : 0 < l3 := by linarith
  have hnum : 0 ≤ c * l1 * l2 * l4 :=
    mul_nonneg (mul_nonneg (mul_nonneg hc.le h1) hl2.le) h4
  have hA : c * l1 * l2 * l4 / l3 ^ 2 ≤ c * l1 * l2 * l4 / l3 :=
    div_le_div_of_nonneg_left hnum hl3 (by nlinarith)
  have hB : l2 / l3 ≤ L2 / L3 := by
    rw [div_le_div_iff₀ hl3 hL3]
    exact hr
  have hB0 : 0 ≤ l2 / l3 := div_nonneg hl2.le hl3.le
  have hC : c * l1 * (l2 / l3) * l4 ≤ c * L1 * (L2 / L3) * L4 :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h11 hc.le) hB hB0
      (mul_nonneg hc.le (h1.trans h11))) h44 h4
      (mul_nonneg (mul_nonneg hc.le (h1.trans h11)) (hB0.trans hB))
  have e1 : c * l1 * l2 * l4 / l3 = c * l1 * (l2 / l3) * l4 := by ring
  have e2 : c * L1 * L2 * L4 / L3 = c * L1 * (L2 / L3) * L4 := by ring
  rw [e2]
  linarith

theorem main
    (hF : ∃ (c X₀ : ℝ), 0 < c ∧ 4000000 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∃ p ∈ Finset.Icc 2 ⌊X⌋₊, ∃ q ∈ Finset.Icc (p + 1) ⌊X⌋₊,
        p.Prime ∧ q.Prime ∧ (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
        c * Real.log X * Real.log (Real.log X) *
          Real.log (Real.log (Real.log (Real.log X))) /
            Real.log (Real.log (Real.log X)) ≤ ((q - p : ℕ) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ X0 : ℕ, ∃ p q : ℕ,
      X0 ≤ p ∧ 100 ≤ p ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
      (∀ r : ℕ, p < r → r < q → ¬Nat.Prime r) ∧
      c * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) *
        Real.log (Real.log (Real.log (Real.log (p : ℝ)))) /
        ((Real.log (Real.log (Real.log (p : ℝ)))) ^ 2) ≤ ((q - p : ℕ) : ℝ) := by
  obtain ⟨c, X₀, hc, _, hF⟩ := hF
  refine ⟨c, hc, fun X0 => ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ,
      M = max (max (X0 : ℝ) 100) (Real.exp (Real.exp (Real.exp 1))) := ⟨_, rfl⟩
  have hM1 : (X0 : ℝ) ≤ M := by
    rw [hMdef]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : (100 : ℝ) ≤ M := by
    rw [hMdef]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hM3 : Real.exp (Real.exp (Real.exp 1)) ≤ M := by
    rw [hMdef]
    exact le_max_right _ _
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = max X₀ (max (Real.exp (M / c))
      (Real.exp (Real.exp (Real.exp (Real.exp 1))))) := ⟨_, rfl⟩
  have hX1 : X₀ ≤ X := by
    rw [hXdef]
    exact le_max_left _ _
  have hX2 : Real.exp (M / c) ≤ X := by
    rw [hXdef]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hX3 : Real.exp (Real.exp (Real.exp (Real.exp 1))) ≤ X := by
    rw [hXdef]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX2
  have hL1M : M / c ≤ Real.log X := le_log_of_exp_le hX2
  have hL1 : Real.exp (Real.exp (Real.exp 1)) ≤ Real.log X := le_log_of_exp_le hX3
  have hL2 : Real.exp (Real.exp 1) ≤ Real.log (Real.log X) := le_log_of_exp_le hL1
  have hL3 : Real.exp 1 ≤ Real.log (Real.log (Real.log X)) := le_log_of_exp_le hL2
  have hL4 : 1 ≤ Real.log (Real.log (Real.log (Real.log X))) := le_log_of_exp_le hL3
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hL1pos : 0 < Real.log X := (Real.exp_pos _).trans_le hL1
  have hL2pos : 0 < Real.log (Real.log X) := (Real.exp_pos _).trans_le hL2
  have hL3pos : 0 < Real.log (Real.log (Real.log X)) := (Real.exp_pos _).trans_le hL3
  obtain ⟨p, hp, q, hq, hpp, hqp, hgap, hbig⟩ := hF X hX1
  rw [Finset.mem_Icc] at hp hq
  have hMpos : 0 < M := by linarith
  -- lower bound for the gap in terms of M
  have hfM : M ≤ c * Real.log X * Real.log (Real.log X) *
      Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)) := by
    have ha : M ≤ c * Real.log X := by
      have h := (div_le_iff₀ hc).mp hL1M
      linarith
    have hb : 1 ≤ Real.log (Real.log X) / Real.log (Real.log (Real.log X)) := by
      rw [le_div_iff₀ hL3pos, one_mul]
      have h := Real.log_le_sub_one_of_pos hL2pos
      linarith
    have e : c * Real.log X * Real.log (Real.log X) *
        Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)) =
        c * Real.log X * (Real.log (Real.log X) / Real.log (Real.log (Real.log X))) *
          Real.log (Real.log (Real.log (Real.log X))) := by ring
    rw [e]
    have h1 : M ≤ c * Real.log X *
        (Real.log (Real.log X) / Real.log (Real.log (Real.log X))) :=
      ha.trans (le_mul_of_one_le_right (hMpos.le.trans ha) hb)
    exact h1.trans (le_mul_of_one_le_right (hMpos.le.trans h1) hL4)
  -- Bertrand: the gap is at most p
  obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hqr : q ≤ r := by
    by_contra hlt
    exact hgap r (Finset.mem_Ioc.mpr ⟨hpr, by omega⟩) hr
  have hgapp : ((q - p : ℕ) : ℝ) ≤ (p : ℝ) := by
    have h : q - p ≤ p := by omega
    exact_mod_cast h
  have hpM : M ≤ (p : ℝ) := (hfM.trans hbig).trans hgapp
  have hpX : (p : ℝ) ≤ X := (Nat.le_floor_iff hXpos.le).mp hp.2
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hl1 : Real.exp (Real.exp 1) ≤ Real.log (p : ℝ) := le_log_of_exp_le (hM3.trans hpM)
  have hl2 : Real.exp 1 ≤ Real.log (Real.log (p : ℝ)) := le_log_of_exp_le hl1
  have hl3 : 1 ≤ Real.log (Real.log (Real.log (p : ℝ))) := le_log_of_exp_le hl2
  have hl1pos : 0 < Real.log (p : ℝ) := (Real.exp_pos _).trans_le hl1
  have hl2pos : 0 < Real.log (Real.log (p : ℝ)) := (Real.exp_pos _).trans_le hl2
  have hl3pos : 0 < Real.log (Real.log (Real.log (p : ℝ))) := by linarith
  have hl4 : 0 ≤ Real.log (Real.log (Real.log (Real.log (p : ℝ)))) := Real.log_nonneg hl3
  have hm1 : Real.log (p : ℝ) ≤ Real.log X := Real.log_le_log hp0 hpX
  have hm2 : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log X) := Real.log_le_log hl1pos hm1
  have hm3 : Real.log (Real.log (Real.log (p : ℝ))) ≤ Real.log (Real.log (Real.log X)) :=
    Real.log_le_log hl2pos hm2
  have hm4 : Real.log (Real.log (Real.log (Real.log (p : ℝ)))) ≤
      Real.log (Real.log (Real.log (Real.log X))) := Real.log_le_log hl3pos hm3
  have hanti := Real.log_div_self_antitoneOn (a := Real.log (Real.log (p : ℝ)))
    (b := Real.log (Real.log X)) hl2 (hl2.trans hm2) hm2
  have hratio : Real.log (Real.log (p : ℝ)) * Real.log (Real.log (Real.log X)) ≤
      Real.log (Real.log X) * Real.log (Real.log (Real.log (p : ℝ))) := by
    have h := (div_le_div_iff₀ hL2pos hl2pos).mp hanti
    linarith
  have hfinal := chain c (Real.log (p : ℝ)) (Real.log (Real.log (p : ℝ)))
    (Real.log (Real.log (Real.log (p : ℝ)))) (Real.log (Real.log (Real.log (Real.log (p : ℝ)))))
    (Real.log X) (Real.log (Real.log X)) (Real.log (Real.log (Real.log X)))
    (Real.log (Real.log (Real.log (Real.log X)))) hc hl1pos.le hm1 hl2pos hl3 hL3pos hl4 hm4
    hratio
  refine ⟨p, q, ?_, ?_, hpp, hqp, by omega, ?_, hfinal.trans hbig⟩
  · exact_mod_cast hM1.trans hpM
  · exact_mod_cast hM2.trans hpM
  · intro s hps hsq
    exact hgap s (Finset.mem_Ioc.mpr ⟨hps, by omega⟩)

end Conjectures.Goldbach.Westzynthius1931Erdos1935Rankin1938LargePrimeGapsAux

theorem Conjectures.Goldbach.Westzynthius1931Erdos1935Rankin1938LargePrimeGaps : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ X0 : ℕ, ∃ p q : ℕ,
    X0 ≤ p ∧ 100 ≤ p ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬Nat.Prime r) ∧
    c * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) *
      Real.log (Real.log (Real.log (Real.log (p : ℝ)))) /
      ((Real.log (Real.log (Real.log (p : ℝ)))) ^ 2) ≤ ((q - p : ℕ) : ℝ)) := by
  exact Conjectures.Goldbach.Westzynthius1931Erdos1935Rankin1938LargePrimeGapsAux.main Conjectures.Goldbach.Fgkmt2018ErdosLargePrimeGaps
