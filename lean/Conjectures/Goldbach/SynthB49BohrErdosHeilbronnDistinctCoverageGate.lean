import Mathlib

namespace Conjectures.Goldbach.SynthB49BohrErdosHeilbronnDistinctCoverageGateAux

theorem pairs (A_int : Finset ℤ) (n : ℤ)
    (j1 : DecidablePred (fun x : ℤ × ℤ => x.1 ≠ x.2 ∧ x.1 + x.2 = 2 * n))
    (j2 : DecidablePred (fun x : ℤ × ℤ => x.1 + x.2 = 2 * n))
    (hcnt : 2 ≤ (@Finset.filter _ (fun x : ℤ × ℤ => x.1 + x.2 = 2 * n) j2 (A_int.product A_int)).card) :
    1 ≤ (@Finset.filter _ (fun x : ℤ × ℤ => x.1 ≠ x.2 ∧ x.1 + x.2 = 2 * n) j1 (A_int.product A_int)).card := by
  by_contra hc
  rw [Nat.not_le, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  have key : ∀ x ∈ (A_int.product A_int), x.1 + x.2 = 2 * n → x = (n, n) := by
    intro x hx hs
    have hxx : x.1 = x.2 := by
      by_contra hne
      exact hc hx ⟨hne, hs⟩
    exact Prod.ext (by show x.1 = n; omega) (by show x.2 = n; omega)
  refine absurd hcnt (not_le.mpr (lt_of_le_of_lt (Finset.card_le_one.mpr ?_) (by norm_num)))
  intro a ha' b hb'
  rw [Finset.mem_filter] at ha' hb'
  rw [key a ha'.1 ha'.2, key b hb'.1 hb'.2]

end Conjectures.Goldbach.SynthB49BohrErdosHeilbronnDistinctCoverageGateAux

theorem Conjectures.Goldbach.SynthB49BohrErdosHeilbronnDistinctCoverageGate : (letI := Classical.propDecidable;
∀ (p d : ℕ) [Fact (Nat.Prime p)] (A_mod : Finset (ZMod p)) (A_int : Finset ℤ) (n : ℤ) (N alpha S4 : ℝ),
  5 ≤ p → 2 ≤ A_mod.card → p + 3 ≤ 2 * A_mod.card →
  1 ≤ d → 0 < N → 0 < alpha → alpha ≤ 1 → ((d : ℝ) ≤ 1 / alpha ^ 2) →
  (((1 : ℝ) / 4) ^ d * N ≤ S4) →
  let S_neq : Finset (ZMod p) := ((A_mod.product A_mod).filter (fun x => x.1 ≠ x.2)).image (fun x => x.1 + x.2);
  (min p (2 * A_mod.card - 3) ≤ S_neq.card) →
  (2 ≤ ((A_int.product A_int).filter (fun x => x.1 + x.2 = 2 * n)).card) →
  (S_neq.card = p) ∧
  ((4 : ℝ) ^ (-(1 / alpha ^ 2)) * N ≤ S4) ∧
  (1 ≤ ((A_int.product A_int).filter (fun x => x.1 ≠ x.2 ∧ x.1 + x.2 = 2 * n)).card)) := by
  intro p d _ A_mod A_int n N alpha S4 hp hA2 hpA hd hN ha ha1 hda hS S_neq hmin hcnt
  refine ⟨?_, ?_, ?_⟩
  · have h1 : S_neq.card ≤ p := by
      have h0 := Finset.card_le_univ S_neq
      rwa [ZMod.card] at h0
    omega
  · have h4 : (4 : ℝ) ^ (-(1 / alpha ^ 2)) ≤ (1 / 4 : ℝ) ^ d := by
      have e : (1 / 4 : ℝ) ^ d = (4 : ℝ) ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast, one_div, inv_pow]
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 hN.le
    linarith
  · exact Conjectures.Goldbach.SynthB49BohrErdosHeilbronnDistinctCoverageGateAux.pairs A_int n _ _ hcnt
