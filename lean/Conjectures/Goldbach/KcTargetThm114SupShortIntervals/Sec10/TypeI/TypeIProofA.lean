import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIProofP

/-! Block (c) (owner KTc3): the Type I estimate for one multiplier `a` with the weight `log q`
(Steps 1-5 of Proposition 8.3 for one `a`). -/

namespace KcSec10.TypeI

open Finset
open scoped BigOperators Classical
open KcSatheTarget

set_option maxHeartbeats 1000000 in
theorem perA {ζ Cg δ ε0 : ℝ} {N a Y1 Y2 U W R0 : ℕ}
    (P : PerData ζ Cg δ ε0 N a Y1 Y2 U W R0) (S0 Cm Ep m : ℝ) (hS0 : 0 ≤ S0) (hCm : 0 ≤ Cm)
    (hM : ∀ t : ℝ, 0 ≤ t → t ≤ Real.log (N : ℝ) →
      |Vz ζ N a * DmUV ζ N a U W t - S0| ≤ Cm)
    (hP : |(∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, Real.log (q : ℝ)) - m| ≤ Ep) :
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime,
        Real.log (q : ℝ) * (Rr (zcut ζ N) (N - a * q) * wUV U W (N - a * q))) - S0 * m| ≤
      2 * Real.log (N : ℝ) * (32 * ε0 * Real.log (N : ℝ) ^ 3 * (Y2 : ℝ) +
        27 * Cg * Real.log (N : ℝ) ^ 3 * (N : ℝ) ^ δ * ((U * W : ℕ) : ℝ) *
          Real.sqrt (Y2 : ℝ)) +
      Cm * Real.log (N : ℝ) * (Y2 : ℝ) + S0 * Ep := by
  set L := Real.log (N : ℝ) with hLdef
  set Q := (Finset.Ioc Y1 Y2).filter Nat.Prime with hQdef
  have hL1 := P.hL1
  have hL0 : 0 < L := by linarith
  have hN4 := P.hN4
  have hqb : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ L := by
    intro n h1 h2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := P.hY1; omega)
    exact ⟨Real.log_nonneg hn1, Real.log_le_log (by linarith)
      (by exact_mod_cast le_trans h2 P.hY2N)⟩
  have hc := P.perW (fun _ => L) L hL0.le (fun n _ _ => ⟨hL0.le, le_rfl⟩) (fun _ _ _ => le_rfl)
  have hd := P.perW (fun q => L - Real.log (q : ℝ)) L hL0.le
    (fun n h1 h2 => ⟨by linarith [(hqb n h1 h2).2], by linarith [(hqb n h1 h2).1]⟩)
    (fun n h1 h2 => by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := P.hY1; omega)
      have : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) (by push_cast; linarith)
      show L - Real.log ((n + 1 : ℕ) : ℝ) ≤ L - Real.log (n : ℝ)
      linarith)
  set E := 32 * ε0 * L ^ 3 * (Y2 : ℝ) + 27 * Cg * L ^ 3 * (N : ℝ) ^ δ * ((U * W : ℕ) : ℝ) *
    Real.sqrt (Y2 : ℝ) with hE
  set X : ℕ → ℝ := fun q => Rr (zcut ζ N) (N - a * q) * wUV U W (N - a * q) with hX
  set M : ℕ → ℝ := fun q => Vz ζ N a * DmUV ζ N a U W (Real.log ((N - a * q : ℕ) : ℝ)) with hMdef
  have hsplitX : ∑ q ∈ Q, Real.log (q : ℝ) * X q =
      (∑ q ∈ Q, L * X q) - ∑ q ∈ Q, (L - Real.log (q : ℝ)) * X q := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro q _; ring
  have hsplitM : ∑ q ∈ Q, Real.log (q : ℝ) * M q =
      (∑ q ∈ Q, L * M q) - ∑ q ∈ Q, (L - Real.log (q : ℝ)) * M q := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro q _; ring
  have h1 : |(∑ q ∈ Q, Real.log (q : ℝ) * X q) - ∑ q ∈ Q, Real.log (q : ℝ) * M q| ≤ 2 * L * E := by
    rw [hsplitX, hsplitM]
    have e : (∑ q ∈ Q, L * X q) - (∑ q ∈ Q, (L - Real.log (q : ℝ)) * X q) -
        ((∑ q ∈ Q, L * M q) - ∑ q ∈ Q, (L - Real.log (q : ℝ)) * M q) =
        ((∑ q ∈ Q, L * X q) - ∑ q ∈ Q, L * M q) -
        ((∑ q ∈ Q, (L - Real.log (q : ℝ)) * X q) - ∑ q ∈ Q, (L - Real.log (q : ℝ)) * M q) := by
      ring
    rw [e]
    refine le_trans (abs_sub _ _) ?_
    have : 2 * L * E = L * E + L * E := by ring
    rw [this]
    exact add_le_add hc hd
  have hQcard : ((Q.card : ℕ) : ℝ) ≤ (Y2 : ℝ) := P.card_Q_le
  have h2 : |(∑ q ∈ Q, Real.log (q : ℝ) * M q) - S0 * ∑ q ∈ Q, Real.log (q : ℝ)| ≤
      Cm * L * (Y2 : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ q ∈ Q, |Real.log (q : ℝ) * M q - S0 * Real.log (q : ℝ)|
        ≤ ∑ _q ∈ Q, L * Cm := Finset.sum_le_sum fun q hq => by
          have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          obtain ⟨l0, lL⟩ := hqb q hq'.1 hq'.2
          have hv1 : 1 ≤ N - a * q := by have := (P.hq q hq'.1 hq'.2).1; omega
          have hlv0 : 0 ≤ Real.log ((N - a * q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hv1)
          have hlvL : Real.log ((N - a * q : ℕ) : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast Nat.sub_le N (a * q))
          have hm := hM _ hlv0 hlvL
          have e : Real.log (q : ℝ) * M q - S0 * Real.log (q : ℝ) =
              Real.log (q : ℝ) * (Vz ζ N a * DmUV ζ N a U W (Real.log ((N - a * q : ℕ) : ℝ)) - S0) := by
            rw [hMdef]; ring
          rw [e, abs_mul, abs_of_nonneg l0]
          exact mul_le_mul lL hm (abs_nonneg _) hL0.le
      _ = (Q.card : ℝ) * (L * Cm) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y2 : ℝ) * (L * Cm) := mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = Cm * L * (Y2 : ℝ) := by ring
  have h3 : |S0 * (∑ q ∈ Q, Real.log (q : ℝ)) - S0 * m| ≤ S0 * Ep := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hS0]
    exact mul_le_mul_of_nonneg_left hP hS0
  have htri : ∀ p1 p2 p3 p4 : ℝ, |p1 - p4| ≤ |p1 - p2| + |p2 - p3| + |p3 - p4| := by
    intro p1 p2 p3 p4
    calc |p1 - p4| = |(p1 - p2) + ((p2 - p3) + (p3 - p4))| := by ring_nf
      _ ≤ |p1 - p2| + |(p2 - p3) + (p3 - p4)| := abs_add_le _ _
      _ ≤ |p1 - p2| + (|p2 - p3| + |p3 - p4|) := add_le_add le_rfl (abs_add_le _ _)
      _ = |p1 - p2| + |p2 - p3| + |p3 - p4| := by ring
  have := htri (∑ q ∈ Q, Real.log (q : ℝ) * X q) (∑ q ∈ Q, Real.log (q : ℝ) * M q)
    (S0 * ∑ q ∈ Q, Real.log (q : ℝ)) (S0 * m)
  linarith

end KcSec10.TypeI
