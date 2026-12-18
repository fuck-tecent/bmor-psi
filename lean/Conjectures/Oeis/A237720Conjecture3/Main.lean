import Main
import Conjectures.Oeis.A237720Conjecture3.CertCore
import Conjectures.Oeis.A237720Conjecture3.SmallCover
import Conjectures.Oeis.A237720Conjecture3.LadderData1
import Conjectures.Oeis.A237720Conjecture3.LadderData2
import Conjectures.Oeis.A237720Conjecture3.LadderData3
import Conjectures.Oeis.A237720Conjecture3.LadderData4
import Conjectures.Oeis.A237720Conjecture3.LadderData5
import Conjectures.Oeis.A237720Conjecture3.LadderData6
import Conjectures.Oeis.A237720Conjecture3.LadderData7
import Conjectures.Oeis.A237720Conjecture3.LadderData8
import Conjectures.Oeis.A237720Conjecture3.FejerWindow

/-
Assembly of OEIS A237720 Conjecture 3 from:
- SmallCover (n in [3, 3301^2 - 2))
- LadderData1..8 + FejerWindow (3302 <= floor(sqrt(n + 2)) + 1 <= 4_001_316_997)
- FejerWindow tail_conj3 (floor(sqrt(n + 2)) + 1 >= 4_000_000_000)
Uses Main.riemannHypothesis and Conjectures.Goldbach.RhSchoenfeldPsi.
-/

namespace A237720C3

private lemma witness_from_ladder_step {n q qNext : ℕ}
    (hqn : qNext.Prime) (hqr : q < Nat.sqrt (n + 2) + 1) (hrqn : Nat.sqrt (n + 2) + 1 ≤ qNext)
    (hstep : LadderStep q qNext) :
    ∃ p q' : ℕ, p.Prime ∧ q'.Prime ∧ p < n ∧ q' * q' ≤ n + p ∧ n + p < (q' + 1) * (q' + 1) := by
  set r := Nat.sqrt (n + 2) + 1
  have hr1_sq : (r - 1) * (r - 1) ≤ n + 2 := by
    have : r - 1 = Nat.sqrt (n + 2) := by omega
    rw [this]
    exact Nat.sqrt_le (n + 2)
  have hr_lt : n + 2 < r * r := Nat.lt_succ_sqrt (n + 2)
  obtain ⟨hq3301, hqqn, h2qsq, m, hlog4, hst⟩ := hstep
  have hq_le_r1 : q ≤ r - 1 := by omega
  have hq_sq : q * q ≤ n + 2 := le_trans (Nat.mul_le_mul hq_le_r1 hq_le_r1) hr1_sq
  have hr_sq_le : r * r ≤ qNext * qNext := Nat.mul_le_mul hrqn hrqn
  have hqn_sq : n + 3 ≤ qNext * qNext := by omega
  set X := qNext * qNext - q * q + 1
  set x := qNext * qNext - n - 1
  have hxX : x ≤ X := by omega
  obtain ⟨p, hp, hgt, hlt⟩ :=
    exists_prime_in_Ioo_of_int_step riemannHypothesis (by omega : 3301 ≤ qNext) hxX hlog4 hst
  refine ⟨p, qNext, hp, hqn, ?_, ?_, ?_⟩
  · have hqexp : (qNext + 1) * (qNext + 1) = qNext * qNext + 2 * qNext + 1 := by ring
    have h2qq : 2 * q * q = 2 * (q * q) := by ring
    omega
  · omega
  · have hqexp : (qNext + 1) * (qNext + 1) = qNext * qNext + 2 * qNext + 1 := by ring
    omega

theorem exists_witness_c3 (n : ℕ) (hn : 2 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ q * q ≤ n + p ∧ n + p < (q + 1) * (q + 1) := by
  by_cases hsmall : n < 10896599
  · exact smallCover_cover.2 n (by omega) hsmall
  set r := Nat.sqrt (n + 2) + 1
  have hr_ge : 3302 ≤ r := by
    have : 3301 ≤ Nat.sqrt (n + 2) := by
      rw [Nat.le_sqrt]
      omega
    omega
  by_cases htail : 4000000000 ≤ r
  · exact tail_conj3 riemannHypothesis htail
  have hladder : LadderCover 3301 4001316997 :=
    (((((((ladder1_cover.trans ladder2_cover).trans ladder3_cover).trans ladder4_cover).trans
      ladder5_cover).trans ladder6_cover).trans ladder7_cover).trans ladder8_cover)
  obtain ⟨q, qNext, _, hqn, hqr, hrqn, hstep⟩ := hladder.2.2.2 r (by omega) (by omega)
  exact witness_from_ladder_step hqn hqr hrqn hstep

theorem conjecture_3 :
    (by
      classical
      exact
        ∀ (n : ℕ) (hn : 2 < n), ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime) := by
  classical
  intro n hn
  obtain ⟨p, q, hp, hq, hplt, hlo, hhi⟩ := exists_witness_c3 n hn
  have hsqrt : Nat.sqrt (n + p) = q := by
    have hge : q ≤ Nat.sqrt (n + p) := Nat.le_sqrt.mpr hlo
    have hle : Nat.sqrt (n + p) ≤ q := by
      by_contra hgt
      have h1 : q + 1 ≤ Nat.sqrt (n + p) := by omega
      have h2 : (q + 1) * (q + 1) ≤ n + p := Nat.le_sqrt.mp h1
      omega
    omega
  exact ⟨p, hp, hplt, by rw [hsqrt]; exact hq⟩

end A237720C3
