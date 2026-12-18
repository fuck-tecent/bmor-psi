import Main
import Conjectures.Oeis.A237720Conjecture1.CertCore
import Conjectures.Oeis.A237720Conjecture1.SmallCover
import Conjectures.Oeis.A237720Conjecture1.LadderData1
import Conjectures.Oeis.A237720Conjecture1.LadderData2
import Conjectures.Oeis.A237720Conjecture1.LadderData3
import Conjectures.Oeis.A237720Conjecture1.LadderData4
import Conjectures.Oeis.A237720Conjecture1.LadderData5
import Conjectures.Oeis.A237720Conjecture1.LadderData6
import Conjectures.Oeis.A237720Conjecture1.LadderData7
import Conjectures.Oeis.A237720Conjecture1.LadderData8
import Conjectures.Oeis.A237720Conjecture1.FejerWindow

/-
Assembly of OEIS A237720 Conjecture 1 from:
- SmallCover (n in [6, 3302^2 + 2))
- LadderData1..8 + FejerWindow (3302 <= floor(sqrt(n - 2)) <= 4_001_316_997)
- FejerWindow tail_conj1 (floor(sqrt(n - 2)) >= 4_000_000_000)
Uses Main.riemannHypothesis and Conjectures.Goldbach.RhSchoenfeldPsi.
-/

namespace A237720C1

private lemma witness_from_ladder_step {n q qNext : ℕ}
    (hq : q.Prime) (hqr : q < Nat.sqrt (n - 2)) (hrqn : Nat.sqrt (n - 2) ≤ qNext)
    (hstep : LadderStep q qNext) :
    ∃ p q' : ℕ, p.Prime ∧ q'.Prime ∧ 2 * p ≤ n + 1 ∧ p + q' * q' ≤ n ∧ n < p + (q' + 1) * (q' + 1) := by
  set r := Nat.sqrt (n - 2)
  have hr_sq : r * r ≤ n - 2 := Nat.sqrt_le (n - 2)
  have hr_lt : n - 2 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (n - 2)
  obtain ⟨hq3301, hqqn, h2qsq, m, hlog4, hst⟩ := hstep
  have hq1_le_r : q + 1 ≤ r := by omega
  have hq1_sq : (q + 1) * (q + 1) ≤ n - 2 := le_trans (Nat.mul_le_mul hq1_le_r hq1_le_r) hr_sq
  have hr1_le : r + 1 ≤ qNext + 1 := by omega
  have hr1_sq : (r + 1) * (r + 1) ≤ (qNext + 1) * (qNext + 1) := Nat.mul_le_mul hr1_le hr1_le
  set X := (qNext + 1) * (qNext + 1) + 1 - (q + 1) * (q + 1)
  set x := n - (q + 1) * (q + 1)
  have hxX : x ≤ X := by omega
  obtain ⟨p, hp, hgt, hlt⟩ :=
    exists_prime_in_Ioo_of_int_step riemannHypothesis hq3301 hxX hlog4 hst
  refine ⟨p, q, hp, hq, ?_, ?_, ?_⟩
  · have hqexp : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    have h2qq : 2 * q * q = 2 * (q * q) := by ring
    have hp_le : p + q * q ≤ n := by omega
    have hn_le : n ≤ (qNext + 1) * (qNext + 1) + 1 := by omega
    omega
  · have hqexp : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    omega
  · omega

theorem exists_witness_c1 (n : ℕ) (hn : 5 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * p ≤ n + 1 ∧ p + q * q ≤ n ∧ n < p + (q + 1) * (q + 1) := by
  by_cases hsmall : n < 10903206
  · exact smallCover_cover.2 n (by omega) hsmall
  set r := Nat.sqrt (n - 2)
  have hr_ge : 3302 ≤ r := by
    rw [Nat.le_sqrt]
    omega
  by_cases htail : 4000000000 ≤ r
  · exact tail_conj1 riemannHypothesis htail
  have hladder : LadderCover 3301 4001316997 :=
    (((((((ladder1_cover.trans ladder2_cover).trans ladder3_cover).trans ladder4_cover).trans
      ladder5_cover).trans ladder6_cover).trans ladder7_cover).trans ladder8_cover)
  obtain ⟨q, qNext, hq, _, hqr, hrqn, hstep⟩ := hladder.2.2.2 r (by omega) (by omega)
  exact witness_from_ladder_step hq hqr hrqn hstep

theorem conjecture_1 :
    (by
      classical
      exact
        let a (n : ℕ) : ℕ :=
          ∑ p ∈ Finset.Icc 1 ((n + 1) / 2),
            if p.Prime ∧ (Nat.sqrt (n - p)).Prime then 1 else 0
        ∀ (n : ℕ) (hn : 5 < n), 0 < a n) := by
  classical
  dsimp only
  intro n hn
  obtain ⟨p, q, hp, hq, h2p, hlo, hhi⟩ := exists_witness_c1 n hn
  have hsqrt : Nat.sqrt (n - p) = q := by
    have hge : q ≤ Nat.sqrt (n - p) := Nat.le_sqrt.mpr (by omega)
    have hle : Nat.sqrt (n - p) ≤ q := by
      by_contra hgt
      have h1 : q + 1 ≤ Nat.sqrt (n - p) := by omega
      have h2 : (q + 1) * (q + 1) ≤ n - p := Nat.le_sqrt.mp h1
      omega
    omega
  have hmem : p ∈ Finset.Icc 1 ((n + 1) / 2) := by
    rw [Finset.mem_Icc]
    exact ⟨hp.one_lt.le, by omega⟩
  refine lt_of_lt_of_le (Nat.zero_lt_one) ?_
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  rw [ite_eq_left ⟨hp, by rw [hsqrt]; exact hq⟩]

end A237720C1
