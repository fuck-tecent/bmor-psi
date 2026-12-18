import Conjectures.Oeis.A237720Conjecture2.Window
import Conjectures.Oeis.A237720Conjecture2.Small
import Conjectures.Oeis.A237720Conjecture2.Count
import Conjectures.Oeis.A237720Conjecture1.LadderData1
import Conjectures.Oeis.A237720Conjecture1.LadderData2
import Conjectures.Oeis.A237720Conjecture1.LadderData3
import Conjectures.Oeis.A237720Conjecture1.LadderData4
import Conjectures.Oeis.A237720Conjecture1.LadderData5
import Conjectures.Oeis.A237720Conjecture1.LadderData6
import Conjectures.Oeis.A237720Conjecture1.LadderData7
import Conjectures.Oeis.A237720Conjecture1.LadderData8
-- Apache-2.0. Adapted from @zhilizeng6648, A237720 conjecture 1,
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b780d194de040c48d0eb17d5c4599cc9d4f57716
-- Strengthened to avoid any one prescribed prime, for conjecture 2.

namespace Fish237

private lemma witness_from_ladder_step (rh : RiemannHypothesis) (z : ℕ) {n q qNext : ℕ}
    (hq : q.Prime) (hqr : q < Nat.sqrt (n - 2)) (hrqn : Nat.sqrt (n - 2) ≤ qNext)
    (hstep : A237720C1.LadderStep q qNext) :
    ∃ p q' : ℕ, p ≠ z ∧ p.Prime ∧ q'.Prime ∧ 2 * p ≤ n + 1 ∧ p + q' * q' ≤ n ∧ n < p + (q' + 1) * (q' + 1) := by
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
  obtain ⟨p, hp, hgt, hlt, hpz⟩ :=
    exists_prime_in_Ioo_of_int_step z rh hq3301 hxX hlog4 hst
  refine ⟨p, q, hpz, hp, hq, ?_, ?_, ?_⟩
  · have hqexp : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    have h2qq : 2 * q * q = 2 * (q * q) := by ring
    have hp_le : p + q * q ≤ n := by omega
    have hn_le : n ≤ (qNext + 1) * (qNext + 1) + 1 := by omega
    omega
  · have hqexp : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    omega
  · omega

theorem avoid (rh : RiemannHypothesis) (z n : ℕ) (hn : 10903206 ≤ n) :
    ∃ p q : ℕ, p ≠ z ∧ p.Prime ∧ q.Prime ∧ 2 * p ≤ n + 1 ∧ p + q * q ≤ n ∧ n < p + (q + 1) * (q + 1) := by
  set r := Nat.sqrt (n - 2)
  have hr_ge : 3302 ≤ r := by
    rw [Nat.le_sqrt]
    omega
  by_cases htail : 4000000000 ≤ r
  · exact tail_conj2 z rh htail
  have hladder : A237720C1.LadderCover 3301 4001316997 :=
    (((((((A237720C1.ladder1_cover.trans A237720C1.ladder2_cover).trans A237720C1.ladder3_cover).trans A237720C1.ladder4_cover).trans
      A237720C1.ladder5_cover).trans A237720C1.ladder6_cover).trans A237720C1.ladder7_cover).trans A237720C1.ladder8_cover)
  obtain ⟨q, qNext, hq, _, hqr, hrqn, hstep⟩ := hladder.2.2.2 r (by omega) (by omega)
  exact witness_from_ladder_step rh z hq hqr hrqn hstep


lemma avoid_p (rh : RiemannHypothesis) (z n : ℕ) (hn : 10903206 ≤ n) :
    ∃ p : ℕ, p ≠ z ∧ p.Prime ∧ (Nat.sqrt (n-p)).Prime ∧ 2*p ≤ n+1 := by
  obtain ⟨p,q,hz,hp,hq,h2p,hlo,hhi⟩ := avoid rh z n hn
  have hsqrt : Nat.sqrt (n - p) = q := by
    have hge : q ≤ Nat.sqrt (n - p) := Nat.le_sqrt.mpr (by omega)
    have hle : Nat.sqrt (n - p) ≤ q := by
      by_contra hgt
      have h1 : q + 1 ≤ Nat.sqrt (n - p) := by omega
      have h2 : (q + 1) * (q + 1) ≤ n - p := Nat.le_sqrt.mp h1
      omega
    omega
  exact ⟨p,hz,hp,hsqrt.symm ▸ hq,h2p⟩

theorem classification (rh : RiemannHypothesis) (n : ℕ) :
    ways n = 1 ↔ n = 6 ∨ n = 23 ∨ n = 24 ∨ (111 ≤ n ∧ n ≤ 120) := by
  by_cases hn : n < 121
  · exact low ⟨n, hn⟩
  suffices h : 2 ≤ ways n by omega
  by_cases hs : n < 10903206
  · obtain ⟨p,q,hnq,hp,hp',hpn,hq,hq',hqn⟩ := small n (by omega) hs
    exact two hnq hp hp' hpn hq hq' hqn
  obtain ⟨p,_,hp,hp',hpn⟩ := avoid_p rh 0 n (by omega)
  obtain ⟨q,hne,hq,hq',hqn⟩ := avoid_p rh p n (by omega)
  exact two hne.symm hp hp' hpn hq hq' hqn

end Fish237
