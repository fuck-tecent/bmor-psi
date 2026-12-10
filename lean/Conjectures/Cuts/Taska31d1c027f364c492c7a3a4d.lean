import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Rough9
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Rough19
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv0
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv1
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv2
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv3
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv4
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv5
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv6
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv7
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv8
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv9
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv10
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Conv11

open TA31D

private theorem rough_join_eq : TA31D.Rough9.stEnd = TA31D.Rough10.st_0 :=
  state6Eq_eq (by decide +kernel)

private theorem all_rough : RoughRange 0 nBlk := by
  have h0 := TA31D.Rough9.ok
  have h1_st : State6At (15952 * blockLen) TA31D.Rough10.st_0 :=
    rough_join_eq ▸ h0.1
  have h1 := TA31D.Rough19.ok h1_st
  exact roughRange_join h0.2 h1.2

private theorem clsQ_cases (c : ℕ) (hc : c < 924) :
    clsQ c = 73 ∨ clsQ c = 71 ∨ clsQ c = 67 ∨ clsQ c = 61 ∨ clsQ c = 59 ∨ clsQ c = 53 ∨ clsQ c = 103 ∨ clsQ c = 101 ∨ clsQ c = 97 ∨ clsQ c = 89 ∨ clsQ c = 83 ∨ clsQ c = 79 := by
  unfold clsQ; split_ifs <;> simp

private theorem all_knots : ∀ c < 924, ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i := by
  intro c hc i hiF hiL
  rcases clsQ_cases c hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact TA31D.Conv0.ok c hc h0 i hiF hiL
  · exact TA31D.Conv1.ok c hc h1 i hiF hiL
  · exact TA31D.Conv2.ok c hc h2 i hiF hiL
  · exact TA31D.Conv3.ok c hc h3 i hiF hiL
  · exact TA31D.Conv4.ok c hc h4 i hiF hiL
  · exact TA31D.Conv5.ok c hc h5 i hiF hiL
  · exact TA31D.Conv6.ok c hc h6 i hiF hiL
  · exact TA31D.Conv7.ok c hc h7 i hiF hiL
  · exact TA31D.Conv8.ok c hc h8 i hiF hiL
  · exact TA31D.Conv9.ok c hc h9 i hiF hiL
  · exact TA31D.Conv10.ok c hc h10 i hiF hiL
  · exact TA31D.Conv11.ok c hc h11 i hiF hiL

theorem Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro x1 x2 x3 h3 h105 hodd hp hlt hcop hlo h12 hhi
  by_cases h52 : x1 ≤ 52
  · have hf := Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473 x1 x2 x3 h3 h52 hodd hp hlt hcop hlo hhi
    have hlog : 0 ≤ Real.log (x3 : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ (10 : ℕ) ^ (10 : ℕ)) hlo))
    linarith
  · exact final_from_gt52 all_rough all_knots x1 x2 x3 (by omega) h105 hodd hp hlt hcop hlo h12 hhi
