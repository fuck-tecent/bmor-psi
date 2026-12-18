import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveIteration
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Prices

/-! SPDX-License-Identifier: Apache-2.0
Adapted from Disc47 (Scope, Iteration, Prices, Mesh). The recursion here
uses the unweighted sum of the absolute errors at each sieve level. -/
open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace Disc35
namespace Sieve
open Prices

def cost (P : Sheet) (q : Bool) (i : ℕ) : ℝ := (P q i : ℝ) / 10000000000

def given (P : Sheet) (q : Bool) (i : ℕ) : ℝ := (debt P q i : ℝ) / 10000000000

def dir (q : Bool) : ℝ := bif q then 1 else -1

def levelAt (i : ℕ) : ℝ := ((i:ℝ)+100) / 100

def shrinkAt (i : ℕ) : ℝ := ((i:ℝ)+100) / ((i:ℝ)+101)

variable {P : Sheet} {k i : ℕ} {q : Bool} {f : Idl → ℝ}

lemma dir_rev (q : Bool) : dir (!q) = -dir q := by cases q <;> norm_num [dir]
lemma dir_le (q : Bool) : |dir q| ≤ 1 := by cases q <;> norm_num [dir]
lemma cost_pos (P : Sheet) (q : Bool) (i : ℕ) : 0 ≤ cost P q i := by unfold cost; positivity
lemma given_pos (P : Sheet) (q : Bool) (i : ℕ) : 0 ≤ given P q i := by unfold given; positivity

def Quote (f : Idl → ℝ) (P : Sheet) (B : ℝ) (q : Bool) (i : ℕ) : Prop :=
  (q = false ∧ cost P q i = 1) ∨
    ((q = true ∨ 100 ≤ i) ∧ Rate f B (shrinkAt i) (cost P q (i+1)) (given P q i) (cost P q i))

end Sieve
open Sieve Prices

theorem quote_of_row {f : Idl → ℝ} {k i : ℕ} {P : Sheet} {q : Bool}
    (h : Dimension f k) (hv : verifyRow k P q i = true) :
    ∀ᶠ B in atTop, Quote f P B q i := by
  simp only [verifyRow,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,
    Nat.blt_eq,Nat.ble_eq] at hv
  rcases hv with ⟨hq,he⟩|⟨hq,he⟩
  · exact Eventually.of_forall fun _ => Or.inl ⟨by simpa using hq,by norm_num [cost,he]⟩
  have hap : 0 < shrinkAt i := by unfold shrinkAt; positivity
  have hal : shrinkAt i < 1 :=
    (div_lt_one (by positivity : 0 < (i:ℝ)+101)).mpr (by linarith)
  have hc : ((i:ℝ)+101)^k * (↑(P q (i+1)) + ↑(debt P q i) : ℝ) <
      ((i:ℝ)+100)^k * (↑(P q i) + ↑(debt P q i) : ℝ) := by exact_mod_cast he
  have hr : (1/shrinkAt i)^k * (cost P q (i+1) + given P q i) <
      cost P q i + given P q i := by
    rw [shrinkAt,one_div,inv_div,div_pow,cost,given,cost,← add_div,← add_div,
      ← mul_div_assoc,div_lt_div_iff_of_pos_right (by norm_num),div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity),mul_comm _ (((i:ℝ)+100)^k)]
    exact hc
  exact (rate_eventual h hap hal hr).mono fun _ hb => Or.inr ⟨hq,hb⟩

end Disc35
end
