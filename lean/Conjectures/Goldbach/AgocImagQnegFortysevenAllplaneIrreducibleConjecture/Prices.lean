import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Iteration
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Ledger

open Finset Filter Topology
noncomputable section
namespace Disc47
open NumberField Real
open scoped Classical nonZeroDivisors

namespace Sieve
open Mine41 Residues


/- Positive entries bound normalized errors, in units of one part
in ten billion. The false and true rows price the lower and upper
estimates respectively. Index i corresponds to level 1 + i/100.
The lower estimate may fall back on positivity at any index. -/

abbrev Sheet := Bool → ℕ → ℕ

def debt (P : Sheet) (q : Bool) (i : ℕ) : ℕ :=
  bif Nat.blt i 100 then 10000000000 else P (!q) (i-100)

def verifyRow (k : ℕ) (P : Sheet) (q : Bool) (i : ℕ) : Bool :=
  ( (!q) && Nat.beq (P q i) 10000000000 ) ||
  ( (q || Nat.ble 100 i) &&
    Nat.blt ((i+101)^k * (P q (i+1) + debt P q i))
      ((i+100)^k * (P q i + debt P q i)) )

open SieveCertificate

structure ValidPrice (k : ℕ) (P : Sheet) : Prop where
  upper : everyBelow (verifyRow k P true) 1100 = true
  lower : everyBelow (verifyRow k P false) 1100 = true
  tip : P false 1100 = 200000 ∧ P true 1100 = 200000
  back : P false 1000 ≤ 400000 ∧ P true 1000 ≤ 400000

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

lemma ValidPrice.quote (h : Dimension f k) (v : ValidPrice k P) (hi : i < 1100) (q : Bool) :
    ∀ᶠ B in atTop, Quote f P B q i := by
  have hv : verifyRow k P q i = true := by
    cases q
    · exact everyBelow_spec v.lower i hi
    exact everyBelow_spec v.upper i hi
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

end Sieve
end Disc47
end
