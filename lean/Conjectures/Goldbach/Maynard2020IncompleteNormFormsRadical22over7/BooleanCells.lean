import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SimplexBound
import Mathlib.Data.Nat.Bitwise

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

/- The cutoff on a subset is encoded as a Boolean. In a terminal cell
we either use a bound independent of this function or evaluate the signed
subset sums. No assumption on the numerical value of a cutoff is needed
for the alternating sums themselves. -/

def nbits (m k : ℕ) : ℕ := addN m fun j => if k.testBit j then 1 else 0

def portion (m : ℕ) (L : ℕ → Bool) (k parity : ℕ) :=
  addN (2^m) fun i => if L i && (i &&& k == i) && (Nat.mod (nbits m i) 2 == parity)
    then 1 else 0

def fullMask (m : ℕ) := 2^m - 1

def debit (m : ℕ) (L : ℕ → Bool) (k : ℕ) :=
  if (!L k) && (!L ((fullMask m) ^^^ k)) && decide (4 ≤ nbits m k) &&
      allN m (fun i => !(k.testBit i) || L (2^i)) then
    portion m L k 0 - portion m L k 1
  else 0

def tally (m : ℕ) (L : ℕ → Bool) : ℕ :=
  let c := addN (2^m) (debit m L)
  if Nat.mod m 2 == 1 then c + portion m L (fullMask m) 1 - portion m L (fullMask m) 0
  else c

def rough (m : ℕ) := 3^m + 2^m

def branchRow (k : ℕ) (lo : Bool) : Row :=
  ⟨fun i => if k.testBit i == lo then 0 else 1, if lo then whole-70003 else 79998⟩

def marks (m l h : ℕ) (L : ℕ → Bool) :=
  ∀ j < 2^m, (Nat.testBit l j = true → L j = true) ∧
    (Nat.testBit h j = true → L j = false)

def filled (m l h : ℕ) := allN (2^m) fun j => Nat.testBit l j || Nat.testBit h j

def fixedLoss (m l h z : ℕ) :=
  decide (rough m ≤ z) || (filled m l h && decide (tally m (Nat.testBit l) ≤ z))

def admissible (x : Fin m → ℕ) (y : ℝ) (l h : ℕ) :=
  ∃ L : ℕ → Bool, marks m l h L ∧ (∀ j < 2^m, accepts (branchRow j (L j)) x) ∧
    ∀ z : ℕ, (rough m ≤ z ∨ ∀ w : ℕ, (∀ j < 2^m, L j = Nat.testBit w j) → tally m (Nat.testBit w) ≤ z) →
      y * ((∏ i, x i:ℕ):ℝ) ≤ ((z*10000*stepCount:ℕ):ℝ)

theorem tally_congr {L K : ℕ → Bool} (h : ∀ j < 2^m, L j = K j) :
    tally m L = tally m K := by
  have e (k r : ℕ) : portion m L k r = portion m K k r := by
    rw [portion,portion,addN_spec,addN_spec]
    exact sum_congr rfl fun j _ => by simp only [h j j.isLt]
  have he : addN (2^m) (debit m L) = addN (2^m) (debit m K) := by
    rw [addN_spec,addN_spec]
    refine sum_congr rfl fun j _ => ?_
    have hf : fullMask m < 2^m := Nat.sub_lt (by positivity) (by decide)
    have hg : fullMask m ^^^ j.val < 2^m := Nat.xor_lt_two_pow hf j.isLt
    have ha (n : ℕ) (hn : n ≤ m) :
        allN n (fun i => !(j.val.testBit i) || L (2^i)) =
        allN n (fun i => !(j.val.testBit i) || K (2^i)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [allN,allN,ih (by omega), h _ (Nat.pow_lt_pow_right (by decide : 1<2) hn)]
    simp only [debit,h j j.isLt,h _ hg,e,ha m le_rfl]
  simp only [tally,he,e]

theorem bounded_cell {x : Fin m → ℕ} {y : ℝ} {l h z : ℕ}
    (hx : admissible x y l h) (hc : fixedLoss m l h z = true) :
    y * ((∏ i, x i:ℕ):ℝ) ≤ ((z*10000*stepCount:ℕ):ℝ) := by
  obtain ⟨L,hm,_,he⟩ := hx
  apply he
  simp only [fixedLoss,Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc|⟨hf,ht⟩
  · exact Or.inl hc
  right
  intro w hw
  have h : ∀ j < 2^m, Nat.testBit w j = Nat.testBit l j := by
    intro j hj
    rw [← hw j hj]
    have e := allN_spec hf ⟨j,hj⟩
    change (Nat.testBit l j || Nat.testBit h j) = true at e
    cases hl : Nat.testBit l j
    · rw [hl,Bool.false_or] at e
      exact (hm j hj).2 e
    · exact (hm j hj).1 hl
  exact (tally_congr h).le.trans ht

end
end RadicalSieve.Mesh
