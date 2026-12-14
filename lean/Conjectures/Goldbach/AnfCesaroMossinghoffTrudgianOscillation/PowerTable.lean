import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.AtomFull
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FactorCore

/-!
Tables shared by all the evaluations of the accelerated series.

Every table entry is checked. A six-bit digit either points to a direct
factor or calls for direct evaluation at the index itself. In the latter
case the two numbers stored are checked against the logarithm algorithm
and the two squaring inequalities for the reciprocal square root.
-/
namespace CesOsc
open Fixed

structure PowerTable (k : ℕ) where
  size : ℕ
  digits : ℕ
  halfPi : ℕ
  data : ℕ → Pair

namespace PowerTable

variable {k : ℕ} (p : PowerTable k)

def factor (j : ℕ) : ℕ := Nat.land (Nat.shiftRight p.digits (Nat.mul 6 j)) 63

def entry (j : ℕ) : Bool :=
  let d := p.factor j
  if d = 0 then
    Nat.beq (p.data j).1 (primeLog k j) && sqrtCheck k j (p.data j).2
  else
    Nat.ble 2 d && Nat.beq (Nat.mod j d) 0 && Nat.beq (p.factor d) 0

def scan (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => scan lo n && p.entry (lo + n + 1)

def Block (lo hi : ℕ) : Prop := ∀ j, lo < j → j ≤ hi → p.entry j = true

theorem scan_block (lo n : ℕ) (h : p.scan lo n = true) : p.Block lo (lo + n) := by
  induction n with
  | zero => intro j hj hle; omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j hj hle
    rcases le_or_gt j (lo+n) with h'|h'
    · exact ih h.1 j hj h'
    · have hj' : j = lo+n+1 := by omega
      exact hj' ▸ h.2

theorem join {a b c : ℕ} (h : p.Block a b) (g : p.Block b c) : p.Block a c := by
  intro j hj hle
  rcases le_or_gt j b with hjb|hjb
  · exact h _ hj hjb
  · exact g _ hjb hle

def Valid : Prop :=
  512 ≤ k ∧ p.size ≤ 4096 ∧ p.halfPi = pihalf k ∧ p.Block 0 p.size

def direct (m j : ℕ) : Pair :=
  atom k p.halfPi m (p.data j).1 (p.data j).2

def powers (m : ℕ) : ℕ → Pair := factorLoop k p.factor (p.direct m) 12

theorem factors (hp : p.Valid) {n : ℕ} (hn : n ≤ p.size) : ValidFactors p.factor n := by
  intro j hj hj'
  have h := hp.2.2.2 j hj (hj'.trans hn)
  by_cases hd : p.factor j = 0
  · exact Or.inl hd
  · simp only [entry, hd, ite_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    exact Or.inr ⟨h.1.1, Nat.dvd_of_mod_eq_zero h.1.2, h.2⟩

theorem bound (hp : p.Valid) {n m : ℕ} (hn : 1 ≤ n) (hsize : n ≤ p.size)
    (hm : (m : ℝ) / S k ≤ 1601) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) :
    ‖(j : ℂ) ^ (-rho ((m : ℝ) / S k)) - cv k (S k) (p.powers m j)‖ ≤
      (2 : ℝ)^290 / S k := by
  refine factorLoop_bound hp.1 hn (hsize.trans hp.2.1) (p.factors hp hsize) ?_ j hj hj'
  intro i hi hi' hd
  have h := hp.2.2.2 i hi (hi'.trans hsize)
  simp only [entry, hd, ite_true, Bool.and_eq_true, Nat.beq_eq] at h
  rw [direct, hp.2.2.1, h.1]
  exact atom_pihalf_primeLog_bound hp.1 hi (hi'.trans (hsize.trans hp.2.1)) hm h.2

end PowerTable
end CesOsc
