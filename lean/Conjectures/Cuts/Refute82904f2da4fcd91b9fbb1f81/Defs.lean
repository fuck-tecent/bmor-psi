import Mathlib

/-!
Core definitions for the refutation of L-triangle-log-saving-la5.
-/

namespace RefuteLa5

open Finset

def H (M : ℕ) : ℕ := 2 ^ M
def Nval (M : ℕ) : ℕ := 4 * H M
def G (M : ℕ) : Finset ℕ := Finset.range (H M)
def nval (M x : ℕ) : ℕ := Nval M / 2 + 2 * x + 1
def Dset (M : ℕ) : Finset ℕ := (Finset.range M).image (fun i => 2 ^ i : ℕ → ℕ)
def Eset (M : ℕ) : Finset ℕ :=
  (G M).filter fun x => Nval M < (nval M x).minFac ^ 7 ∧ ¬ (nval M x).Prime

noncomputable def fc (Hval : ℕ) (A : Finset ℕ) (k : ℕ) : ℂ :=
  (∑ x ∈ A, Complex.exp (-2 * Real.pi * Complex.I * k * x / Hval)) / (A.card : ℂ)

noncomputable def Jset (M : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun k => k ≠ 0 ∧ ‖fc (H M) (Dset M) k‖ ≤ (9 : ℝ) / 10
  (G M).filter fun k => k ≠ 0 ∧ ‖fc (H M) (Dset M) k‖ ≤ (9 : ℝ) / 10

noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

noncomputable def dft (Hval : ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  (∑ x ∈ Finset.range Hval, f x * eC ((k : ℝ) * x / Hval)) / (Hval : ℂ)

def unitsQ (q : ℕ) : Finset ℕ := (Finset.range q).filter fun a => Nat.Coprime a q

noncomputable def band (Hval q a L : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun k => |(k : ℝ) - (a : ℝ) * Hval / q| ≤ (L : ℝ)
  (Finset.range Hval).filter fun k => |(k : ℝ) - (a : ℝ) * Hval / q| ≤ (L : ℝ)

noncomputable def bandQ (Hval q L : ℕ) : Finset ℕ :=
  (unitsQ q).biUnion fun a => band Hval q a L

lemma H_pos (M : ℕ) : 0 < H M := by unfold H; positivity
lemma H_real_pos (M : ℕ) : 0 < (H M : ℝ) := by exact_mod_cast H_pos M
lemma Nval_eq (M : ℕ) : Nval M = 2 ^ (M + 2) := by unfold Nval H; ring
lemma nval_eq (M x : ℕ) : nval M x = 2 * H M + 2 * x + 1 := by unfold nval Nval; omega

lemma card_unitsQ (q : ℕ) : (unitsQ q).card = q.totient := by
  unfold unitsQ
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp [Nat.coprime_comm]

end RefuteLa5
