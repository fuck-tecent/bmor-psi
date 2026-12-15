import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
open Finset
def C (m a : ℕ) := ((range m).filter (fun x => (x^3+a*x+262160) % m = a % m)).card
def b (m : ℕ) := if m = 5 then 2 else if m = 7 then 6 else if m = 11 then 9 else 4
def L : Finset ℕ := {5,7,11,13}
lemma red (m p : ℕ) : C m (p % m) = C m p := by
  unfold C
  simp only [Nat.mod_mod,Nat.mod_mul_mod,Nat.add_mod]
lemma cls : ∀ m ∈ L, ∀ a : Fin m, a.val ≠ 0 → a.val ≠ 262160 % m →
    C m a.val = C m (b m) → a.val = b m := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma crt : ∀ t : Fin 5005, t.val % 5 = 2 → t.val % 7 = 6 → t.val % 11 = 9 → t.val % 13 = 4 → t.val = 1252 := by decide +kernel
set_option maxRecDepth 8192 in
lemma no : ∀ t : Fin 53, Nat.Coprime (1252+5005*t.val) (Nat.factorial 520) →
    ¬ Nat.Coprime (262160-(1252+5005*t.val)) (Nat.factorial 520) := by decide +kernel
lemma cop {p : ℕ} (h : p.Prime) (hp : 520 < p) : Nat.Coprime p (Nat.factorial 520) :=
  h.coprime_iff_not_dvd.mpr (fun e => (Nat.not_le.mpr hp) ((Nat.Prime.dvd_factorial h).mp e))
theorem Conjectures.Cuts.Refute0c74094b46ed3bd26a901a48 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n + 1
      let R := fun i p : ℕ => k < p ∧ p+k < n ∧ Nat.Prime p ∧ Nat.Prime (n+6*i-p)
      let L := ({5,7,11,13} : Finset ℕ)
      let C := fun m a : ℕ =>
        ((Finset.range m).filter (fun x => (x^3+a*x+n) % m = a % m)).card
      ∀ b : ℕ → ℕ, (∀ m ∈ L, 0 < b m ∧ b m < m ∧ b m ≠ n % m) →
        ∃ p : ℕ, R 0 p ∧ ∀ m ∈ L, C m p = C m (b m)) := by

  intro H
  obtain ⟨p,⟨l,u,h,g⟩,e⟩ := H 262160 (by decide) ⟨131080,rfl⟩ b (by decide +kernel)
  change 19 < p at l
  change p+19 < 262160 at u
  change Nat.Prime (262160-p) at g
  have a (m : ℕ) (hm : m ∈ L) (d : m ∣ 5005) : p % 5005 % m = b m := by
    have w : 1 < m ∧ m ≤ 13 := by simp [L] at hm;rcases hm with rfl|rfl|rfl|rfl <;> decide
    rw [Nat.mod_mod_of_dvd p d]
    refine cls m hm ⟨p % m,Nat.mod_lt _ (by omega)⟩ ?_ ?_ ?_
    · intro z
      have := h.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero z)
      omega
    · intro z
      have := g.eq_one_or_self_of_dvd m ((Nat.modEq_iff_dvd' (show p ≤ 262160 by omega)).mp z)
      omega
    · exact (red m p).trans (e m hm)
  have r : p % 5005 = 1252 := crt ⟨p % 5005,Nat.mod_lt _ (by decide)⟩
    (a 5 (by decide) (by decide)) (a 7 (by decide) (by decide))
    (a 11 (by decide) (by decide)) (a 13 (by decide) (by decide))
  have z := no ⟨p/5005,by omega⟩
  dsimp only at z
  rw [show 1252+5005*(p/5005)=p by omega] at z
  exact z (cop h (by omega)) (cop g (by omega))
