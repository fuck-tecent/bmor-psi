import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace Fermat57.Septic
def candidates : List ℕ := [2,3,5,7,11,13,17,19,23,31,37,41,47,53,59,61,67,73,79,83,89]
def rootOf : ℕ → ℕ
  | 2 => 0
  | 3 => 5
  | 5 => 3
  | 7 => 2
  | 11 => 8
  | 13 => 11
  | 17 => 9
  | 19 => 3
  | 23 => 3
  | 31 => 8
  | 37 => 22
  | 41 => 8
  | 47 => 37
  | 53 => 14
  | 59 => 11
  | 61 => 43
  | 67 => 13
  | 73 => 16
  | 79 => 13
  | 83 => 19
  | 89 => 78
  | _ => 0

private def invExponent : ℕ → ℕ
  | 3 => 1
  | 5 => 3
  | 7 => 1
  | 11 => 3
  | 13 => 7
  | 17 => 7
  | 19 => 13
  | 23 => 19
  | 31 => 13
  | 37 => 31
  | 41 => 23
  | 47 => 33
  | 53 => 15
  | 59 => 25
  | 61 => 43
  | 67 => 19
  | 73 => 31
  | 79 => 67
  | 83 => 47
  | 89 => 63
  | 9 => 7
  | 27 => 15
  | 81 => 23
  | 25 => 7
  | 49 => 7
  | _ => 0

private theorem inspectSmall : ∀ (i : Fin 93) (j : Fin 7),
    let p := i.val
    let q := p ^ j.val
    let d := invExponent q
    p.Prime → 1 ≤ j.val → q ≤ 92 → p = 2 ∨
      (p ∈ candidates ∧ 7*d=1+(q-1)*((7*d-1)/(q-1)) ∧
        (2^d) % p = (rootOf p) % p) ∨
      (7*((q-1)/7) = q-1 ∧ (2^((q-1)/7)) % p ≠ 1 % p) := by
  decide +kernel

theorem smallRoot {F : Type*} [Field F] [Fintype F] {p f : ℕ}
    (hp : p.Prime) [CharP F p] (hcard : Fintype.card F = p^f) (hp' : p ≤ 92)
    (hpf : p^f ≤ 92) {x : F} (hx : x^7=2) :
    p ∈ candidates ∧ x = rootOf p := by
  have hf : 1 ≤ f := by
    by_contra! he
    have hc := Fintype.one_lt_card (α := F)
    rw [hcard, show f = 0 by omega, pow_zero] at hc
    omega
  have hf' : f < 7 := by
    by_contra! he
    have h₂ : 2^7 ≤ p^f := (Nat.pow_le_pow_left hp.two_le 7).trans
      (Nat.pow_le_pow_right hp.pos he)
    omega
  by_cases ht : p = 2
  · subst p
    have h₀ : (2:F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
    exact ⟨by decide, by simpa [rootOf] using eq_zero_of_pow_eq_zero (hx.trans h₀)⟩
  have hnx : x ≠ 0 := by
    intro h
    have hz : ((2:ℕ):F) = 0 := by simpa [h] using hx.symm
    exact ht (by have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p _).mp hz)
                 have := hp.two_le
                 omega)
  have hz := FiniteField.pow_card_sub_one_eq_one x hnx
  rw [hcard] at hz
  have h := inspectSmall ⟨p, by omega⟩ ⟨f, hf'⟩ hp hf hpf
  dsimp only at h
  rcases h with h | ⟨hmem,he,hr⟩ | ⟨he,hr⟩
  · exact (ht h).elim
  · refine ⟨hmem, ?_⟩
    have hv := (CharP.cast_eq_iff_mod_eq F p).mpr hr
    rw [Nat.cast_pow, Nat.cast_ofNat, ← hx, ← pow_mul, he, pow_add, pow_one,
      pow_mul, hz, one_pow, mul_one] at hv
    exact hv
  · apply False.elim
    apply hr
    apply (CharP.cast_eq_iff_mod_eq F p).mp
    rw [Nat.cast_pow, Nat.cast_ofNat, ← hx, ← pow_mul, he, hz, Nat.cast_one]

end Fermat57.Septic
