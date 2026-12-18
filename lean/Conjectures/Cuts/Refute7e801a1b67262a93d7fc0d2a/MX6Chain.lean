import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped ComplexConjugate

namespace AR.MX6

def rootNumerator : List ℂ → ℂ → ℂ
  | [], _ => 1
  | a :: l, z => (z-a)*rootNumerator l z

def rootDenominator : List ℂ → ℂ → ℂ
  | [], _ => 1
  | a :: l, z => (1-conj a*z)*rootDenominator l z

def rootMove (f g : ℂ → ℂ) : Prop :=
  ∃ a : ℂ, ‖a‖ < 1 ∧ ∀ z, (z-a)*g z = (1-conj a*z)*f z

theorem chain_factorization (k : ℕ) (f : ℕ → ℂ → ℂ)
    (h : ∀ j < k, rootMove (f j) (f (j+1)) ∨ rootMove (f (j+1)) (f j)) :
    ∃ l r : List ℂ, l.length+r.length=k ∧
      (∀ a ∈ l, ‖a‖ < 1) ∧ (∀ a ∈ r, ‖a‖ < 1) ∧
      ∀ z, rootDenominator l z * rootNumerator r z * f 0 z =
        rootNumerator l z * rootDenominator r z * f k z := by
  induction k with
  | zero =>
    refine ⟨[], [], rfl, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [rootNumerator, rootDenominator]
  | succ k ih =>
    obtain ⟨l, r, hlen, hl, hr, hid⟩ := ih (fun j hj => h j (by omega))
    rcases h k (by omega) with hf | hb
    · obtain ⟨a, ha, hm⟩ := hf
      refine ⟨a::l, r, by simp only [List.length_cons]; omega, ?_, hr, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hl b hb
      · intro z
        dsimp [rootDenominator, rootNumerator]
        calc
          _ = (1-conj a*z)*(rootDenominator l z*rootNumerator r z*f 0 z) := by ring
          _ = (1-conj a*z)*(rootNumerator l z*rootDenominator r z*f k z) := by rw [hid]
          _ = rootNumerator l z*rootDenominator r z*((1-conj a*z)*f k z) := by ring
          _ = rootNumerator l z*rootDenominator r z*((z-a)*f (k+1) z) := by rw [← hm]
          _ = _ := by ring
    · obtain ⟨a, ha, hm⟩ := hb
      refine ⟨l, a::r, by simp only [List.length_cons]; omega, hl, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hr b hb
      · intro z
        dsimp [rootDenominator, rootNumerator]
        calc
          _ = (z-a)*(rootDenominator l z*rootNumerator r z*f 0 z) := by ring
          _ = (z-a)*(rootNumerator l z*rootDenominator r z*f k z) := by rw [hid]
          _ = rootNumerator l z*rootDenominator r z*((z-a)*f k z) := by ring
          _ = rootNumerator l z*rootDenominator r z*((1-conj a*z)*f (k+1) z) := by rw [hm]
          _ = _ := by ring

theorem denominator_ne_zero (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ < 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : rootDenominator l z ≠ 0 := by
  induction l with
  | nil => simp [rootDenominator]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ b ∈ l, ‖b‖ < 1 := fun b hb => hl b (by simp [hb])
    have hab : ‖conj a*z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc
        _ ≤ ‖a‖*1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ < 1 := by simpa using ha
    have hne : 1-conj a*z ≠ 0 := by
      intro hh
      have he := sub_eq_zero.mp hh
      rw [← he, norm_one] at hab
      exact (lt_irrefl _ hab)
    exact mul_ne_zero hne (ih ht)


end AR.MX6
