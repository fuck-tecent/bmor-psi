import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fin.VecNotation

namespace BinaryDerivative

variable (b : List ℕ → ℕ → ZMod 2)
  (hz : ∀ s, b s 0 = 0)
  (hs : ∀ s i, b s (i + 1) =
    (if (i + 1) ∈ s then ((i + 1 : ℕ) : ZMod 2) else 0) +
    s.foldl (fun acc k => if 0 < k ∧ k ≤ i + 1 then acc + b s (i + 1 - k) else acc) 0)

include hz hs

lemma first (i : ℕ) (hi : 1 ≤ i) : b [1] i = 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [hs]
    by_cases h : i = 0
    · subst i; simp [hz]
    · simp [h,ih (by omega)]

lemma third (i : ℕ) (hi : 1 ≤ i) : b [3] i = if 3 ∣ i then 1 else 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [hs]
    by_cases h : r + 1 < 3
    · have hh : ¬3 ∣ r+1 := by omega
      simp [hh,show r+1 ≠ 3 by omega,show ¬3 ≤ r+1 by omega]
    by_cases he : r + 1 = 3
    · have : r = 2 := by omega
      subst r
      simp [hz]
      decide
    have hm : 3 ∣ r - 2 ↔ 3 ∣ r+1 := by omega
    simp [he,show 3 ≤ r+1 by omega, ih (r-2) (by omega) (by omega),hm]

lemma shifted (m i : ℕ) (hm : 2 ≤ m) (hi : 1 ≤ i) (hu : i < 2*m) :
    b [1,m] i = if m ≤ i then 1 + (i : ZMod 2) else 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [hs]
    by_cases hr : r = 0
    · subst r
      simp [hz,show ¬m ≤ 1 by omega,show 1 ≠ m by omega]
    have prev := ih r (by omega) (by omega) (by omega)
    by_cases hl : r+1 < m
    · simp [hr,show ¬m ≤ r+1 by omega,show ¬m ≤ r by omega,
        show r+1 ≠ m by omega,prev]
    by_cases he : r+1 = m
    · subst m
      simp [hr,hz,prev,add_comm]
    have tail := ih (r+1-m) (by omega) (by omega) (by omega)
    simp [hr,he,prev,tail,show ¬m ≤ r+1-m by omega,show m ≤ r by omega,
      show m ≤ r+1 by omega,add_assoc]
    omega

end BinaryDerivative

theorem Conjectures.Erdos.Beal16AurifeuilleanLogderivAndSteinberg2adic : (
let IsPrimitiveBealSolution : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → Prop :=
  fun r q p x y z => x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Int.gcd x y = 1 ∧ Int.gcd x z = 1 ∧ Int.gcd y z = 1 ∧ x ^ r + y ^ q = z ^ p
∀ (logDerivCoeff : List ℕ → ℕ → ZMod 2)
  (hld0 : ∀ supp : List ℕ, logDerivCoeff supp 0 = 0)
  (hldS : ∀ (supp : List ℕ) (i : ℕ),
    logDerivCoeff supp (i + 1) =
      (if (i + 1) ∈ supp then ((i + 1 : ℕ) : ZMod 2) else 0) +
      supp.foldl (fun acc k => if 0 < k ∧ k ≤ i + 1 then acc + logDerivCoeff supp (i + 1 - k) else acc) 0)
  (classNum : ℕ → ℕ) (Hmat : ℕ → Fin 4 → Fin 3 → ZMod 2),
  let AurifSteinberg : Prop :=
    ∀ p : ℕ, Nat.Prime p → 7 ≤ p →
      2 ^ (p - 1) % (p ^ 2) ≠ 1 →
      Odd (classNum p) →
      orderOf (5 : ZMod p) = p - 1 →
      (let a : ZMod 2 := (((p - 1) / 2 : ℕ) : ZMod 2)
       let lvec : Fin 4 → ZMod 2 := ![a, a, a, 1 - a]
       ∀ k : Fin 3, (∃ i : Fin 4, Hmat p i k ≠ 0) ∧ (∃ i : Fin 4, Hmat p i k ≠ lvec i)) →
      ∀ a b c : ℤ, ¬ IsPrimitiveBealSolution 5 5 p a b c
  ((∀ p : ℕ, Nat.Prime p → 7 ≤ p →
      (∀ i : ℕ, 1 ≤ i → i < p → logDerivCoeff [1] i = 1) ∧
      (∀ i : ℕ, 1 ≤ i → i < p → logDerivCoeff [3] i = if 3 ∣ i then 1 else 0)) → AurifSteinberg) →
  (∀ p : ℕ, Nat.Prime p → 7 ≤ p →
    (∀ i : ℕ, 1 ≤ i → i < p → logDerivCoeff [1] i = 1) ∧
    (∀ i : ℕ, 1 ≤ i → i < p → logDerivCoeff [3] i = if 3 ∣ i then 1 else 0) ∧
    (let m := (p + 1) / 2
     ∀ i : ℕ, 1 ≤ i → i < p → i % 2 = 1 →
       logDerivCoeff [1] i + logDerivCoeff [1, m] i = if m ≤ i then 1 else 0)) ∧
  AurifSteinberg) := by
  dsimp only
  intro b hz hs classNum Hmat bridge
  have hu (i : ℕ) (h : 1 ≤ i) := BinaryDerivative.first b hz hs i h
  have ht (i : ℕ) (h : 1 ≤ i) := BinaryDerivative.third b hz hs i h
  refine ⟨?_,bridge (fun _ _ _ => ⟨fun i h _ => hu i h,fun i h _ => ht i h⟩)⟩
  intro p hp h7
  refine ⟨fun i h _ => hu i h,fun i h _ => ht i h,?_⟩
  intro i hi hil ho
  have he : (i : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod i 2, ho, Nat.cast_one]
  have hu2 := (hp.eq_two_or_odd.resolve_left (by omega))
  rw [hu i hi, BinaryDerivative.shifted b hz hs ((p+1)/2) i (by omega) hi (by omega),he]
  split <;> decide
