import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.ArcMask
open Finset
namespace TF

private lemma bitAdd (a b i : ℕ) (h : ∀ j, a.testBit j = true → b.testBit j = true → False) :
    (a+b).testBit i = true ↔ a.testBit i = true ∨ b.testBit i = true := by
  have hz : a % 2 ≠ 1 ∨ b % 2 ≠ 1 := by
    by_cases e : a % 2 = 1
    · exact Or.inr fun p => h 0 (by simp [e]) (by simp [p])
    exact Or.inl e
  induction i generalizing a b with
  | zero => simp only [Nat.testBit_zero, decide_eq_true_eq]; omega
  | succ i ih =>
    have e : (a+b)/2 = a/2 + b/2 := by omega
    have hs (j : ℕ) := h (j+1)
    simp only [Nat.testBit_succ] at hs
    rw [Nat.testBit_succ, e, Nat.testBit_succ, Nat.testBit_succ]
    apply ih _ _ hs
    by_cases e : (a / 2) % 2 = 1
    · exact Or.inr fun p => hs 0 (by simp [e]) (by simp [p])
    exact Or.inl e

lemma maskBit (A : Finset (ZMod 401)) (i : ℕ) :
    (mask A).testBit i = true ↔ ∃ x ∈ A, 10*x.val = i := by
  induction A using Finset.induction_on generalizing i with
  | empty => simp [mask]
  | @insert x A hx ih =>
    have e : mask (insert x A) = 2^(10*x.val) + mask A := by
      unfold mask
      rw [sum_insert hx, pow_mul]; rfl
    rw [e, bitAdd, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    · simp only [mem_insert]; aesop
    · intro j hj h
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
      obtain ⟨y,hy,he⟩ := (ih j).mp h
      have eq : x = y := ZMod.val_injective 401 (by omega)
      exact hx (eq.symm ▸ hy)

lemma maskUnion (A B : Finset (ZMod 401)) : mask (A ∪ B) = mask A ||| mask B := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, maskBit, maskBit, maskBit]
  simp only [mem_union]
  aesop

lemma maskInter (A B : Finset (ZMod 401)) : mask (A ∩ B) = mask A &&& mask B := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, maskBit, maskBit, maskBit]
  simp only [mem_inter]
  constructor
  · rintro ⟨x,⟨ha,hb⟩,he⟩
    exact ⟨⟨x,ha,he⟩,x,hb,he⟩
  · rintro ⟨⟨x,ha,he⟩,y,hb,hf⟩
    have eq : x = y := ZMod.val_injective 401 (by omega)
    exact ⟨x,⟨ha,eq.symm ▸ hb⟩,he⟩
end TF
