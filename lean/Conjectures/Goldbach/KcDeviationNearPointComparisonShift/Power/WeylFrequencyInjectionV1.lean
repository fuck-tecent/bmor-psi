import Mathlib

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

def integerRadiusBox (R : ℝ) : Finset ℤ :=
  Finset.Icc (-(Int.floor R)) (Int.floor R)

theorem mem_integerRadiusBox {R : ℝ} (a : ℤ) (ha : |(a : ℝ)| ≤ R) :
    a ∈ integerRadiusBox R := by
  have hp := abs_le.mp ha
  have hu : a ≤ Int.floor R := Int.le_floor.mpr hp.2
  have hl : -a ≤ Int.floor R := by
    apply Int.le_floor.mpr
    push_cast
    linarith [hp.1]
  exact Finset.mem_Icc.mpr ⟨by omega, hu⟩

theorem integerRadiusBox_card (R : ℝ) (hR : 0 ≤ R) :
    ((integerRadiusBox R).card : ℝ) ≤ 2 * R + 1 := by
  have hn : 0 ≤ Int.floor R := Int.floor_nonneg.mpr hR
  have hcI : ((integerRadiusBox R).card : ℤ) =
      Int.floor R + 1 - (-(Int.floor R)) := by
    simpa only [integerRadiusBox] using Int.card_Icc_of_le (-(Int.floor R))
      (Int.floor R) (by omega)
  have hcR : ((integerRadiusBox R).card : ℝ) =
      ((Int.floor R : ℤ) : ℝ) + 1 - (-((Int.floor R : ℤ) : ℝ)) := by
    exact_mod_cast hcI
  have hfloor := Int.floor_le R
  linarith

theorem frequency_triple_injection (S : Finset ℤ) (Q : Finset ℕ)
    (A B : Finset ℤ) (J : ℤ) (hQ : ∀ q ∈ Q, q ≠ 0)
    (hw : ∀ j ∈ S, ∃ q ∈ Q, ∃ a ∈ A, ∃ b ∈ B,
      2 * (q : ℤ) * j - a * J = b) :
    S.card ≤ Q.card * (A.card * B.card) := by
  have hc : ∀ j : ℤ, ∃ q : ℕ, ∃ a b : ℤ, j ∈ S →
      q ∈ Q ∧ a ∈ A ∧ b ∈ B ∧ 2 * (q : ℤ) * j - a * J = b := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨q, hq, a, ha, b, hb, he⟩ := hw j hj
      exact ⟨q, a, b, fun _ => ⟨hq, ha, hb, he⟩⟩
    · exact ⟨0, 0, 0, fun hj' => False.elim (hj hj')⟩
  choose q a b hs using hc
  let f : ℤ → ℕ × (ℤ × ℤ) := fun j => (q j, (a j, b j))
  let F : Finset (ℕ × (ℤ × ℤ)) := Q.product (A.product B)
  have hmap : Set.MapsTo f (S : Set ℤ) (F : Set (ℕ × (ℤ × ℤ))) := by
    intro j hj
    change (q j, (a j, b j)) ∈ Q.product (A.product B)
    exact Finset.mem_product.mpr ⟨(hs j hj).1,
      Finset.mem_product.mpr ⟨(hs j hj).2.1, (hs j hj).2.2.1⟩⟩
  have hinj : Set.InjOn f S := by
    intro j hj k hk heq
    have hq : q j = q k := congrArg Prod.fst heq
    have ha : a j = a k := congrArg (fun t : ℕ × (ℤ × ℤ) => t.2.1) heq
    have hb : b j = b k := congrArg (fun t : ℕ × (ℤ × ℤ) => t.2.2) heq
    have hjEq := (hs j hj).2.2.2
    have hkEq := (hs k hk).2.2.2
    rw [← hq, ← ha, ← hb] at hkEq
    have hp : (2 * (q j : ℤ)) * j = (2 * (q j : ℤ)) * k := by
      linarith only [hjEq, hkEq]
    have hq0 : (q j : ℤ) ≠ 0 := by exact_mod_cast hQ (q j) (hs j hj).1
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) hq0) hp
  have hcF : S.card ≤ F.card := Finset.card_le_card_of_injOn f hmap hinj
  simpa only [F, Finset.product_eq_sprod, Finset.card_product] using hcF

end KcNpcShift
