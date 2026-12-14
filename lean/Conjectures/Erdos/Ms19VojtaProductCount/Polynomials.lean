import Mathlib

/-!
Finite tests for algebraic genericity. We only bound the number and the degrees
of the tests. Their coefficients and the polynomial that witnesses the final
exceptional set need not be computed by the bound-finding algorithm.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open MvPolynomial

def layer {m : ℕ} (s : Finset (MvPolynomial (Fin m) ℚ)) :
    Finset (MvPolynomial (Fin m) ℚ) :=
  s ∪ (s ×ˢ s).image (fun z => z.1 - z.2) ∪ (s ×ˢ s).image (fun z => z.1 * z.2)

def tests (m : ℕ) : ℕ → Finset (MvPolynomial (Fin m) ℚ)
  | 0 => insert 0 (insert 1 (Finset.univ.image X))
  | d + 1 => layer (tests m d)

theorem tests_mono (m : ℕ) : Monotone (tests m) := by
  apply monotone_nat_of_le_succ
  intro d p h
  exact Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem tests_sub {m d : ℕ} {p q : MvPolynomial (Fin m) ℚ}
    (hp : p ∈ tests m d) (hq : q ∈ tests m d) : p - q ∈ tests m (d+1) :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩))

theorem tests_mul {m d : ℕ} {p q : MvPolynomial (Fin m) ℚ}
    (hp : p ∈ tests m d) (hq : q ∈ tests m d) : p * q ∈ tests m (d+1) :=
  Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

def size (m d : ℕ) : ℕ := (m + 4) ^ (3 ^ d : ℕ)

theorem tests_card (m d : ℕ) : (tests m d).card ≤ size m d := by
  induction d with
  | zero =>
    have h : (Finset.univ.image (X : Fin m → MvPolynomial (Fin m) ℚ)).card ≤ m :=
      Finset.card_image_le.trans (by simp)
    simp only [tests, size, pow_zero, pow_one]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by omega))))
  | succ d ih =>
    have hs : 3 ≤ size m d := by
      unfold size
      exact le_trans (show 3 ≤ m + 4 by omega) (Nat.le_self_pow (by positivity) _)
    have hsq : ((tests m d) ×ˢ (tests m d)).card ≤ size m d * size m d := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul ih ih
    have hs' : size m d ≤ size m d * size m d :=
      Nat.le_mul_of_pos_right _ (by omega)
    have e : size m (d+1) = (size m d)^3 := by
      unfold size
      rw [pow_succ 3, pow_mul]
    rw [e, pow_succ, pow_two, tests, layer]
    refine (Finset.card_union_le ..).trans ((Nat.add_le_add
      ((Finset.card_union_le ..).trans (Nat.add_le_add (ih.trans hs')
        (Finset.card_image_le.trans hsq))) (Finset.card_image_le.trans hsq)).trans ?_)
    exact le_trans (le_of_eq (by ring : size m d * size m d + size m d * size m d +
      size m d * size m d = size m d * size m d * 3)) (Nat.mul_le_mul_left _ hs)

theorem tests_degree {m d : ℕ} {p : MvPolynomial (Fin m) ℚ} (hp : p ∈ tests m d) :
    p.totalDegree ≤ 2 ^ d := by
  induction d generalizing p with
  | zero =>
    simp only [tests, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | rfl | ⟨i, _, rfl⟩ <;> simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_two]
    simp only [tests, layer, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hp
    rcases hp with (hp | ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩) | ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
    · exact (ih hp).trans (Nat.le_add_right ..)
    · exact (totalDegree_sub a b).trans ((max_le (ih ha) (ih hb)).trans (Nat.le_add_right ..))
    · exact (totalDegree_mul a b).trans (Nat.add_le_add (ih ha) (ih hb))

def avoid (m d : ℕ) : MvPolynomial (Fin m) ℚ := ∏ p ∈ (tests m d).erase 0, p

theorem avoid_ne_zero (m d : ℕ) : avoid m d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_erase.mp h).1

def degreeCap (m d : ℕ) : ℕ := size m d * 2 ^ d

theorem avoid_degree (m d : ℕ) : (avoid m d).totalDegree ≤ degreeCap m d := by
  refine (totalDegree_finsetProd _ (fun p => p)).trans ?_
  have h : ((tests m d).erase 0).card ≤ size m d :=
    (Finset.card_erase_le ..).trans (tests_card m d)
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2^d)
    fun p hp => tests_degree (Finset.mem_of_mem_erase hp)) ?_
  simpa [degreeCap] using Nat.mul_le_mul_right (2 ^ d) h

theorem degreeCap_prim : Primrec₂ degreeCap := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (Primrec.nat_mul.comp
    (pow.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4))
      (pow.comp (Primrec.const 3) Primrec.snd))
    (pow.comp (Primrec.const 2) Primrec.snd)).to₂

end OAI.NumberTheory.EffectiveVojta.Product

end
