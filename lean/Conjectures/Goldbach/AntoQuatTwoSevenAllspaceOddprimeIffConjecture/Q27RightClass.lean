import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Base

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25RightClass.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open scoped Classical

lemma unit_integer_iff (x : ℤ) (m : ℕ) :
    IsUnit (x : ZMod m) ↔ x.natAbs.Coprime m := by
  rw [← ZMod.isUnit_iff_coprime, ← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Int.cast_neg]
    exact ⟨fun hu => hu.neg, fun hu => by simpa using hu.neg⟩

lemma unit_mod_mul_iff (z : ℤ) (a b : ℕ) :
    IsUnit (z : ZMod (a*b)) ↔ IsUnit (z : ZMod a) ∧ IsUnit (z : ZMod b) := by
  simp only [unit_integer_iff, Nat.coprime_mul_iff_right]

lemma right_support (P : Params) (n : ℤ) :
    IsUnit ((P.c' + (P.D : ℤ)*n : ℤ) : ZMod (P.D*P.A)) := by
  have hD : IsUnit ((P.c' + (P.D : ℤ)*n : ℤ) : ZMod P.D) := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
      unit_integer_iff]
    exact P.hcop'.symm
  rw [unit_integer_iff] at hD ⊢
  refine Nat.coprime_of_dvd fun p hp hx hd => ?_
  apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx _ hD
  rcases hp.dvd_mul.mp hd with h|h
  · exact h
  · exact P.hsupp p hp (dvd_mul_of_dvd_right h _)

lemma right_unit (P : Params) {q i j n t : ℕ} (hn : (n:ZMod q) = i) (ht : (t:ZMod q) = j) :
    IsUnit ((P.c'+(P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t) : ℤ) : ZMod (P.D*P.A*q)) ↔
    IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ) - (P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) := by
  rw [unit_mod_mul_iff _ (P.D*P.A) q, unit_mod_mul_iff _ (P.D*P.A) q, and_iff_right (right_support P _),
      and_iff_right (right_support P _)]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hn, ht]

lemma theta_zero_nonunit {x : ℤ} {m : ℕ} (hm : 0 < m) (hx : (m:ℤ) < x)
    (hu : ¬IsUnit (x : ZMod m)) : θ x = 0 := by
  unfold θ
  apply ite_eq_right
  intro hp
  apply hu
  rw [unit_integer_iff]
  exact hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hm hd; omega

end Q27
