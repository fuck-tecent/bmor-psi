import Conjectures.Erdos.Ms19PortraitGap.Signal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Two adjacent filtered coordinates of an exact squaring cycle are
linearly independent over the rationals when its period is at least 3. -/

namespace Portrait.Sieve
open Finset Polynomial

variable {K : Type} [Field K] [CharZero K] {α : K} {m n : ℕ}

lemma conjugate_zero (hm : 0 < m) (hα : IsPrimitiveRoot α m)
    {p : Polynomial ℚ} (hp : aeval α p = 0) (k : ℕ) (hk : k.Coprime m) :
    aeval (α^k) p = 0 := by
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have he : minpoly ℚ α = minpoly ℚ (α^k) := by
    rw [← hα.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hm),
      ← (hα.pow_of_coprime k hk).minpoly_eq_cyclotomic_of_irreducible
        (cyclotomic.irreducible_rat hm)]
  apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ α hp)
  rw [he,minpoly.aeval]

def squares {R : Type} [CommRing R] (z : R) (i : ℕ) := z^(2^i)

omit [CharZero K] in
lemma square_signal (z : K) (i : ℕ) :
    signal n (squares z) i = wave n (z^(2^i)) := by
  simp [signal,differences,squares,wave,pow_add,pow_mul]

lemma eval_combo (z : K) (a b : ℤ) :
    aeval z (combo n (squares (X : Polynomial ℚ)) a b) = combo n (squares z) a b := by
  change (aeval z).toRingHom _ = _
  rw [map_combo]
  congr 1
  ext i
  simp [squares]

lemma wave_ne (hm : 0 < m) (hα : IsPrimitiveRoot α m) (hn : 0 < n)
    (ord : orderOf (2 : ZMod m) = n) : wave n α ≠ 0 := by
  obtain ⟨k,hk,h⟩ := some_wave hm hα hn ord
  intro he
  have h0 : aeval α (combo n (squares (X : Polynomial ℚ)) 1 0) = 0 := by
    rw [eval_combo]
    simp [combo,square_signal,he]
  have hz := conjugate_zero hm hα h0 k hk
  rw [eval_combo] at hz
  simp [combo,square_signal,h] at hz

lemma combo_ne (hm : 0 < m) (hα : IsPrimitiveRoot α m) (hn : 3 ≤ n)
    (ord : orderOf (2 : ZMod m) = n)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : combo n (squares α) a b ≠ 0 := by
  have h2 : (2 : ZMod m)^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have cop : Nat.Coprime 2 m :=
    (ZMod.isUnit_iff_coprime 2 m).mp (by
      rw [Nat.cast_ofNat]; exact IsUnit.of_pow_eq_one h2 (by omega))
  have per : Function.Periodic (squares α) n := by
    have he := (root_eq hm hα (2^n)).mpr (by simpa using h2)
    intro i
    rw [squares,squares,Nat.add_comm,pow_add,pow_mul,he]
  have h0 : signal n (squares α) 0 ≠ 0 := by
    rw [square_signal,pow_zero,pow_one]
    exact wave_ne hm hα (by omega) ord
  intro he
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not.mpr hb)
    simp [combo,hb,h0,ha] at he
  have hz : aeval α (combo n (squares (X : Polynomial ℚ)) a b) = 0 := by rw [eval_combo,he]
  apply no_ratio hn (squares α) per h0 (-(a:ℚ)/b)
  intro i
  have hi := conjugate_zero hm hα hz (2^i) (cop.pow_left i)
  rw [eval_combo,combo,square_signal,square_signal,pow_zero,pow_one,pow_one] at hi
  rw [square_signal,square_signal,pow_succ,pow_mul]
  push_cast
  have hbn : (b:K) ≠ 0 := by exact_mod_cast hb
  field_simp
  linear_combination hi

end Portrait.Sieve
