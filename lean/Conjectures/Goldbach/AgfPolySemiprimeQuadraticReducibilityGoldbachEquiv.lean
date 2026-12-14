import Mathlib

open Polynomial in
theorem Conjectures.Goldbach.AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv : (by
  classical
  exact ∀ m : ℕ, 3 ≤ m →
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q + 1 ≠ 2 * m ∧
        ¬ Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C ((p * q : ℕ) : ℤ))))) := by
  classical
  intro m hm
  -- For this monic quadratic, reducibility is equivalent to an integral root.
  have test (p q : ℕ) :
      ¬ Irreducible (X ^ 2 - C (2 * (m : ℤ)) * X + C ((p * q : ℕ) : ℤ)) ↔
        ∃ r : ℤ, r * (2 * (m : ℤ) - r) = (p:ℤ)*q := by
    let f : ℤ[X] := X ^ 2 - C (2 * (m : ℤ)) * X + C ((p * q : ℕ) : ℤ)
    have hle : f.natDegree ≤ 2 := by
      unfold f
      compute_degree!
    have hc : f.coeff 2 = 1 := by simp [f, coeff_X_pow]
    have hd := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc];decide)
    have hmon := monic_of_natDegree_le_of_coeff_eq_one 2 hle hc
    change ¬ Irreducible f ↔ _
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      roots_eq_zero_iff_not_isRoot hmon.ne_zero, not_forall]
    apply exists_congr
    intro r
    rw [not_not]
    simp only [IsRoot, f, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_mul]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    refine ⟨p,q,hp,hq,?_,(test p q).mpr ⟨p,?_⟩⟩
    · nlinarith [hp.two_le,hq.two_le]
    · have h : (p:ℤ) + q = 2 * (m:ℤ) := by exact_mod_cast he
      rw [← h]
      ring
  · rintro ⟨p,q,hp,hq,hne,hr⟩
    obtain ⟨r,he⟩ := (test p q).mp hr
    have hpos : 0 < r * (2 * (m:ℤ) - r) := by
      rw [he]
      exact_mod_cast Nat.mul_pos hp.pos hq.pos
    have hr0 : 0 < r := by
      by_contra! h
      exact (not_lt.mpr h) (pos_of_mul_pos_left hpos (by omega))
    have hs0 : 0 < 2 * (m:ℤ) - r := pos_of_mul_pos_right hpos hr0.le
    let a := r.toNat
    let b := (2 * (m:ℤ) - r).toNat
    have hab : a * b = p * q := by
      exact_mod_cast (show (a:ℤ)*b = (p:ℤ)*q by unfold a b;rw [Int.toNat_of_nonneg hr0.le,Int.toNat_of_nonneg hs0.le];exact he)
    have hs : a + b = 2 * m := by unfold a b;omega
    -- The complementary factor divides q, so only 1 and q are possible.
    have splitPair (u v : ℕ) (hd : p ∣ u) (h : u*v = p*q) (hsum : u+v = 2*m) :
        p + q = 2*m := by
      obtain ⟨w,rfl⟩ := hd
      rw [mul_assoc] at h
      have hw := Nat.mul_left_cancel hp.pos h
      rcases (Nat.dvd_prime hq).mp (show w ∣ q from ⟨v,hw.symm⟩) with h1|h2
      · subst w
        simpa [← hw] using hsum
      · subst w
        have hv : v = 1 := Nat.mul_left_cancel hq.pos (hw.trans (mul_one q).symm)
        exact (hne (hv ▸ hsum)).elim
    refine ⟨p,q,hp,hq,?_⟩
    rcases hp.dvd_mul.mp (show p ∣ a*b from by rw [hab]; exact dvd_mul_right p q) with ha|hb
    · exact splitPair a b ha hab hs
    · exact splitPair b a hb ((mul_comm b a).trans hab) ((add_comm b a).trans hs)
