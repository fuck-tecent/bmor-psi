import Mathlib

theorem Conjectures.Goldbach.TgfqtCoprime : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    ∀ f, M n f → L f * L (f+h) ≠ 0 → IsCoprime f h) := by
  classical
  intro K _ _ q M L n h hn hd f hf hw
  have power (g : Polynomial K) (hg : L g ≠ 0) :
      ∃ P : Polynomial K, P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ g = P ^ a := by
    by_contra H
    apply hg
    apply finsum_eq_zero_of_forall_eq_zero
    intro P
    exact if_neg (fun hP => H ⟨P, hP⟩)
  obtain ⟨P, pm, pi, a, _, fa⟩ := power f (left_ne_zero_of_mul hw)
  obtain ⟨Q, qm, qi, b, _, fb⟩ := power (f+h) (right_ne_zero_of_mul hw)
  have lt : h.natDegree < f.natDegree := hf.2.symm ▸ hd
  have cop : IsCoprime P Q := by
    apply pi.coprime_iff_not_dvd.mpr
    intro dvd
    have pq := Polynomial.eq_of_monic_of_associated pm qm (pi.associated_of_dvd qi dvd)
    subst Q
    have deg := Polynomial.natDegree_add_eq_left_of_natDegree_lt lt
    rw [fb, fa, pm.natDegree_pow, pm.natDegree_pow] at deg
    have pos : 0 < P.natDegree := by
      rw [fa, pm.natDegree_pow] at lt
      exact Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt lt)
    have ba := Nat.eq_of_mul_eq_mul_right pos deg
    rw [ba, ← fa] at fb
    exact hn (add_left_cancel (fb.trans (add_zero f).symm))
  have aux : IsCoprime f (f+h) := by
    rw [fb, fa]
    exact cop.pow
  apply IsCoprime.of_add_mul_left_right (z := (1 : Polynomial K))
  rwa [mul_one, add_comm h]
