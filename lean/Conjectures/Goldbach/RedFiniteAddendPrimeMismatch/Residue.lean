import Mathlib

namespace RedAdd

private theorem cover (A : Finset ℕ) (hA : 2 ≤ A.card) (S : Finset ℕ) :
    ∃ q u M : ℕ, 0 < q ∧ u.Coprime q ∧
      ∀ p : ℕ, M < p → p ≡ u [MOD q] → ∀ a ∈ S, ∃ b ∈ A, ¬ Nat.Prime (p-a+b) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,0, by decide, by decide, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨q,u,M,hq,hu,old⟩ := ih
    obtain ⟨b,hb,ne⟩ := Finset.exists_mem_ne hA a
    obtain ⟨l,hl,pl⟩ := Nat.exists_infinite_primes (q + a + b + 1)
    have co : q.Coprime l := by
      apply Nat.Coprime.symm
      apply pl.coprime_iff_not_dvd.mpr
      intro d
      have t := Nat.le_of_dvd hq d
      omega
    let v := l+a-b
    have shift : v+b ≡ a [MOD l] := by
      rw [show v+b = l+a from Nat.sub_add_cancel (by omega), Nat.modulus_add_modEq_iff]
    have cv : v.Coprime l := by
      apply Nat.Coprime.symm
      apply pl.coprime_iff_not_dvd.mpr
      intro d
      have e := (d.modEq_zero_nat.add_right b).symm.trans shift
      rw [zero_add, Nat.ModEq, Nat.mod_eq_of_lt (by omega : b < l),
        Nat.mod_eq_of_lt (by omega : a < l)] at e
      exact ne e
    obtain ⟨w,wu,wv⟩ := Nat.chineseRemainder co u v
    refine ⟨q*l,w,M+a+l,Nat.mul_pos hq pl.pos,?_,?_⟩
    · rw [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        wu.gcd_eq, wv.gcd_eq]
      exact ⟨hu,cv⟩
    intro p hp ep x hx
    obtain ⟨p₁,p₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr ep
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨b,hb,?_⟩
      have e : p+b ≡ x [MOD l] := ((p₂.trans wv).add_right b).trans shift
      have div : l ∣ p-x+b := by
        rw [show p-x+b = p+b-x by omega]
        exact (Nat.modEq_iff_dvd' (by omega : x ≤ p+b)).mp e.symm
      intro prime
      have bad := ((Nat.dvd_prime prime).mp div).resolve_left pl.ne_one
      omega
    · exact old p (by omega) (p₁.trans wu) x hx

theorem residue (A : Finset ℕ) (hA : 2 ≤ A.card) :
    ∃ q u M : ℕ, 0 < q ∧ u.Coprime q ∧ ∀ p : ℕ, M < p → p % q = u % q →
      ∀ a ∈ A, ∃ a' ∈ A, ¬ Nat.Prime (p-a+a') :=
  cover A hA A

end RedAdd
