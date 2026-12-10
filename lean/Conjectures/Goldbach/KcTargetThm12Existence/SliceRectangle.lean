import Conjectures.Goldbach.KcTargetThm12Existence.SliceCounts
import Conjectures.Goldbach.KcTargetThm12Existence.SliceCongruences
import Conjectures.Goldbach.KcTargetThm12Existence.ShortRectangle

namespace KcChangedInterval

open Finset Polynomial

/-- The conclusion of the short-rectangle theorem at a fixed modulus. -/
abbrev RectangleBound (I : Type*) (Q : ℕ) (C : ℝ) : Prop :=
  ∀ (S : Finset I) (x y : I → ℤ),
    Set.InjOn x (↑S : Set I) →
    (∀ a ∈ S, ∀ b ∈ S, |((x a - x b : ℤ) : ℝ)| ≤ (Q : ℝ) ^ (1 / 250 : ℝ)) →
    (∀ a ∈ S, ∀ b ∈ S, |((y a - y b : ℤ) : ℝ)| ≤ (Q : ℝ) ^ (87 / 100 : ℝ)) →
    (∀ p : ℕ, p.Prime → p ∣ Q → ∃ L U : (ZMod p)[X],
      L.natDegree ≤ 1 ∧ U.natDegree ≤ 1 ∧ (L ≠ 0 ∨ U ≠ 0) ∧
      ∀ i ∈ S, L.eval (x i : ZMod p) * (y i : ZMod p) = U.eval (x i : ZMod p)) →
    (∃ p : ℕ, p.Prime ∧ (Q : ℝ) ^ (1 / 250 : ℝ) < p ∧
      ∃ (L U : (ZMod p)[X]) (z : ZMod p), L ≠ 0 ∧
        L.natDegree ≤ 1 ∧ U.natDegree ≤ 1 ∧ L.eval z = 0 ∧ U.eval z ≠ 0 ∧
        ∀ i ∈ S, L.eval (x i : ZMod p) * (y i : ZMod p) = U.eval (x i : ZMod p)) →
    (S.card : ℝ) ≤ C * (Q : ℝ) ^ (1 / 4000 : ℝ)

theorem exists_rectangleBound (I : Type*) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ Q : ℕ, Q₀ ≤ Q → Squarefree Q → RectangleBound I Q C := by
  exact KCSevenRectangle.shortRectangle (I := I) (1 / 4000) (by norm_num)

/-- Apply the rectangle theorem to each short block of a nonexceptional slice,
using the prime congruences (C.35)–(C.37). -/
theorem card_slice_of_congruences {I : Type*} (T : Slice) (S : Finset I)
    (n j u : I → ℤ) (lo hi : ℤ) (Q pe p' : ℕ) (C : ℝ)
    (hQ : 0 < Q) (hC : 0 ≤ C) (hrect : RectangleBound I Q C)
    (hQeq : (Q : ℤ) = T.e * (p' : ℤ))
    (hpe : pe.Prime) (hp' : p'.Prime)
    (hpelarge : (Q : ℝ) ^ (1 / 250 : ℝ) < (pe : ℝ))
    (hped : (pe : ℤ) ∣ T.e) (hp'd : (p' : ℤ) ∣ T.b')
    (hpec : ¬(pe : ℤ) ∣ T.c) (hpes : ¬(pe : ℤ) ∣ T.s)
    (hpeb : ¬(pe : ℤ) ∣ T.b') (hpex : ¬(pe : ℤ) ∣ T.ξ - T.c * T.b)
    (hp'q : ¬(p' : ℤ) ∣ T.q) (hp'e : ¬(p' : ℤ) ∣ T.e)
    (hp's : ¬(p' : ℤ) ∣ T.s) (hp'x : ¬(p' : ℤ) ∣ T.ξ)
    (hq : T.q ≠ 0)
    (γ₁ γ₂ : ZMod p') (hγ : γ₁ ≠ 0 ∨ γ₂ ≠ 0)
    (hframe : ∀ a ∈ S, γ₁ * (j a : ZMod p') + γ₂ * (u a : ZMod p') = 0)
    (hn : Set.InjOn n (↑S : Set I)) (hnint : ∀ a ∈ S, n a ∈ Icc lo hi)
    (hcop : ∀ a ∈ S, IsCoprime (T.x (n a)) (T.e * (T.b - T.ePrime (n a) * T.s)))
    (hdet : ∀ a ∈ S, T.vertical (j a) (u a) * (T.b - T.ePrime (n a) * T.s) -
      T.ξ * u a = T.q * T.ePrime (n a) * (T.b' - T.e * T.s))
    (hy : ∀ a ∈ S, ∀ b ∈ S,
      |((T.vertical (j a) (u a) - T.vertical (j b) (u b) : ℤ) : ℝ)| ≤
        (Q : ℝ) ^ (87 / 100 : ℝ)) :
    (S.card : ℝ) ≤ C * (Q : ℝ) ^ (1 / 4000 : ℝ) *
      (1 + ((Icc lo hi).card : ℝ) / (Q : ℝ) ^ (1 / 250 : ℝ)) := by
  classical
  letI : Fact pe.Prime := ⟨hpe⟩
  letI : Fact p'.Prime := ⟨hp'⟩
  let y (a : I) := T.vertical (j a) (u a)
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  apply card_le_of_short_blocks S n lo hi _ _ (by positivity) (by positivity) hnint
  intro P hsub hdiam
  obtain hEmpty | ⟨a₀, ha₀⟩ := P.eq_empty_or_nonempty
  · rw [hEmpty, card_empty, Nat.cast_zero]
    positivity
  apply hrect P n y (fun a ha b hb => hn (hsub ha) (hsub hb)) hdiam
    (fun a ha b hb => hy a (hsub ha) b (hsub hb))
  · intro p hp hpd
    letI : Fact p.Prime := ⟨hp⟩
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpQ : (p : ℤ) ∣ T.e * (p' : ℤ) := by
      rw [← hQeq]
      exact_mod_cast hpd
    rcases hpZ.dvd_mul.mp hpQ with hpE | hpP
    · refine ⟨T.xPolynomial p, T.eRight p, T.xPolynomial_natDegree_le p,
        T.eRight_natDegree_le p,
        Or.inl (T.xPolynomial_ne_zero_of_coprime (n a₀) hpE (hcop a₀ (hsub ha₀))), ?_⟩
      exact fun a ha => T.congruence_e p (n a) (j a) (u a) hq hpE (hdet a (hsub ha))
    · have hpp' : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp (by exact_mod_cast hpP)
      subst p
      refine ⟨T.frameLeft p' γ₁ γ₂, T.frameRight p' γ₁ γ₂, T.frameLeft_natDegree_le p' γ₁ γ₂,
        T.frameRight_natDegree_le p' γ₁ γ₂, T.frame_nonzero γ₁ γ₂ hγ hp'q hp'e hp's hp'x, ?_⟩
      exact fun a ha => T.congruence_frame p' γ₁ γ₂ (n a) (j a) (u a) hp'd
        (hframe a (hsub ha)) (hdet a (hsub ha))
  · obtain ⟨hdegree, z, hz, hright⟩ := T.distinguished_e hpec hpes hpeb hpex
    refine ⟨pe, hpe, hpelarge, T.xPolynomial pe, T.eRight pe, z,
      (fun h => by simp [h] at hdegree), hdegree.le, T.eRight_natDegree_le pe, hz, hright, ?_⟩
    exact fun a ha => T.congruence_e pe (n a) (j a) (u a) hq hped (hdet a (hsub ha))


end KcChangedInterval
