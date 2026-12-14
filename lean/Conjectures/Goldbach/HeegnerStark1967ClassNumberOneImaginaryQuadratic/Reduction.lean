import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.Forms
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HeegnerReduction

def represents (a b c t : ℤ) : Prop :=
  ∃ x y : ℤ, a*x^2 + b*x*y + c*y^2 = t

private theorem shear (a b c k t : ℤ) :
    represents a (b + 2*a*k) (a*k^2 + b*k + c) t ↔ represents a b c t := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x + k*y, y, by ring⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨x - k*y, y, by ring⟩

private theorem flip (a b c t : ℤ) :
    represents a (-b) c t ↔ represents a b c t := by
  constructor <;> rintro ⟨x, y, rfl⟩ <;> exact ⟨-x, y, by ring⟩

private theorem swap (a b c t : ℤ) :
    represents c b a t ↔ represents a b c t := by
  constructor <;> rintro ⟨x, y, rfl⟩ <;> exact ⟨y, x, by ring⟩

private theorem reduction (n : ℕ) :
    ∀ a b c : ℤ, a.natAbs = n → 0 < a → b^2 - 4*a*c < 0 →
      ∃ A B C : ℤ, 0 < A ∧ 0 ≤ B ∧ B ≤ A ∧ A ≤ C ∧
        B^2 - 4*A*C = b^2 - 4*a*c ∧
        ∀ t : ℤ, represents A B C t ↔ represents a b c t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c haN ha hd
    let k := (a-b) / (2*a)
    let b' := b + 2*a*k
    let c' := a*k^2 + b*k + c
    have hrem := Int.emod_add_mul_ediv (a-b) (2*a)
    have hlo := Int.emod_nonneg (a-b) (show 2*a ≠ 0 by omega)
    have hhi := Int.emod_lt_of_pos (a-b) (show 0 < 2*a by omega)
    have hb' : -a < b' ∧ b' ≤ a := by
      dsimp only [b', k]
      omega
    have hd' : b'^2 - 4*a*c' = b^2 - 4*a*c := by dsimp only [b', c']; ring
    have hc' : 0 < c' := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg b']
    by_cases hac : a ≤ c'
    · by_cases hb : 0 ≤ b'
      · exact ⟨a, b', c', ha, hb, hb'.2, hac, hd', shear a b c k⟩
      · refine ⟨a, -b', c', ha, by omega, by omega, hac, ?_, ?_⟩
        · simpa only [neg_sq] using hd'
        · intro t
          exact (flip a b' c' t).trans (shear a b c k t)
    · have hsmall : c'.natAbs < n := by
        rw [← haN]
        exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hc'.le (lt_of_not_ge hac)
      have hswap : b'^2 - 4*c'*a = b^2 - 4*a*c := by
        calc b'^2 - 4*c'*a = b'^2 - 4*a*c' := by ring
             _ = _ := hd'
      obtain ⟨A, B, C, hA, hB, hBA, hAC, hdisc, he⟩ :=
        ih c'.natAbs hsmall c' b' a rfl hc' (hswap.trans_lt hd)
      refine ⟨A, B, C, hA, hB, hBA, hAC, hdisc.trans hswap, fun t => ?_⟩
      exact ((he t).trans (swap a b' c' t)).trans (shear a b c k t)

theorem exists_reduced (a b c : ℤ) (ha : 0 < a) (hd : b^2 - 4*a*c < 0) :
    ∃ A B C : ℤ, 0 < A ∧ -A < B ∧ B ≤ A ∧ A ≤ C ∧ (A = C → 0 ≤ B) ∧
      B^2 - 4*A*C = b^2 - 4*a*c ∧
      ∀ t : ℤ, represents A B C t ↔ represents a b c t := by
  obtain ⟨A, B, C, hA, hB, hBA, hAC, hdisc, he⟩ :=
    reduction a.natAbs a b c rfl ha hd
  exact ⟨A, B, C, hA, by omega, hBA, hAC, fun _ => hB, hdisc, he⟩

private theorem common_divisor (d : ℕ) (a b c : ℤ) :
    d ∣ Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs ↔
      ∀ t : ℤ, represents a b c t → (d : ℤ) ∣ t := by
  have castDvd (u : ℤ) : d ∣ u.natAbs ↔ (d : ℤ) ∣ u := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  simp only [Nat.dvd_gcd_iff, castDvd]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩ _ ⟨x, y, rfl⟩
    exact Int.dvd_add (Int.dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hb _) _)) (dvd_mul_of_dvd_left hc _)
  · intro h
    have ha := h a ⟨1, 0, by ring⟩
    have hc := h c ⟨0, 1, by ring⟩
    have hs := h (a + b + c) ⟨1, 1, by ring⟩
    have hb : (d : ℤ) ∣ b := by
      simpa only [add_sub_cancel_right, add_sub_cancel_left] using Int.dvd_sub (Int.dvd_sub hs hc) ha
    exact ⟨⟨ha, hb⟩, hc⟩

theorem content_eq {A B C a b c : ℤ}
    (he : ∀ t : ℤ, represents A B C t ↔ represents a b c t) :
    Nat.gcd (Nat.gcd A.natAbs B.natAbs) C.natAbs =
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs := by
  apply Nat.dvd_antisymm
  · apply (common_divisor _ a b c).2
    intro t ht
    exact (common_divisor _ A B C).1 (dvd_refl _) t ((he t).2 ht)
  · apply (common_divisor _ A B C).2
    intro t ht
    exact (common_divisor _ a b c).1 (dvd_refl _) t ((he t).1 ht)

theorem exists_reduced_form {d : ℕ} {a b c : ℤ} (ha : 0 < a) (hd : 0 < d)
    (hdisc : b^2 - 4*a*c = -(d : ℤ))
    (hprim : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1) :
    ∃ t : ℤ × ℤ × ℤ, HeegnerForm.Reduced d t ∧
      ∀ n : ℤ, represents t.1 t.2.1 t.2.2 n ↔ represents a b c n := by
  have hneg : b^2 - 4*a*c < 0 := by omega
  obtain ⟨A, B, C, hA, hAB, hBA, hAC, hsign, hdisc', he⟩ :=
    exists_reduced a b c ha hneg
  exact ⟨(A, B, C), ⟨hA, hA.trans_le hAC, (content_eq he).trans hprim,
    hdisc'.trans hdisc, hAB, hBA, hAC, hsign⟩, he⟩

theorem primitive_of_squarefree {d : ℕ} {a b c : ℤ} (hsq : Squarefree d)
    (hdisc : b^2 - 4*a*c = -(d : ℤ)) :
    Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 := by
  let g := Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs
  have hg := Nat.dvd_gcd_iff.mp (show g ∣ Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs
    from dvd_refl g)
  have hab := Nat.dvd_gcd_iff.mp hg.1
  have castDvd (u : ℤ) (hu : g ∣ u.natAbs) : (g : ℤ) ∣ u := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using hu
  obtain ⟨x, hx⟩ := castDvd a hab.1
  obtain ⟨y, hy⟩ := castDvd b hab.2
  obtain ⟨z, hz⟩ := castDvd c hg.2
  have hdiv : (g : ℤ) * (g : ℤ) ∣ (d : ℤ) := by
    refine ⟨4*x*z-y^2, ?_⟩
    calc
      (d : ℤ) = -(b^2 - 4*a*c) := by omega
      _ = _ := by rw [hx, hy, hz]; ring
  exact Nat.isUnit_iff.mp (hsq g (by exact_mod_cast hdiv))

theorem exists_reduced_rep_leading {d : ℕ} {a b c : ℤ} (ha : 0 < a) (hd : 0 < d)
    (hsq : Squarefree d) (hdisc : b^2 - 4*a*c = -(d : ℤ)) :
    ∃ t : ℤ × ℤ × ℤ, HeegnerForm.Reduced d t ∧
      ∃ x y : ℤ, t.1*x^2 + t.2.1*x*y + t.2.2*y^2 = a := by
  obtain ⟨t, hred, he⟩ := exists_reduced_form ha hd hdisc (primitive_of_squarefree hsq hdisc)
  exact ⟨t, hred, (he a).2 ⟨1, 0, by ring⟩⟩

end HeegnerReduction
