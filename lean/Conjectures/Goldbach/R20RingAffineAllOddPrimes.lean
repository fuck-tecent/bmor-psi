import Mathlib
import Conjectures.Goldbach.OddPrimeInterpolation

theorem Conjectures.Goldbach.R20RingAffineAllOddPrimes : (by
    classical
    exact ∀ (A : Type) [AddCommGroup A] (g : ℕ → A),
      (∀ p q p' q' : ℕ, p.Prime → Odd p → q.Prime → Odd q →
        p'.Prime → Odd p' → q'.Prime → Odd q' → p + q = p' + q' →
        g p + g q = g p' + g q') →
      ∀ p : ℕ, p.Prime → Odd p →
        g p = g 3 + ((p - 3) / 2 : ℕ) • (g 5 - g 3)) := by
  intro A _ g hg p hp hop
  have key := Conjectures.Goldbach.OddPrimeInterpolation A g
    (fun a b c d ha hb hc hd oa ob oc od h =>
      hg a b c d (Nat.prime_iff.mpr ha) oa (Nat.prime_iff.mpr hb) ob
        (Nat.prime_iff.mpr hc) oc (Nat.prime_iff.mpr hd) od h)
    p (Nat.prime_iff.mp hp) hop
  have hcoef : ((p : ℤ) - 3) / 2 = (((p - 3) / 2 : ℕ) : ℤ) := by
    have h2 := hp.two_le
    obtain ⟨k, hk⟩ := hop
    subst hk
    omega
  rw [key, hcoef, natCast_zsmul]
