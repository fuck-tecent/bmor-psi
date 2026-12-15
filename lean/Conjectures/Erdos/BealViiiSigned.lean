import Conjectures.Erdos.Oai14Beal
import Mathlib

private theorem excluded (h : (
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c)) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (he : a^x + b^y = c^z) (hg : Nat.gcd (Nat.gcd a b) c = 1) : False := by
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := h a b c x y z ha hb hc hx hy hz he
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd h₁ h₂) h₃)

private lemma split_sign (a b c : ℤ) (e : a+b+c = 0) :
    a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
    b.natAbs + c.natAbs = a.natAbs := by
  omega

private lemma signed_aux (h : (
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c)) {a b c : ℤ} {i j k : ℕ} (nz : a*b*c ≠ 0)
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k)
    {u v w : ℤ} (hu : |u| = 1) (hv : |v| = 1) (hw : |w| = 1) :
    u*a^i + v*b^j + w*c^k ≠ 0 := by
  intro e
  have ha : 0 < a.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp at nz)
  have hb : 0 < b.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp at nz)
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp at nz)
  have unit : ∀ r : ℤ, |r| = 1 → r.natAbs = 1 := by
    intro r hr
    exact_mod_cast (Int.natCast_natAbs r).trans hr
  have s := split_sign _ _ _ e
  simp only [Int.natAbs_mul, Int.natAbs_pow, unit u hu, unit v hv, unit w hw, one_mul] at s
  rcases s with he|he|he
  · exact excluded h ha hb hc hi hj hk he hg
  · apply excluded h ha hc hb hi hk hj he
    simpa only [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg
  · apply excluded h hb hc ha hj hk hi he
    simpa only [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg

theorem Conjectures.Erdos.BealViiiSigned : (
by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 →
    (∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x*y*z ≠ 0 → x^3 + y^4 = z^p →
      (2 ∣ x ∧ ¬ 4 ∣ x) ∧ 3 ∣ x ∧ ¬ 2 ∣ y ∧
      (y^2 % 9 = 1 ∨ y^2 % 9 = 7) ∧ Nat.Coprime z.natAbs 6) ∧
    ∀ r m k : ℕ, 2 ≤ r → 1 ≤ m → 1 ≤ k →
    ∀ a b c : ℤ, Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 →
      a*b*c ≠ 0 → ∀ u v w : ℤ, |u| = 1 → |v| = 1 → |w| = 1 →
      u*a^(3*r) + v*b^(4*m) + w*c^(p*k) ≠ 0
) := by
  intro p _ hp
  have h3 : 3 ≤ p := by have := Nat.mod_le p 24; omega
  constructor
  · intro x y z hg nz e
    exfalso
    apply signed_aux Conjectures.Erdos.Oai14Beal nz hg (i:=3) (j:=4) (by decide) (by decide) h3
      (u:=1) (v:=1) (w:= -1) (by decide) (by decide) (by decide)
    simp [e]
  · intro r m k hr hm hk a b c hg nz u v w hu hv hw
    exact signed_aux Conjectures.Erdos.Oai14Beal nz hg (by omega) (by omega) (by nlinarith) hu hv hw
