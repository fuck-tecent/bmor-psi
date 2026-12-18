import Mathlib

namespace JointFibre

private def d (r x : ℕ) := (x^(r-1)-1)/r

private lemma expandPow {r x : ℕ} (hr : r.Prime) (hx : ¬ r ∣ x) :
    x^r = x + r * (x * d r x) := by
  have xp : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; exact hx (dvd_zero _))
  have hd := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hr
    (hr.coprime_iff_not_dvd.mpr hx).symm)
  have he : 1 + r * d r x = x^(r-1) := by
    unfold d
    rw [Nat.mul_div_cancel' hd, Nat.add_sub_of_le (Nat.one_le_pow _ _ xp)]
  calc
    x^r = x * x^(r-1) := by rw [← pow_succ', Nat.sub_add_cancel hr.pos]
    _ = _ := by rw [← he]; ring

private def q (r x : ℕ) := d r x % r

private lemma shift {r x : ℕ} (hr : r.Prime) (hx : ¬ r ∣ x) (t : ℕ) :
    (x : ZMod r) * q r (x+r*t) + t = (x : ZMod r) * q r x := by
  let s := ∑ i ∈ Finset.range r, (r*t+x)^i * x^(r-1-i)
  have hs : (s : ZMod r) = 0 := by
    simp [s, geom_sum₂_self]
  have hy : ¬ r ∣ r*t+x := fun h => hx (by simpa using Nat.dvd_sub h (dvd_mul_right r t))
  have hg : s * (r*t) + x^r = (r*t+x)^r := geom_sum₂_mul_add _ _ _
  rw [expandPow hr hy, expandPow hr hx] at hg
  have h : (r*t+x) * d r (r*t+x) + t = x * d r x + s*t := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    apply Nat.add_left_cancel (n := x)
    calc
      _ = r*t+x + r * ((r*t+x) * d r (r*t+x)) := by ring
      _ = _ := by rw [← hg]; ring
  have hc := congrArg (Nat.cast : ℕ → ZMod r) h
  rw [Nat.add_comm x]
  simp only [q, ZMod.natCast_mod]
  simpa [hs] using hc

private lemma solve {r x w : ℕ} (hr : r.Prime) (hx : ¬ r ∣ x) (hw : w < r) (t : ℕ) :
    q r (x+r*t) = w ↔ (t : ZMod r) = (x : ZMod r) * q r x - x * (w : ZMod r) := by
  let : Fact r.Prime := ⟨hr⟩
  have hn : (x : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hx
  rw [← shift hr hx t, eq_sub_iff_add_eq, add_comm (t : ZMod r), add_left_inj, mul_right_inj' hn, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (show q r (x+r*t) < r from Nat.mod_lt _ hr.pos), Nat.mod_eq_of_lt hw]
  exact eq_comm

end JointFibre

open JointFibre

theorem Conjectures.Goldbach.Gs09JointFibre : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ¬ r ∣ a+1 → ∀ u v : ℕ, u<r → v<r → ((∃ t : ℕ, t<r ∧ Q r (a+r*t)=u ∧ Q r (a+1+r*t)=v) ↔ ((a+1)*v+a*Q r a) % r=(a*u+(a+1)*Q r (a+1)) % r)) := by
  change ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ¬ r ∣ a+1 → ∀ u v : ℕ, u<r → v<r →
    ((∃ t : ℕ, t<r ∧ q r (a+r*t)=u ∧ q r (a+1+r*t)=v) ↔
    ((a+1)*v+a*q r a) % r=(a*u+(a+1)*q r (a+1)) % r)
  intro r a hr ha hb u v hu hv
  let : Fact r.Prime := ⟨hr⟩
  simp only [solve hr ha hu, solve hr hb hv, ← ZMod.natCast_eq_natCast_iff',
    Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  constructor
  · rintro ⟨t, _, ht, ht'⟩
    linear_combination ht' - ht
  · intro h
    let z := (a : ZMod r) * q r a - a * (u : ZMod r)
    refine ⟨z.val, z.val_lt, ZMod.natCast_zmod_val z, ?_⟩
    rw [ZMod.natCast_zmod_val]
    unfold z
    linear_combination h
