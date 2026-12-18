import Mathlib

theorem Conjectures.Goldbach.Gs09AffineLift : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ t : ℕ, (a*Q r (a+r*t)+t) % r=(a*Q r a) % r) := by
  intro Q r a hr ha t
  let b := a + r*t
  have hb : b ≡ a [MOD r] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl a)
  have step (n : ℕ) : b^(n+1) ≡ a^(n+1) + r*(t*(n+1)*a^n) [MOD r*r] := by
    induction n with
    | zero => simp [b, Nat.ModEq]
    | succ n ih =>
      have h := (ih.mul_right a).add (((hb.pow (n+1)).mul_left t).mul_left' r)
      calc
        _ = b^(n+1)*a + r*(t*b^(n+1)) := by rw [pow_succ b (n+1)]; unfold b; ring
        _ ≡ _ [MOD r*r] := h
        _ = _ := by ring
  have e := Nat.sub_add_cancel (show 1 ≤ r from hr.pos)
  have hp := step (r-1)
  rw [e] at hp
  have H : b^r ≡ a^r [MOD r*r] := hp.trans (Nat.add_modEq_left_iff.mpr
    ⟨t*a^(r-1), by ring⟩)
  let q := fun x : ℕ => (x^(r-1)-1)/r
  have fa := Nat.ModEq.pow_card_sub_one_eq_one hr (hr.coprime_iff_not_dvd.mpr ha).symm
  have pa : 0 < a := Nat.pos_of_ne_zero (fun h => ha (h ▸ dvd_zero r))
  have expand (x : ℕ) (hx : 0 < x) (hf : x^(r-1) ≡ 1 [MOD r]) :
      x^r = x + r*(x*q x) := by
    have h1 : 1 ≤ x^(r-1) := Nat.one_le_pow _ _ hx
    have he : r*q x = x^(r-1)-1 := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' h1).mp hf.symm)
    calc
      _ = x * x^(r-1) := by rw [← pow_succ', e]
      _ = x * (r*q x + 1) := by rw [he, Nat.sub_add_cancel h1]
      _ = _ := by ring
  rw [expand b (by unfold b; omega) ((hb.pow _).trans fa), expand a pa fa] at H
  have E : b + r*(b*q b) = a + r*(b*q b+t) := by unfold b; ring
  rw [E] at H
  have K := Nat.ModEq.mul_left_cancel' hr.ne_zero (Nat.ModEq.add_left_cancel' a H)
  exact ((((hb.symm.mul (Nat.mod_modEq (q b) r)).add_right t).trans K).trans
    ((Nat.mod_modEq (q a) r).symm.mul_left a))
