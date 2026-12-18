import Mathlib

private abbrev digitQ (r x : ℕ) := ((x^(r-1)-1)/r) % r

private lemma expandQ (r x t n : ℕ) :
    ∃ b : ℕ, (x+r*t)^n = x^n+r*b ∧
      (x : ZMod r)*b = (n : ZMod r)*t*x^n := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, he⟩ := ih
    refine ⟨b*x + t*x^n + r*b*t, ?_, ?_⟩
    · rw [pow_succ, hb, pow_succ]
      ring
    · push_cast
      rw [ZMod.natCast_self, pow_succ]
      linear_combination (x : ZMod r) * he

private lemma shiftQ {r x : ℕ} (hr : r.Prime) (hx : ¬ r ∣ x) (t : ℕ) :
    (x : ZMod r)*digitQ r (x+r*t) + t = (x : ZMod r)*digitQ r x := by
  have hp : 0 < x := Nat.pos_of_ne_zero (fun h => hx (h ▸ dvd_zero r))
  have h := Nat.ModEq.pow_card_sub_one_eq_one hr (hr.coprime_iff_not_dvd.mpr hx).symm
  have h1 : 1 ≤ x^(r-1) := Nat.one_le_pow _ _ hp
  obtain ⟨b, hb, he⟩ := expandQ r x t (r-1)
  have hf := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_pow, Nat.cast_one] at hf
  rw [hf, Nat.cast_sub hr.one_le, ZMod.natCast_self, Nat.cast_one] at he
  unfold digitQ
  rw [ZMod.natCast_mod, ZMod.natCast_mod, hb, show x^(r-1)+r*b-1 = x^(r-1)-1+r*b by omega,
    Nat.add_mul_div_left _ _ hr.pos, Nat.cast_add]
  linear_combination he

theorem Conjectures.Goldbach.Gs09LiftWindowDecoder : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ¬ r ∣ a+1 → ∀ k : ℕ, 0<k →
      ((∃ t : ℕ, t<r ∧ W r k (a+r*t)) ↔
        ∃ u v : ℕ, 0<u ∧ k*u<r ∧ v<r ∧ 4*(r-v)<r ∧ ((a+1)*v+a*Q r a) % r=(a*u+(a+1)*Q r (a+1)) % r)) := by
  dsimp only
  intro r a hr ha hb k hk
  let : Fact r.Prime := ⟨hr⟩
  have bound (x : ℕ) : digitQ r x < r := Nat.mod_lt _ hr.pos
  have second (t : ℕ) := shiftQ hr hb t
  simp only [Nat.add_right_comm a 1, Nat.cast_add, Nat.cast_one] at second
  constructor
  · rintro ⟨t, ht, hu, hku, hv⟩
    refine ⟨digitQ r (a+r*t), digitQ r (a+r*t+1), hu, hku, bound _, hv, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    linear_combination second t - shiftQ hr ha t
  · rintro ⟨u,v,hu,hku,hv,hw,he⟩
    have e := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr he
    push_cast at e
    let z : ZMod r := a * (digitQ r a : ZMod r) - a * (u : ZMod r)
    have hz : (z.val : ZMod r) = z := ZMod.natCast_zmod_val z
    have eqn (x y : ℕ) (hy : y < r) (h : (digitQ r x : ZMod r) = y) :
        digitQ r x = y := by
      simpa only [Nat.mod_eq_of_lt (bound x), Nat.mod_eq_of_lt hy] using
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    have eu : digitQ r (a+r*z.val) = u := by
      apply eqn _ _ (lt_of_le_of_lt (Nat.le_mul_of_pos_left u hk) hku)
      apply mul_left_cancel₀ (show (a : ZMod r) ≠ 0 from mt (ZMod.natCast_eq_zero_iff _ _).mp ha)
      have h := shiftQ hr ha z.val
      rw [hz] at h
      unfold z at h
      linear_combination h
    have ev : digitQ r (a+r*z.val+1) = v := by
      apply eqn _ _ hv
      have hn : ((a+1 : ℕ) : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hb
      push_cast at hn
      apply mul_left_cancel₀ hn
      have h := second z.val
      rw [hz] at h
      unfold z at h
      linear_combination h - e
    refine ⟨z.val, z.val_lt, ?_⟩
    change 0 < digitQ r (a+r*z.val) ∧ k*digitQ r (a+r*z.val)<r ∧
      4*(r-digitQ r (a+r*z.val+1))<r
    rw [eu, ev]
    exact ⟨hu,hku,hw⟩
