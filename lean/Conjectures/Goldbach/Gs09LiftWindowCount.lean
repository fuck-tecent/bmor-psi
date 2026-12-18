import Mathlib

private lemma liftExpansion (a r t n : ℕ) :
    ∃ z : ℕ, (a+r*t)^(n+1) = a^(n+1) + r*((n+1)*a^n*t + r*z) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*(a+r*t) + (n+1)*a^n*t*t, ?_⟩
    rw [pow_succ (a+r*t), hz]
    ring



theorem Conjectures.Goldbach.Gs09LiftWindowCount : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ k : ℕ, 0<k → ((Finset.range r).filter (fun t => 0<Q r (a+r*t) ∧ k*Q r (a+r*t)<r)).card=(r-1)/k) := by
  intro Q r a hr ha k hk
  have hp := hr.pos
  have htwo := hr.two_le
  have hap : 0 < a := Nat.pos_of_ne_zero fun h => ha (h ▸ dvd_zero r)
  let f := fun t => Q r (a+r*t)
  let c := (r-1)*a^(r-2)
  have hc : r.Coprime c :=
    ((Nat.coprime_self_sub_right hp).mpr (Nat.coprime_one_right _)).mul_right
      ((hr.coprime_iff_not_dvd.mpr ha).pow_right _)
  have affine (t : ℕ) : f t ≡ (a^(r-1)-1)/r + c*t [MOD r] := by
    obtain ⟨z,hz⟩ := liftExpansion a r t (r-2)
    rw [show r-2+1 = r-1 by omega] at hz
    change ((a+r*t)^(r-1)-1)/r % r % r = _
    rw [Nat.mod_mod, hz, show ∀ b : ℕ, a^(r-1)+b-1 = (a^(r-1)-1)+b by
      intro b; have h := Nat.pow_pos (n := r-1) hap; omega,
      Nat.add_mul_div_left _ _ hp, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  have maps : Set.MapsTo f ↑(Finset.range r) ↑(Finset.range r) :=
    fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ hp)
  have inj : Set.InjOn f ↑(Finset.range r) := by
    intro x hx y hy h
    have e := (affine x).symm.trans ((show f x ≡ f y [MOD r] by rw [h]).trans (affine y))
    exact (Nat.ModEq.cancel_left_of_coprime hc ((Nat.ModEq.refl _).add_left_cancel e)).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have sur := Finset.surjOn_of_injOn_of_card_le f maps inj le_rfl
  have win (x : ℕ) : x ∈ Finset.Icc 1 ((r-1)/k) ↔ 0 < x ∧ k*x < r := by
    rw [Finset.mem_Icc, Nat.le_div_iff_mul_le hk, mul_comm x k]
    omega
  have card : (Finset.Icc 1 ((r-1)/k)).card = (r-1)/k := by simp
  refine Eq.trans (Finset.card_bij (fun t _ => f t) ?_ ?_ ?_) card
  · exact fun t ht => (win _).mpr (Finset.mem_filter.mp ht).2
  · exact fun _ hx _ hy h => inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  · intro y hy
    have hw := (win y).mp hy
    have lt := lt_of_le_of_lt (Nat.le_mul_of_pos_left y hk) hw.2
    obtain ⟨t,ht,he⟩ := sur (show y ∈ (↑(Finset.range r) : Set ℕ) from Finset.mem_range.mpr lt)
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, by change 0 < f t ∧ k*f t < r; rwa [he]⟩, he⟩

