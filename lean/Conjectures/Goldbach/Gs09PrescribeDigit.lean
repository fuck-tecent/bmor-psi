import Mathlib

private theorem expandLift (a r t n : ℕ) :
    ∃ k : ℕ, (a+r*t)^(n+1) = a^(n+1) + r*((n+1)*a^n*t + r*k) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨(n+1)*a^n*t*t + k*(a+r*t), ?_⟩
    rw [pow_succ _ (n+1), h, pow_succ a (n+1), pow_succ a n]
    ring

theorem Conjectures.Goldbach.Gs09PrescribeDigit : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ d : ℕ, d<r → ∃! t : ℕ, t<r ∧ Q r (a+r*t)=d) := by
  intro Q r a hr ha d hd
  have h2 := hr.two_le
  have ap : 0 < a := Nat.pos_of_ne_zero (fun e => ha (e ▸ dvd_zero r))
  let c := (r-1)*a^(r-2)
  have hc : Nat.Coprime r c := by
    apply Nat.Coprime.mul_right _ ((hr.coprime_iff_not_dvd.mpr ha).pow_right _)
    exact hr.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (show 0 < r-1 by omega) h
      omega)
  have formula (t : ℕ) : Q r (a+r*t) = ((a^(r-1)-1)/r + c*t) % r := by
    obtain ⟨k,h⟩ := expandLift a r t (r-2)
    rw [show r-2+1 = r-1 by omega] at h
    have hp : 1 ≤ a^(r-1) := Nat.one_le_pow _ _ ap
    change (((a+r*t)^(r-1)-1)/r) % r = _
    rw [h, show ∀ z : ℕ, a^(r-1) + z - 1 = a^(r-1) - 1 + z by intro z; omega, Nat.add_mul_div_left _ _ hr.pos,
      ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  let f : Fin r → Fin r := fun t => ⟨Q r (a+r*t.val), Nat.mod_lt _ hr.pos⟩
  have inj : Function.Injective f := by
    intro x y e
    have eq : Q r (a+r*x.val) = Q r (a+r*y.val) := congrArg Fin.val e
    rw [formula, formula] at eq
    have h : x.val ≡ y.val [MOD r] :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' ((a^(r-1)-1)/r) eq)
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h)
  obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp inj) ⟨d,hd⟩
  refine ⟨x.val, ⟨x.isLt, congrArg Fin.val hx⟩, ?_⟩
  intro t ht
  exact congrArg Fin.val (inj (show f ⟨t,ht.1⟩ = f x from (Fin.ext ht.2).trans hx.symm))
