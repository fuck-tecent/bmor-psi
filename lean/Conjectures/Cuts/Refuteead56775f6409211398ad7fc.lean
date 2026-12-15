import Mathlib

-- Each ten-bit entry gives a proper divisor of one of the two summands.
private def factorAt (i : ℕ) : ℕ :=
  (0x140200c0200c020940200c0200c020140200c0200c0201c0200c0200c0205c0200c0200c020140200c0200c0211c0200c0200c020140200c0200c0202c0200c0200c0202c0200c0200c020140200c0200c020ac0200c0200c020140200c0200c020440200c0200c0201c0200c0200c020140200c0200c021240200c0200c020140200c0200c020340200c0200c0202c0200c0200c020140200c0200c0201c0200c0200c020140200c0200c020340200c0200c0201c0200c0200c020140200c0200c020440200c0200c020140200c0200c0201c0200c0200c020740200c0200c020140200c0200c0201c0200c0200c020140200c0200c0204c0200c0200c023140200c0200c020140200c0200c020340200c0200c020140200c0200c0201c0200c0200c0210c0200c0200c020140200c0200c0202c0200c0200c020140200c0200c020440200c0200c020340200c0200c020140200c0200c0213c0200c0200c020140200c0200c0207c0200c0200c0201c0200c0200c020140200c0200c024640200c0200c020140200c0200c0202c0200c0200c0205c0200c0200c020140200c0200c0201c0200c0200c020140200c0200c020740200c0200c0201c0200c0200c020140200c0200c020ac0200c0200c020140200c0200c0201c0200c0200c0202c0200c0200c020140200c0200c0201c0200c0200c020140200c0200c0220c0200c0200c022b40200c0200c020140200c0200c0204c0200c0200c020140200c0200c0201c0200c0200c0202c0200c0200c020140200c0200c0207c0200c0200c020140200c0200c025d40200c0200c0207c0200c0200c020140200c0200c020440200c0200c020140200c0200c020340200c0200c0201c0200c0200c020140200c0200c0202c0200c0200c020140200c0200c020340200c0200c020740200c0200c020140200c0200c0201c0200c0200c020140200c0200c021840200c0200c0201c0200c0200c020140200c0200c0202c0200c0200c020140200c0200c0201c0200c0200c0228c0200c0200c020140200c0200c0201c0200c0200c020140200c0200c0211c0200c0200c020ac0200c0200c020140200c0200c0210c0200c0200c020140200c0200c0201c0200c0200c020340200c0200c020140200c0200c020440200c0200c0201402 >>> (10 * i)) % 1024

private theorem factorsChecked :
    (List.range 674).all (fun i =>
      decide (1 < factorAt i ∧ factorAt i < 450 ∧
        ((80104 + i) % factorAt i = 0 ∨ (274642 - (80104 + i)) % factorAt i = 0))) = true := by
  decide +kernel

private theorem excludePair (p : ℕ) (lo : 80104 ≤ p) (hi : p ≤ 80777)
    (hp : Nat.Prime p) (hq : Nat.Prime (274642 - p)) : False := by
  have h := of_decide_eq_true (List.all_eq_true.mp factorsChecked (p - 80104)
    (List.mem_range.mpr (by omega)))
  rw [show 80104 + (p - 80104) = p by omega] at h
  obtain ⟨ha, hb, hc | hc⟩ := h
  · have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hc)
    omega
  · have := hq.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hc)
    omega

theorem Conjectures.Cuts.Refuteead56775f6409211398ad7fc : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let R := (Finset.range (n/2)).filter (fun p => 5 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (n-p))
      let d := Nat.log 2 k - 1
      ∀ w : ℕ → ℕ, (∀ i : ℕ, i < d → w i = 1 ∨ w i = 2) →
        ∃ p ∈ R, ∃ f : ℕ → ℕ, f 0 = n-p ∧ f 1 = p ∧
          ∀ i : ℕ, i < d → 0 < f (i+1) ∧ f i = w i*f (i+1)+f (i+2) ∧ f (i+2) < f (i+1)) := by
  intro H
  obtain ⟨p, hp, f, h0, h1, h⟩ := H 274642 (by decide) ⟨137321, rfl⟩
    (fun _ => 2) (fun _ _ => Or.inr rfl)
  obtain ⟨_, _, hP, hQ⟩ := Finset.mem_filter.mp hp
  have hd : Nat.log 2 (Nat.log 2 274642) - 1 = 3 := by decide +kernel
  have e0 := h 0 (by rw [hd]; decide)
  have e1 := h 1 (by rw [hd]; decide)
  have e2 := h 2 (by rw [hd]; decide)
  change 0 < f 1 ∧ f 0 = 2 * f 1 + f 2 ∧ f 2 < f 1 at e0
  change 0 < f 2 ∧ f 1 = 2 * f 2 + f 3 ∧ f 3 < f 2 at e1
  change 0 < f 3 ∧ f 2 = 2 * f 3 + f 4 ∧ f 4 < f 3 at e2
  exact excludePair p (by omega) (by omega) hP hQ
