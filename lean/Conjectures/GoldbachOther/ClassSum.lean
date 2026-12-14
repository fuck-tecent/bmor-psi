import Mathlib

theorem Conjectures.GoldbachOther.ClassSum : (by
  classical
  exact let R : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2))).card
    ∀ H q r : ℕ, 0 < q → r < q →
      (∑ n ∈ Finset.Icc 1 (2 * H ^ 2), if Odd n ∧ Nat.ModEq q n r then R n else 0) =
        ∑ a ∈ Finset.Icc 1 H, ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
          (fun p => Nat.Prime p ∧ Nat.ModEq q (p + 2 * a ^ 2) r)).card) := by
  classical
  intro R H q r _hq _hr
  rw [← Finset.sum_filter]
  dsimp only [R]
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_bij'
    (fun t _ => ⟨t.2,t.1 - 2*t.2^2⟩)
    (fun u _ => ⟨u.2 + 2*u.1^2,u.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n,a⟩ h
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_Icc] at h ⊢
    obtain ⟨⟨⟨_,hn⟩,oddn,nmod⟩,⟨ha,_⟩,prime⟩ := h
    have p2 := prime.two_le
    have da : 2*a^2 ≤ n := by omega
    have ah : a^2 ≤ H^2 := by omega
    have al : a ≤ H := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp ah
    have p3 : 3 ≤ n-2*a^2 := by
      obtain ⟨k,hk⟩ := oddn
      omega
    exact ⟨⟨ha,al⟩,⟨p3,by omega⟩,prime,by rwa [Nat.sub_add_cancel da]⟩
  · rintro ⟨a,p⟩ h
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_Icc] at h ⊢
    obtain ⟨⟨ha,ah⟩,⟨hp,ph⟩,prime,pmod⟩ := h
    have ah' := Nat.pow_le_pow_left ah 2
    have oddp : Odd p := Nat.odd_iff.mpr (prime.eq_two_or_odd.resolve_left (by omega))
    have oddn : Odd (p + 2*a^2) := by
      obtain ⟨k,hk⟩ := oddp
      exact ⟨k+a^2,by omega⟩
    have le : a ≤ a^2 := Nat.le_self_pow (by decide) _
    exact ⟨⟨⟨by omega,by omega⟩,oddn,pmod⟩,⟨ha,by omega⟩,by rwa [Nat.add_sub_cancel]⟩
  · rintro ⟨n,a⟩ h
    have p2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2.two_le
    change 2 ≤ n-2*a^2 at p2
    dsimp only
    rw [Nat.sub_add_cancel (by omega : 2*a^2 ≤ n)]
  · rintro ⟨a,p⟩ _
    dsimp only
    rw [Nat.add_sub_cancel]
