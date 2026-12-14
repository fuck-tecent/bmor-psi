import Mathlib

namespace Sparse

theorem interval (X r : ℕ) (hx : 16 ≤ X) (hr : r = 1 ∨ r = 2)
    (a : ZMod 5) (b : ZMod 7) :
    let W := (Finset.range (4*X+1)).filter (fun N =>
      Even N ∧ 5*X ≤ 2*N ∧ 2*N ≤ 7*X ∧ N % 3 = (2*r) % 3 ∧
      (N : ZMod 5) = a ∧ (N : ZMod 7) = b)
    X ≤ 210 * (W.card+1) := by
  intro W
  let L := (5*X+1)/2
  let u := 140*r + 126*a.val + 120*b.val
  let m := u + 209*L
  let F := fun i : ℕ => L + m % 210 + 210*i
  have hres (i d : ℕ) (hd : d ∣ 210) : F i % d = u % d := by
    have he : F i + 210*(m/210) = u + 210*(L+i) := by
      have h := Nat.mod_add_div m 210
      dsimp [F]
      unfold m at *
      omega
    have he' := congrArg (fun x : ℕ => x % 210) he
    rw [Nat.add_mul_mod_self_left (F i) 210 (m/210),
      Nat.add_mul_mod_self_left u 210 (L+i)] at he'
    rw [← Nat.mod_mod_of_dvd (F i) hd, he', Nat.mod_mod_of_dvd _ hd]
  have hsub : (Finset.range (X/210)).image F ⊆ W := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range] at hi
    have hl : 5*X ≤ 2*F i := by dsimp [F, L]; omega
    have hu : 2*F i ≤ 7*X := by
      have hlt := Nat.mod_lt m (by decide : 0 < 210)
      dsimp [F, L]
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, hl, hu, ?_, ?_, ?_⟩
    · rw [Nat.even_iff, hres i 2 (by decide)]
      have h : u = 0 + 2*(70*r + 63*a.val + 60*b.val) := by dsimp [u]; ring
      rw [h, Nat.add_mul_mod_self_left]
    · rw [hres i 3 (by decide)]
      have h : u = 2*r + 3*(46*r + 42*a.val + 40*b.val) := by dsimp [u]; ring
      rw [h, Nat.add_mul_mod_self_left]
    · apply ZMod.val_injective 5
      rw [ZMod.val_natCast, hres i 5 (by decide)]
      have h : u = a.val + 5*(28*r + 25*a.val + 24*b.val) := by dsimp [u]; ring
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.val_lt]
    · apply ZMod.val_injective 7
      rw [ZMod.val_natCast, hres i 7 (by decide)]
      have h : u = b.val + 7*(20*r + 18*a.val + 17*b.val) := by dsimp [u]; ring
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.val_lt]
  have hinj : Function.Injective F := by
    intro i j h
    dsimp [F] at h
    omega
  have cc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at cc
  omega

end Sparse
