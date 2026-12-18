import Mathlib

theorem Conjectures.EhMomentFrontier.EhMixedPeriod : (by
  classical
  exact ∀ {g : ℕ}, 0 < g → ∀ s a b c d : ℕ,
    let mixed := fun (f : ℕ → ℕ → ℝ) (a b c d : ℕ) =>
      f a c - f a d - f b c + f b d
    let gate := fun (g h a c : ℕ) => if (a+h) % g = c % g then (1:ℝ) else 0
    (∑ h ∈ Finset.range g, mixed (gate g (s+h)) a b c d) = 0) := by
  intro g hg s a b c d
  have one_hit (u v : ℕ) :
      (∑ h ∈ Finset.range g, if (u+(s+h)) % g = v % g then (1:ℝ) else 0) = 1 := by
    let k := (g+v-(u+s) % g) % g
    have hk : k < g := Nat.mod_lt _ hg
    have he : (u+(s+k)) % g = v % g := by
      have hl : (u+s) % g ≤ g+v := by have := Nat.mod_lt (u+s) hg; omega
      unfold k
      rw [← Nat.add_assoc, Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le hl,
        Nat.add_mod_left]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk), if_pos he]
    intro h hh hn
    refine if_neg (fun e => hn ?_)
    have eq : (u+s)+h ≡ (u+s)+k [MOD g] := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact e.trans he.symm
    exact (Nat.ModEq.add_left_cancel' (u+s) eq).eq_of_lt_of_lt (Finset.mem_range.mp hh) hk
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, one_hit]
  norm_num
