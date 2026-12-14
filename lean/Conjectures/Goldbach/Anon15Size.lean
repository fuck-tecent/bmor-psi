import Mathlib

theorem Conjectures.Goldbach.Anon15Size : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (M g : ℕ), 0 < M →
    (∀ x : G, addOrderOf x ≤ M) →
    (∀ n : ℕ, 0 < n → ((Finset.univ : Finset G).filter (fun x => n • x = 0)).card ≤ n^(2*g)) →
    Fintype.card G ≤ ((Finset.Icc 1 M).lcm id)^(2*g)) := by
  classical
  -- The common multiple annihilates every element.
  intro G _ _ M g _ ho hb
  let n := (Finset.Icc 1 M).lcm id
  have hn : 0 < n := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    fun i hi => Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
  have hz : ∀ x : G, n • x = 0 := by
    intro x
    apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨addOrderOf_pos x, ho x⟩)
  simpa [hz] using hb n hn
