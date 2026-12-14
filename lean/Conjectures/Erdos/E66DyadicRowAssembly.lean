import Mathlib

theorem Conjectures.Erdos.E66DyadicRowAssembly : (by
    classical
    exact ∀ (f g : ℕ → ℝ) (m n : ℕ), 0 < m → 2 * m ≤ n → n < 4 * m →
      let below := fun (t : ℕ) (u : ℕ → ℝ) (a : ℕ) =>
        if a < t then u a else 0
      let block := fun (t : ℕ) (u : ℕ → ℝ) (a : ℕ) =>
        if t ≤ a ∧ a < 2 * t then u a else 0
      let conv := fun (u v : ℕ → ℝ) =>
        Finset.sum (Finset.range (n + 1)) (fun a => u a * v (n - a))
      let mixed := fun (t : ℕ) => conv (below t f) (block t f) -
        conv (below t g) (block t g)
      let same := fun (t : ℕ) => conv (block t f) (block t f) -
        conv (block t g) (block t g)
      conv f f - conv g g =
        2 * mixed (2 * m) + same m + (if n + 1 < 3 * m then 2 * mixed m else 0)) := by
  intro f g m n hm hlo hhi below block conv mixed same
  have swap (u v : ℕ → ℝ) : conv u v = conv v u := by
    unfold conv
    rw [← Finset.sum_range_reflect (fun a => u a * v (n-a)) (n+1)]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have := Finset.mem_range.mp ha
    rw [show n+1-1-a = n-a by omega, show n-(n-a) = a by omega, mul_comm]
  have split (u : ℕ → ℝ) : conv u u =
      conv (below (2*m) u) (block (2*m) u) + conv (block (2*m) u) (below (2*m) u) +
      conv (block m u) (block m u) + conv (below m u) (block m u) + conv (block m u) (below m u) := by
    unfold conv
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have := Finset.mem_range.mp ha
    dsimp only [below, block]
    split_ifs <;> first | omega | ring
  have vanish (u : ℕ → ℝ) (h : ¬ n+1 < 3*m) : conv (below m u) (block m u) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    dsimp only [below, block]
    split_ifs <;> first | omega | ring
  unfold mixed same
  rw [split f, split g, swap (block (2*m) f), swap (block (2*m) g),
      swap (block m f) (below m f), swap (block m g) (below m g)]
  split
  · ring
  · rename_i h
    rw [vanish f h, vanish g h]
    ring
