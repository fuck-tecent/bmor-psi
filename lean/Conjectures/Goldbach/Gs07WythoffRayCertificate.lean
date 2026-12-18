import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffRayCertificate : (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let m := 3*k
      let r := fun p : ℕ => (P.filter (fun q => q<p)).card % m
      ∀ t < m,
      let S := ((P.filter (fun p => n-p ∈ P)).image (fun p => (r p,r (n-p)))).filter
          (fun z => z.1 ≠ z.2 ∧ z.1 ≠ t ∧ z.2 ≠ t)
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ j : ℕ, 0 < j →
        let T := S.filter (fun z => j<g z)
        (∃ a : ℕ × ℕ → ℕ × ℕ, (∀ z ∈ T, a z ∈ N z ∧ g (a z)=j) ∧
          ∀ w ∈ S, (T.filter (fun z => a z=w)).card ≤ k) →
        3*k^2 ≤ 2*T.card → 3*k ≤ 2*(S.filter (fun z => g z=j)).card) := by
  classical
  intro n _ _ k P m r t _ S N H g _ j _ T ha h
  obtain ⟨a, ham, hac⟩ := ha
  let U := S.filter (fun w => g w = j)
  have hm : ∀ z ∈ T, a z ∈ U := by
    intro z hz
    obtain ⟨hw, he⟩ := ham z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, he⟩
  have hc : T.card ≤ k * U.card :=
    Finset.card_le_mul_card_image_of_maps_to hm k
      (fun w hw => hac w (Finset.mem_filter.mp hw).1)
  by_cases hk : k = 0
  · rw [hk, Nat.mul_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
  change k * (3 * k) ≤ k * (2 * U.card)
  calc
    k * (3 * k) = 3 * k ^ 2 := by ring
    _ ≤ 2 * T.card := h
    _ ≤ 2 * (k * U.card) := Nat.mul_le_mul_left 2 hc
    _ = k * (2 * U.card) := Nat.mul_left_comm _ _ _
