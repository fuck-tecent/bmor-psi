import Mathlib

private theorem memCastRange (p m : ℕ) (v : ZMod p) : (by classical exact
    (v ∈ (do let a ← Finset.range m; pure (a : ZMod p) : Finset (ZMod p))) ↔
      ∃ i : ℕ, i < m ∧ (i : ZMod p) = v) := by
  classical
  simp [Finset.bind_def, Finset.sup_eq_biUnion, Finset.pure_def, eq_comm]


theorem Conjectures.Goldbach.AcantCriticalG2 : (by
  classical
  exact ∀ (p k l : ℕ) [NeZero p], p.Prime → 1 ≤ k → 1 ≤ l → k+l-1 ≤ p → ∀ a b d : ZMod p, d ≠ 0 → (((Finset.range k).image (fun i => a+(i:ZMod p)*d)) ×ˢ ((Finset.range l).image (fun i => b+(i:ZMod p)*d))).image (fun x : ZMod p × ZMod p => x.1+x.2) = (Finset.range (k+l-1)).image (fun i => a+b+(i:ZMod p)*d)) := by
  classical
  intro p k l hp0 hp hk hl hsize a b d hd
  ext z
  simp only [Finset.mem_image, Finset.mem_product, memCastRange, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨_, ⟨i,hi,rfl⟩, rfl⟩, ⟨_, ⟨j,hj,rfl⟩, rfl⟩⟩, rfl⟩
    exact ⟨↑(i+j : ℕ), ⟨i+j, by omega,rfl⟩, by push_cast; ring⟩
  · rintro ⟨_, ⟨n,hn,rfl⟩, rfl⟩
    let i := min n (k-1)
    let j := n-i
    have hi : i < k := by dsimp [i]; omega
    have hj : j < l := by dsimp [j,i]; omega
    have h : n = i+j := by dsimp [j,i]; omega
    refine ⟨a+(i:ZMod p)*d, b+(j:ZMod p)*d, ⟨⟨_,⟨i,hi,rfl⟩,rfl⟩,⟨_,⟨j,hj,rfl⟩,rfl⟩⟩, ?_⟩
    rw [h, Nat.cast_add]
    ring
