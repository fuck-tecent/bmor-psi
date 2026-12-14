import Mathlib

private theorem memCastRange (p m : ℕ) (v : ZMod p) : (by classical exact
    (v ∈ (do let a ← Finset.range m; pure (a : ZMod p) : Finset (ZMod p))) ↔
      ∃ i : ℕ, i < m ∧ (i : ZMod p) = v) := by
  classical
  simp [Finset.bind_def, Finset.sup_eq_biUnion, Finset.pure_def, eq_comm]

private theorem progressionSum : (by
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

private theorem progressionCard (p m : ℕ) [NeZero p] [Fact p.Prime]
    (hm : m ≤ p) (a d : ZMod p) (hd : d ≠ 0) : (by classical exact
    ((Finset.range m).image (fun i => a+(i:ZMod p)*d)).card = m) := by
  classical
  let f := fun i : ℕ => a+(i:ZMod p)*d
  have he : ((Finset.range m).image (fun i => a+(i:ZMod p)*d)) = (Finset.range m).image f := by
    ext z
    simp only [Finset.mem_image, memCastRange, Finset.mem_range]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have h : (i : ZMod p) = j := mul_right_cancel₀ hd (add_left_cancel hij)
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hm),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)] using hv


theorem Conjectures.Goldbach.AcantCriticalS10 : (by
  classical
  exact ∀ (p k : ℕ) [NeZero p], p.Prime → 1 ≤ k → 2*k-1 ≤ p → ∀ a d : ZMod p, d ≠ 0 → ((((Finset.range k).image (fun i => a+(i:ZMod p)*d)) ×ˢ ((Finset.range k).image (fun i => a+(i:ZMod p)*d))).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = 2*(((Finset.range k).image (fun i => a+(i:ZMod p)*d)).card)-1) := by
  classical
  intro p k h0 hp hk hsize a d hd
  letI : Fact p.Prime := ⟨hp⟩
  rw [progressionSum p k k hp hk hk (by omega) a a d hd,
    progressionCard p (k+k-1) (by omega) (a+a) d hd,
    progressionCard p k (by omega) a d hd]
  omega
