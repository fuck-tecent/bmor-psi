import Mathlib

theorem Conjectures.Goldbach.Gs08GridPacking : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; ∀ d : ℝ, 0 < d → d < 1/2 → ∀ m : ℕ, 0 < m → ∀ b : ℝ, ((((Finset.range m).filter (fun j => H 1 b d ((j:ℝ)/m))).card):ℝ) ≤ 2*d*m+1) := by
  classical
  intro H d hd _ m hm b
  let s := (Finset.range m).filter (fun (j : ℕ) => H 1 b d ((j:ℝ)/m))
  have hit (j : ℕ) (hj : j ∈ s) : ∃ z : ℤ, |(j:ℝ)/m-b-z| ≤ d := by
    have h := (Finset.mem_filter.mp hj).2
    simpa [H] using h
  let z (j : ℕ) : ℤ := if hj : j ∈ s then (hit j hj).choose else 0
  let f (j : ℕ) : ℤ := j - z j * (m:ℤ)
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc : s.card ≤ (Finset.Icc ⌈(b-d)*m⌉ ⌊(b+d)*m⌋).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      change j ∈ s at hj
      have h : |(j:ℝ)/m-b-z j| ≤ d := by
        simp only [z, dite_eq_left hj]
        exact (hit j hj).choose_spec
      have hl := mul_le_mul_of_nonneg_right (abs_le.mp h).1 mp.le
      have hu := mul_le_mul_of_nonneg_right (abs_le.mp h).2 mp.le
      have he := div_mul_cancel₀ (j:ℝ) mp.ne'
      rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      dsimp [f]
      push_cast
      constructor <;> linarith
    · have rem (j : ℕ) (hj : j ∈ s) : f j % (m:ℤ) = j := by
        have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rw [show f j = (j:ℤ) - z j * m from rfl, Int.sub_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      intro i hi j hj e
      exact Int.ofNat_inj.mp ((rem i hi).symm.trans ((congrArg (fun x : ℤ => x % m) e).trans (rem j hj)))
  rw [Int.card_Icc] at hc
  refine le_trans (b := (s.card : ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    refine le_trans ?_ (Finset.card_image_le (s := s) (f := fun j : ℕ => (j:ℝ)))
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    rw [bind_pure_comp] at hx
    change x ∈ (Finset.range m).image (fun j : ℕ => (j:ℝ)) at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj,hp⟩, rfl⟩
  apply le_trans (Nat.cast_le.mpr hc)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (show 0 ≤ ⌊(b+d)*m⌋ + 1 - ⌈(b-d)*m⌉ by
    have he : ⌈(b-d)*m⌉ ≤ ⌊(b+d)*m⌋ + 1 := by
      rw [Int.ceil_le]
      push_cast
      nlinarith [Int.lt_floor_add_one ((b+d)*m)]
    omega)]
  push_cast
  linarith [Int.floor_le ((b+d)*m), Int.le_ceil ((b-d)*m)]
