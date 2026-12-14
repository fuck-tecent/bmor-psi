import Mathlib

private theorem smoothDilPos {d m : ℕ} (hd : 0 < d) :
    0 < d * m ↔ 0 < m := by
  constructor
  · intro h
    by_contra hm
    rw [Nat.eq_zero_of_not_pos hm, Nat.mul_zero] at h
    exact Nat.lt_irrefl 0 h
  · exact Nat.mul_pos hd

private theorem smoothDilBound {X : ℝ} {a d : ℕ} (hX : 0 ≤ X)
    (ha : 0 < a) (hd : 0 < d) (m : ℕ) :
    d * m ≤ ⌊X / (a : ℝ)⌋₊ ↔ m ≤ ⌊X / ((a * d : ℕ) : ℝ)⌋₊ := by
  rw [Nat.le_floor_iff (by positivity), Nat.le_floor_iff (by positivity),
    Nat.cast_mul, Nat.cast_mul, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  ring_nf

theorem Conjectures.Erdos.SmoothTriplesDilatedPatternPrefixCancellation : (by
  classical
  exact
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let x : ℝ → ℕ → ℤ := fun X n => if 0 < n ∧ S X n then 1 else 0
    (∀ X : ℝ, 9 ≤ X → ∀ d ∈ ({2, 3} : Finset ℕ), ∀ m : ℕ, x X (d * m) = x X m) ∧
    (∀ (X : ℝ) (a d : ℕ), 0 ≤ X → 0 < a → d ∈ ({2, 3} : Finset ℕ) →
      ∀ y : ℕ → ℤ, (∀ m : ℕ, y (d * m) = y m) →
      ∀ T : ℕ → ℤ → ℤ,
      let I : ℕ → Finset ℕ := fun b => Finset.Icc 1 ⌊X / (b : ℝ)⌋₊
      let code : ℕ → ℕ → ℤ := fun f n =>
        ∑ j ∈ Finset.range (10 / d + 1), (2 : ℤ)^j * y (n - f * j)
      ((∑ n ∈ I a, if n % d = 0 then T ((n % 12) / d) (code d n) else 0) =
        ∑ m ∈ I (a * d), T ((m % 12) % (12 / d)) (code 1 m)) ∧
      ((∑ n ∈ I a, if n % d = 0 then y n * y (n - d) * y (n - 2 * d) else 0) =
        ∑ m ∈ I (a * d), y m * y (m - 1) * y (m - 2)))) := by
  classical
  constructor
  · intro X hX d hd m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have hd0 : 0 < d := by omega
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hm, hs⟩
      exact ⟨(smoothDilPos hd0).mp hm, fun p hp hpm =>
        hs p hp (dvd_mul_of_dvd_right hpm d)⟩
    · rintro ⟨hm, hs⟩
      refine ⟨(smoothDilPos hd0).mpr hm, ?_⟩
      intro p hp hpm
      rcases hp.dvd_mul.mp hpm with hpd | hpm'
      · have hle := Nat.le_of_dvd hd0 hpd
        have hs2 : p ^ 2 ≤ 9 := Nat.pow_le_pow_left (show p ≤ 3 by omega) 2
        exact le_trans (by exact_mod_cast hs2) hX
      · exact hs p hp hpm'
  · intro X a d hX ha hd y hy T I code
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have hd0 : 0 < d := by omega
    have hmem (m : ℕ) : d * m ∈ I a ↔ m ∈ I (a * d) := by
      dsimp only [I]
      rw [Finset.mem_Icc, Finset.mem_Icc]
      exact and_congr (smoothDilPos hd0) (smoothDilBound hX ha hd0 m)
    have himage : (I a).filter (fun n => n % d = 0) =
        (I (a * d)).image (fun m => d * m) := by
      ext n
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hn, hz⟩
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hz
        exact ⟨m, (hmem m).mp hn, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(hmem m).mpr hm, Nat.mod_eq_zero_of_dvd (dvd_mul_right d m)⟩
    have hinj : Set.InjOn (fun m : ℕ => d * m) (I (a * d)) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd0 h
    have hshift (m k : ℕ) : y (d * m - d * k) = y (m - k) := by
      rw [← Nat.mul_sub, hy]
    constructor
    · rw [← Finset.sum_filter, himage, Finset.sum_image hinj]
      refine Finset.sum_congr rfl ?_
      intro m _
      have hr : (d * m % 12) / d = (m % 12) % (12 / d) := by
        rcases hd with rfl | rfl <;> omega
      have hc : code d (d * m) = code 1 m := by
        dsimp only [code]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hshift, Nat.one_mul]
      rw [hr, hc]
    · rw [← Finset.sum_filter, himage, Finset.sum_image hinj]
      refine Finset.sum_congr rfl ?_
      intro m _
      have hs : y (d * m - d) = y (m - 1) := by
        simpa only [Nat.mul_one] using hshift m 1
      rw [hy, hs, Nat.mul_comm 2 d, hshift]
