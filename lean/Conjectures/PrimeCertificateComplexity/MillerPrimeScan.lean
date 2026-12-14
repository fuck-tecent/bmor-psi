import Mathlib

private theorem descend_squares {K : Type} [Field K] (u : K) (s : ℕ)
    (h : u ^ (2 ^ s) = 1) : u = 1 ∨ ∃ j < s, u ^ (2 ^ j) = -1 := by
  induction s with
  | zero => left; simpa using h
  | succ s ih =>
    rw [pow_succ, pow_mul, sq_eq_one_iff] at h
    rcases h with h | h
    · rcases ih h with h | ⟨j, hj, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, he⟩
    · exact Or.inr ⟨s, by omega, h⟩

private theorem prime_passes {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p) :
    let s := (p-1).factorization 2
    let d := (p-1) / 2^s
    a^d % p = 1 ∨ ∃ j < s, a^(2^j*d) % p = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let s := (p-1).factorization 2
  let d := (p-1)/2^s
  have hd : d * 2^s = p-1 := Nat.div_mul_cancel (Nat.ordProj_dvd ..)
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha hap
  have hn := ZMod.pow_card_sub_one_eq_one ha0
  have h : ((a : ZMod p)^d)^(2^s) = 1 := by rwa [← pow_mul, hd]
  rcases descend_squares _ _ h with h1 | ⟨j, hj, h1⟩
  · left
    have e : ((a^d : ℕ) : ZMod p) = 1 := by simpa using h1
    have hh := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_one] at hh
    exact hh
  · refine Or.inr ⟨j, hj, ?_⟩
    have e : ((a^(2^j*d) : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_pow, Nat.mul_comm, pow_mul]
      exact h1
    have hh := congrArg ZMod.val e
    have hneg : (-1 : ZMod p).val = p-1 := by cases p <;> simp [ZMod.val_neg_one] at *
    simpa only [ZMod.val_natCast, hneg] using hh

theorem Conjectures.PrimeCertificateComplexity.MillerPrimeScan : (by
  classical
  exact
    let cap := fun n : ℕ => min (n-2) ⌊2 * (Real.log n)^2⌋₊
    let passes := fun n a : ℕ =>
      let s := (n-1).factorization 2
      let d := (n-1) / 2^s
      a^d % n = 1 ∨ ∃ j < s, a^(2^j*d) % n = n-1
    ∀ p : ℕ, p.Prime → 3 < p →
      (∀ a ∈ Finset.Icc 2 (cap p), passes p a) ∧
      (((List.range (cap p-1)).map (fun i => i+2)).takeWhile
        (fun a => decide (passes p a))).length = cap p - 1) := by
  classical
  intro cap passes p hp hlarge
  have bound : cap p ≤ p-2 := min_le_left ..
  have good (a : ℕ) (ha : a ∈ Finset.Icc 2 (cap p)) : passes p a := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ha
    exact prime_passes hp (by omega) (by omega)
  refine ⟨good, ?_⟩
  rw [(List.takeWhile_eq_self_iff ..).mpr ?_]
  · simp
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hi
    exact decide_eq_true (good _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
