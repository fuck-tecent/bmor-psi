import Mathlib

theorem Conjectures.Goldbach.R32A4Complement : (by
    classical
    have A4 : ℕ → Prop := fun n => ∃ (k : ℕ) (f : ℕ → ℕ),
      (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 4 ^ i
    exact ∀ n : ℕ, (¬ ∃ a b : ℕ, A4 a ∧ A4 b ∧ a + b = n) ↔ ∃ d ∈ Nat.digits 4 n, d = 3) := by
  intro A4 n
  have key : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i, f i ≤ 2) → (∀ i, k ≤ i → f i = 0) →
      ∀ d ∈ Nat.digits 4 (∑ i ∈ Finset.range k, f i * 4 ^ i), d ≤ 2 := by
    intro k
    induction k with
    | zero =>
      intro f _ _ d hd
      simp at hd
    | succ k ih =>
      intro f hf1 hf2 d hd
      have hsplit : (∑ i ∈ Finset.range (k + 1), f i * 4 ^ i) =
          f 0 + 4 * ∑ i ∈ Finset.range k, f (i + 1) * 4 ^ i := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        have h4 : (∑ i ∈ Finset.range k, f (i + 1) * 4 ^ (i + 1)) =
            4 * ∑ i ∈ Finset.range k, f (i + 1) * 4 ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ]
          ring
        rw [h4, add_comm]
      rw [hsplit] at hd
      have hfb : f 0 < 4 := by
        have := hf1 0
        omega
      by_cases hz : f 0 = 0 ∧ (∑ i ∈ Finset.range k, f (i + 1) * 4 ^ i) = 0
      · have h0 : f 0 + 4 * ∑ i ∈ Finset.range k, f (i + 1) * 4 ^ i = 0 := by
          rcases hz with ⟨h1, h2⟩
          rw [h1, h2]
        rw [h0] at hd
        simp at hd
      · have hd' : Nat.digits 4 (f 0 + 4 * ∑ i ∈ Finset.range k, f (i + 1) * 4 ^ i) =
            f 0 :: Nat.digits 4 (∑ i ∈ Finset.range k, f (i + 1) * 4 ^ i) :=
          Nat.digits_add 4 (by omega) (f 0) _ hfb (by omega)
        rw [hd'] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hf1 0
        · exact ih (fun i => f (i + 1)) (fun i => hf1 (i + 1))
            (fun i hi => hf2 (i + 1) (by omega)) d hd
  have key2 : ∀ M : List ℕ,
      (∑ i ∈ Finset.range M.length, M.getD i 0 * 4 ^ i) = Nat.ofDigits 4 M := by
    intro M
    induction M with
    | nil => simp
    | cons d tl ih2 =>
      calc (∑ i ∈ Finset.range (d :: tl).length, (d :: tl).getD i 0 * 4 ^ i)
          = (∑ i ∈ Finset.range tl.length, tl.getD i 0 * 4 ^ (i + 1)) + d := by
              rw [List.length_cons, Finset.sum_range_succ']
              simp
        _ = 4 * (∑ i ∈ Finset.range tl.length, tl.getD i 0 * 4 ^ i) + d := by
              rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [pow_succ]
              ring
        _ = 4 * Nat.ofDigits 4 tl + d := by rw [ih2]
        _ = Nat.ofDigits 4 (d :: tl) := by simp [Nat.ofDigits]; ring
  constructor
  · intro h
    classical
    by_contra h2
    apply h
    have hne : ∀ d ∈ Nat.digits 4 n, d ≠ 3 := fun d hd h3 => h2 ⟨d, hd, h3⟩
    let L := Nat.digits 4 n
    let f : ℕ → ℕ := fun i => L.getD i 0
    have hf2 : ∀ i, L.length ≤ i → f i = 0 := by
      intro i hi
      show L.getD i 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
      rfl
    have hf1 : ∀ i, f i ≤ 2 := by
      intro i
      rcases lt_or_ge i L.length with hi | hi
      · have hmem : f i ∈ L := by
          show L.getD i 0 ∈ L
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          exact List.getElem_mem hi
        have hlt : f i < 4 := Nat.digits_lt_base (by omega) hmem
        have hne3 := hne (f i) hmem
        omega
      · rw [hf2 i hi]
        omega
    have hn : n = ∑ i ∈ Finset.range L.length, f i * 4 ^ i := by
      rw [key2 L, Nat.ofDigits_digits]
    refine ⟨∑ i ∈ Finset.range L.length, min (f i) 1 * 4 ^ i,
      ∑ i ∈ Finset.range L.length, (f i - min (f i) 1) * 4 ^ i, ?_, ?_, ?_⟩
    · exact ⟨L.length, fun i => min (f i) 1, fun _ => Nat.min_le_right _ _,
        fun i hi => by dsimp only; rw [hf2 i hi]; simp, rfl⟩
    · exact ⟨L.length, fun i => f i - min (f i) 1, fun i => by
        have h := hf1 i
        dsimp only
        rcases le_total (f i) 1 with h1 | h1
        · rw [Nat.min_eq_left h1]
          omega
        · rw [Nat.min_eq_right h1]
          omega, fun i hi => by dsimp only; rw [hf2 i hi]; simp, rfl⟩
    · rw [hn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hf1 i
      rw [← add_mul]
      congr 1
      omega
  · rintro ⟨d, hd, hd3⟩
    rintro ⟨a, b, ha, hb, hab⟩
    rcases ha with ⟨ka, fa, hfa1, hfa0, rfl⟩
    rcases hb with ⟨kb, fb, hfb1, hfb0, rfl⟩
    have ha' : (∑ i ∈ Finset.range ka, fa i * 4 ^ i) =
        ∑ i ∈ Finset.range (max ka kb), fa i * 4 ^ i := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left ka kb)) ?_
      intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [hfa0 i hi, zero_mul]
    have hb' : (∑ i ∈ Finset.range kb, fb i * 4 ^ i) =
        ∑ i ∈ Finset.range (max ka kb), fb i * 4 ^ i := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right ka kb)) ?_
      intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [hfb0 i hi, zero_mul]
    have hn : n = ∑ i ∈ Finset.range (max ka kb), (fa i + fb i) * 4 ^ i := by
      rw [← hab, ha', hb', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_mul]
    rw [hn] at hd
    have hle : d ≤ 2 := key (max ka kb) (fun i => fa i + fb i)
      (fun i => by
        have := hfa1 i
        have := hfb1 i
        omega)
      (fun i hi => by
        rw [hfa0 i (by omega), hfb0 i (by omega)]) d hd
    omega
