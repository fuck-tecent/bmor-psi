import Mathlib

private theorem exists_prime_semigroup_list (S : Set ℕ) {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure S) :
    ∃ L : List ℕ, (∀ x ∈ L, x ∈ S) ∧ L.sum = n := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨[x], fun y hy => by simp at hy; subst hy; exact hx, by simp⟩
  | zero => exact ⟨[], fun y hy => by simp at hy, rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Lx, hLx, hx⟩ := ihx
    obtain ⟨Ly, hLy, hy⟩ := ihy
    exact ⟨Lx ++ Ly, fun z hz => by
      simp only [List.mem_append] at hz
      exact hz.elim (hLx z) (hLy z), by simp [hx, hy]⟩

private theorem list_sum_ge_length_mul {p : ℕ} :
    ∀ L : List ℕ, (∀ x ∈ L, p ≤ x) → L.length * p ≤ L.sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx : p ≤ x := h x (by simp)
    have hxs : xs.length * p ≤ xs.sum :=
      list_sum_ge_length_mul xs (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem Conjectures.Goldbach.PrimeSemigroupGapBeforeNextPair : (by
  classical
  exact
    ∀ p q : ℕ, p.Prime → 37 ≤ p → q.Prime → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
      ∃ n : ℕ, p+2*q ≤ n+30 ∧ n < p+2*q ∧ Odd n ∧ 3 ∣ n ∧
        2*p ≤ n ∧ 5 ∣ (n-2*p) ∧
        n ∉ AddSubmonoid.closure {r : ℕ | r.Prime ∧ p ≤ r}) := by
  intro p q hp hp37 hq hpq hnext
  have hber : ∃ r : ℕ, r.Prime ∧ p < r ∧ r ≤ 2 * p :=
    Nat.exists_prime_lt_and_le_two_mul p (by omega)
  obtain ⟨r0, hr0_p, hpr0, hr02p⟩ := hber
  have hq_le_r0 : q ≤ r0 := by
    by_contra! hr0q
    exact hnext r0 hpr0 hr0q hr0_p
  have hq_ne_2p : q ≠ 2 * p := by
    intro heq
    have h2dvd : 2 ∣ q := ⟨p, by omega⟩
    have := hq.eq_one_or_self_of_dvd 2 h2dvd
    omega
  have hq_lt_2p : q < 2 * p := lt_of_le_of_ne (hq_le_r0.trans hr02p) hq_ne_2p
  let B : ℕ := p + 2 * q - 30
  let rem : ℕ := (15 + 6 * ((2 * p) % 5)) % 30
  let step : ℕ := (rem + 30 - B % 30) % 30
  let n : ℕ := B + step
  have hn_mod : n % 30 = rem := by
    dsimp [n, step]
    omega
  have hn_odd : Odd n := by
    rw [Nat.odd_iff]
    dsimp [rem] at hn_mod
    omega
  have hn_3 : 3 ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [rem] at hn_mod
    omega
  have hn_5 : 5 ∣ (n - 2 * p) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h2p_le : 2 * p ≤ n := by dsimp [n, B, step]; omega
    dsimp [rem] at hn_mod
    omega
  refine ⟨n, ?_, ?_, hn_odd, hn_3, ?_, hn_5, ?_⟩
  · dsimp [n, B, step]; omega
  · dsimp [n, B, step]; omega
  · dsimp [n, B, step]; omega
  · intro hn_mem
    obtain ⟨L, hL, hLsum⟩ := exists_prime_semigroup_list {r : ℕ | r.Prime ∧ p ≤ r} hn_mem
    have hL_ge_p : ∀ x ∈ L, p ≤ x := fun x hx => (hL x hx).2
    have hL_odd : ∀ x ∈ L, Odd x := fun x hx =>
      (hL x hx).1.odd_of_ne_two (by have := hL_ge_p x hx; omega)
    have hL_no5 : ∀ x ∈ L, ¬ (5 ∣ x) := by
      intro x hx h5
      have hx5 := (hL x hx).1.eq_one_or_self_of_dvd 5 h5
      have := hL_ge_p x hx
      omega
    have hL_split : ∀ x ∈ L, x = p ∨ q ≤ x := by
      intro x hx
      by_cases hxp : x = p
      · exact Or.inl hxp
      · right
        have hpx : p < x := lt_of_le_of_ne (hL_ge_p x hx) (Ne.symm hxp)
        by_contra! hxq
        exact hnext x hpx hxq (hL x hx).1
    have hlt5p : n < 5 * p := by dsimp [n, B, step]; omega
    have hlen_lt5 : L.length < 5 := by
      by_contra! h5
      have hge := list_sum_ge_length_mul L hL_ge_p
      have hmul : 5 * p ≤ L.length * p := Nat.mul_le_mul_right p h5
      omega
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
    · simp only [List.sum_nil] at hLsum
      dsimp [n, B, step] at hLsum
      omega
    · simp only [List.sum_singleton] at hLsum
      have ha3 : 3 = a := ((hL a (by simp)).1.eq_one_or_self_of_dvd 3 (by rw [hLsum]; exact hn_3)).resolve_left (by decide)
      have := hL_ge_p a (by simp)
      omega
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
      have hoa := hL_odd a (by simp)
      have hob := hL_odd b (by simp)
      have hev : Even (a + b) := hoa.add_odd hob
      rw [hLsum] at hev
      exact (Nat.not_even_iff_odd.mpr hn_odd) hev
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
      have ha := hL_split a (by simp)
      have hb := hL_split b (by simp)
      have hc := hL_split c (by simp)
      have hap := hL_ge_p a (by simp)
      have hbp := hL_ge_p b (by simp)
      have hcp := hL_ge_p c (by simp)
      have hn_lt : n < p + 2 * q := by dsimp [n, B, step]; omega
      rcases ha with ha_eq | haq <;> rcases hb with hb_eq | hbq <;> rcases hc with hc_eq | hcq
      · exact hL_no5 c (by simp) (by convert hn_5 using 1; omega)
      · exact hL_no5 c (by simp) (by convert hn_5 using 1; omega)
      · exact hL_no5 b (by simp) (by convert hn_5 using 1; omega)
      · omega
      · exact hL_no5 a (by simp) (by convert hn_5 using 1; omega)
      · omega
      · omega
      · omega
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
      have hoa := hL_odd a (by simp)
      have hob := hL_odd b (by simp)
      have hoc := hL_odd c (by simp)
      have hod := hL_odd d (by simp)
      have hev : Even (a + (b + (c + d))) := by
        simpa [add_assoc] using (hoa.add_odd hob).add (hoc.add_odd hod)
      rw [hLsum] at hev
      exact (Nat.not_even_iff_odd.mpr hn_odd) hev
    · simp only [List.length_cons] at hlen_lt5
      omega
