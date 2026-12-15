import Mathlib

private def badFactor (x d : ℕ) : Bool :=
  Nat.ble 2 d && Nat.ble (d+1) x && Nat.beq (x % d) 0

private theorem exclude (x d : ℕ) (h : badFactor x d = true) (hx : Nat.Prime x) : False := by
  simp only [badFactor, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

private def scan (p : ℕ) : List ℕ → Bool
  | [] => Nat.ble 528653 p
  | d :: ds => (badFactor p d || badFactor (1057306-p) d) && scan (p+8192) ds

private def blocked (r : ℕ) : Prop :=
  ∀ t : ℕ, r + 8192*t < 528653 → Nat.Prime (r + 8192*t) →
    Nat.Prime (1057306-(r + 8192*t)) → False

private theorem soundScan (ds : List ℕ) (p : ℕ) (h : scan p ds = true) : blocked p := by
  induction ds generalizing p with
  | nil =>
    simp only [scan, Nat.ble_eq] at h
    intro t ht
    omega
  | cons d ds ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true] at h
    intro t ht hp hq
    cases t with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hp hq
      exact h.1.elim (fun e => exclude _ d e hp) (fun e => exclude _ d e hq)
    | succ t =>
      rw [show p + 8192*t.succ = p + 8192 + 8192*t by omega] at ht hp hq
      exact ih _ h.2 t ht hp hq

private theorem b413 : blocked 413 :=
  soundScan [7, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 137, 3, 3, 97, 3, 3, 67, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 443, 3, 3, 107, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 17, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 13, 3, 3, 7, 3] 413 rfl

private theorem b925 : blocked 925 :=
  soundScan [3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 59, 3, 3, 211, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 17, 3, 3, 503, 3, 3, 5, 3, 3, 5, 3, 3, 139, 3, 3, 7, 3, 3, 107, 3, 3, 5, 3, 3, 5, 3, 3, 353, 3, 3, 7, 3, 3, 23, 3, 3] 925 rfl

private theorem b1949 : blocked 1949 :=
  soundScan [389, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 23, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 181, 3, 3, 17, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 127, 3, 3, 11, 3, 3, 19, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 3, 7, 3, 3, 37, 3, 3, 5, 3] 1949 rfl

private theorem b2461 : blocked 2461 :=
  soundScan [3, 3, 5, 3, 3, 5, 3, 3, 97, 3, 3, 7, 3, 3, 31, 3, 3, 5, 3, 3, 5, 3, 3, 23, 3, 3, 7, 3, 3, 47, 3, 3, 5, 3, 3, 5, 3, 3, 211, 3, 3, 19, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 311, 3, 3, 73, 3, 3, 5, 3, 3] 2461 rfl

private theorem b2973 : blocked 2973 :=
  soundScan [3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 13, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 173, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 151, 3, 3, 29, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3, 3, 23, 3, 3, 179, 3, 3, 5, 3, 3, 5] 2973 rfl

private theorem b3997 : blocked 3997 :=
  soundScan [3, 3, 5, 3, 3, 11, 3, 3, 31, 3, 3, 359, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 13, 3, 3, 31, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 11, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 23, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3] 3997 rfl

private theorem b4509 : blocked 4509 :=
  soundScan [3, 5, 3, 3, 73, 3, 3, 11, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 13, 3, 3, 37, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3, 3, 7, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 17, 3, 3, 7, 3, 3, 19, 3, 3, 5, 3, 3, 5, 3, 3] 4509 rfl

private theorem b5021 : blocked 5021 :=
  soundScan [5, 3, 3, 17, 3, 3, 7, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 3, 11, 3, 3, 59, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 79, 3, 3, 13, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 563, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 43] 5021 rfl

private theorem b5533 : blocked 5533 :=
  soundScan [3, 3, 7, 3, 3, 19, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 3, 31, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 311, 3, 3, 13, 3, 3, 17, 3, 3, 5, 3, 3, 5, 3, 3, 53, 3, 3, 7, 3, 3, 211, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3] 5533 rfl

private theorem b6045 : blocked 6045 :=
  soundScan [3, 17, 3, 3, 7, 3, 3, 29, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3, 3, 7, 3, 3, 17, 3, 3, 5, 3, 3, 5, 3, 3, 31, 3, 3, 13, 3, 3, 19, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 31, 3, 3, 13, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3] 6045 rfl

private theorem b6557 : blocked 6557 :=
  soundScan [7, 3, 3, 163, 3, 3, 17, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 47, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 3, 23, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 29, 3, 3, 11, 3, 3, 13, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 7] 6557 rfl

private theorem b7069 : blocked 7069 :=
  soundScan [3, 3, 47, 3, 3, 379, 3, 3, 5, 3, 3, 5, 3, 3, 31, 3, 3, 7, 3, 3, 17, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 7, 3, 3, 83, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3, 3, 13, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 11, 3] 7069 rfl

private theorem b7581 : blocked 7581 :=
  soundScan [3, 601, 3, 3, 17, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 61, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 11, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 31, 3, 3, 13, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 101, 3, 3, 41, 3, 3] 7581 rfl

private theorem b8093 : blocked 8093 :=
  soundScan [11, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 107, 3, 3, 149, 3, 3, 23, 3, 3, 5, 3, 3, 5, 3, 3, 113, 3, 3, 7, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 3, 7, 3, 3, 67, 3, 3, 5, 3, 3, 5, 3, 3, 37, 3, 3, 17, 3, 3, 13] 8093 rfl

private theorem b5189 : blocked 5189 :=
  soundScan [11, 3, 3, 5, 3, 3, 5, 3, 3, 53, 3, 3, 7, 3, 3, 17, 3, 3, 5, 3, 3, 5, 3, 3, 283, 3, 3, 7, 3, 3, 23, 3, 3, 5, 3, 3, 5, 3, 3, 41, 3, 3, 311, 3, 3, 31, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 53, 3, 3, 89, 3, 3, 5] 5189 rfl

private theorem b5317 : blocked 5317 :=
  soundScan [3, 3, 5, 3, 3, 7, 3, 3, 13, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3, 3, 71, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 751, 3, 3, 11, 3, 3, 271, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 7, 3, 3, 19, 3, 3, 5, 3, 3, 5, 3] 5317 rfl

private theorem b5197 : blocked 5197 :=
  soundScan [3, 3, 5, 3, 3, 23, 3, 3, 7, 3, 3, 191, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 7, 3, 3, 37, 3, 3, 5, 3, 3, 5, 3, 3, 47, 3, 3, 727, 3, 3, 19, 3, 3, 5, 3, 3, 5, 3, 3, 7, 3, 3, 11, 3, 3, 43, 3, 3, 5, 3, 3, 5, 3] 5197 rfl

private theorem b5325 : blocked 5325 :=
  soundScan [3, 7, 3, 3, 11, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 17, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 181, 3, 3, 373, 3, 3, 11, 3, 3, 5, 3, 3, 5, 3, 3, 29, 3, 3, 7, 3, 3, 37, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 3] 5325 rfl


private def stepRule (a b c : ℕ) : Prop := ∃ p ∈ (Finset.Ico 5 (1057306/2)).filter
    (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (1057306-p)),
    p/2 % 16 = a ∧ p/32 % 16 = b ∧ p/512 % 16 = c

private theorem cannot {a b c : ℕ} (h : stepRule a b c)
    (hb : blocked (1+2*a+32*b+512*c)) : False := by
  obtain ⟨p, hm, ha, hd, hc⟩ := h
  obtain ⟨hi, hp, hq⟩ := Finset.mem_filter.mp hm
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
  have ho := hp.eq_two_or_odd
  have he : 1+2*a+32*b+512*c + 8192*(p/8192) = p := by omega
  specialize hb (p/8192)
  rw [he] at hb
  exact hb hu hp hq

private theorem firstRule {u : ℕ} (hu : u < 16) (h : stepRule 14 12 u) :
    u = 2 ∨ u = 6 := by
  by_contra hn
  have ne413 : u ≠ 0 := by
    intro e
    subst u
    exact cannot h b413
  have ne925 : u ≠ 1 := by
    intro e
    subst u
    exact cannot h b925
  have ne1949 : u ≠ 3 := by
    intro e
    subst u
    exact cannot h b1949
  have ne2461 : u ≠ 4 := by
    intro e
    subst u
    exact cannot h b2461
  have ne2973 : u ≠ 5 := by
    intro e
    subst u
    exact cannot h b2973
  have ne3997 : u ≠ 7 := by
    intro e
    subst u
    exact cannot h b3997
  have ne4509 : u ≠ 8 := by
    intro e
    subst u
    exact cannot h b4509
  have ne5021 : u ≠ 9 := by
    intro e
    subst u
    exact cannot h b5021
  have ne5533 : u ≠ 10 := by
    intro e
    subst u
    exact cannot h b5533
  have ne6045 : u ≠ 11 := by
    intro e
    subst u
    exact cannot h b6045
  have ne6557 : u ≠ 12 := by
    intro e
    subst u
    exact cannot h b6557
  have ne7069 : u ≠ 13 := by
    intro e
    subst u
    exact cannot h b7069
  have ne7581 : u ≠ 14 := by
    intro e
    subst u
    exact cannot h b7581
  have ne8093 : u ≠ 15 := by
    intro e
    subst u
    exact cannot h b8093
  omega

theorem Conjectures.Cuts.Refute5afe81b5dd00cf508a2bdd5b : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Ico 5 (n/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        let m := 2^(k/5)
        let rule := fun a b c : ℕ => ∃ p ∈ P,
          p/2 % m = a ∧ p/(2*m) % m = b ∧ p/(2*m*m) % m = c
        ∀ a < m, ∀ b < m, ∀ c < m, ∀ d < m, ∀ z < m,
          ∃ u < m, ∃ v < m, rule a b u ∧ rule c d v ∧ rule u v z) := by
  intro h
  obtain ⟨u, hu, v, hv, ha, hb, hc⟩ :=
    h 20 (by omega) 1057306 (by norm_num) (by norm_num) ⟨528653, rfl⟩
      14 (by norm_num) 12 (by norm_num) 14 (by norm_num) 12 (by norm_num) 10 (by norm_num)
  rcases firstRule hu ha with rfl | rfl <;> rcases firstRule hv hb with rfl | rfl
  · exact cannot (a := 2) (b := 2) (c := 10) hc b5189
  · exact cannot (a := 2) (b := 6) (c := 10) hc b5317
  · exact cannot (a := 6) (b := 2) (c := 10) hc b5197
  · exact cannot (a := 6) (b := 6) (c := 10) hc b5325
