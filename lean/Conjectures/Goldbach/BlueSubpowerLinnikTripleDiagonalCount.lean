import Mathlib

namespace BlueSubpowerLinnikTripleDiagonalCountAux

def dec2 (R : ℕ) : ℕ × ℕ :=
  if 2 ^ Nat.log 2 R = R then (Nat.log 2 R - 1, Nat.log 2 R - 1)
  else (Nat.log 2 R, Nat.log 2 (R - 2 ^ Nat.log 2 R))

lemma dec2_spec (y z : ℕ) (h : z ≤ y) : dec2 (2 ^ y + 2 ^ z) = (y, z) := by
  rcases h.lt_or_eq with h | h
  · have h1 : 2 ^ z < 2 ^ y := Nat.pow_lt_pow_right (by norm_num) h
    have hp : 0 < 2 ^ z := by positivity
    have hl : Nat.log 2 (2 ^ y + 2 ^ z) = y := by
      have h4 : 2 ^ (y + 1) = 2 * 2 ^ y := by ring
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.le_add_right _ _
      · rw [h4]; omega
    have hne : 2 ^ Nat.log 2 (2 ^ y + 2 ^ z) ≠ 2 ^ y + 2 ^ z := by rw [hl]; omega
    rw [hl] at hne
    simp only [dec2, hl, Nat.add_sub_cancel_left, Nat.log_pow (by norm_num : 1 < 2), if_neg hne]
  · subst h
    have : 2 ^ z + 2 ^ z = 2 ^ (z + 1) := by rw [pow_succ]; ring
    rw [this]
    simp [dec2, Nat.log_pow (by norm_num : 1 < 2)]

def dec3 (S e : ℕ) : Fin 3 → ℕ :=
  ![Nat.log 2 S - e, (dec2 (S - 2 ^ (Nat.log 2 S - e))).1, (dec2 (S - 2 ^ (Nat.log 2 S - e))).2]

lemma dec3_spec (x y z : ℕ) (hxy : y ≤ x) (hyz : z ≤ y) :
    ∃ e < 2, dec3 (2 ^ x + 2 ^ y + 2 ^ z) e = ![x, y, z] := by
  have h1 : 2 ^ y ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hxy
  have h2 : 2 ^ z ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hyz
  have hS1 : 2 ^ x ≤ 2 ^ x + 2 ^ y + 2 ^ z := by
    rw [Nat.add_assoc]; exact Nat.le_add_right _ _
  have h4 : 2 ^ (x + 1 + 1) = 4 * 2 ^ x := by ring
  have hpx : 0 < 2 ^ x := by positivity
  have hS2 : 2 ^ x + 2 ^ y + 2 ^ z < 2 ^ (x + 1 + 1) := by rw [h4]; omega
  have hl1 : x ≤ Nat.log 2 (2 ^ x + 2 ^ y + 2 ^ z) :=
    Nat.le_log_of_pow_le (by norm_num) hS1
  have hl2 : Nat.log 2 (2 ^ x + 2 ^ y + 2 ^ z) < x + 2 :=
    Nat.log_lt_of_lt_pow (by positivity) hS2
  refine ⟨Nat.log 2 (2 ^ x + 2 ^ y + 2 ^ z) - x, by omega, ?_⟩
  have hx : Nat.log 2 (2 ^ x + 2 ^ y + 2 ^ z) - (Nat.log 2 (2 ^ x + 2 ^ y + 2 ^ z) - x) = x := by
    omega
  have hR : 2 ^ x + 2 ^ y + 2 ^ z - 2 ^ x = 2 ^ y + 2 ^ z := by omega
  simp only [dec3, hx, hR, dec2_spec y z hyz]

def P : ℕ → (Fin 3 → ℕ) → (Fin 3 → ℕ)
  | 0, v => ![v 0, v 1, v 2]
  | 1, v => ![v 0, v 2, v 1]
  | 2, v => ![v 1, v 0, v 2]
  | 3, v => ![v 2, v 0, v 1]
  | 4, v => ![v 1, v 2, v 0]
  | _, v => ![v 2, v 1, v 0]

lemma fiber (b : Fin 3 → ℕ) :
    ∃ k < 6, ∃ e < 2, b = P k (dec3 (∑ i, 2 ^ (b i)) e) := by
  have hs : ∑ i, 2 ^ (b i) = 2 ^ b 0 + 2 ^ b 1 + 2 ^ b 2 := by
    simp [Fin.sum_univ_three]
  rw [hs]
  rcases le_total (b 1) (b 0) with h01 | h01
  · rcases le_total (b 2) (b 1) with h12 | h12
    · obtain ⟨e, he, hd⟩ := dec3_spec (b 0) (b 1) (b 2) h01 h12
      refine ⟨0, by norm_num, e, he, ?_⟩
      rw [hd]; funext i; fin_cases i <;> rfl
    · rcases le_total (b 2) (b 0) with h02 | h02
      · obtain ⟨e, he, hd⟩ := dec3_spec (b 0) (b 2) (b 1) h02 h12
        refine ⟨1, by norm_num, e, he, ?_⟩
        rw [show 2 ^ b 0 + 2 ^ b 1 + 2 ^ b 2 = 2 ^ b 0 + 2 ^ b 2 + 2 ^ b 1 by ring]
        rw [hd]; funext i; fin_cases i <;> rfl
      · obtain ⟨e, he, hd⟩ := dec3_spec (b 2) (b 0) (b 1) h02 h01
        refine ⟨4, by norm_num, e, he, ?_⟩
        rw [show 2 ^ b 0 + 2 ^ b 1 + 2 ^ b 2 = 2 ^ b 2 + 2 ^ b 0 + 2 ^ b 1 by ring]
        rw [hd]; funext i; fin_cases i <;> rfl
  · rcases le_total (b 2) (b 0) with h02 | h02
    · obtain ⟨e, he, hd⟩ := dec3_spec (b 1) (b 0) (b 2) h01 h02
      refine ⟨2, by norm_num, e, he, ?_⟩
      rw [show 2 ^ b 0 + 2 ^ b 1 + 2 ^ b 2 = 2 ^ b 1 + 2 ^ b 0 + 2 ^ b 2 by ring]
      rw [hd]; funext i; fin_cases i <;> rfl
    · rcases le_total (b 2) (b 1) with h12 | h12
      · obtain ⟨e, he, hd⟩ := dec3_spec (b 1) (b 2) (b 0) h12 h02
        refine ⟨3, by norm_num, e, he, ?_⟩
        rw [show 2 ^ b 0 + 2 ^ b 1 + 2 ^ b 2 = 2 ^ b 1 + 2 ^ b 2 + 2 ^ b 0 by ring]
        rw [hd]; funext i; fin_cases i <;> rfl
      · obtain ⟨e, he, hd⟩ := dec3_spec (b 2) (b 1) (b 0) h12 h01
        refine ⟨5, by norm_num, e, he, ?_⟩
        rw [show 2 ^ b 0 + 2 ^ b 1 + 2 ^ b 2 = 2 ^ b 2 + 2 ^ b 1 + 2 ^ b 0 by ring]
        rw [hd]; funext i; fin_cases i <;> rfl

end BlueSubpowerLinnikTripleDiagonalCountAux

open BlueSubpowerLinnikTripleDiagonalCountAux in
theorem Conjectures.Goldbach.BlueSubpowerLinnikTripleDiagonalCount : (by
  classical
  exact
    ∀ L : ℕ,
      let A := Finset.Icc 1 L
      let K := Fintype.piFinset (fun _ : Fin 3 => A)
      let s := fun a : Fin 3 → ℕ => ∑ i, (2 : ℕ)^(a i)
      ((K.product K).filter (fun z => s z.1 = s z.2)).card ≤ 18*L^3) := by
  classical
  intro L A K s
  set D := (K.product K).filter (fun z => s z.1 = s z.2) with hD
  have hcard : D.card = ∑ a ∈ K, (D.filter (fun z => z.1 = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun z hz => by
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
  have hfib : ∀ a ∈ K, (D.filter (fun z => z.1 = a)).card ≤ 12 := by
    intro a _
    have hsub : D.filter (fun z => z.1 = a) ⊆
        ((Finset.range 6) ×ˢ (Finset.range 2)).image
          (fun c => (a, P c.1 (dec3 (s a) c.2))) := by
      intro z hz
      obtain ⟨hz', h1⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hs⟩ := Finset.mem_filter.mp hz'
      obtain ⟨k, hk, e, he, hb⟩ := fiber z.2
      rw [Finset.mem_image]
      refine ⟨(k, e), by simp [hk, he], ?_⟩
      rw [← h1, hs]
      exact (Prod.ext rfl hb.symm)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ((Finset.range 6) ×ˢ (Finset.range 2)).card := Finset.card_image_le
      _ = 12 := by simp
  have hK : K.card = L ^ 3 := by simp [K, A, Fintype.card_piFinset]
  calc D.card = _ := hcard
    _ ≤ ∑ _a ∈ K, 12 := Finset.sum_le_sum hfib
    _ = 12 * L ^ 3 := by rw [Finset.sum_const, hK, smul_eq_mul, mul_comm]
    _ ≤ 18 * L ^ 3 := by gcongr; norm_num
