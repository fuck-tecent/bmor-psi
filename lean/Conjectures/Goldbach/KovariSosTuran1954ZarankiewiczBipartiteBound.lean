import Mathlib

namespace KST
open Finset

theorem main (s t m n : ℕ) (E : Finset (Fin m × Fin n)) (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hno : ¬ ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
      A.card = s ∧ B.card = t ∧ ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ E) :
    (E.card : ℝ) ≤
      (((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ))) * (m : ℝ) * ((n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) +
      ((s - 1 : ℕ) : ℝ) * (n : ℝ) := by
  classical
  set N : Fin n → Finset (Fin m) := fun b => univ.filter (fun a => (a, b) ∈ E) with hN
  have h1 : E.card = ∑ b : Fin n, (N b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun x _ => mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · rintro ⟨a, b'⟩ hx
      simp only [mem_filter] at hx
      obtain ⟨hx1, rfl⟩ := hx
      simp [hN, hx1]
    · rintro ⟨a, b'⟩ hx ⟨a2, b2⟩ hy h
      simp only [mem_filter] at hx hy
      obtain ⟨_, rfl⟩ := hx
      obtain ⟨_, rfl⟩ := hy
      simp at h; simp [h]
    · intro a ha
      refine ⟨(a, b), ?_, rfl⟩
      simpa [hN] using ha
  have h2 : ∑ b : Fin n, (N b).card.choose s ≤ (t - 1) * m.choose s := by
    have e1 : ∀ b : Fin n, (N b).card.choose s =
        ∑ A ∈ powersetCard s (univ : Finset (Fin m)), if A ⊆ N b then 1 else 0 := by
      intro b
      rw [← Finset.card_powersetCard, ← Finset.card_filter]
      congr 1
      ext A
      simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
      tauto
    simp_rw [e1]
    rw [Finset.sum_comm]
    calc ∑ A ∈ powersetCard s (univ : Finset (Fin m)), ∑ b : Fin n, (if A ⊆ N b then 1 else 0)
        ≤ ∑ A ∈ powersetCard s (univ : Finset (Fin m)), (t - 1) := by
          refine Finset.sum_le_sum fun A hA => ?_
          rw [← Finset.card_filter]
          by_contra hcon
          have ht' : t ≤ (univ.filter (fun b : Fin n => A ⊆ N b)).card := by omega
          obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq ht'
          refine hno ⟨A, B, (mem_powersetCard.mp hA).2, hBc, fun a ha b hb => ?_⟩
          have := (mem_filter.mp (hB hb)).2 ha
          simpa [hN] using this
      _ = (t - 1) * m.choose s := by
          simp [Finset.card_powersetCard, mul_comm]
  have h3 : ∑ b : Fin n, ((N b).card - (s - 1)) ^ s ≤ (t - 1) * m ^ s := by
    calc ∑ b : Fin n, ((N b).card - (s - 1)) ^ s
        ≤ ∑ b : Fin n, s.factorial * (N b).card.choose s := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          have := Nat.pow_sub_le_descFactorial (N b).card s
          have e : (N b).card - (s - 1) = (N b).card + 1 - s := by omega
          rw [e]; exact this
      _ = s.factorial * ∑ b : Fin n, (N b).card.choose s := by rw [Finset.mul_sum]
      _ ≤ s.factorial * ((t - 1) * m.choose s) := Nat.mul_le_mul_left _ h2
      _ = (t - 1) * m.descFactorial s := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (t - 1) * m ^ s := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow m s)
  set x : Fin n → ℝ := fun b => (((N b).card - (s - 1) : ℕ) : ℝ) with hx
  have hx0 : ∀ b, 0 ≤ x b := fun b => Nat.cast_nonneg _
  set S : ℝ := ∑ b : Fin n, x b with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => hx0 b
  have h3r : ∑ b : Fin n, x b ^ s ≤ ((t - 1 : ℕ) : ℝ) * (m : ℝ) ^ s := by
    simp only [hx]
    exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsk : s = s - 1 + 1 := by omega
  have h4 : S ^ s ≤ (n : ℝ) ^ (s - 1) * (((t - 1 : ℕ) : ℝ) * (m : ℝ) ^ s) := by
    have key := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Fin n))) (f := x)
      (fun b _ => hx0 b) (s - 1)
    rw [← hsk] at key
    simp only [card_univ, Fintype.card_fin] at key
    have hnpos : (0 : ℝ) < (n : ℝ) ^ (s - 1) := pow_pos hn0 _
    rw [div_le_iff₀ hnpos] at key
    calc S ^ s ≤ (∑ b : Fin n, x b ^ s) * (n : ℝ) ^ (s - 1) := key
      _ ≤ (((t - 1 : ℕ) : ℝ) * (m : ℝ) ^ s) * (n : ℝ) ^ (s - 1) :=
          mul_le_mul_of_nonneg_right h3r hnpos.le
      _ = _ := by ring
  set R : ℝ := ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (m : ℝ) *
    (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) with hR
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR0 : 0 ≤ R :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hRs : R ^ s = (n : ℝ) ^ (s - 1) * (((t - 1 : ℕ) : ℝ) * (m : ℝ) ^ s) := by
    rw [hR, mul_pow, mul_pow]
    have a1 : (((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ s = ((t - 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
        inv_mul_cancel₀ hs0, Real.rpow_one]
    have a2 : ((n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) ^ s = (n : ℝ) ^ (s - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub hs, Nat.cast_one]; field_simp
    rw [a1, a2]; ring
  have h5 : S ≤ R := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have := pow_lt_pow_left₀ hcon hR0 (by omega : s ≠ 0)
    rw [hRs] at this
    linarith
  have h6 : (E.card : ℝ) ≤ S + ((s - 1 : ℕ) : ℝ) * (n : ℝ) := by
    have h : E.card ≤ ∑ b : Fin n, ((N b).card - (s - 1)) + (s - 1) * n := by
      rw [h1]
      calc ∑ b : Fin n, (N b).card
          ≤ ∑ b : Fin n, (((N b).card - (s - 1)) + (s - 1)) :=
            Finset.sum_le_sum fun b _ => by omega
        _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]
    rw [hS]
    simp only [hx]
    exact_mod_cast h
  linarith [h5, h6]

end KST

theorem Conjectures.Goldbach.KovariSosTuran1954ZarankiewiczBipartiteBound : (
letI := Classical.propDecidable;
∀ (s t m n : ℕ) (E : Finset (Fin m × Fin n)),
  1 ≤ s → 1 ≤ t → 1 ≤ m → 1 ≤ n →
  (¬ ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
    A.card = s ∧ B.card = t ∧ ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ E) →
  (E.card : ℝ) ≤
    (((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ))) * (m : ℝ) * ((n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) +
    ((s - 1 : ℕ) : ℝ) * (n : ℝ)
) := by
  intro s t m n E hs ht _ hn hno
  exact KST.main s t m n E hs ht hn hno
