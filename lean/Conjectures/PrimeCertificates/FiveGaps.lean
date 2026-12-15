import Mathlib

namespace OddGapLedger
open Finset

def gap (q : Fin 5 → ℕ) (i j : Fin 5) : ℕ :=
  ((q j : ℤ) - ((q i : ℤ) + 1)).natAbs

lemma substantial (q : Fin 5 → ℕ) (hs : StrictMono q)
    (ho : ∀ i, 1 < q i ∧ Odd (q i)) (i : Fin 5) :
    9 ≤ ∏ j, gap q i j := by
  have step (a b : Fin 5) (h : a < b) : q a + 2 ≤ q b := by
    have hh := hs h
    obtain ⟨x, hx⟩ := (ho a).2
    obtain ⟨y, hy⟩ := (ho b).2
    omega
  have one (j : Fin 5) : 1 ≤ gap q i j := by
    unfold gap
    obtain ⟨x, hx⟩ := (ho i).2
    obtain ⟨y, hy⟩ := (ho j).2
    omega
  have two : ∃ a b : Fin 5, a ≠ b ∧ 3 ≤ gap q i a ∧ 3 ≤ gap q i b := by
    by_cases h : i < 2
    · have ha := step i 2 h
      have hb := step 2 3 (by decide)
      have hc := step 2 4 (by decide)
      refine ⟨3, 4, by decide, ?_, ?_⟩ <;> unfold gap <;> omega
    · have ha := step 0 i (by omega)
      have hb := step 1 i (by omega)
      refine ⟨0, 1, by decide, ?_, ?_⟩ <;> unfold gap <;> omega
  obtain ⟨a, b, hab, ha, hb⟩ := two
  calc
    9 ≤ gap q i a * gap q i b := Nat.mul_le_mul ha hb
    _ = ∏ j ∈ ({a,b} : Finset (Fin 5)), gap q i j := by
      rw [prod_insert (show a ∉ ({b} : Finset (Fin 5)) by simpa using hab), prod_singleton]
    _ ≤ ∏ j, gap q i j :=
      prod_le_prod_of_subset_of_one_le (subset_univ _) (fun j _ _ => one j)

lemma abs_prod (f : Fin 5 → ℤ) (s : Finset (Fin 5)) :
    (∏ j ∈ s, f j).natAbs = ∏ j ∈ s, (f j).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, Int.natAbs_mul, ih]

lemma part (q : Fin 5 → ℕ) (hs : StrictMono q)
    (ho : ∀ i, 1 < q i ∧ Odd (q i)) (i : Fin 5) :
    9 * Nat.gcd (q i + 1) ((∏ j, q j) + 1) ≤ 10 * ∏ j, gap q i j := by
  let r := Nat.gcd (q i + 1) ((∏ j, q j) + 1)
  let a : ℤ := ∏ j, ((q j : ℤ) - ((q i : ℤ) + 1))
  have ha : a.natAbs = ∏ j, gap q i j :=
    abs_prod (fun j => (q j : ℤ) - ((q i : ℤ) + 1)) univ
  have hl : 9 ≤ a.natAbs := by rw [ha]; exact substantial q hs ho i
  have hz : (r : ℤ) ∣ a + 1 := by
    have h₁ : ((q i + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_left _ _)
    have h₂ : (((∏ j, q j) + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right _ _)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [a]
    push_cast at h₁ h₂ ⊢
    simp only [h₁, sub_zero]
    exact h₂
  have hd : r ∣ (a + 1).natAbs := by
    obtain ⟨z, hz⟩ := hz
    exact ⟨z.natAbs, by rw [hz, Int.natAbs_mul, Int.natAbs_natCast]⟩
  have hu := Nat.le_of_dvd (show 0 < (a + 1).natAbs by omega) hd
  change 9 * r ≤ _
  rw [← ha]
  omega

lemma paired (q : Fin 5 → ℕ) (hs : StrictMono q) :
    (∏ i, ∏ j, gap q i j) =
      ∏ i, ∏ j ∈ (univ.filter (fun j => i < j)), ((q j - q i)^2 - 1) := by
  let u := fun i j => if i < j then gap q i j else 1
  let v := fun i j => if i < j then gap q j i else 1
  have hsplit (i j : Fin 5) : gap q i j = u i j * v j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [u, v, h, not_lt_of_ge h.le]
    · subst j
      have hd : gap q i i = 1 := by unfold gap; omega
      simp [u, v, hd]
    · simp [u, v, h, not_lt_of_ge h.le]
  have pair (i j : Fin 5) (h : i < j) :
      gap q i j * gap q j i = (q j - q i)^2 - 1 := by
    have hh := hs h
    have he : gap q i j = q j - q i - 1 := by unfold gap; omega
    have hf : gap q j i = q j - q i + 1 := by unfold gap; omega
    rw [he, hf]
    have hk : 1 ≤ q j - q i := by omega
    generalize q j - q i = t at hk ⊢
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    rw [ha, Nat.add_sub_cancel_left]
    have ht : (1 + a)^2 = a * (1 + a + 1) + 1 := by ring
    rw [ht, Nat.add_sub_cancel]
  calc
    (∏ i, ∏ j, gap q i j) = ∏ i, ∏ j, u i j * v j i := by
      exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => hsplit i j
    _ = (∏ i, ∏ j, u i j) * (∏ i, ∏ j, v i j) := by
      simp only [prod_mul_distrib]
      exact congrArg ((∏ i, ∏ j, u i j) * ·) prod_comm
    _ = _ := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_mul_distrib, prod_filter]
      refine prod_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simpa [u, v, h] using pair i j h
      · simp [u, v, h]

end OddGapLedger

theorem Conjectures.PrimeCertificates.FiveGaps : (by
  classical
  exact
    ∀ q : Fin 5 → ℕ, StrictMono q → (∀ i, 1 < q i ∧ Odd (q i)) →
      let n := ∏ i : Fin 5, q i
      (∏ i : Fin 5, Nat.gcd (q i + 1) (n + 1)) <
        2 * (∏ i : Fin 5, ∏ j ∈ (Finset.univ.filter (fun j : Fin 5 => i < j)),
          ((q j - q i) ^ 2 - 1))) := by
  intro q hs ho
  have ht := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => Nat.zero_le _) (fun i _ => OddGapLedger.part q hs ho i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at ht
  have hp : 0 < ∏ i, ∏ j, OddGapLedger.gap q i j :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < (9 : ℕ))
      (OddGapLedger.substantial q hs ho i)
  rw [OddGapLedger.paired q hs] at ht hp
  norm_num at ht
  omega
