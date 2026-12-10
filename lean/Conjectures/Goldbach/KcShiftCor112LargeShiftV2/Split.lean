import Mathlib
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Defs

/-!
Splitting the count of primes `p ≤ x` with `p - N = a q` (some `a ∈ T`, `q` prime) at `y`:
below `y` there are at most `y + 1` primes; above `y` the multiplier `a` is unique, so the
count is the sum over `a ∈ T` of the counts above `y` for one multiplier.
-/

namespace KcC112

theorem cntP_split {T : Finset ℕ} {x y A : ℝ} {N : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hT : ∀ a ∈ T, 1 ≤ a ∧ (a : ℝ) ≤ A) (hA : A * A + (N.natAbs : ℝ) < y) :
    (∑ a ∈ T, ((cntHi x N a y).card : ℝ)) ≤ ((cntPT T x N 0 x).card : ℝ) ∧
      ((cntPT T x N 0 x).card : ℝ) ≤ y + 1 + ∑ a ∈ T, ((cntHi x N a y).card : ℝ) := by
  classical
  have hmemP : ∀ p : ℕ, p ∈ cntPT T x N 0 x ↔ p ∈ Finset.range (Nat.floor x + 1) ∧
      (Nat.Prime p ∧ (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
        ∃ a ∈ T, ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) := by
    intro p
    unfold cntPT
    exact @Finset.mem_filter ℕ _ (Classical.decPred _) _ _
  have hmemH : ∀ a p : ℕ, p ∈ cntHi x N a y ↔ (p ∈ Finset.range (Nat.floor x + 1) ∧
      (Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))) ∧ y ≤ (p : ℝ) := by
    intro a p
    unfold cntHi cntd
    constructor
    · intro h
      have h0 := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp h
      exact ⟨(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp h0.1, h0.2⟩
    · intro h
      exact (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
        ⟨(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr h.1, h.2⟩
  have hle : ∀ p : ℕ, p ∈ Finset.range (Nat.floor x + 1) → (p : ℝ) ≤ x := by
    intro p hp
    exact (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  have huniq : ∀ a ∈ T, ∀ a' ∈ T, ∀ p q q' : ℕ, Nat.Prime q → Nat.Prime q' →
      (p : ℤ) - N = (a : ℤ) * (q : ℤ) → (p : ℤ) - N = (a' : ℤ) * (q' : ℤ) → y ≤ (p : ℝ) →
      a = a' := by
    intro a ha a' ha' p q q' hq hq' h1 h2 hyp
    by_contra hne
    have hnat : a * q = a' * q' := by
      have : (a : ℤ) * q = (a' : ℤ) * q' := by rw [← h1, ← h2]
      exact_mod_cast this
    have hqq : q ≠ q' := by
      rintro rfl
      exact hne (Nat.eq_of_mul_eq_mul_right hq.pos hnat)
    have hdvd : q ∣ a' * q' := ⟨a, by rw [← hnat]; ring⟩
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · have ha'1 := (hT a' ha').1
      have hqa : q ≤ a' := Nat.le_of_dvd (by omega) h
      have hqA : (q : ℝ) ≤ A := le_trans (by exact_mod_cast hqa) (hT a' ha').2
      have haA : (a : ℝ) ≤ A := (hT a ha).2
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hT a ha).1
      have hpR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast h1
      have hN : (N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact le_abs_self _
      have hprod : (a : ℝ) * (q : ℝ) ≤ A * A :=
        mul_le_mul haA hqA (Nat.cast_nonneg _) (by linarith)
      linarith
    · exact hqq ((Nat.prime_dvd_prime_iff_eq hq hq').mp h)
  have hdisj : (T : Set ℕ).PairwiseDisjoint (fun a => cntHi x N a y) := by
    intro a ha a' ha' hne
    show Disjoint (cntHi x N a y) (cntHi x N a' y)
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨⟨_, _, q, hq, h1⟩, hyp⟩ := (hmemH a p).mp hp
    obtain ⟨⟨_, _, q', hq', h2⟩, _⟩ := (hmemH a' p).mp hp'
    exact hne (huniq a ha a' ha' p q q' hq hq' h1 h2 hyp)
  have hcardB := Finset.card_biUnion hdisj
  have hsub : T.biUnion (fun a => cntHi x N a y) ⊆ cntPT T x N 0 x := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨hr, hpp, q, hq, h1⟩, _⟩ := (hmemH a p).mp hpa
    exact (hmemP p).mpr ⟨hr, hpp, by exact_mod_cast hpp.pos, hle p hr, a, ha, q, hq, h1⟩
  have hsup : cntPT T x N 0 x ⊆
      Finset.range (Nat.ceil y) ∪ T.biUnion (fun a => cntHi x N a y) := by
    intro p hp
    obtain ⟨hr, hpp, -, -, a, ha, q, hq, h1⟩ := (hmemP p).mp hp
    rcases lt_or_ge (p : ℝ) y with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt))
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a, ha, (hmemH a p).mpr ⟨⟨hr, hpp, q, hq, h1⟩, hge⟩⟩)
  constructor
  · have h1 := Finset.card_le_card hsub
    rw [hcardB] at h1
    exact_mod_cast h1
  · have h2 := (Finset.card_le_card hsup).trans (Finset.card_union_le _ _)
    rw [Finset.card_range, hcardB] at h2
    have h3 : ((Nat.ceil y : ℕ) : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
    have h2R : ((cntPT T x N 0 x).card : ℝ) ≤
        ((Nat.ceil y : ℕ) : ℝ) + ∑ a ∈ T, ((cntHi x N a y).card : ℝ) := by
      exact_mod_cast h2
    linarith

end KcC112
