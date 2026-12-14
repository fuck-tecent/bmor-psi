import Mathlib
namespace TFace

private lemma denTest :
    ∀ p q m : ℕ, ((p=1 ∧ q=9 ∧ m=18) ∨ (p=1 ∧ q=8 ∧ m=24) ∨
      (0<p ∧ p≤3 ∧ q=7 ∧ m=42)) →
    ∀ s t : Fin 10, 0<s.val → s.val≤t.val → s.val+t.val≤10 →
      ∀ b c : Fin 10, 0 < b.val → 0 < c.val → b.val+c.val≤10 → b.val*p*t.val = c.val*s.val*q → t.val ∣ m*s.val := by
  intro p q m h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨a,b,rfl,rfl⟩
  · decide +kernel
  · decide +kernel
  · interval_cases p <;> decide +kernel

theorem unitDen (p q : Fin 10 → ℕ) (h : ∀ i, 0 < p i ∧ p i ≤ q i ∧ p i + q i ≤ 10)
    (compat : ∀ i j, ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ b+c≤10 ∧ b*p i*q j = c*p j*q i) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 60 ∧ ∀ i, q i ∣ m * p i := by
  by_cases ht : ∃ i, 7 = q i ∨ (8 = q i ∧ 1 = p i) ∨ 9 = q i
  · obtain ⟨i,hi⟩ := ht
    have h1 := h i
    let m := if q i = 9 then 18 else if q i = 8 then 24 else 42
    have hm : (p i = 1 ∧ q i = 9 ∧ m = 18) ∨ (p i = 1 ∧ q i = 8 ∧ m = 24) ∨
        (0 < p i ∧ p i ≤ 3 ∧ q i = 7 ∧ m = 42) := by
      unfold m
      split_ifs <;> omega
    refine ⟨m,by omega,by omega,?_⟩
    intro j
    obtain ⟨b,c,hb,hc,hbc,he⟩ := compat i j
    have hj := h j
    exact denTest _ _ _ hm ⟨p j,by omega⟩ ⟨q j,by omega⟩ hj.1 hj.2.1 hj.2.2
      ⟨b,by omega⟩ ⟨c,by omega⟩ hb hc hbc he
  · refine ⟨60,by decide,by decide,?_⟩
    intro j
    have hj := h j
    have hne : ¬ (7 = q j ∨ (8 = q j ∧ 1 = p j) ∨ 9 = q j) := fun e => ht ⟨j,e⟩
    by_cases h8 : q j = 8
    · rw [h8,show p j = 2 by omega]
      decide
    have h6 : ∀ n : Fin 7, 0 < n.val → n.val ∣ 60 := by decide +kernel
    exact dvd_mul_of_dvd_left (h6 ⟨q j,by omega⟩ (by dsimp; omega)) _

end TFace
