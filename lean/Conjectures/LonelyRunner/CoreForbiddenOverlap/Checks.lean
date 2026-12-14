import Conjectures.LonelyRunner.CoreForbiddenOverlap.Weights

namespace CoreOverlap

def adequate (a b c : ℕ) : Prop :=
  3/190 ≤ credit a b c ∧ (a+b = c ∨ 7/500 ≤ gain a b c ∨ (a,b,c) ∈ exceptions)

theorem direct_sound {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : directTest a b c = true) : adequate a b c := by
  rw [adequate,credit_iff ha hab hbc, gain_iff ha hab hbc]
  simpa only [directTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,or_assoc,
    quickOverlap_eq ha (hab.trans hbc)] using h

theorem max_min_bound (a b c : ℕ) :
    maxPair a b c + minPair a b c ≤ twoLargest a b c := by
  unfold twoLargest maxPair minPair pairs
  omega

theorem fast_sound {cop : Bool} {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : Nat.gcd (Nat.gcd a b) c = 1) (hac : cop = true → a.Coprime c)
    (h : fastTest cop a b c = true) : adequate a b c := by
  have ht := overlap_min ha hab hbc
  simp only [fastTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨(credit_iff ha hab hbc).mpr ?_,?_⟩
  · unfold twoLargest at h₁
    have hle : minPair a b c ≤ pairs a b c := by unfold minPair pairs; omega
    omega
  · by_cases he : a+b = c
    · exact Or.inl he
    refine Or.inr (Or.inl ((gain_iff ha hab hbc).mpr ?_))
    rcases h₂ with (h|h)|h
    · exact (he h).elim
    · have := max_min_bound a b c
      omega
    · split at h
      next hcop =>
        rcases Bool.or_eq_true_iff.mp h with h|h
        · have hs := Nat.mul_le_mul_left 100 (overlap_square ha hab hbc (hac hcop) he)
          rw [show 100 * (2*a*b*((c+19)/20)) = 200*a*b*((c+19)/20) by ring] at hs
          simp only [squareTest,decide_eq_true_eq] at h
          omega
        · simp only [separateTest,Bool.and_eq_true,decide_eq_true_eq] at h
          have hs := Nat.mul_le_mul_left 100 (overlap_separate ha hab hbc (hac hcop) h.2)
          rw [show 100 * (2*a*b*((c+29)/30)) = 200*a*b*((c+29)/30) by ring] at hs
          omega
      next => exact shared_bound ha hab hbc hp h

theorem ok_sound {cop : Bool} {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : Nat.gcd (Nat.gcd a b) c = 1) (hac : cop = true → a.Coprime c)
    (h : okTest cop a b c = true) : adequate a b c := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact fast_sound ha hab hbc hp hac h
  · exact direct_sound ha hab hbc h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem listed_checked : exceptions.all listedTest = true := by
  decide +kernel

theorem listed_props {a b c : ℕ} (h : (a,b,c) ∈ exceptions) :
    0 < a ∧ a < b ∧ b < c ∧ c ≤ 90 ∧ Nat.gcd a b = 1 ∧ a + b ≠ c ∧
      gain a b c < 7/500 := by
  have h' := List.all_eq_true.mp listed_checked (a,b,c) h
  simp only [listedTest,decide_eq_true_eq] at h'
  obtain ⟨ha,hab,hbc,hu,hg,hne,hs⟩ := h'
  exact ⟨ha,hab,hbc,hu,hg,hne,not_le.mp fun hh => hs.not_ge ((gain_iff ha hab hbc).mp hh)⟩

end CoreOverlap
