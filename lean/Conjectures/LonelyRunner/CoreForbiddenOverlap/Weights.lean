import Conjectures.LonelyRunner.CoreForbiddenOverlap.Pair
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Square
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Savings
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Shift

namespace CoreOverlap

noncomputable def weight (a b c : ℕ) : ℝ := 400*(a:ℝ)*b*c

theorem weight_pos {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    0 < weight a b c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  unfold weight
  positivity

theorem weight_pairs {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    weight a b c * both a b = ((scaled a b*c : ℕ):ℝ) ∧
    weight a b c * both a c = ((scaled a c*b : ℕ):ℝ) ∧
    weight a b c * both b c = ((scaled b c*a : ℕ):ℝ) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  unfold weight
  push_cast
  rw [← both_scaled ha hb, ← both_scaled ha hc, ← both_scaled hb hc]
  exact ⟨by ring, by ring, by ring⟩

theorem weight_total {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    weight a b c * total a b c = (pairs a b c:ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := weight_pairs ha hab hbc
  rw [total, mul_add, mul_add, h₁,h₂,h₃,pairs,Nat.cast_add,Nat.cast_add]

theorem weight_least {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    weight a b c * leastPair a b c = (minPair a b c:ℝ) := by
  have hw := (weight_pos ha hab hbc).le
  obtain ⟨h₁,h₂,h₃⟩ := weight_pairs ha hab hbc
  rw [leastPair,mul_min_of_nonneg _ _ hw,mul_min_of_nonneg _ _ hw,h₁,h₂,h₃,minPair]
  norm_cast

theorem weight_topTwo {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    weight a b c * topTwo a b c = (twoLargest a b c:ℝ) := by
  have hm : minPair a b c ≤ pairs a b c := by unfold minPair pairs; omega
  rw [topTwo, mul_sub, weight_total ha hab hbc, weight_least ha hab hbc,
    twoLargest, Nat.cast_sub hm]

theorem weight_three {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    weight a b c * three a b c = 20*(overlap a b c : ℝ) := by
  rw [← three_overlap ha hab hbc,weight]
  ring

theorem overlap_min {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    20*overlap a b c ≤ minPair a b c := by
  have h := mul_le_mul_of_nonneg_left (three_le_least a b c) (weight_pos ha hab hbc).le
  rw [weight_least ha hab hbc, weight_three ha hab hbc] at h
  exact_mod_cast h

theorem credit_iff {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    3/190 ≤ credit a b c ↔ 120*(a*b*c) + 380*overlap a b c ≤ 19*pairs a b c := by
  rw [← mul_le_mul_iff_right₀ (weight_pos ha hab hbc), credit, mul_sub, weight_total ha hab hbc,
    weight_three ha hab hbc, weight]
  have he : 120*((a:ℝ)*b*c) + 380*overlap a b c ≤ 19*(pairs a b c : ℝ) ↔
      120*(a*b*c) + 380*overlap a b c ≤ 19*pairs a b c := by norm_cast
  rw [← he]
  constructor <;> intro h <;> linarith only [h]

theorem gain_iff {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    7/500 ≤ gain a b c ↔
      28*(a*b*c) + 100*overlap a b c ≤ 5*twoLargest a b c := by
  rw [← mul_le_mul_iff_right₀ (weight_pos ha hab hbc), gain_eq, mul_sub,
    weight_topTwo ha hab hbc, weight_three ha hab hbc, weight]
  have he : 28*((a:ℝ)*b*c) + 100*overlap a b c ≤ 5*(twoLargest a b c : ℝ) ↔
      28*(a*b*c) + 100*overlap a b c ≤ 5*twoLargest a b c := by norm_cast
  rw [← he]
  constructor <;> intro h <;> linarith only [h]

theorem shared_bounds {a b c m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 4)
    (hp : Nat.gcd (Nat.gcd a b) c = 1) :
    (m ≤ Nat.gcd a b → (m:ℝ) * three a b c ≤ both a b) ∧
    (m ≤ Nat.gcd a c → (m:ℝ) * three a b c ≤ both a c) ∧
    (m ≤ Nat.gcd b c → (m:ℝ) * three a b c ≤ both b c) := by
  refine ⟨fun hg => shared_at_least hm hm' hg (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _) hp, ?_, ?_⟩
  · intro hg
    rw [three_swap]
    apply shared_at_least hm hm' hg (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [Nat.gcd_assoc] at hp
    change Nat.gcd (Nat.gcd a c) b = 1
    rw [Nat.gcd_assoc, Nat.gcd_comm c b]
    exact hp
  · intro hg
    rw [three_cycle]
    apply shared_at_least hm hm' hg (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    change Nat.gcd (Nat.gcd b c) a = 1
    rw [Nat.gcd_comm, ← Nat.gcd_assoc]
    exact hp

theorem pack_bound {a b c x y z p : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (he : weight a b c * both x y = (p:ℝ))
    (hp : Nat.gcd (Nat.gcd x y) z = 1) (het : three a b c = three x y z)
    (h : packTest x y p (a*b*c) (twoLargest a b c) = true) :
    28*(a*b*c) + 100*overlap a b c ≤ 5*twoLargest a b c := by
  let m := min (Nat.gcd x y) 4
  simp only [packTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs : (m:ℝ) * three x y z ≤ both x y :=
    shared_many h.1 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hp
  rw [← het] at hs
  have h' := mul_le_mul_of_nonneg_left hs (weight_pos ha hab hbc).le
  rw [he, mul_left_comm, weight_three ha hab hbc] at h'
  have ht : m*(20*overlap a b c) ≤ p := by exact_mod_cast h'
  have ht' := Nat.mul_le_mul_left 5 ht
  rw [show 5*(m*(20*overlap a b c)) = m*(100*overlap a b c) by ring] at ht'
  apply le_of_mul_le_mul_left _ (show 0 < m by dsimp [m]; omega)
  rw [mul_add]
  exact (Nat.add_le_add_left ht' _).trans h.2

theorem shared_bound {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : Nat.gcd (Nat.gcd a b) c = 1) (h : sharedTest a b c = true) :
    28*(a*b*c) + 100*overlap a b c ≤ 5*twoLargest a b c := by
  obtain ⟨h₁,h₂,h₃⟩ := weight_pairs ha hab hbc
  simp only [sharedTest, Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact pack_bound ha hab hbc h₁ hp rfl h
  · have hp' : Nat.gcd (Nat.gcd a c) b = 1 := by
      rw [Nat.gcd_assoc, Nat.gcd_comm c b, ← Nat.gcd_assoc]
      exact hp
    exact pack_bound ha hab hbc h₂ hp' (three_swap a b c) h
  · have hp' : Nat.gcd (Nat.gcd b c) a = 1 := by
      rw [Nat.gcd_comm, ← Nat.gcd_assoc]
      exact hp
    exact pack_bound ha hab hbc h₃ hp' (three_cycle a b c) h

end CoreOverlap
