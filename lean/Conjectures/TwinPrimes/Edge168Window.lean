import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card

theorem Conjectures.TwinPrimes.Edge168Window : (by
  classical
  exact
    let H : Finset ℕ := {0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168}
    (∀ M : ℕ, ∃ n ≥ M, 2 ≤ ((H.filter (fun h => Nat.Prime (n+h))).card)) → ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ Nat.Prime p ∧ Nat.Prime q ∧ q ≤ p+168 ∧ ∀ r, p < r → r < q → ¬ Nat.Prime r) := by
  classical
  intro H h N
  obtain ⟨n, hn, hc⟩ := h N
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc
  have hbound : ∀ i ∈ H, i ≤ 168 := by
    intro i hi
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  obtain ⟨hum,hup⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvm,hvp⟩ := Finset.mem_filter.mp hv
  have humax := hbound u hum
  have hvmax := hbound v hvm
  have hex : ∃ a b : ℕ, N ≤ a ∧ a < b ∧ Nat.Prime a ∧ Nat.Prime b ∧ b ≤ n+168 ∧ n ≤ a := by
    rcases lt_or_gt_of_ne huv with huv' | huv'
    · exact ⟨n+u, n+v, by omega, by omega, hup, hvp, by omega, by omega⟩
    · exact ⟨n+v, n+u, by omega, by omega, hvp, hup, by omega, by omega⟩
  obtain ⟨a,b,hNa,hab,ha,hb,hb',ha'⟩ := hex
  have ex : ∃ r : ℕ, a < r ∧ Nat.Prime r := ⟨b, hab, hb⟩
  obtain ⟨hlt, hp⟩ := Nat.find_spec ex
  have hle := Nat.find_min' ex (show a < b ∧ Nat.Prime b from ⟨hab, hb⟩)
  refine ⟨a, Nat.find ex, hNa, hlt, ha, hp, by omega, ?_⟩
  intro r har hr hprime
  exact Nat.find_min ex hr ⟨har, hprime⟩
