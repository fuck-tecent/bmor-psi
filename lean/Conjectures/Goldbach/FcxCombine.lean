import Mathlib

theorem Conjectures.Goldbach.FcxCombine : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    (∀ x a y b z c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c →
     x^a + y^b = z^c → ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) →
    (∀ x a y b z c : ℕ, sol x a y b z c → x = 1 → (x^a,y^b,z^c) ∈ table) →
    (∀ x a y b z c : ℕ, sol x a y b z c → 1 < x → a = 2 → (x^a,y^b,z^c) ∈ table) →
    (∀ x a y b z c : ℕ, sol x a y b z c → 1 < x → b = 2 → (x^a,y^b,z^c) ∈ table) →
    (∀ x a y b z c : ℕ, sol x a y b z c → 1 < x → c = 2 → (x^a,y^b,z^c) ∈ table) →
    ∀ x a y b z c : ℕ, sol x a y b z c → (x^a,y^b,z^c) ∈ table) := by
  intro sol table high unit leftSquare rightSquare sumSquare x a y b z c hs
  have hsol := hs
  obtain ⟨hx, hy, hz, ha, hb, hc, _, hcop, _, he⟩ := hs
  by_cases h : x = 1
  · exact unit x a y b z c hsol h
  have hx' : 1 < x := by omega
  by_cases h₁ : a = 2
  · exact leftSquare x a y b z c hsol hx' h₁
  by_cases h₂ : b = 2
  · exact rightSquare x a y b z c hsol hx' h₂
  by_cases h₃ : c = 2
  · exact sumSquare x a y b z c hsol hx' h₃
  obtain ⟨p, hp, hpx, hpy, _⟩ := high x a y b z c hx hy hz (by omega) (by omega) (by omega) he
  have hd := Nat.dvd_gcd hpx hpy
  rw [hcop.gcd_eq_one] at hd
  exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one hd))
