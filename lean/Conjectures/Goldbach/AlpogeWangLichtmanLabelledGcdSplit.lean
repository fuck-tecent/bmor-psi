import Mathlib

/-- Labelled gcd split: a divisor `g` of `r * s` splits as `g₁ = gcd r g` times `g₂ = g / g₁`,
with `g₁ ∣ r`, `g₂ ∣ s`, coprime quotients and the exact quotient formula. -/
theorem Conjectures.Goldbach.AlpogeWangLichtmanLabelledGcdSplit : (by
  classical
  exact
    ∀ (r s g : ℕ), 0 < r → 0 < s → 0 < g → g ∣ r*s →
      let g₁ := Nat.gcd r g
      let g₂ := g / g₁
      g = g₁*g₂ ∧ g₁ ∣ r ∧ g₂ ∣ s ∧ Nat.Coprime (r/g₁) g₂ ∧
        r*s/g = (r/g₁)*(s/g₂) ∧
        (Odd (r*s) → Odd (r/g₁) ∧ Odd (s/g₂))) := by
  classical
  intro r s g hr hs hg hdiv
  dsimp only
  set g₁ := Nat.gcd r g with hg₁
  set g₂ := g / g₁ with hg₂
  have hg₁dvd_g : g₁ ∣ g := Nat.gcd_dvd_right r g
  have hg₁dvd_r : g₁ ∣ r := Nat.gcd_dvd_left r g
  have hg₁pos : 0 < g₁ := Nat.gcd_pos_of_pos_right r hg
  have hgg : g = g₁ * g₂ := (Nat.mul_div_cancel' hg₁dvd_g).symm
  have hcop : Nat.Coprime (r/g₁) g₂ := Nat.coprime_div_gcd_div_gcd hg₁pos
  have hr' : r = g₁ * (r/g₁) := (Nat.mul_div_cancel' hg₁dvd_r).symm
  -- `g₂` divides `s`
  have hg₂dvd_s : g₂ ∣ s := by
    have hd : g₂ ∣ (r/g₁) * s := by
      have h1 : g₁ * g₂ ∣ g₁ * ((r/g₁) * s) := by
        have h2 : g₁ * g₂ = g := hgg.symm
        have h3 : g₁ * ((r/g₁) * s) = r * s := by rw [← mul_assoc, ← hr']
        rw [h2, h3]
        exact hdiv
      exact Nat.dvd_of_mul_dvd_mul_left hg₁pos h1
    exact hcop.symm.dvd_of_dvd_mul_left hd
  -- the quotient identity
  have hquot : r*s/g = (r/g₁)*(s/g₂) := by
    have hs' : s = g₂ * (s/g₂) := (Nat.mul_div_cancel' hg₂dvd_s).symm
    have hkey : r*s = g * ((r/g₁)*(s/g₂)) := by
      conv_lhs => rw [hr', hs']
      rw [hgg]
      ring_nf
    rw [hkey, Nat.mul_div_cancel_left _ hg]
  -- parity
  have hodd : Odd (r*s) → Odd (r/g₁) ∧ Odd (s/g₂) := by
    intro h
    have hro : Odd r := Nat.Odd.of_mul_left h
    have hso : Odd s := Nat.Odd.of_mul_right h
    constructor
    · have : Odd (g₁ * (r/g₁)) := by rw [Nat.mul_div_cancel' hg₁dvd_r]; exact hro
      exact Nat.Odd.of_mul_right this
    · have : Odd (g₂ * (s/g₂)) := by rw [Nat.mul_div_cancel' hg₂dvd_s]; exact hso
      exact Nat.Odd.of_mul_right this
  exact ⟨hgg, hg₁dvd_r, hg₂dvd_s, hcop, hquot, hodd⟩
