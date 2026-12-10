import Mathlib

theorem Conjectures.Goldbach.AlpogeWangShortSideDivisorStripping : (by
  classical
  exact
    ∀ d e n : ℕ, 0 < d → 0 < e →
      let g := d.gcd e
      let d₀ := d/g
      let e₀ := e/g
      (d ∣ e*n ↔ d₀ ∣ n) ∧
      (d₀ ∣ n → (e*n)/d = e₀*(n/d₀))) := by
  intro d e n hd he g d₀ e₀
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgd : g*d₀ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hge : g*e₀ = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hc : d₀.Coprime e₀ := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · calc
      d ∣ e*n ↔ g*d₀ ∣ g*(e₀*n) := by rw [←Nat.mul_assoc,hge,hgd]
      _ ↔ d₀ ∣ e₀*n := Nat.mul_dvd_mul_iff_left hg
      _ ↔ d₀ ∣ n := ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  · intro h
    have hdiv := Nat.mul_div_cancel' h
    have hprod : e*n = d*(e₀*(n/d₀)) := by
      calc
        _ = (g*e₀)*(d₀*(n/d₀)) := by rw [hge,hdiv]
        _ = (g*d₀)*(e₀*(n/d₀)) := by ac_rfl
        _ = _ := by rw [hgd]
    rw [hprod,Nat.mul_div_cancel_left _ hd]