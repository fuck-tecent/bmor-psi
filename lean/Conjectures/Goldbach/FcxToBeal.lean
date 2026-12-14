import Mathlib

theorem Conjectures.Goldbach.FcxToBeal : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    (∀ x a y b z c : ℕ, sol x a y b z c → (x^a,y^b,z^c) ∈ table) →
    ∀ x a y b z c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c →
    x^a + y^b = z^c → ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
  classical
    dsimp only
    have tno : ∀ t ∈ ({(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)} : Finset (ℕ × ℕ × ℕ)),
        ¬ ((∃ u k : ℕ, 0 < u ∧ 3 ≤ k ∧ u^k = t.1) ∧
           (∃ u k : ℕ, 0 < u ∧ 3 ≤ k ∧ u^k = t.2.1) ∧
           (∃ u k : ℕ, 0 < u ∧ 3 ≤ k ∧ u^k = t.2.2)) := by
      have nh : ∀ N p : ℕ, p.Prime → p^2 ∣ N → ¬ p^3 ∣ N →
          ¬ (∃ u k : ℕ, 0 < u ∧ 3 ≤ k ∧ u^k = N) := by
        intro N p hpp h2 h3
        rintro ⟨u, k, hu, hk, huk⟩
        have hp2 : p ∣ p^2 := ⟨p, by ring⟩
        have hpN : p ∣ N := dvd_trans hp2 h2
        have hpk : p ∣ u^k := by rw [huk]; exact hpN
        have hpu : p ∣ u := hpp.dvd_of_dvd_pow hpk
        have hpm : p^k ∣ u^k := pow_dvd_pow_of_dvd hpu k
        have hpkN : p^k ∣ N := by rw [← huk]; exact hpm
        exact h3 (dvd_trans (pow_dvd_pow p hk) hpkN)
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rintro ⟨-, -, h⟩; exact nh 9 3 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, h, -⟩; exact nh 49 7 (by norm_num) (by decide) (by decide) h
      · rintro ⟨h, -, -⟩; exact nh 169 13 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, -, h⟩; exact nh 5041 71 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, -, h⟩; exact nh 14884 2 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, -, h⟩; exact nh 443689062789184 79 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, h, -⟩; exact nh 4899400744681 479 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, h, -⟩; exact nh 234466010672089 7 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, -, h⟩; exact nh 902576261010649 109 (by norm_num) (by decide) (by decide) h
      · rintro ⟨-, h, -⟩; exact nh 2399506333156 2 (by norm_num) (by decide) (by decide) h
    intro htab x a y b z c hx hy hz ha hb hc heq
    by_contra hno
    have hcop : Nat.Coprime x y := by
      unfold Nat.Coprime
      by_contra hg
      have hpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
      have hge2 : 2 ≤ Nat.gcd x y := by omega
      obtain ⟨p, hpp, hpg⟩ := Nat.exists_prime_and_dvd (by omega)
      have hpx : p ∣ x := dvd_trans hpg (Nat.gcd_dvd_left x y)
      have hpy : p ∣ y := dvd_trans hpg (Nat.gcd_dvd_right x y)
      have hpz : p ∣ z := by
        have hp1 : p ∣ x^a := dvd_trans hpx (dvd_pow_self x (by omega))
        have hp2 : p ∣ y^b := dvd_trans hpy (dvd_pow_self y (by omega))
        have hp3 : p ∣ x^a + y^b := dvd_add hp1 hp2
        rw [heq] at hp3
        exact hpp.dvd_of_dvd_pow hp3
      exact hno ⟨p, hpp, hpx, hpy, hpz⟩
    have hyper : a*b + b*c + c*a < a*b*c := by
      by_cases h333 : a = 3 ∧ b = 3 ∧ c = 3
      · obtain ⟨rfl, rfl, rfl⟩ := h333
        exact absurd heq (fermatLastTheoremThree x y z (by omega) (by omega) (by omega))
      · have h4 : 4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c := by omega
        rcases h4 with h4 | h4 | h4
        · have h1 : (0:ℤ) ≤ (a:ℤ) - 4 := by omega
          have h2 : (0:ℤ) ≤ (b:ℤ) - 3 := by omega
          have h3 : (0:ℤ) ≤ (c:ℤ) - 3 := by omega
          have key : (a:ℤ)*b + b*c + c*a < (a:ℤ)*b*c := by
            nlinarith [mul_nonneg h1 (mul_nonneg h2 h3), mul_nonneg h1 h2, mul_nonneg h1 h3]
          exact_mod_cast key
        · have h1 : (0:ℤ) ≤ (b:ℤ) - 4 := by omega
          have h2 : (0:ℤ) ≤ (a:ℤ) - 3 := by omega
          have h3 : (0:ℤ) ≤ (c:ℤ) - 3 := by omega
          have key : (a:ℤ)*b + b*c + c*a < (a:ℤ)*b*c := by
            nlinarith [mul_nonneg h1 (mul_nonneg h2 h3), mul_nonneg h1 h2, mul_nonneg h1 h3]
          exact_mod_cast key
        · have h1 : (0:ℤ) ≤ (c:ℤ) - 4 := by omega
          have h2 : (0:ℤ) ≤ (a:ℤ) - 3 := by omega
          have h3 : (0:ℤ) ≤ (b:ℤ) - 3 := by omega
          have key : (a:ℤ)*b + b*c + c*a < (a:ℤ)*b*c := by
            nlinarith [mul_nonneg h1 (mul_nonneg h2 h3), mul_nonneg h1 h2, mul_nonneg h1 h3]
          exact_mod_cast key
    by_cases hle : x^a ≤ y^b
    · have hsol : 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
          a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧ x^a ≤ y^b ∧ x^a + y^b = z^c :=
        ⟨hx, hy, hz, by omega, by omega, by omega, hyper, hcop, hle, heq⟩
      exact tno (x^a, y^b, z^c) (htab x a y b z c hsol)
        ⟨⟨x, a, hx, ha, rfl⟩, ⟨y, b, hy, hb, rfl⟩, ⟨z, c, hz, hc, rfl⟩⟩
    · have hle2 : y^b ≤ x^a := by omega
      have hsol : 0 < y ∧ 0 < x ∧ 0 < z ∧ 2 ≤ b ∧ 2 ≤ a ∧ 2 ≤ c ∧
          b*a + a*c + c*b < b*a*c ∧ Nat.Coprime y x ∧ y^b ≤ x^a ∧ y^b + x^a = z^c :=
        ⟨hy, hx, hz, by omega, by omega, by omega, by nlinarith, hcop.symm, hle2,
          by rw [Nat.add_comm]; exact heq⟩
      exact tno (y^b, x^a, z^c) (htab y b x a z c hsol)
        ⟨⟨y, b, hy, hb, rfl⟩, ⟨x, a, hx, ha, rfl⟩, ⟨z, c, hz, hc, rfl⟩⟩
