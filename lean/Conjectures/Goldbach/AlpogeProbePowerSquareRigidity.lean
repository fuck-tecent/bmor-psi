import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerSquareRigidity : (by
  classical
  exact
    ∀ p a b i j : ℕ, p.Prime → a ≤ b → i ≤ j →
      p^a+p^b = p^i+p^j → a=i ∧ b=j) := by
  classical
  intro p a b i j hp hab hij heq
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : ∀ x y u v : ℕ, x ≤ y → u ≤ v → x < u → p ^ x + p ^ y ≠ p ^ u + p ^ v := by
    intro x y u v hxy huv hxu h
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · have hpx : 0 < p ^ x := Nat.pow_pos hp.pos
      have hpu : p * p ^ x ≤ p ^ u := by
        calc p * p ^ x = p ^ (x + 1) := by rw [pow_succ']
          _ ≤ p ^ u := Nat.pow_le_pow_right hp.pos hxu
      have hpv : p * p ^ x ≤ p ^ v := hpu.trans (Nat.pow_le_pow_right hp.pos huv)
      have : 2 * p * p ^ x ≤ 2 * p ^ x := by linarith
      nlinarith
    · have hd_u : p ^ (x + 1) ∣ p ^ u := Nat.pow_dvd_pow p hxu
      have hd_v : p ^ (x + 1) ∣ p ^ v := Nat.pow_dvd_pow p (hxu.trans_le huv)
      have hd_y : p ^ (x + 1) ∣ p ^ y := Nat.pow_dvd_pow p hlt
      have hd_rhs : p ^ (x + 1) ∣ p ^ u + p ^ v := dvd_add hd_u hd_v
      rw [← h] at hd_rhs
      have hd_x : p ^ (x + 1) ∣ p ^ x := (Nat.dvd_add_left hd_y).mp hd_rhs
      have hle : p ^ (x + 1) ≤ p ^ x := Nat.le_of_dvd (Nat.pow_pos hp.pos) hd_x
      have hgt : p ^ x < p ^ (x + 1) := by
        rw [pow_succ]
        have hpx : 0 < p ^ x := Nat.pow_pos hp.pos
        nlinarith
      omega
  have hai : a = i := by
    rcases lt_trichotomy a i with hlt | rfl | hgt
    · exact False.elim (h1 a b i j hab hij hlt heq)
    · rfl
    · exact False.elim (h1 i j a b hij hab hgt heq.symm)
  subst hai
  have hbj : p ^ b = p ^ j := by omega
  exact ⟨rfl, Nat.pow_right_injective hp2 hbj⟩
