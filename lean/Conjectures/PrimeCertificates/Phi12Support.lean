import Mathlib

theorem Conjectures.PrimeCertificates.Phi12Support : (by
  classical
  exact
    ∀ (t q : ℕ), 1 ≤ t → Nat.Prime q →
      let H : ℕ := 3 * t ^ 2
      let N : ℕ := H ^ 4 - H ^ 2 + 1
      q ∣ N → orderOf (H : ZMod q) = 12 ∧ 24 ∣ q - 1) := by
  classical
  intro t q ht hq
  set H : ℕ := 3 * t ^ 2 with hH_def
  set N : ℕ := H ^ 4 - H ^ 2 + 1 with hN_def
  change q ∣ N → orderOf (H : ZMod q) = 12 ∧ 24 ∣ q - 1
  intro hqN
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hHge : 3 ≤ H := by
    rw [hH_def]
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t (by omega)
    nlinarith
  have hHle : H ^ 2 ≤ H ^ 4 := Nat.pow_le_pow_right (by omega : 1 ≤ H) (by norm_num)
  have hq2 : q ≠ 2 := by
    intro hqeq
    subst q
    have hEven : Even (H ^ 4 - H ^ 2) := by
      have heq : H ^ 4 - H ^ 2 = H ^ 2 * (H ^ 2 - 1) := by
        have h1 : H ^ 2 * (H ^ 2 - 1) = H ^ 2 * H ^ 2 - H ^ 2 := by
          rw [Nat.mul_sub_left_distrib]
          simp
        have h2 : H ^ 2 * H ^ 2 = H ^ 4 := by ring
        rw [h1, h2]
      rw [heq]
      exact Nat.even_mul_pred_self (H ^ 2)
    rcases hEven with ⟨k, hk⟩
    have hNval : N = 2 * k + 1 := by
      rw [hN_def]
      omega
    rcases hqN with ⟨m, hm⟩
    omega
  have hq3 : q ≠ 3 := by
    intro hqeq
    subst q
    have hH0 : (H : ZMod 3) = 0 := by
      rw [hH_def]
      push_cast
      have h3z : (3 : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl 3)
      rw [h3z, zero_mul]
    have hN0 : (N : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff N 3).mpr hqN
    have hN1 : (N : ZMod 3) = 1 := by
      rw [hN_def]
      rw [Nat.cast_add, Nat.cast_sub hHle]
      push_cast
      rw [hH0]
      norm_num
    rw [hN1] at hN0
    have h3dvd1 : (3 : ℕ) ∣ 1 := by
      have h10 : (1 : ZMod 3) = 0 := hN0
      exact (ZMod.natCast_eq_zero_iff 1 3).mp (by simpa using h10)
    omega
  have hqH : (H : ZMod q) ≠ 0 := by
    intro hH0
    have hq_dvd_H : q ∣ H := (ZMod.natCast_eq_zero_iff H q).mp hH0
    have hN0 : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqN
    have hN1 : (N : ZMod q) = 1 := by
      rw [hN_def]
      rw [Nat.cast_add, Nat.cast_sub hHle]
      push_cast
      rw [hH0]
      norm_num
    rw [hN1] at hN0
    have hq_dvd1 : q ∣ 1 := by
      have h10 : (1 : ZMod q) = 0 := hN0
      exact (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h10)
    have hq_le1 : q ≤ 1 := Nat.le_of_dvd (by norm_num) hq_dvd1
    omega
  have hNpoly : (H : ZMod q) ^ 4 - (H : ZMod q) ^ 2 + 1 = 0 := by
    have hN0 : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqN
    rw [hN_def] at hN0
    rw [Nat.cast_add, Nat.cast_sub hHle] at hN0
    push_cast at hN0
    exact hN0
  have hH6 : (H : ZMod q) ^ 6 = -1 := by
    have hmul : ((H : ZMod q) ^ 4 - (H : ZMod q) ^ 2 + 1) *
        ((H : ZMod q) ^ 2 + 1) = 0 := by
      rw [hNpoly, zero_mul]
    have hpoly : ((H : ZMod q) ^ 4 - (H : ZMod q) ^ 2 + 1) *
        ((H : ZMod q) ^ 2 + 1) = (H : ZMod q) ^ 6 + 1 := by ring
    have hH6' : (H : ZMod q) ^ 6 + 1 = 0 := by
      rw [← hpoly]
      exact hmul
    rw [eq_neg_iff_add_eq_zero]
    exact hH6'
  have hH12 : (H : ZMod q) ^ 12 = 1 := by
    have hsq : (H : ZMod q) ^ 12 = ((H : ZMod q) ^ 6) ^ 2 := by ring
    rw [hsq, hH6]
    norm_num
  have hord_dvd : orderOf (H : ZMod q) ∣ 12 := orderOf_dvd_of_pow_eq_one hH12
  have hord_pos : 0 < orderOf (H : ZMod q) := Nat.pos_of_dvd_of_pos hord_dvd (by norm_num)
  have hord_ne4 : orderOf (H : ZMod q) ≠ 4 := by
    intro h4
    have hH4 : (H : ZMod q) ^ 4 = 1 := by
      have := pow_orderOf_eq_one (H : ZMod q)
      rwa [h4] at this
    have hH2 : (H : ZMod q) ^ 2 = 2 := by
      linear_combination -hNpoly + hH4
    have h4eq1 : (4 : ZMod q) = 1 := by
      calc
        (4 : ZMod q) = ((H : ZMod q) ^ 2) ^ 2 := by rw [hH2]; norm_num
        _ = (H : ZMod q) ^ 4 := by ring
        _ = 1 := hH4
    have h30 : (3 : ZMod q) = 0 := by linear_combination h4eq1
    have hq_dvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
    have hq_le3 : q ≤ 3 := Nat.le_of_dvd (by norm_num) hq_dvd3
    have hq_ge2 : 2 ≤ q := hq.two_le
    omega
  have hord_ndvd6 : ¬ orderOf (H : ZMod q) ∣ 6 := by
    intro hd6
    have hpow6 : (H : ZMod q) ^ 6 = 1 := by
      rcases hd6 with ⟨k, hk⟩
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [hH6] at hpow6
    haveI : Fact (2 < q) := ⟨by omega⟩
    exact (ZMod.neg_one_ne_one) hpow6
  have hord_eq12 : orderOf (H : ZMod q) = 12 := by
    set d := orderOf (H : ZMod q) with hd_def
    have hd_dvd : d ∣ 12 := by rw [hd_def]; exact hord_dvd
    have hd_le : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd_dvd
    have hd_pos : 0 < d := by rw [hd_def]; exact hord_pos
    have hd_ne4 : d ≠ 4 := by rw [hd_def]; exact hord_ne4
    have hd_ndvd6 : ¬ d ∣ 6 := by rw [hd_def]; exact hord_ndvd6
    interval_cases d
    · exfalso; exact hd_ndvd6 (by norm_num)
    · exfalso; exact hd_ndvd6 (by norm_num)
    · exfalso; exact hd_ndvd6 (by norm_num)
    · exfalso; exact hd_ne4 rfl
    · exfalso; norm_num at hd_dvd
    · exfalso; exact hd_ndvd6 (by norm_num)
    · exfalso; norm_num at hd_dvd
    · exfalso; norm_num at hd_dvd
    · exfalso; norm_num at hd_dvd
    · exfalso; norm_num at hd_dvd
    · exfalso; norm_num at hd_dvd
    · rfl
  constructor
  · exact hord_eq12
  · have hpowq : (H : ZMod q) ^ (q - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (a := (H : ZMod q)) hqH
    have h12dvd : 12 ∣ q - 1 := by
      rw [← hord_eq12]
      exact orderOf_dvd_of_pow_eq_one hpowq
    have hq_ge13 : 13 ≤ q := by
      rcases h12dvd with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := Nat.eq_zero_of_not_pos hk0
        omega
      omega
    have hqmod4 : q % 4 = 1 := by omega
    have hqmod3 : q % 3 = 1 := by omega
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hsq3 : IsSquare (3 : ZMod q) := by
      change IsSquare ((3 : ℕ) : ZMod q)
      have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 3)
        hqmod4 (by norm_num : (3 : ℕ) ≠ 2)
      rw [hiff]
      have hqcast : (q : ZMod 3) = 1 := by
        rw [show q = 3 * (q / 3) + 1 by omega]
        push_cast
        have h3z : (3 : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl 3)
        rw [h3z, zero_mul, zero_add]
      rw [hqcast]
      exact ⟨1, by norm_num⟩
    have hsqH : IsSquare (H : ZMod q) := by
      rcases hsq3 with ⟨a, ha⟩
      refine ⟨a * (t : ZMod q), ?_⟩
      have hHcast : (H : ZMod q) = 3 * (t : ZMod q) ^ 2 := by
        rw [hH_def]
        push_cast
        ring
      rw [hHcast]
      calc
        3 * (t : ZMod q) ^ 2 = (a * a) * ((t : ZMod q) ^ 2) := by rw [← ha]
        _ = (a * (t : ZMod q)) * (a * (t : ZMod q)) := by ring
    rcases hsqH with ⟨y, hy⟩
    have hy2 : (H : ZMod q) = y ^ 2 := by
      rw [pow_two]
      exact hy
    have hy0 : y ≠ 0 := by
      intro hyz
      rw [hyz, mul_zero] at hy
      exact hqH hy
    have hpow_y : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one (a := y) hy0
    have hdy_dvd : orderOf y ∣ q - 1 := orderOf_dvd_of_pow_eq_one hpow_y
    have hdy_pos : 0 < orderOf y := Nat.pos_of_dvd_of_pos hdy_dvd (by omega)
    have hord_y2 : orderOf (y ^ 2) = 12 := by
      rw [← hy2]
      exact hord_eq12
    have hord_pow : orderOf (y ^ 2) = orderOf y / Nat.gcd (orderOf y) 2 :=
      orderOf_pow' (x := y) (n := 2) (by norm_num)
    have hdiv_eq : orderOf y / Nat.gcd (orderOf y) 2 = 12 := by
      rw [← hord_pow, hord_y2]
    have hgpos : 0 < Nat.gcd (orderOf y) 2 := Nat.gcd_pos_of_pos_left 2 hdy_pos
    have hg_dvd : Nat.gcd (orderOf y) 2 ∣ orderOf y := Nat.gcd_dvd_left _ _
    set g := Nat.gcd (orderOf y) 2 with hg_def
    have hdy_eq : orderOf y = 12 * g := by
      have h2 : orderOf y = (orderOf y / g) * g :=
        (Nat.div_mul_cancel hg_dvd).symm
      have hdivg : orderOf y / g = 12 := hdiv_eq
      rw [hdivg] at h2
      exact h2
    have hg_eq2 : g = 2 := by
      have hg_le : g ≤ 2 := by
        rw [hg_def]
        exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _)
      have hg_pos : 0 < g := by
        rw [hg_def]
        exact Nat.gcd_pos_of_pos_left 2 hdy_pos
      have hcases : g = 1 ∨ g = 2 := by
        interval_cases g <;> simp
      rcases hcases with hg1 | hg2
      · exfalso
        have hdy12 : orderOf y = 12 := by
          rw [hdy_eq, hg1]
        have hgc : g = 2 := by
          rw [hg_def, hdy12]
          norm_num
        omega
      · exact hg2
    have hdy24 : orderOf y = 24 := by
      rw [hdy_eq, hg_eq2]
    rw [← hdy24]
    exact hdy_dvd
