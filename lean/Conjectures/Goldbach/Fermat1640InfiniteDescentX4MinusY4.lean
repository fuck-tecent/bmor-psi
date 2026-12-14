import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.Fermat1640Aux

private lemma pos_sq_of_gcd_eq_one {a b c : ℤ} (hcop : Int.gcd a b = 1)
    (ha : 0 < a) (h : a * b = c ^ 2) : ∃ u : ℤ, 0 < u ∧ a = u ^ 2 := by
  obtain ⟨u, hu | hu⟩ := Int.sq_of_gcd_eq_one hcop h
  · have hu_ne : u ≠ 0 := by intro h0; rw [h0] at hu; omega
    refine ⟨|u|, abs_pos.mpr hu_ne, ?_⟩
    rw [sq_abs]; exact hu
  · exfalso
    have : -u ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg u)
    omega

private lemma descent_from_sq_add_four_pow {a b x : ℤ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hcop : Int.gcd a (2 * b) = 1) (ha_odd : a % 2 = 1) (heq : a ^ 4 + 4 * b ^ 4 = x ^ 2) :
    ∃ A B C : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A < x ∧ A ^ 4 = B ^ 4 + C ^ 2 := by
  have ht : PythagoreanTriple (a ^ 2) (2 * b ^ 2) x := by
    delta PythagoreanTriple
    linear_combination heq
  have hcop2 : Int.gcd (a ^ 2) (2 * b ^ 2) = 1 := by
    have hcop' : IsCoprime a (2 * b) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    have h2 : IsCoprime a 2 := hcop'.of_mul_right_left
    have hb' : IsCoprime a b := hcop'.of_mul_right_right
    have hsq : IsCoprime (a ^ 2) (2 * b ^ 2) :=
      (h2.pow_left (m := 2)).mul_right (hb'.pow (m := 2) (n := 2))
    exact Int.isCoprime_iff_gcd_eq_one.mp hsq
  have ha2_odd : a ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, ha_odd]; norm_num
  obtain ⟨r, s, ht1, ht2, ht3, ht4, _, _⟩ := ht.coprime_classification' hcop2 ha2_odd hx
  have hrs_eq : r * s = b ^ 2 := by linarith
  have hr_ne : r ≠ 0 := by intro h0; rw [h0, zero_mul] at hrs_eq; nlinarith
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hrs_eq; nlinarith
  have habs_mul : |r| * |s| = b ^ 2 := by
    rw [← abs_mul, hrs_eq, abs_of_nonneg (sq_nonneg b)]
  have hcop_abs : Int.gcd |r| |s| = 1 := by
    simpa [Int.gcd, Int.natAbs_abs] using ht4
  obtain ⟨A, hA_pos, hA_eq⟩ := pos_sq_of_gcd_eq_one hcop_abs (abs_pos.mpr hr_ne) habs_mul
  rw [mul_comm] at habs_mul
  rw [Int.gcd_comm] at hcop_abs
  obtain ⟨B, hB_pos, hB_eq⟩ := pos_sq_of_gcd_eq_one hcop_abs (abs_pos.mpr hs_ne) habs_mul
  have hr2 : r ^ 2 = A ^ 4 := by
    rw [← sq_abs r, hA_eq]; ring
  have hs2 : s ^ 2 = B ^ 4 := by
    rw [← sq_abs s, hB_eq]; ring
  have hA4 : A ^ 4 = B ^ 4 + a ^ 2 := by linarith
  have hA_lt : A < x := by
    have h1 : A ≤ A ^ 2 := by nlinarith
    have h2 : A ^ 2 ≤ A ^ 4 := by nlinarith
    have h3 : 1 ≤ B ^ 4 := one_le_pow₀ (by omega : 1 ≤ B)
    linarith
  exact ⟨A, B, a, hA_pos, hB_pos, ha, hA_lt, hA4⟩

private lemma fermat1640_int :
    ∀ n : ℕ, ∀ x y z : ℤ, 0 < x → 0 < y → 0 < z → x.natAbs = n → x ^ 4 ≠ y ^ 4 + z ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z hx hy hz hxn heq
    by_cases hgcd : Int.gcd x y = 1
    · have hy_lt_x : y < x := by
        by_contra hge
        have h1 : x ≤ y := le_of_not_gt hge
        have h2 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx.le h1 4
        nlinarith [sq_pos_of_pos hz]
      have hx_odd : x % 2 = 1 := by
        by_contra hne
        have hx_even : x % 2 = 0 := by omega
        have hy_odd : y % 2 = 1 := by
          by_contra hyne
          have hy_even : y % 2 = 0 := by omega
          have h2g : (2 : ℤ) ∣ (Int.gcd x y : ℤ) :=
            Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hx_even) (Int.dvd_of_emod_eq_zero hy_even)
          rw [hgcd] at h2g; omega
        have hx4 : x ^ 4 % 4 = 0 := by
          obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hx_even
          have : (2 * k) ^ 4 = 4 * (4 * k ^ 4) := by ring
          rw [this]; omega
        have hy4 : y ^ 4 % 4 = 1 := by
          obtain ⟨k, hk⟩ : ∃ k : ℤ, y = 2 * k + 1 := ⟨y / 2, by omega⟩
          have : y ^ 4 = 4 * (4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
          rw [this]; omega
        have hz2 : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
          rcases Int.emod_two_eq_zero_or_one z with h0 | h1
          · left
            obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
            have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
            rw [this]; omega
          · right
            obtain ⟨k, hk⟩ : ∃ k : ℤ, z = 2 * k + 1 := ⟨z / 2, by omega⟩
            have : z ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
            rw [this]; omega
        omega
      rcases Int.emod_two_eq_zero_or_one y with hy_even | hy_odd
      · -- Case 1: y even, x odd, z odd
        have hcop_sq : IsCoprime (x ^ 2) (y ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).pow
        have hcop_pm : Int.gcd (x ^ 2 + y ^ 2) (x ^ 2 - y ^ 2) = 1 := by
          rw [← Int.isCoprime_iff_gcd_eq_one]
          have hodd_sum : (x ^ 2 + y ^ 2) % 2 = 1 := by
            have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_odd]; norm_num
            have hy2 : y ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hy_even]; norm_num
            omega
          have hcop2 : IsCoprime 2 (x ^ 2 + y ^ 2) := by
            rw [Int.isCoprime_iff_gcd_eq_one]
            have h1 : (Int.gcd 2 (x ^ 2 + y ^ 2) : ℤ) ∣ 2 := Int.gcd_dvd_left _ _
            have h2 : (Int.gcd 2 (x ^ 2 + y ^ 2) : ℤ) ∣ x ^ 2 + y ^ 2 := Int.gcd_dvd_right _ _
            have hle : Int.gcd 2 (x ^ 2 + y ^ 2) ≤ 2 := by
              have := Int.le_of_dvd (by norm_num) h1; omega
            have hpos : 0 < Int.gcd 2 (x ^ 2 + y ^ 2) := Int.gcd_pos_of_ne_zero_left _ (by norm_num)
            have hne2 : Int.gcd 2 (x ^ 2 + y ^ 2) ≠ 2 := by
              intro h2eq; rw [h2eq] at h2; omega
            omega
          have h2x2 : IsCoprime (x ^ 2 + y ^ 2) (2 * x ^ 2) := by
            refine IsCoprime.mul_right hcop2.symm ?_
            have h1 : IsCoprime (y ^ 2) (x ^ 2) := hcop_sq.symm
            have h2 := h1.add_mul_left_left 1
            simpa [add_comm] using h2
          have hdiff : x ^ 2 - y ^ 2 = 2 * x ^ 2 + (-1) * (x ^ 2 + y ^ 2) := by ring
          rw [hdiff]
          exact h2x2.add_mul_right_right (-1)
        have hprod : (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) = z ^ 2 := by linear_combination heq
        have hsum_pos : 0 < x ^ 2 + y ^ 2 := by nlinarith
        have hdif_pos : 0 < x ^ 2 - y ^ 2 := by nlinarith
        obtain ⟨u, hu_pos, hu_eq⟩ := pos_sq_of_gcd_eq_one hcop_pm hsum_pos hprod
        rw [mul_comm] at hprod
        rw [Int.gcd_comm] at hcop_pm
        obtain ⟨v, hv_pos, hv_eq⟩ := pos_sq_of_gcd_eq_one hcop_pm hdif_pos hprod
        have hu_odd : u % 2 = 1 := by
          have hsum_odd : (x ^ 2 + y ^ 2) % 2 = 1 := by
            have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_odd]; norm_num
            have hy2 : y ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hy_even]; norm_num
            omega
          rw [hu_eq, sq, Int.mul_emod] at hsum_odd
          rcases Int.emod_two_eq_zero_or_one u with h0 | h1
          · rw [h0] at hsum_odd; norm_num at hsum_odd
          · exact h1
        have hv_odd : v % 2 = 1 := by
          have hdif_odd : (x ^ 2 - y ^ 2) % 2 = 1 := by
            have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_odd]; norm_num
            have hy2 : y ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hy_even]; norm_num
            omega
          rw [hv_eq, sq, Int.mul_emod] at hdif_odd
          rcases Int.emod_two_eq_zero_or_one v with h0 | h1
          · rw [h0] at hdif_odd; norm_num at hdif_odd
          · exact h1
        have hv_lt_u : v < u := by nlinarith
        let p : ℤ := (u + v) / 2
        let q : ℤ := (u - v) / 2
        have hp_pos : 0 < p := by dsimp only [p]; omega
        have hq_pos : 0 < q := by dsimp only [q]; omega
        have hpq_add : p + q = u := by dsimp only [p, q]; omega
        have hpq_sub : p - q = v := by dsimp only [p, q]; omega
        have hcop_uv : Int.gcd u v = 1 := by
          set g : ℤ := (Int.gcd u v : ℤ)
          have hgu : g ∣ u ^ 2 := dvd_trans (Int.gcd_dvd_left u v) (dvd_pow_self u (by decide))
          have hgv : g ∣ v ^ 2 := dvd_trans (Int.gcd_dvd_right u v) (dvd_pow_self v (by decide))
          rw [← hu_eq] at hgu; rw [← hv_eq] at hgv
          have h1 : g ∣ (Int.gcd (x ^ 2 - y ^ 2) (x ^ 2 + y ^ 2) : ℤ) := Int.dvd_coe_gcd hgv hgu
          rw [hcop_pm] at h1
          have hpos : 0 < Int.gcd u v := Int.gcd_pos_of_ne_zero_left _ hu_pos.ne'
          have hle : g ≤ 1 := Int.le_of_dvd zero_lt_one h1
          omega
        have hcop_pq : Int.gcd p q = 1 := by
          set g : ℤ := (Int.gcd p q : ℤ)
          have hgp : g ∣ p := Int.gcd_dvd_left p q
          have hgq : g ∣ q := Int.gcd_dvd_right p q
          have hgu : g ∣ u := by rw [← hpq_add]; exact dvd_add hgp hgq
          have hgv : g ∣ v := by rw [← hpq_sub]; exact dvd_sub hgp hgq
          have hguv : g ∣ (Int.gcd u v : ℤ) := Int.dvd_coe_gcd hgu hgv
          rw [hcop_uv] at hguv
          have hpos : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_left _ hp_pos.ne'
          have hle : g ≤ 1 := Int.le_of_dvd zero_lt_one hguv
          omega
        have hpq_sq : p ^ 2 + q ^ 2 = x ^ 2 := by
          have h1 : 2 * (p ^ 2 + q ^ 2) = 2 * x ^ 2 := by
            have hu' : (p + q) ^ 2 = x ^ 2 + y ^ 2 := by rw [hpq_add]; exact hu_eq.symm
            have hv' : (p - q) ^ 2 = x ^ 2 - y ^ 2 := by rw [hpq_sub]; exact hv_eq.symm
            linear_combination hu' + hv'
          linarith
        have hpq_mul : p * q = 2 * (y / 2) ^ 2 := by
          have hy2 : 2 * (y / 2) = y := by omega
          have h1 : 4 * (p * q) = 4 * (2 * (y / 2) ^ 2) := by
            have hu' : (p + q) ^ 2 = x ^ 2 + y ^ 2 := by rw [hpq_add]; exact hu_eq.symm
            have hv' : (p - q) ^ 2 = x ^ 2 - y ^ 2 := by rw [hpq_sub]; exact hv_eq.symm
            linear_combination hu' - hv' - 2 * (y + 2 * (y / 2)) * hy2
          linarith
        have hstep : ∀ p₀ q₀ : ℤ, 0 < p₀ → 0 < q₀ → Int.gcd p₀ q₀ = 1 →
            p₀ % 2 = 1 → q₀ % 2 = 0 → p₀ ^ 2 + q₀ ^ 2 = x ^ 2 → p₀ * q₀ = 2 * (y / 2) ^ 2 → False := by
          intro p₀ q₀ hp₀ hq₀ hcop₀ hp₀_odd hq₀_even hsq₀ hmul₀
          have hq2_pos : 0 < q₀ / 2 := by omega
          have hq2_eq : 2 * (q₀ / 2) = q₀ := by omega
          have hmul1 : p₀ * (q₀ / 2) = (y / 2) ^ 2 := by
            have : 2 * (p₀ * (q₀ / 2)) = 2 * (y / 2) ^ 2 := by
              calc 2 * (p₀ * (q₀ / 2)) = p₀ * (2 * (q₀ / 2)) := by ring
                _ = p₀ * q₀ := by rw [hq2_eq]
                _ = 2 * (y / 2) ^ 2 := hmul₀
            linarith
          have hcop1 : Int.gcd p₀ (q₀ / 2) = 1 := by
            set g : ℤ := (Int.gcd p₀ (q₀ / 2) : ℤ)
            have hg1 : g ∣ p₀ := Int.gcd_dvd_left _ _
            have hg2 : g ∣ q₀ := by
              rw [← hq2_eq]; exact dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) 2
            have h12 : g ∣ (Int.gcd p₀ q₀ : ℤ) := Int.dvd_coe_gcd hg1 hg2
            rw [hcop₀] at h12
            have hpos : 0 < Int.gcd p₀ (q₀ / 2) := Int.gcd_pos_of_ne_zero_left _ hp₀.ne'
            have hle : g ≤ 1 := Int.le_of_dvd zero_lt_one h12
            omega
          obtain ⟨a, ha_pos, ha_eq⟩ := pos_sq_of_gcd_eq_one hcop1 hp₀ hmul1
          rw [mul_comm] at hmul1
          rw [Int.gcd_comm] at hcop1
          obtain ⟨b, hb_pos, hb_eq⟩ := pos_sq_of_gcd_eq_one hcop1 hq2_pos hmul1
          have ha_odd : a % 2 = 1 := by
            rw [ha_eq, sq, Int.mul_emod] at hp₀_odd
            rcases Int.emod_two_eq_zero_or_one a with h0 | h1
            · rw [h0] at hp₀_odd; norm_num at hp₀_odd
            · exact h1
          have hcop_a2b : Int.gcd a (2 * b) = 1 := by
            set g : ℤ := (Int.gcd a (2 * b) : ℤ)
            have hga : g ∣ a := Int.gcd_dvd_left _ _
            have hg2b : g ∣ 2 * b := Int.gcd_dvd_right _ _
            have hgp₀ : g ∣ p₀ := by rw [ha_eq]; exact dvd_trans hga (dvd_pow_self a (by decide))
            have hgq₀ : g ∣ q₀ := by
              have h1 : g ∣ 2 * b ^ 2 := by
                have := dvd_mul_of_dvd_left hg2b b
                simpa [sq, mul_assoc] using this
              have h2 : q₀ = 2 * b ^ 2 := by linarith
              rwa [h2]
            have h12 : g ∣ (Int.gcd p₀ q₀ : ℤ) := Int.dvd_coe_gcd hgp₀ hgq₀
            rw [hcop₀] at h12
            have hpos : 0 < Int.gcd a (2 * b) := Int.gcd_pos_of_ne_zero_left _ ha_pos.ne'
            have hle : g ≤ 1 := Int.le_of_dvd zero_lt_one h12
            omega
          have ha4 : a ^ 4 + 4 * b ^ 4 = x ^ 2 := by
            have h1 : a ^ 4 = p₀ ^ 2 := by rw [ha_eq]; ring
            have h2 : 4 * b ^ 4 = q₀ ^ 2 := by
              have hq' : q₀ = 2 * b ^ 2 := by linarith
              rw [hq']; ring
            linarith
          obtain ⟨A, B, C, hA, hB, hC, hAlt, hA4⟩ :=
            descent_from_sq_add_four_pow ha_pos hb_pos hx hcop_a2b ha_odd ha4
          exact ih A.natAbs (by omega) A B C hA hB hC rfl hA4
        have hpq_parity : (p % 2 = 1 ∧ q % 2 = 0) ∨ (q % 2 = 1 ∧ p % 2 = 0) := by
          rcases Int.emod_two_eq_zero_or_one p with hp0 | hp1 <;>
            rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
          · exfalso; omega
          · exact Or.inr ⟨hq1, hp0⟩
          · exact Or.inl ⟨hp1, hq0⟩
          · exfalso; omega
        rcases hpq_parity with ⟨hp1, hq0⟩ | ⟨hq1, hp0⟩
        · exact hstep p q hp_pos hq_pos hcop_pq hp1 hq0 hpq_sq hpq_mul
        · exact hstep q p hq_pos hp_pos (by rwa [Int.gcd_comm]) hq1 hp0
            (by linarith) (by linarith)
      · -- Case 2: y odd, x odd, z even; direct descent to smaller u < x
        have hx2_even : (x ^ 2 + y ^ 2) % 2 = 0 := by
          have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_odd]; norm_num
          have hy2 : y ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hy_odd]; norm_num
          omega
        have hdif_even : (x ^ 2 - y ^ 2) % 2 = 0 := by
          have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_odd]; norm_num
          have hy2 : y ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hy_odd]; norm_num
          omega
        have hz_even : z % 2 = 0 := by
          have hz2 : z ^ 2 % 2 = 0 := by
            have hx4 : x ^ 4 % 2 = 1 := by
              rw [show x ^ 4 = (x * x) * (x * x) by ring, Int.mul_emod, Int.mul_emod x x, hx_odd]
              norm_num
            have hy4 : y ^ 4 % 2 = 1 := by
              rw [show y ^ 4 = (y * y) * (y * y) by ring, Int.mul_emod, Int.mul_emod y y, hy_odd]
              norm_num
            omega
          rcases Int.emod_two_eq_zero_or_one z with h0 | h1
          · exact h0
          · rw [sq, Int.mul_emod, h1] at hz2; norm_num at hz2
        let m : ℤ := (x ^ 2 + y ^ 2) / 2
        let k : ℤ := (x ^ 2 - y ^ 2) / 2
        have hm_pos : 0 < m := by
          have h1 : 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
          dsimp only [m]; omega
        have hk_pos : 0 < k := by
          have h1 : y ^ 2 < x ^ 2 := by nlinarith
          dsimp only [k]; omega
        have hmk_add : m + k = x ^ 2 := by dsimp only [m, k]; omega
        have hmk_sub : m - k = y ^ 2 := by dsimp only [m, k]; omega
        have hcop_sq : Int.gcd (x ^ 2) (y ^ 2) = 1 :=
          Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).pow
        have hcop_mk : Int.gcd m k = 1 := by
          set g : ℤ := (Int.gcd m k : ℤ)
          have hgm : g ∣ m := Int.gcd_dvd_left m k
          have hgk : g ∣ k := Int.gcd_dvd_right m k
          have hgx : g ∣ x ^ 2 := by rw [← hmk_add]; exact dvd_add hgm hgk
          have hgy : g ∣ y ^ 2 := by rw [← hmk_sub]; exact dvd_sub hgm hgk
          have hgxy : g ∣ (Int.gcd (x ^ 2) (y ^ 2) : ℤ) := Int.dvd_coe_gcd hgx hgy
          rw [hcop_sq] at hgxy
          have hpos : 0 < Int.gcd m k := Int.gcd_pos_of_ne_zero_left _ hm_pos.ne'
          have hle : g ≤ 1 := Int.le_of_dvd zero_lt_one hgxy
          omega
        have hmk_mul : m * k = (z / 2) ^ 2 := by
          have hz2 : 2 * (z / 2) = z := by omega
          have h1 : 4 * (m * k) = 4 * (z / 2) ^ 2 := by
            have h4 : 4 * (m * k) = (m + k) ^ 2 - (m - k) ^ 2 := by ring
            rw [hmk_add, hmk_sub] at h4
            linear_combination h4 + heq - (z + 2 * (z / 2)) * hz2
          linarith
        obtain ⟨u, hu_pos, hu_eq⟩ := pos_sq_of_gcd_eq_one hcop_mk hm_pos hmk_mul
        rw [mul_comm] at hmk_mul
        rw [Int.gcd_comm] at hcop_mk
        obtain ⟨v, hv_pos, hv_eq⟩ := pos_sq_of_gcd_eq_one hcop_mk hk_pos hmk_mul
        have hnew : u ^ 4 = v ^ 4 + (x * y) ^ 2 := by
          have h1 : u ^ 4 = m ^ 2 := by rw [hu_eq]; ring
          have h2 : v ^ 4 = k ^ 2 := by rw [hv_eq]; ring
          have hmk : m ^ 2 - k ^ 2 = (m + k) * (m - k) := by ring
          rw [hmk_add, hmk_sub] at hmk
          linear_combination h1 - h2 + hmk
        have hu_lt_x : u < x := by
          have hu2_lt : u ^ 2 < x ^ 2 := by linarith
          nlinarith
        have hnat_lt : u.natAbs < n := by omega
        exact ih u.natAbs hnat_lt u v (x * y) hu_pos hv_pos (mul_pos hx hy) rfl hnew
    · -- Reduce by g = Int.gcd x y > 1
      set g : ℕ := Int.gcd x y
      have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left _ hx.ne'
      have hg_gt1 : 1 < g := by omega
      have hgx : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
      have hgy : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
      obtain ⟨x', hx'⟩ := hgx
      obtain ⟨y', hy'⟩ := hgy
      have hx'_pos : 0 < x' := by nlinarith
      have hy'_pos : 0 < y' := by nlinarith
      have hg4_z2 : (g : ℤ) ^ 4 ∣ z ^ 2 := by
        refine ⟨x' ^ 4 - y' ^ 4, ?_⟩
        rw [hx', hy'] at heq
        linarith
      have hg2_z : (g : ℤ) ^ 2 ∣ z := by
        have hnat : (g ^ 2) ^ 2 ∣ z.natAbs ^ 2 := by
          have h1 : (((g ^ 2) ^ 2 : ℕ) : ℤ) ∣ ((z.natAbs ^ 2 : ℕ) : ℤ) := by
            push_cast
            rw [sq_abs]
            have hg4 : ((g : ℤ) ^ 2) ^ 2 = (g : ℤ) ^ 4 := by ring
            rw [hg4]
            exact hg4_z2
          exact Int.natCast_dvd_natCast.mp h1
        have hnat2 : g ^ 2 ∣ z.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnat
        exact Int.natCast_dvd.mpr hnat2 |> fun h => by push_cast at h; exact h
      obtain ⟨z', hz'⟩ := hg2_z
      have hz'_pos : 0 < z' := by nlinarith
      have heq' : x' ^ 4 = y' ^ 4 + z' ^ 2 := by
        have hg4_pos : (0 : ℤ) < (g : ℤ) ^ 4 := pow_pos (by omega) 4
        have hmul : (g : ℤ) ^ 4 * x' ^ 4 = (g : ℤ) ^ 4 * (y' ^ 4 + z' ^ 2) := by
          rw [hx', hy', hz'] at heq; linarith
        exact mul_left_cancel₀ hg4_pos.ne' hmul
      have hx'_lt : x'.natAbs < n := by
        have : x' < x := by nlinarith
        omega
      exact ih x'.natAbs hx'_lt x' y' z' hx'_pos hy'_pos hz'_pos rfl heq'

end Conjectures.Goldbach.Fermat1640Aux

theorem Conjectures.Goldbach.Fermat1640InfiniteDescentX4MinusY4 : (letI := Classical.propDecidable;
∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  x ^ 4 ≠ y ^ 4 + z ^ 2) := by
  intro x y z hx hy hz h
  have hz_eq : (x : ℤ) ^ 4 = (y : ℤ) ^ 4 + (z : ℤ) ^ 2 := by exact_mod_cast h
  exact Conjectures.Goldbach.Fermat1640Aux.fermat1640_int x (x : ℤ) (y : ℤ) (z : ℤ)
    (by omega) (by omega) (by omega) rfl hz_eq
