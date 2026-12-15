import Conjectures.Erdos.Oai14Catalan.OddComplete

namespace CatalanFour

theorem square_of_rat (z : ℤ) (q : ℚ) (h : (z : ℚ) = q ^ 2) :
    ∃ r : ℤ, z = r ^ 2 := by
  have hd : q.den ^ 2 = 1 := by
    have hh := congrArg Rat.den h
    simpa only [Rat.den_intCast, Rat.den_pow] using hh.symm
  have hd1 : q.den = 1 := by nlinarith [q.den_pos]
  have hq : (q.num : ℚ) = q := Rat.intCast_num_of_den_eq_one hd1
  refine ⟨q.num, ?_⟩
  apply Rat.intCast_injective
  push_cast
  rw [hq]
  exact h

theorem positive_square_factor {a b z : ℤ} (ha : 0 < a)
    (hcop : Int.gcd a b = 1) (he : a * b = z ^ 2) :
    ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r,hr⟩ := Int.sq_of_gcd_eq_one hcop he
  have er : a = r ^ 2 := by
    rcases hr with h | h
    · exact h
    · nlinarith [sq_nonneg r]
  have rn : r ≠ 0 := by intro h; simp [h] at er; omega
  exact ⟨|r|, abs_pos.mpr rn, by simpa only [sq_abs] using er⟩

theorem coprime_difference_sum {m n : ℤ} (hcop : Int.gcd m n = 1)
    (par : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) :
    Int.gcd (m - n) (m + n) = 1 := by
  let g := Int.gcd (m - n) (m + n)
  have h1 : (g : ℤ) ∣ m - n := Int.gcd_dvd_left _ _
  have h2 : (g : ℤ) ∣ m + n := Int.gcd_dvd_right _ _
  have hm : (g : ℤ) ∣ 2 * m := by
    convert dvd_add h1 h2 using 1 <;> ring
  have hn : (g : ℤ) ∣ 2 * n := by
    convert dvd_sub h2 h1 using 1 <;> ring
  obtain ⟨r,s,hrs⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hd : (g : ℤ) ∣ r * (2 * m) + s * (2 * n) :=
    dvd_add (dvd_mul_of_dvd_right hm r) (dvd_mul_of_dvd_right hn s)
  have e : r * (2 * m) + s * (2 * n) = 2 := by linear_combination 2 * hrs
  rw [e] at hd
  have gd : g ∣ 2 := by exact_mod_cast hd
  rcases (Nat.dvd_prime Nat.prime_two).mp gd with h | h
  · exact h
  · rw [h] at h1
    have he := Int.emod_eq_zero_of_dvd h1
    rcases par with par | par <;> omega

def Triangle (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
    ∃ q : ℚ, (a : ℚ) * b = 2 * q ^ 2

set_option maxHeartbeats 800000 in
theorem smaller_triangle {m n : ℤ} (hn : 0 < n) (hmn : n < m)
    (hcop : Int.gcd m n = 1)
    (hcop2 : Int.gcd (m ^ 2 - n ^ 2) (2 * m * n) = 1)
    (par : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0)
    (q : ℚ) (harea : (m : ℚ) * n * (m ^ 2 - n ^ 2) = q ^ 2) :
    ∃ a b c : ℤ, Triangle a b c ∧ c < m ^ 2 + n ^ 2 := by
  have hm : 0 < m := by omega
  have ha : 0 < m ^ 2 - n ^ 2 := by nlinarith
  have hp : 0 < m * n := mul_pos hm hn
  have hc : IsCoprime (m ^ 2 - n ^ 2) (m * n) := by
    have hc := Int.isCoprime_iff_gcd_eq_one.mpr hcop2
    rw [mul_assoc] at hc
    exact hc.of_mul_right_right
  obtain ⟨z,hz⟩ := square_of_rat ((m ^ 2 - n ^ 2) * (m * n)) q (by
    push_cast
    rw [mul_comm]
    exact harea)
  obtain ⟨u,hu,heu⟩ := positive_square_factor ha
    (Int.isCoprime_iff_gcd_eq_one.mp hc) hz
  have hz' : (m * n) * (m ^ 2 - n ^ 2) = z ^ 2 := by rw [mul_comm]; exact hz
  obtain ⟨v,hv,hev⟩ := positive_square_factor hp
    (Int.isCoprime_iff_gcd_eq_one.mp hc.symm) hz'
  obtain ⟨k,hk,hek⟩ := positive_square_factor hm hcop hev
  obtain ⟨l,hl,hel⟩ := positive_square_factor (a:=n) (b:=m) (z:=v) hn
    (by rw [Int.gcd_comm]; exact hcop) (by simpa only [mul_comm] using hev)
  have hpm : (m - n) * (m + n) = u ^ 2 := by rw [← heu]; ring
  obtain ⟨s,hs,hes⟩ := positive_square_factor (by omega : 0 < m - n)
    (coprime_difference_sum hcop par) hpm
  obtain ⟨r,hr,her⟩ := positive_square_factor (a:=m+n) (b:=m-n) (z:=u) (by omega : 0 < m + n)
    (by rw [Int.gcd_comm]; exact coprime_difference_sum hcop par)
    (by simpa only [mul_comm] using hpm)
  have hsr : s < r := by nlinarith only [her,hes,hn,hs,hr]
  have hap : 0 < r + s := by omega
  have hbp : 0 < r - s := by omega
  have hcp : 0 < 2 * k := by omega
  have ep : (r + s) ^ 2 + (r - s) ^ 2 = (2 * k) ^ 2 := by linear_combination -2*her-2*hes+4*hek
  have ar : ((r + s : ℤ) : ℚ) * (r - s : ℤ) = 2 * (l : ℚ) ^ 2 := by
    have e : (r + s) * (r - s) = 2 * l ^ 2 := by linear_combination -her+hes+2*hel
    exact_mod_cast e
  refine ⟨r+s,r-s,2*k,⟨hap,hbp,hcp,ep,⟨(l : ℚ),ar⟩⟩,?_⟩
  have hkbound : k ≤ m := by nlinarith only [hek, Int.le_self_sq k]
  have hm2 : 0 ≤ m - 2 := by omega
  nlinarith only [hkbound, mul_nonneg hm.le hm2, sq_pos_of_pos hn]

end CatalanFour
