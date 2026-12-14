import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book001CaseOne

-- Catalan.Cassels.ErrorBound
section
open scoped BigOperators

namespace Catalan

lemma cassels_index_mul_gt (p q : ℕ) (hq : 0 < q) :
    p < casselsIndex p q * q := by
  have hmod := Nat.mod_lt p hq
  have hdecomp := Nat.mod_add_div p q
  unfold casselsIndex
  nlinarith

lemma cassels_scaled_power (a : ℝ) (ha : a ≠ 0) (q m k : ℕ) (hk : k ≤ m) :
    a ^ (m * q) * (1 / a ^ q) ^ k = a ^ (q * (m - k)) := by
  have he : q * (m - k) + q * k = m * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk, Nat.mul_comm]
  rw [one_div, inv_pow, ← pow_mul, ← he, pow_add]
  exact mul_inv_cancel_right₀ (pow_ne_zero _ ha) _

lemma cassels_error_real_identity (p q : ℕ) (a y : ℤ)
    (ha : (a : ℝ) ≠ 0) (hmq : p ≤ casselsIndex p q * q)
    (hF : casselsF p q (1 / (a : ℝ) ^ q) = (y : ℝ) / (a : ℝ) ^ p) :
    (casselsError p q a y : ℝ) =
      (a : ℝ) ^ (casselsIndex p q * q) *
        (casselsF p q (1 / (a : ℝ) ^ q) -
          casselsTaylor p q (casselsIndex p q) (1 / (a : ℝ) ^ q)) := by
  unfold casselsError casselsTaylor
  push_cast
  rw [hF, mul_sub, Finset.mul_sum]
  congr 1
  · have he := Nat.sub_add_cancel hmq
    conv_rhs => rw [← he, pow_add]
    field_simp
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ casselsIndex p q := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← mul_assoc, mul_comm ((a : ℝ) ^ _) (casselsCoeff p q k : ℝ), mul_assoc,
      cassels_scaled_power (a : ℝ) ha q (casselsIndex p q) k hk']

lemma cassels_root_identification (p q : ℕ) (hpodd : Odd p) (hqodd : Odd q)
    (hq0 : q ≠ 0) (x y a : ℝ) (ha : a ≠ 0)
    (hxa : x - 1 = a ^ q) (h : x ^ p = y ^ q + 1)
    (ht : |1 / a ^ q| ≤ (1 : ℝ) / 2) :
    casselsF p q (1 / a ^ q) = y / a ^ p := by
  have hx : 1 + 1 / a ^ q = x / a ^ q := by
    apply (eq_div_iff (pow_ne_zero _ ha)).mpr
    field_simp
    linarith
  have he : (y / a ^ p) ^ q = (1 + 1 / a ^ q) ^ p - (1 / a ^ q) ^ p := by
    rw [hx]
    simp only [div_pow, one_pow, ← pow_mul, Nat.mul_comm p q]
    rw [← sub_div]
    congr 1
    linarith
  obtain ⟨hL, _, hB⟩ := cassels_root_inputs_lower p hpodd (1 / a ^ q) ht
  have hy : 0 < y / a ^ p := hqodd.pow_pos_iff.mp (he ▸ hL.trans_le hB)
  unfold casselsF
  rw [← he, one_div]
  exact Real.pow_rpow_inv_natCast hy.le hq0

lemma cassels_abs_power_lower (a : ℝ) (q : ℕ) (ha : 2 ≤ |a|) (hq : 3 ≤ q) :
    8 ≤ |a| ^ q := by
  have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
  have h2 : (2 : ℝ) ^ q ≤ |a| ^ q := pow_le_pow_left₀ (by norm_num) ha q
  norm_num at h1
  exact h1.trans h2

lemma cassels_abs_x_bounds (a x : ℝ) (q : ℕ) (hx : x - 1 = a ^ q) :
    |a| ^ q - 1 ≤ |x| ∧ |x| ≤ |a| ^ q + 1 := by
  have h1 := abs_sub x 1
  have h2 := abs_add_le (x - 1) 1
  rw [hx, abs_pow, abs_one] at h1
  rw [sub_add_cancel, hx, abs_pow, abs_one] at h2
  exact ⟨by linarith, h2⟩

lemma cassels_geometric_scaled_bound (A : ℝ) (m : ℕ) (hA : 8 ≤ A) :
    A ^ m * ((1 / A) ^ (m + 1) / (1 - 1 / A) ^ 2) = A / (A - 1) ^ 2 := by
  have hA0 : A ≠ 0 := by linarith
  have hA1 : A - 1 ≠ 0 := by linarith
  rw [pow_succ, mul_div_assoc, ← mul_assoc]
  have hc : A ^ m * (1 / A) ^ m = 1 := by
    rw [← mul_pow, mul_one_div_cancel hA0, one_pow]
  rw [hc, one_mul]
  field_simp

lemma cassels_geometric_comparison (A X : ℝ) (hA : 8 ≤ A)
    (hXlo : A - 1 ≤ X) (hXhi : X ≤ A + 1) :
    A / (A - 1) ^ 2 ≤ 1 / (X - 3) := by
  have hA1 : 0 < A - 1 := by linarith
  have hA2 : 0 < A - 2 := by linarith
  have hX3 : 0 < X - 3 := by linarith
  calc
    A / (A - 1) ^ 2 ≤ 1 / (A - 2) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hA1) hA2).mpr
      nlinarith
    _ ≤ 1 / (X - 3) := by
      exact one_div_le_one_div_of_le hX3 (by linarith)

lemma cassels_error_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y a : ℤ) (ha : 2 ≤ |a|) (hxa : x - 1 = a ^ q)
    (h : x ^ p = y ^ q + 1) :
    |casselsError p q a y| ≤ 1 / (((|x| : ℤ) : ℚ) - 3) := by
  have haR : (2 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero] at haR
    norm_num at haR
  have hxaR : (x : ℝ) - 1 = (a : ℝ) ^ q := by exact_mod_cast hxa
  have hR : (x : ℝ) ^ p = (y : ℝ) ^ q + 1 := by exact_mod_cast h
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let A : ℝ := |(a : ℝ)| ^ q
  have hA : 8 ≤ A := cassels_abs_power_lower (a : ℝ) q haR hq3
  have hA0 : 0 < A := by linarith
  have htA : |1 / (a : ℝ) ^ q| = 1 / A := by
    simp only [abs_div, abs_one, abs_pow, A]
  have ht : |1 / (a : ℝ) ^ q| ≤ (1 : ℝ) / 2 := by
    rw [htA]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hF := cassels_root_identification p q (hp.odd_of_ne_two hp2)
    (hq.odd_of_ne_two hq2) hq.ne_zero (x : ℝ) (y : ℝ) (a : ℝ) ha0 hxaR hR ht
  have hE := cassels_error_real_identity p q a y ha0
    (cassels_index_mul_gt p q hq.pos).le hF
  have hrem := cassels_remainder_bound p q hp hq hp2 hq2 hqp
    (1 / (a : ℝ) ^ q) ht
  have hscale : |(a : ℝ) ^ (casselsIndex p q * q)| = A ^ casselsIndex p q := by
    rw [abs_pow, Nat.mul_comm, pow_mul]
  have hbound : |(casselsError p q a y : ℝ)| ≤
      A / (A - 1) ^ 2 := by
    rw [hE, abs_mul, hscale]
    calc
      _ ≤ A ^ casselsIndex p q *
          (|1 / (a : ℝ) ^ q| ^ (casselsIndex p q + 1) /
            (1 - |1 / (a : ℝ) ^ q|) ^ 2) :=
        mul_le_mul_of_nonneg_left hrem (pow_nonneg hA0.le _)
      _ = A / (A - 1) ^ 2 := by
        rw [htA]
        exact cassels_geometric_scaled_bound A (casselsIndex p q) hA
  obtain ⟨hXlo, hXhi⟩ := cassels_abs_x_bounds (a : ℝ) (x : ℝ) q hxaR
  have hfinal := hbound.trans (cassels_geometric_comparison A |(x : ℝ)| hA hXlo hXhi)
  exact_mod_cast hfinal


end Catalan
end


-- Catalan.Cassels.FactorialCore
section
open scoped BigOperators

namespace Catalan

theorem cassels_factorial_core_spec
    (q k : ℕ) (hq : q.Prime) :
    0 < casselsFactorialCore q k ∧
    k.factorial = q ^ padicValNat q k.factorial * casselsFactorialCore q k ∧
    (¬ q ∣ casselsFactorialCore q k) ∧
    q.Coprime (casselsFactorialCore q k) := by
  let n : ℕ := k.factorial
  let e : ℕ := padicValNat q n
  let u : ℕ := n / q ^ e
  have hn : 0 < n := by
    dsimp [n]
    exact Nat.factorial_pos k
  have hpow : q ^ e ∣ n := by
    apply (Nat.pow_dvd_iff_le_multiplicity hq.ne_one hn.ne').2
    exact Nat.padicValNat_def.le
  have hdecomp : n = q ^ e * u := by
    dsimp [u]
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel hpow).symm
  have hu : 0 < u := by
    by_contra h
    have hu0 : u = 0 := Nat.eq_zero_of_not_pos h
    rw [hu0, mul_zero] at hdecomp
    exact hn.ne' hdecomp
  have hnot : ¬ q ∣ u := by
    intro hqu
    have hmul : q ^ e * q ∣ q ^ e * u := Nat.mul_dvd_mul_left _ hqu
    have hs : q ^ (e + 1) ∣ n := by
      rw [pow_succ, hdecomp]
      exact hmul
    have hle : e + 1 ≤ padicValNat q n :=
      by simpa only [Nat.padicValNat_def] using (Nat.pow_dvd_iff_le_multiplicity hq.ne_one hn.ne').1 hs
    exact (Nat.not_succ_le_self e) hle
  have hcop : q.Coprime u := hq.coprime_iff_not_dvd.2 hnot
  simpa only [casselsFactorialCore, n, e, u] using ⟨hu, hdecomp, hnot, hcop⟩

theorem cassels_numProd_not_dvd
    (p q k : ℕ) (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ¬ (q : ℤ) ∣ casselsNumProd p q k := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  unfold casselsNumProd
  apply hqZ.not_dvd_finsetProd
  intro i hi hdiv
  apply hqp
  have hqi : (q : ℤ) ∣ (i : ℤ) * (q : ℤ) := by
    exact dvd_mul_of_dvd_right (dvd_refl (q : ℤ)) _
  have hadd : (q : ℤ) ∣ ((p : ℤ) - (i : ℤ) * (q : ℤ)) + (i : ℤ) * (q : ℤ) :=
    dvd_add hdiv hqi
  have hpZ : (q : ℤ) ∣ (p : ℤ) := by simpa using hadd
  simpa using (Int.natCast_dvd.mp hpZ)


end Catalan
end


-- Catalan.Cassels.FactorialTransfer
section
open scoped BigOperators

namespace Catalan

lemma cassels_factorial_divisor_dvd_numProd (p q d k : Nat) (hd : 0 < d)
    (hdk : d ∣ k.factorial) (hqd : q.Coprime d) :
    (d : Int) ∣ casselsNumProd p q k := by
  obtain ⟨s, hs⟩ := Int.mod_coprime hqd
  let r : Int := (p : Int) * s
  have hpr : (p : Int) ≡ (q : Int) * r [ZMOD (d : Int)] := by
    simpa [r, mul_assoc, mul_comm, mul_left_comm] using (hs.mul_left (p : Int)).symm
  have hprod : casselsNumProd p q k ≡
      ∏ i ∈ Finset.range k, (-(q : Int)) * (-r + (i : Int)) [ZMOD (d : Int)] := by
    unfold casselsNumProd
    apply Int.ModEq.prod
    intro i hi
    convert hpr.sub_right ((i : Int) * (q : Int)) using 1
    ring
  have hdf : (d : Int) ∣ (k.factorial : Int) := by
    exact_mod_cast hdk
  have hfac : (d : Int) ∣ ∏ i ∈ Finset.range k, (-r + (i : Int)) :=
    hdf.trans (Nat.factorial_coe_dvd_prod k (-r))
  have hscaled : (d : Int) ∣
      ∏ i ∈ Finset.range k, (-(q : Int)) * (-r + (i : Int)) := by
    rw [Finset.prod_mul_distrib]
    exact dvd_mul_of_dvd_right hfac _
  exact hprod.dvd_iff.mpr hscaled

end Catalan
end


-- Catalan.Cassels.Denominator
section
namespace Catalan

lemma cassels_coeffNum_mul_core (p q k : ℕ) (hq : q.Prime) :
    casselsNumProd p q k =
      (casselsFactorialCore q k : ℤ) * casselsCoeffNum p q k := by
  obtain ⟨hpos, hfac, _, hcop⟩ := cassels_factorial_core_spec q k hq
  have hcoreDvd : casselsFactorialCore q k ∣ k.factorial := by
    exact ⟨q ^ padicValNat q k.factorial, by simpa only [Nat.mul_comm] using hfac⟩
  have hdvd := cassels_factorial_divisor_dvd_numProd
    p q (casselsFactorialCore q k) k hpos hcoreDvd hcop
  unfold casselsCoeffNum
  simpa only [Int.mul_comm] using (Int.ediv_mul_cancel hdvd).symm

lemma cassels_coeff_eq_coeffNum (p q k : ℕ) (hq : q.Prime) :
    casselsCoeff p q k =
      (casselsCoeffNum p q k : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  obtain ⟨hpos, hfac, _, _⟩ := cassels_factorial_core_spec q k hq
  exact cassels_coeff_eq_of_factorization p q k (casselsFactorialCore q k)
    (casselsCoeffNum p q k) hq.ne_zero hpos.ne' hfac
    (cassels_coeffNum_mul_core p q k hq)

lemma cassels_coeffNum_not_dvd (p q k : ℕ)
    (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ¬ (q : ℤ) ∣ casselsCoeffNum p q k := by
  intro hdiv
  apply cassels_numProd_not_dvd p q k hq hqp
  rw [cassels_coeffNum_mul_core p q k hq]
  exact dvd_mul_of_dvd_right hdiv _

lemma cassels_coeff_denominator (p q : ℕ) (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ∃ B : ℕ → ℤ, (∀ k, ¬ (q : ℤ) ∣ B k) ∧
      ∀ k, casselsCoeff p q k = (B k : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  exact ⟨casselsCoeffNum p q, fun k => cassels_coeffNum_not_dvd p q k hq hqp,
    fun k => cassels_coeff_eq_coeffNum p q k hq⟩

lemma cassels_coeff_padicValRat (p q : ℕ) (hq : q.Prime)
    (hqp : ¬ q ∣ p) (k : ℕ) :
    padicValRat q (casselsCoeff p q k) = -(casselsDenExp q k : ℤ) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨B, hBunit, hB⟩ := cassels_coeff_denominator p q hq hqp
  have hb0 : B k ≠ 0 := by
    intro hb
    apply hBunit k
    rw [hb]
    exact dvd_zero _
  have hbQ : (B k : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [hB k, padicValRat.div hbQ (pow_ne_zero _ hqQ),
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (hBunit k),
    padicValRat.pow, padicValRat.self hq.one_lt, mul_one]
  simp only [Nat.cast_zero, zero_sub]


end Catalan
end


-- Catalan.Cassels.ErrorIntegral
section
open scoped BigOperators

namespace Catalan

lemma cassels_denexp_strictMono (q : ℕ) (hq : q.Prime) :
    StrictMono (casselsDenExp q) := by
  let : Fact q.Prime := ⟨hq⟩
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [casselsDenExp, Nat.factorial_succ,
    Nat.padicValNat_def, Nat.multiplicity_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
  omega

lemma cassels_denexp_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) :
    casselsDenExp q (casselsIndex p q) ≤ p - 2 := by
  let : Fact q.Prime := ⟨hq⟩
  let m := casselsIndex p q
  have hq3 : 3 ≤ q := by have ht := hq.two_le; omega
  have hp5 : 5 ≤ p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  have hm0 : m ≠ 0 := Nat.succ_ne_zero (p / q)
  have hv : (q - 1) * padicValNat q m.factorial < m := by
    simpa only [Nat.padicValNat_def] using sub_one_mul_multiplicity_factorial_lt_of_ne_zero q hm0
  have hdiv := Nat.div_add_mod p q
  have hmq : m * q ≤ p + q := by
    dsimp [m, casselsIndex]
    have := Nat.div_mul_le_self p q
    nlinarith
  have hp1 : p - 1 + 1 = p := by omega
  have hp2' : p - 2 + 2 = p := by omega
  have hq1 : q - 1 + 1 = q := by omega
  have hq2' : q - 2 + 2 = q := by omega
  have hproduct : 3 ≤ (p - 2) * (q - 2) := by
    have h1 : 3 ≤ p - 2 := by omega
    have h2 : 1 ≤ q - 2 := by omega
    calc
      3 = 3 * 1 := by norm_num
      _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul h1 h2
  have hcomp : p + q ≤ (p - 1) * (q - 1) := by
    have he : (p - 1) * (q - 1) + 3 = p + q + (p - 2) * (q - 2) := by
      calc
        _ = ((p - 2) + 1) * ((q - 2) + 1) + 3 := by
          rw [show p - 1 = (p - 2) + 1 by omega,
            show q - 1 = (q - 2) + 1 by omega]
        _ = ((p - 2) + 2) + ((q - 2) + 2) + (p - 2) * (q - 2) := by ring
        _ = _ := by rw [hp2', hq2']
    omega
  have hmul : (q - 1) * casselsDenExp q m < (q - 1) * (p - 1) := by
    have he : (q - 1) * casselsDenExp q m + m =
        m * q + (q - 1) * padicValNat q m.factorial := by
      dsimp [casselsDenExp]
      calc
        _ = m * ((q - 1) + 1) + (q - 1) * padicValNat q m.factorial := by ring
        _ = _ := by rw [hq1]
    have hfirst : (q - 1) * casselsDenExp q m < m * q := by
      apply Nat.lt_of_add_lt_add_right (n := m)
      rw [he]
      exact Nat.add_lt_add_left hv _
    exact hfirst.trans_le (by simpa only [Nat.mul_comm] using hmq.trans hcomp)
  have hlt : casselsDenExp q m < p - 1 := by
    by_contra hn
    have hn' : p - 1 ≤ casselsDenExp q m := by omega
    have ht := Nat.mul_le_mul_left (q - 1) hn'
    omega
  change casselsDenExp q m ≤ p - 2
  omega

lemma cassels_error_integral_nonzero (p q : ℕ) (hq : q.Prime)
    (hqp : ¬ q ∣ p) (a y : ℤ) :
    ∃ N : ℤ, N ≠ 0 ∧ (N : ℚ) =
      (casselsScale p q : ℚ) * casselsError p q a y := by
  classical
  obtain ⟨B, hBunit, hB⟩ := cassels_coeff_denominator p q hq hqp
  let m := casselsIndex p q
  let E := casselsDenExp q m
  let D : ℤ := (q : ℤ) ^ E
  let c : ℕ → ℤ := fun k => (q : ℤ) ^ (E - casselsDenExp q k) * B k
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hmono := cassels_denexp_strictMono q hq
  have hclear : ∀ k, k ≤ m → (c k : ℚ) = (D : ℚ) * casselsCoeff p q k := by
    intro k hk
    have hEk : casselsDenExp q k ≤ E := hmono.monotone hk
    have he : E - casselsDenExp q k + casselsDenExp q k = E := by omega
    have hpow : (q : ℚ) ^ E =
        (q : ℚ) ^ (E - casselsDenExp q k) * (q : ℚ) ^ casselsDenExp q k := by
      rw [← pow_add, he]
    dsimp [c, D]
    push_cast
    rw [hB k, hpow]
    field_simp [hq0] <;> ring
  have hcdiv : ∀ k, k < m → (q : ℤ) ∣ c k := by
    intro k hk
    have hEk : casselsDenExp q k < E := hmono hk
    have hdelta := Nat.sub_pos_of_lt hEk
    obtain ⟨j, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdelta)
    dsimp [c]
    rw [he, pow_succ]
    refine ⟨(q : ℤ) ^ j * B k, ?_⟩
    ring
  have hcmm : c m = B m := by
    simp only [c, E, Nat.sub_self, pow_zero, one_mul]
  have hmpos : 0 < m := Nat.succ_pos (p / q)
  have hE0 : E ≠ 0 := by
    apply Nat.ne_of_gt
    exact Nat.add_pos_left hmpos _
  have hDdiv : (q : ℤ) ∣ D := dvd_pow_self (q : ℤ) hE0
  let L : ℤ := ∑ k ∈ Finset.range m, c k * a ^ (q * (m - k))
  let N : ℤ := D * a ^ (m * q - p) * y -
    ∑ k ∈ Finset.range (m + 1), c k * a ^ (q * (m - k))
  have hLdiv : (q : ℤ) ∣ L := by
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left (hcdiv k (Finset.mem_range.mp hk)) _
  have hfirst : (q : ℤ) ∣ D * a ^ (m * q - p) * y :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hDdiv _) _
  have hNform : N = D * a ^ (m * q - p) * y - (L + B m) := by
    dsimp [N, L]
    rw [Finset.sum_range_succ, hcmm]
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
  have hN0 : N ≠ 0 := by
    intro h0
    have he : D * a ^ (m * q - p) * y - L = B m := by
      rw [hNform] at h0
      linarith
    have ht := dvd_sub hfirst hLdiv
    rw [he] at ht
    exact hBunit m ht
  refine ⟨N, hN0, ?_⟩
  have hsum :
      (∑ k ∈ Finset.range (m + 1), (c k : ℚ) * (a : ℚ) ^ (q * (m - k))) =
      (D : ℚ) * ∑ k ∈ Finset.range (m + 1),
        casselsCoeff p q k * (a : ℚ) ^ (q * (m - k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hclear k (by have ht := Finset.mem_range.mp hk; omega)]
    ring
  change (N : ℚ) = (D : ℚ) * casselsError p q a y
  dsimp [N, casselsError]
  push_cast
  change (D : ℚ) * (a : ℚ) ^ (m * q - p) * (y : ℚ) -
      (∑ k ∈ Finset.range (m + 1), (c k : ℚ) * (a : ℚ) ^ (q * (m - k))) =
    (D : ℚ) * ((a : ℚ) ^ (m * q - p) * (y : ℚ) -
      ∑ k ∈ Finset.range (m + 1), casselsCoeff p q k * (a : ℚ) ^ (q * (m - k)))
  rw [hsum]
  ring


end Catalan
end


-- Catalan.Cassels.Modular
section
namespace Catalan

lemma cassels_prime_root_mod (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (u : ℤ) (hup : (q : ℤ) ∣ u ^ p - 1) :
    (q : ℤ) ∣ u - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (u : ZMod q) ^ p = 1 := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ p - 1) q).mpr hup
  have hu0 : (u : ZMod q) ≠ 0 := by
    intro h0
    simp [h0, hp.ne_zero] at hz
  have hordp : orderOf (u : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hz
  have hordq : orderOf (u : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hu0
  have hord1 : orderOf (u : ZMod q) = 1 := by
    rcases (Nat.dvd_prime hp).mp hordp with h1 | heq
    · exact h1
    · rw [heq] at hordq
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hordq
      omega
  have hu1 : (u : ZMod q) = 1 := orderOf_eq_one_iff.mp hord1
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 1) q).mp
  simp only [Int.cast_sub, Int.cast_one, hu1, sub_self]


end Catalan
end


-- Catalan.Cassels.LowerBound
section
namespace Catalan

lemma cassels_lower_bound_from_relations (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) (x y b u : ℤ)
    (hb : b ≠ 0) (hu : 0 < u)
    (hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p)
    (hsu : casselsCyclo q (-y) = (q : ℤ) * u ^ p)
    (hxu : x = (q : ℤ) * b * u) :
    (q : ℤ) ^ (p - 1) + q ≤ |x| := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp4 : 4 ≤ p := by omega
  have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hbabs : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have hbpow : (1 : ℤ) ≤ |b| ^ p := one_le_pow₀ hbabs
  have hyabs : |y + 1| = (q : ℤ) ^ (p - 1) * |b| ^ p := by
    rw [hyb, abs_mul, abs_pow, abs_pow, abs_of_pos hqpos]
  have hqpow : (q : ℤ) ^ (p - 1) ≤ |y + 1| := by
    rw [hyabs]
    nlinarith [pow_pos hqpos (p - 1)]
  have hqsq : (q : ℤ) ^ 2 ≤ |y + 1| :=
    (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) (by omega : 2 ≤ p - 1)).trans hqpow
  have hyadd : |y + 1| ≤ |y| + 1 := by simpa only [abs_one] using abs_add_le y 1
  have hY : (q : ℤ) + 2 ≤ |y| := by
    nlinarith [sq_nonneg ((q : ℤ) - 2)]
  have hnegA : -y - 1 = -(y + 1) := by ring
  have hu1 : 1 < u := by
    by_contra hle
    have hueq : u = 1 := by omega
    have hf := int_pow_sub_one_factor q (-y)
    rw [hsu, hueq, one_pow, mul_one] at hf
    have heq : (-y) ^ q = (-y - 1) * (q : ℤ) + 1 := by linarith
    have hupper : |y| ^ q ≤ (q : ℤ) * (|y| + 1) + 1 := by
      calc
        |y| ^ q = |(-y) ^ q| := by rw [abs_pow, abs_neg]
        _ = |(-y - 1) * (q : ℤ) + 1| := congrArg abs heq
        _ ≤ |(-y - 1) * (q : ℤ)| + |1| := abs_add_le _ _
        _ = (q : ℤ) * |y + 1| + 1 := by
          rw [abs_mul, hnegA, abs_neg, abs_of_pos hqpos, abs_one]
          ring
        _ ≤ (q : ℤ) * (|y| + 1) + 1 := by gcongr
    have hlower : |y| ^ 2 ≤ |y| ^ q :=
      pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ |y|) hq.two_le
    nlinarith [mul_nonneg (abs_nonneg y) (show 0 ≤ |y| - (q : ℤ) - 2 by omega)]
  have hqpowA : (q : ℤ) ^ (p - 1) ∣ -y - 1 := by
    rw [hnegA, dvd_neg, hyb]
    exact dvd_mul_right _ _
  have hd : (q : ℤ) ^ (p - 1) ∣ (q : ℤ) * (u ^ p - 1) := by
    have he : casselsCyclo q (-y) - (q : ℤ) = (q : ℤ) * (u ^ p - 1) := by
      rw [hsu]
      ring
    simpa only [he] using dvd_trans hqpowA (cassels_cyclo_sub_dvd q (-y))
  have hpstep : p - 1 = (p - 2) + 1 := by omega
  have hqpowstep : (q : ℤ) ^ (p - 1) = (q : ℤ) * (q : ℤ) ^ (p - 2) := by
    rw [hpstep, pow_succ']
  have hd' : (q : ℤ) ^ (p - 2) ∣ u ^ p - 1 := by
    rwa [hqpowstep, mul_dvd_mul_iff_left hqZ.ne_zero] at hd
  have hqup : (q : ℤ) ∣ u ^ p - 1 :=
    dvd_trans (dvd_pow_self (q : ℤ) (by omega : p - 2 ≠ 0)) hd'
  have hqu : (q : ℤ) ∣ u - 1 := cassels_prime_root_mod p q hp hq hqp u hqup
  have hnqS : ¬ (q : ℤ) ∣ casselsCyclo p u := by
    intro hqS
    have hqdiff : (q : ℤ) ∣ casselsCyclo p u - (p : ℤ) :=
      dvd_trans hqu (cassels_cyclo_sub_dvd p u)
    have hqpdvd : (q : ℤ) ∣ (p : ℤ) := by
      have he : casselsCyclo p u - (casselsCyclo p u - (p : ℤ)) = p := by ring
      simpa only [he] using dvd_sub hqS hqdiff
    have hqpdvdN : q ∣ p := by exact_mod_cast hqpdvd
    rcases (Nat.dvd_prime hp).mp hqpdvdN with he | he
    · exact hq.ne_one he
    · omega
  have hdU : (q : ℤ) ^ (p - 2) ∣ u - 1 := by
    apply hqZ.pow_dvd_of_dvd_mul_right (p - 2) hnqS
    rw [← int_pow_sub_one_factor p u]
    exact hd'
  have hlu : (q : ℤ) ^ (p - 2) + 1 ≤ u := by
    have := Int.le_of_dvd (by omega : 0 < u - 1) hdU
    omega
  have hxabs : |x| = (q : ℤ) * |b| * u := by
    rw [hxu, abs_mul, abs_mul, abs_of_pos hqpos, abs_of_pos hu]
  calc
    (q : ℤ) ^ (p - 1) + q = (q : ℤ) * ((q : ℤ) ^ (p - 2) + 1) := by
      rw [hqpowstep]
      ring
    _ ≤ (q : ℤ) * u := mul_le_mul_of_nonneg_left hlu hqpos.le
    _ = (q : ℤ) * 1 * u := by ring
    _ ≤ (q : ℤ) * |b| * u := by gcongr
    _ = |x| := hxabs.symm


end Catalan
end


-- Catalan.Cassels.Relations
section
namespace Catalan

lemma cassels_partial_q_relations (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hqx : (q : ℤ) ∣ x) :
    ∃ b u : ℤ, b ≠ 0 ∧ 0 < u ∧
      y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧
      casselsCyclo q (-y) = (q : ℤ) * u ^ p ∧
      x = (q : ℤ) * b * u := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqA : (q : ℤ) ∣ y + 1 := by
    have hqpow : (q : ℤ) ∣ x ^ p := dvd_pow hqx hp.ne_zero
    have hF := Int.prime_dvd_pow_self_sub hq y
    have he : x ^ p - (y ^ q - y) = y + 1 := by rw [h]; ring
    simpa only [he] using dvd_sub hqpow hF
  have hnegA : -y - 1 = -(y + 1) := by ring
  have hqnegA : (q : ℤ) ∣ -y - 1 := by
    rw [hnegA]
    exact dvd_neg.mpr hqA
  have hprod : (y + 1) * casselsCyclo q (-y) = x ^ p := by
    have hf := int_pow_sub_one_factor q (-y)
    rw [hqo.neg_pow, hnegA] at hf
    rw [h]
    linear_combination hf
  have hA : y + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero p hx) hprod.symm
  have hSpos : 0 < casselsCyclo q (-y) := by
    exact hqo.geom_sum_pos
  have hS : casselsCyclo q (-y) ≠ 0 := ne_of_gt hSpos
  have hv := cassels_cyclo_exact_valuation q hq hq2 (-y) hqnegA
  have hqS : (q : ℤ) ∣ casselsCyclo q (-y) := by
    simpa only [hv, pow_one] using (padicValInt_dvd (p := q) (casselsCyclo q (-y)))
  obtain ⟨D, hD⟩ := hqS
  have hnqD : ¬ (q : ℤ) ∣ D := by
    intro hdiv
    have hsq : (q : ℤ) ^ 2 ∣ casselsCyclo q (-y) := by
      rw [hD, pow_two]
      exact mul_dvd_mul_left (q : ℤ) hdiv
    have hval := (padicValInt_dvd_iff_of_ne_one hq.ne_one 2
      (casselsCyclo q (-y))).mp hsq
    simp only [hS, hv, false_or] at hval
    omega
  have hD0 : D ≠ 0 := by
    intro h0
    apply hS
    simp only [hD, h0, mul_zero]
  obtain ⟨c, hc⟩ := hqx
  have hpstep : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
  have hqpowstep : (q : ℤ) ^ p = (q : ℤ) * (q : ℤ) ^ (p - 1) := by
    nth_rw 1 [hpstep]
    rw [pow_succ']
  have hprod' : (y + 1) * D = (q : ℤ) ^ (p - 1) * c ^ p := by
    apply mul_left_cancel₀ hqZ.ne_zero
    calc
      (q : ℤ) * ((y + 1) * D) = (y + 1) * casselsCyclo q (-y) := by rw [hD]; ring
      _ = x ^ p := hprod
      _ = (q : ℤ) ^ p * c ^ p := by rw [hc, mul_pow]
      _ = (q : ℤ) * ((q : ℤ) ^ (p - 1) * c ^ p) := by
        rw [hqpowstep]
        ring
  have hqpA : (q : ℤ) ^ (p - 1) ∣ y + 1 := by
    apply hqZ.pow_dvd_of_dvd_mul_right (p - 1) hnqD
    rw [hprod']
    exact dvd_mul_right _ _
  obtain ⟨E, hE⟩ := hqpA
  have hE0 : E ≠ 0 := by
    intro h0
    apply hA
    simp only [hE, h0, mul_zero]
  have hED : E * D = c ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero (p - 1) hqZ.ne_zero)
    calc
      (q : ℤ) ^ (p - 1) * (E * D) = (y + 1) * D := by rw [hE]; ring
      _ = (q : ℤ) ^ (p - 1) * c ^ p := hprod'
  have hAS : y + 1 ∣ casselsCyclo q (-y) - (q : ℤ) := by
    simpa only [hnegA, neg_dvd] using cassels_cyclo_sub_dvd q (-y)
  have hg : Int.gcd E D = 1 := by
    let g : ℕ := Int.gcd E D
    have hgE : (g : ℤ) ∣ E := Int.gcd_dvd_left E D
    have hgD : (g : ℤ) ∣ D := Int.gcd_dvd_right E D
    have hgA : (g : ℤ) ∣ y + 1 := by
      rw [hE]
      exact dvd_mul_of_dvd_right hgE _
    have hgS : (g : ℤ) ∣ casselsCyclo q (-y) := by
      rw [hD]
      exact dvd_mul_of_dvd_right hgD _
    have hgd : (g : ℤ) ∣ casselsCyclo q (-y) - (q : ℤ) := dvd_trans hgA hAS
    have hgq : (g : ℤ) ∣ (q : ℤ) := by
      have he : casselsCyclo q (-y) - (casselsCyclo q (-y) - (q : ℤ)) = q := by ring
      simpa only [he] using dvd_sub hgS hgd
    have hgqN : g ∣ q := by exact_mod_cast hgq
    rcases (Nat.dvd_prime hq).mp hgqN with hg1 | hgq
    · exact hg1
    · exfalso
      apply hnqD
      simpa only [hgq] using hgD
  obtain ⟨b, u, hb, hu⟩ := cassels_coprime_power_factors p hpo E D c hE0 hD0 hg hED
  have hb0 : b ≠ 0 := by
    intro h0
    apply hE0
    simp only [hb, h0, zero_pow hp.ne_zero]
  have hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p := by rw [hE, hb]
  have hSu : casselsCyclo q (-y) = (q : ℤ) * u ^ p := by rw [hD, hu]
  have hu0 : 0 < u := by
    apply hpo.pow_pos_iff.mp
    have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
    rw [hSu] at hSpos
    exact (mul_pos_iff_of_pos_left hqpos).mp hSpos
  have hxu : x = (q : ℤ) * b * u := by
    apply hpo.pow_injective
    calc
      x ^ p = (y + 1) * casselsCyclo q (-y) := hprod.symm
      _ = ((q : ℤ) ^ (p - 1) * b ^ p) * ((q : ℤ) * u ^ p) := by rw [hyb, hSu]
      _ = ((q : ℤ) * b * u) ^ p := by
        rw [mul_pow, mul_pow, hqpowstep]
        ring
  exact ⟨b, u, hb0, hu0, hyb, hSu, hxu⟩


end Catalan
end


-- Catalan.Cassels.Divisibility
section
namespace Catalan

lemma cassels_lower_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hqx : (q : ℤ) ∣ x) :
    (q : ℤ) ^ (p - 1) + q ≤ |x| := by
  obtain ⟨b, u, hb, hu, hyb, hsu, hxu⟩ :=
    cassels_partial_q_relations p q hp hq hp2 hq2 x y hx hy h hqx
  exact cassels_lower_bound_from_relations p q hp hq hp2 hq2 hqp
    x y b u hb hu hyb hsu hxu

lemma cassels_scaled_error_small (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y a : ℤ) (ha : 2 ≤ |a|) (hxa : x - 1 = a ^ q)
    (h : x ^ p = y ^ q + 1)
    (hlarge : (q : ℤ) ^ (p - 1) + q ≤ |x|) :
    |(casselsScale p q : ℚ) * casselsError p q a y| < 1 := by
  have hq3N : 3 ≤ q := by have ht := hq.two_le; omega
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3N
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
  have hQpos : (0 : ℚ) < (q : ℚ) ^ (p - 1) := pow_pos hqpos _
  have hlargeQ : (q : ℚ) ^ (p - 1) + (q : ℚ) ≤ ((|x| : ℤ) : ℚ) := by
    exact_mod_cast hlarge
  have hden : (q : ℚ) ^ (p - 1) ≤ ((|x| : ℤ) : ℚ) - 3 := by linarith
  have herr := cassels_error_bound p q hp hq hp2 hq2 hqp x y a ha hxa h
  have herr' : |casselsError p q a y| ≤ 1 / (q : ℚ) ^ (p - 1) :=
    le_trans herr (one_div_le_one_div_of_le hQpos hden)
  have hE := cassels_denexp_bound p q hp hq hp2 hq2 hqp
  let E := casselsDenExp q (casselsIndex p q)
  have hscale : (casselsScale p q : ℚ) = (q : ℚ) ^ E := by
    simp only [casselsScale, Int.cast_pow, Int.cast_natCast, E]
  have hDpos : (0 : ℚ) ≤ (casselsScale p q : ℚ) := by
    rw [hscale]
    exact pow_nonneg hqpos.le _
  have hDle : (casselsScale p q : ℚ) ≤ (q : ℚ) ^ (p - 2) := by
    rw [hscale]
    have he : E + (p - 2 - E) = p - 2 := by dsimp [E]; omega
    have hone : (1 : ℚ) ≤ (q : ℚ) ^ (p - 2 - E) := by
      have hbase : (1 : ℚ) ≤ (q : ℚ) := by linarith
      induction (p - 2 - E) with
      | zero => simp only [pow_zero, le_refl]
      | succ n ih =>
          rw [pow_succ]
          have hm := mul_le_mul_of_nonneg_right ih hqpos.le
          nlinarith
    have ht := mul_le_mul_of_nonneg_left hone (pow_nonneg hqpos.le E)
    rw [mul_one, ← pow_add, he] at ht
    exact ht
  calc
    |(casselsScale p q : ℚ) * casselsError p q a y| =
        (casselsScale p q : ℚ) * |casselsError p q a y| := by
          rw [abs_mul, abs_of_nonneg hDpos]
    _ ≤ (q : ℚ) ^ (p - 2) * (1 / (q : ℚ) ^ (p - 1)) :=
      mul_le_mul hDle herr' (abs_nonneg _) (pow_nonneg hqpos.le _)
    _ = 1 / (q : ℚ) := by
      have he : p - 1 = (p - 2) + 1 := by have ht := hp.two_le; omega
      rw [he, pow_succ]
      field_simp [hq0] <;> ring
    _ ≤ (1 : ℚ) / 3 := one_div_le_one_div_of_le (by norm_num) hq3
    _ < 1 := by norm_num

lemma cassels_ordered_p_dvd_y (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (p : ℤ) ∣ y := by
  by_contra hpy
  have hqx := cassels_easy_q_dvd_x p q hp hq hp2 hq2 hqp x y hx hy h
  have hlarge := cassels_lower_bound p q hp hq hp2 hq2 hqp x y hx hy h hqx
  obtain ⟨a, ha0, hxa⟩ := cassels_bad_factor p q hp hq hq2 x y hy h hpy
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have ha1 : a ≠ 1 := by
    intro ha
    rw [ha, one_pow] at hxa
    have hx2 : x = 2 := by linarith
    have hqdiv2 : q ∣ 2 := by
      rw [hx2] at hqx
      exact_mod_cast hqx
    rcases (Nat.dvd_prime Nat.prime_two).mp hqdiv2 with hq1 | hqeq
    · exact hq.ne_one hq1
    · exact hq2 hqeq
  have ham1 : a ≠ -1 := by
    intro ha
    rw [ha, hoq.neg_pow, one_pow] at hxa
    exact hx (by linarith)
  have ha : 2 ≤ |a| := by
    by_contra hn
    have hab : |a| < 2 := by omega
    have ht := abs_lt.mp hab
    omega
  have hqnp : ¬ q ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hq1 | hqeq
    · exact hq.ne_one hq1
    · omega
  obtain ⟨N, hN0, hN⟩ := cassels_error_integral_nonzero p q hq hqnp a y
  have hsmall := cassels_scaled_error_small p q hp hq hp2 hq2 hqp
    x y a ha hxa h hlarge
  rw [← hN] at hsmall
  have hNZ : |N| < (1 : ℤ) := by exact_mod_cast hsmall
  have ht := abs_lt.mp hNZ
  exact hN0 (by omega)

theorem cassels_p_dvd_y (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (p : ℤ) ∣ y := by
  rcases lt_trichotomy q p with hqp | hqp | hpq
  · exact cassels_ordered_p_dvd_y p q hp hq hp2 hq2 hqp x y hx hy h
  · subst q
    exact (cassels_equal_exponents_false p hp hp2 x y hx hy h).elim
  · have hs := cassels_solution_symm p q (hp.odd_of_ne_two hp2)
      (hq.odd_of_ne_two hq2) x y h
    have hd := cassels_easy_q_dvd_x q p hq hp hq2 hp2 hpq
      (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs
    simpa only [dvd_neg] using hd

theorem cassels_q_dvd_x (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ∣ x := by
  have hs := cassels_solution_symm p q (hp.odd_of_ne_two hp2)
    (hq.odd_of_ne_two hq2) x y h
  have hd := cassels_p_dvd_y q p hq hp hq2 hp2
    (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs
  simpa only [dvd_neg] using hd


end Catalan
end


-- Catalan.Cassels.Factorization
section
namespace Catalan

theorem cassels_factorization (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    ∃ (a b : ℤ) (u v : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ 0 < u ∧ 0 < v ∧
      x - 1 = (p : ℤ) ^ (q - 1) * a ^ q ∧ y = p * a * u ∧
      (x ^ p - 1) = (x - 1) * (p * u ^ q) ∧
      y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧ x = q * b * v ∧
      (y ^ q + 1) = (y + 1) * (q * v ^ p) := by
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨b, v, hb, hv, hyb, hSq, hxb⟩ :=
    cassels_partial_q_relations p q hp hq hp2 hq2 x y hx hy h
      (cassels_q_dvd_x p q hp hq hp2 hq2 x y hx hy h)
  have hs := cassels_solution_symm p q hop hoq x y h
  have hpd : (p : ℤ) ∣ -y := dvd_neg.mpr
    (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)
  obtain ⟨c, u, hc, hu, hxc, hSp, hyc⟩ :=
    cassels_partial_q_relations q p hq hp hq2 hp2 (-y) (-x)
      (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs hpd
  have hxa : x - 1 = (p : ℤ) ^ (q - 1) * (-c) ^ q := by
    rw [hoq.neg_pow]
    linear_combination -hxc
  have hya : y = (p : ℤ) * (-c) * u := by
    linear_combination -hyc
  have hSp' : casselsCyclo p x = (p : ℤ) * u ^ q := by
    simpa only [neg_neg] using hSp
  have hfactorq : y ^ q + 1 = (y + 1) * casselsCyclo q (-y) := by
    have hf := int_pow_sub_one_factor q (-y)
    rw [hoq.neg_pow] at hf
    linear_combination -hf
  refine ⟨-c, b, u, v, neg_ne_zero.mpr hc, hb, hu, hv, hxa, hya, ?_, hyb, hxb, ?_⟩
  · rw [int_pow_sub_one_factor, hSp']
  · rw [hfactorq, hSq]


end Catalan
end


-- Catalan.Cassels.Hyyro
section
namespace Catalan

lemma hyyro_factor_congruence (r : ℕ) (hr : r.Prime) (s z a : ℤ)
    (hz : (r : ℤ) ∣ z) (h : z - 1 = s ^ (r - 1) * a ^ r) :
    (r : ℤ) ∣ a + 1 := by
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  have hz0 : (z : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z r).mpr hz
  have he : -(1 : ZMod r) = (s : ZMod r) ^ (r - 1) * (a : ZMod r) ^ r := by
    have hh := congrArg (fun t : ℤ => (t : ZMod r)) h
    simp only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_pow,
      hz0, zero_sub] at hh
    exact hh
  have hs0 : (s : ZMod r) ≠ 0 := by
    intro hs
    rw [hs, zero_pow (by have := hr.one_lt; omega), zero_mul] at he
    exact (one_ne_zero : (1 : ZMod r) ≠ 0) (neg_eq_zero.mp he)
  rw [ZMod.pow_card_sub_one_eq_one hs0, one_mul, ZMod.pow_card] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a + 1) r).mp
  rw [Int.cast_add, Int.cast_one, ← he]
  exact neg_add_cancel 1

lemma hyyro_two_pow_le_three (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℤ) ^ n ≤ 3 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc
      (2 : ℤ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
      _ ≤ 3 ^ (n - 1) * 3 := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (n - 1)]
      _ = 3 ^ (n + 1 - 1) := by rw [← pow_succ]; congr 1; omega

lemma hyyro_small_negative_impossible (p q : ℕ) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hop : Odd p) (hoq : Odd q) (x y b : ℤ)
    (hx : x < 0) (hy : y < 0) (hb : b < 0)
    (h : x ^ p = y ^ q + 1)
    (hx1 : 1 - x = (p : ℤ) ^ (q - 1))
    (hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p)
    (hbd : (p : ℤ) ∣ b - 1) : False := by
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hbp : (p : ℤ) - 1 ≤ -b := by
    have hd : (p : ℤ) ∣ 1 - b := by simpa only [neg_sub] using dvd_neg.mpr hbd
    have hh := Int.le_of_dvd (by omega : 0 < 1 - b) hd
    omega
  have hlow : (p : ℤ) ^ p ≤ (q : ℤ) ^ (p - 1) * (-b) ^ p := by
    calc
      (p : ℤ) ^ p ≤ (2 * ((p : ℤ) - 1)) ^ p :=
        pow_le_pow_left₀ (by omega) (by omega) _
      _ = (2 : ℤ) ^ p * ((p : ℤ) - 1) ^ p := mul_pow _ _ _
      _ ≤ (3 : ℤ) ^ (p - 1) * ((p : ℤ) - 1) ^ p := by
        exact mul_le_mul_of_nonneg_right (hyyro_two_pow_le_three p hp3)
          (pow_nonneg (by omega) _)
      _ ≤ (q : ℤ) ^ (p - 1) * (-b) ^ p := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by norm_num) hqZ _
        · exact pow_le_pow_left₀ (by omega) hbp _
        · exact pow_nonneg (by omega) _
        · positivity
  have hylarge : (p : ℤ) ^ p < -y := by
    rw [hop.neg_pow] at hlow
    have hprod : (q : ℤ) ^ (p - 1) * -(b ^ p) = -(y + 1) := by nlinarith [hyb]
    rw [hprod] at hlow
    omega
  have hpow : (-y) ^ q = (-x) ^ p + 1 := by
    rw [hoq.neg_pow, hop.neg_pow]
    omega
  have hyupper : (-y) ^ q < ((p : ℤ) ^ p) ^ q := by
    calc
      (-y) ^ q = (-x) ^ p + 1 := hpow
      _ ≤ (-x + 1) ^ p := by
        simpa only [one_pow] using pow_add_pow_le (by omega : 0 ≤ -x) (by norm_num : (0 : ℤ) ≤ 1) (by omega : p ≠ 0)
      _ = ((p : ℤ) ^ (q - 1)) ^ p := by congr 1; omega
      _ < ((p : ℤ) ^ p) ^ q := by
        rw [← pow_mul, ← pow_mul]
        apply pow_lt_pow_right₀ (by omega : (1 : ℤ) < p)
        have he : (q - 1) * p + p = p * q := by
          calc
            (q - 1) * p + p = ((q - 1) + 1) * p := by ring
            _ = p * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mul_comm]
        omega
  have hyupper' : -y < (p : ℤ) ^ p :=
    (pow_lt_pow_iff_left₀ (by omega) (by positivity) (by omega : q ≠ 0)).mp hyupper
  omega

theorem hyyro_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (p : ℤ) ^ (q - 1) * ((q : ℤ) - 1) ^ q + 1 ≤ |x| := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have hpPow : 0 < (p : ℤ) ^ (q - 1) := pow_pos (by omega) _
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hxa, hya, _, hyb, hxb, _⟩ :=
    cassels_factorization p q hp hq hp2 hq2 x y hx hy h
  have had : (q : ℤ) ∣ a + 1 := hyyro_factor_congruence q hq p x a
    (cassels_q_dvd_x p q hp hq hp2 hq2 x y hx hy h) hxa
  have hbd : (p : ℤ) ∣ b - 1 := by
    have hf : -y - 1 = (q : ℤ) ^ (p - 1) * (-b) ^ p := by
      rw [hop.neg_pow]
      linear_combination -hyb
    have hd := hyyro_factor_congruence p hp q (-y) (-b)
      (dvd_neg.mpr (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)) hf
    have he : -(-b + 1) = b - 1 := by ring
    simpa only [he] using dvd_neg.mpr hd
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have haneg : a < 0 := by
      apply hoq.pow_neg_iff.mp
      nlinarith
    have hyneg : y < 0 := by
      apply hoq.pow_neg_iff.mp
      have hxp : x ^ p < 0 := hop.pow_neg_iff.mpr hxneg
      omega
    have hbneg : b < 0 := by
      have hqv : 0 < (q : ℤ) * v := mul_pos (by omega) hv
      have he : x = ((q : ℤ) * v) * b := by nlinarith [hxb]
      nlinarith
    have hane : a ≠ -1 := by
      intro he
      have hx1 : 1 - x = (p : ℤ) ^ (q - 1) := by
        rw [he, hoq.neg_one_pow, mul_neg_one] at hxa
        omega
      exact hyyro_small_negative_impossible p q hp3 hq3 hop hoq x y b
        hxneg hyneg hbneg h hx1 hyb hbd
    have haq : (q : ℤ) + 1 ≤ -a := by
      have hd : (q : ℤ) ∣ -(a + 1) := dvd_neg.mpr had
      have hh := Int.le_of_dvd (by omega : 0 < -(a + 1)) hd
      omega
    have hgap : ((q : ℤ) - 1) ^ q + 1 ≤ (-a) ^ q := by
      have hh := pow_lt_pow_left₀ (by omega : (q : ℤ) - 1 < -a)
        (by omega : 0 ≤ (q : ℤ) - 1) hq.ne_zero
      omega
    have hpp : (2 : ℤ) ≤ (p : ℤ) ^ (q - 1) := by
      have hh := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ p)
        (by omega : 1 ≤ q - 1)
      simp only [pow_one] at hh
      omega
    have hxa' : 1 - x = (p : ℤ) ^ (q - 1) * (-a) ^ q := by
      rw [hoq.neg_pow]
      linear_combination -hxa
    rw [abs_of_neg hxneg]
    nlinarith [mul_le_mul_of_nonneg_left hgap hpPow.le]
  · have hapos : 0 < a := by
      have hpow : 0 ≤ a ^ q := by nlinarith
      have ha0 : 0 ≤ a := by
        by_contra hn
        have hh := hoq.pow_neg_iff.mpr (show a < 0 by omega)
        omega
      omega
    have haq : (q : ℤ) - 1 ≤ a := by
      have hh := Int.le_of_dvd (by omega : 0 < a + 1) had
      omega
    have hpow := pow_le_pow_left₀ (by omega : 0 ≤ (q : ℤ) - 1) haq q
    rw [abs_of_pos hxpos]
    nlinarith [mul_le_mul_of_nonneg_left hpow hpPow.le]

end Catalan
end


-- Catalan.CaseTwo.HyyroThreshold
section
namespace Catalan

lemma hyyro_implies_h8_one
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    max (mihThreshold p 1) (4 / Real.pi * (q : ℝ) / (p - 1) + 1) ≤ (|x| : ℝ) := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hqR : (6 : ℝ) ≤ q := by exact_mod_cast (show 6 ≤ q by omega)
  have hgap : p + 1 ≤ q - 1 := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
    omega
  have hH : (p : ℝ) ^ (q - 1) * ((q : ℝ) - 1) ^ q + 1 ≤ (|x| : ℝ) := by
    exact_mod_cast hyyro_bound p q hp hq hp2 hq2 x y hx hy h
  have hP : (p : ℝ) ^ 2 * 2 ^ (p - 1) ≤ (p : ℝ) ^ (q - 1) := by
    calc
      (p : ℝ) ^ 2 * 2 ^ (p - 1) ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _)
          (sq_nonneg _)
      _ = (p : ℝ) ^ (p + 1) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ (p : ℝ) ^ (q - 1) := pow_le_pow_right₀ (by linarith) hgap
  have hQ : (q : ℝ) ≤ ((q : ℝ) - 1) ^ q := by
    calc
      (q : ℝ) ≤ ((q : ℝ) - 1) ^ 2 := by nlinarith
      _ ≤ ((q : ℝ) - 1) ^ q := pow_le_pow_right₀ (by linarith) hq.two_le
  have hQ1 : 1 ≤ ((q : ℝ) - 1) ^ q := by linarith
  have hP1 : 1 ≤ (p : ℝ) ^ (q - 1) := one_le_pow₀ (by linarith)
  have hden : 0 < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have h36 : (36 : ℝ) ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 := by
    have h25 : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have h16 : (16 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h400 := mul_le_mul h25 h16 (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (p : ℝ))
    norm_num at h400
    linarith
  have hthreshold : mihThreshold p 1 ≤ (|x| : ℝ) := by
    simp only [mihThreshold, div_one, Real.rpow_one]
    calc
      36 * 2 ^ (p - 1) / ((p : ℝ) - 1) ^ 2 ≤ (p : ℝ) ^ 2 * 2 ^ (p - 1) := by
        apply (div_le_iff₀ hden).mpr
        calc
          36 * 2 ^ (p - 1) ≤ ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) * 2 ^ (p - 1) :=
            mul_le_mul_of_nonneg_right h36 (by positivity)
          _ = ((p : ℝ) ^ 2 * 2 ^ (p - 1)) * ((p : ℝ) - 1) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ (q - 1) := hP
      _ ≤ (p : ℝ) ^ (q - 1) * ((q : ℝ) - 1) ^ q :=
        le_mul_of_one_le_right (by positivity) hQ1
      _ ≤ (|x| : ℝ) := by linarith
  have hqX : (q : ℝ) + 1 ≤ (|x| : ℝ) := by
    have hm : ((q : ℝ) - 1) ^ q ≤ (p : ℝ) ^ (q - 1) * ((q : ℝ) - 1) ^ q :=
      le_mul_of_one_le_left (by positivity) hP1
    linarith
  have hfactor : 4 / Real.pi / ((p : ℝ) - 1) ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (p : ℝ) - 1 by linarith)).mpr
    simp only [one_mul]
    apply (div_le_iff₀ Real.pi_pos).mpr
    exact (show (4 : ℝ) ≤ (p : ℝ) - 1 by linarith).trans
      (le_mul_of_one_le_right (by linarith) (by linarith [Real.pi_gt_three]))
  apply max_le hthreshold
  calc
    4 / Real.pi * (q : ℝ) / (p - 1) + 1 =
        (4 / Real.pi / ((p : ℝ) - 1)) * q + 1 := by ring
    _ ≤ (q : ℝ) + 1 := by
      have hm := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg q)
      linarith
    _ ≤ (|x| : ℝ) := hqX

end Catalan
end


-- Catalan.Counting.Defs
section
open scoped BigOperators
noncomputable section
namespace Catalan

def S (n r : ℕ) : ℕ := Set.ncard {c : Fin n → ℤ | ∑ i, |c i| ≤ r}

namespace LatticeCount

def countPolynomial (n r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * r.choose k

lemma finite_lattice_ball (n r : ℕ) :
    Set.Finite {c : Fin n → ℤ | ∑ i, |c i| ≤ r} := by
  classical
  let B := {m : ℤ // m ∈ Set.Icc (-(r : ℤ)) (r : ℤ)}
  let : Fintype B := (Set.finite_Icc (-(r : ℤ)) (r : ℤ)).fintype
  let C := {c : Fin n → ℤ // ∑ i, |c i| ≤ r}
  have hb (c : C) (i : Fin n) : |c.val i| ≤ (r : ℤ) := by
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (c.val j))
      (Finset.mem_univ i)).trans c.property
  let f : C → (Fin n → B) := fun c i => ⟨c.val i, abs_le.mp (hb c i)⟩
  have hf : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  change Finite C
  exact Finite.of_injective f hf

lemma S_zero_dim (r : ℕ) : S 0 r = 1 := by
  have he : {c : Fin 0 → ℤ | ∑ i, |c i| ≤ r} = {fun _ => (0 : ℤ)} := by
    ext c
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Nat.cast_nonneg r⟩
  simp only [S, he, Set.ncard_singleton]

end LatticeCount
end Catalan
end
end


-- Catalan.Counting.Bounds
section
namespace Catalan.LatticeCount

open scoped BigOperators

private lemma choose_three_cast (n : ℕ) (hn : 2 ≤ n) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  have hnat : (n - 2) * ((n - 1) * n) = 6 * n.choose 3 := by
    simpa [Nat.descFactorial_succ, Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose n 3
  have h := congrArg (fun k : ℕ => (k : ℚ)) hnat
  simp only [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_ofNat, Nat.cast_one] at h
  nlinarith only [h]

private lemma count_two_terms (n r : ℕ) (hn : 3 ≤ n) (hr : 3 ≤ r) :
    (n : ℚ) * ((n : ℚ) - 1) * r * ((r : ℚ) - 1) +
      (2 / 9 : ℚ) * ((n : ℚ) * ((n : ℚ) - 1) * r * ((r : ℚ) - 1)) *
        ((n : ℚ) - 2) * ((r : ℚ) - 2) ≤ (countPolynomial n r : ℚ) := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  have hs : 4 * n.choose 2 * r.choose 2 + 8 * n.choose 3 * r.choose 3 ≤ countPolynomial n r := by
    have h := Finset.sum_le_sum_of_subset (f := fun k => 2 ^ k * n.choose k * r.choose k) hsub
    simpa [countPolynomial] using h
  have hq : (4 : ℚ) * (n.choose 2 : ℚ) * (r.choose 2 : ℚ) +
      8 * (n.choose 3 : ℚ) * (r.choose 3 : ℚ) ≤ (countPolynomial n r : ℚ) := by
    exact_mod_cast hs
  rw [Nat.cast_choose_two, Nat.cast_choose_two, choose_three_cast n (by omega),
    choose_three_cast r (by omega)] at hq
  convert hq using 1
  ring

lemma countPolynomial_gt (n r : ℕ) (hn : 11 ≤ n) (hr : 3 ≤ r) :
    4 * n ^ 2 * (r + 1) < countPolynomial n r
 := by
  have hnQ : (11 : ℚ) ≤ n := by exact_mod_cast hn
  have hrQ : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have hn0 : (0 : ℚ) < n := by linarith
  have hr0 : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have hn1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
  have hr1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
  have hn2 : (0 : ℚ) ≤ (n : ℚ) - 2 := by linarith
  have hr2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by linarith
  let T : ℚ := (n : ℚ) * ((n : ℚ) - 1) * r * ((r : ℚ) - 1)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT : (15 / 11 : ℚ) * n ^ 2 * ((r : ℚ) + 1) ≤ T := by
    calc
      (15 / 11 : ℚ) * n ^ 2 * ((r : ℚ) + 1) =
          (n : ℚ) * ((10 / 11 : ℚ) * n) * ((3 / 4 : ℚ) * ((r : ℚ) + 1)) * 2 := by ring
      _ ≤ T := by
        dsimp only [T]
        gcongr <;> linarith
  have hT3 : 2 * T ≤ (2 / 9 : ℚ) * T * ((n : ℚ) - 2) * ((r : ℚ) - 2) := by
    calc
      2 * T = (2 / 9 : ℚ) * T * 9 * 1 := by ring
      _ ≤ _ := by gcongr <;> first | positivity | linarith
  have hpos : (0 : ℚ) < (n : ℚ) ^ 2 * ((r : ℚ) + 1) := by positivity
  have hlow := count_two_terms n r (by omega) hr
  change T + (2 / 9 : ℚ) * T * ((n : ℚ) - 2) * ((r : ℚ) - 2) ≤ _ at hlow
  have hfinal : (4 : ℚ) * n ^ 2 * ((r : ℚ) + 1) < (countPolynomial n r : ℚ) := by
    nlinarith only [hT, hT3, hpos, hlow]
  exact_mod_cast hfinal

lemma countPolynomial_gt' (n r : ℕ) (hn : 5 ≤ n) (hr : 4 ≤ r) :
    4 * n ^ 2 * (r + 1) < countPolynomial n r
 := by
  have hnQ : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have hrQ : (4 : ℚ) ≤ r := by exact_mod_cast hr
  have hn0 : (0 : ℚ) < n := by linarith
  have hr0 : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have hn1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
  have hr1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
  have hn2 : (0 : ℚ) ≤ (n : ℚ) - 2 := by linarith
  have hr2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by linarith
  let T : ℚ := (n : ℚ) * ((n : ℚ) - 1) * r * ((r : ℚ) - 1)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT : (48 / 25 : ℚ) * n ^ 2 * ((r : ℚ) + 1) ≤ T := by
    calc
      (48 / 25 : ℚ) * n ^ 2 * ((r : ℚ) + 1) =
          (n : ℚ) * ((4 / 5 : ℚ) * n) * ((4 / 5 : ℚ) * ((r : ℚ) + 1)) * 3 := by ring
      _ ≤ T := by
        dsimp only [T]
        gcongr <;> linarith
  have hT3 : (4 / 3 : ℚ) * T ≤ (2 / 9 : ℚ) * T * ((n : ℚ) - 2) * ((r : ℚ) - 2) := by
    calc
      (4 / 3 : ℚ) * T = (2 / 9 : ℚ) * T * 3 * 2 := by ring
      _ ≤ _ := by gcongr <;> first | positivity | linarith
  have hpos : (0 : ℚ) < (n : ℚ) ^ 2 * ((r : ℚ) + 1) := by positivity
  have hlow := count_two_terms n r (by omega) (by omega)
  change T + (2 / 9 : ℚ) * T * ((n : ℚ) - 2) * ((r : ℚ) - 2) ≤ _ at hlow
  have hfinal : (4 : ℚ) * n ^ 2 * ((r : ℚ) + 1) < (countPolynomial n r : ℚ) := by
    nlinarith only [hT, hT3, hpos, hlow]
  exact_mod_cast hfinal

end Catalan.LatticeCount
end


-- Catalan.Counting.PolynomialRecurrence
section
open scoped BigOperators
namespace Catalan.LatticeCount

lemma countPolynomial_zero_dim (r : ℕ) : countPolynomial 0 r = 1 := by
  simp [countPolynomial]

lemma countPolynomial_succ_dim (n r : ℕ) :
    countPolynomial (n + 1) r =
      countPolynomial n r + 2 * ∑ t ∈ Finset.range r, countPolynomial n t := by
  classical
  have hockey : ∀ (s k : ℕ),
      ∑ t ∈ Finset.range s, t.choose k = s.choose (k + 1) := by
    intro s k
    induction s with
    | zero => simp
    | succ s ih =>
        rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ']
        ac_rfl
  simp only [countPolynomial]
  rw [show n + 1 + 1 = (n + 1) + 1 by rfl, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  have hpascal : ∀ k : ℕ,
      2 ^ (k + 1) * (n + 1).choose (k + 1) * r.choose (k + 1) =
        2 * (2 ^ k * n.choose k * r.choose (k + 1)) +
          2 ^ (k + 1) * n.choose (k + 1) * r.choose (k + 1) := by
    intro k
    rw [Nat.choose_succ_succ']
    ring
  have hshift :
      (∑ k ∈ Finset.range (n + 1),
        2 ^ (k + 1) * (n + 1).choose (k + 1) * r.choose (k + 1)) =
        2 * (∑ k ∈ Finset.range (n + 1),
          2 ^ k * n.choose k * r.choose (k + 1)) +
          ∑ k ∈ Finset.range (n + 1),
            2 ^ (k + 1) * n.choose (k + 1) * r.choose (k + 1) := by
    calc
      _ = ∑ k ∈ Finset.range (n + 1),
          (2 * (2 ^ k * n.choose k * r.choose (k + 1)) +
            2 ^ (k + 1) * n.choose (k + 1) * r.choose (k + 1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hpascal k
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hbase :
      (∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * r.choose k) =
        (∑ k ∈ Finset.range (n + 1),
          2 ^ (k + 1) * n.choose (k + 1) * r.choose (k + 1)) + 1 := by
    calc
      _ = (∑ k ∈ Finset.range n,
          2 ^ (k + 1) * n.choose (k + 1) * r.choose (k + 1)) + 1 := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, mul_one]
      _ = _ := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, zero_mul, add_zero]
  have hswap :
      (∑ t ∈ Finset.range r, ∑ k ∈ Finset.range (n + 1),
        2 ^ k * n.choose k * t.choose k) =
        ∑ k ∈ Finset.range (n + 1),
          2 ^ k * n.choose k * (∑ t ∈ Finset.range r, t.choose k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
  calc
    (∑ k ∈ Finset.range (n + 1),
        2 ^ (k + 1) * (n + 1).choose (k + 1) * r.choose (k + 1)) + 1 =
        (∑ k ∈ Finset.range (n + 1),
          2 ^ (k + 1) * n.choose (k + 1) * r.choose (k + 1)) +
          1 + 2 * (∑ k ∈ Finset.range (n + 1),
            2 ^ k * n.choose k * r.choose (k + 1)) := by
      rw [hshift]
      ring
    _ = (∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * r.choose k) +
          2 * (∑ t ∈ Finset.range r, ∑ k ∈ Finset.range (n + 1),
            2 ^ k * n.choose k * t.choose k) := by
      rw [hbase]
      rw [hswap]
      simp_rw [hockey]

end Catalan.LatticeCount
end


-- Catalan.Counting.Recurrence
section
open scoped BigOperators
namespace Catalan.LatticeCount

private abbrev Ball (n r : ℕ) := {c : Fin n → ℤ // ∑ i, |c i| ≤ (r : ℤ)}

private noncomputable instance ballFintype (n r : ℕ) : Fintype (Ball n r) :=
  (finite_lattice_ball n r).fintype

lemma S_succ_dim (n r : ℕ) :
    S (n + 1) r = S n r + 2 * ∑ t ∈ Finset.range r, S n t := by
  classical
  have hpos (t : Fin r) : (0 : ℤ) < (r : ℤ) - (t.val : ℤ) := by
    have ht : (t.val : ℤ) < (r : ℤ) := by exact_mod_cast t.isLt
    omega
  let T := Ball n r ⊕ (Bool × (Σ t : Fin r, Ball n t.val))
  let f : T → Ball (n + 1) r := fun c => match c with
    | .inl b => ⟨Fin.cons 0 b.val, by
        simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, abs_zero, zero_add]
          using b.property⟩
    | .inr (sign, ⟨t, b⟩) =>
        ⟨Fin.cons (if sign then (r : ℤ) - (t.val : ℤ) else -((r : ℤ) - (t.val : ℤ))) b.val, by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have ht := b.property
          have hp := hpos t
          cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_neg,
            abs_of_nonneg hp.le] <;> omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    rcases a with a | ⟨sa, ta, a⟩ <;> rcases b with b | ⟨sb, tb, b⟩
    · congr 1
      apply Subtype.ext
      funext i
      have hh := congrArg (fun c : Ball (n + 1) r => c.val i.succ) hab
      simpa only [f, Fin.cons_succ] using hh
    · have hh := congrArg (fun c : Ball (n + 1) r => c.val 0) hab
      have hp := hpos tb
      cases sb <;> simp only [f, Fin.cons_zero, Bool.false_eq_true, ite_false, ite_true] at hh <;> omega
    · have hh := congrArg (fun c : Ball (n + 1) r => c.val 0) hab
      have hp := hpos ta
      cases sa <;> simp only [f, Fin.cons_zero, Bool.false_eq_true, ite_false, ite_true] at hh <;> omega
    · have hh := congrArg (fun c : Ball (n + 1) r => c.val 0) hab
      change (if sa then (r : ℤ) - (ta.val : ℤ) else -((r : ℤ) - (ta.val : ℤ))) =
        (if sb then (r : ℤ) - (tb.val : ℤ) else -((r : ℤ) - (tb.val : ℤ))) at hh
      have hpa := hpos ta
      have hpb := hpos tb
      have hs : sa = sb := by
        cases sa <;> cases sb <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢ <;> omega
      subst sb
      have htval : ta.val = tb.val := by
        cases sa <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh <;> omega
      have ht : ta = tb := Fin.ext htval
      subst tb
      have htail : a = b := by
        apply Subtype.ext
        funext i
        have hh := congrArg (fun c : Ball (n + 1) r => c.val i.succ) hab
        simpa only [f, Fin.cons_succ] using hh
      subst b
      rfl
  have hsurj : Function.Surjective f := by
    intro c
    have hc : |c.val 0| + ∑ i : Fin n, |c.val i.succ| ≤ (r : ℤ) := by
      simpa only [Fin.sum_univ_succ] using c.property
    have htail0 : (0 : ℤ) ≤ ∑ i : Fin n, |c.val i.succ| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    by_cases hc0 : c.val 0 = 0
    · have htail : ∑ i : Fin n, |Fin.tail c.val i| ≤ (r : ℤ) := by
        simpa only [Fin.tail, hc0, abs_zero, zero_add] using hc
      refine ⟨Sum.inl ⟨Fin.tail c.val, htail⟩, ?_⟩
      apply Subtype.ext
      change Fin.cons 0 (Fin.tail c.val) = c.val
      rw [← hc0]
      exact Fin.cons_self_tail _
    · have hm : (c.val 0).natAbs ≤ r := by
        have he : ((c.val 0).natAbs : ℤ) ≤ (r : ℤ) := by
          rw [Int.natCast_natAbs]
          omega
        exact_mod_cast he
      have hmpos : 0 < (c.val 0).natAbs := Int.natAbs_pos.mpr hc0
      let t : Fin r := ⟨r - (c.val 0).natAbs, by omega⟩
      have ht : (r : ℤ) - (t.val : ℤ) = |c.val 0| := by
        dsimp only [t]
        rw [Nat.cast_sub hm, Int.natCast_natAbs]
        ring
      have htail : ∑ i : Fin n, |Fin.tail c.val i| ≤ (t.val : ℤ) := by
        change (∑ i : Fin n, |c.val i.succ|) ≤ (t.val : ℤ)
        omega
      by_cases hcp : 0 < c.val 0
      · refine ⟨Sum.inr (true, ⟨t, ⟨Fin.tail c.val, htail⟩⟩), ?_⟩
        apply Subtype.ext
        change Fin.cons ((r : ℤ) - (t.val : ℤ)) (Fin.tail c.val) = c.val
        rw [ht, abs_of_pos hcp]
        exact Fin.cons_self_tail _
      · have hcn : c.val 0 < 0 := by omega
        refine ⟨Sum.inr (false, ⟨t, ⟨Fin.tail c.val, htail⟩⟩), ?_⟩
        apply Subtype.ext
        change Fin.cons (-((r : ℤ) - (t.val : ℤ))) (Fin.tail c.val) = c.val
        rw [ht, abs_of_neg hcn, neg_neg]
        exact Fin.cons_self_tail _
  have hcard (n r : ℕ) : Fintype.card (Ball n r) = S n r :=
    @Set.fintypeCard_eq_ncard (Fin n → ℤ)
      {c | ∑ i, |c i| ≤ (r : ℤ)} (ballFintype n r)
  calc
    S (n + 1) r = Fintype.card (Ball (n + 1) r) := (hcard _ _).symm
    _ = Fintype.card T := (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
    _ = S n r + 2 * ∑ t ∈ Finset.range r, S n t := by
      simp only [T, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_sigma, hcard]
      rw [Fin.sum_univ_eq_sum_range]

end Catalan.LatticeCount
end


-- Catalan.Counting.Formula
section
open scoped BigOperators
namespace Catalan

theorem S_formula (n r : ℕ) : S n r = ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * r.choose k := by
  change S n r = LatticeCount.countPolynomial n r
  induction n generalizing r with
  | zero => rw [LatticeCount.S_zero_dim, LatticeCount.countPolynomial_zero_dim]
  | succ n ih =>
      rw [LatticeCount.S_succ_dim, LatticeCount.countPolynomial_succ_dim]
      simp_rw [ih]

end Catalan
end


-- Catalan.Counting.SmallDimensions
section
open scoped BigOperators
namespace Catalan.LatticeCount

private lemma cast_choose_three (r : ℕ) :
    (r.choose 3 : ℚ) = (r : ℚ) * (r - 1) * (r - 2) / 6 := by
  rcases r with _ | _ | r
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · have h := congrArg (fun k : ℕ => (k : ℚ))
      (Nat.descFactorial_eq_factorial_mul_choose (r + 2) 3)
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
      Nat.cast_add] at h ⊢
    nlinarith only [h]

lemma countPolynomial_two (r : ℕ) :
    countPolynomial 2 r = 2 * r ^ 2 + 2 * r + 1 := by
  have he : (countPolynomial 2 r : ℚ) = 2 * (r : ℚ) ^ 2 + 2 * r + 1 := by
    norm_num [countPolynomial, Finset.sum_range_succ, Nat.cast_choose_two]
    ring
  exact_mod_cast he

lemma countPolynomial_three (r : ℕ) :
    3 * countPolynomial 3 r = 4 * r ^ 3 + 6 * r ^ 2 + 8 * r + 3 := by
  have he : (3 : ℚ) * (countPolynomial 3 r : ℚ) =
      4 * (r : ℚ) ^ 3 + 6 * r ^ 2 + 8 * r + 3 := by
    norm_num [countPolynomial, Finset.sum_range_succ, Nat.cast_choose_two, cast_choose_three]
    ring
  exact_mod_cast he

lemma countPolynomial_gt_two (r : ℕ) (hr : 9 ≤ r) :
    4 * 2 ^ 2 * (r + 1) < countPolynomial 2 r := by
  rw [countPolynomial_two]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  nlinarith [sq_nonneg (t : ℤ)]

lemma countPolynomial_gt_three (r : ℕ) (hr : 5 ≤ r) :
    4 * 3 ^ 2 * (r + 1) < countPolynomial 3 r := by
  have he := countPolynomial_three r
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  nlinarith only [he, Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 2), Nat.zero_le t]

end Catalan.LatticeCount
end


-- Catalan.Counting
section
namespace Catalan

theorem S_gt (n r : ℕ) (hn : 11 ≤ n) (hr : 3 ≤ r) : 4 * n ^ 2 * (r + 1) < S n r := by
  rw [S_formula]
  exact LatticeCount.countPolynomial_gt n r hn hr

theorem S_gt' (n r : ℕ) (hn : 5 ≤ n) (hr : 4 ≤ r) : 4 * n ^ 2 * (r + 1) < S n r := by
  rw [S_formula]
  exact LatticeCount.countPolynomial_gt' n r hn hr

theorem S_gt_three (r : ℕ) (hr : 5 ≤ r) : 4 * 3 ^ 2 * (r + 1) < S 3 r := by
  rw [S_formula]
  exact LatticeCount.countPolynomial_gt_three r hr

theorem S_gt_two (r : ℕ) (hr : 9 ≤ r) : 4 * 2 ^ 2 * (r + 1) < S 2 r := by
  rw [S_formula]
  exact LatticeCount.countPolynomial_gt_two r hr

end Catalan
end


-- Catalan.CaseTwo.LatticeWeak
section
namespace Catalan

lemma q_lt_four_sq_of_lattice_upper
    (p q : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hcount : S ((p - 1) / 2) (q / (p - 1) ^ 2) ≤ q) :
    q < 4 * (p - 1) ^ 2 := by
  by_contra hq
  have hqge : 4 * (p - 1) ^ 2 ≤ q := by omega
  have hDpos : 0 < (p - 1) ^ 2 := pow_pos (by omega : 0 < p - 1) 2
  have hr : 4 ≤ q / (p - 1) ^ 2 := (Nat.le_div_iff_mul_le hDpos).mpr hqge
  have hn : 5 ≤ (p - 1) / 2 := by omega
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p ≠ 2)
  have hpEq : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hD : (p - 1) ^ 2 = 4 * ((p - 1) / 2) ^ 2 := by
    conv_lhs => rw [hpEq]
    ring
  have hs := S_gt' ((p - 1) / 2) (q / (p - 1) ^ 2) hn hr
  rw [← hD] at hs
  have hqdiv : q < (p - 1) ^ 2 * (q / (p - 1) ^ 2 + 1) := by
    have hmod := Nat.mod_lt q hDpos
    have he := Nat.mod_add_div q ((p - 1) ^ 2)
    nlinarith only [hmod, he]
  omega

lemma q_lt_180_of_lattice_upper (q : ℕ) (hcount : S 3 (q / 36) ≤ q) : q < 180 := by
  by_contra hq
  have hr : 5 ≤ q / 36 := by omega
  have hs := S_gt_three (q / 36) hr
  norm_num at hs
  have hqdiv : q < 36 * (q / 36 + 1) := by omega
  omega

lemma q_lt_144_of_lattice_upper (q : ℕ) (hcount : S 2 (q / 16) ≤ q) : q < 144 := by
  by_contra hq
  have hr : 9 ≤ q / 16 := by omega
  have hs := S_gt_two (q / 16) hr
  norm_num at hs
  have hqdiv : q < 16 * (q / 16 + 1) := by omega
  omega

end Catalan
end


-- Catalan.CaseTwo.RadiusArithmetic
section
namespace Catalan

lemma quotient_radius_le (p q : ℕ) (hp : 1 < p) :
    ((p : ℝ) - 1) * (q / (p - 1) ^ 2 : ℕ) ≤ (q : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have hn := Nat.div_mul_le_self q ((p - 1) ^ 2)
  have hr : (q / (p - 1) ^ 2 : ℕ) * (((p - 1 : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) := by
    exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hr
  apply (le_div_iff₀ hd).mpr
  nlinarith only [hr]

end Catalan
end


-- Catalan.Cyclotomic.GroupRingMul
section
open scoped BigOperators
noncomputable section
namespace Catalan
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]
local instance : Fintype (G p K) := Fintype.ofFinite _

lemma weight_single (τ : G p K) (m : ℤ) :
    weight p K (MonoidAlgebra.single τ m) = m := by
  exact Finsupp.sum_single_index rfl

lemma size_single (τ : G p K) (m : ℤ) :
    size p K (MonoidAlgebra.single τ m) = |m| := by
  exact Finsupp.sum_single_index abs_zero

lemma weight_mul (A B : R p K) :
    weight p K (A * B) = weight p K A * weight p K B := by
  refine MonoidAlgebra.induction_linear A ?_ ?_ ?_
  · rw [zero_mul, weight_zero, zero_mul]
  · intro A A' hA hA'
    rw [add_mul, weight_add, hA, hA', weight_add, add_mul]
  · intro τ m
    refine MonoidAlgebra.induction_linear B ?_ ?_ ?_
    · rw [mul_zero, weight_zero, mul_zero]
    · intro B B' hB hB'
      rw [mul_add, weight_add, hB, hB', weight_add, mul_add]
    · intro υ n
      rw [MonoidAlgebra.single_mul_single, weight_single, weight_single, weight_single]

lemma size_mul_le (A B : R p K) :
    size p K (A * B) ≤ size p K A * size p K B := by
  classical
  have hcoeff (g : G p K) : (A * B).coeff g =
      ∑ h : G p K, A.coeff h * B.coeff (h⁻¹ * g) := by
    rw [MonoidAlgebra.coeff_mul_apply_left]
    exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)
  have hperm (h : G p K) :
      (∑ g : G p K, |B.coeff (h⁻¹ * g)|) = ∑ g : G p K, |B.coeff g| :=
    Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g => |B.coeff g|)
  rw [size_eq_sum, size_eq_sum, size_eq_sum]
  simp_rw [hcoeff]
  calc
    (∑ g : G p K, |∑ h : G p K, A.coeff h * B.coeff (h⁻¹ * g)|) ≤
        ∑ g : G p K, ∑ h : G p K, |A.coeff h| * |B.coeff (h⁻¹ * g)| := by
      apply Finset.sum_le_sum
      intro g _
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun h : G p K => A.coeff h * B.coeff (h⁻¹ * g)) Finset.univ
    _ = ∑ h : G p K, |A.coeff h| * (∑ g : G p K, |B.coeff (h⁻¹ * g)|) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (∑ h : G p K, |A.coeff h|) * ∑ g : G p K, |B.coeff g| := by
      simp_rw [hperm]
      rw [Finset.sum_mul]

end Catalan
end
end


-- Catalan.Cyclotomic.GroupRingSums
section
open scoped BigOperators
noncomputable section
namespace Catalan
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]
local instance instNextSizeFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma size_zsmul (z : ℤ) (T : R p K) :
    size p K (z • T) = |z| * size p K T := by
  rw [size_eq_sum, size_eq_sum]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul]
  rw [Finset.mul_sum]

lemma weight_zsmul (z : ℤ) (T : R p K) :
    weight p K (z • T) = z * weight p K T := by
  rw [weight_eq_sum, weight_eq_sum]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

lemma size_sum_le {ι : Type*} (s : Finset ι) (f : ι → R p K) :
    size p K (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size p K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, size_zero, le_refl]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (size_add_le p K (f i) _).trans (add_le_add le_rfl ih)

lemma weight_sum {ι : Type*} (s : Finset ι) (f : ι → R p K) :
    weight p K (∑ i ∈ s, f i) = ∑ i ∈ s, weight p K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, weight_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, weight_add, ih]

end Catalan
end
end


-- Catalan.Stickelberger.CharacterArgument
section
namespace Catalan

lemma arg_one_sub_exp_two_pi (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.arg (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) =
      Real.pi * t - Real.pi / 2 := by
  have hangle0 : 0 < Real.pi * t := mul_pos Real.pi_pos ht.1
  have hangleπ : Real.pi * t < Real.pi := by nlinarith [Real.pi_pos, ht.2]
  have hr : 0 < 2 * Real.sin (Real.pi * t) :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hangle0 hangleπ)
  have hstrip : Real.pi * t - Real.pi / 2 ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * (Real.pi * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hfactor : 1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ) *
        ((Real.cos (Real.pi * t - Real.pi / 2) : ℂ) +
          (Real.sin (Real.pi * t - Real.pi / 2) : ℂ) * Complex.I) := by
    rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, add_zero, sub_zero,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    · simp only [Complex.sub_im, Complex.one_im, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, mul_one, add_zero, zero_add, zero_sub,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_two_mul]
      ring
  rw [hfactor]
  simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using
    Complex.arg_mul_cos_add_sin_mul_I hr hstrip

lemma log_one_sub_exp_two_pi_difference (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    -Complex.log (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) +
      Complex.log (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 - t : ℝ) : ℂ))) =
      (2 * Complex.I) * ((Real.pi : ℂ) * ((1 / 2 : ℂ) - (t : ℂ))) := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((1 - t : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I + -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
    push_cast
    ring
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 - t : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
    rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, ← Complex.exp_conj]
    apply congrArg Complex.exp
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  have hconj : 1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 - t : ℝ) : ℂ)) =
      starRingEnd ℂ (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
    rw [map_sub, map_one, hexp]
  have hnorm : ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 - t : ℝ) : ℂ))‖ =
      ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ := by
    rw [hconj, Complex.norm_conj]
  have harg := arg_one_sub_exp_two_pi t ht
  have harg' := arg_one_sub_exp_two_pi (1 - t) ht'
  apply Complex.ext
  · simp only [Complex.add_re, Complex.neg_re, Complex.log_re, hnorm]
    norm_num
  · simp only [Complex.add_im, Complex.neg_im, Complex.log_im, harg, harg']
    norm_num
    ring

end Catalan
end


-- Catalan.Stickelberger.CharacterCircle
section
namespace Catalan

lemma exp_two_pi_norm (t : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
  norm_num [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma exp_two_pi_ne_one (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ≠ 1 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hn
  norm_num [Complex.mul_re, Complex.mul_im] at hi
  have htn : t = (n : ℝ) := by
    apply mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
    nlinarith only [hi]
  rw [htn] at ht
  have hn0 : (0 : ℤ) < n := by exact_mod_cast ht.1
  have hn1 : n < (1 : ℤ) := by exact_mod_cast ht.2
  omega

lemma exp_two_pi_pow (t : ℝ) (n : ℕ) :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) ^ n =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (n : ℂ)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

end Catalan
end


-- Catalan.Stickelberger.CharacterBoundary
section
open scoped BigOperators Topology
open Filter

namespace Catalan

lemma hurwitzZeta_zero_eq_sinZeta_one_div_pi
    (a : UnitAddCircle) (ha : a ≠ 0) :
    HurwitzZeta.hurwitzZeta a 0 = HurwitzZeta.sinZeta a 1 / (Real.pi : ℂ) := by
  have hone : ∀ n : ℕ, (1 : ℂ) ≠ -n := by
    intro n h
    have hr := congrArg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hfe := HurwitzZeta.hurwitzZetaOdd_one_sub a hone
  simp only [sub_self, Complex.Gamma_one, mul_one, Complex.sin_pi_div_two] at hfe
  rw [HurwitzZeta.hurwitzZeta, HurwitzZeta.hurwitzZetaEven_apply_zero, if_neg ha, zero_add,
    hfe, Complex.cpow_neg_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

lemma hurwitzZeta_zero_eq_sine_value_of_mem_Ioo
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (t : UnitAddCircle) 0 =
      HurwitzZeta.sinZeta (t : UnitAddCircle) 1 / (Real.pi : ℂ) := by
  apply hurwitzZeta_zero_eq_sinZeta_one_div_pi
  intro h
  have hz := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) ⟨ht.1.le, ht.2⟩).mp h
  exact ht.1.ne' hz

lemma cauchySeq_unit_circle_log_partial_sums
    (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℂ) + 1)) := by
  have hanti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ hij
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound (N : ℕ) : ‖∑ n ∈ Finset.range N, z ^ (n + 1)‖ ≤ 2 / ‖z - 1‖ := by
    have he : (∑ n ∈ Finset.range N, z ^ (n + 1)) = z * ∑ n ∈ Finset.range N, z ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => pow_succ' z n)
    rw [he, norm_mul, hz, one_mul, geom_sum_eq hz1, norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using norm_sub_le (z ^ N) 1
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded ht hbound
  convert hc using 1
  funext N
  apply Finset.sum_congr rfl
  intro n _
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

lemma tendsto_unit_circle_log_partial_sums
    (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, z ^ n / (n : ℂ))
      atTop (𝓝 (-Complex.log (1 - z))) := by
  have hc : CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, z ^ n / (n : ℂ)) := by
    rw [← cauchySeq_shift 1]
    simpa only [Finset.sum_range_succ', pow_zero, Nat.cast_zero, div_zero, add_zero,
      Nat.cast_add, Nat.cast_one] using cauchySeq_unit_circle_log_partial_sums z hz hz1
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  have hab := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  rw [Filter.tendsto_map'_iff] at hab
  have hre : z.re < 1 := by
    have hle : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
    by_contra h
    have he : z.re = 1 := by linarith
    have hsq := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, he] at hsq
    have hi : z.im = 0 := by nlinarith
    exact hz1 (Complex.ext he hi)
  have hslit : 1 - z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hre
  have hcont : Continuous (fun r : ℝ => 1 - (r : ℂ) * z) := by fun_prop
  have harg : Tendsto (fun r : ℝ => 1 - (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 (1 - z)) := by
    simpa only [Complex.ofReal_one, one_mul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlog := (harg.clog hslit).neg
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hevent : (fun r : ℝ => ∑' n : ℕ, (z ^ n / (n : ℂ)) * (r : ℂ) ^ n) =ᶠ[𝓝[<] 1]
      (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) := by
    filter_upwards [hpositive, self_mem_nhdsWithin] with r hr hr1
    have hn : ‖(r : ℂ) * z‖ < 1 := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hz, mul_one, Set.mem_Iio] using hr1
    calc
      (∑' n : ℕ, (z ^ n / (n : ℂ)) * (r : ℂ) ^ n) =
          ∑' n : ℕ, ((r : ℂ) * z) ^ n / (n : ℂ) := by
        apply tsum_congr
        intro n
        rw [mul_pow]
        ring
      _ = -Complex.log (1 - (r : ℂ) * z) := (Complex.hasSum_taylorSeries_neg_log hn).tsum_eq
  have heq : l = -Complex.log (1 - z) :=
    tendsto_nhds_unique hab (hlog.congr' hevent.symm)
  rwa [heq] at hl

end Catalan
end


-- Catalan.Stickelberger.CharacterContinuity
section
open Filter
open scoped BigOperators Topology
namespace Catalan

lemma tendsto_expZeta_one_partial_sums_of_tail_bound
    (htail : ∀ (z : ℂ), ‖z‖ = 1 → z ≠ 1 → ∀ (s : ℝ), 1 ≤ s →
      ∀ (M N : ℕ), 1 ≤ M → M ≤ N →
        ‖∑ n ∈ Finset.Ico M N, z ^ n / (n : ℂ) ^ (s : ℂ)‖ ≤
          4 / ((M : ℝ) * ‖1 - z‖))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (n : ℂ)) / (n : ℂ))
      atTop (𝓝 (HurwitzZeta.expZeta (t : UnitAddCircle) 1))
 := by
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
  have hphase : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [hphase]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz1 : z ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    have hi := congrArg Complex.im hm
    norm_num [Complex.mul_im, Complex.mul_re] at hi
    have hmt : (m : ℝ) = t := by nlinarith [Real.pi_pos]
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by rw [hmt]; exact ht.1)
    have hm1 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by rw [hmt]; exact ht.2)
    omega
  have htne : (t : UnitAddCircle) ≠ 0 := by
    intro he
    exact ht.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := (1 : ℝ)) ⟨ht.1.le, ht.2⟩).mp he)
  have hpow (n : ℕ) : z ^ n =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (n : ℂ)) := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  let F (M : ℕ) (s : ℝ) : ℂ :=
    ∑ n ∈ Finset.range M, z ^ n / (n : ℂ) ^ (s : ℂ)
  let E (s : ℝ) : ℂ := HurwitzZeta.expZeta (t : UnitAddCircle) (s : ℂ)
  have hsum (s : ℝ) (hs : 1 < s) :
      HasSum (fun n : ℕ => z ^ n / (n : ℂ) ^ (s : ℂ)) (E s) := by
    have hh := HurwitzZeta.hasSum_expZeta_of_one_lt_re t (s := (s : ℂ))
      (by simpa only [Complex.ofReal_re] using hs)
    simpa only [← hpow] using hh
  have hbound (s : ℝ) (hs : 1 < s) (M : ℕ) (hM : 1 ≤ M) :
      ‖E s - F M s‖ ≤ 4 / ((M : ℝ) * ‖1 - z‖) := by
    have hlim : Tendsto (fun N : ℕ => ‖F N s - F M s‖) atTop (𝓝 ‖E s - F M s‖) :=
      ((hsum s hs).tendsto_sum_nat.sub_const (F M s)).norm
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop M] with N hMN
    dsimp only [F]
    rw [← Finset.sum_Ico_eq_sub _ hMN]
    exact htail z hz hz1 s hs.le M N hM hMN
  let s (j : ℕ) : ℝ := 1 + 1 / ((j : ℝ) + 1)
  have hs (j : ℕ) : 1 < s j := by
    dsimp only [s]
    exact lt_add_of_pos_right 1 (by positivity)
  have hs0 (j : ℕ) : (s j : ℂ) ≠ 0 := by
    exact_mod_cast (show s j ≠ 0 by have := hs j; linarith)
  have hsT : Tendsto s atTop (𝓝 (1 : ℝ)) := by
    have hh := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
    simpa only [add_zero] using hh
  have hsC : Tendsto (fun j : ℕ => (s j : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Complex.ofReal_one, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hsT
  have hET : Tendsto (fun j : ℕ => E (s j)) atTop
      (𝓝 (HurwitzZeta.expZeta (t : UnitAddCircle) 1)) :=
    (HurwitzZeta.differentiable_expZeta_of_ne_zero htne 1).continuousAt.tendsto.comp hsC
  have hFT (M : ℕ) : Tendsto (fun j : ℕ => F M (s j)) atTop
      (𝓝 (∑ n ∈ Finset.range M, z ^ n / (n : ℂ))) := by
    apply tendsto_finsetSum
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      have he : (fun j : ℕ => z ^ 0 / (0 : ℂ) ^ (s j : ℂ)) = fun _ => (0 : ℂ) := by
        funext j
        rw [Complex.zero_cpow (hs0 j), div_zero]
      simp only [Nat.cast_zero]
      rw [he]
      simpa only [div_zero] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpT : Tendsto (fun j : ℕ => (n : ℂ) ^ (s j : ℂ)) atTop (𝓝 (n : ℂ)) := by
        simpa only [Complex.cpow_one, Function.comp_def] using
          (continuousAt_const_cpow (a := (n : ℂ)) (b := 1) hnC).tendsto.comp hsC
      exact tendsto_const_nhds.div hpT hnC
  have hbound1 (M : ℕ) (hM : 1 ≤ M) :
      ‖HurwitzZeta.expZeta (t : UnitAddCircle) 1 -
        ∑ n ∈ Finset.range M, z ^ n / (n : ℂ)‖ ≤ 4 / ((M : ℝ) * ‖1 - z‖) := by
    exact le_of_tendsto' ((hET.sub (hFT M)).norm) (fun j => hbound (s j) (hs j) M hM)
  have hCT : Tendsto (fun M : ℕ => 4 / ((M : ℝ) * ‖1 - z‖)) atTop (𝓝 (0 : ℝ)) := by
    have hh := (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 (0 : ℝ))).const_mul (4 / ‖1 - z‖)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hh
  have hlimit : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, z ^ n / (n : ℂ)) atTop
      (𝓝 (HurwitzZeta.expZeta (t : UnitAddCircle) 1)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hCT).2 ε hε)
    refine ⟨max M 1, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (hbound1 N ((le_max_right M 1).trans hN)).trans_lt
      (hM N ((le_max_left M 1).trans hN))
  simpa only [hpow] using hlimit

end Catalan
end


-- Catalan.Stickelberger.CharacterLZero
section
namespace Catalan

lemma LFunction_zero_ne_zero_of_prime_odd
    (p : ℕ) [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (hodd : χ.Odd) :
    DirichletCharacter.LFunction χ 0 ≠ 0
 := by
  have hinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hprim : DirichletCharacter.IsPrimitive χ⁻¹ := by
    change DirichletCharacter.conductor χ⁻¹ = p
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp
        (DirichletCharacter.conductor_dvd_level χ⁻¹) with h | h
    · exact (hinv (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)).elim
    · exact h
  have hc1 : DirichletCharacter.completedLFunction χ⁻¹ 1 ≠ 0 := by
    intro hzero
    apply DirichletCharacter.LFunction_apply_one_ne_zero hinv
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 1
      (Or.inl one_ne_zero), hzero, zero_div]
  have hc0 : DirichletCharacter.completedLFunction χ 0 ≠ 0 := by
    intro hzero
    have hfe := hprim.completedLFunction_one_sub (0 : ℂ)
    simp only [sub_zero, inv_inv, hzero, mul_zero] at hfe
    exact hc1 hfe
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0
    (Or.inr (Fact.out : p.Prime).ne_one), hodd.gammaFactor_def,
    zero_add, Complex.Gammaℝ_one, div_one]
  exact hc0

end Catalan
end


-- Catalan.Stickelberger.CharacterZeroBridge
section
open scoped BigOperators
namespace Catalan

lemma LFunction_zero_eq_neg_weighted_sum_of_hurwitz_zero
    (hzero : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      HurwitzZeta.hurwitzZeta (t : UnitAddCircle) 0 = (1 / 2 : ℂ) - (t : ℂ))
    (p : ℕ) [hp : Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ 0 =
      -(∑ a : ZMod p, (a.val : ℂ) * χ a) / (p : ℂ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  calc
    DirichletCharacter.LFunction χ 0 =
        ∑ a : ZMod p, χ a * ((1 / 2 : ℂ) - (a.val : ℂ) / (p : ℂ)) := by
      simp only [DirichletCharacter.LFunction, ZMod.LFunction, neg_zero,
        Complex.cpow_zero, one_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = 0
      · simp only [ha, χ.map_zero' hp.out.ne_one, zero_mul]
      · have haR : (0 : ℝ) < a.val := by exact_mod_cast ZMod.val_pos.mpr ha
        have haLt : (a.val : ℝ) < p := by exact_mod_cast ZMod.val_lt a
        have ht : (a.val : ℝ) / p ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos haR hpR, (div_lt_one hpR).mpr haLt⟩
        rw [ZMod.toAddCircle_apply, hzero _ ht]
        simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    _ = (∑ a : ZMod p, χ a) / 2 -
        (∑ a : ZMod p, (a.val : ℂ) * χ a) / (p : ℂ) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = -(∑ a : ZMod p, (a.val : ℂ) * χ a) / (p : ℂ) := by
      rw [χ.sum_eq_zero_of_ne_one hχ]
      ring

lemma odd_character_weighted_sum_ne_zero_of_hurwitz_zero
    (hzero : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      HurwitzZeta.hurwitzZeta (t : UnitAddCircle) 0 = (1 / 2 : ℂ) - (t : ℂ))
    (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (hodd : χ.Odd) :
    (∑ a : ZMod p, (a.val : ℂ) * χ a) ≠ 0 := by
  intro hs
  have hL := LFunction_zero_eq_neg_weighted_sum_of_hurwitz_zero hzero p χ hχ
  rw [hs, neg_zero, zero_div] at hL
  exact LFunction_zero_ne_zero_of_prime_odd p χ hχ hodd hL

end Catalan
end


-- Catalan.Stickelberger.DirichletTail
section
open scoped BigOperators
namespace Catalan

lemma unit_circle_dirichlet_tail_bound
    (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (s : ℝ) (hs : 1 ≤ s)
    (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ‖∑ n ∈ Finset.Ico M N, z ^ n / (n : ℂ) ^ (s : ℂ)‖ ≤
      4 / ((M : ℝ) * ‖1 - z‖) := by
  classical
  by_cases hMNeq : M = N
  · subst N
    simp
    positivity
  have hMNlt : M < N := lt_of_le_of_ne hMN hMNeq
  have hden : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-s)
  let g : ℕ → ℂ := fun n => z ^ n
  have hterm (n : ℕ) (hn : 1 ≤ n) :
      z ^ n / (n : ℂ) ^ (s : ℂ) = (↑(f n) : ℂ) • g n := by
    have hnR : 0 ≤ (n : ℝ) := by positivity
    change z ^ n / (((n : ℝ) : ℂ) ^ (s : ℂ)) =
      (↑((n : ℝ) ^ (-s)) : ℂ) • z ^ n
    rw [← Complex.ofReal_cpow hnR, div_eq_mul_inv, ← Complex.ofReal_inv,
      ← Real.rpow_neg hnR]
    simp only [smul_eq_mul]
    ring
  have hsum_term :
      (∑ n ∈ Finset.Ico M N, z ^ n / (n : ℂ) ^ (s : ℂ)) =
        ∑ n ∈ Finset.Ico M N, f n • g n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact hterm n (hM.trans (Finset.mem_Ico.mp hn).1)
  have hprefix (j : ℕ) :
      ‖∑ n ∈ Finset.range j, g n‖ ≤ 2 / ‖1 - z‖ := by
    have hgeom : (1 - z) * (∑ n ∈ Finset.range j, g n) = 1 - z ^ j := by
      calc
        (1 - z) * (∑ n ∈ Finset.range j, g n) =
            -((∑ n ∈ Finset.range j, g n) * (z - 1)) := by ring
        _ = -(z ^ j - 1) := by rw [geom_sum_mul]
        _ = 1 - z ^ j := by ring
    have hnum : ‖1 - z ^ j‖ ≤ 2 := by
      calc
        ‖1 - z ^ j‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ j‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, hz]; norm_num
    have hprod : ‖1 - z‖ * ‖∑ n ∈ Finset.range j, g n‖ = ‖1 - z ^ j‖ := by
      rw [← norm_mul, hgeom]
    apply (le_div_iff₀ hden).2
    nlinarith [hprod, hnum]
  have hf_le (n : ℕ) (hn : 1 ≤ n) : f (n + 1) ≤ f n := by
    dsimp [f]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · exact_mod_cast (Nat.le_succ n)
    · linarith
  have hvar :
      (∑ i ∈ Finset.Ico M (N - 1), (f i - f (i + 1))) = f M - f (N - 1) := by
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    rw [Finset.sum_range_sub' f, Finset.sum_range_sub' f]
    ring
  have hvar_abs :
      (∑ i ∈ Finset.Ico M (N - 1), |f (i + 1) - f i|) = f M - f (N - 1) := by
    rw [← hvar]
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (hf_le i
        (hM.trans (Finset.mem_Ico.mp hi).1))
  have hf_nonneg (n : ℕ) : 0 ≤ f n := by
    dsimp [f]
    exact Real.rpow_nonneg (by positivity) _
  have hvar_norm :
      (∑ i ∈ Finset.Ico M (N - 1),
        ‖(f (i + 1) - f i) • (∑ n ∈ Finset.range (i + 1), g n)‖) ≤
        (2 / ‖1 - z‖) * (f M - f (N - 1)) := by
    calc
      _ = ∑ i ∈ Finset.Ico M (N - 1),
          |f (i + 1) - f i| * ‖∑ n ∈ Finset.range (i + 1), g n‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ Finset.Ico M (N - 1),
          |f (i + 1) - f i| * (2 / ‖1 - z‖) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hprefix (i + 1)) (abs_nonneg _)
      _ = (2 / ‖1 - z‖) *
          (∑ i ∈ Finset.Ico M (N - 1), |f (i + 1) - f i|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (2 / ‖1 - z‖) * (f M - f (N - 1)) := by rw [hvar_abs]
  have hboundN : ‖f (N - 1) • (∑ n ∈ Finset.range N, g n)‖ ≤
      (2 / ‖1 - z‖) * f (N - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
    calc
      f (N - 1) * ‖∑ n ∈ Finset.range N, g n‖ ≤
          f (N - 1) * (2 / ‖1 - z‖) :=
        mul_le_mul_of_nonneg_left (hprefix N) (hf_nonneg _)
      _ = (2 / ‖1 - z‖) * f (N - 1) := by ring
  have hboundM : ‖f M • (∑ n ∈ Finset.range M, g n)‖ ≤
      (2 / ‖1 - z‖) * f M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
    calc
      f M * ‖∑ n ∈ Finset.range M, g n‖ ≤
          f M * (2 / ‖1 - z‖) :=
        mul_le_mul_of_nonneg_left (hprefix M) (hf_nonneg _)
      _ = (2 / ‖1 - z‖) * f M := by ring
  have hnorm :
      ‖∑ n ∈ Finset.Ico M N, f n • g n‖ ≤
        (2 / ‖1 - z‖) * f (N - 1) +
          (2 / ‖1 - z‖) * f M +
          (2 / ‖1 - z‖) * (f M - f (N - 1)) := by
    rw [Finset.sum_Ico_by_parts f g hMNlt]
    calc
      ‖f (N - 1) • (∑ n ∈ Finset.range N, g n) -
          f M • (∑ n ∈ Finset.range M, g n) -
          ∑ i ∈ Finset.Ico M (N - 1),
            (f (i + 1) - f i) • (∑ n ∈ Finset.range (i + 1), g n)‖ ≤
        ‖f (N - 1) • (∑ n ∈ Finset.range N, g n) -
          f M • (∑ n ∈ Finset.range M, g n)‖ +
          ‖∑ i ∈ Finset.Ico M (N - 1),
            (f (i + 1) - f i) • (∑ n ∈ Finset.range (i + 1), g n)‖ :=
        norm_sub_le _ _
      _ ≤ (‖f (N - 1) • (∑ n ∈ Finset.range N, g n)‖ +
          ‖f M • (∑ n ∈ Finset.range M, g n)‖) +
          ‖∑ i ∈ Finset.Ico M (N - 1),
            (f (i + 1) - f i) • (∑ n ∈ Finset.range (i + 1), g n)‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ (2 / ‖1 - z‖) * f (N - 1) +
          (2 / ‖1 - z‖) * f M +
          (2 / ‖1 - z‖) * (f M - f (N - 1)) := by
        exact add_le_add (add_le_add hboundN hboundM)
          ((norm_sum_le _ _).trans hvar_norm)
  have hfM : f M ≤ 1 / (M : ℝ) := by
    dsimp [f]
    have hbase : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hexp : -s ≤ (-1 : ℝ) := by linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase hexp
    simpa only [Real.rpow_neg (by positivity : 0 ≤ (M : ℝ)), Real.rpow_one, one_div] using hpow
  rw [hsum_term]
  calc
    ‖∑ n ∈ Finset.Ico M N, f n • g n‖ ≤
        (2 / ‖1 - z‖) * f (N - 1) +
          (2 / ‖1 - z‖) * f M +
          (2 / ‖1 - z‖) * (f M - f (N - 1)) := hnorm
    _ = 2 * (2 / ‖1 - z‖) * f M := by ring
    _ ≤ 2 * (2 / ‖1 - z‖) * (1 / (M : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hfM (by positivity)
    _ = 4 / ((M : ℝ) * ‖1 - z‖) := by field_simp; ring

end Catalan
end


-- Catalan.Stickelberger.CharacterSpecialValue
section
open Filter
open scoped BigOperators Topology
namespace Catalan

lemma tendsto_expZeta_one_partial_sums
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (n : ℂ)) / (n : ℂ))
      atTop (𝓝 (HurwitzZeta.expZeta (t : UnitAddCircle) 1)) :=
  tendsto_expZeta_one_partial_sums_of_tail_bound unit_circle_dirichlet_tail_bound t ht

lemma expZeta_one_eq_neg_log
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.expZeta (t : UnitAddCircle) 1 =
      -Complex.log (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
  have hlog := tendsto_unit_circle_log_partial_sums
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)))
    (exp_two_pi_norm t) (exp_two_pi_ne_one t ht)
  simp_rw [exp_two_pi_pow] at hlog
  exact tendsto_nhds_unique (tendsto_expZeta_one_partial_sums t ht) hlog

lemma sinZeta_one_eq_of_mem_Ioo
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.sinZeta (t : UnitAddCircle) 1 =
      (Real.pi : ℂ) * ((1 / 2 : ℂ) - (t : ℂ)) := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hneg : ((1 - t : ℝ) : UnitAddCircle) = -(t : UnitAddCircle) := by
    rw [AddCircle.coe_sub, show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period (1 : ℝ)]
    exact zero_sub _
  rw [HurwitzZeta.sinZeta_eq, ← hneg, expZeta_one_eq_neg_log t ht,
    expZeta_one_eq_neg_log (1 - t) ht', sub_neg_eq_add,
    log_one_sub_exp_two_pi_difference t ht]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact mul_div_cancel_left₀ _ h2i

lemma hurwitzZeta_apply_zero_of_mem_Ioo
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (t : UnitAddCircle) 0 =
      (1 / 2 : ℂ) - (t : ℂ) := by
  rw [hurwitzZeta_zero_eq_sine_value_of_mem_Ioo t ht, sinZeta_one_eq_of_mem_Ioo t ht]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

lemma LFunction_zero_eq_neg_weighted_sum
    (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ 0 =
      -(∑ a : ZMod p, (a.val : ℂ) * χ a) / (p : ℂ) :=
  LFunction_zero_eq_neg_weighted_sum_of_hurwitz_zero hurwitzZeta_apply_zero_of_mem_Ioo p χ hχ

lemma odd_character_weighted_sum_ne_zero
    (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (hodd : χ.Odd) :
    (∑ a : ZMod p, (a.val : ℂ) * χ a) ≠ 0 :=
  odd_character_weighted_sum_ne_zero_of_hurwitz_zero hurwitzZeta_apply_zero_of_mem_Ioo p χ hχ hodd

end Catalan
end


-- Catalan.Stickelberger.MinusFloor
section
namespace Catalan.MinusGenerators

lemma floor_step_zero_or_one (p a k : ℕ) (ha : a < p) :
    ((a * (k + 1) / p : ℕ) : ℤ) - ((a * k / p : ℕ) : ℤ) = 0 ∨
    ((a * (k + 1) / p : ℕ) : ℤ) - ((a * k / p : ℕ) : ℤ) = 1 := by
  have hp : 0 < p := by omega
  rw [show a * (k + 1) = a * k + a by ring, Nat.add_div hp]
  rw [Nat.div_eq_of_lt ha]
  by_cases hrem : p ≤ a * k % p + a % p
  · simp [hrem]
  · simp [hrem]

lemma complementary_floor_sum (p a t : ℕ) (hp : p.Prime)
    (ha0 : 0 < a) (hap : a < p) (ht0 : 0 < t) (htp : t < p) :
    a * t / p + (p - a) * t / p = t - 1 := by
  have hpa : a + (p - a) = p := Nat.add_sub_of_le hap.le
  have hsum : a * t + (p - a) * t = p * t := by
    rw [← Nat.add_mul, hpa]
  have hnot : ¬p ∣ a * t := by
    intro hdiv
    rcases (hp.dvd_mul.mp hdiv) with ha_div | ht_div
    · exact (Nat.not_dvd_of_pos_of_lt ha0 hap) ha_div
    · exact (Nat.not_dvd_of_pos_of_lt ht0 htp) ht_div
  have hrem : p ≤ (a * t) % p + ((p - a) * t) % p := by
    apply Nat.le_mod_add_mod_of_dvd_add_of_not_dvd
    · rw [hsum]
      exact ⟨t, by omega⟩
    · exact hnot
  have hdiv := Nat.add_div_eq_of_le_mod_add_mod hrem hp.pos
  rw [hsum, Nat.mul_div_right t hp.pos] at hdiv
  omega

end Catalan.MinusGenerators
end


-- Catalan.Wieferich.Coefficient
section
noncomputable section
open scoped BigOperators
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma testTheta_coefficient (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    (testTheta p K).coeff ((σ p K a)⁻¹) =
      if 2 * (a : ZMod p).val < p then -1 else 1
 := by
  classical
  have hinj (b c : (ZMod p)ˣ) : (σ p K b)⁻¹ = (σ p K c)⁻¹ ↔ b = c := by
    rw [inv_inj]
    exact (σ_bijective p K).injective.eq_iff
  have hcoeff (b : (ZMod p)ˣ) :
      (ΘS p K 2).coeff ((σ p K b)⁻¹) = (((b : ZMod p).val * 2 / p : ℕ) : ℤ) := by
    simp [ΘS, Finsupp.single_apply, hinj]
  have hindex : (ι p K)⁻¹ * (σ p K a)⁻¹ = (σ p K (-a))⁻¹ := by
    rw [ι, ← mul_inv_rev, ← σ_mul, mul_neg_one]
  rw [testTheta, minusPart, sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_single_one_mul, one_mul,
    MonoidAlgebra.coeff_single_mul_apply, one_mul, hindex, hcoeff, hcoeff]
  have hapos : 0 < (a : ZMod p).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have halt : (a : ZMod p).val < p := ZMod.val_lt _
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp2
  have hmid : 2 * (a : ZMod p).val ≠ p := by omega
  have hneg : ((-a : (ZMod p)ˣ) : ZMod p).val = p - (a : ZMod p).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  split_ifs with h
  · have h0 : (a : ZMod p).val * 2 / p = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : (p - (a : ZMod p).val) * 2 / p = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [h0, h1, Nat.cast_zero, Nat.cast_one, zero_sub]
  · have h1 : (a : ZMod p).val * 2 / p = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have h0 : (p - (a : ZMod p).val) * 2 / p = 0 := Nat.div_eq_of_lt (by omega)
    simp only [h0, h1, Nat.cast_zero, Nat.cast_one, sub_zero]

end Catalan.A1e
end
end


-- Catalan.Stickelberger.MinusDefs
section
noncomputable section
open scoped BigOperators IsMulCommutative
open NumberField
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

noncomputable def θminus (k : ℕ) : R p K :=
  (ΘS p K (k + 1) - ΘS p K k) * (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1)

lemma ΘS_coeff (k : ℕ) (a : (ZMod p)ˣ) :
    (ΘS p K k).coeff ((σ p K a)⁻¹) = (((a : ZMod p).val * k / p : ℕ) : ℤ) := by
  classical
  have hinj (b c : (ZMod p)ˣ) : (σ p K b)⁻¹ = (σ p K c)⁻¹ ↔ b = c := by
    rw [inv_inj]
    exact (σ_bijective p K).injective.eq_iff
  simp [ΘS, Finsupp.single_apply, hinj]

lemma θminus_coeff (k : ℕ) (a : (ZMod p)ˣ) :
    (θminus p K k).coeff ((σ p K a)⁻¹) =
      ((((a : ZMod p).val * (k + 1) / p : ℕ) : ℤ) -
        (((a : ZMod p).val * k / p : ℕ) : ℤ)) -
      (((((-a : (ZMod p)ˣ) : ZMod p).val * (k + 1) / p : ℕ) : ℤ) -
        ((((-a : (ZMod p)ˣ) : ZMod p).val * k / p : ℕ) : ℤ)) := by
  have hi : (σ p K a)⁻¹ * (ι p K)⁻¹ = (σ p K (-a))⁻¹ := by
    rw [ι, ← mul_inv_rev, ← σ_mul, neg_one_mul]
  simp only [θminus, mul_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_mul_single_apply, inv_one, mul_one, hi, ΘS_coeff]

lemma θminus_eq_minusPart (k : ℕ) :
    θminus p K k = A1e.minusPart p K (ΘS p K (k + 1) - ΘS p K k) := by
  have instGalComm : IsMulCommutative (G p K) :=
    IsCyclotomicExtension.isMulCommutative {p} ℚ K
  exact mul_comm _ _

theorem θminus_weight (k : ℕ) : weight p K (θminus p K k) = 0 := by
  simp only [θminus, weight_mul, weight_sub, weight_single, sub_self, mul_zero]

end Catalan
end
end


-- Catalan.IdealAction
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

section IdealAction
variable (K : Type*) [Field K] [NumberField K]

abbrev FracIdeal := FractionalIdeal (𝓞 K)⁰ K

abbrev FracIdealUnit := (FracIdeal K)ˣ

noncomputable def integerAut (τ : K ≃ₐ[ℚ] K) : 𝓞 K ≃+* 𝓞 K :=
  NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv

lemma integerAut_preserves_nonZeroDivisors (τ : K ≃ₐ[ℚ] K) :
    (𝓞 K)⁰ ≤ Submonoid.comap (integerAut K τ).toRingHom (𝓞 K)⁰ := by
  exact nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
    (integerAut K τ).toRingHom (integerAut K τ).injective

noncomputable def fractionalAut (τ : K ≃ₐ[ℚ] K) :
    FracIdeal K →+* FracIdeal K :=
  FractionalIdeal.extendedHom'
    (A := 𝓞 K) (B := 𝓞 K) (K := K)
    (M := (𝓞 K)⁰) (N := (𝓞 K)⁰)
    (f := (integerAut K τ).toRingHom) K
    (integerAut_preserves_nonZeroDivisors K τ)

noncomputable def idealAct (τ : K ≃ₐ[ℚ] K) :
    FracIdealUnit K →* FracIdealUnit K :=
  Units.map (fractionalAut K τ).toMonoidHom

noncomputable def elementAct (τ : K ≃ₐ[ℚ] K) : Kˣ →* Kˣ :=
  Units.map τ.toRingEquiv.toRingHom.toMonoidHom

noncomputable abbrev principalIdeal : Kˣ →* FracIdealUnit K :=
  toPrincipalIdeal (𝓞 K) K

noncomputable def idealUnit (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    FracIdealUnit K :=
  FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr
    (by simpa only [Ideal.zero_eq_bot] using hI)⟩

lemma coe_idealUnit (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (idealUnit K I hI : FracIdeal K) = (I : FracIdeal K) := by
  rfl

lemma localization_map_integerAut (τ : K ≃ₐ[ℚ] K) :
    IsLocalization.map (S := K) K (integerAut K τ).toRingHom
      (integerAut_preserves_nonZeroDivisors K τ) = τ.toRingEquiv.toRingHom := by
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  rw [IsLocalization.map_eq]
  rfl

lemma ideal_pointwise_smul_eq_map (τ : K ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) :
    τ • I = Ideal.map (integerAut K τ).toRingHom I := by
  rw [Ideal.pointwise_smul_def]
  congr 1

lemma idealAct_idealUnit (τ : K ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (idealAct K τ (idealUnit K I hI) : FracIdeal K) =
      ((Ideal.map (integerAut K τ).toRingHom I : Ideal (𝓞 K)) : FracIdeal K) := by
  change fractionalAut K τ (I : FracIdeal K) = _
  exact FractionalIdeal.extended_coeIdeal_eq_map K
    (integerAut_preserves_nonZeroDivisors K τ) I

lemma idealAct_principalIdeal (τ : K ≃ₐ[ℚ] K) (γ : Kˣ) :
    idealAct K τ (principalIdeal K γ) =
      principalIdeal K (elementAct K τ γ) := by
  apply Units.ext
  change fractionalAut K τ (↑(toPrincipalIdeal (𝓞 K) K γ)) =
    ↑(toPrincipalIdeal (𝓞 K) K (elementAct K τ γ))
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal]
  change (FractionalIdeal.spanSingleton (𝓞 K)⁰ (γ : K)).extended K
    (integerAut_preserves_nonZeroDivisors K τ) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (τ (γ : K))
  rw [FractionalIdeal.extended_spanSingleton, localization_map_integerAut]
  rfl

end IdealAction

section ExponentAction
variable (p : ℕ)
variable (K : Type*) [Field K] [NumberField K]

noncomputable def ipow (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (Θ : R p K) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Finsupp.prod Θ.coeff (fun τ m => (idealAct K τ J) ^ m)

lemma ipow_zero (J : FracIdealUnit K) : ipow p K J 0 = 1 := by
  exact Finsupp.prod_zero_index

lemma ipow_add (J : FracIdealUnit K) (Θ Ψ : R p K) :
    ipow p K J (Θ + Ψ) = ipow p K J Θ * ipow p K J Ψ := by
  exact Finsupp.prod_add_index'
    (fun τ => zpow_zero (idealAct K τ J))
    (fun τ m n => zpow_add (idealAct K τ J) m n)

lemma ipow_single (J : FracIdealUnit K) (τ : G p K) (m : ℤ) :
    ipow p K J (MonoidAlgebra.single τ m) = (idealAct K τ J) ^ m := by
  exact Finsupp.prod_single_index (zpow_zero (idealAct K τ J))

lemma ipow_one (Θ : R p K) : ipow p K 1 Θ = 1 := by
  simp only [ipow, map_one, one_zpow, Finsupp.prod_fun_one]

lemma ipow_mul (I J : FracIdealUnit K) (Θ : R p K) :
    ipow p K (I * J) Θ = ipow p K I Θ * ipow p K J Θ := by
  simp only [ipow, Finsupp.prod, map_mul, mul_zpow, Finset.prod_mul_distrib]

noncomputable def ipowHom (Θ : R p K) : FracIdealUnit K →* FracIdealUnit K where
  toFun J := ipow p K J Θ
  map_one' := ipow_one p K Θ
  map_mul' I J := ipow_mul p K I J Θ

noncomputable def ipowAddHom (J : FracIdealUnit K) : R p K →+ Additive (FracIdealUnit K) where
  toFun Θ := Additive.ofMul (ipow p K J Θ)
  map_zero' := congrArg Additive.ofMul (ipow_zero p K J)
  map_add' Θ Ψ := congrArg Additive.ofMul (ipow_add p K J Θ Ψ)

lemma ipow_inv (J : FracIdealUnit K) (Θ : R p K) :
    ipow p K J⁻¹ Θ = (ipow p K J Θ)⁻¹ := by
  exact map_inv (ipowHom p K Θ) J

lemma ipow_zpow (J : FracIdealUnit K) (Θ : R p K) (n : ℤ) :
    ipow p K (J ^ n) Θ = (ipow p K J Θ) ^ n := by
  exact map_zpow (ipowHom p K Θ) J n

lemma ipow_zsmul (J : FracIdealUnit K) (Θ : R p K) (n : ℤ) :
    ipow p K J (n • Θ) = (ipow p K J Θ) ^ n := by
  exact congrArg Additive.toMul (map_zsmul (ipowAddHom p K J) n Θ)

lemma ipow_sum {ι : Type*} (s : Finset ι)
    (J : FracIdealUnit K) (E : ι → R p K) :
    ipow p K J (∑ i ∈ s, E i) = ∏ i ∈ s, ipow p K J (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, ipow_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ipow_add, ih]

lemma ipow_principalIdeal (γ : Kˣ) (Θ : R p K) :
    ipow p K (principalIdeal K γ) Θ =
      principalIdeal K (Θ.coeff.prod (fun τ m => (elementAct K τ γ) ^ m)) := by
  unfold ipow
  rw [map_finsuppProd]
  apply Finsupp.prod_congr
  intro τ hτ
  rw [idealAct_principalIdeal, map_zpow]

noncomputable def principalExponentSubmodule (J : FracIdealUnit K) :
    Submodule ℤ (R p K) := by
  refine
    { carrier := {Θ | ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, smul_mem' := ?smulClosure }
  case zeroClosure => exact ⟨1, by rw [ipow_zero, map_one]⟩
  case addClosure =>
    rintro Θ Ψ ⟨γ, hγ⟩ ⟨δ, hδ⟩
    exact ⟨γ * δ, by rw [ipow_add, hγ, hδ, map_mul]⟩
  case smulClosure =>
    rintro n Θ ⟨γ, hγ⟩
    exact ⟨γ ^ n, by rw [ipow_zsmul, hγ, map_zpow]⟩

lemma coe_ipow_nat_sum {ι : Type*} [Fintype ι]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (τ : ι → G p K) (n : ι → ℕ) :
    (ipow p K (idealUnit K I hI)
      (∑ i, MonoidAlgebra.single (τ i) (n i : ℤ)) : FracIdeal K) =
      ((∏ i, (Ideal.map (integerAut K (τ i)).toRingHom I) ^ n i :
        Ideal (𝓞 K)) : FracIdeal K) := by
  classical
  rw [ipow_sum]
  simp only [ipow_single, zpow_natCast]
  change (Units.coeHom (FracIdeal K))
    (∏ i, idealAct K (τ i) (idealUnit K I hI) ^ n i) =
      (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K)
        (∏ i, (Ideal.map (integerAut K (τ i)).toRingHom I) ^ n i)
  simp only [map_prod, map_pow]
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun A : FracIdeal K => A ^ n i)
    (idealAct_idealUnit K (τ i) I hI)

lemma principal_of_integral_factorization {ι : Type*} [Fintype ι]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (τ : ι → G p K) (n : ι → ℕ)
    (Γ : 𝓞 K) (hΓ : (Γ : K) ≠ 0)
    (hfactor : Ideal.span {Γ} =
      ∏ i, (Ideal.map (integerAut K (τ i)).toRingHom I) ^ n i) :
    ipow p K (idealUnit K I hI)
      (∑ i, MonoidAlgebra.single (τ i) (n i : ℤ)) =
      principalIdeal K (Units.mk0 (Γ : K) hΓ) := by
  apply Units.ext
  rw [coe_ipow_nat_sum, ← hfactor, coe_toPrincipalIdeal,
    FractionalIdeal.coeIdeal_span_singleton]
  rfl

end ExponentAction

end Catalan
end
end


-- Catalan.IdealHelpers
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan

section
variable (K : Type*) [Field K] [NumberField K]

lemma fractionalIdeal_prime_induction
    (P : FracIdealUnit K → Prop)
    (h_one : P 1)
    (h_mul : ∀ I J, P I → P J → P (I * J))
    (h_inv : ∀ I, P I → P I⁻¹)
    (h_prime : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      P (idealUnit K I hI0)) :
    ∀ J : FracIdealUnit K, P J := by
  have h_integral : ∀ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥), P (idealUnit K I hI) := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact (h rfl).elim
    | h₂ I hI =>
      intro hI0
      have hI1 : I = 1 := isUnit_iff_eq_one.mp hI
      subst I
      convert h_one using 1
      apply Units.ext
      simp [coe_idealUnit]
    | h₃ I Q hI hQ ih =>
      intro hIQ
      have hQ0 : Q ≠ ⊥ := hQ.ne_zero
      have hI0 : I ≠ ⊥ := hI
      have heq : idealUnit K (Q * I) hIQ = idealUnit K Q hQ0 * idealUnit K I hI0 := by
        apply Units.ext
        exact map_mul (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) Q I
      rw [heq]
      exact h_mul _ _ (h_prime Q (Ideal.isPrime_of_prime hQ) hQ0) (ih hI0)
  intro J
  obtain ⟨a, B, ha, hB⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (J : FracIdeal K)
  have hB0 : B ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero (Units.ne_zero J) hB
  have ha0 : Ideal.span {a} ≠ (⊥ : Ideal (𝓞 K)) := by
    exact Ideal.span_singleton_eq_bot.not.mpr ha
  have hJa : J = (idealUnit K (Ideal.span {a}) ha0)⁻¹ * idealUnit K B hB0 := by
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_idealUnit, coe_idealUnit,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv]
    exact hB
  rw [hJa]
  exact h_mul _ _ (h_inv _ (h_integral _ ha0)) (h_integral B hB0)

end

section
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [hcycl : IsCyclotomicExtension {p} ℚ K]

include hp hcycl in
lemma prime_over_p_principal (I : Ideal (𝓞 K))
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (hpI : (p : 𝓞 K) ∈ I) :
    ∃ γ : Kˣ, idealUnit K I hI0 = principalIdeal K γ := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let : I.IsPrime := hI
  let : I.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    apply Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p)
      Ideal.IsPrime.ne_top'
    simpa only [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq,
      map_natCast] using hpI
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have heq : I = Ideal.span {hζ.toInteger - 1} :=
    IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K hζ I
  have hgen : ((hζ.toInteger - 1 : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast hζ.zeta_sub_one_prime'.ne_zero
  refine ⟨Units.mk0 ((hζ.toInteger - 1 : 𝓞 K) : K) hgen, ?_⟩
  apply Units.ext
  rw [coe_idealUnit, heq, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]
  rfl

end
end Catalan
end
end


-- Catalan.Stickelberger.ClassReduction
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan

lemma exists_coprime_integralRepresentative
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (C : ClassGroup R) (B : Ideal R) (hB : B ≠ ⊥) :
    ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = C ∧ IsCoprime (I : Ideal R) B := by
  by_cases htop : B = ⊤
  · obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C
    exact ⟨I, hI, by simp [Ideal.isCoprime_iff_sup_eq, htop]⟩
  obtain ⟨A, hA⟩ := ClassGroup.mk0_surjective C⁻¹
  have hA0 : (A : Ideal R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp A.property
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq
    (Ideal.mul_le_left : (A : Ideal R) * B ≤ A) (mul_ne_zero hA0 hB)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr
    (show Ideal.span {a} ≤ (A : Ideal R) from ha ▸ le_sup_right)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero, sup_bot_eq] at ha
    apply htop
    exact mul_left_cancel₀ hA0 (ha.trans (Ideal.mul_top _).symm)
  have hI0 : I ≠ 0 := by
    intro h
    rw [h, mul_zero] at hI
    exact ha0 (Ideal.span_singleton_eq_bot.mp hI)
  let U : (Ideal R)⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
  let V : (Ideal R)⁰ := ⟨Ideal.span {a},
    mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr ha0)⟩
  have hprod : A * U = V := Subtype.ext hI.symm
  have hclass : ClassGroup.mk0 V = 1 :=
    (ClassGroup.mk0_eq_one_iff V.property).mpr ⟨⟨a, rfl⟩⟩
  refine ⟨U, ?_, ?_⟩
  · have h := congrArg ClassGroup.mk0 hprod
    rw [map_mul, hA, hclass] at h
    exact (inv_mul_eq_one.mp h).symm
  · rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    apply mul_left_cancel₀ hA0
    change (A : Ideal R) * (B ⊔ I) = (A : Ideal R) * ⊤
    rw [Ideal.mul_sup, Ideal.mul_top, ← hI, ha]

lemma principalIdeal_of_class_eq_one
    (K : Type*) [Field K] [NumberField K]
    (J : FracIdealUnit K) (h : ClassGroup.mk K J = 1) :
    ∃ γ : Kˣ, J = principalIdeal K γ := by
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff (J : FracIdeal K)).mp
    (ClassGroup.mk_eq_one_iff.mp h)
  have hx0 : x ≠ 0 := by
    intro hzero
    apply Units.ne_zero J
    exact hx.trans (by simp [hzero])
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Units.ext
  simpa only [coe_toPrincipalIdeal, Units.val_mk0] using hx

lemma ipow_principal_of_class_eq
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K) (I J : FracIdealUnit K)
    (hclass : ClassGroup.mk K I = ClassGroup.mk K J)
    (hI : ∃ γ : Kˣ, ipow p K I Θ = principalIdeal K γ) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  have hquot : ClassGroup.mk K (J / I) = 1 := by
    rw [map_div, ← hclass, div_self']
  obtain ⟨δ, hδ⟩ := principalIdeal_of_class_eq_one K (J / I) hquot
  have hJ : J = principalIdeal K δ * I := (div_eq_iff_eq_mul).mp hδ
  obtain ⟨γ, hγ⟩ := hI
  refine ⟨Θ.coeff.prod (fun τ m => (elementAct K τ δ) ^ m) * γ, ?_⟩
  rw [hJ, ipow_mul, ipow_principalIdeal, hγ, map_mul]

lemma fractional_generator_of_coprime_integral
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K) (B : Ideal (𝓞 K)) (hB : B ≠ ⊥)
    (hgen : ∀ (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥), IsCoprime I B →
      ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) Θ = principalIdeal K γ)
    (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  obtain ⟨I, hI, hcop⟩ := exists_coprime_integralRepresentative (ClassGroup.mk K J) B hB
  have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  apply ipow_principal_of_class_eq p K Θ (idealUnit K I hI0) J
  · change ClassGroup.mk K (FractionalIdeal.mk0 K I) = _
    rwa [ClassGroup.mk_mk0]
  · exact hgen I hI0 hcop

lemma fractional_generator_of_coprime_primes
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K) (B : Ideal (𝓞 K)) (hB : B ≠ ⊥)
    (hgen : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      IsCoprime I B →
      ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) Θ = principalIdeal K γ)
    (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  apply fractional_generator_of_coprime_integral p K Θ B hB _ J
  intro I
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro hI; exact (hI rfl).elim
  | h₂ I hI =>
    intro hI0 _
    have hI1 : I = 1 := isUnit_iff_eq_one.mp hI
    subst I
    have heq : idealUnit K 1 hI0 = 1 := by
      apply Units.ext
      simp [coe_idealUnit]
    exact ⟨1, by rw [heq, ipow_one, map_one]⟩
  | h₃ I Q hI hQ ih =>
    intro hQI hcop
    have hQ0 : Q ≠ ⊥ := hQ.ne_zero
    have hI0 : I ≠ ⊥ := hI
    have heq : idealUnit K (Q * I) hQI = idealUnit K Q hQ0 * idealUnit K I hI0 := by
      apply Units.ext
      exact map_mul (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) Q I
    obtain ⟨α, hα⟩ := hgen Q (Ideal.isPrime_of_prime hQ) hQ0 hcop.of_mul_left_left
    obtain ⟨β, hβ⟩ := ih hI0 hcop.of_mul_left_right
    exact ⟨α * β, by rw [heq, ipow_mul, hα, hβ, map_mul]⟩

lemma fractional_generator_of_primes_away_two_mul
    (p : ℕ) (hp : p ≠ 0) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K)
    (hgen : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      (2 * p : 𝓞 K) ∉ I →
      ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) Θ = principalIdeal K γ)
    (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  have hB : Ideal.span {(2 * p : 𝓞 K)} ≠ ⊥ := by
    apply Ideal.span_singleton_eq_bot.not.mpr
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp)
  apply fractional_generator_of_coprime_primes p K Θ _ hB _ J
  intro I hI hI0 hcop
  apply hgen I hI hI0
  intro hmem
  have hle : Ideal.span {(2 * p : 𝓞 K)} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hmem
  apply hI.ne_top
  calc
    I = I ⊔ Ideal.span {(2 * p : 𝓞 K)} := (sup_eq_left.mpr hle).symm
    _ = ⊤ := hcop.sup_eq

end Catalan
end
end


-- Catalan.Stickelberger.Reduction
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma ΘS_zero : ΘS p K 0 = 0 := by
  simp only [ΘS, Nat.mul_zero, Nat.zero_div, Nat.cast_zero,
    MonoidAlgebra.single_zero, Finset.sum_const_zero]

lemma ΘS_p : ΘS p K p = pθ p K := by
  simp only [ΘS, pθ, Nat.mul_div_cancel _ hp.out.pos]

lemma ΘS_mod_decomposition (k : ℕ) :
    ΘS p K k = ((k / p : ℕ) : ℤ) • pθ p K + ΘS p K (k % p) := by
  classical
  have hdiv (a : ℕ) : a * k / p = (k / p) * a + a * (k % p) / p := by
    calc
      a * k / p = (a * (k % p) + p * (a * (k / p))) / p := by
        congr 1
        calc
          a * k = a * (k % p + p * (k / p)) :=
            congrArg (fun t : ℕ => a * t) (Nat.mod_add_div k p).symm
          _ = a * (k % p) + p * (a * (k / p)) := by ring
      _ = a * (k % p) / p + a * (k / p) :=
        Nat.add_mul_div_left _ _ hp.out.pos
      _ = (k / p) * a + a * (k % p) / p := by ac_rfl
  unfold ΘS pθ
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MonoidAlgebra.smul_single, ← MonoidAlgebra.single_add]
  congr 1
  simpa only [Nat.cast_add, Nat.cast_mul, smul_eq_mul] using
    congrArg (fun n : ℕ => (n : ℤ)) (hdiv (a : ZMod p).val)

theorem stickelberger_from_generators
    (hgen : ∀ (k : ℕ), 0 < k → k ≤ p → ∀ J : FracIdealUnit K,
      ∃ γ : Kˣ, ipow p K J (ΘS p K k) = principalIdeal K γ)
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  let S : Submodule ℤ (R p K) := principalExponentSubmodule p K J
  have hpθ : pθ p K ∈ S := by
    rw [← ΘS_p p K]
    exact hgen p hp.out.pos le_rfl J
  have hsmall (r : ℕ) (hr : r < p) : ΘS p K r ∈ S := by
    by_cases hr0 : r = 0
    · rw [hr0, ΘS_zero]
      exact S.zero_mem
    · exact hgen r (Nat.pos_of_ne_zero hr0) hr.le J
  have hall (k : ℕ) : ΘS p K k ∈ S := by
    rw [ΘS_mod_decomposition]
    exact S.add_mem (S.smul_mem ((k / p : ℕ) : ℤ) hpθ)
      (hsmall (k % p) (Nat.mod_lt k hp.out.pos))
  have hle : stickSpan p K ≤ S := by
    apply Submodule.span_le.mpr
    intro A hA
    rcases hA with hA | hA
    · obtain ⟨k, rfl⟩ := hA
      exact hall k
    · have hA' : A = pθ p K := Set.mem_singleton_iff.mp hA
      rw [hA']
      exact hpθ
  exact hle hΘ

theorem stickelberger_from_away_generators
    (haway : ∀ (I : Ideal (𝓞 K)) (hI : I.IsPrime) (hI0 : I ≠ ⊥),
      (p : 𝓞 K) ∉ I → ∀ (k : ℕ), 0 < k → k ≤ p →
        ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) (ΘS p K k) = principalIdeal K γ)
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  apply stickelberger_from_generators p K ?_ Θ hΘ J
  intro k hk0 hkp J
  refine fractionalIdeal_prime_induction K
    (fun J => ∃ γ : Kˣ, ipow p K J (ΘS p K k) = principalIdeal K γ)
    ?_ ?_ ?_ ?_ J
  · exact ⟨1, by rw [ipow_one, map_one]⟩
  · rintro I J ⟨α, hα⟩ ⟨β, hβ⟩
    exact ⟨α * β, by rw [ipow_mul, hα, hβ, map_mul]⟩
  · rintro I ⟨α, hα⟩
    exact ⟨α⁻¹, by rw [ipow_inv, hα, map_inv]⟩
  · intro I hI hI0
    by_cases hpI : (p : 𝓞 K) ∈ I
    · obtain ⟨δ, hδ⟩ := prime_over_p_principal p K I hI hI0 hpI
      refine ⟨(ΘS p K k).coeff.prod (fun τ n => (elementAct K τ δ) ^ n), ?_⟩
      rw [hδ, ipow_principalIdeal]
    · exact haway I hI hI0 hpI k hk0 hkp

theorem stickelberger_from_primes_away_two_mul
    (hgen : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      (2 * p : 𝓞 K) ∉ I → ∀ (k : ℕ), 0 < k → k ≤ p →
        ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) (ΘS p K k) = principalIdeal K γ)
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  apply stickelberger_from_generators p K ?_ Θ hΘ J
  intro k hk0 hkp J
  exact fractional_generator_of_primes_away_two_mul p hp.out.ne_zero K (ΘS p K k)
    (fun I hI hI0 hIaway => hgen I hI hI0 hIaway k hk0 hkp) J

end Catalan
end
end


-- Catalan.Stickelberger.MinusStability
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma ΘS_mul_single (k : ℕ) (b : (ZMod p)ˣ) :
    ΘS p K k * MonoidAlgebra.single (σ p K b) 1 =
      ΘS p K ((b : ZMod p).val * k) - (k : ℤ) • ΘS p K (b : ZMod p).val
 := by
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro τ
  obtain ⟨a, rfl⟩ := ((Equiv.inv (G p K)).bijective.comp (σ_bijective p K)).surjective τ
  change (ΘS p K k * MonoidAlgebra.single (σ p K b) 1).coeff ((σ p K a)⁻¹) =
    (ΘS p K ((b : ZMod p).val * k) - (k : ℤ) • ΘS p K (b : ZMod p).val).coeff ((σ p K a)⁻¹)
  have hindex : (σ p K a)⁻¹ * (σ p K b)⁻¹ = (σ p K (b * a))⁻¹ := by
    rw [← mul_inv_rev, ← σ_mul]
  have hrem : ((b * a : (ZMod p)ˣ) : ZMod p).val =
      ((a : ZMod p).val * (b : ZMod p).val) % p := by
    rw [Units.val_mul, ZMod.val_mul, Nat.mul_comm]
  have hdiv : (a : ZMod p).val * ((b : ZMod p).val * k) / p =
      k * ((a : ZMod p).val * (b : ZMod p).val / p) +
        (((a : ZMod p).val * (b : ZMod p).val) % p) * k / p := by
    calc
      (a : ZMod p).val * ((b : ZMod p).val * k) / p =
          ((((a : ZMod p).val * (b : ZMod p).val) % p) * k +
            p * (((a : ZMod p).val * (b : ZMod p).val / p) * k)) / p := by
        congr 1
        calc
          (a : ZMod p).val * ((b : ZMod p).val * k) =
              ((a : ZMod p).val * (b : ZMod p).val) * k := by ring
          _ = ((((a : ZMod p).val * (b : ZMod p).val) % p) +
                p * (((a : ZMod p).val * (b : ZMod p).val) / p)) * k :=
            congrArg (fun t : ℕ => t * k)
              (Nat.mod_add_div ((a : ZMod p).val * (b : ZMod p).val) p).symm
          _ = _ := by ring
      _ = ((((a : ZMod p).val * (b : ZMod p).val) % p) * k) / p +
          ((a : ZMod p).val * (b : ZMod p).val / p) * k :=
        Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos
      _ = _ := by ac_rfl
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one, hindex,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, ΘS_coeff, hrem]
  have hz := congrArg (fun t : ℕ => (t : ℤ)) hdiv
  simp only [Nat.cast_add, Nat.cast_mul] at hz
  omega

lemma pθ_mul_single (b : (ZMod p)ˣ) :
    pθ p K * MonoidAlgebra.single (σ p K b) 1 =
      ((b : ZMod p).val : ℤ) • pθ p K - (p : ℤ) • ΘS p K (b : ZMod p).val
 := by
  calc
    pθ p K * MonoidAlgebra.single (σ p K b) 1 =
        ΘS p K p * MonoidAlgebra.single (σ p K b) 1 := by rw [ΘS_p]
    _ = ΘS p K ((b : ZMod p).val * p) - (p : ℤ) • ΘS p K (b : ZMod p).val :=
      ΘS_mul_single p K p b
    _ = _ := by
      rw [ΘS_mod_decomposition, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]
      simp only [Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod, ΘS_zero, add_zero]

lemma stickSpan_mul_single (T : R p K) (hT : T ∈ stickSpan p K) (τ : G p K) :
    T * MonoidAlgebra.single τ 1 ∈ stickSpan p K
 := by
  obtain ⟨b, rfl⟩ := (σ_bijective p K).surjective τ
  have hgen (k : ℕ) : ΘS p K k ∈ stickSpan p K :=
    Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  have hpθ : pθ p K ∈ stickSpan p K :=
    Submodule.subset_span (Or.inr (Set.mem_singleton _))
  let U : Submodule ℤ (R p K) := (stickSpan p K).comap
    (LinearMap.mulRight ℤ (MonoidAlgebra.single (σ p K b) 1))
  have hle : stickSpan p K ≤ U := by
    apply Submodule.span_le.mpr
    intro A hA
    change A * MonoidAlgebra.single (σ p K b) 1 ∈ stickSpan p K
    rcases hA with ⟨k, rfl⟩ | hA
    · rw [ΘS_mul_single]
      exact (stickSpan p K).sub_mem (hgen _) ((stickSpan p K).smul_mem (k : ℤ) (hgen _))
    · have he : A = pθ p K := Set.mem_singleton_iff.mp hA
      rw [he, pθ_mul_single]
      exact (stickSpan p K).sub_mem
        ((stickSpan p K).smul_mem ((b : ZMod p).val : ℤ) hpθ)
        ((stickSpan p K).smul_mem (p : ℤ) (hgen _))
  exact hle hT

theorem θminus_mem (k : ℕ) : θminus p K k ∈ stickSpan p K
 := by
  have hgen (j : ℕ) : ΘS p K j ∈ stickSpan p K :=
    Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have hD : ΘS p K (k + 1) - ΘS p K k ∈ stickSpan p K :=
    (stickSpan p K).sub_mem (hgen _) (hgen _)
  rw [θminus, mul_sub]
  exact (stickSpan p K).sub_mem
    (stickSpan_mul_single p K _ hD 1) (stickSpan_mul_single p K _ hD (ι p K))

end Catalan
end
end


-- Catalan.Mihailescu.Orders
section
open scoped BigOperators
noncomputable section
namespace Catalan
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]
local instance ordersFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma order_upow (v : Kˣ →* Multiplicative ℤ) (a : Kˣ) (Θ : R p K) :
    (v (upow p K a Θ)).toAdd =
      ∑ τ : G p K, Θ.coeff τ * (v (actUnit p K τ a)).toAdd := by
  rw [upow_fintype, map_prod]
  simp only [map_zpow, toAdd_prod, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

end Catalan
end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.Extension
section
namespace AbsoluteValue

def Extends {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ) : Prop :=
  ∀ x : K, w (algebraMap K L x) = v x

end AbsoluteValue
end

