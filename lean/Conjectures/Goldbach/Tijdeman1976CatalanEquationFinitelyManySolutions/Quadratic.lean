import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Cassels

/- Copyright 2026 Yao Xu. Apache-2.0.
Cassels and classical quadratic proofs regrouped and adapted to version 4.36.
https://github.com/cadamcat/catalan-lean4/tree/4bf1f742eb341decbdfc59ec56e1616f4d13e33b
The repository includes the full Apache license. -/

section

namespace Catalan.KoChao

lemma square_base_oriented_factors
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxodd : Odd x)
    (h : x ^ 2 = y ^ q + 1) :
    ∃ z a b : ℤ, (z = x ∨ z = -x) ∧ a ≠ 0 ∧ b ≠ 0 ∧ Odd b ∧
      z - 1 = 2 ^ (q - 1) * a ^ q ∧ z + 1 = 2 * b ^ q ∧
      IsCoprime (b ^ 2) (2 * a)
 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have horient : ∃ z k : ℤ, (z = x ∨ z = -x) ∧ z = 4 * k + 1 := by
    obtain ⟨t, ht⟩ := hxodd
    rcases Int.even_or_odd t with he | ho
    · obtain ⟨s, hs⟩ := he
      exact ⟨x, s, Or.inl rfl, by omega⟩
    · obtain ⟨s, hs⟩ := ho
      exact ⟨-x, -s - 1, Or.inr rfl, by omega⟩
  obtain ⟨z, k, hzx, hzk⟩ := horient
  have hzs : z ^ 2 = y ^ q + 1 := by
    rcases hzx with hz | hz <;> simpa only [hz, neg_sq] using h
  let B : ℤ := 2 * k + 1
  have hBodd : Odd B := ⟨k, rfl⟩
  have hcop2 : IsCoprime (2 : ℤ) B := Int.isCoprime_two_left.mpr hBodd
  have hcopHalf : IsCoprime (z - 1) B := by
    obtain ⟨r, s, hrs⟩ := hcop2
    refine ⟨-r, 2 * r + s, ?_⟩
    dsimp only [B] at hrs ⊢
    rw [hzk]
    nlinarith only [hrs]
  have hcop : IsCoprime (2 * (z - 1)) B := hcop2.mul_left hcopHalf
  have hprod : (2 * (z - 1)) * B = y ^ q := by
    dsimp only [B]
    rw [hzk] at hzs ⊢
    nlinarith only [hzs]
  have hprod0 : (2 * (z - 1)) * B ≠ 0 := by
    rw [hprod]
    exact pow_ne_zero q hy
  have hA0 : 2 * (z - 1) ≠ 0 := left_ne_zero_of_mul hprod0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hprod0
  obtain ⟨c, b, hc, hb⟩ := cassels_coprime_power_factors q hqodd
    (2 * (z - 1)) B y hA0 hB0 (Int.isCoprime_iff_gcd_eq_one.mp hcop) hprod
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hc
    exact hA0 hc
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hb
    exact hB0 hb
  have hbodd : Odd b := by
    apply (Int.odd_pow' hq.ne_zero).mp
    rw [← hb]
    exact hBodd
  have hc2 : (2 : ℤ) ∣ c := by
    apply Int.prime_two.dvd_of_dvd_pow
    rw [← hc]
    exact dvd_mul_right 2 (z - 1)
  obtain ⟨a, hca⟩ := hc2
  have ha0 : a ≠ 0 := by
    intro he
    exact hc0 (by simpa only [he, mul_zero] using hca)
  have hpow2 : (2 : ℤ) ^ q = 2 * (2 : ℤ) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq.one_le, pow_succ']
  have hzminus : z - 1 = 2 ^ (q - 1) * a ^ q := by
    have hh := hc
    rw [hca, mul_pow, hpow2] at hh
    nlinarith only [hh]
  have hzplus : z + 1 = 2 * b ^ q := by
    rw [← hb]
    dsimp only [B]
    omega
  have hcb : IsCoprime c b := by
    apply (IsCoprime.pow_iff hq.pos hq.pos).mp
    rw [← hc, ← hb]
    exact hcop
  have hb2a : IsCoprime b (2 * a) := by
    rw [← hca]
    exact hcb.symm
  exact ⟨z, a, b, hzx, ha0, hb0, hbodd, hzminus, hzplus, hb2a.pow_left⟩

end Catalan.KoChao

end

section

namespace Catalan.Euler

lemma sq_of_nonneg_coprime_product (a b c : ℤ) (ha : 0 ≤ a)
    (hab : IsCoprime a b) (h : a * b = c ^ 2) :
    ∃ r : ℤ, 0 ≤ r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime hab h
  · exact ⟨|r|, abs_nonneg r, by simpa only [sq_abs] using hr⟩
  · exact ⟨0, le_rfl, by nlinarith [sq_nonneg r]⟩

lemma sq_sub_sq_eq_one (a b : ℤ) (h : a ^ 2 - b ^ 2 = 1) :
    (a = 1 ∨ a = -1) ∧ b = 0 := by
  have hm : (a - b) * (a + b) = 1 := by nlinarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

lemma euler_factors (x y : ℤ) (h : x ^ 2 = y ^ 3 + 1) :
    (y + 1) * (y ^ 2 - y + 1) = x ^ 2 := by
  nlinarith

lemma euler_y_pos (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) : 0 < y := by
  have hpoly : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (2 * y - 1)]
  have hf := euler_factors x y h
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hyp : 0 < y + 1 := (mul_pos_iff_of_pos_right hpoly).mp (hf ▸ hx2)
  omega

lemma sq_eq_quadratic (y a : ℤ) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : y ^ 2 - y + 1 = a ^ 2) : y = 0 ∨ y = 1 := by
  by_contra! hn
  have hy2 : 2 ≤ y := by omega
  have hlow : (y - 1) ^ 2 < a ^ 2 := by nlinarith
  have hhigh : a ^ 2 < y ^ 2 := by nlinarith
  have haLower : y - 1 < a := by nlinarith
  have haUpper : a < y := by nlinarith
  omega

lemma euler_three_square_factors
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) (h3 : (3 : ℤ) ∣ y + 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ y + 1 = 3 * a ^ 2 ∧ y ^ 2 - y + 1 = 3 * b ^ 2 := by
  have hypos := euler_y_pos x y hx hy h
  obtain ⟨t, ht⟩ := h3
  have htpos : 0 < t := by omega
  have hquad : y ^ 2 - y + 1 = 3 * (3 * t ^ 2 - 3 * t + 1) := by
    have hy' : y = 3 * t - 1 := by omega
    rw [hy']
    ring
  have hf := euler_factors x y h
  rw [ht, hquad] at hf
  have h3x : (3 : ℤ) ∣ x := by
    apply (Int.prime_three.dvd_of_dvd_pow)
    exact ⟨t * (3 * (3 * t ^ 2 - 3 * t + 1)), by simpa only [mul_assoc] using hf.symm⟩
  obtain ⟨u, hu⟩ := h3x
  have hprod : t * (3 * t ^ 2 - 3 * t + 1) = u ^ 2 := by
    rw [hu] at hf
    nlinarith
  have hcop : IsCoprime t (3 * t ^ 2 - 3 * t + 1) :=
    ⟨3 - 3 * t, 1, by ring⟩
  have hB : 0 ≤ 3 * t ^ 2 - 3 * t + 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  obtain ⟨a, ha, hta⟩ := sq_of_nonneg_coprime_product t _ u htpos.le hcop hprod
  obtain ⟨b, hb, hbb⟩ := sq_of_nonneg_coprime_product _ t u hB hcop.symm (by rwa [mul_comm])
  refine ⟨a, b, ?_, hb, ?_, ?_⟩
  · nlinarith [hta]
  · rw [ht, hta]
  · rw [hquad, hbb]

lemma int_sq_ne_two (x : ℤ) : x ^ 2 ≠ 2 := by
  intro h
  have h4 : (x : ZMod 4) ^ 2 = 2 := by
    simpa only [Int.cast_pow, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 4)) h
  exact (by decide : ∀ z : ZMod 4, z ^ 2 ≠ 2) (x : ZMod 4) h4

lemma euler_three_dvd_y_add_one
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 2 = y ^ 3 + 1) :
    (3 : ℤ) ∣ y + 1 := by
  by_contra h3
  have hcop0 : IsCoprime (y + 1) (3 : ℤ) :=
    ((Int.prime_three.coprime_iff_not_dvd).mpr h3).symm
  obtain ⟨a, b, hab⟩ := hcop0
  have hcop : IsCoprime (y + 1) (y ^ 2 - y + 1) := by
    refine ⟨a - b * (y - 2), b, ?_⟩
    linear_combination hab
  have hpoly : 0 ≤ y ^ 2 - y + 1 := by nlinarith [sq_nonneg (2 * y - 1)]
  obtain ⟨r, hr, hsq⟩ := sq_of_nonneg_coprime_product _ _ x hpoly hcop.symm
    (by simpa only [mul_comm] using euler_factors x y h)
  rcases sq_eq_quadratic y r (euler_y_pos x y hx hy h).le hr hsq with h0 | h1
  · exact hy h0
  · apply int_sq_ne_two x
    simpa only [h1, one_pow, one_add_one_eq_two] using h

end Catalan.Euler

end

section

namespace Catalan.KoChao

lemma square_base_positive_even
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : 0 < y ∧ Even y ∧ Odd x := by
  have ho : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hyPow : 0 ≤ y ^ q := by have := sq_pos_of_ne_zero hx; omega
  have hyNonneg : 0 ≤ y := ho.pow_le_pow.mp (by
    simpa only [zero_pow hq.ne_zero] using hyPow)
  have hypos : 0 < y := lt_of_le_of_ne hyNonneg (Ne.symm hy)
  have hX : 1 < |x| := by
    have hyPowOne : (1 : ℤ) ≤ y ^ q := one_le_pow₀ (by omega : (1 : ℤ) ≤ y)
    nlinarith [sq_abs x, abs_nonneg x]
  have hyEven : Even y := by
    by_contra hn
    have hnot : ¬ (2 : ℤ) ∣ y := fun hd => hn (even_iff_two_dvd.mpr hd)
    have hpos : |x| ^ 2 = y ^ q + 1 := by simpa only [sq_abs] using h
    have hneg : (-|x|) ^ 2 = y ^ q + 1 := by simpa only [neg_sq, sq_abs] using h
    obtain ⟨a, _, ha⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 |x| y hy hpos hnot
    obtain ⟨b, _, hb⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 (-|x|) y hy hneg hnot
    have hb' : |x| + 1 = (-b) ^ q := by rw [ho.neg_pow]; omega
    have haPos : 1 ≤ a := by
      have hpowPos : (0 : ℤ) ^ q < a ^ q := by rw [zero_pow hq.ne_zero]; omega
      have := ho.pow_lt_pow.mp hpowPos
      omega
    have hab : a < -b := ho.pow_lt_pow.mp (by omega)
    have hmon : (a + 1) ^ q ≤ (-b) ^ q := ho.pow_le_pow.mpr (by omega)
    have hgap := cassels_consecutive_gap q a haPos
    have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    omega
  refine ⟨hypos, hyEven, ?_⟩
  have hxsq : Odd (x ^ 2) := by rw [h]; exact (hyEven.pow_of_ne_zero hq.ne_zero).add_one
  exact (Int.odd_pow' (by decide : 2 ≠ 0)).mp hxsq

lemma square_base_q_dvd_x
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : (q : ℤ) ∣ x := by
  obtain ⟨hypos, hyEven, _⟩ := square_base_positive_even q hq hq2 x y hx hy h
  have ho : Odd q := hq.odd_of_ne_two hq2
  by_contra hqx
  let Q : ℤ := casselsCyclo q (-y)
  have hprod : (y + 1) * Q = x ^ 2 := by
    have hh := int_pow_sub_one_factor q (-y)
    rw [ho.neg_pow] at hh
    change -y ^ q - 1 = (-y - 1) * Q at hh
    nlinarith only [hh, h]
  have hgcd : Int.gcd (y + 1) Q = 1 := by
    rcases gcd_x_sub_one_cyclotomic q hq (-y) with hg | hg
    · have he : -y - 1 = -(y + 1) := by ring
      simpa only [he, Int.neg_gcd, Q] using hg
    · have hqA : (q : ℤ) ∣ y + 1 := by
        have hd := Int.gcd_dvd_left (-y - 1) (casselsCyclo q (-y))
        rw [hg] at hd
        have he : -y - 1 = -(y + 1) := by ring
        rwa [he, dvd_neg] at hd
      have hqpow : (q : ℤ) ∣ x ^ 2 := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hqA Q
      exact (hqx (cassels_prime_dvd_of_dvd_pow q hq x 2 hqpow)).elim
  obtain ⟨r, hr0, hroot⟩ := Euler.sq_of_nonneg_coprime_product (y + 1) Q x
    (by omega) (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) hprod
  let D : ℕ := y.natAbs
  let u : ℕ := r.natAbs
  have hD : (D : ℤ) = y := by
    dsimp only [D]
    rw [Int.natCast_natAbs, abs_of_nonneg hypos.le]
  have hu : (u : ℤ) = r := by
    dsimp only [u]
    rw [Int.natCast_natAbs, abs_of_nonneg hr0]
  have hDpos : 0 < D := by exact_mod_cast (hD ▸ hypos : (0 : ℤ) < D)
  have hDeven : Even D := hyEven.natAbs
  have hDu : D + 1 = u ^ 2 := by
    have he : (D : ℤ) + 1 = (u : ℤ) ^ 2 := by rw [hD, hu]; exact hroot
    exact_mod_cast he
  have hu1 : 1 < u := by nlinarith only [hDu, hDpos]
  have hcop : u.Coprime D := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    have hd := Nat.dvd_sub
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left u D) u) (Nat.gcd_dvd_right u D)
    have he : u * u = D + 1 := by nlinarith only [hDu]
    rwa [he, Nat.add_sub_cancel_left] at hd
  let k : ℕ := (q - 1) / 2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hkpos : 0 < k := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hqk : q = 2 * k + 1 := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hnat : x.natAbs ^ 2 = D ^ q + 1 := by
    have he : (x.natAbs : ℤ) ^ 2 = (D : ℤ) ^ q + 1 := by
      rw [Int.natCast_natAbs, sq_abs, hD]
      exact h
    exact_mod_cast he
  have hdiscr : u * u - 1 = D := by
    have he : u * u = D + 1 := by nlinarith only [hDu]
    omega
  have hpow : D ^ q = D * (D ^ k) * (D ^ k) := by
    rw [hqk, pow_succ, Nat.mul_comm 2 k, pow_mul]
    ring
  have hpell : x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1 := by
    rw [hdiscr]
    rw [pow_two, hpow] at hnat
    omega
  obtain ⟨n, _, hyn⟩ : ∃ n : ℕ,
      x.natAbs = Pell.xn hu1 n ∧ D ^ k = Pell.yn hu1 n := by
    apply Pell.eq_pell hu1
    change x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1
    exact hpell
  have htwo : 2 ∣ Pell.yn hu1 n := by
    rw [← hyn]
    exact even_iff_two_dvd.mp (hDeven.pow_of_ne_zero hkpos.ne')
  have hnEven : 2 ∣ n := Nat.modEq_zero_iff_dvd.mp
    ((Pell.yn_modEq_two hu1 n).symm.trans (Nat.modEq_zero_iff_dvd.mpr htwo))
  have hdiv := (Pell.y_dvd_iff hu1 2 n).mpr hnEven
  have hy2 : Pell.yn hu1 2 = 2 * u := by
    simpa only [Pell.xn_one, Pell.yn_one, one_mul, two_mul] using Pell.yn_succ hu1 1
  rw [hy2, ← hyn] at hdiv
  have hudvd : u ∣ D ^ k := (dvd_mul_left u 2).trans hdiv
  have hueq : u = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right k) dvd_rfl hudvd
  omega

end Catalan.KoChao

end

section

open scoped BigOperators
namespace Catalan.KoChao

lemma gcd_sub_homogeneous_sum
    (q : ℕ) (hq : q.Prime) (A B : ℤ) (hcop : IsCoprime A B) :
    Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = 1 ∨
      Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = q := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hcop_sub_B : IsCoprime (A - B) B := by
    rw [show A - B = A + (-1) * B by ring]
    exact (IsCoprime.add_mul_right_left_iff (x := A) (y := B) (z := -1)).2 hcop
  have hg_sub : (Int.gcd (A - B) S : ℤ) ∣ A - B :=
    Int.gcd_dvd_left (A - B) S
  have hg_sum : (Int.gcd (A - B) S : ℤ) ∣ S :=
    Int.gcd_dvd_right (A - B) S
  have hg_B : IsCoprime (Int.gcd (A - B) S : ℤ) B := by
    obtain ⟨u, v, huv⟩ := hcop_sub_B
    obtain ⟨t, ht⟩ := hg_sub
    refine ⟨u * t, v, ?_⟩
    calc
      (u * t) * (Int.gcd (A - B) S : ℤ) + v * B =
          u * ((Int.gcd (A - B) S : ℤ) * t) + v * B := by ring
      _ = u * (A - B) + v * B := by rw [← ht]
      _ = 1 := huv
  have hg_Bpow : IsCoprime (Int.gcd (A - B) S : ℤ) (B ^ (q - 1)) :=
    hg_B.pow_right
  have hg_qpow : (Int.gcd (A - B) S : ℤ) ∣
      (q : ℤ) * B ^ (q - 1) := by
    apply (dvd_geom_sum₂_iff_of_dvd_sub hg_sub).mp
    exact hg_sum
  have hg_q : (Int.gcd (A - B) S : ℤ) ∣ (q : ℤ) := by
    apply hg_Bpow.dvd_of_dvd_mul_left
    simpa only [mul_comm] using hg_qpow
  have hg_nat : Int.gcd (A - B) S ∣ q :=
    Int.natCast_dvd_natCast.mp hg_q
  have hcases := (Nat.dvd_prime hq).mp hg_nat
  simpa only [S] using hcases

end Catalan.KoChao

end

section

namespace Catalan.KoChao

lemma integer_square_gap (b c : ℤ) (h : b ^ 2 ≠ c ^ 2) :
    2 * |b| - 1 ≤ |b ^ 2 - c ^ 2| := by
  have hne : |b| ≠ |c| := by
    intro he
    apply h
    calc
      b ^ 2 = |b| ^ 2 := (sq_abs b).symm
      _ = |c| ^ 2 := by rw [he]
      _ = c ^ 2 := sq_abs c
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : 0 ≤ (|c| - |b| - 1) * (|c| + |b| + 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : b ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonpos (by omega : b ^ 2 - c ^ 2 ≤ 0)]
    nlinarith [sq_abs b, sq_abs c]
  · have hm : 0 ≤ (|b| - |c| - 1) * (|b| + |c| - 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : c ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonneg (by omega : 0 ≤ b ^ 2 - c ^ 2)]
    nlinarith [sq_abs b, sq_abs c]

lemma oriented_factor_abs_lt
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : |a| < |b| := by
  have h2 : (16 : ℤ) ≤ 2 ^ (q - 1) := by
    calc
      (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (q - 1) := by
        have hq4 : 4 ≤ q - 1 := by omega
        exact pow_le_pow_right₀ (by norm_num) hq4
  have haPow : 2 ^ (q - 1) * |a| ^ q = |z - 1| := by
    rw [hminus, abs_mul, abs_pow, abs_pow]
    norm_num
  have hbPow : 2 * |b| ^ q = |z + 1| := by
    rw [hplus, abs_mul, abs_pow]
    norm_num
  have hbpos : 0 < |b| ^ q := pow_pos (abs_pos.mpr hb) q
  have hz1 : 1 ≤ |z + 1| := by omega
  have htri : |z - 1| ≤ |z + 1| + 2 := by
    calc
      |z - 1| = |(z + 1) + (-2)| := by congr 1; ring
      _ ≤ |z + 1| + |(-2 : ℤ)| := abs_add_le _ _
      _ = |z + 1| + 2 := by norm_num
  have hscaled := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg a) q)
  have hpow : |a| ^ q < |b| ^ q := by nlinarith
  by_contra! hab
  have hpow' : |b| ^ q ≤ |a| ^ q := by gcongr
  omega

lemma oriented_difference_not_square
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : ¬ ∃ c : ℤ, b ^ 2 - 2 * a = c ^ 2 := by
  rintro ⟨c, hc⟩
  have hne : b ^ 2 ≠ c ^ 2 := by intro he; apply ha; omega
  have hgap := integer_square_gap b c hne
  have he : b ^ 2 - c ^ 2 = 2 * a := by omega
  rw [he, abs_mul] at hgap
  norm_num at hgap
  have hlt := oriented_factor_abs_lt q hq z a b hb hminus hplus
  omega

lemma oriented_square_identity
    (q : ℕ) (hq : 0 < q) (z a b : ℤ)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) :
    (b ^ 2) ^ q - (2 * a) ^ q = (b ^ q - 2) ^ 2 := by
  have h2pow : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ q from hq), pow_succ]
    ring
  have h2a : (2 * a) ^ q = 4 * b ^ q - 4 := by
    rw [mul_pow, h2pow]
    nlinarith only [hminus, hplus]
  have hb2 : (b ^ 2) ^ q = (b ^ q) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h2a, hb2]
  ring

end Catalan.KoChao

end

section

open scoped BigOperators
namespace Catalan.KoChao

lemma prime_dvd_or_square_of_pow_sub_pow_eq_sq
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (A B C : ℤ)
    (hcop : IsCoprime A B) (h : A ^ q - B ^ q = C ^ 2) :
    (q : ℤ) ∣ C ∨ ∃ r : ℤ, A - B = r ^ 2 := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hprod : (A - B) * S = C ^ 2 := by
    rw [mul_comm]
    exact (geom_sum₂_mul A B q).trans h
  rcases gcd_sub_homogeneous_sum q hq A B hcop with hg | hg
  · right
    have hnonneg : 0 ≤ A - B := by
      have hle : B ^ q ≤ A ^ q := by nlinarith only [h, sq_nonneg C]
      exact sub_nonneg.mpr ((hq.odd_of_ne_two hq2).pow_le_pow.mp hle)
    obtain ⟨r, _, hr⟩ := Euler.sq_of_nonneg_coprime_product (A - B) S C hnonneg
      (Int.isCoprime_iff_gcd_eq_one.mpr hg) hprod
    exact ⟨r, hr⟩
  · left
    have hqd : (q : ℤ) ∣ A - B := by
      have hd := Int.gcd_dvd_left (A - B) S
      change Int.gcd (A - B) S = q at hg
      rwa [hg] at hd
    apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
    rw [← hprod]
    exact dvd_mul_of_dvd_left hqd S

lemma oriented_second_congruence
    (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (z a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) (hcop : IsCoprime (b ^ 2) (2 * a)) :
    (q : ℤ) ∣ z - 3 := by
  have halt := prime_dvd_or_square_of_pow_sub_pow_eq_sq q hq (by omega)
    (b ^ 2) (2 * a) (b ^ q - 2) hcop (oriented_square_identity q hq.pos z a b hminus hplus)
  rcases halt with hdvd | hsq
  · have he : z - 3 = 2 * (b ^ q - 2) := by linarith only [hplus]
    rw [he]
    exact dvd_mul_of_dvd_right hdvd 2
  · exact False.elim (oriented_difference_not_square q hq5 z a b ha hb hminus hplus hsq)

lemma prime_eq_three_of_two_congruences
    (q : ℕ) (hq : q.Prime) (z : ℤ) (hz : (q : ℤ) ∣ z)
    (hz3 : (q : ℤ) ∣ z - 3) : q = 3 := by
  have h3 : (q : ℤ) ∣ 3 := by
    have hd := dvd_sub hz hz3
    have he : z - (z - 3) = 3 := by ring
    rwa [he] at hd
  have hn : q ∣ 3 := by exact_mod_cast h3
  exact ((Nat.dvd_prime Nat.prime_three).mp hn).resolve_left hq.ne_one

end Catalan.KoChao

end

section

namespace Catalan.Euler

def pellX (n : ℕ) : ℕ := Pell.xn (by decide : 1 < 2) n

def pellY (n : ℕ) : ℕ := Pell.yn (by decide : 1 < 2) n

end Catalan.Euler

end

section

namespace Catalan.Euler

private lemma pell_x_step (n : ℕ) : pellX (n + 1) = pellX n * 2 + 3 * pellY n := by
  exact Pell.xn_succ (by decide : 1 < 2) n

private lemma pell_y_step (n : ℕ) : pellY (n + 1) = pellX n + pellY n * 2 := by
  exact Pell.yn_succ (by decide : 1 < 2) n

lemma pell_identity (n : ℕ) :
    (pellX n : ℤ) ^ 2 - 3 * (pellY n : ℤ) ^ 2 = 1 := by
  have h := Pell.pell_eqz (by decide : 1 < 2) n
  change (pellX n : ℤ) * pellX n - 3 * pellY n * pellY n = 1 at h
  nlinarith only [h]

lemma pell_complete (x y : ℕ) (h : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    ∃ n : ℕ, x = pellX n ∧ y = pellY n := by
  have hnat : x * x = 3 * y * y + 1 := by
    have he : (x : ℤ) * x = 3 * y * y + 1 := by nlinarith only [h]
    exact_mod_cast he
  apply Pell.eq_pell (by decide : 1 < 2)
  change x * x - 3 * y * y = 1
  omega

lemma pell_x_double (n : ℕ) : pellX (2 * n) + 1 = 2 * pellX n ^ 2 := by
  have hadd := Pell.xn_add (by decide : 1 < 2) n n
  change pellX (n + n) = pellX n * pellX n + 3 * pellY n * pellY n at hadd
  have hnat : pellX n ^ 2 = 3 * pellY n ^ 2 + 1 := by
    have he : (pellX n : ℤ) ^ 2 = 3 * (pellY n : ℤ) ^ 2 + 1 := by
      nlinarith only [pell_identity n]
    exact_mod_cast he
  rw [← two_mul] at hadd
  nlinarith only [hadd, hnat]

lemma pell_y_double (n : ℕ) : pellY (2 * n) = 2 * pellX n * pellY n := by
  have hadd := Pell.yn_add (by decide : 1 < 2) n n
  change pellY (n + n) = pellX n * pellY n + pellY n * pellX n at hadd
  rw [← two_mul] at hadd
  nlinarith only [hadd]

lemma pell_x_odd (n : ℕ) : pellX (2 * n + 1) = (pellY n + pellY (n + 1)) ^ 2 + 1 := by
  have hnat : pellX n ^ 2 = 3 * pellY n ^ 2 + 1 := by
    have he : (pellX n : ℤ) ^ 2 = 3 * (pellY n : ℤ) ^ 2 + 1 := by
      nlinarith only [pell_identity n]
    exact_mod_cast he
  rw [pell_x_step, pell_y_step, pell_y_double]
  nlinarith only [pell_x_double n, hnat]

lemma pell_y_odd (n : ℕ) : pellY (2 * n + 1) + 1 = 2 * pellX n * pellY (n + 1) := by
  rw [pell_y_step (2 * n), pell_y_step n, pell_y_double]
  nlinarith only [pell_x_double n]

lemma pell_x_odd_iff (n : ℕ) : Odd (pellX n) ↔ Even n := by
  cases n with
  | zero => simp [pellX]
  | succ n =>
      have hy := Pell.yn_modEq_two (by decide : 1 < 2) n
      change pellY n % 2 = n % 2 at hy
      have hx := pell_x_step n
      simp only [Nat.odd_iff, Nat.even_iff]
      omega

lemma pell_y_odd_iff (n : ℕ) : Odd (pellY n) ↔ Odd n := by
  have h := Pell.yn_modEq_two (by decide : 1 < 2) n
  change pellY n % 2 = n % 2 at h
  simp only [Nat.odd_iff, h]

lemma pell_x_eq_one_iff (n : ℕ) : pellX n = 1 ↔ n = 0 := by
  change Pell.xn (by decide : 1 < 2) n = Pell.xn (by decide : 1 < 2) 0 ↔ n = 0
  exact (Pell.strictMono_x (by decide : 1 < 2)).injective.eq_iff

lemma pell_y_pos (n : ℕ) (hn : 0 < n) : 0 < pellY n := by
  exact Pell.strictMono_y (by decide : 1 < 2) hn

lemma pell_xy_coprime (n : ℕ) : Nat.Coprime (pellX n) (pellY n) := by
  exact Pell.xy_coprime (by decide : 1 < 2) n

end Catalan.Euler

end

section

namespace Catalan.Euler

lemma pell_complete_int (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 - 3 * y ^ 2 = 1) :
    ∃ n : ℕ, x = (pellX n : ℤ) ∧ y = (pellY n : ℤ) := by
  have hn : (x.natAbs : ℤ) ^ 2 - 3 * (y.natAbs : ℤ) ^ 2 = 1 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  obtain ⟨n, hxn, hyn⟩ := pell_complete x.natAbs y.natAbs hn
  refine ⟨n, ?_, ?_⟩
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hx] using
      congrArg (fun a : ℕ => (a : ℤ)) hxn
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hy] using
      congrArg (fun a : ℕ => (a : ℤ)) hyn

lemma euler_solution_pell
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 2 = y ^ 3 + 1) :
    ∃ a n : ℕ, y + 1 = 3 * (a : ℤ) ^ 2 ∧ pellY n + 1 = 2 * a ^ 2 := by
  obtain ⟨a, b, ha, hb, hya, hquad⟩ := euler_three_square_factors x y hx hy h
    (euler_three_dvd_y_add_one x y hx hy h)
  have hy' : y = 3 * a ^ 2 - 1 := by linarith
  have hb' : b ^ 2 = 3 * a ^ 4 - 3 * a ^ 2 + 1 := by
    rw [hy'] at hquad
    nlinarith only [hquad]
  have hPell : (2 * b) ^ 2 - 3 * (2 * a ^ 2 - 1) ^ 2 = 1 := by
    nlinarith only [hb']
  have hYpos : 0 ≤ 2 * a ^ 2 - 1 := by
    have h1 : 1 ≤ a := ha
    nlinarith
  obtain ⟨n, hXn, hYn⟩ := pell_complete_int (2 * b) (2 * a ^ 2 - 1)
    (by positivity) hYpos hPell
  refine ⟨a.natAbs, n, ?_, ?_⟩
  · simpa only [Int.natCast_natAbs, sq_abs] using hya
  · have he : (pellY n : ℤ) + 1 = 2 * (a.natAbs : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
      linarith only [hYn]
    exact_mod_cast he

end Catalan.Euler

end

section

namespace Catalan.Euler

lemma negative_pell_two_param (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 2 * x ^ 2 - y ^ 2 = 1) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 - 2 * b ^ 2 = 1 ∧
      (x = 2 * a ^ 2 - 1 + 2 * a * b ∨
       x = 2 * a ^ 2 - 1 - 2 * a * b) := by
  have hxpos : 0 < x := by nlinarith [sq_nonneg y]
  have hyodd : Odd y := by
    apply Int.odd_iff.mpr
    have hmod := congrArg (fun z : ℤ => z % 2) h
    have hcases : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hcases with heven | hodd
    · norm_num [pow_two, Int.sub_emod, Int.mul_emod, heven] at hmod
    · exact hodd
  obtain ⟨t, ht⟩ := hyodd
  have ht0 : 0 ≤ t := by omega
  have htriple : PythagoreanTriple t (t + 1) x := by
    change t * t + (t + 1) * (t + 1) = x * x
    rw [ht] at h
    nlinarith
  have hcop : Int.gcd t (t + 1) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    exact ⟨-1, 1, by ring⟩
  obtain ⟨m, n, hlegs, hsum, _, _⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨htriple, hcop⟩
  have hsum' : x = m ^ 2 + n ^ 2 := by
    rcases hsum with hsum | hsum
    · exact hsum
    · nlinarith [sq_nonneg m, sq_nonneg n]
  have hprod0 : 0 ≤ 2 * m * n := by
    rcases hlegs with hlegs | hlegs <;> omega
  have hprod : 2 * |m| * |n| = 2 * m * n := by
    calc
      2 * |m| * |n| = |2 * m * n| := by simp only [abs_mul]; norm_num
      _ = 2 * m * n := abs_of_nonneg hprod0
  have hsq : n ^ 2 ≤ m ^ 2 := by
    rcases hlegs with hlegs | hlegs <;> omega
  have habs : |n| ≤ |m| := sq_le_sq.mp hsq
  have hsumAbs : x = |m| ^ 2 + |n| ^ 2 := by simpa only [sq_abs] using hsum'
  rcases hlegs with hlegs | hlegs
  · have hdiff : 2 * |m| * |n| - (|m| ^ 2 - |n| ^ 2) = 1 := by
      rw [hprod, sq_abs, sq_abs]
      omega
    refine ⟨|m| + |n|, |m|, by positivity, abs_nonneg _, ?_, Or.inr ?_⟩
    · nlinarith
    · nlinarith
  · have hdiff : (|m| ^ 2 - |n| ^ 2) - 2 * |m| * |n| = 1 := by
      rw [hprod, sq_abs, sq_abs]
      omega
    refine ⟨|m| - |n|, |n|, sub_nonneg.mpr habs, abs_nonneg _, ?_, Or.inl ?_⟩
    · nlinarith
    · nlinarith

end Catalan.Euler

end

section

namespace Catalan.Euler

lemma quartic_pell_two (x y : ℤ) (h : x ^ 4 - 2 * y ^ 2 = 1) :
    (x = 1 ∨ x = -1) ∧ y = 0 := by
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hxodd : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hx4even : Even (x ^ 4) := by
      have he := Even.mul_left hxe (x ^ 3)
      simpa only [← pow_succ] using he
    have hxp : x ^ 4 = 1 + 2 * y ^ 2 := by linarith
    have h2even : Even (2 * y ^ 2) := by
      exact Even.mul_right (show Even (2 : ℤ) by norm_num) (y ^ 2)
    have hx4odd : Odd (x ^ 4) := by
      rw [hxp]
      simpa only [add_comm] using h2even.add_one
    exact odd_not_even (x ^ 4) hx4odd hx4even
  obtain ⟨m, hm⟩ := hxodd
  let k : ℤ := m * (m + 1)
  have hk : 0 ≤ k := by
    dsimp [k]
    by_cases hm0 : 0 ≤ m
    · exact mul_nonneg hm0 (by omega)
    · have hmle : m ≤ 0 := by omega
      have hm1le : m + 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos hmle hm1le
  have hx2 : x ^ 2 = 1 + 4 * k := by
    dsimp [k]
    rw [hm]
    ring
  have hx4 : x ^ 4 = (1 + 4 * k) ^ 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
  have hsq : (4 * k) * (2 * k + 1) = y ^ 2 := by
    nlinarith [h, hx4]
  have hgcd : (4 * k).gcd (2 * k + 1) = 1 := by
    rw [Int.gcd_eq_one_iff]
    intro c hc1 hc2
    have hc_two : c ∣ 2 := by
      have htmp := dvd_sub (dvd_mul_of_dvd_right hc2 2) hc1
      have htmp' : c ∣ (2 * (2 * k + 1) - 4 * k) := htmp
      convert htmp' using 1
      ring
    have htmp := dvd_sub hc2 (dvd_mul_of_dvd_right hc_two k)
    have htmp' : c ∣ ((2 * k + 1) - k * 2) := htmp
    convert htmp' using 1
    ring
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hgcd hsq
  · have h4k : 4 * k = a ^ 2 := ha
    have hfac : (x - a) * (x + a) = 1 := by
      calc
        (x - a) * (x + a) = x ^ 2 - a ^ 2 := by ring
        _ = 1 := by rw [hx2, h4k]; ring
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac) with hpos | hneg
    ·
      have hxval : x = 1 := by linarith [hpos.1, hpos.2]
      refine ⟨Or.inl hxval, ?_⟩
      rw [hxval] at h
      nlinarith
      
    · 
      have hxval : x = -1 := by linarith [hneg.1, hneg.2]
      refine ⟨Or.inr hxval, ?_⟩
      rw [hxval] at h
      nlinarith
  · have h4k_nonneg : 0 ≤ 4 * k := by positivity
    have ha0 : a = 0 := by nlinarith [ha, sq_nonneg a]
    have h4k : 4 * k = a ^ 2 := by nlinarith [ha, ha0]
    have hfac : (x - a) * (x + a) = 1 := by
      calc
        (x - a) * (x + a) = x ^ 2 - a ^ 2 := by ring
        _ = 1 := by rw [hx2, h4k]; ring
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac) with hpos | hneg
    · 
      have hxval : x = 1 := by linarith [hpos.1, hpos.2]
      refine ⟨Or.inl hxval, ?_⟩
      rw [hxval] at h
      nlinarith
      
    · 
      have hxval : x = -1 := by linarith [hneg.1, hneg.2]
      refine ⟨Or.inr hxval, ?_⟩
      rw [hxval] at h
      nlinarith

end Catalan.Euler

end

section

namespace Catalan.Euler

lemma quartic_pell_three (x y : ℤ) (h : x ^ 4 - 3 * y ^ 2 = 1) :
    (x = 1 ∨ x = -1) ∧ y = 0
 := by
  have hxcast : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
    simp only [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hycast : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by
    simp only [Int.natCast_natAbs, sq_abs]
  have hcomplete : (((x.natAbs ^ 2 : ℕ) : ℤ)) ^ 2 - 3 * (y.natAbs : ℤ) ^ 2 = 1 := by
    rw [hxcast, hycast]
    nlinarith only [h]
  obtain ⟨n, hnX, _⟩ := pell_complete (x.natAbs ^ 2) y.natAbs hcomplete
  have hX : (pellX n : ℤ) = x ^ 2 := by rw [← hnX, hxcast]
  have hnEven : Even n := by
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · obtain ⟨j, hj⟩ := ho
      have hh := hX
      rw [hj, pell_x_odd, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hh
      have hs := sq_sub_sq_eq_one x ((pellY j + pellY (j + 1) : ℕ) : ℤ)
        (by nlinarith only [hh])
      have hzero : pellY j + pellY (j + 1) = 0 := by exact_mod_cast hs.2
      have hpos := pell_y_pos (j + 1) (by omega)
      omega
  obtain ⟨k, hk⟩ := hnEven
  have hn2 : n = 2 * k := by omega
  have hdouble : (pellX (2 * k) : ℤ) + 1 = 2 * (pellX k : ℤ) ^ 2 := by
    exact_mod_cast pell_x_double k
  have hX2 : (pellX (2 * k) : ℤ) = x ^ 2 := by simpa only [hn2] using hX
  have hnegative : 2 * (pellX k : ℤ) ^ 2 - x ^ 2 = 1 := by
    nlinarith only [hdouble, hX2]
  have hkOdd : Odd (pellX k) := by
    have hmod : (2 : ZMod 4) * (pellX k : ZMod 4) ^ 2 - (x : ZMod 4) ^ 2 = 1 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        using congrArg (fun z : ℤ => (z : ZMod 4)) hnegative
    have hfinite : ∀ a b : ZMod 4, 2 * a ^ 2 - b ^ 2 = 1 → a.val % 2 = 1 := by decide
    have hv := hfinite (pellX k : ZMod 4) (x : ZMod 4) hmod
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at hv
    exact Nat.odd_iff.mpr hv
  obtain ⟨m, hm⟩ := (pell_x_odd_iff k).mp hkOdd
  have hk2 : k = 2 * m := by omega
  have hdoublem : (pellX k : ℤ) + 1 = 2 * (pellX m : ℤ) ^ 2 := by
    rw [hk2]
    exact_mod_cast pell_x_double m
  obtain ⟨a, b, ha, _, hab, hforms⟩ :=
    negative_pell_two_param (pellX k : ℤ) |x| (Int.natCast_nonneg _) (abs_nonneg _)
      (by simpa only [sq_abs] using hnegative)
  have hasq : ∃ A : ℤ, 0 ≤ A ∧ a = A ^ 2 := by
    rcases hforms with hplus | hminus
    · have hcop : IsCoprime a (a + b) := by
        refine ⟨a + 2 * b, -2 * b, ?_⟩
        nlinarith only [hab]
      have hprod : a * (a + b) = (pellX m : ℤ) ^ 2 := by
        nlinarith only [hplus, hdoublem]
      exact sq_of_nonneg_coprime_product a (a + b) (pellX m : ℤ) ha hcop hprod
    · have hcop : IsCoprime a (a - b) := by
        refine ⟨a - 2 * b, 2 * b, ?_⟩
        nlinarith only [hab]
      have hprod : a * (a - b) = (pellX m : ℤ) ^ 2 := by
        nlinarith only [hminus, hdoublem]
      exact sq_of_nonneg_coprime_product a (a - b) (pellX m : ℤ) ha hcop hprod
  obtain ⟨A, _, haA⟩ := hasq
  have hquartic : A ^ 4 - 2 * b ^ 2 = 1 := by
    rw [haA] at hab
    nlinarith only [hab]
  obtain ⟨hA, hb0⟩ := quartic_pell_two A b hquartic
  have ha1 : a = 1 := by
    rcases hA with hA | hA <;> simp only [hA] at haA <;> norm_num at haA ⊢ <;> exact haA
  have hXk : (pellX k : ℤ) = 1 := by
    rcases hforms with hplus | hminus
    · simpa [ha1, hb0] using hplus
    · simpa [ha1, hb0] using hminus
  have hx2 : x ^ 2 = 1 := by nlinarith only [hnegative, hXk]
  have hxpm := (sq_sub_sq_eq_one x 0 (by simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hx2)).1
  refine ⟨hxpm, ?_⟩
  nlinarith only [h, hx2, sq_nonneg y]

end Catalan.Euler

end

section

namespace Catalan.Euler

lemma pell_y_plus_one_twice_square_of_x_square_trivial
    (htriv : ∀ n a : ℕ, pellX n = a ^ 2 → n = 0)
    (n a : ℕ) (h : pellY n + 1 = 2 * a ^ 2) : n = 1 := by
  have hsquare (u v w : ℕ) (hc : u.Coprime v) (he : u * v = w ^ 2) :
      ∃ t : ℕ, u = t ^ 2 := by
    apply exists_eq_pow_of_mul_eq_pow ?_ he
    change IsUnit (Nat.gcd u v)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  have hnodd : Odd n := (pell_y_odd_iff n).mp (by
    apply Nat.odd_iff.mpr
    omega)
  obtain ⟨m, hm⟩ := hnodd
  have hn : n = 2 * m + 1 := by omega
  subst n
  have hprod : pellX m * pellY (m + 1) = a ^ 2 := by
    have hy := pell_y_odd m
    nlinarith only [hy, h]
  have hstep : pellY (m + 1) = pellX m + 2 * pellY m := by
    simpa only [pellY, pellX, Nat.mul_comm] using Pell.yn_succ (by decide : 1 < 2) m
  by_cases hXm : Odd (pellX m)
  · have hcop : (pellX m).Coprime (pellY (m + 1)) := by
      rw [hstep, Nat.coprime_self_add_right]
      exact hXm.coprime_two_right.mul_right (pell_xy_coprime m)
    obtain ⟨b, hb⟩ := hsquare (pellX m) (pellY (m + 1)) a hcop hprod
    have hm0 := htriv m b hb
    omega
  · have hXeven : Even (pellX m) := (Nat.even_or_odd _).resolve_right hXm
    obtain ⟨u, hu⟩ := hXeven
    have hXu : pellX m = 2 * u := by omega
    have hYnext : pellY (m + 1) = 2 * (u + pellY m) := by
      rw [hstep, hXu]
      ring
    have h4 : a ^ 2 = 4 * (u * (u + pellY m)) := by
      rw [← hprod, hXu, hYnext]
      ring
    have hadvd : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by
      rw [h4]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
    obtain ⟨c, hc⟩ := hadvd
    have hhalf : u * (u + pellY m) = c ^ 2 := by
      rw [hc] at h4
      nlinarith only [h4]
    have hcopUY : u.Coprime (pellY m) := by
      apply Nat.Coprime.of_dvd_left _ (pell_xy_coprime m)
      rw [hXu]
      exact dvd_mul_left u 2
    have hcopHalf : (u + pellY m).Coprime u :=
      (Nat.coprime_self_add_right.mpr hcopUY).symm
    obtain ⟨d, hd⟩ := hsquare (u + pellY m) u c hcopHalf (by
      simpa only [Nat.mul_comm] using hhalf)
    have hYsquare : pellY (m + 1) = 2 * d ^ 2 := by rw [hYnext, hd]
    have hmNotEven : ¬ Even m := fun he => hXm ((pell_x_odd_iff m).mpr he)
    have hmOdd : Odd m := (Nat.even_or_odd m).resolve_left hmNotEven
    obtain ⟨k, hk⟩ := hmOdd
    have hind : m + 1 = 2 * (k + 1) := by omega
    rw [hind, pell_y_double] at hYsquare
    have hprodK : pellX (k + 1) * pellY (k + 1) = d ^ 2 := by
      nlinarith only [hYsquare]
    obtain ⟨e, he⟩ := hsquare (pellX (k + 1)) (pellY (k + 1)) d
      (pell_xy_coprime (k + 1)) hprodK
    have hk0 := htriv (k + 1) e he
    omega

end Catalan.Euler

end

section

namespace Catalan.Euler

lemma pell_x_square_index_zero (n a : ℕ) (h : pellX n = a ^ 2) : n = 0 := by
  have hp := pell_identity n
  rw [h, Nat.cast_pow] at hp
  have hquartic : (a : ℤ) ^ 4 - 3 * (pellY n : ℤ) ^ 2 = 1 := by
    nlinarith only [hp]
  obtain ⟨ha, _⟩ := quartic_pell_three (a : ℤ) (pellY n : ℤ) hquartic
  have ha1 : a = 1 := by
    rcases ha with ha | ha <;> omega
  apply (pell_x_eq_one_iff n).mp
  simpa only [ha1, one_pow] using h

lemma pell_y_plus_one_twice_square (n a : ℕ)
    (h : pellY n + 1 = 2 * a ^ 2) : n = 1 :=
  pell_y_plus_one_twice_square_of_x_square_trivial pell_x_square_index_zero n a h

end Catalan.Euler

namespace Catalan

theorem euler_square_cube (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) :
    (x = 3 ∨ x = -3) ∧ y = 2 := by
  obtain ⟨a, n, hya, hn⟩ := Euler.euler_solution_pell x y hx hy h
  have hn1 := Euler.pell_y_plus_one_twice_square n a hn
  have hY1 : Euler.pellY 1 = 1 := by norm_num [Euler.pellY, Pell.yn_succ]
  rw [hn1, hY1] at hn
  have ha : a ^ 2 = 1 := by omega
  have haZ : (a : ℤ) ^ 2 = 1 := by exact_mod_cast ha
  have hy2 : y = 2 := by rw [haZ] at hya; omega
  refine ⟨?_, hy2⟩
  have hx9 : x ^ 2 = (3 : ℤ) ^ 2 := by norm_num [hy2] at h ⊢; exact h
  exact eq_or_eq_neg_of_sq_eq_sq x 3 hx9

end Catalan

end

section

namespace Catalan

theorem koChao_p_two (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : (x = 3 ∨ x = -3) ∧ y = 2 ∧ q = 3 := by
  have hq3 : q = 3 := by
    by_contra hq3
    have hq5 : 5 ≤ q := by
      have hqge := hq.two_le
      have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
      omega
    have hqx := KoChao.square_base_q_dvd_x q hq hq2 x y hx hy h
    have hxodd := (KoChao.square_base_positive_even q hq hq2 x y hx hy h).2.2
    obtain ⟨z, a, b, hz, ha, hb, _, hminus, hplus, hcop⟩ :=
      KoChao.square_base_oriented_factors q hq hq2 x y hx hy hxodd h
    have hqz : (q : ℤ) ∣ z := by
      rcases hz with hz | hz
      · simpa only [hz] using hqx
      · simpa only [hz, dvd_neg] using hqx
    have hqz3 := KoChao.oriented_second_congruence q hq hq5 z a b ha hb hminus hplus hcop
    exact hq3 (KoChao.prime_eq_three_of_two_congruences q hq z hqz hqz3)
  have heuler := euler_square_cube x y hx hy (by simpa only [hq3] using h)
  exact ⟨heuler.1, heuler.2, hq3⟩

end Catalan

end

section

namespace Catalan.Lebesgue

lemma lebesgue_solution_parity
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ)
    (h : x ^ p = y ^ 2 + 1) : Even y ∧ Odd x := by
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hy : Even y := by
    by_contra hye
    have hyodd : Odd y := (Int.even_or_odd y).resolve_left hye
    have hy2odd : Odd (y ^ 2) := by simpa only [pow_two] using hyodd.mul hyodd
    have hrhs : Even (y ^ 2 + 1) := hy2odd.add_one
    have hxpow : Even (x ^ p) := by
      rw [h]
      exact hrhs
    have hx_even : Even x := by
      by_contra hxe
      have hxodd : Odd x := (Int.even_or_odd x).resolve_left hxe
      exact odd_not_even (x ^ p) (hxodd.pow) hxpow
    obtain ⟨kx, hkx⟩ := hx_even
    obtain ⟨ky, hky⟩ := hyodd
    have hfour : (4 : ℤ) ∣ x ^ p := by
      refine ⟨x ^ (p - 2) * kx ^ 2, ?_⟩
      calc
        x ^ p = x ^ ((p - 2) + 2) :=
          congrArg (fun r : ℕ => x ^ r) (Nat.sub_add_cancel hpgt.le).symm
        _ = x ^ (p - 2) * x ^ 2 := pow_add x (p - 2) 2
        _ = 4 * (x ^ (p - 2) * kx ^ 2) := by rw [hkx]; ring
    obtain ⟨m, hm⟩ := hfour
    rw [h] at hm
    rw [hky] at hm
    have hmod : 4 * (ky ^ 2 + ky) + 2 = 4 * m := by
      nlinarith [hm]
    omega
  have hxpow : Odd (x ^ p) := by
    have hy2 : Even (y ^ 2) := by
      simpa only [pow_two] using hy.mul_left y
    rw [h]
    exact hy2.add_one
  have hx : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hpone : 1 ≤ p := hp.one_le
    have hxpow_even : Even (x ^ p) := by
      have he := Even.mul_left hxe (x ^ (p - 1))
      simpa only [← pow_succ, Nat.sub_add_cancel hpone] using he
    exact odd_not_even (x ^ p) hxpow hxpow_even
  exact ⟨hy, hx⟩

lemma gaussian_conjugate_coprime_of_even (y : ℤ) (hy : Even y) :
    IsCoprime (⟨1, y⟩ : GaussianInt) (⟨1, -y⟩ : GaussianInt) := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨⟨1, -k⟩, ⟨0, -k⟩, ?_⟩
  subst y
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  all_goals ring

lemma gaussian_unit_pow_four (u : GaussianIntˣ) : u ^ 4 = 1 := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).mpr u.isUnit
  have hre_bound : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have him_bound : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have hre : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
      (u : GaussianInt).re = 1 := by omega
  have him : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
      (u : GaussianInt).im = 1 := by omega
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rcases hre with hre | hre | hre <;> rcases him with him | him | him
  all_goals
    try
      rw [Zsqrtd.norm_def, hre, him] at hnorm
      norm_num at hnorm
  all_goals
    change ((⟨(u : GaussianInt).re, (u : GaussianInt).im⟩ : GaussianInt) ^ 4) = 1
    rw [hre, him]
    ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma gaussian_unit_pow_surjective (n : ℕ) (hn : Odd n)
    (u : GaussianIntˣ) : ∃ v : GaussianIntˣ, v ^ n = u := by
  have horder : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one
    (gaussian_unit_pow_four u)
  have hcop4 : n.Coprime 4 := by
    have hcop4' := Nat.Coprime.pow_right 2 hn.coprime_two_left.symm
    norm_num at hcop4'
    exact hcop4'
  have hcop : n.Coprime (orderOf u) := Nat.Coprime.of_dvd_right horder hcop4
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨u ^ m, ?_⟩
  calc
    (u ^ m) ^ n = u ^ (m * n) := (pow_mul u m n).symm
    _ = u ^ (n * m) := by rw [Nat.mul_comm]
    _ = (u ^ n) ^ m := pow_mul u n m
    _ = u := hm

end Catalan.Lebesgue

end

section

namespace Catalan.Lebesgue

lemma gaussian_re_dvd_re_pow_odd (z : GaussianInt) (n : ℕ) (hn : Odd n) :
    z.re ∣ (z ^ n).re
 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hrec : (z ^ (2 * (k + 1) + 1)).re =
          (z ^ (2 * k + 1)).re * (z.re ^ 2 - z.im ^ 2) -
            (z ^ (2 * k + 1)).im * (2 * z.re * z.im) := by
        rw [he, pow_add, pow_two]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      obtain ⟨t, ht⟩ := ih
      rw [hrec, ht]
      refine ⟨t * (z.re ^ 2 - z.im ^ 2) - 2 * (z ^ (2 * k + 1)).im * z.im, ?_⟩
      ring

lemma gaussian_re_pow_mod_four_of_even_im
    (z : GaussianInt) (hz : Even z.im) (n : ℕ) :
    (z ^ n).re ≡ z.re ^ n [ZMOD 4]
 := by
  have him (k : ℕ) : Even (z ^ k).im := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Zsqrtd.im_mul]
        exact (hz.mul_left _).add (ih.mul_right _)
  induction n with
  | zero => simp
  | succ n ih =>
      have hcross : (4 : ℤ) ∣ (z ^ n).im * z.im := by
        obtain ⟨r, hr⟩ := (even_iff_two_dvd.mp (him n))
        obtain ⟨s, hs⟩ := (even_iff_two_dvd.mp hz)
        refine ⟨r * s, ?_⟩
        rw [hr, hs]
        ring
      rw [Int.modEq_iff_dvd] at ih ⊢
      simp only [pow_succ, Zsqrtd.re_mul]
      have he : z.re ^ n * z.re -
          ((z ^ n).re * z.re + (-1) * (z ^ n).im * z.im) =
          (z.re ^ n - (z ^ n).re) * z.re + (z ^ n).im * z.im := by ring
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hcross

end Catalan.Lebesgue

end

section

namespace Catalan.Lebesgue

lemma gaussian_root_normalization
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (y : ℤ) (hy : Even y) (hy0 : y ≠ 0)
    (z : GaussianInt) (hz : z ^ p = (⟨1, y⟩ : GaussianInt)) :
    ∃ v : ℤ, Even v ∧ v ≠ 0 ∧ z = (⟨1, v⟩ : GaussianInt)
 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hdiv : z.re ∣ (1 : ℤ) := by
    simpa only [hz] using gaussian_re_dvd_re_pow_odd z p hpodd
  have hrepm : z.re = 1 ∨ z.re = -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdiv)
  have hre2 : z.re ^ 2 = 1 := by
    rcases hrepm with h | h <;> simp [h]
  have hnormpow : z.norm ^ p = 1 + y ^ 2 := by
    calc
      z.norm ^ p = (z ^ p).norm :=
        (map_pow (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) z p).symm
      _ = (⟨1, y⟩ : GaussianInt).norm := congrArg Zsqrtd.norm hz
      _ = 1 + y ^ 2 := by simp [Zsqrtd.norm_def, pow_two]
  have hnormodd : Odd z.norm := by
    apply (Int.odd_pow' hp.ne_zero).mp
    rw [hnormpow]
    exact (hy.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).one_add
  have hnorm : z.norm = 1 + z.im ^ 2 := by
    rw [Zsqrtd.norm_def]
    nlinarith only [hre2]
  have him2 : Even (z.im ^ 2) := by
    rw [hnorm] at hnormodd
    exact (Int.odd_add.mp hnormodd).mp odd_one
  have him : Even z.im := by
    by_contra h
    have ho : Odd z.im := Int.not_even_iff_odd.mp h
    exact (Int.not_even_iff_odd.mpr (ho.pow (n := 2))) him2
  have hre : z.re = 1 := by
    rcases hrepm with h | h
    · exact h
    · have hm := gaussian_re_pow_mod_four_of_even_im z him p
      rw [hz, h, hpodd.neg_one_pow] at hm
      norm_num [Int.ModEq] at hm
  refine ⟨z.im, him, ?_, ?_⟩
  · intro hi0
    have hz1 : z = 1 := by
      apply Zsqrtd.ext
      · exact hre
      · exact hi0
    rw [hz1, one_pow] at hz
    have hy1 := congrArg Zsqrtd.im hz
    exact hy0 (by simpa using hy1.symm)
  · exact Zsqrtd.ext hre rfl

end Catalan.Lebesgue

end

section

namespace Catalan.Lebesgue
open scoped BigOperators

private def gaussianRe : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma gaussian_imag_pow_even (v : ℤ) (j : ℕ) :
    (⟨0, v⟩ : GaussianInt) ^ (2 * j) = (((-1 : ℤ) ^ j * v ^ (2 * j) : ℤ) : GaussianInt) := by
  have hsq : (⟨0, v⟩ : GaussianInt) ^ 2 = ((-v ^ 2 : ℤ) : GaussianInt) := by
    ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [pow_mul, hsq, ← Int.cast_pow]
  congr 1
  rw [neg_pow, pow_mul]

lemma gaussian_imag_pow_odd_re (v : ℤ) (j : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, gaussian_imag_pow_even]
  simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]

lemma gaussian_imag_pow_re (v : ℤ) (k : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ k).re =
      if Even k then (-1 : ℤ) ^ (k / 2) * v ^ k else 0 := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, hj⟩ := he
    have hk : k = 2 * j := by omega
    rw [hk, gaussian_imag_pow_even, if_pos (even_two_mul j)]
    have hd : 2 * j / 2 = j := by omega
    simp only [Zsqrtd.re_intCast, hd]
  · obtain ⟨j, hj⟩ := ho
    have hk : k = 2 * j + 1 := by omega
    rw [hk, gaussian_imag_pow_odd_re, if_neg (by
      intro hEven
      obtain ⟨t, ht⟩ := hEven
      omega : ¬Even (2 * j + 1))]

lemma gaussian_re_binomial (v : ℤ) (p : ℕ) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ j ∈ Finset.range (p / 2 + 1), (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j) := by
  classical
  have hz : (⟨1, v⟩ : GaussianInt) = (⟨0, v⟩ : GaussianInt) + 1 := by ext <;> simp
  have hfull : ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ) := by
    change gaussianRe ((⟨1, v⟩ : GaussianInt) ^ p) = _
    rw [hz, add_pow, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (((⟨0, v⟩ : GaussianInt) ^ k * (1 : GaussianInt) ^ (p - k) * (p.choose k : GaussianInt))).re = _
    simp
  rw [hfull]
  have hfiltered :
      (∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ)) =
      ∑ k ∈ (Finset.range (p + 1)).filter Even,
        (-1 : ℤ) ^ (k / 2) * v ^ k * (p.choose k : ℤ) := by
    simp only [Finset.sum_filter, gaussian_imag_pow_re, ite_mul, zero_mul]
  rw [hfiltered]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, even_two_mul j⟩
  · intro i hi j hj hij
    omega
  · intro k hk
    obtain ⟨hklt, j, hj⟩ := Finset.mem_filter.mp hk
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_range] at hklt ⊢
      omega
    · omega
  · intro j _
    have hj : 2 * j / 2 = j := by omega
    rw [hj]
    ring

end Catalan.Lebesgue

end

section

namespace Catalan.Lebesgue

lemma lebesgue_even_term_order
    (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 2 ≤ j) (hjp : 2 * j ≤ p)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    emultiplicity (2 : ℤ) ((p.choose 2 : ℤ) * v ^ 2) <
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  have hj0 : j ≠ 0 := by omega
  have hjodd0 : 2 * j - 1 ≠ 0 := by omega
  have hchoose0 : p.choose 2 ≠ 0 := Nat.choose_ne_zero (le_trans (by decide : 2 ≤ 3) hp3)
  have hchoosej0 : p.choose (2 * j) ≠ 0 := Nat.choose_ne_zero hjp
  have hchooseTail0 : (p - 2).choose (2 * j - 2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hchoose2 : (2 * j).choose 2 = j * (2 * j - 1) := by
    rw [Nat.choose_two_right]
    calc
      2 * j * (2 * j - 1) / 2 = (j * (2 * j - 1) * 2) / 2 := by congr 1; ring
      _ = j * (2 * j - 1) := Nat.mul_div_cancel _ (by decide)
  have hbin : p.choose (2 * j) * (j * (2 * j - 1)) =
      p.choose 2 * (p - 2).choose (2 * j - 2) := by
    simpa only [hchoose2] using (Nat.choose_mul (n := p) (k := 2 * j) (s := 2) (by omega))
  have hodd : multiplicity 2 (2 * j - 1) = 0 :=
    multiplicity_eq_zero_of_not_dvd (by omega)
  have horder : multiplicity 2 (p.choose (2 * j)) + multiplicity 2 j =
      multiplicity 2 (p.choose 2) + multiplicity 2 ((p - 2).choose (2 * j - 2)) := by
    have hh := congrArg (multiplicity 2) hbin
    rw [Nat.multiplicity_mul hchoosej0 (mul_ne_zero hj0 hjodd0),
      Nat.multiplicity_mul hj0 hjodd0, hodd, add_zero,
      Nat.multiplicity_mul hchoose0 hchooseTail0] at hh
    exact hh
  have hjorder : multiplicity 2 j < 2 * j - 2 :=
    ((multiplicity_le_nat_log j).trans_lt (Nat.log_lt_self 2 hj0)).trans_le (by omega)
  have hvabs0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
  have hvorder : 1 ≤ multiplicity 2 v.natAbs :=
    one_le_multiplicity_of_dvd hvabs0 (even_iff_two_dvd.mp hv.natAbs)
  have hmain : multiplicity 2 (p.choose 2 * v.natAbs ^ 2) <
      multiplicity 2 (p.choose (2 * j) * v.natAbs ^ (2 * j)) := by
    rw [Nat.multiplicity_mul hchoose0 (pow_ne_zero _ hvabs0),
      Nat.multiplicity_mul hchoosej0 (pow_ne_zero _ hvabs0),
      Nat.multiplicity_pow, Nat.multiplicity_pow]
    have hjadd : (2 * j - 2) + 2 = 2 * j := by omega
    have hmul : 2 * j - 2 ≤ (2 * j - 2) * multiplicity 2 v.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * j - 2) hvorder
    have hdist : (2 * j - 2) * multiplicity 2 v.natAbs +
        2 * multiplicity 2 v.natAbs = 2 * j * multiplicity 2 v.natAbs := by
      rw [← Nat.add_mul, hjadd]
    omega
  have hA := Int.emultiplicity_natAbs 2 ((p.choose 2 : ℤ) * v ^ 2)
  have hB := Int.emultiplicity_natAbs 2 ((p.choose (2 * j) : ℤ) * v ^ (2 * j))
  norm_num only [Nat.cast_ofNat] at hA hB
  rw [← hA, ← hB]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  rw [← multiplicity_eq_emultiplicity (mul_ne_zero hchoose0 (pow_ne_zero _ hvabs0)),
    ← multiplicity_eq_emultiplicity (mul_ne_zero hchoosej0 (pow_ne_zero _ hvabs0))]
  exact_mod_cast hmain

lemma int_sum_ne_zero_of_unique_min_order
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ι → ℤ) (hfi : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i →
      emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) :
    ∑ j ∈ s, f j ≠ 0 := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : emultiplicity (2 : ℤ) (f i) < ⊤ :=
    emultiplicity_lt_top.mpr (padicValRat.finite_int_prime_iff.mpr hfi)
  have hsum : ∀ t : Finset ι,
      (∀ j ∈ t, emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) →
        emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (∑ j ∈ t, f j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.sum_empty, emultiplicity_zero] using hfin
    | @insert j t hjt ih =>
      intro ht
      rw [Finset.sum_insert hjt]
      apply lt_of_lt_of_le _ min_le_emultiplicity_add
      apply lt_min
      · exact ht j (Finset.mem_insert_self _ _)
      · exact ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
  have htail := hsum (s.erase i) (fun j hj =>
    hmin j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  have heq : emultiplicity (2 : ℤ) (∑ j ∈ s, f j) = emultiplicity (2 : ℤ) (f i) := by
    rw [← Finset.sum_erase_add _ _ hi]
    exact emultiplicity_add_of_gt htail
  intro hz
  rw [hz, emultiplicity_zero] at heq
  exact (ne_of_lt hfin) heq.symm

end Catalan.Lebesgue

end

section

namespace Catalan.Lebesgue
open scoped BigOperators

lemma gaussian_even_imag_real_ne_one
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re ≠ 1 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let f : ℕ → ℤ := fun j => (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j)
  let s := (Finset.range (p / 2 + 1)).erase 0
  have h1s : 1 ∈ s := by
    simp only [s, Finset.mem_erase, Finset.mem_range]
    omega
  have hf1 : f 1 ≠ 0 := by
    change (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * v ^ (2 * 1) ≠ 0
    norm_num only [pow_one, mul_one, neg_one_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hp.two_le)))
      (pow_ne_zero 2 hv0)
  have h2prime : Prime (2 : ℤ) := by norm_num
  have horder (j : ℕ) : emultiplicity (2 : ℤ) (f j) =
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
    dsimp only [f]
    rw [mul_assoc, emultiplicity_mul h2prime,
      emultiplicity_of_isUnit_right h2prime.not_isUnit (isUnit_one.neg.pow j), zero_add]
  have hmin : ∀ j ∈ s, j ≠ 1 → emultiplicity (2 : ℤ) (f 1) < emultiplicity (2 : ℤ) (f j) := by
    intro j hj hj1
    have hj' := Finset.mem_erase.mp hj
    have hjlt := Finset.mem_range.mp hj'.2
    have hj2 : 2 ≤ j := by omega
    have hjp : 2 * j ≤ p := by omega
    rw [horder 1, horder j]
    simpa only [mul_one] using lebesgue_even_term_order p j hp hp2 hj2 hjp v hv hv0
  have hnonzero := int_sum_ne_zero_of_unique_min_order s 1 h1s f hf1 hmin
  intro heq
  have hsum : (∑ j ∈ Finset.range (p / 2 + 1), f j) = 1 :=
    (gaussian_re_binomial v p).symm.trans heq
  have hsplit := Finset.sum_erase_add (s := Finset.range (p / 2 + 1)) (f := f)
    (show 0 ∈ Finset.range (p / 2 + 1) by simp)
  have hf0 : f 0 = 1 := by simp [f]
  change (∑ j ∈ s, f j) + f 0 = _ at hsplit
  rw [hf0, hsum] at hsplit
  exact hnonzero (by omega)

end Catalan.Lebesgue

end

section

namespace Catalan.Lebesgue

lemma exists_gaussian_root_of_solution
    (p : ℕ) (hp : Odd p) (x y : ℤ) (hy : Even y)
    (h : x ^ p = y ^ 2 + 1) :
    ∃ z : GaussianInt, z ^ p = (⟨1, y⟩ : GaussianInt) := by
  have hprod : (⟨1, y⟩ : GaussianInt) * (⟨1, -y⟩ : GaussianInt) = (x : GaussianInt) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (gaussian_conjugate_coprime_of_even y hy) hprod
  obtain ⟨w, hw⟩ := gaussian_unit_pow_surjective p hp u
  refine ⟨z * (w : GaussianInt), ?_⟩
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hw, hu]

end Catalan.Lebesgue

namespace Catalan

theorem lebesgue_q_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ y ^ 2 + 1 := by
  intro h
  obtain ⟨hyeven, _⟩ := Lebesgue.lebesgue_solution_parity p hp hp2 x y h
  obtain ⟨z, hz⟩ := Lebesgue.exists_gaussian_root_of_solution p (hp.odd_of_ne_two hp2) x y hyeven h
  obtain ⟨v, hv, hv0, hshape⟩ := Lebesgue.gaussian_root_normalization p hp hp2 y hyeven hy z hz
  apply Lebesgue.gaussian_even_imag_real_ne_one p hp hp2 v hv hv0
  have hre := congrArg Zsqrtd.re hz
  simpa only [hshape] using hre

end Catalan

end

namespace TijdemanReduction

abbrev Quadruple := ℕ × ℕ × ℕ × ℕ

def Solutions : Set Quadruple :=
  {t | t.1 ≥ 2 ∧ t.2.1 ≥ 2 ∧ t.2.2.1 ≥ 2 ∧ t.2.2.2 ≥ 2 ∧
    (t.1 : ℤ) ^ t.2.2.1 - (t.2.1 : ℤ) ^ t.2.2.2 = 1}

def PrimeExponentSolutions : Set Quadruple :=
  {t | t ∈ Solutions ∧ t.2.2.1.Prime ∧ t.2.2.2.Prime}

private theorem le_positive_pow {x r : ℕ} (hx : 2 ≤ x) (hr : 1 ≤ r) : x ≤ x ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hpow : 1 ≤ x ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  simpa only [pow_succ, one_mul] using Nat.mul_le_mul_right x hpow

private theorem exponent_le_pow {x : ℕ} (hx : 2 ≤ x) (r : ℕ) : r ≤ x ^ r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hpow : 1 ≤ x ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    calc
      k + 1 ≤ x ^ k + x ^ k := by omega
      _ = x ^ k * 2 := by omega
      _ ≤ x ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hx

theorem finite_of_prime_exponent_finiteness (hFinite : PrimeExponentSolutions.Finite) :
    Solutions.Finite := by
  let height : Quadruple → ℕ := fun t => max t.1 (max t.2.1 (max t.2.2.1 t.2.2.2))
  obtain ⟨M, hM⟩ := (hFinite.image height).bddAbove
  let box : Finset Quadruple :=
    Finset.Iic (M * M) ×ˢ (Finset.Iic (M * M) ×ˢ (Finset.Iic (M * M) ×ˢ Finset.Iic (M * M)))
  apply box.finite_toSet.subset
  rintro ⟨x, y, a, b⟩ ⟨hx, hy, ha, hb, heq⟩
  dsimp only at hx hy ha hb heq
  obtain ⟨p, hp, ⟨r, hr⟩⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨q, hq, ⟨s, hs⟩⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hrPos : 1 ≤ r := by
    by_contra h
    have hz : r = 0 := by omega
    rw [hz, Nat.mul_zero] at hr
    omega
  have hsPos : 1 ≤ s := by
    by_contra h
    have hz : s = 0 := by omega
    rw [hz, Nat.mul_zero] at hs
    omega
  have hxu := le_positive_pow hx hrPos
  have hyv := le_positive_pow hy hsPos
  have hReduced : (x ^ r, y ^ s, p, q) ∈ PrimeExponentSolutions := by
    refine ⟨⟨hx.trans hxu, hy.trans hyv, hp.two_le, hq.two_le, ?_⟩, hp, hq⟩
    push_cast
    rwa [← pow_mul, ← pow_mul, Nat.mul_comm r p, Nat.mul_comm s q, ← hr, ← hs]
  have hBound := hM (show height (x ^ r, y ^ s, p, q) ∈ height '' PrimeExponentSolutions from
    ⟨(x ^ r, y ^ s, p, q), hReduced, rfl⟩)
  change max (x ^ r) (max (y ^ s) (max p q)) ≤ M at hBound
  have hX : x ^ r ≤ M := by omega
  have hY : y ^ s ≤ M := by omega
  have hP : p ≤ M := by omega
  have hQ : q ≤ M := by omega
  have hR : r ≤ M := (exponent_le_pow hx r).trans hX
  have hS : s ≤ M := (exponent_le_pow hy s).trans hY
  have hMPos : 1 ≤ M := (by decide : 1 ≤ 2).trans (hp.two_le.trans hP)
  have hSquare : M ≤ M * M := by
    simpa only [mul_one] using Nat.mul_le_mul_left M hMPos
  change (x, y, a, b) ∈ box
  simp only [box, Finset.mem_product, Finset.mem_Iic]
  refine ⟨hxu.trans (hX.trans hSquare), hyv.trans (hY.trans hSquare), ?_, ?_⟩
  · rw [hr]
    exact Nat.mul_le_mul hP hR
  · rw [hs]
    exact Nat.mul_le_mul hQ hS

theorem finite_of_integer_classification
    (hClassify : ∀ (x y : ℤ) (a b : ℕ), 1 < a → 1 < b → 1 < x → 1 < y →
      x ^ a = y ^ b + 1 → a = 2 ∧ b = 3 ∧ x = 3 ∧ y = 2) :
    Solutions.Finite := by
  refine (Set.finite_singleton ((3, 2, 2, 3) : Quadruple)).subset ?_
  rintro ⟨x, y, a, b⟩ ⟨hx, hy, ha, hb, heq⟩
  dsimp only at hx hy ha hb heq
  obtain ⟨rfl, rfl, hX, hY⟩ :=
    hClassify x y a b (by omega) (by omega) (by exact_mod_cast hx)
      (by exact_mod_cast hy) (by omega)
  have hx' : x = 3 := by exact_mod_cast hX
  have hy' : y = 2 := by exact_mod_cast hY
  simp [hx', hy']

end TijdemanReduction

namespace TijdemanReduction

theorem prime_quadratic_classification (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hTwo : p = 2 ∨ q = 2)
    (x y : ℤ) (hx : 1 < x) (hy : 1 < y) (h : x ^ p = y ^ q + 1) :
    p = 2 ∧ q = 3 ∧ x = 3 ∧ y = 2 := by
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  by_cases hp2 : p = 2
  · subst p
    by_cases hq2 : q = 2
    · subst q
      have hyzero := (Catalan.Euler.sq_sub_sq_eq_one x y (by omega)).2
      omega
    · obtain ⟨hxs, hy2, hq3⟩ := Catalan.koChao_p_two q hq hq2 x y hx0 hy0 h
      rcases hxs with hx3 | hxm3
      · exact ⟨rfl, hq3, hx3, hy2⟩
      · omega
  · have hq2 := hTwo.resolve_left hp2
    subst q
    exact False.elim (Catalan.lebesgue_q_two p hp hp2 x y hx0 hy0 h)

private theorem equal_exponents_impossible {x y e : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (he : 2 ≤ e) :
    (x : ℤ) ^ e - (y : ℤ) ^ e ≠ 1 := by
  intro h
  have hxy : (y : ℤ) < (x : ℤ) := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ (show 0 ≤ (x : ℤ) by positivity) hle e
    omega
  have hfactor : 2 ≤ ((x : ℤ) - y) * ((x : ℤ) + y) := by
    calc
      2 ≤ (x : ℤ) + y := by omega
      _ = 1 * ((x : ℤ) + y) := by ring
      _ ≤ ((x : ℤ) - y) * ((x : ℤ) + y) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hsq : (y : ℤ) ^ 2 + 2 ≤ (x : ℤ) ^ 2 := by nlinarith only [hfactor]
  let k := e - 2
  have hk : 2 + k = e := by dsimp [k]; omega
  have hPow := pow_le_pow_left₀ (show 0 ≤ (y : ℤ) by positivity) hxy.le k
  have hOne : (1 : ℤ) ≤ (y : ℤ) ^ k := one_le_pow₀ (by omega)
  have hmul := mul_le_mul hsq hPow (by positivity : 0 ≤ (y : ℤ) ^ k)
    (by positivity : 0 ≤ (x : ℤ) ^ 2)
  have hEq : (x : ℤ) ^ 2 * (x : ℤ) ^ k - (y : ℤ) ^ 2 * (y : ℤ) ^ k = 1 := by
    simpa only [← pow_add, hk] using h
  nlinarith only [hmul, hEq, hOne]

def DistinctOddPrimeExponentSolutions : Set Quadruple :=
  {t | t ∈ PrimeExponentSolutions ∧ t.2.2.1 ≠ 2 ∧ t.2.2.2 ≠ 2 ∧ t.2.2.1 ≠ t.2.2.2}

theorem finite_of_distinct_odd_prime_exponent_finiteness
    (hFinite : DistinctOddPrimeExponentSolutions.Finite) :
    Solutions.Finite := by
  apply finite_of_prime_exponent_finiteness
  refine (hFinite.union (Set.finite_singleton ((3, 2, 2, 3) : Quadruple))).subset ?_
  rintro ⟨x, y, p, q⟩ ⟨hs, hp, hq⟩
  by_cases ht : p = 2 ∨ q = 2
  · obtain ⟨hx, hy, _, _, hEq⟩ := hs
    dsimp only at hx hy hEq hp hq
    have hxInt : (1 : ℤ) < (x : ℤ) := by exact_mod_cast hx
    have hyInt : (1 : ℤ) < (y : ℤ) := by exact_mod_cast hy
    obtain ⟨rfl, rfl, hX, hY⟩ :=
      prime_quadratic_classification p q hp hq ht x y hxInt hyInt (by omega)
    have hX' : x = 3 := by exact_mod_cast hX
    have hY' : y = 2 := by exact_mod_cast hY
    exact Or.inr (by simp [hX', hY'])
  · have hne : p ≠ q := by
      intro h
      subst q
      exact equal_exponents_impossible hs.1 hs.2.1 hp.two_le hs.2.2.2.2
    exact Or.inl ⟨⟨hs, hp, hq⟩, fun h => ht (Or.inl h), fun h => ht (Or.inr h), hne⟩

end TijdemanReduction
