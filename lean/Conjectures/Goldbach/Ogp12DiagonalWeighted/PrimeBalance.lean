import Conjectures.Goldbach.Ogp12DiagonalWeighted.Core
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CosetLograngeAp

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter Topology OAI.LargePrimeGaps
noncomputable section

def quadChar (a b n : ℕ) : ℤ :=
  if n.Coprime (4 * a * b) then jacobiSym (-(a * b : ℤ)) n else 0

lemma quadChar_values (a b n : ℕ) :
    quadChar a b n = 0 ∨ quadChar a b n = 1 ∨ quadChar a b n = -1 := by
  unfold quadChar
  split_ifs
  · exact jacobiSym.trichotomy _ _
  · exact Or.inl rfl

lemma abs_quadChar_le_one (a b n : ℕ) : |(quadChar a b n : ℝ)| ≤ 1 := by
  rcases quadChar_values a b n with h | h | h <;> rw [h] <;> norm_num

lemma quadChar_mul (a b m n : ℕ) :
    quadChar a b (m * n) = quadChar a b m * quadChar a b n := by
  unfold quadChar
  simp only [Nat.coprime_mul_iff_left]
  by_cases hm : m.Coprime (4 * a * b)
  · by_cases hn : n.Coprime (4 * a * b)
    · rw [ite_eq_left ⟨hm, hn⟩, ite_eq_left hm, ite_eq_left hn]
      have h4 : 4 ∣ 4 * a * b := dvd_mul_of_dvd_left (dvd_mul_right 4 a) b
      have : NeZero m := ⟨by intro hm0; rw [hm0, Nat.coprime_zero_left] at hm; rw [hm] at h4; omega⟩
      have : NeZero n := ⟨by intro hn0; rw [hn0, Nat.coprime_zero_left] at hn; rw [hn] at h4; omega⟩
      exact jacobiSym.mul_right _ _ _
    · simp [hn]
  · simp [hm]

lemma quadChar_eq_zero_of_not_coprime {a b n : ℕ} (h : ¬ n.Coprime (4 * a * b)) :
    quadChar a b n = 0 := ite_eq_right h

lemma quadChar_prime {a b p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    quadChar a b p = legendreSym p (-(a * b : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hcop : p.Coprime (4 * a * b) := by
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
    · have h2p : p.Coprime 2 := (hp.coprime_iff_not_dvd).mpr (by
        intro hd
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
      simpa [show (4 : ℕ) = 2 * 2 by rfl] using h2p.mul_right h2p
    · exact hp.coprime_iff_not_dvd.mpr ha
    · exact hp.coprime_iff_not_dvd.mpr hb
  rw [quadChar, ite_eq_left hcop]
  simp [jacobiSym, Nat.primeFactorsList_prime hp]

private lemma odd_of_coprime_four_mul {a b n : ℕ} (h : n.Coprime (4 * a * b)) : Odd n := by
  have h2 : n.Coprime 2 := h.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) a) b)
  exact Nat.coprime_two_right.mp h2

private lemma jacobiSym_neg_mul_decomp {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hn : Odd n) :
    let D := a * b
    let k := D.factorization 2
    let d := D / 2 ^ k
    jacobiSym (-(a * b : ℤ)) n =
      ZMod.χ₄ n * (ZMod.χ₈ n) ^ k * (-1 : ℤ) ^ (d / 2 * (n / 2)) * jacobiSym (n : ℤ) d := by
  intro D k d
  have hD0 : D ≠ 0 := Nat.mul_ne_zero ha.ne' hb.ne'
  have hD : 2 ^ k * d = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]
    have hnd : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two hD0
    omega
  have hcast : (-(a * b : ℤ)) = (-1 : ℤ) * ((2 : ℤ) ^ k * (d : ℤ)) := by
    have : (a * b : ℤ) = (D : ℤ) := by push_cast [D]; rfl
    rw [this, ← hD]; push_cast; ring
  rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.at_neg_one hn, jacobiSym.at_two hn,
    jacobiSym.quadratic_reciprocity hd_odd hn]
  ring

lemma quadChar_periodic {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {m n : ℕ}
    (h : m % (4 * a * b) = n % (4 * a * b)) :
    quadChar a b m = quadChar a b n := by
  have hmod : Nat.ModEq (4 * a * b) m n := h
  have hcop : m.Coprime (4 * a * b) ↔ n.Coprime (4 * a * b) := by
    simp only [Nat.Coprime, hmod.gcd_eq]
  unfold quadChar
  by_cases hm : m.Coprime (4 * a * b)
  · have hn : n.Coprime (4 * a * b) := hcop.mp hm
    rw [ite_eq_left hm, ite_eq_left hn]
    have hm_odd : Odd m := odd_of_coprime_four_mul hm
    have hn_odd : Odd n := odd_of_coprime_four_mul hn
    rw [jacobiSym_neg_mul_decomp ha hb m hm_odd, jacobiSym_neg_mul_decomp ha hb n hn_odd]
    set D := a * b
    set k := D.factorization 2
    set d := D / 2 ^ k
    have h4 : m % 4 = n % 4 := hmod.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 4 a) b)
    have h2 : m % 2 = n % 2 := by omega
    have hχ4 : ZMod.χ₄ m = ZMod.χ₄ n := by
      simp only [ZMod.χ₄_nat_eq_if_mod_four, h4, h2]
    have hχ8k : (ZMod.χ₈ m) ^ k = (ZMod.χ₈ n) ^ k := by
      by_cases hk : k = 0
      · simp [hk]
      · have h2D : 2 ∣ D := by
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
          exact (pow_one 2 ▸ Nat.pow_dvd_pow 2 hk1).trans (Nat.ordProj_dvd D 2)
        have h8M : 8 ∣ 4 * a * b := by
          obtain ⟨t, ht⟩ := h2D
          refine ⟨t, ?_⟩
          have : 4 * a * b = 4 * D := by ring
          omega
        have h8 : m % 8 = n % 8 := hmod.of_dvd h8M
        have hz : (m : ZMod 8) = (n : ZMod 8) := (ZMod.natCast_eq_natCast_iff' m n 8).mpr h8
        rw [hz]
    have hsign : (-1 : ℤ) ^ (d / 2 * (m / 2)) = (-1 : ℤ) ^ (d / 2 * (n / 2)) := by
      have hm2 : (m / 2) % 2 = (n / 2) % 2 := by omega
      have hpar : (d / 2 * (m / 2)) % 2 = (d / 2 * (n / 2)) % 2 := by
        rw [Nat.mul_mod, hm2, ← Nat.mul_mod]
      rw [← Nat.div_add_mod (d / 2 * (m / 2)) 2, ← Nat.div_add_mod (d / 2 * (n / 2)) 2, hpar]
      simp [pow_add, pow_mul]
    have hd_dvd : d ∣ 4 * a * b :=
      (Nat.ordCompl_dvd D 2).trans (by rw [mul_assoc]; exact dvd_mul_left D 4)
    have hd_mod : (m : ℤ) % (d : ℤ) = (n : ℤ) % (d : ℤ) := by
      exact_mod_cast hmod.of_dvd hd_dvd
    have hjac : jacobiSym (m : ℤ) d = jacobiSym (n : ℤ) d := by
      rw [jacobiSym.mod_left (m : ℤ) d, jacobiSym.mod_left (n : ℤ) d, hd_mod]
    rw [hχ4, hχ8k, hsign, hjac]
  · rw [ite_eq_right hm, ite_eq_right (mt hcop.mpr hm)]

private lemma exists_odd_factorization_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ Odd (d.factorization q) := by
  by_contra hall
  push Not at hall
  have heven : ∀ q : ℕ, Even (d.factorization q) := by
    intro q
    by_cases hq : q.Prime
    · exact hall q hq
    · simp [Nat.factorization_eq_zero_of_not_prime d hq]
  have hd0 : d ≠ 0 := by omega
  let s := ∏ q ∈ d.primeFactors, q ^ (d.factorization q / 2)
  have hs : s ^ 2 = d := by
    calc
      s ^ 2 = ∏ q ∈ d.primeFactors, (q ^ (d.factorization q / 2)) ^ 2 := by
        rw [Finset.prod_pow]
      _ = ∏ q ∈ d.primeFactors, q ^ (d.factorization q) := by
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [← pow_mul]
        obtain ⟨t, ht⟩ := heven q
        congr 1
        omega
      _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
  have hodd : s % 2 = 1 := by
    have : s ^ 2 % 2 = 1 := by rw [hs]; omega
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · have : s ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, h]
      omega
    · exact h
  have hsq : s ^ 2 % 4 = 1 := by
    have : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rcases this with h | h <;> rw [pow_two, Nat.mul_mod, h]
  omega

private lemma exists_legendreSym_eq_neg_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    ∃ r : ℕ, legendreSym q r = -1 := by
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  refine ⟨x.val, ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0
    apply hx
    exact ⟨0, by simp [h0]⟩
  simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val, quadraticChar_apply,
    quadraticCharFun, ite_eq_right hx0, ite_eq_right hx]

lemma exists_quadChar_eq_neg_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ u : ℕ, u.Coprime (4 * a * b) ∧ quadChar a b u = -1 := by
  set D := a * b
  have hD0 : D ≠ 0 := Nat.mul_ne_zero ha.ne' hb.ne'
  set k := D.factorization 2
  set d := D / 2 ^ k
  have hDd : 2 ^ k * d = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have hd_ndvd : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two hD0
  have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
  have hcop8d : Nat.Coprime 8 d := by
    have h2d : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hd_ndvd
    simpa [show (8 : ℕ) = 2 ^ 3 by rfl] using h2d.pow_left 3
  have hcopM (u : ℕ) (hu2 : Odd u) (hud : u.Coprime d) : u.Coprime (4 * a * b) := by
    have hM : 4 * a * b = 2 ^ (k + 2) * d := by
      rw [mul_assoc, show a * b = D from rfl, ← hDd, pow_add]; ring
    rw [hM]
    refine Nat.Coprime.mul_right ?_ hud
    exact (Nat.coprime_two_right.mpr hu2).pow_right (k + 2)
  have hd_mod4 : d % 4 = 1 ∨ d % 4 = 3 := by
    rw [Nat.odd_iff] at hd_odd; omega
  rcases hd_mod4 with hd1 | hd3
  · let u := (Nat.chineseRemainder hcop8d 7 1).val
    have hu8 : u % 8 = 7 := (Nat.chineseRemainder hcop8d 7 1).property.1
    have hud : Nat.ModEq d u 1 := (Nat.chineseRemainder hcop8d 7 1).property.2
    have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
    have hu_cop_d : u.Coprime d := by
      rw [Nat.Coprime, hud.gcd_eq]; simp
    have huM : u.Coprime (4 * a * b) := hcopM u hu_odd hu_cop_d
    refine ⟨u, huM, ?_⟩
    rw [quadChar, ite_eq_left huM, jacobiSym_neg_mul_decomp ha hb u hu_odd]
    have hχ4 : ZMod.χ₄ u = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have h2 : u % 2 = 1 := by omega
      have h4 : u % 4 = 3 := by omega
      simp [h2, h4]
    have hχ8 : ZMod.χ₈ u = 1 := by
      have hz : (u : ZMod 8) = (7 : ZMod 8) := (ZMod.natCast_eq_natCast_iff' u 7 8).mpr hu8
      rw [hz]; decide
    have hsign : (-1 : ℤ) ^ (d / 2 * (u / 2)) = 1 := by
      have hev : Even (d / 2) := ⟨d / 4, by omega⟩
      exact (hev.mul_right (u / 2)).neg_one_pow
    have hjac : jacobiSym (u : ℤ) d = 1 := by
      rw [jacobiSym.mod_left (u : ℤ) d]
      have hmod : (u : ℤ) % (d : ℤ) = (1 : ℤ) % (d : ℤ) := by exact_mod_cast hud
      rw [hmod, ← jacobiSym.mod_left (1 : ℤ) d, jacobiSym.one_left]
    rw [hχ4, hχ8, one_pow, hsign, hjac]; ring
  · by_cases hk : Odd k
    · let u := (Nat.chineseRemainder hcop8d 5 1).val
      have hu8 : u % 8 = 5 := (Nat.chineseRemainder hcop8d 5 1).property.1
      have hud : Nat.ModEq d u 1 := (Nat.chineseRemainder hcop8d 5 1).property.2
      have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
      have hu_cop_d : u.Coprime d := by
        rw [Nat.Coprime, hud.gcd_eq]; simp
      have huM : u.Coprime (4 * a * b) := hcopM u hu_odd hu_cop_d
      refine ⟨u, huM, ?_⟩
      rw [quadChar, ite_eq_left huM, jacobiSym_neg_mul_decomp ha hb u hu_odd]
      have hχ4 : ZMod.χ₄ u = 1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        have h2 : u % 2 = 1 := by omega
        have h4 : u % 4 = 1 := by omega
        simp [h2, h4]
      have hχ8 : ZMod.χ₈ u = -1 := by
        have hz : (u : ZMod 8) = (5 : ZMod 8) := (ZMod.natCast_eq_natCast_iff' u 5 8).mpr hu8
        rw [hz]; decide
      have hsign : (-1 : ℤ) ^ (d / 2 * (u / 2)) = 1 := by
        have hev : Even (u / 2) := ⟨u / 4, by omega⟩
        exact (hev.mul_left (d / 2)).neg_one_pow
      have hjac : jacobiSym (u : ℤ) d = 1 := by
        rw [jacobiSym.mod_left (u : ℤ) d]
        have hmod : (u : ℤ) % (d : ℤ) = (1 : ℤ) % (d : ℤ) := by exact_mod_cast hud
        rw [hmod, ← jacobiSym.mod_left (1 : ℤ) d, jacobiSym.one_left]
      rw [hχ4, hχ8, hk.neg_one_pow, hsign, hjac]; ring
    · obtain ⟨q, hq, hqe_odd⟩ := exists_odd_factorization_of_mod_four_eq_three hd3
      have : Fact q.Prime := ⟨hq⟩
      set e := d.factorization q
      set d' := d / q ^ e
      have hdq : q ^ e * d' = d := Nat.ordProj_mul_ordCompl_eq_self d q
      have hd0 : d ≠ 0 := by omega
      have hq_ndvd_d' : ¬ q ∣ d' := Nat.not_dvd_ordCompl hq hd0
      have hq_ne2 : q ≠ 2 := by
        intro hq2
        have hqd : q ∣ d := by
          have he1 : 1 ≤ e := by
            obtain ⟨t, ht⟩ := hqe_odd; omega
          exact (pow_one q ▸ Nat.pow_dvd_pow q he1).trans (Nat.ordProj_dvd d q)
        exact hd_ndvd (hq2 ▸ hqd)
      obtain ⟨r, hr⟩ := exists_legendreSym_eq_neg_one (q := q) hq_ne2
      have hcop_8d'_q : Nat.Coprime (8 * d') q := by
        refine Nat.Coprime.mul_left ?_ (hq.coprime_iff_not_dvd.mpr hq_ndvd_d').symm
        have h2q : Nat.Coprime 2 q := by
          rw [Nat.coprime_comm]
          exact hq.coprime_iff_not_dvd.mpr (fun hd2 => hq_ne2
            ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))
        simpa [show (8 : ℕ) = 2 ^ 3 by rfl] using h2q.pow_left 3
      let u := (Nat.chineseRemainder hcop_8d'_q 1 r).val
      have hu8d' : Nat.ModEq (8 * d') u 1 := (Nat.chineseRemainder hcop_8d'_q 1 r).property.1
      have huq : Nat.ModEq q u r := (Nat.chineseRemainder hcop_8d'_q 1 r).property.2
      have hu8 : u % 8 = 1 := hu8d'.of_dvd (dvd_mul_right 8 d')
      have hud' : Nat.ModEq d' u 1 := hu8d'.of_dvd (dvd_mul_left d' 8)
      have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
      have hr_ndvd : ¬ q ∣ r := by
        intro hd
        have h0 : legendreSym q r = 0 := by
          rw [legendreSym.eq_zero_iff]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r : ℤ) q).mpr (by exact_mod_cast hd)
        omega
      have hu_cop_q : u.Coprime q := by
        rw [Nat.Coprime, huq.gcd_eq]
        exact (hq.coprime_iff_not_dvd.mpr hr_ndvd).symm
      have hu_cop_d' : u.Coprime d' := by
        rw [Nat.Coprime, hud'.gcd_eq]
        simp
      have hu_cop_d : u.Coprime d := by
        rw [← hdq]
        exact (hu_cop_q.pow_right e).mul_right hu_cop_d'
      have huM : u.Coprime (4 * a * b) := hcopM u hu_odd hu_cop_d
      refine ⟨u, huM, ?_⟩
      rw [quadChar, ite_eq_left huM, jacobiSym_neg_mul_decomp ha hb u hu_odd]
      have hχ4 : ZMod.χ₄ u = 1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        have h2 : u % 2 = 1 := by omega
        have h4 : u % 4 = 1 := by omega
        simp [h2, h4]
      have hχ8 : ZMod.χ₈ u = 1 := by
        have hz : (u : ZMod 8) = (1 : ZMod 8) := (ZMod.natCast_eq_natCast_iff' u 1 8).mpr hu8
        rw [hz]; decide
      have hsign : (-1 : ℤ) ^ (d / 2 * (u / 2)) = 1 := by
        have hev : Even (u / 2) := ⟨u / 4, by omega⟩
        exact (hev.mul_left (d / 2)).neg_one_pow
      have hjac_q : jacobiSym (u : ℤ) q = -1 := by
        rw [jacobiSym.mod_left (u : ℤ) q]
        have hmod : (u : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) := by exact_mod_cast huq
        rw [hmod, ← jacobiSym.mod_left (r : ℤ) q]
        simpa [jacobiSym, Nat.primeFactorsList_prime hq] using hr
      have hjac_d' : jacobiSym (u : ℤ) d' = 1 := by
        rw [jacobiSym.mod_left (u : ℤ) d']
        have hmod : (u : ℤ) % (d' : ℤ) = (1 : ℤ) % (d' : ℤ) := by exact_mod_cast hud'
        rw [hmod, ← jacobiSym.mod_left (1 : ℤ) d', jacobiSym.one_left]
      have hjac : jacobiSym (u : ℤ) d = -1 := by
        have : NeZero d' := ⟨by intro h0; rw [h0, mul_zero] at hdq; exact hd0 hdq.symm⟩
        rw [← hdq, jacobiSym.mul_right, jacobiSym.pow_right, hjac_q, hqe_odd.neg_one_pow,
          hjac_d', mul_one]
      rw [hχ4, hχ8, one_pow, hsign, hjac]; ring

lemma quadChar_sum_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ r ∈ (range (4 * a * b)).filter (fun r => r.Coprime (4 * a * b)),
      (quadChar a b r : ℝ) = 0 := by
  set M := 4 * a * b
  have hM : 0 < M := by positivity
  obtain ⟨u, huM, hu_neg⟩ := exists_quadChar_eq_neg_one ha hb
  set S := (range M).filter (fun r => r.Coprime M)
  have hbij : ∑ r ∈ S, (quadChar a b r : ℝ) = ∑ r ∈ S, (quadChar a b ((u * r) % M) : ℝ) := by
    symm
    refine sum_nbij (fun r => (u * r) % M) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      simp only [S, mem_filter, mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ hM, ?_⟩
      rw [Nat.Coprime, (Nat.mod_modEq (u * r) M).gcd_eq]
      exact huM.mul_left hr.2
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [S, mem_coe, mem_filter, mem_range] at hr₁ hr₂
      have hmod : Nat.ModEq M (u * r₁) (u * r₂) := heq
      have hmod' : Nat.ModEq M r₁ r₂ := Nat.ModEq.cancel_left_of_coprime huM.symm hmod
      exact hmod'.eq_of_lt_of_lt hr₁.1 hr₂.1
    · intro y hy
      simp only [S, mem_coe, mem_filter, mem_range] at hy
      have : NeZero M := ⟨hM.ne'⟩
      let uZ : (ZMod M)ˣ := ZMod.unitOfCoprime u huM
      let r := (uZ⁻¹ * (y : ZMod M)).val
      refine ⟨r, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩), ?_⟩
      · have : IsUnit (r : ZMod M) := by
          rw [ZMod.natCast_zmod_val]
          exact uZ⁻¹.isUnit.mul ((ZMod.isUnit_iff_coprime y M).mpr hy.2)
        exact (ZMod.isUnit_iff_coprime r M).mp this
      · have hz : ((u * r : ℕ) : ZMod M) = (y : ZMod M) := by
          push_cast [r]
          rw [ZMod.natCast_zmod_val, show (u : ZMod M) = (uZ : ZMod M) from rfl, ← mul_assoc,
            Units.mul_inv, one_mul]
        have hmod : Nat.ModEq M (u * r) y := (ZMod.natCast_eq_natCast_iff (u * r) y M).mp hz
        exact Eq.trans hmod (Nat.mod_eq_of_lt hy.1)
  have hneg : ∑ r ∈ S, (quadChar a b ((u * r) % M) : ℝ) = - ∑ r ∈ S, (quadChar a b r : ℝ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [quadChar_periodic ha hb (Nat.mod_mod _ _), quadChar_mul, hu_neg]
    push_cast
    ring
  linarith

private def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

private def classMass (m q b : ℕ) : ℝ :=
  ∑ k ∈ (range m).filter (fun k => k % q = b), primeWeight k

private theorem progression_error (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ q b : ℕ, 0 < q → (q : ℝ) ≤ (Real.log x) ^ B →
        b < q → b.Coprime q →
        |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q b - x / q.totient| ≤
          M * x * (Real.log x) ^ (-A) + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q := by
  obtain ⟨M, hM, x₀, hx₀, hχ⟩ := siegelWalfisz A B hA hB
  refine ⟨M, hM, x₀, hx₀, ?_⟩
  intro x hx q b hq hqlog hb hcop
  let : NeZero q := ⟨hq.ne'⟩
  have hchar (χ : DirichletCharacter ℂ q) :
      ‖primeCharacterError x χ‖ ≤
        M * x * (Real.log x) ^ (-A) + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q := by
    have hcond : (χ.conductor : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level
    exact (primeCharacterError_le_primitive x hq χ).trans (add_le_add
      (hχ x hx χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero) (hcond.trans hqlog)
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive) (le_refl _))
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (endpointClassError_le_character_sum x hq hb hcop).trans
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q,
        (M * x * (Real.log x) ^ (-A) + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q) :=
      sum_le_sum fun χ _ => hchar χ
    _ = _ := by rw [sum_const, card_univ, hcard, nsmul_eq_mul, mul_comm]

private theorem primeWeight_le_mangoldt (k : ℕ) :
    primeWeight k ≤ ArithmeticFunction.vonMangoldt k := by
  by_cases hk : k.Prime
  · simp [primeWeight, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
  · simp [primeWeight, hk]

private theorem classMass_succ (N q b : ℕ) :
    classMass (N + 1) q b =
      ∑ k ∈ (Ioc 0 N).filter (fun k => k % q = b), primeWeight k := by
  rw [classMass, Nat.range_succ_eq_Icc_zero, sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc]
  · simp [primeWeight]
  · exact Nat.zero_le _

private theorem prime_power_correction (N q b : ℕ) :
    |classMass (N + 1) q b - residuePrefix ArithmeticFunction.vonMangoldt N q b| ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [classMass_succ, residuePrefix, residueSlice, abs_sub_comm, ← sum_sub_distrib,
    abs_of_nonneg (sum_nonneg fun k _ => sub_nonneg.mpr (primeWeight_le_mangoldt k))]
  have htotal : (∑ k ∈ Ioc 0 N, (ArithmeticFunction.vonMangoldt k - primeWeight k)) =
      Chebyshev.psi N - Chebyshev.theta N := by
    simp only [sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter,
      primeWeight]
  rw [← htotal]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  exact fun k _ _ => sub_nonneg.mpr (primeWeight_le_mangoldt k)

private theorem prime_progression_error (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ N q b : ℕ, x₀ ≤ N → 0 < q → (q : ℝ) ≤ (Real.log N) ^ B →
        b < q → b.Coprime q →
        |classMass (N + 1) q b - (N : ℝ) / q.totient| ≤
          M * N * (Real.log N) ^ (-A) + (Nat.log 2 N : ℝ) * Real.log q +
            2 * Real.sqrt N * Real.log N := by
  obtain ⟨M, hM, x₀, hx₀, h⟩ := progression_error A B hA hB
  refine ⟨M, hM, x₀, hx₀, ?_⟩
  intro N q b hN hq hlog hb hcop
  have he := h (N : ℝ) hN q b hq hlog hb hcop
  simp only [Nat.floor_natCast] at he
  have hpow := (prime_power_correction N q b).trans (Chebyshev.psi_sub_theta_le (hx₀.le.trans hN))
  exact (abs_sub_le _ (residuePrefix ArithmeticFunction.vonMangoldt N q b) _).trans
    ((add_le_add hpow he).trans_eq (add_comm _ _))

private theorem logarithmicGrowth (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ k ≤ (n : ℝ) ^ s := by
  have h : Tendsto (fun n : ℕ => (Real.log n) ^ k / (n : ℝ) ^ s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hp : (0 : ℝ) < n := by exact_mod_cast hn1
  simpa using (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hn.le

private theorem uniformAP (h b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q r : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log n) ^ h → r < q → r.Coprime q →
      |classMass (n + 1) q r - (n : ℝ) / q.totient| ≤ C * (n : ℝ) / (Real.log n) ^ b := by
  obtain ⟨M, hM, x, hx, hs⟩ := prime_progression_error (b + 1 : ℕ) (h + 1 : ℕ)
    (by positivity) (by positivity)
  refine ⟨M + 4, by linarith, ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x,
    logarithmicGrowth (h + 1 + b) (s := 1) (by norm_num),
    logarithmicGrowth (b + 1) (s := 1 / 2) (by norm_num)] with n hL hnx hnb hnroot q r hq hqh hr hcop
  change 1 ≤ Real.log n at hL
  change x ≤ (n : ℝ) at hnx
  have hn : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlog : 0 < Real.log n := by linarith
  have hQ : (q : ℝ) ≤ (Real.log n) ^ (h + 1) := hqh.trans (by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL)
  have he := hs n q r hnx hq (by simpa only [Real.rpow_natCast] using hQ) hr hcop
  rw [Real.rpow_neg hlog.le, Real.rpow_natCast, ← div_eq_mul_inv] at he
  apply he.trans
  have main : M * n / (Real.log n) ^ (b + 1) ≤ M * n / (Real.log n) ^ b := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL
  have hnat := Real.natLog_le_logb n 2
  simp only [Nat.cast_ofNat, Real.logb] at hnat
  have h2 := Real.log_two_gt_d9
  have hnlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := hnat.trans ((div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_nonneg hlog.le (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]))
  have hqlog := (Real.log_le_self (Nat.cast_nonneg q)).trans hqh
  have hq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have corr := mul_le_mul hnlog hqlog hq0 (by positivity)
  rw [Real.rpow_one] at hnb
  rw [← Real.sqrt_eq_rpow] at hnroot
  have ec : (Nat.log 2 n : ℝ) * Real.log q ≤ 2 * n / (Real.log n) ^ b := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (2 * Real.log n * (Real.log n) ^ h) * (Real.log n) ^ b :=
        mul_le_mul_of_nonneg_right corr (by positivity)
      _ = 2 * (Real.log n) ^ (h + 1 + b) := by simp only [pow_add, pow_one]; ring
      _ ≤ _ := by linarith
  have er : 2 * Real.sqrt n * Real.log n ≤ 2 * n / (Real.log n) ^ b := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2 * Real.sqrt n * (Real.log n) ^ (b + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left hnroot (by positivity)
      _ = _ := by nlinarith only [Real.sq_sqrt hn.le]
  calc
    _ ≤ M * n / (Real.log n) ^ b + 2 * n / (Real.log n) ^ b + 2 * n / (Real.log n) ^ b :=
      by linarith only [main, ec, er]
    _ = _ := by ring

def twistedPrime (a b n : ℕ) : ℝ := (quadChar a b n : ℝ) * primeWeight n

def primeBalance (a b n : ℕ) : ℝ := ∑ i ∈ range (n + 1), twistedPrime a b i

lemma balance_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |primeBalance a b n| ≤ C * n / Real.log n := by
  set M := 4 * a * b
  have hM : 0 < M := by positivity
  obtain ⟨C, hc, hap_ev⟩ := uniformAP 1 1
  obtain ⟨N, hap⟩ := eventually_atTop.mp hap_ev
  refine ⟨(M : ℝ) * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (M : ℝ))] with n hn hl
  have hl' : (M : ℝ) ≤ Real.log (n : ℝ) := hl
  have h := fun r hr hcop => hap n hn M r hM (by simpa using hl') hr hcop
  set S := (range M).filter (fun r => r.Coprime M)
  have hsplit : primeBalance a b n =
      ∑ r ∈ S, (quadChar a b r : ℝ) * classMass (n + 1) M r := by
    unfold primeBalance twistedPrime classMass
    have h1 : ∀ i ∈ range (n + 1),
        (quadChar a b i : ℝ) * primeWeight i =
        ∑ r ∈ S, if i % M = r then (quadChar a b r : ℝ) * primeWeight i else 0 := by
      intro i _
      by_cases hi : i.Coprime M
      · have hmem : i % M ∈ S := by
          simp only [S, mem_filter, mem_range]
          exact ⟨Nat.mod_lt _ hM, by rwa [Nat.Coprime, (Nat.mod_modEq i M).gcd_eq]⟩
        rw [sum_ite_eq S (i % M) (fun r => (quadChar a b r : ℝ) * primeWeight i), ite_eq_left hmem,
          quadChar_periodic ha hb (Nat.mod_mod _ _)]
      · rw [quadChar_eq_zero_of_not_coprime hi, Int.cast_zero, zero_mul]
        symm
        refine sum_eq_zero fun r hr => ?_
        rw [ite_eq_right]
        intro heq
        simp only [S, mem_filter, mem_range] at hr
        apply hi
        rw [Nat.Coprime, ← (Nat.mod_modEq i M).gcd_eq, heq]
        exact hr.2
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [mul_sum, sum_filter, mul_ite, mul_zero]
  have hzero : ∑ r ∈ S, (quadChar a b r : ℝ) * ((n : ℝ) / M.totient) = 0 := by
    rw [← sum_mul, quadChar_sum_eq_zero ha hb, zero_mul]
  rw [hsplit, ← sub_zero (∑ r ∈ S, _), ← hzero, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ r ∈ S, |(quadChar a b r : ℝ) * classMass (n + 1) M r -
        (quadChar a b r : ℝ) * ((n : ℝ) / M.totient)|
      ≤ ∑ r ∈ S, C * (n : ℝ) / Real.log n := by
        refine sum_le_sum fun r hr => ?_
        simp only [S, mem_filter, mem_range] at hr
        rw [← mul_sub, abs_mul]
        have hhr := h r hr.1 hr.2
        change |classMass (n + 1) M r - (n : ℝ) / M.totient| ≤ C * (n : ℝ) / (Real.log n) ^ 1 at hhr
        rw [pow_one] at hhr
        exact (mul_le_mul (abs_quadChar_le_one a b r) hhr (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    _ = (S.card : ℝ) * (C * (n : ℝ) / Real.log n) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (C * (n : ℝ) / Real.log n) := by
        have hSc : (S.card : ℝ) ≤ M := by
          exact_mod_cast (card_filter_le (range M) _).trans_eq (card_range M)
        have hlog : 0 < Real.log (n : ℝ) := by
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM
          linarith
        exact mul_le_mul_of_nonneg_right hSc (by positivity)
    _ = (M : ℝ) * C * (n : ℝ) / Real.log n := by ring

def logInv (n : ℕ) : ℝ := 1 / Real.log n

def abelWeight (n : ℕ) : ℝ := logInv n / n

lemma logInv_drop : Summable fun n => logInv n - logInv (n + 1) := by
  rw [← summable_nat_add_iff 2]
  have hp (n : ℕ) : 0 < (n : ℝ) + 2 := by positivity
  have hl (n : ℕ) : 0 < Real.log (n + 2 : ℕ) :=
    Real.log_pos (by push_cast; linarith [hp n, Nat.cast_nonneg (α := ℝ) n])
  have hnn (n : ℕ) : 0 ≤ logInv (n + 2) - logInv (n + 2 + 1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (hl n)
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  apply summable_of_sum_range_le (c := logInv 2) hnn
  intro n
  have he := sum_range_sub' (fun i => logInv (i + 2)) n
  simp only [Nat.add_right_comm _ 1 2, zero_add] at he
  rw [he]
  exact sub_le_self _ (div_nonneg zero_le_one (hl n).le)

lemma abelWeight_drop (n : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) :
    |abelWeight (n + 1) - abelWeight n| * ((n : ℝ) / Real.log n) ≤
      2 * (logInv n - logInv (n + 1)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : 0 < Real.log n := by linarith
  have hmono := Real.log_le_log hn' (show (n : ℝ) ≤ n + 1 by linarith)
  have hlt' : 0 < Real.log (n + 1 : ℝ) := hlt.trans_le hmono
  have hd : 1 / (n + 1 : ℝ) ≤ Real.log (n + 1) - Real.log n := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn'.ne', inv_div] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  have hdrop : 1 / Real.log ((n : ℝ) + 1) ≤ 1 / Real.log n :=
    one_div_le_one_div_of_le hlt hmono
  unfold abelWeight logInv
  push_cast
  have hle : 1 / Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ≤ 1 / Real.log n / n :=
    (div_le_div_of_nonneg_right hdrop (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hn' (by linarith))
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h1 : 1 ≤ ((n : ℝ) + 1) * (Real.log (n + 1) - Real.log n) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hd
  field_simp
  nlinarith only [h1, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hmono),
    mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hn'.le (sub_nonneg.mpr hmono))]

lemma tendsto_abel {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ L : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1),
      abelWeight n * twistedPrime a b n) atTop (𝓝 L) := by
  obtain ⟨C, hc, h⟩ := balance_bound ha hb
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n := ht.eventually (eventually_ge_atTop _)
  have hs : Summable (fun n => (abelWeight (n + 1) - abelWeight n) * primeBalance a b n) := by
    refine (logInv_drop.mul_left (C * 2)).of_norm_bounded_eventually_nat ?_
    filter_upwards [h, hev, eventually_ge_atTop 1] with n he hl hn
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
    rw [mul_div_assoc, mul_left_comm, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (abelWeight_drop n hn hl) hc.le
  have hend : Tendsto (fun n => abelWeight n * primeBalance a b n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have hz : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hz
    filter_upwards [h, hev, eventually_ge_atTop 1] with n he hl hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hl' : 0 < Real.log n := by linarith
    rw [abs_mul, abelWeight, logInv, abs_of_pos (by positivity : 0 < 1 / Real.log n / n)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    field_simp
    nlinarith
  refine ⟨_, (hend.sub hs.tendsto_sum_tsum_nat).congr' (Eventually.of_forall fun n => ?_)⟩
  simpa only [smul_eq_mul, Nat.add_sub_cancel, primeBalance] using
    (sum_range_by_parts abelWeight (twistedPrime a b) (n + 1)).symm

def signedRecip (a b p : ℕ) : ℝ := if p.Prime then (quadChar a b p : ℝ) / p else 0

theorem signedRecip_limit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ L : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1), signedRecip a b n)
      atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := tendsto_abel ha hb
  refine ⟨L, hL.congr' (Eventually.of_forall fun N => sum_congr rfl fun n _ => ?_)⟩
  by_cases hn : n.Prime
  · have hl : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr hn.one_lt)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn.pos
    simp only [abelWeight, logInv, twistedPrime, primeWeight, signedRecip, ite_eq_left hn]
    field_simp
  · simp [signedRecip, twistedPrime, primeWeight, hn]

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
