import Conjectures.Goldbach.Ogp12ErdosDistinct.Euler

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def solutions (q c : ℕ) := (range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form z.1 z.2 % q = c % q

lemma mem_solutions {q c : ℕ} {z : ℕ × ℕ} : z ∈ solutions q c ↔
    (z.1 < q ∧ z.2 < q) ∧ z.1.Coprime q ∧ Nat.ModEq q (form z.1 z.2) c := by
  simp only [solutions, mem_filter, mem_product, mem_range, Nat.ModEq]

def residue (q : ℕ) (z : ℕ × ℕ) := (z.1 % q, z.2 % q)

lemma mem_residue {q c : ℕ} (hq : 0 < q) (z : ℕ × ℕ) :
    residue q z ∈ solutions q c ↔ z.1.Coprime q ∧ Nat.ModEq q (form z.1 z.2) c := by
  have hx : Nat.ModEq q (z.1 % q) z.1 := Nat.mod_mod _ _
  have hy : Nat.ModEq q (z.2 % q) z.2 := Nat.mod_mod _ _
  have he : Nat.ModEq q (form (z.1 % q) (z.2 % q)) (form z.1 z.2) := by
    simpa only [form, one_mul] using (hx.pow 2).add (hy.pow 2)
  simp only [mem_solutions, residue, Nat.mod_lt _ hq, true_and, Nat.Coprime, hx.gcd_eq]
  exact and_congr_right fun _ => ⟨he.symm.trans, he.trans⟩

theorem conic_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (c : ℕ) :
    conic (a * b) c = conic a c * conic b c := by
  change (solutions (a * b) c).card = (solutions a c).card * (solutions b c).card
  rw [← card_product]
  have hmem (z : ℕ × ℕ) (hz : z.1 < a * b ∧ z.2 < a * b) :
      (residue a z, residue b z) ∈ solutions a c ×ˢ solutions b c ↔ z ∈ solutions (a*b) c := by
    rw [mem_product, mem_residue ha, mem_residue hb, mem_solutions, and_iff_right hz,
      Nat.coprime_mul_iff_right, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact and_and_and_comm
  refine card_bij (fun z _ => (residue a z, residue b z))
    (fun z hz => (hmem z (mem_solutions.mp hz).1).mpr hz) ?_ ?_
  · intro z hz w hw he
    obtain ⟨⟨hz₁, hz₂⟩, _⟩ := mem_solutions.mp hz
    obtain ⟨⟨hw₁, hw₂⟩, _⟩ := mem_solutions.mp hw
    simp only [residue, Prod.mk.injEq] at he
    exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨he.1.1, he.2.1⟩).eq_of_lt_of_lt hz₁ hw₁)
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he.1.2, he.2.2⟩).eq_of_lt_of_lt hz₂ hw₂)
  · rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    obtain ⟨⟨hu₁, hu₂⟩, _⟩ := mem_solutions.mp hu
    obtain ⟨⟨hv₁, hv₂⟩, _⟩ := mem_solutions.mp hv
    let x := Nat.chineseRemainder hc u.1 v.1
    let y := Nat.chineseRemainder hc u.2 v.2
    have he : (residue a (x.val, y.val), residue b (x.val, y.val)) = (u, v) := by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · exact Eq.trans x.property.1 (Nat.mod_eq_of_lt hu₁)
      · exact Eq.trans y.property.1 (Nat.mod_eq_of_lt hu₂)
      · exact Eq.trans x.property.2 (Nat.mod_eq_of_lt hv₁)
      · exact Eq.trans y.property.2 (Nat.mod_eq_of_lt hv₂)
    refine ⟨(x.val, y.val), (hmem _ ⟨Nat.chineseRemainder_lt_mul hc _ _ ha.ne' hb.ne',
      Nat.chineseRemainder_lt_mul hc _ _ ha.ne' hb.ne'⟩).mp ?_, he⟩
    rwa [he]

theorem conic_eq_count (q c : ℕ) : conic q c = FiDiag.count 1 1 c q := by
  unfold conic FiDiag.count
  congr 1
  ext z
  have he : ((form z.1 z.2 : ℕ) : ℤ) = 1 * (z.1 : ℤ) ^ 2 + 1 * (z.2 : ℤ) ^ 2 := by
    simp [form]
  simp only [mem_filter, ← he, Int.natCast_modEq_iff, Nat.ModEq]

theorem conic_prime_power {p e c : ℕ} (hp : p.Prime) (he : 0 < e)
    (hc : c.Coprime (p ^ e)) : conic (p ^ e) c ≤ 2 * p ^ e := by
  have hcp := hc.of_dvd_right (dvd_pow_self p he.ne')
  rw [conic_eq_count]
  by_cases ht : p = 2
  · subst p
    have ho := (Int.odd_natCast c).mpr (Nat.coprime_two_right.mp hcp)
    obtain ⟨h₁, h₂⟩ := Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses.2.1 c ho
    rcases eq_or_lt_of_le (show 1 ≤ e from he) with h | h
    · subst e; rw [pow_one]; change FiDiag.count 1 1 c 2 = 1 at h₁; omega
    · have hh := h₂ e h
      change FiDiag.count 1 1 c (2 ^ e) = _ at hh
      rw [hh]
      split <;> omega
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm ht)
  have hnd : ¬ (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast hp.coprime_iff_not_dvd.mp hcp.symm
  have hnd1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast (show ¬ p ∣ 1 from fun h => hp.ne_one (Nat.dvd_one.mp h))
  have h := Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses.1 1 1 c p e
    (by decide) (by decide) (by decide) hp2 he hnd
  simp only [hnd1, ite_false] at h
  have hl (a : ℤ) : -1 ≤ legendreSym p a := by
    rw [legendreSym, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> norm_num
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hr : (FiDiag.count 1 1 c (p ^ e) : ℤ) ≤ 2 * (p : ℤ) ^ e := by
    change (FiDiag.count 1 1 c (p ^ e) : ℤ) = _ at h
    rw [h, show (2 : ℤ) * p ^ e = (p : ℤ) ^ (e - 1) * (2 * p) by
      rw [← mul_assoc, mul_comm _ (2 : ℤ), mul_assoc, ← pow_succ, Nat.sub_add_cancel he]]
    exact mul_le_mul_of_nonneg_left (by linarith [hl (-4 * 1 * 1), hl (c * 1)]) (by positivity)
  exact_mod_cast hr

theorem conic_le {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) : conic q c ≤ q.divisors.card * q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (card_filter_le _ _).trans (by simp)
  | prime_pow p e hp he =>
    refine (conic_prime_power hp he hc).trans (Nat.mul_le_mul_right _ ?_)
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
    omega
  | coprime a b ha hb hab ia ib =>
    obtain ⟨hca, hcb⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [conic_mul (by omega) (by omega) hab, hab.card_divisors_mul, mul_mul_mul_comm]
    exact Nat.mul_le_mul (ia ha.le hca) (ib hb.le hcb)

lemma totient_bound {q : ℕ} (hq : 1 ≤ q) : (q : ℝ) ≤ tau q * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun _ hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  unfold tau
  exact_mod_cast h

theorem density_nonneg {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : 0 ≤ density q c := by
  have := psi_pos hq
  rw [density]
  split <;> positivity

theorem density_le {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : density q c ≤ psi 1 * tau q ^ 4 / q := by
  have hψ := psi_one.1
  have ht : 0 ≤ tau q := zero_le_one.trans (one_le_tau hq)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [density]
  split
  next hc =>
    have hs : (conic q c : ℝ) ≤ tau q * q := by unfold tau; exact_mod_cast conic_le hq hc
    refine (mul_le_mul (div_le_div_of_nonneg_right (psi_le hq) (sq_nonneg _)) hs
      (by positivity) (by positivity)).trans ?_
    field_simp
    nlinarith only [pow_le_pow_left₀ hq'.le (totient_bound hq) 2]
  next => positivity

theorem density_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : a.Coprime b) (c : ℕ) :
    density (a * b) c * psi 1 = density a c * density b c := by
  have hd : deleted (a * b) = deleted a * deleted b := by
    unfold deleted
    rw [Nat.primeFactors_mul (by omega) (by omega), prod_union hc.disjoint_primeFactors]
  simp only [density, Nat.coprime_mul_iff_right, conic_mul ha hb hc, Nat.totient_mul hc,
    (psi_formula (Nat.mul_pos ha hb)).1, (psi_formula ha).1, (psi_formula hb).1, hd,
    Nat.cast_mul, mul_pow, div_eq_mul_inv, mul_inv]
  split_ifs <;> first | ring1 | tauto

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
