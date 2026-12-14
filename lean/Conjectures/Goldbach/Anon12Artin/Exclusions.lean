import Conjectures.Goldbach.Anon12Artin.Circle
import Conjectures.Goldbach.Anon12Artin.Box

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset Ogp12FiWeighted_aux

def bad (d : ℕ) := (range d ×ˢ range d).filter (fun pt => d ∣ probe true pt)

lemma mem_bad {d : ℕ} {pt : ℕ × ℕ} : pt ∈ bad d ↔
    (pt.1 < d ∧ pt.2 < d) ∧ d ∣ probe true pt := by
  simp only [bad, mem_filter, mem_product, mem_range]

lemma bad_residue {d : ℕ} (hd : 0 < d) (pt : ℕ × ℕ) :
    residue d pt ∈ bad d ↔ d ∣ probe true pt := by
  have hx : Nat.ModEq d (pt.1 % d) pt.1 := Nat.mod_mod _ _
  have hy : Nat.ModEq d (pt.2 % d) pt.2 := Nat.mod_mod _ _
  have he : Nat.ModEq d (probe true (residue d pt)) (probe true pt) :=
    hx.mul ((hx.pow 2).add (hy.pow 2))
  have hr : (residue d pt).1 < d ∧ (residue d pt).2 < d := ⟨Nat.mod_lt _ hd, Nat.mod_lt _ hd⟩
  rw [mem_bad, and_iff_right hr,
    ← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨he.symm.trans, he.trans⟩

lemma bad_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    (bad (m*n)).card = (bad m).card * (bad n).card := by
  rw [← card_product]
  have hmem (z : ℕ × ℕ) (hz : z.1 < m*n ∧ z.2 < m*n) :
      (residue m z, residue n z) ∈ bad m ×ˢ bad n ↔ z ∈ bad (m*n) := by
    rw [mem_product, bad_residue hm, bad_residue hn, mem_bad, and_iff_right hz]
    exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩
  refine card_bij (fun z _ => (residue m z, residue n z))
    (fun z hz => (hmem z (mem_bad.mp hz).1).mpr hz) ?_ ?_
  · intro z hz w hw he
    obtain ⟨⟨hz₁,hz₂⟩,_⟩ := mem_bad.mp hz
    obtain ⟨⟨hw₁,hw₂⟩,_⟩ := mem_bad.mp hw
    simp only [residue, Prod.mk.injEq] at he
    exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨he.1.1,he.2.1⟩).eq_of_lt_of_lt hz₁ hw₁)
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he.1.2,he.2.2⟩).eq_of_lt_of_lt hz₂ hw₂)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨⟨hu₁,hu₂⟩,_⟩ := mem_bad.mp hu
    obtain ⟨⟨hv₁,hv₂⟩,_⟩ := mem_bad.mp hv
    let x := Nat.chineseRemainder hc u.1 v.1
    let y := Nat.chineseRemainder hc u.2 v.2
    have he : (residue m (x.val,y.val), residue n (x.val,y.val)) = (u,v) := by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · exact Eq.trans x.property.1 (Nat.mod_eq_of_lt hu₁)
      · exact Eq.trans y.property.1 (Nat.mod_eq_of_lt hu₂)
      · exact Eq.trans x.property.2 (Nat.mod_eq_of_lt hv₁)
      · exact Eq.trans y.property.2 (Nat.mod_eq_of_lt hv₂)
    refine ⟨(x.val,y.val), (hmem _ ⟨Nat.chineseRemainder_lt_mul hc _ _ hm.ne' hn.ne',
      Nat.chineseRemainder_lt_mul hc _ _ hm.ne' hn.ne'⟩).mp ?_, he⟩
    rwa [he]

lemma bad_prime {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    ((bad p).card : ℤ) = 2*p - 1 + ((p : ℤ)-1) * ZMod.χ₄ p := by
  have : Fact p.Prime := ⟨hp⟩
  let hit := fun u v : ZMod p => if u * (u^2+v^2) = 0 then (1 : ℤ) else 0
  have he : ((bad p).card : ℤ) = ∑ u : ZMod p, ∑ v : ZMod p, hit u v := by
    rw [bad, ← sum_boole, sum_product, ← FiDiag.rangeZ]
    refine sum_congr rfl fun u _ => ?_
    rw [← FiDiag.rangeZ]
    refine sum_congr rfl fun v _ => ?_
    have hi : p ∣ probe true (u,v) ↔ (u : ZMod p) * ((u : ZMod p)^2 + (v : ZMod p)^2) = 0 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [probe, ite_true, normPair, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
    simp only [hit,hi]
  have hrow (u : ZMod p) : (∑ v : ZMod p, hit u v) =
      (ZMod.χ₄ p + 1) + (if u = 0 then (p : ℤ) - (ZMod.χ₄ p + 1) else 0) := by
    by_cases hu : u = 0
    · simp only [hit, hu, zero_mul, ite_true, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · simp only [hit, mul_eq_zero, hu, false_or, ite_false, add_zero]
      rw [Circle.row hodd, sub_zero, quadraticChar_sq_one' hu, mul_one]
  simp only [he, hrow, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  ring

lemma bad_prod (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ 3 < r) :
    ((bad (∏ r ∈ S, r)).card : ℝ) = (∏ r ∈ S, (r : ℝ))^2 * ∏ r ∈ S, probability true r := by
  induction S using Finset.induction_on with
  | empty =>
    simp [bad, range_one]
  | @insert p S hp ih =>
    obtain ⟨hprime,hlarge⟩ := hS p (mem_insert_self ..)
    have hs : ∀ r ∈ S, r.Prime ∧ 3 < r := fun r hr => hS r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ S, r) := Nat.Coprime.prod_right (fun r hr =>
      (Nat.coprime_primes hprime (hs r hr).1).mpr (by rintro rfl; contradiction))
    have hcount : ((bad p).card : ℝ) = (p : ℝ)^2 * probability true p := by
      have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
      simp only [probability, ite_true, mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')]
      exact_mod_cast bad_prime hprime (by omega)
    rw [prod_insert hp, prod_insert hp, prod_insert hp,
      bad_mul hprime.pos (prod_pos fun r hr => (hs r hr).1.pos) hcop, Nat.cast_mul, ih hs, hcount]
    ring

lemma bad_card {d : ℕ} (hd : Squarefree d) (hr : ∀ r ∈ d.primeFactors, 3 < r) :
    ((bad d).card : ℝ) = (d : ℝ)^2 * localMass (probability true) d := by
  have hh := bad_prod d.primeFactors (fun r h => ⟨Nat.prime_of_mem_primeFactors h,hr r h⟩)
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd] at hh
  exact hh

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
