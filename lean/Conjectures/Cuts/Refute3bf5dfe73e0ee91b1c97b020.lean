import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Primality
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Lattice.Nat

/- Chung, arXiv:2612.11603, Conjecture 5.2; task statement adapted by
Formal Conjectures. The trureturing research dossier
https://www.trureturing.org/research/chung-2026-central-binomial-gcd-conjecture-5-2/
describes a sparse ternary obstruction at exponents (21,6).
Here a different row (34,9) is certified directly by Kummer carries:
one at the first place, another at the ninth or thirty-fourth.
The latter test uses only two short intervals and the divisors 19 and 5.
No exact determination of the maximal prime power is needed. -/
namespace OddBandWitness

abbrev N : ℕ := 16677181699686255

lemma lowerPrime : Nat.Prime 16677181699670879 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2,17,263,619,883,929,3673] },
    .lucas { root := 5, primeFactors := [2,3,17] }])

lemma notPower : ¬ IsPrimePow N := by
  intro h
  have hu := isPrimePow_iff_unique_prime_dvd.mp h
  have h' : (3:ℕ) = 5 :=
    hu.unique ⟨Nat.prime_three,by decide⟩ ⟨by decide,by decide⟩
  exact (by decide : (3:ℕ) ≠ 5) h'

lemma notPredPower : ¬ IsPrimePow (N-1) := by
  intro h
  have hu := isPrimePow_iff_unique_prime_dvd.mp h
  have h' : (2:ℕ) = 23 :=
    hu.unique ⟨Nat.prime_two,by decide⟩ ⟨by decide,by decide⟩
  exact (by decide : (2:ℕ) ≠ 23) h'

lemma window {P : ℕ} (hP : P ≤ N) (hpow : IsPrimePow P)
    (hlo : 16677181699670879 ≤ P) : P+2 ≤ N ∧ ¬ 9 ∣ N * P.minFac := by
  constructor
  · have h1 : P ≠ N := fun h => notPower (h ▸ hpow)
    have h2 : P ≠ N-1 := fun h => notPredPower (h ▸ hpow)
    have hP1 : P < N := lt_of_le_of_ne hP h1
    have hP2 : P < N-1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt hP1) h2
    exact (Nat.le_sub_iff_add_le (show 1 ≤ N by decide)).mp hP2
  · intro h
    change 3*3 ∣ 3*5559060566562085*P.minFac at h
    rw [Nat.mul_assoc] at h
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h
    have he := (Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide)
    have hbase := (Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.minFac_prime (ne_of_gt ((by decide : 1 < 16677181699670879).trans_le hlo)))).mp he
    have hpower := hpow.minFac_pow_factorization_eq
    rw [← hbase] at hpower
    by_cases hk : P.factorization 3 ≤ 34
    · have hu := Nat.pow_le_pow_right (by decide : 0 < 3) hk
      rw [hpower] at hu
      exact (by decide : ¬ 16677181699670879 ≤ (3:ℕ)^34) (hlo.trans hu)
    · have hl := Nat.pow_le_pow_right (by decide : 0 < 3)
        (Nat.lt_of_not_ge hk)
      rw [hpower] at hl
      exact (by decide : ¬ (3:ℕ)^35 ≤ N) (hl.trans hP)

lemma carry {k j u : ℕ} (h : k+j = N) (hpos : N % u < k % u) :
    u ≤ k % u + j % u := by
  by_contra! hlt
  have hh := Nat.add_mod_of_add_mod_lt hlt
  rw [h] at hh
  exact le_trans (Nat.le_add_right _ _) (le_of_eq hh.symm) |>.not_gt hpos


lemma second {k : ℕ} (hk : 3 ≤ k) (hs : k ≤ N-k) (hc : N.Coprime k) :
    ∃ i : ℕ, 1 < i ∧ i < 35 ∧ N % (3^i) < k % (3^i) := by
  by_cases hg : 19686 < k
  · refine ⟨34,by decide,by decide,?_⟩
    have hl : k < 3^34 := by
      by_contra! hh
      have hn := (Nat.le_sub_iff_add_le (hs.trans (Nat.sub_le _ _))).mp hs
      exact (by decide : ¬ (3:ℕ)^34+3^34 ≤ N) ((Nat.add_le_add hh hh).trans hn)
    rw [Nat.mod_eq_of_lt hl]
    exact hg
  · have hsmall : k < 19683 := by
      by_contra! h
      have hh : k = 19683 ∨ k = 19684 ∨ k = 19685 ∨ k = 19686 := by clear hk hs hc; omega
      rcases hh with rfl | rfl | rfl | rfl <;> exact absurd hc (by decide)
    have hfour : 3 < k := by
      have hn : k ≠ 3 := by rintro rfl; exact absurd hc (by decide)
      exact lt_of_le_of_ne hk (Ne.symm hn)
    exact ⟨9,by decide,by decide,by rw [Nat.mod_eq_of_lt (show k < 3^9 from hsmall)]; exact hfour⟩

lemma twoCarries {k : ℕ} (hk : 3 ≤ k) (hs : k ≤ N-k) (hc : N.Coprime k) :
    9 ∣ N.choose k := by
  have hkn : k ≤ N := hs.trans (Nat.sub_le _ _)
  have ha : k + (N-k) = N := Nat.add_sub_of_le hkn
  have h3 : ¬ 3 ∣ k := fun h =>
    (by decide : (3:ℕ) ≠ 1) ((hc.of_dvd_left (by decide : 3 ∣ N)).eq_one_of_dvd h)
  have hpos : N % (3^1) < k % (3^1) :=
    Nat.pos_of_ne_zero (fun h => h3 (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨i,hi,hi',hpow⟩ := second hk hs hc
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.choose_pos hkn).ne' (k := 2)).mpr
  rw [Nat.factorization_choose Nat.prime_three hkn
    (Nat.log_lt_of_lt_pow (by decide : N ≠ 0) (by decide : N < 3^35))]
  exact Finset.one_lt_card.mpr ⟨1,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl,by decide⟩,carry ha hpos⟩,
    i,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.le,hi'⟩,carry ha hpow⟩,hi.ne⟩

lemma wholeBand {P : ℕ} (hP : P+2 ≤ N) :
    9 ∣ ((Finset.Ioo (N-P) (N-(N-P))).filter (Nat.Coprime N)).gcd (N.choose ·) := by
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨h,hc⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp h
  have hp : P ≤ N := le_trans (Nat.le_add_right _ 2) hP
  rw [Nat.sub_sub_self hp] at hr
  have hk : k ≤ N := hr.le.trans hp
  have hsmall : 2 ≤ N-P := (Nat.le_sub_iff_add_le hp).mpr (by rw [Nat.add_comm]; exact hP)
  by_cases hs : k ≤ N-k
  · exact twoCarries (lt_of_le_of_lt hsmall hl) hs hc
  · have ht : 3 ≤ N-k := by
      rw [Nat.le_sub_iff_add_le hk, Nat.add_comm]
      exact (Nat.add_le_add_right hr 2).trans hP
    rw [← Nat.choose_symm hk]
    exact twoCarries ht (by rw [Nat.sub_sub_self hk]; exact (lt_of_not_ge hs).le)
      ((Nat.coprime_self_sub_right hk).mpr hc)

lemma contradiction {P : ℕ} (hP : P = sSup {m : ℕ | m ≤ N ∧ IsPrimePow m})
    (h : ((Finset.Ioo (N-P) (N-(N-P))).filter (Nat.Coprime N)).gcd (N.choose ·) =
      N * P.minFac) : False := by
  let S := {m : ℕ | m ≤ N ∧ IsPrimePow m}
  have hb : BddAbove S := ⟨N,fun _ he => he.1⟩
  have hq : 16677181699670879 ∈ S := ⟨by decide, lowerPrime.isPrimePow⟩
  have hp : P ∈ S := by rw [hP]; exact Nat.sSup_mem ⟨_,hq⟩ hb
  have hlo : 16677181699670879 ≤ P := by rw [hP]; exact le_csSup hb hq
  obtain ⟨hroom,hbad⟩ := window hp.1 hp.2 hlo
  apply hbad
  rw [← h]
  exact wholeBand hroom

end OddBandWitness

open OddBandWitness in
theorem Conjectures.Cuts.Refute3bf5dfe73e0ee91b1c97b020 : ¬ (by
  classical
  exact
    let P := fun n : ℕ => sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    let D := fun n : ℕ => ((Finset.Ioo (n-P n) (n-(n-P n))).filter (Nat.Coprime n)).gcd (n.choose ·)
    ∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n → D n = n*(P n).minFac) := by
  intro claim
  exact OddBandWitness.contradiction rfl
    (claim N (by decide) (by exact ⟨8338590849843127,rfl⟩) notPower)
