import Conjectures.Goldbach.KcOmegaSliceBound.MainTerm

open Finset
open KcSieve

namespace KcSlice
noncomputable section

def Pnext (b : ℤ) : ℕ := sInf {p : ℕ | p.Prime ∧ Pb b < p ∧ ¬ ((p : ℤ) ∣ b)}

theorem Pnext_mem (b : ℤ) (hb : b ≠ 0) :
    (Pnext b).Prime ∧ Pb b < Pnext b ∧ ¬ ((Pnext b : ℤ) ∣ b) := by
  have hne : {p : ℕ | p.Prime ∧ Pb b < p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (max (Pb b + 1) (b.natAbs + 1))
    refine ⟨p, hp2, by omega, ?_⟩
    intro hdvd
    have h1 : (p : ℤ) ≤ |b| := Int.le_of_dvd (abs_pos.mpr hb) ((dvd_abs _ _).mpr hdvd)
    have h2 : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
    omega
  exact Nat.sInf_mem hne

theorem Dset_primes (b : ℤ) (x d : ℕ) (hd : d ∈ Dset b x) :
    ∀ p ∈ d.primeFactors, Pnext b ≤ p := by
  obtain ⟨hdI, hdc, hdP⟩ := Finset.mem_filter.mp hd
  intro p hp
  apply Nat.sInf_le
  refine ⟨Nat.prime_of_mem_primeFactors hp, hdP p hp, ?_⟩
  intro hpb
  have hpbn : p ∣ b.natAbs := Int.natCast_dvd.mp hpb
  have hpdiv : p ∣ Nat.gcd d b.natAbs := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpbn
  rw [hdc] at hpdiv
  exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hpdiv)

def sliceSet (b : ℤ) (x h i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x + 1)).filter (fun p => p.Prime ∧ (p : ℤ) ≠ b ∧
    ((p : ℤ) - b).natAbs.factorization (Pb b) = h ∧
    ArithmeticFunction.cardFactors (((p : ℤ) - b).natAbs / (Pb b) ^ h) = i + 1)

theorem slice_mem_Aset (b : ℤ) (hb : b ≠ 0) (x h i p : ℕ)
    (hp : p ∈ sliceSet b x h i) : p ∈ Aset b x (h + i) := by
  classical
  obtain ⟨hpx, hpP, hpne, hfac, hΩ⟩ := Finset.mem_filter.mp hp
  have hn0 : ((p : ℤ) - b).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact sub_ne_zero.mpr hpne
  have hPp := (Pb_mem b hb).1
  have hdiv : (Pb b) ^ h ∣ ((p : ℤ) - b).natAbs := by
    rw [← hfac]
    exact Nat.ordProj_dvd _ _
  have hprod : (Pb b) ^ h * (((p : ℤ) - b).natAbs / (Pb b) ^ h) = ((p : ℤ) - b).natAbs :=
    Nat.mul_div_cancel' hdiv
  have hm0 : ((p : ℤ) - b).natAbs / (Pb b) ^ h ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hn0 hprod.symm
  have hΩprod := congrArg ArithmeticFunction.cardFactors hprod
  rw [ArithmeticFunction.cardFactors_mul (pow_pos hPp.pos h).ne' hm0,
    ArithmeticFunction.cardFactors_apply_prime_pow hPp, hΩ] at hΩprod
  exact Finset.mem_filter.mpr ⟨hpx, hpP, by omega⟩

set_option maxHeartbeats 1000000 in
theorem slice_cover (b : ℤ) (hb : b ≠ 0) (x h i : ℕ) :
    (sliceSet b x h i).card ≤ b.natAbs + 1 +
      ∑ d ∈ Dset b x, (Bset b x (h + i) h d).card := by
  classical
  have hPp := (Pb_mem b hb).1
  have hsub : sliceSet b x h i ⊆ Finset.range (b.natAbs + 1) ∪
      (Dset b x).biUnion (fun d => Bset b x (h + i) h d) := by
    intro p hp
    by_cases hpβ : p ≤ b.natAbs
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    have hβp : b.natAbs < p := not_le.mp hpβ
    have hpA := slice_mem_Aset b hb x h i p hp
    obtain ⟨hpx, hpP, hpne, hfac, hΩ⟩ := Finset.mem_filter.mp hp
    have hn0 : ((p : ℤ) - b).natAbs ≠ 0 := by omega
    have hdiv : (Pb b) ^ h ∣ ((p : ℤ) - b).natAbs := by
      rw [← hfac]
      exact Nat.ordProj_dvd _ _
    have hprod : (Pb b) ^ h * (((p : ℤ) - b).natAbs / (Pb b) ^ h) = ((p : ℤ) - b).natAbs :=
      Nat.mul_div_cancel' hdiv
    have hm0 : ((p : ℤ) - b).natAbs / (Pb b) ^ h ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod
      exact hn0 hprod.symm
    have hPm : ¬ Pb b ∣ ((p : ℤ) - b).natAbs / (Pb b) ^ h := by
      simpa only [hfac] using Nat.not_dvd_ordCompl hPp hn0
    obtain ⟨d, e, hde, hesq⟩ := exists_sq_mul_squarefree (((p : ℤ) - b).natAbs / (Pb b) ^ h)
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0] at hde
      simp at hde
      exact hm0 hde.symm
    have hn : ((p : ℤ) - b).natAbs = (Pb b)^h * (d * d) * e := by
      rw [← hprod, ← hde]
      ring
    have hPd : ¬ Pb b ∣ d := by
      intro hd
      apply hPm
      rw [← hde]
      exact dvd_mul_of_dvd_left (dvd_pow hd two_ne_zero) _
    have hpB : p ∈ Bset b x (h + i) h d :=
      Finset.mem_filter.mpr ⟨hpA, hβp, e, hesq, hn⟩
    obtain ⟨-, e', -, he0', hn', -, hnle', hncop', hΩ'⟩ := B_spec b hb x (h + i) h d p hd0 hpB
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨d, ?_, hpB⟩
    have hdn : d ∣ (Pb b)^h * (d * d) * e' :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.intro_left d rfl) _) e'
    have hne : (Pb b)^h * (d * d) * e' ≠ 0 := by rwa [hn']
    have hdcop : Nat.Coprime d b.natAbs := Nat.Coprime.coprime_dvd_left hdn hncop'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdn).trans hnle'⟩, hdcop, ?_⟩
    intro q hq
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqb : ¬ q ∣ b.natAbs := by
      intro hqb
      have h1 : q ∣ Nat.gcd d b.natAbs := Nat.dvd_gcd hqd hqb
      rw [hdcop] at h1
      exact hqP.ne_one (Nat.dvd_one.mp h1)
    have h2 := Pb_le b q hqP hqb
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · exact False.elim (hPd (h3 ▸ hqd))
    · exact h3
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (by
      rw [Finset.card_range]
      exact Nat.add_le_add_left Finset.card_biUnion_le _))

end
end KcSlice
