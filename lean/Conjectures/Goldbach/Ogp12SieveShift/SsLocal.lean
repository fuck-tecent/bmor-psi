import Conjectures.Goldbach.Ogp12ErdosTotal.EkLocalDensity

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

def ssRes (c : ℤ) (p : ℕ) := (c % (p : ℤ)).toNat

def ssG (c : ℤ) (p : ℕ) : ℝ := if p = 2 then 0 else law (ssRes c p) p

def ssH0 (p : ℕ) : ℝ := 1 / ((p : ℝ) - ZMod.χ₄ p)

lemma ssRes_cast (c : ℤ) {p : ℕ} (hp : 0 < p) :
    (ssRes c p : ℤ) = c % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma ssRes_lt (c : ℤ) {p : ℕ} (hp : 0 < p) : ssRes c p < p := by
  unfold ssRes
  have := Int.emod_lt_of_pos c (show (0 : ℤ) < p by omega)
  omega

lemma ssChi (p : ℕ) : -1 ≤ (ZMod.χ₄ p : ℝ) ∧ (ZMod.χ₄ p : ℝ) ≤ 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

lemma ssH0_mem {p : ℕ} (hp : p.Prime) : ssH0 p ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold ssH0
  by_cases hp2 : p = 2
  · subst p
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  have hx : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have h1 : 1 < (p : ℝ) - ZMod.χ₄ p := by linarith [(ssChi p).2]
  have h0 := lt_trans zero_lt_one h1
  exact ⟨one_div_pos.mpr h0, (div_lt_iff₀ h0).2 (by simpa using h1)⟩

lemma ssRes_coprime {p : ℕ} (hp : p.Prime) (c : ℤ) :
    (ssRes c p).Coprime p ↔ ¬ (p : ℤ) ∣ c := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have h : ((p : ℤ) ∣ (ssRes c p : ℤ)) ↔ (p : ℤ) ∣ c := by
    rw [ssRes_cast c hp.pos]
    exact (Int.mod_modEq _ _).dvd_iff
  exact_mod_cast not_congr h

lemma ssRes_mod (c : ℤ) {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hpd : p ∣ d) :
    ssRes c d % p = ssRes c p := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, ssRes_cast c hd, ssRes_cast c hp]
  exact Int.emod_emod_of_dvd _ (by exact_mod_cast hpd)

lemma ssLaw_mod (a p : ℕ) : law (a % p) p = law a p := by
  have h : (a % p).Coprime p ↔ a.Coprime p := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm a p, Nat.gcd_rec p a]
  simp only [law, density, h, conic, Nat.mod_mod]

lemma ssG_law {c : ℤ} (he : Even c) {p : ℕ} (hp : p.Prime) :
    ssG c p = law (ssRes c p) p := by
  unfold ssG
  split
  next heq =>
    subst p
    have h : ¬(ssRes c 2).Coprime 2 := by
      rw [ssRes_coprime Nat.prime_two]
      simpa using (even_iff_two_dvd.mp he)
    simp [law, density, h]
  next => rfl

lemma ssG_prod {c : ℤ} (he : Even c) {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ssG c p = law (ssRes c d) d := by
  have hdf := Nat.prod_primeFactors_of_squarefree hd
  calc
    _ = ∏ p ∈ d.primeFactors, law (ssRes c d) p := by
      refine prod_congr rfl ?_
      intro p h
      obtain ⟨hp, hpd, hd0⟩ := Nat.mem_primeFactors.mp h
      rw [ssG_law he hp, ← ssRes_mod c hp.pos (Nat.pos_of_ne_zero hd0) hpd, ssLaw_mod]
    _ = _ := by
      rw [← law_prod (fun p h => Nat.prime_of_mem_primeFactors h), hdf]

set_option maxHeartbeats 800000 in
lemma ssLaw_lt {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    law a p < 1 := by
  by_cases hc : a.Coprime p
  swap
  · simp [law, density, hc]
  have hl : 3 ≤ p := by have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast hp.coprime_iff_not_dvd.mp hc.symm
  have hn1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast (show ¬ p ∣ 1 from fun h => hp.ne_one (Nat.dvd_one.mp h))
  have hlc (u : ℤ) : -1 ≤ legendreSym p u ∧ legendreSym p u ≤ 1 := by
    rw [legendreSym, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> norm_num
  have hcount : (conic p a : ℝ) ≤ (p : ℝ)+1 := by
    have h := FiDiag.atPrime (p := p) (by omega) 1 1 a (by decide) hn
    simp only [hn1, ite_false] at h
    rw [conic_eq_count]
    exact_mod_cast (show (FiDiag.count 1 1 a p : ℤ) ≤ (p : ℤ)+1 by
      rw [h]; linarith [hlc (-4*1*1),hlc (a*1)])
  have hx : (3 : ℝ) ≤ p := by exact_mod_cast hl
  have hψ := psi_one.1
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  have hp2' : 0 < (p : ℝ)-1-ZMod.χ₄ p := by linarith [(ssChi p).2]
  have he : law a p = conic p a / (((p : ℝ)-1)*((p : ℝ)-1-ZMod.χ₄ p)) := by
    rw [law,density,ite_eq_left hc,(psi_formula hp.pos).1,deleted,hp.primeFactors,prod_singleton,
      factor_eq hp,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,
      show 1 - (ZMod.χ₄ p : ℝ) / (p-1 : ℝ) = ((p : ℝ)-1-ZMod.χ₄ p)/(p-1) by field_simp]
    field_simp
  rw [he, div_lt_iff₀ (mul_pos hp1 hp2'), one_mul]
  refine lt_of_le_of_lt hcount ?_
  by_cases hp3 : p = 3
  · subst p
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  have h4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  nlinarith [mul_le_mul_of_nonneg_left (ssChi p).2 hp1.le]

lemma ssG_mem (c : ℤ) {p : ℕ} (hp : p.Prime) :
    ssG c p ∈ Set.Ico (0 : ℝ) 1 := by
  unfold ssG
  split
  next => exact ⟨le_rfl, zero_lt_one⟩
  next h => exact ⟨law_nonneg _ hp.pos, ssLaw_lt hp h⟩

lemma ssG_est {c : ℤ} (hc : c ≠ 0) {p : ℕ} (hp : p.Prime)
    (hl : 11 ≤ p) (hh : c.natAbs < p) :
    |ssG c p - 1/(p : ℝ)| ≤ 16 * (1 / (p : ℝ)^2) := by
  rw [ssG, if_neg (show p ≠ 2 by omega)]
  apply law_prime hp hl
  rw [ssRes_coprime hp, Int.natCast_dvd]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hh

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
