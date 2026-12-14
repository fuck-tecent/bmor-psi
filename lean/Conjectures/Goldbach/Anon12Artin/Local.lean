import Conjectures.Goldbach.Anon12Artin.Basic
import Conjectures.Goldbach.Ogp12FiWeighted.LocalDensity
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Ogp12FiWeighted_aux AnalyticNumberTheory.PrimeDistribution

noncomputable section

lemma conic_odd {p a e : ℕ} [hp : Fact p.Prime] (hodd : 2 < p) (he : 0 < e)
    (ha : a.Coprime p) :
    (conic (p^e) a : ℤ) = (p : ℤ)^(e-1) *
      ((p : ℤ) - ZMod.χ₄ p - 1 - legendreSym p a) := by
  have hna : ¬ (p : ℤ) ∣ a := by exact_mod_cast hp.out.coprime_iff_not_dvd.mp ha.symm
  have hn : ¬ (p : ℤ) ∣ 1 := by
    exact_mod_cast (show ¬ p ∣ 1 from fun hd => hp.out.ne_one (Nat.dvd_one.mp hd))
  have htwo : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hodd
  have hfour : legendreSym p (-4) = ZMod.χ₄ p := by
    rw [legendreSym.at_neg hodd.ne', show (4 : ℤ) = 2^2 by norm_num,
      legendreSym.sq_one' p htwo, mul_one]
  have heq := QuadraticPrimes.FiDiagonalFormLocalAndClasses.1 1 1 a p e
    (by decide) (by decide) (by decide) hodd he hna
  rw [conic_eq_count]
  change (FiDiag.count 1 1 a (p^e) : ℤ) = _ at heq
  simpa only [hn, ite_false, mul_one, hfour] using heq

lemma conic_pos {M a : ℕ} (hm : 0 < M) (ha : a.Coprime M) (hfour : Nat.ModEq 4 a 1) :
    0 < conic M a := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    apply card_pos.mpr
    exact ⟨(0,0), by simp [form, Nat.mod_one]⟩
  | prime_pow p e hp he =>
    have hc := ha.of_dvd_right (dvd_pow_self p he.ne')
    by_cases ht : p = 2
    · subst p
      have ho := (Int.odd_natCast a).mpr (Nat.coprime_two_right.mp hc)
      obtain ⟨hbase, hstep⟩ := QuadraticPrimes.FiDiagonalFormLocalAndClasses.2.1 a ho
      rw [conic_eq_count]
      rcases eq_or_lt_of_le (show 1 ≤ e from he) with heq | hlt
      · subst e
        rw [pow_one, show FiDiag.count 1 1 a 2 = 1 from hbase]
        decide
      · have hmod : Int.ModEq 4 (a : ℤ) 1 := by exact_mod_cast hfour
        have hh := hstep e hlt
        rw [ite_eq_left hmod] at hh
        rw [show FiDiag.count 1 1 a (2^e) = 2^e from hh]
        positivity
    · have : Fact p.Prime := ⟨hp⟩
      have hodd := lt_of_le_of_ne hp.two_le (Ne.symm ht)
      apply (Nat.cast_pos (α := ℤ)).mp
      rw [conic_odd hodd he hc]
      apply mul_pos (by positivity)
      have hs : legendreSym p a ≤ 1 := by
        rw [legendreSym, quadraticChar_apply, quadraticCharFun]
        split_ifs <;> norm_num
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> omega
  | coprime left right hl hr hc ihl ihr =>
    obtain ⟨hal, har⟩ := Nat.coprime_mul_iff_right.mp ha
    rw [conic_mul hl.le hr.le hc]
    exact Nat.mul_pos (ihl hl.le hal) (ihr hr.le har)

lemma density_pos {M a : ℕ} (had : admissible M a) : 0 < density M a := by
  obtain ⟨hm, _, hc, hfour⟩ := had
  have hm' : 0 < M := by omega
  have hpsi := psi_pos hm'
  have hphi := Nat.totient_pos.mpr hm'
  have hconic := conic_pos hm' hc hfour
  rw [density, ite_eq_left hc]
  positivity

lemma density_modEq {M a c : ℕ} (he : Nat.ModEq M a c) : density M a = density M c := by
  simp only [density, Nat.Coprime, he.gcd_eq, conic, show a % M = c % M from he]

def loss (q : ℕ) := density q 1 / psi 1

lemma density_crt {M q a c : ℕ} (hm : 0 < M) (hq : q.Prime) (hcop : M.Coprime q)
    (ha : Nat.ModEq M c a) (hc : Nat.ModEq q c 1) :
    density (M*q) c = density M a * loss q := by
  rw [loss, ← mul_div_assoc, eq_div_iff psi_one.1.ne', density_mul hm hq.pos hcop,
    density_modEq ha, density_modEq hc]

lemma loss_le {q : ℕ} (hq : q.Prime) (hodd : 2 < q) : loss q ≤ (q : ℝ)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have hconic : (conic q 1 : ℝ) = (q : ℝ) - (ZMod.χ₄ q : ℝ) - 1 - 1 := by
    have hh := conic_odd (p := q) hodd (by decide : 0 < 1) (Nat.coprime_one_left q)
    simp only [pow_one, Nat.cast_one, legendreSym.at_one, tsub_self, pow_zero, one_mul] at hh
    exact_mod_cast hh
  have hψ := psi_one.1
  have hfac := factor_pos hq
  have hlarge : (2 : ℝ) < q := by exact_mod_cast hodd
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hχ : -1 ≤ (ZMod.χ₄ q : ℝ) := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  rw [loss, density, ite_eq_left (Nat.coprime_one_left q), (psi_formula hq.pos).1, deleted,
    hq.primeFactors, prod_singleton, Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le,
    Nat.cast_one, hconic]
  field_simp
  rw [factor_eq hq]
  field_simp
  nlinarith

def coefficient (M a : ℕ) : ℝ := if 4 ∣ M then density M a / 1024 else (M : ℝ)⁻¹

lemma prime_coefficient {q : ℕ} (hq : q.Prime) : coefficient q 1 = (q : ℝ)⁻¹ := by
  apply ite_eq_right
  intro hd
  rcases (Nat.dvd_prime hq).mp hd with heq | heq
  · norm_num at heq
  · rw [← heq] at hq
    norm_num at hq

lemma retain_pos {q : ℕ} (hq : q.Prime) : 0 < 1 - (q : ℝ)⁻¹ := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt))

lemma mertens (A : ℕ) (ha : 2 ≤ A) : ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, A ≤ B →
    d / Real.log B ≤ ∏ q ∈ primes A B, (1-coefficient q 1) := by
  let cost := (2 * mertensOneBound + 1) / Real.log 2
  refine ⟨Real.exp (-Real.eulerMascheroniConstant - cost), Real.exp_pos _, fun B hb => ?_⟩
  have hlarge : (2 : ℝ) ≤ B := by exact_mod_cast ha.trans hb
  have hlog : 0 < Real.log B := Real.log_pos (by linarith)
  have herr := abs_log_mertens_three_sub_le hlarge
  rw [Nat.floor_natCast] at herr
  have hcost : (2 * mertensOneBound + 1) / Real.log B ≤ cost :=
    div_le_div_of_nonneg_left (by linarith [mertensOneBound_pos])
      (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hlarge)
  have hprod : 0 < ∏ q ∈ Nat.primesLE B, (1 - (q : ℝ)⁻¹) :=
    prod_pos fun _ hq => retain_pos (Nat.prime_of_mem_primesLE hq)
  calc
    _ ≤ ∏ q ∈ Nat.primesLE B, (1 - (q : ℝ)⁻¹) := by
      rw [← Real.log_le_log_iff (by positivity) hprod, Real.log_div (Real.exp_pos _).ne'
        hlog.ne', Real.log_exp]
      linarith only [(abs_le.mp herr).1, hcost]
    _ ≤ ∏ q ∈ primes A B, (1 - (q : ℝ)⁻¹) := by
      refine prod_le_prod_of_subset_of_le_one₀ ?_
        (fun _ hq => (retain_pos (Nat.prime_of_mem_primesLE hq)).le)
        (fun _ _ _ => sub_le_self _ (by positivity))
      intro q hq
      exact Nat.mem_primesLE.mpr ⟨(mem_primes.mp hq).1.2, (mem_primes.mp hq).2⟩
    _ = _ := prod_congr rfl fun _ hq => by rw [prime_coefficient (mem_primes.mp hq).2]

end

end Conjectures.Goldbach.Anon12Artin_aux
