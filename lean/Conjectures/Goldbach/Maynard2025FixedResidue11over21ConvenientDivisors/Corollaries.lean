import Mathlib
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GrhPrimeAp
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SelbergRoughCount
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CorollariesPart1









namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section


private lemma cor13_small_Q_of_grh (hGRH : ExploreCentralWindowType2.GrhHyp)
    (a : ℤ) (A : ℝ) (hA0 : 0 < A) :
    ∃ x₁ : ℝ, 3 ≤ x₁ ∧
      ∀ (x Q : ℝ), x₁ ≤ x → 1 ≤ Q → Q ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5) →
        ∀ q ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, Nat.Coprime q a.natAbs →
          |piDisc a x q| ≤ x / ((Nat.totient q : ℝ) * (Real.log x) ^ A) := by
  obtain ⟨C_grh, hCpos, hGrh⟩ := ExploreCentralWindowType2.grh_primeInterval_ap_error hGRH
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * (1 + 25 * C_grh)))).and
      (eventually_ge_atTop (16 : ℝ)))
  refine ⟨max 16 x₁, by linarith [le_max_left (16 : ℝ) x₁], ?_⟩
  intro x Q hxQ hQ1 hQle q hqI hcop
  obtain ⟨hLogBig, hx16⟩ := hx₁ x ((le_max_right 16 x₁).trans hxQ)
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hLogBig)
  have hqLo : 1 ≤ q := (Nat.le_floor hQ1).trans (Finset.mem_Icc.mp hqI).1
  have hqHi : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le (by positivity))
  have hphiPos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphiLe : (Nat.totient q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqHi
  let aNat : ℕ := Int.toNat (a % (q : ℤ))
  have haNatEq : (aNat : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have haNatCop : Nat.Coprime aNat q := by
    have hqDvd : (q : ℤ) ∣ (a - (aNat : ℤ)) := by
      rw [haNatEq]
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod a (q : ℤ)).symm)
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : (aNat.gcd q : ℤ) ∣ a := by
      have hda : (aNat.gcd q : ℤ) ∣ (aNat : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left aNat q)
      have hdq : (aNat.gcd q : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right aNat q)
      have hsub : (aNat.gcd q : ℤ) ∣ (a - (aNat : ℤ)) := hdq.trans hqDvd
      simpa using dvd_add hsub hda
    have hdvdA : aNat.gcd q ∣ a.natAbs := Int.natCast_dvd.mp hdvd1
    have hdvdG : aNat.gcd q ∣ q.gcd a.natAbs := Nat.dvd_gcd (Nat.gcd_dvd_right aNat q) hdvdA
    rw [hcop.gcd_eq_one] at hdvdG
    exact Nat.eq_one_of_dvd_one hdvdG
  have hModIff : ∀ p : ℕ, ((q : ℤ) ∣ ((p : ℤ) - a)) ↔ p % q = aNat % q := by
    intro p
    constructor
    · intro hdvd
      have h1 : ((p : ℤ) - a) % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
      have h2 : (p : ℤ) % (q : ℤ) = a % (q : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
      rw [← haNatEq] at h2
      have haLt : aNat < q := by
        have hlt := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < (q : ℤ))
        omega
      have h3 : ((p % q : ℕ) : ℤ) = (aNat : ℤ) := by
        simpa [Int.natCast_emod] using h2
      have h4 : p % q = aNat := by exact_mod_cast h3
      rw [h4, Nat.mod_eq_of_lt haLt]
    · intro hmod
      have h1 : (p : ℤ) % (q : ℤ) = (aNat : ℤ) % (q : ℤ) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hmod
        simpa [Int.natCast_emod] using this
      rw [haNatEq, Int.emod_emod] at h1
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
  have h2Le : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hAllEq : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      insert 2 (Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Dyadic2k.P3star.primeInterval, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hpU⟩, hpr⟩
      have hp2 := hpr.two_le
      rcases eq_or_lt_of_le hp2 with rfl | hgt
      · left; rfl
      · right; exact ⟨⟨hgt, hpU⟩, hpr⟩
    · rintro (rfl | ⟨⟨hgt, hpU⟩, hpr⟩)
      · exact ⟨⟨by norm_num, h2Le⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpU⟩, hpr⟩
  have hNot2 : 2 ∉ Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊ := by
    simp [Dyadic2k.P3star.primeInterval]
  have hCardAll : (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) =
      ((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).card : ℝ) + 1 := by
    rw [hAllEq, Finset.card_insert_of_notMem hNot2]; push_cast; ring
  have hCardApDiff :
      |(((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
        (((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ)| ≤ 1 := by
    have hSetEq : (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) =
        ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ => p % q = aNat % q) := by
      ext p; simp only [Finset.mem_filter, hModIff]; tauto
    rw [hSetEq, hAllEq, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun h => hNot2 (Finset.mem_filter.mp h).1)]
      push_cast; norm_num
    · simp
  have hGrhBound := hGrh q aNat 2 ⌊x⌋₊ (by omega) haNatCop (le_refl 2) h2Le
  have hPiBound : |piDisc a x q| ≤ 2 + C_grh * Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 := by
    have h1 : |piDisc a x q| ≤
        |(((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
          (((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ)| +
        |(((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ) -
          ((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).card : ℝ) / (Nat.totient q : ℝ)| +
        (1 : ℝ) / (Nat.totient q : ℝ) := by
      dsimp [piDisc]
      rw [hCardAll, add_div]
      have htri := abs_add_le
        ((((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
          (((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ))
        ((((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ) -
          ((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).card : ℝ) / (Nat.totient q : ℝ) -
          1 / (Nat.totient q : ℝ))
      have htri2 := abs_sub
        ((((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ) -
          ((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).card : ℝ) / (Nat.totient q : ℝ))
        (1 / (Nat.totient q : ℝ))
      have hinv : |(1 : ℝ) / (Nat.totient q : ℝ)| = 1 / (Nat.totient q : ℝ) := abs_of_pos (by positivity)
      have hEq : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
          (((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).card : ℝ) / (Nat.totient q : ℝ) + 1 / (Nat.totient q : ℝ)) =
          ((((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
            (((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ)) +
          ((((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).filter (fun p : ℕ => p % q = aNat % q)).card : ℝ) -
            ((Dyadic2k.P3star.primeInterval 2 ⌊x⌋₊).card : ℝ) / (Nat.totient q : ℝ) -
            1 / (Nat.totient q : ℝ)) := by ring
      rw [hEq]
      linarith [htri, htri2, hinv]
    have hInvLe1 : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 1 := by
      rw [div_le_one hphiPos]; exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hFlLe : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxPos.le
    have hSqrtLe : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hFlLe
    have hLogMono : Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ)) ≤ Real.log (2 * (q : ℝ) * x) := by
      refine Real.log_le_log (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hFlLe (by positivity)
    have hLogNn : 0 ≤ Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ)) :=
      Real.log_nonneg (by
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqLo
        have hfl2 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h2Le
        nlinarith)
    have hGrh2 : C_grh * Real.sqrt (⌊x⌋₊ : ℝ) * (Real.log (2 * (q : ℝ) * (⌊x⌋₊ : ℝ))) ^ 2 ≤
        C_grh * Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hSqrtLe hCpos.le)
        (pow_le_pow_left₀ hLogNn hLogMono 2) (sq_nonneg _) (by positivity)
    linarith [h1, hCardApDiff, hGrhBound, hGrh2, hInvLe1]
  rw [le_div_iff₀ (mul_pos hphiPos (Real.rpow_pos_of_pos hlogPos A)),
    show |piDisc a x q| * ((Nat.totient q : ℝ) * (Real.log x) ^ A) =
      ((Nat.totient q : ℝ) * |piDisc a x q|) * (Real.log x) ^ A by ring,
    ← le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  have hQleX : Q ≤ x := by
    have hpow1 : (1 : ℝ) ≤ (Real.log x) ^ (A + 5) :=
      Real.one_le_rpow (by linarith [(le_max_left (2 : ℝ) _).trans hLogBig]) (by linarith)
    have hdiv1 : x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5) ≤ x ^ ((1 : ℝ) / 2) :=
      div_le_self (by positivity) hpow1
    have hsq : x ^ ((1 : ℝ) / 2) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    linarith
  have hLog2qx : Real.log (2 * (q : ℝ) * x) ≤ 5 * Real.log x := by
    have h1 : 2 * (q : ℝ) * x ≤ x ^ 5 := by
      have h4 : 2 * (q : ℝ) * x ≤ 4 * x ^ 2 := by nlinarith [hqHi, hQleX]
      have hx3 : (4 : ℝ) ≤ x ^ 3 := by nlinarith [hx16]
      have h5 : 4 * x ^ 2 ≤ x ^ 5 := by
        calc
          4 * x ^ 2 ≤ x ^ 3 * x ^ 2 := mul_le_mul_of_nonneg_right hx3 (sq_nonneg x)
          _ = x ^ 5 := by ring
      linarith
    calc
      Real.log (2 * (q : ℝ) * x) ≤ Real.log (x ^ 5) := Real.log_le_log (by positivity) h1
      _ = 5 * Real.log x := by rw [Real.log_pow]; ring
  have hLog2qxNn : 0 ≤ Real.log (2 * (q : ℝ) * x) := by
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqLo
    exact Real.log_nonneg (by nlinarith [hx16, hq1R])
  have hPiSimple : |piDisc a x q| ≤ (1 + 25 * C_grh) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
    have hsqrt : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hsq : (Real.log (2 * (q : ℝ) * x)) ^ 2 ≤ 25 * (Real.log x) ^ 2 := by
      have := pow_le_pow_left₀ hLog2qxNn hLog2qx 2
      nlinarith
    have h2le : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
      have hlog2 : (2 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hLogBig
      have hx12 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    rw [hsqrt] at hPiBound
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C_grh * x ^ ((1 : ℝ) / 2) by positivity)
    nlinarith [hPiBound, hmul, h2le]
  have hPhiBound : (Nat.totient q : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5) := by
    calc
      (Nat.totient q : ℝ) ≤ 2 * Q := hphiLe
      _ ≤ 2 * (x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5)) := by linarith [hQle]
      _ = 2 * x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5) := by ring
  have hProd : (Nat.totient q : ℝ) * |piDisc a x q| ≤
      2 * (1 + 25 * C_grh) * x / (Real.log x) ^ (A + 3) := by
    have h1 := mul_le_mul hPhiBound hPiSimple (abs_nonneg _) (by positivity)
    have hEq : (2 * x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5)) *
        ((1 + 25 * C_grh) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2) =
        2 * (1 + 25 * C_grh) * x / (Real.log x) ^ (A + 3) := by
      have hxx : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
        rw [← Real.rpow_add hxPos]; norm_num
      have hll : (Real.log x) ^ (A + 5) = (Real.log x) ^ (A + 3) * (Real.log x) ^ 2 := by
        rw [show A + 5 = (A + 3) + 2 by ring, Real.rpow_add hlogPos, Real.rpow_two]
      rw [hll]
      have hnum : (2 * x ^ ((1 : ℝ) / 2)) * ((1 + 25 * C_grh) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2) =
          (2 * (1 + 25 * C_grh) * x) * (Real.log x) ^ 2 := by
        calc
          (2 * x ^ ((1 : ℝ) / 2)) * ((1 + 25 * C_grh) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2)
              = 2 * (1 + 25 * C_grh) * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) * (Real.log x) ^ 2 := by ring
          _ = (2 * (1 + 25 * C_grh) * x) * (Real.log x) ^ 2 := by rw [hxx]
      rw [div_mul_eq_mul_div, hnum, mul_div_mul_right _ _ (sq_pos_of_pos hlogPos).ne']
    exact h1.trans_eq hEq
  have hFin : 2 * (1 + 25 * C_grh) * x / (Real.log x) ^ (A + 3) ≤ x / (Real.log x) ^ A := by
    have hll : (Real.log x) ^ (A + 3) = (Real.log x) ^ A * (Real.log x) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlogPos]; norm_num
    have hge : 2 * (1 + 25 * C_grh) ≤ Real.log x := (le_max_right _ _).trans hLogBig
    have hlog2 : (2 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hLogBig
    have h3 : 2 * (1 + 25 * C_grh) ≤ (Real.log x) ^ 3 := by
      have hsq : Real.log x ≤ (Real.log x) ^ 3 := by nlinarith [hlog2, sq_nonneg (Real.log x)]
      linarith
    rw [hll, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      2 * (1 + 25 * C_grh) * x * (Real.log x) ^ A
          = (2 * (1 + 25 * C_grh)) * (x * (Real.log x) ^ A) := by ring
      _ ≤ (Real.log x) ^ 3 * (x * (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = x * ((Real.log x) ^ A * (Real.log x) ^ 3) := by ring
  exact hProd.trans hFin


private def thetaDisc (a : ℤ) (t : ℝ) (q : ℕ) : ℝ :=
  (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a))),
      Real.log (p : ℝ)) -
    (1 / (Nat.totient q : ℝ)) *
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
        Real.log (p : ℝ))



private lemma sum_abs_thetaDisc_sub_psiDisc_le (a : ℤ) :
    ∃ C_pp : ℝ, 0 < C_pp ∧ ∃ x_pp : ℝ, 16 ≤ x_pp ∧
      ∀ (x t Q : ℝ), x_pp ≤ x → 3 ≤ t → t ≤ x → 1 ≤ Q → Q ≤ x →
        ∀ (Qs : Finset ℕ), Qs ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ →
          (∑ q ∈ Qs, |thetaDisc a t q - psiDisc a t q|) ≤
            C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) := by
  obtain ⟨C_M, hCMpos, N₀, _hN03, hMert⟩ := inv_totient_le_mertens_log
  let x_pp : ℝ := max 16 (max (2 * (N₀ : ℝ) + 4) (2 * (a.natAbs : ℝ) + 4))
  refine ⟨100 + 36 * C_M, by positivity, x_pp, le_max_left _ _, ?_⟩
  intro x t Q hx ht3 htx hQ1 hQx Qs hQs
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hAabsLe : (a.natAbs : ℝ) ≤ x := by
    have : 2 * (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    linarith
  have hN0Le : N₀ ≤ ⌊2 * x⌋₊ := by
    have : (N₀ : ℝ) ≤ 2 * x := by
      have h1 : 2 * (N₀ : ℝ) + 4 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      linarith
    exact Nat.le_floor this
  let PP : Finset ℕ := (Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hEachQ : ∀ q ∈ Qs,
      |thetaDisc a t q - psiDisc a t q| ≤
        (∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), Real.log x) +
        (1 / (Nat.totient q : ℝ)) * (∑ n ∈ PP, ArithmeticFunction.vonMangoldt n) := by
    intro q hq
    have hq1 : 1 ≤ q := (Nat.le_floor hQ1).trans (Finset.mem_Icc.mp (hQs hq)).1
    have hSplit1 :
        (∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
            ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
            Real.log (p : ℝ)) =
        ∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), ArithmeticFunction.vonMangoldt n := by
      have h1 := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)))
        Nat.Prime ArithmeticFunction.vonMangoldt).symm
      have hPrEq : (∑ p ∈ ((Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt p) =
          ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
            Real.log (p : ℝ) := by
        refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]; tauto) fun p hp => ?_
        exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1
      have hNotPrEq : (∑ n ∈ ((Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).filter (fun n : ℕ => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n) =
          ∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), ArithmeticFunction.vonMangoldt n := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro n hn
          obtain ⟨hnPP, hdvd⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnI, hnp, _⟩ := Finset.mem_filter.mp hnPP
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, hdvd⟩, hnp⟩
        · intro n hn hnot
          obtain ⟨hn1, hnp⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn1
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, hnp, hne⟩, hdvd⟩)
      linarith [h1, hPrEq, hNotPrEq]
    have hSplit2 :
        (∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
            Real.log (p : ℝ)) =
        ∑ n ∈ PP.filter (fun n : ℕ => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n := by
      have h1 := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n q))
        Nat.Prime ArithmeticFunction.vonMangoldt).symm
      have hPrEq : (∑ p ∈ ((Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n q)).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt p) =
          ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
            Real.log (p : ℝ) := by
        refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]; tauto) fun p hp => ?_
        exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1
      have hNotPrEq : (∑ n ∈ ((Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n q)).filter (fun n : ℕ => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n) =
          ∑ n ∈ PP.filter (fun n : ℕ => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro n hn
          obtain ⟨hnPP, hcop⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnI, hnp, _⟩ := Finset.mem_filter.mp hnPP
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, hcop⟩, hnp⟩
        · intro n hn hnot
          obtain ⟨hn1, hnp⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnI, hcop⟩ := Finset.mem_filter.mp hn1
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, hnp, hne⟩, hcop⟩)
      linarith [h1, hPrEq, hNotPrEq]
    have hDiffEq : thetaDisc a t q - psiDisc a t q =
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ PP.filter (fun n : ℕ => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), ArithmeticFunction.vonMangoldt n) := by
      have hSplit2' := congrArg (fun r => (1 / (Nat.totient q : ℝ)) * r) hSplit2
      rw [mul_sub] at hSplit2'
      dsimp [thetaDisc, psiDisc]
      linarith [hSplit1, hSplit2']
    rw [hDiffEq]
    have hNonneg1 : 0 ≤ (1 / (Nat.totient q : ℝ)) *
        (∑ n ∈ PP.filter (fun n : ℕ => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hNonneg2 : 0 ≤ ∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
        ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hBound1 : (∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
        ArithmeticFunction.vonMangoldt n) ≤
        ∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), Real.log x := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
      have hnLe : (n : ℝ) ≤ x := ((Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans
        (Nat.floor_le (by linarith))).trans htx
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnLe)
    have hBound2 : (∑ n ∈ PP.filter (fun n : ℕ => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n) ≤
        ∑ n ∈ PP, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hTri : |(1 / (Nat.totient q : ℝ)) *
        (∑ n ∈ PP.filter (fun n : ℕ => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), ArithmeticFunction.vonMangoldt n)| ≤
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ PP.filter (fun n : ℕ => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), ArithmeticFunction.vonMangoldt n) := by
      rw [abs_le]; constructor <;> linarith
    have hPhiNn : (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) := by positivity
    have hMul2 := mul_le_mul_of_nonneg_left hBound2 hPhiNn
    linarith
  have hPPcard : (PP.card : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 2) * Real.log x := by
    let Pmax : ℕ := ⌊Real.sqrt x⌋₊
    let Kmax : ℕ := Nat.log 2 ⌊x⌋₊
    have hSub : PP ⊆ ((Finset.Icc 2 Pmax) ×ˢ (Finset.Icc 2 Kmax)).image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      obtain ⟨hnI, hnp, hvm⟩ := Finset.mem_filter.mp hn
      obtain ⟨_hn1, hnT⟩ := Finset.mem_Icc.mp hnI
      have hnLeX : n ≤ ⌊x⌋₊ := hnT.trans (Nat.floor_mono htx)
      have hpp : IsPrimePow n := by
        by_contra hnot
        exact hvm (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      obtain ⟨p, k, hpNat, _hkPos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra! hlt
        have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hnp
        exact hnp hpNat
      have hpSq : p ^ 2 ≤ ⌊x⌋₊ := (Nat.pow_le_pow_right hpNat.pos hk2).trans hnLeX
      have hpLe : p ≤ Pmax := by
        apply Nat.le_floor
        rw [Real.le_sqrt (Nat.cast_nonneg p) hxPos.le]
        exact (by exact_mod_cast hpSq : (p : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hxPos.le)
      have hkLe : k ≤ Kmax := by
        have h2k : 2 ^ k ≤ ⌊x⌋₊ := (Nat.pow_le_pow_left hpNat.two_le k).trans hnLeX
        have h1 := Nat.log_mono_right (b := 2) h2k
        rwa [Nat.log_pow (by norm_num)] at h1
      exact Finset.mem_image.mpr ⟨(p, k),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpNat.two_le, hpLe⟩,
          Finset.mem_Icc.mpr ⟨hk2, hkLe⟩⟩, rfl⟩
    have hc1 : PP.card ≤ Pmax * Kmax := by
      calc
        PP.card ≤ (((Finset.Icc 2 Pmax) ×ˢ (Finset.Icc 2 Kmax)).image (fun pk => pk.1 ^ pk.2)).card :=
          Finset.card_le_card hSub
        _ ≤ ((Finset.Icc 2 Pmax) ×ˢ (Finset.Icc 2 Kmax)).card := Finset.card_image_le
        _ = (Finset.Icc 2 Pmax).card * (Finset.Icc 2 Kmax).card := Finset.card_product _ _
        _ ≤ Pmax * Kmax := Nat.mul_le_mul (by simp [Nat.card_Icc]) (by simp [Nat.card_Icc])
    have hPmaxR : (Pmax : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Nat.floor_le (Real.sqrt_nonneg x)
    have hKmaxR : (Kmax : ℝ) ≤ 2 * Real.log x := by
      have h2pow : ((2 ^ Kmax : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne')).trans
          (Nat.floor_le hxPos.le)
      have hlog := Real.log_le_log (by positivity) h2pow
      rw [Nat.cast_pow, Real.log_pow] at hlog
      norm_num at hlog
      have hL2 : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [hlog, hL2, hlogXpos]
    have hcR : (PP.card : ℝ) ≤ (Pmax : ℝ) * (Kmax : ℝ) := by exact_mod_cast hc1
    calc
      (PP.card : ℝ) ≤ (Pmax : ℝ) * (Kmax : ℝ) := hcR
      _ ≤ x ^ ((1 : ℝ) / 2) * (2 * Real.log x) := mul_le_mul hPmaxR hKmaxR (Nat.cast_nonneg _) (by positivity)
      _ = 2 * x ^ ((1 : ℝ) / 2) * Real.log x := by ring
  have hSum1 : (∑ q ∈ Qs, ∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), Real.log x) ≤
      64 * x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + 2 * Q * Real.log x := by
    have hSwap : (∑ q ∈ Qs, ∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), Real.log x) =
        ∑ n ∈ PP, (Real.log x) * ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hSwap]
    have hSplitA := (Finset.sum_filter_add_sum_filter_not PP (fun n : ℕ => (n : ℤ) = a)
      (fun n : ℕ => Real.log x * ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ))).symm
    rw [hSplitA]
    have hEqPart : (∑ n ∈ PP.filter (fun n : ℕ => (n : ℤ) = a),
        Real.log x * ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) ≤
        2 * Q * Real.log x := by
      have hSub1 : PP.filter (fun n : ℕ => (n : ℤ) = a) ⊆ {a.natAbs} := by
        intro n hn
        have heq : (n : ℤ) = a := (Finset.mem_filter.mp hn).2
        rw [Finset.mem_singleton]
        omega
      have hQscard : (Qs.card : ℝ) ≤ 2 * Q := by
        have h1 : Qs.card ≤ ⌊2 * Q⌋₊ := by
          calc
            Qs.card ≤ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card := Finset.card_le_card hQs
            _ ≤ ⌊2 * Q⌋₊ := by simp [Nat.card_Icc]; omega
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      calc
        _ ≤ ∑ _n ∈ ({a.natAbs} : Finset ℕ), (Real.log x * (Qs.card : ℝ)) := by
          refine (Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
              hlogXpos.le).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hSub1 (fun _ _ _ => by positivity)
        _ = Real.log x * (Qs.card : ℝ) := by simp
        _ ≤ Real.log x * (2 * Q) := mul_le_mul_of_nonneg_left hQscard hlogXpos.le
        _ = 2 * Q * Real.log x := by ring
    have hNePart : (∑ n ∈ PP.filter (fun n : ℕ => ¬ (n : ℤ) = a),
        Real.log x * ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) ≤
        64 * x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 := by
      have hEachN : ∀ n ∈ PP.filter (fun n : ℕ => ¬ (n : ℤ) = a),
          Real.log x * ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
            32 * x ^ ((1 : ℝ) / 3) * Real.log x := by
        intro n hn
        obtain ⟨hnPP, hne⟩ := Finset.mem_filter.mp hn
        let m : ℕ := ((n : ℤ) - a).natAbs
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hSubDiv : Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) ⊆ m.divisors := by
          intro q hq
          obtain ⟨_hqQs, hdvd⟩ := Finset.mem_filter.mp hq
          have hdvdN : q ∣ m := Int.natCast_dvd.mp hdvd
          exact Nat.mem_divisors.mpr ⟨hdvdN, by omega⟩
        have hcard : ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
            16 * (m : ℝ) ^ ((1 : ℝ) / 3) :=
          (Nat.cast_le.mpr (Finset.card_le_card hSubDiv)).trans (divisors_card_le_16_rpow_third hm1)
        have hmLe2x : (m : ℝ) ≤ 2 * x := by
          have hnI := (Finset.mem_filter.mp hnPP).1
          have hnLe : (n : ℝ) ≤ x := ((Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans
            (Nat.floor_le (by linarith))).trans htx
          have hmZ : (m : ℝ) ≤ (n : ℝ) + (a.natAbs : ℝ) := by
            have : m ≤ n + a.natAbs := by dsimp [m]; omega
            exact_mod_cast this
          linarith
        have h2x13 : (m : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * x ^ ((1 : ℝ) / 3) := by
          calc
            (m : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * x) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hmLe2x (by norm_num)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) :=
              Real.mul_rpow (by norm_num) hxPos.le
            _ ≤ 2 * x ^ ((1 : ℝ) / 3) := by
              have h213 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
                simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
                  (show (1 : ℝ) / 3 ≤ 1 by norm_num)
              exact mul_le_mul_of_nonneg_right h213 (by positivity)
        have hcard2 : ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
            32 * x ^ ((1 : ℝ) / 3) := by linarith [hcard, h2x13]
        have := mul_le_mul_of_nonneg_left hcard2 hlogXpos.le
        linarith
      calc
        _ ≤ ∑ _n ∈ PP.filter (fun n : ℕ => ¬ (n : ℤ) = a), (32 * x ^ ((1 : ℝ) / 3) * Real.log x) :=
          Finset.sum_le_sum hEachN
        _ = ((PP.filter (fun n : ℕ => ¬ (n : ℤ) = a)).card : ℝ) * (32 * x ^ ((1 : ℝ) / 3) * Real.log x) := by
          simp
        _ ≤ (PP.card : ℝ) * (32 * x ^ ((1 : ℝ) / 3) * Real.log x) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
            (by positivity)
        _ ≤ (2 * x ^ ((1 : ℝ) / 2) * Real.log x) * (32 * x ^ ((1 : ℝ) / 3) * Real.log x) :=
          mul_le_mul_of_nonneg_right hPPcard (by positivity)
        _ = 64 * x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 := by
          have hpow : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 3) = x ^ ((5 : ℝ) / 6) := by
            rw [← Real.rpow_add hxPos]; norm_num
          nlinarith [hpow]
    linarith [hEqPart, hNePart]
  have hSumInvPhi : (∑ q ∈ Qs, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ 6 * C_M * Real.log x := by
    have hEachPhi : ∀ q ∈ Qs, (1 : ℝ) / (Nat.totient q : ℝ) ≤
        2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ) := by
      intro q hq
      obtain ⟨hqLo, hqHi⟩ := Finset.mem_Icc.mp (hQs hq)
      have hq1 : 1 ≤ q := (Nat.le_floor hQ1).trans hqLo
      have hqLe2x : q ≤ ⌊2 * x⌋₊ := hqHi.trans (Nat.floor_mono (by linarith))
      have h1 := hMert ⌊2 * x⌋₊ q hN0Le hq1 hqLe2x
      have hlog2x : Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log x := by
        have hle : (⌊2 * x⌋₊ : ℝ) ≤ x ^ 2 := by
          have := Nat.floor_le (show 0 ≤ 2 * x by linarith)
          nlinarith [hx16]
        calc
          Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ Real.log (x ^ 2) :=
            Real.log_le_log (by exact_mod_cast (show 0 < ⌊2 * x⌋₊ by omega)) hle
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have hqGe : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqLo
      have hFlPos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hQ1)
      calc
        (1 : ℝ) / (Nat.totient q : ℝ)
            ≤ C_M * Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) / (q : ℝ) := h1
        _ ≤ C_M * (2 * Real.log x) / (q : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2x hCMpos.le) (by positivity)
        _ ≤ C_M * (2 * Real.log x) / (⌊Q⌋₊ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hFlPos hqGe
        _ = 2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ) := by ring
    have hCardQs : (Qs.card : ℝ) ≤ 3 * (⌊Q⌋₊ : ℝ) := by
      have h1 : Qs.card ≤ ⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ := by
        have := Finset.card_le_card hQs
        simpa [Nat.card_Icc] using this
      have h2 : ⌊2 * Q⌋₊ ≤ 2 * ⌊Q⌋₊ + 1 := by
        have hlt : 2 * Q < 2 * ((⌊Q⌋₊ : ℝ) + 1) := by linarith [Nat.lt_floor_add_one Q]
        have hfl : (⌊2 * Q⌋₊ : ℝ) < 2 * (⌊Q⌋₊ : ℝ) + 2 := (Nat.floor_le (by positivity)).trans_lt (by linarith)
        have hnat : ⌊2 * Q⌋₊ < 2 * ⌊Q⌋₊ + 2 := by exact_mod_cast hfl
        omega
      have hFlPos : 1 ≤ ⌊Q⌋₊ := Nat.le_floor hQ1
      have h3 : Qs.card ≤ 3 * ⌊Q⌋₊ := by omega
      exact_mod_cast h3
    calc
      (∑ q ∈ Qs, (1 : ℝ) / (Nat.totient q : ℝ))
          ≤ ∑ _q ∈ Qs, (2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ)) := Finset.sum_le_sum hEachPhi
      _ = (Qs.card : ℝ) * (2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ)) := by simp
      _ ≤ (3 * (⌊Q⌋₊ : ℝ)) * (2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_right hCardQs (by positivity)
      _ = 6 * C_M * Real.log x := by
        have hFlPos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hQ1)
        field_simp [hFlPos.ne']; ring
  have hSumPP : (∑ n ∈ PP, ArithmeticFunction.vonMangoldt n) ≤ 2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
    calc
      (∑ n ∈ PP, ArithmeticFunction.vonMangoldt n)
          ≤ ∑ _n ∈ PP, Real.log x := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnI := (Finset.mem_filter.mp hn).1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
        have hnLe : (n : ℝ) ≤ x := ((Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans
          (Nat.floor_le (by linarith))).trans htx
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnLe)
      _ = (PP.card : ℝ) * Real.log x := by simp
      _ ≤ (2 * x ^ ((1 : ℝ) / 2) * Real.log x) * Real.log x :=
        mul_le_mul_of_nonneg_right hPPcard hlogXpos.le
      _ = 2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by ring
  have hLogLe3 : Real.log x ≤ 3 * x ^ ((1 : ℝ) / 3) := by
    have h1 : Real.log (x ^ ((1 : ℝ) / 3)) ≤ x ^ ((1 : ℝ) / 3) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxPos _)
    rw [Real.log_rpow hxPos] at h1
    linarith
  have hSecond : (∑ q ∈ Qs, (1 : ℝ) / (Nat.totient q : ℝ)) *
      (∑ n ∈ PP, ArithmeticFunction.vonMangoldt n) ≤
      36 * C_M * x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 := by
    have h1 := mul_le_mul hSumInvPhi hSumPP
      (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    have hPow : x ^ ((1 : ℝ) / 2) * Real.log x ≤ 3 * x ^ ((5 : ℝ) / 6) := by
      calc
        x ^ ((1 : ℝ) / 2) * Real.log x ≤ x ^ ((1 : ℝ) / 2) * (3 * x ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hLogLe3 (by positivity)
        _ = 3 * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 3)) := by ring
        _ = 3 * x ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add hxPos]; norm_num
    have h2 : (6 * C_M * Real.log x) * (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2) =
        12 * C_M * (x ^ ((1 : ℝ) / 2) * Real.log x) * (Real.log x) ^ 2 := by ring
    have h3 : 12 * C_M * (x ^ ((1 : ℝ) / 2) * Real.log x) * (Real.log x) ^ 2 ≤
        12 * C_M * (3 * x ^ ((5 : ℝ) / 6)) * (Real.log x) ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (sq_nonneg _)
    linarith [h1, h2, h3]
  calc
    (∑ q ∈ Qs, |thetaDisc a t q - psiDisc a t q|)
        ≤ ∑ q ∈ Qs, ((∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), Real.log x) +
            (1 / (Nat.totient q : ℝ)) * (∑ n ∈ PP, ArithmeticFunction.vonMangoldt n)) :=
          Finset.sum_le_sum hEachQ
    _ = (∑ q ∈ Qs, ∑ n ∈ PP.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), Real.log x) +
        (∑ q ∈ Qs, (1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ PP, ArithmeticFunction.vonMangoldt n) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ (64 * x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + 2 * Q * Real.log x) +
        36 * C_M * x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 := add_le_add hSum1 hSecond
    _ ≤ (100 + 36 * C_M) * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) := by
          have hnn1 : 0 ≤ x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 := by positivity
          have hnn2 : 0 ≤ Q * Real.log x := by positivity
          nlinarith [hnn1, hnn2, hCMpos]


private lemma sum_Ioc_partition {u : ℕ → ℕ} (hu : ∀ j, u j ≤ u (j + 1)) (K : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc (u 0) (u K), f n) =
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (u j) (u (j + 1)), f n := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hMono : u 0 ≤ u k := by
      clear ih
      induction k with
      | zero => exact le_refl _
      | succ m ihm => exact ihm.trans (hu m)
    have hDisj : Disjoint (Finset.Ioc (u 0) (u k)) (Finset.Ioc (u k) (u (k + 1))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have := (Finset.mem_Ioc.mp h1).2
      have := (Finset.mem_Ioc.mp h2).1
      omega
    have hUnion : Finset.Ioc (u 0) (u (k + 1)) =
        Finset.Ioc (u 0) (u k) ∪ Finset.Ioc (u k) (u (k + 1)) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_union]
      have := hu k
      omega
    rw [hUnion, Finset.sum_union hDisj]




private lemma piDisc_short_interval_identity (a : ℤ) {x T₀ : ℝ} (hT0 : 3 ≤ T₀) (hT0x : T₀ ≤ x)
    {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    let t : ℕ → ℝ := fun j => T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
    let u : ℕ → ℕ := fun j => ⌊t j⌋₊
    piDisc a x q =
      ((((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)) -
      (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ) +
      (∑ j ∈ Finset.range K, (1 / Real.log (t j)) * (thetaDisc a (t (j + 1)) q - thetaDisc a (t j) q)) -
      (∑ j ∈ Finset.range K,
        (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          (Real.log (p : ℝ) / Real.log (t j) - 1))) +
      (1 / (Nat.totient q : ℝ)) *
        (∑ j ∈ Finset.range K,
          (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
            (Real.log (p : ℝ) / Real.log (t j) - 1))) := by
  intro t u
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have htMono : ∀ j, t j ≤ t (j + 1) := by
    intro j; dsimp [t]
    have hdiff : 0 ≤ (x - T₀) / (K : ℝ) := div_nonneg (by linarith) hKR.le
    calc
      T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
          ≤ T₀ + (j : ℝ) * (x - T₀) / (K : ℝ) + (x - T₀) / (K : ℝ) := by linarith
      _ = T₀ + ((j + 1 : ℕ) : ℝ) * (x - T₀) / (K : ℝ) := by push_cast; ring
  have huMono : ∀ j, u j ≤ u (j + 1) := fun j => Nat.floor_mono (htMono j)
  have hu0 : u 0 = ⌊T₀⌋₊ := by dsimp [u, t]; simp
  have huK : u K = ⌊x⌋₊ := by
    dsimp [u, t]
    have : T₀ + (K : ℝ) * (x - T₀) / (K : ℝ) = x := by field_simp [hKR.ne']; ring
    rw [this]
  have hu0LeK : u 0 ≤ u K := by rw [hu0, huK]; exact Nat.floor_mono hT0x
  have hSplitIcc : ∀ (P : ℕ → Prop) [DecidablePred P],
      (((Finset.Icc 1 (u K)).filter P).card : ℝ) =
        (((Finset.Icc 1 (u 0)).filter P).card : ℝ) +
        (((Finset.Ioc (u 0) (u K)).filter P).card : ℝ) := by
    intro P _
    have hU : Finset.Icc 1 (u K) = Finset.Icc 1 (u 0) ∪ Finset.Ioc (u 0) (u K) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      have h1 : 1 ≤ u 0 := by rw [hu0]; exact Nat.le_floor (by norm_num; linarith)
      omega
    have hD : Disjoint ((Finset.Icc 1 (u 0)).filter P) ((Finset.Ioc (u 0) (u K)).filter P) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hU, Finset.filter_union, Finset.card_union_of_disjoint hD]; push_cast; ring
  have hDiffSum : ∀ (j : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ),
      (∑ p ∈ (Finset.Icc 1 (u (j + 1))).filter P, f p) -
      (∑ p ∈ (Finset.Icc 1 (u j)).filter P, f p) =
      ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter P, f p := by
    intro j P _ f
    have h1 : 1 ≤ u j := by
      have : T₀ ≤ t j := by
        dsimp [t]
        have : 0 ≤ (j : ℝ) * (x - T₀) / (K : ℝ) := by positivity
        linarith
      exact Nat.le_floor (by norm_num; linarith)
    have hU : Finset.Icc 1 (u (j + 1)) = Finset.Icc 1 (u j) ∪ Finset.Ioc (u j) (u (j + 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      have := huMono j; omega
    have hD : Disjoint ((Finset.Icc 1 (u j)).filter P) ((Finset.Ioc (u j) (u (j + 1))).filter P) := by
      rw [Finset.disjoint_left]; intro n ha hb
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
      omega
    rw [hU, Finset.filter_union, Finset.sum_union hD]; ring
  have hThetaStep : ∀ j ∈ Finset.range K,
      (1 / Real.log (t j)) * (thetaDisc a (t (j + 1)) q - thetaDisc a (t j) q) =
      (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
        Real.log (p : ℝ) / Real.log (t j)) -
      (1 / (Nat.totient q : ℝ)) *
        (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
          Real.log (p : ℝ) / Real.log (t j)) := by
    intro j _
    have hA := hDiffSum j (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) (fun p => Real.log (p : ℝ))
    have hB := hDiffSum j (fun p : ℕ => p.Prime ∧ Nat.Coprime p q) (fun p => Real.log (p : ℝ))
    have hB' := congrArg (fun r => (1 / (Nat.totient q : ℝ)) * r) hB
    rw [mul_sub] at hB'
    have hDiff : thetaDisc a (t (j + 1)) q - thetaDisc a (t j) q =
        (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          Real.log (p : ℝ)) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
            Real.log (p : ℝ)) := by
      dsimp [thetaDisc, u] at hA hB' ⊢
      linarith [hA, hB']
    rw [hDiff, mul_sub]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    · rw [← mul_assoc, mul_comm (1 / Real.log (t j)) (1 / (Nat.totient q : ℝ)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
  have hCancelAP :
      (∑ j ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          Real.log (p : ℝ) / Real.log (t j)) -
      (∑ j ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          (Real.log (p : ℝ) / Real.log (t j) - 1)) =
      (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hEach : ∀ j ∈ Finset.range K,
        (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          Real.log (p : ℝ) / Real.log (t j)) -
        (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          (Real.log (p : ℝ) / Real.log (t j) - 1)) =
        ∑ p ∈ Finset.Ioc (u j) (u (j + 1)),
          if (p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) then (1 : ℝ) else 0 := by
      intro j _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_congr rfl hEach, ← sum_Ioc_partition huMono K, ← Finset.sum_filter]
    simp
  have hCancelCop :
      (∑ j ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
          Real.log (p : ℝ) / Real.log (t j)) -
      (∑ j ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
          (Real.log (p : ℝ) / Real.log (t j) - 1)) =
      (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q)).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hEach : ∀ j ∈ Finset.range K,
        (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
          Real.log (p : ℝ) / Real.log (t j)) -
        (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
          (Real.log (p : ℝ) / Real.log (t j) - 1)) =
        ∑ p ∈ Finset.Ioc (u j) (u (j + 1)),
          if (p.Prime ∧ Nat.Coprime p q) then (1 : ℝ) else 0 := by
      intro j _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_congr rfl hEach, ← sum_Ioc_partition huMono K, ← Finset.sum_filter]
    simp
  have hSplitCop :
      (((Finset.Ioc (u 0) (u K)).filter Nat.Prime).card : ℝ) =
      (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q)).card : ℝ) +
      (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) := by
    have hU : ((Finset.Ioc (u 0) (u K)).filter Nat.Prime).filter (fun p : ℕ => Nat.Coprime p q) ∪
        ((Finset.Ioc (u 0) (u K)).filter Nat.Prime).filter (fun p : ℕ => ¬ Nat.Coprime p q) =
        (Finset.Ioc (u 0) (u K)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have h1 : ((Finset.Ioc (u 0) (u K)).filter Nat.Prime).card =
        (((Finset.Ioc (u 0) (u K)).filter Nat.Prime).filter (fun p : ℕ => Nat.Coprime p q)).card +
        (((Finset.Ioc (u 0) (u K)).filter Nat.Prime).filter (fun p : ℕ => ¬ Nat.Coprime p q)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), hU]
    have hE1 : ((Finset.Ioc (u 0) (u K)).filter Nat.Prime).filter (fun p : ℕ => Nat.Coprime p q) =
        (Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q) := by
      ext p; simp only [Finset.mem_filter]; tauto
    have hE2 : ((Finset.Ioc (u 0) (u K)).filter Nat.Prime).filter (fun p : ℕ => ¬ Nat.Coprime p q) =
        (Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hE1, hE2] at h1
    exact_mod_cast h1
  rw [Finset.sum_congr rfl hThetaStep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp [piDisc]
  rw [← huK, hSplitIcc (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
    hSplitIcc Nat.Prime, hSplitCop, ← hCancelAP, ← hCancelCop]
  ring



private lemma piDisc_short_interval_abs_le (a : ℤ) {x T₀ A : ℝ}
    (hlogPos : 0 < Real.log x) (hT0ge3 : 3 ≤ T₀) (hT0leX : T₀ ≤ x)
    (hLogT0ge : (1 / 2) * Real.log x ≤ Real.log T₀) {K : ℕ} (hK1 : 1 ≤ K) (q : ℕ)
    (hLogVar :
      let t : ℕ → ℝ := fun j => T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
      let u : ℕ → ℕ := fun j => ⌊t j⌋₊
      ∀ j ∈ Finset.range K, ∀ p ∈ Finset.Ioc (u j) (u (j + 1)),
        0 ≤ Real.log (p : ℝ) / Real.log (t j) - 1 ∧
        Real.log (p : ℝ) / Real.log (t j) - 1 ≤ 4 / (Real.log x) ^ (A + 3)) :
    let t : ℕ → ℝ := fun j => T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
    let u : ℕ → ℕ := fun j => ⌊t j⌋₊
    |piDisc a x q| ≤
      (((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) +
      (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) +
      (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ) +
      (∑ j ∈ Finset.range K, (2 / Real.log x) *
        (|thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q| + |psiDisc a (t (j + 1)) q| +
         |thetaDisc a (t j) q - psiDisc a (t j) q| + |psiDisc a (t j) q|)) +
      (4 / (Real.log x) ^ (A + 3)) *
        ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
         (⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) := by
  intro t u
  dsimp only at hLogVar
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hId := piDisc_short_interval_identity a hT0ge3 hT0leX hK1 q
  dsimp only at hId
  have htLo : ∀ j, T₀ ≤ t j := fun j => by
    dsimp [t]
    have : 0 ≤ (j : ℝ) * (x - T₀) / (K : ℝ) := by positivity
    linarith
  have hThetaTri :
      |∑ j ∈ Finset.range K, (1 / Real.log (t j)) * (thetaDisc a (t (j + 1)) q - thetaDisc a (t j) q)| ≤
      ∑ j ∈ Finset.range K, (2 / Real.log x) *
        (|thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q| + |psiDisc a (t (j + 1)) q| +
         |thetaDisc a (t j) q - psiDisc a (t j) q| + |psiDisc a (t j) q|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _hj => ?_)
    have htjLo : T₀ ≤ t j := htLo j
    have hlogTjGe : (1 / 2) * Real.log x ≤ Real.log (t j) :=
      hLogT0ge.trans (Real.log_le_log (by linarith) htjLo)
    have hlogTjPos : 0 < Real.log (t j) := by linarith
    have hInvLe : |1 / Real.log (t j)| ≤ 2 / Real.log x := by
      rw [abs_of_pos (div_pos one_pos hlogTjPos)]
      have h1 : 1 / Real.log (t j) ≤ 1 / ((1 / 2) * Real.log x) :=
        one_div_le_one_div_of_le (by positivity) hlogTjGe
      have hEq : 1 / ((1 / 2) * Real.log x) = 2 / Real.log x := by field_simp [hlogPos.ne']
      linarith
    have hAbsDiff : |thetaDisc a (t (j + 1)) q - thetaDisc a (t j) q| ≤
        |thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q| + |psiDisc a (t (j + 1)) q| +
        |thetaDisc a (t j) q - psiDisc a (t j) q| + |psiDisc a (t j) q| := by
      have h1 := abs_sub (thetaDisc a (t (j + 1)) q) (thetaDisc a (t j) q)
      have h2 := abs_add_le (thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q) (psiDisc a (t (j + 1)) q)
      have h3 := abs_add_le (thetaDisc a (t j) q - psiDisc a (t j) q) (psiDisc a (t j) q)
      have h2' : thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q + psiDisc a (t (j + 1)) q =
          thetaDisc a (t (j + 1)) q := by ring
      have h3' : thetaDisc a (t j) q - psiDisc a (t j) q + psiDisc a (t j) q =
          thetaDisc a (t j) q := by ring
      rw [h2'] at h2; rw [h3'] at h3
      linarith
    rw [abs_mul]
    exact mul_le_mul hInvLe hAbsDiff (abs_nonneg _) (by positivity)
  have huMono : ∀ j, u j ≤ u (j + 1) := fun j => Nat.floor_mono (by
    dsimp [t]
    have hdiff : 0 ≤ (x - T₀) / (K : ℝ) := div_nonneg (by linarith) hKRpos.le
    calc
      T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
          ≤ T₀ + (j : ℝ) * (x - T₀) / (K : ℝ) + (x - T₀) / (K : ℝ) := by linarith
      _ = T₀ + ((j + 1 : ℕ) : ℝ) * (x - T₀) / (K : ℝ) := by push_cast; ring)
  have huKeq : u K = ⌊x⌋₊ := by
    dsimp [u, t]
    have : T₀ + (K : ℝ) * (x - T₀) / (K : ℝ) = x := by field_simp [hKRpos.ne']; ring
    rw [this]
  have hLogAP :
      |∑ j ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          (Real.log (p : ℝ) / Real.log (t j) - 1)| ≤
      (4 / (Real.log x) ^ (A + 3)) *
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
          (Real.log (p : ℝ) / Real.log (t j) - 1) :=
      Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun p hp =>
        (hLogVar j hj p (Finset.mem_filter.mp hp).1).1
    rw [abs_of_nonneg hnn]
    calc
      _ ≤ ∑ j ∈ Finset.range K,
            ∑ p ∈ Finset.Ioc (u j) (u (j + 1)),
              if (p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) then 4 / (Real.log x) ^ (A + 3) else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum fun p hp => (hLogVar j hj p (Finset.mem_filter.mp hp).1).2
      _ = ∑ p ∈ Finset.Ioc (u 0) (u K),
            if (p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) then 4 / (Real.log x) ^ (A + 3) else 0 :=
        (sum_Ioc_partition huMono K _).symm
      _ = (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) *
            (4 / (Real.log x) ^ (A + 3)) := by rw [← Finset.sum_filter]; simp
      _ ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) *
            (4 / (Real.log x) ^ (A + 3)) := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
        intro p hp
        obtain ⟨hpI, hpr, hdvd⟩ := Finset.mem_filter.mp hp
        rw [huKeq] at hpI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Finset.mem_Ioc.mp hpI).2⟩, hdvd⟩
      _ = _ := by ring
  have hLogCop :
      |(1 / (Nat.totient q : ℝ)) *
        (∑ j ∈ Finset.range K,
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
            (Real.log (p : ℝ) / Real.log (t j) - 1))| ≤
      (4 / (Real.log x) ^ (A + 3)) * ((⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) := by
    have hnn : 0 ≤ (1 / (Nat.totient q : ℝ)) *
        (∑ j ∈ Finset.range K,
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
            (Real.log (p : ℝ) / Real.log (t j) - 1)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun p hp =>
        (hLogVar j hj p (Finset.mem_filter.mp hp).1).1)
    rw [abs_of_nonneg hnn]
    have hInner :
        (∑ j ∈ Finset.range K,
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
            (Real.log (p : ℝ) / Real.log (t j) - 1)) ≤
        (4 / (Real.log x) ^ (A + 3)) * (⌊x⌋₊ : ℝ) := by
      calc
        _ ≤ ∑ j ∈ Finset.range K,
              ∑ p ∈ Finset.Ioc (u j) (u (j + 1)),
                if (p.Prime ∧ Nat.Coprime p q) then 4 / (Real.log x) ^ (A + 3) else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum fun p hp => (hLogVar j hj p (Finset.mem_filter.mp hp).1).2
        _ = ∑ p ∈ Finset.Ioc (u 0) (u K),
              if (p.Prime ∧ Nat.Coprime p q) then 4 / (Real.log x) ^ (A + 3) else 0 :=
          (sum_Ioc_partition huMono K _).symm
        _ = (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q)).card : ℝ) *
              (4 / (Real.log x) ^ (A + 3)) := by rw [← Finset.sum_filter]; simp
        _ ≤ (⌊x⌋₊ : ℝ) * (4 / (Real.log x) ^ (A + 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : ((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q)).card ≤ ⌊x⌋₊ := by
            calc
              _ ≤ (Finset.Ioc (u 0) (u K)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ ≤ u K := by simp [Nat.card_Ioc]
              _ = ⌊x⌋₊ := huKeq
          exact_mod_cast hc
        _ = _ := by ring
    have h1 := mul_le_mul_of_nonneg_left hInner (show 0 ≤ 1 / (Nat.totient q : ℝ) by positivity)
    linarith [show (1 / (Nat.totient q : ℝ)) * ((4 / (Real.log x) ^ (A + 3)) * (⌊x⌋₊ : ℝ)) =
      (4 / (Real.log x) ^ (A + 3)) * ((⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) by ring]
  have hLowTri :
      |((((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ))| ≤
      (((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) +
      (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) := by
    have hnn1 : 0 ≤ (((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by positivity
    have hnn2 : 0 ≤ (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith
  have hDivQnn : 0 ≤ (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ) := by
    positivity
  let X1 : ℝ := (((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) -
    (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)
  let X2 : ℝ := (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ)
  let X3 : ℝ := ∑ j ∈ Finset.range K, (1 / Real.log (t j)) * (thetaDisc a (t (j + 1)) q - thetaDisc a (t j) q)
  let X4 : ℝ := ∑ j ∈ Finset.range K,
    ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)),
      (Real.log (p : ℝ) / Real.log (t j) - 1)
  let X5 : ℝ := (1 / (Nat.totient q : ℝ)) *
    (∑ j ∈ Finset.range K,
      ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q),
        (Real.log (p : ℝ) / Real.log (t j) - 1))
  have hIdX : piDisc a x q = X1 - X2 + X3 - X4 + X5 := hId
  rw [hIdX]
  have hT1 := abs_add_le (X1 - X2 + X3 - X4) X5
  have hT2 := abs_sub (X1 - X2 + X3) X4
  have hT3 := abs_add_le (X1 - X2) X3
  have hT4 := abs_sub X1 X2
  have hX2abs : |X2| = X2 := abs_of_nonneg hDivQnn
  have h5tri : |X1 - X2 + X3 - X4 + X5| ≤ |X1| + X2 + |X3| + |X4| + |X5| := by linarith
  have hX1le : |X1| ≤ (((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) +
      (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) := hLowTri
  have hX3le : |X3| ≤ ∑ j ∈ Finset.range K, (2 / Real.log x) *
        (|thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q| + |psiDisc a (t (j + 1)) q| +
         |thetaDisc a (t j) q - psiDisc a (t j) q| + |psiDisc a (t j) q|) := hThetaTri
  have hX4le : |X4| ≤ (4 / (Real.log x) ^ (A + 3)) *
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := hLogAP
  have hX5le : |X5| ≤ (4 / (Real.log x) ^ (A + 3)) * ((⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) := hLogCop
  have hSum45 : |X4| + |X5| ≤ (4 / (Real.log x) ^ (A + 3)) *
        ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
         (⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) := by
    rw [mul_add]; exact add_le_add hX4le hX5le
  linarith



private lemma cor13_goodQ_psiDisc_le (a : ℤ) {δ η e_small A' C_may x Q t : ℝ}
    {GoodQ Qset' : Finset ℕ}
    (hδ0 : 0 < δ) (hδ55 : δ < (1 : ℝ) / 55) (hη0 : 0 < η) (hη1 : η ≤ δ / 500)
    (heSmall200 : e_small ≤ η / 200) (hA'0 : 0 < A') (hCmayPos : 0 < C_may)
    (hx16 : 16 ≤ x) (hPowEta : 4 ≤ x ^ (η / 200)) (hQ1 : 1 ≤ Q) (hQhi : Q ≤ x ^ ((1 : ℝ) / 2 + δ))
    (ht3 : 3 ≤ t) (htHi : t ≤ x) (htPow : x ^ (1 - e_small) ≤ t)
    (hLogTge : (1 / 2) * Real.log x ≤ Real.log t)
    (hGoodMem : ∀ q ∈ GoodQ,
      q ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ ∧ Nat.Coprime q a.natAbs ∧
      ∃ d ∈ q.divisors,
        x ^ (2 * δ + η / 2) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η)) (x ^ ((1 : ℝ) / 2 - 19 * δ - η)))
    (hQsetMem : ∀ q : ℕ,
      1 ≤ q → q ≤ ⌊t ^ (((1 : ℝ) / 2) + (δ + η / 40))⌋₊ → Nat.Coprime q a.natAbs →
      (∃ d ∈ q.divisors,
        t ^ (2 * (δ + η / 40) + (η / 4) / 2) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ min (t ^ ((1 : ℝ) / 10 - 7 * (δ + η / 40) / 5 - (η / 4)))
                      (t ^ ((1 : ℝ) / 2 - 19 * (δ + η / 40) - (η / 4)))) →
      q ∈ Qset')
    (hP1t : (∑ q ∈ Qset', |psiDisc a t q|) ≤ C_may * t / (Real.log t) ^ A') :
    (∑ q ∈ GoodQ, |psiDisc a t q|) ≤ (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A' := by
  have hxPos : 0 < x := by linarith
  have htPos : 0 < t := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  let δ' : ℝ := δ + η / 40
  let η' : ℝ := η / 4
  let D₁ : ℝ := x ^ (2 * δ + η / 2)
  let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η)) (x ^ ((1 : ℝ) / 2 - 19 * δ - η))
  let D₁' : ℝ := t ^ (2 * δ' + η' / 2)
  let D₂' : ℝ := min (t ^ ((1 : ℝ) / 10 - 7 * δ' / 5 - η')) (t ^ ((1 : ℝ) / 2 - 19 * δ' - η'))
  have hSubQ' : GoodQ ⊆ Qset' := by
    intro q hq
    obtain ⟨hqI, hcop, d, hdDiv, hdLo, hdHi⟩ := hGoodMem q hq
    obtain ⟨hqLo, hqHi⟩ := Finset.mem_Icc.mp hqI
    have hq1 : 1 ≤ q := (Nat.le_floor hQ1).trans hqLo
    have hqLe2Q : (q : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 2 + δ) :=
      ((Nat.cast_le.mpr hqHi).trans (Nat.floor_le (by positivity))).trans (by linarith)
    have hqLeT : (q : ℝ) ≤ t ^ (((1 : ℝ) / 2) + δ') := by
      have h1 : x ^ ((1 - e_small) * ((1 : ℝ) / 2 + δ')) ≤ t ^ ((1 : ℝ) / 2 + δ') := by
        rw [Real.rpow_mul hxPos.le]
        exact Real.rpow_le_rpow (by positivity) htPow (by dsimp [δ']; positivity)
      have hExp : ((1 : ℝ) / 2 + δ) + η / 200 ≤ (1 - e_small) * ((1 : ℝ) / 2 + δ') := by
        dsimp [δ']
        have hδ'le1 : (1 : ℝ) / 2 + (δ + η / 40) ≤ 1 := by linarith
        have hmul := mul_le_mul heSmall200 hδ'le1 (by linarith) (by positivity)
        linarith
      have h2 : 2 * x ^ ((1 : ℝ) / 2 + δ) ≤ x ^ (((1 : ℝ) / 2 + δ) + η / 200) := by
        rw [Real.rpow_add hxPos ((1 : ℝ) / 2 + δ) (η / 200), mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [hPowEta]) (Real.rpow_nonneg hxPos.le _)
      have h3 : x ^ (((1 : ℝ) / 2 + δ) + η / 200) ≤ x ^ ((1 - e_small) * ((1 : ℝ) / 2 + δ')) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hExp
      exact (hqLe2Q.trans h2).trans (h3.trans h1)
    have hD1'le : D₁' ≤ D₁ := by
      dsimp [D₁', D₁]
      have h1 : t ^ (2 * δ' + η' / 2) ≤ x ^ (2 * δ' + η' / 2) :=
        Real.rpow_le_rpow htPos.le htHi (by dsimp [δ', η']; positivity)
      have h2 : x ^ (2 * δ' + η' / 2) ≤ x ^ (2 * δ + η / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [δ', η']; linarith)
      exact h1.trans h2
    have hD2le' : D₂ ≤ D₂' := by
      dsimp [D₂, D₂']
      refine le_min ?_ ?_
      · refine (min_le_left _ _).trans ?_
        have h1 : x ^ ((1 - e_small) * ((1 : ℝ) / 10 - 7 * δ' / 5 - η')) ≤
            t ^ ((1 : ℝ) / 10 - 7 * δ' / 5 - η') := by
          rw [Real.rpow_mul hxPos.le]
          exact Real.rpow_le_rpow (by positivity) htPow (by dsimp [δ', η']; linarith)
        have hExp : (1 : ℝ) / 10 - 7 * δ / 5 - η ≤
            (1 - e_small) * ((1 : ℝ) / 10 - 7 * δ' / 5 - η') := by
          dsimp [δ', η']
          have hle1 : (1 : ℝ) / 10 - 7 * (δ + η / 40) / 5 - η / 4 ≤ 1 := by linarith
          have hge0 : 0 ≤ (1 : ℝ) / 10 - 7 * (δ + η / 40) / 5 - η / 4 := by linarith
          have hmul := mul_le_mul heSmall200 hle1 hge0 (by positivity)
          linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hExp).trans h1
      · refine (min_le_right _ _).trans ?_
        have h1 : x ^ ((1 - e_small) * ((1 : ℝ) / 2 - 19 * δ' - η')) ≤
            t ^ ((1 : ℝ) / 2 - 19 * δ' - η') := by
          rw [Real.rpow_mul hxPos.le]
          exact Real.rpow_le_rpow (by positivity) htPow (by dsimp [δ', η']; linarith)
        have hExp : (1 : ℝ) / 2 - 19 * δ - η ≤
            (1 - e_small) * ((1 : ℝ) / 2 - 19 * δ' - η') := by
          dsimp [δ', η']
          have hle1 : (1 : ℝ) / 2 - 19 * (δ + η / 40) - η / 4 ≤ 1 := by linarith
          have hge0 : 0 ≤ (1 : ℝ) / 2 - 19 * (δ + η / 40) - η / 4 := by linarith
          have hmul := mul_le_mul heSmall200 hle1 hge0 (by positivity)
          linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hExp).trans h1
    exact hQsetMem q hq1 (Nat.le_floor hqLeT) hcop ⟨d, hdDiv, hD1'le.trans hdLo, hdHi.trans hD2le'⟩
  have hStep1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => |psiDisc a t q|)
    hSubQ' (fun _ _ _ => abs_nonneg _)
  have hLogTpos : 0 < Real.log t := by linarith [hLogTge, hlogPos]
  have hStep3 : C_may * t / (Real.log t) ^ A' ≤ (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A' := by
    have h1 : C_may * t / (Real.log t) ^ A' ≤ C_may * x / ((1 / 2) * Real.log x) ^ A' := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htHi hCmayPos.le)
        (Real.rpow_nonneg hLogTpos.le _)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) hLogTge (by positivity))
    have h2 : ((1 / 2) * Real.log x) ^ A' = ((2 : ℝ) ^ A')⁻¹ * (Real.log x) ^ A' := by
      rw [Real.mul_rpow (by norm_num) hlogPos.le, one_div, Real.inv_rpow (by norm_num)]
    rw [h2] at h1
    have h3 : C_may * x / (((2 : ℝ) ^ A')⁻¹ * (Real.log x) ^ A') =
        (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A' := by
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) A').ne',
        (Real.rpow_pos_of_pos hlogPos A').ne']
    exact h1.trans_eq h3
  exact (hStep1.trans hP1t).trans hStep3


private lemma cor13_logVar_bound {x T₀ A : ℝ} {K : ℕ}
    (hxPos : 0 < x) (hlogX100 : 100 ≤ Real.log x) (hT0ge3 : 3 ≤ T₀) (hT0leX : T₀ ≤ x)
    (hLogT0ge : (1 / 2) * Real.log x ≤ Real.log T₀) (hK1 : 1 ≤ K)
    (hKgeHalf : (1 / 2) * (Real.log x) ^ (2 * A + 6) ≤ (K : ℝ))
    (hT0def : T₀ = x / (Real.log x) ^ (A + 3)) :
    let t : ℕ → ℝ := fun j => T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
    let u : ℕ → ℕ := fun j => ⌊t j⌋₊
    ∀ j ∈ Finset.range K, ∀ p ∈ Finset.Ioc (u j) (u (j + 1)),
      0 ≤ Real.log (p : ℝ) / Real.log (t j) - 1 ∧
      Real.log (p : ℝ) / Real.log (t j) - 1 ≤ 4 / (Real.log x) ^ (A + 3) := by
  intro t u j _hj p hp
  have hlogPos : 0 < Real.log x := by linarith
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have htjLo : T₀ ≤ t j := by
    dsimp [t]
    have : 0 ≤ (j : ℝ) * (x - T₀) / (K : ℝ) := by positivity
    linarith
  have htj1Lo : T₀ ≤ t (j + 1) := by
    dsimp [t]
    have : 0 ≤ ((j + 1 : ℕ) : ℝ) * (x - T₀) / (K : ℝ) := by positivity
    linarith
  have htjPos : 0 < t j := by linarith
  have hlogTjPos : 0 < Real.log (t j) := Real.log_pos (by linarith)
  have hpGt : t j < (p : ℝ) := by
    have h1 : u j + 1 ≤ p := (Finset.mem_Ioc.mp hp).1
    have h2 : t j < (u j : ℝ) + 1 := Nat.lt_floor_add_one (t j)
    have h1' : (u j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    linarith
  have hpLe : (p : ℝ) ≤ t (j + 1) := by
    have h1 : p ≤ u (j + 1) := (Finset.mem_Ioc.mp hp).2
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
  have hlogLo : Real.log (t j) ≤ Real.log (p : ℝ) := Real.log_le_log htjPos hpGt.le
  constructor
  · rw [sub_nonneg, one_le_div hlogTjPos]; exact hlogLo
  · have hlogHi : Real.log (p : ℝ) - Real.log (t j) ≤ (x - T₀) / ((K : ℝ) * T₀) := by
      have h1 : Real.log (p : ℝ) - Real.log (t j) ≤ Real.log (t (j + 1)) - Real.log (t j) := by
        linarith [Real.log_le_log (by linarith) hpLe]
      have h2 : Real.log (t (j + 1)) - Real.log (t j) = Real.log (t (j + 1) / t j) :=
        (Real.log_div (by linarith) htjPos.ne').symm
      have h3 : Real.log (t (j + 1) / t j) ≤ t (j + 1) / t j - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h4 : t (j + 1) / t j - 1 = (x - T₀) / ((K : ℝ) * t j) := by
        have hdiff : t (j + 1) - t j = (x - T₀) / (K : ℝ) := by
          dsimp [t]; push_cast; ring
        field_simp [htjPos.ne', hKRpos.ne']
        have := congrArg (fun r => r * (K : ℝ)) hdiff
        have hKmul : (x - T₀) / (K : ℝ) * (K : ℝ) = x - T₀ := div_mul_cancel₀ _ hKRpos.ne'
        linarith
      have h5 : (x - T₀) / ((K : ℝ) * t j) ≤ (x - T₀) / ((K : ℝ) * T₀) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_left htjLo hKRpos.le)
      linarith
    have hStep : (Real.log (p : ℝ) - Real.log (t j)) / Real.log (t j) ≤
        ((x - T₀) / ((K : ℝ) * T₀)) / ((1 / 2) * Real.log x) := by
      have hlogTjGe : (1 / 2) * Real.log x ≤ Real.log (t j) :=
        hLogT0ge.trans (Real.log_le_log (by linarith) htjLo)
      calc
        (Real.log (p : ℝ) - Real.log (t j)) / Real.log (t j)
            ≤ ((x - T₀) / ((K : ℝ) * T₀)) / Real.log (t j) :=
          div_le_div_of_nonneg_right hlogHi hlogTjPos.le
        _ ≤ ((x - T₀) / ((K : ℝ) * T₀)) / ((1 / 2) * Real.log x) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogTjGe
    have hSimpl : ((x - T₀) / ((K : ℝ) * T₀)) / ((1 / 2) * Real.log x) ≤
        4 / (Real.log x) ^ (A + 3) := by
      have hxT0 : x - T₀ ≤ x := by linarith
      have hKT0 : (1 / 2) * (Real.log x) ^ (A + 3) * x ≤ (K : ℝ) * T₀ := by
        rw [hT0def]
        have hmul := mul_le_mul_of_nonneg_right hKgeHalf (show 0 ≤ x / (Real.log x) ^ (A + 3) by positivity)
        have hpow : (Real.log x) ^ (2 * A + 6) = (Real.log x) ^ (A + 3) * (Real.log x) ^ (A + 3) := by
          rw [← Real.rpow_add hlogPos]; congr 1; ring
        rw [hpow] at hmul
        have hEq : (1 / 2) * ((Real.log x) ^ (A + 3) * (Real.log x) ^ (A + 3)) *
            (x / (Real.log x) ^ (A + 3)) = (1 / 2) * (Real.log x) ^ (A + 3) * x := by
          field_simp [(Real.rpow_pos_of_pos hlogPos (A + 3)).ne']
        linarith
      have h1 : (x - T₀) / ((K : ℝ) * T₀) ≤ x / ((1 / 2) * (Real.log x) ^ (A + 3) * x) :=
        (div_le_div_of_nonneg_right hxT0 (by positivity)).trans
          (div_le_div_of_nonneg_left hxPos.le (by positivity) hKT0)
      have h2 : x / ((1 / 2) * (Real.log x) ^ (A + 3) * x) = 2 / (Real.log x) ^ (A + 3) := by
        field_simp [hxPos.ne', (Real.rpow_pos_of_pos hlogPos (A + 3)).ne']
      have h3 : (2 / (Real.log x) ^ (A + 3)) / ((1 / 2) * Real.log x) ≤ 4 / (Real.log x) ^ (A + 3) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hle4 : (2 : ℝ) ≤ 4 * ((1 / 2) * Real.log x) := by linarith [hlogX100]
        calc
          2 * (Real.log x) ^ (A + 3)
              ≤ (4 * ((1 / 2) * Real.log x)) * (Real.log x) ^ (A + 3) :=
            mul_le_mul_of_nonneg_right hle4 (by positivity)
          _ = 4 * ((Real.log x) ^ (A + 3) * ((1 / 2) * Real.log x)) := by ring
      exact (div_le_div_of_nonneg_right (h1.trans_eq h2) (by positivity)).trans h3
    have hEqDiv : Real.log (p : ℝ) / Real.log (t j) - 1 =
        (Real.log (p : ℝ) - Real.log (t j)) / Real.log (t j) := by
      field_simp [hlogTjPos.ne']
    rw [hEqDiv]
    exact hStep.trans hSimpl


private lemma cor13_combine_five_terms {x Q T₀ δ A A' C_M C_pp C_may B_const S : ℝ}
    (hδ0 : 0 < δ) (hδ55 : δ < (1 : ℝ) / 55) (hA0 : 0 < A) (hA'eq : A' = 3 * A + 10)
    (hCMpos : 0 < C_M) (hCppPos : 0 < C_pp) (hCmayPos : 0 < C_may) (hBconstPos : 0 < B_const)
    (hBdef : 100 + 40 * C_M + 20 * C_pp + 16 * (2 : ℝ) ^ A' * C_may ≤ B_const)
    (hx16 : 16 ≤ x) (hlogX100 : 100 ≤ Real.log x) (hLogBig : 4 * B_const / δ ≤ Real.log x)
    (hLogPP : (Real.log x) ^ (3 * A + 12) ≤ x ^ ((1 : ℝ) / 12)) (hX12 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 12))
    (hQ1 : 1 ≤ Q) (hQhi : Q ≤ x ^ ((1 : ℝ) / 2 + δ)) (hQleX : Q ≤ x)
    (hT0def : T₀ = x / (Real.log x) ^ (A + 3))
    (hS : S ≤ (3 * T₀ + 6 * Q) + (6 * C_M * T₀ * Real.log x) +
      (192 * C_M * x ^ ((1 : ℝ) / 3) * Real.log x) +
      (4 * (Real.log x) ^ (2 * A + 5) *
        (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
         (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A')) +
      ((4 / (Real.log x) ^ (A + 3)) * (3 * x + 6 * Q + 6 * C_M * x * Real.log x))) :
    S ≤ (δ / 2) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hX56 : x ^ ((5 : ℝ) / 6) * (Real.log x) ^ (2 * A + 7) ≤ x / (Real.log x) ^ (A + 1) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos _)]
    calc
      x ^ ((5 : ℝ) / 6) * (Real.log x) ^ (2 * A + 7) * (Real.log x) ^ (A + 1)
          = x ^ ((5 : ℝ) / 6) * (Real.log x) ^ (3 * A + 8) := by
            rw [mul_assoc, ← Real.rpow_add hlogPos]; congr 2; ring
      _ ≤ x ^ ((5 : ℝ) / 6) * (Real.log x) ^ (3 * A + 12) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLogGe1 (by linarith)) (by positivity)
      _ ≤ x ^ ((5 : ℝ) / 6) * x ^ ((1 : ℝ) / 12) :=
        mul_le_mul_of_nonneg_left hLogPP (by positivity)
      _ = x ^ ((11 : ℝ) / 12) := by rw [← Real.rpow_add hxPos]; norm_num
      _ ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (11 : ℝ) / 12 ≤ 1 by norm_num)
  have hQpow : Q * (Real.log x) ^ (2 * A + 6) ≤ x / (Real.log x) ^ (A + 1) := by
    have hQ56 : Q ≤ x ^ ((5 : ℝ) / 6) :=
      hQhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hLogMono : (Real.log x) ^ (2 * A + 6) ≤ (Real.log x) ^ (2 * A + 7) :=
      Real.rpow_le_rpow_of_exponent_le hLogGe1 (by linarith)
    exact (mul_le_mul hQ56 hLogMono (by positivity) (by positivity)).trans hX56
  have hPow1 : (Real.log x) ^ (A + 1) ≤ (Real.log x) ^ (A + 3) :=
    Real.rpow_le_rpow_of_exponent_le hLogGe1 (by linarith)
  have hPow2 : (Real.log x) ^ (A + 1) ≤ (Real.log x) ^ (A + 2) :=
    Real.rpow_le_rpow_of_exponent_le hLogGe1 (by linarith)
  have hQleXdiv : Q ≤ x / (Real.log x) ^ (A + 1) := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ (2 * A + 6) := Real.one_le_rpow hLogGe1 (by linarith)
    nlinarith [hQpow, h1, hQ1]
  have hB1 : 3 * T₀ + 6 * Q ≤ 9 * (x / (Real.log x) ^ (A + 1)) := by
    have hT0le : T₀ ≤ x / (Real.log x) ^ (A + 1) := by
      rw [hT0def]; exact div_le_div_of_nonneg_left hxPos.le (by positivity) hPow1
    linarith [hT0le, hQleXdiv]
  have hB2 : 6 * C_M * T₀ * Real.log x ≤ 6 * C_M * (x / (Real.log x) ^ (A + 1)) := by
    have hEq : T₀ * Real.log x = x / (Real.log x) ^ (A + 2) := by
      rw [hT0def, show A + 3 = (A + 2) + 1 by ring, Real.rpow_add hlogPos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']
    have h1 : x / (Real.log x) ^ (A + 2) ≤ x / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left hxPos.le (by positivity) hPow2
    have h2 : 6 * C_M * T₀ * Real.log x = 6 * C_M * (T₀ * Real.log x) := by ring
    rw [h2, hEq]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hB3 : 192 * C_M * x ^ ((1 : ℝ) / 3) * Real.log x ≤
      3 * C_M * (x / (Real.log x) ^ (A + 1)) := by
    have hx12le : (64 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      have h2 : (16 : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 12)) ^ 2 := pow_le_pow_left₀ (by norm_num) hX12 2
      have h3 : (x ^ ((1 : ℝ) / 12)) ^ 2 = x ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; norm_num
      have h4 : x ^ ((1 : ℝ) / 6) ≤ x ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have h64 : 64 * (x ^ ((1 : ℝ) / 3) * Real.log x) ≤ x / (Real.log x) ^ (A + 1) := by
      have hmul : 64 * (x ^ ((1 : ℝ) / 3) * Real.log x) ≤ x ^ ((5 : ℝ) / 6) * Real.log x := by
        have h1 := mul_le_mul_of_nonneg_right hx12le (show 0 ≤ x ^ ((1 : ℝ) / 3) * Real.log x by positivity)
        have hEq : x ^ ((1 : ℝ) / 2) * (x ^ ((1 : ℝ) / 3) * Real.log x) =
            x ^ ((5 : ℝ) / 6) * Real.log x := by
          rw [← mul_assoc, ← Real.rpow_add hxPos]; norm_num
        linarith
      have h2 : x ^ ((5 : ℝ) / 6) * Real.log x ≤ x ^ ((5 : ℝ) / 6) * (Real.log x) ^ (2 * A + 7) :=
        mul_le_mul_of_nonneg_left
          (by simpa using Real.rpow_le_rpow_of_exponent_le hLogGe1 (show (1 : ℝ) ≤ 2 * A + 7 by linarith))
          (by positivity)
      exact (hmul.trans h2).trans hX56
    have hEq : 192 * C_M * x ^ ((1 : ℝ) / 3) * Real.log x =
        3 * C_M * (64 * (x ^ ((1 : ℝ) / 3) * Real.log x)) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left h64 (by positivity)
  have hB4 : 4 * (Real.log x) ^ (2 * A + 5) *
        (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
         (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') ≤
      (8 * C_pp + 4 * (2 : ℝ) ^ A' * C_may) * (x / (Real.log x) ^ (A + 1)) := by
    have h4a : 4 * (Real.log x) ^ (2 * A + 5) * (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2)) ≤
        4 * C_pp * (x / (Real.log x) ^ (A + 1)) := by
      have hEq : 4 * (Real.log x) ^ (2 * A + 5) * (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2)) =
          4 * C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ (2 * A + 7)) := by
        rw [show (2 * A + 7 : ℝ) = (2 * A + 5) + 2 by ring, Real.rpow_add hlogPos (2 * A + 5) 2, Real.rpow_two]; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hX56 (by positivity)
    have h4b : 4 * (Real.log x) ^ (2 * A + 5) * (C_pp * (Q * Real.log x)) ≤
        4 * C_pp * (x / (Real.log x) ^ (A + 1)) := by
      have hEq : 4 * (Real.log x) ^ (2 * A + 5) * (C_pp * (Q * Real.log x)) =
          4 * C_pp * (Q * (Real.log x) ^ (2 * A + 6)) := by
        rw [show (2 * A + 6 : ℝ) = (2 * A + 5) + 1 by ring, Real.rpow_add hlogPos (2 * A + 5) 1, Real.rpow_one]; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hQpow (by positivity)
    have h4c : 4 * (Real.log x) ^ (2 * A + 5) * ((2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') ≤
        4 * (2 : ℝ) ^ A' * C_may * (x / (Real.log x) ^ (A + 1)) := by
      have hEq : 4 * (Real.log x) ^ (2 * A + 5) * ((2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') =
          4 * (2 : ℝ) ^ A' * C_may * (x / (Real.log x) ^ (A + 5)) := by
        have hsp : (Real.log x) ^ A' = (Real.log x) ^ (2 * A + 5) * (Real.log x) ^ (A + 5) := by
          rw [hA'eq, ← Real.rpow_add hlogPos]; congr 1; ring
        rw [hsp]
        field_simp [(Real.rpow_pos_of_pos hlogPos (2 * A + 5)).ne',
          (Real.rpow_pos_of_pos hlogPos (A + 5)).ne']
      rw [hEq]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hxPos.le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hLogGe1 (by linarith))) (by positivity)
    linarith
  have hB5 : (4 / (Real.log x) ^ (A + 3)) * (3 * x + 6 * Q + 6 * C_M * x * Real.log x) ≤
      (36 + 24 * C_M) * (x / (Real.log x) ^ (A + 1)) := by
    have h1 : 3 * x + 6 * Q ≤ 9 * x := by linarith [hQleX]
    have h5a : (4 / (Real.log x) ^ (A + 3)) * (3 * x + 6 * Q) ≤ 36 * (x / (Real.log x) ^ (A + 1)) := by
      calc
        _ ≤ (4 / (Real.log x) ^ (A + 3)) * (9 * x) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 36 * (x / (Real.log x) ^ (A + 3)) := by ring
        _ ≤ 36 * (x / (Real.log x) ^ (A + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hxPos.le (by positivity) hPow1) (by norm_num)
    have h5b : (4 / (Real.log x) ^ (A + 3)) * (6 * C_M * x * Real.log x) ≤
        24 * C_M * (x / (Real.log x) ^ (A + 1)) := by
      have hEq : (4 / (Real.log x) ^ (A + 3)) * (6 * C_M * x * Real.log x) =
          24 * C_M * (x / (Real.log x) ^ (A + 2)) := by
        rw [show A + 3 = (A + 2) + 1 by ring, Real.rpow_add hlogPos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']; ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hxPos.le (by positivity) hPow2) (by positivity)
    linarith
  have hTotB : S ≤ B_const * (x / (Real.log x) ^ (A + 1)) := by
    have h1 : S ≤ (9 + 6 * C_M + 3 * C_M + 8 * C_pp + 4 * (2 : ℝ) ^ A' * C_may + 36 + 24 * C_M) *
        (x / (Real.log x) ^ (A + 1)) := by
      linarith [hS, hB1, hB2, hB3, hB4, hB5]
    have hCle : 9 + 6 * C_M + 3 * C_M + 8 * C_pp + 4 * (2 : ℝ) ^ A' * C_may + 36 + 24 * C_M ≤ B_const := by
      have h2pow : 0 ≤ (2 : ℝ) ^ A' * C_may := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hCle (by positivity))
  have hLogFinal : B_const / Real.log x ≤ δ / 2 := by
    rw [div_le_iff₀ hlogPos]
    have hmul := (div_le_iff₀ hδ0).mp hLogBig
    nlinarith [hmul, hBconstPos, hδ0]
  have hStepFin : B_const * (x / (Real.log x) ^ (A + 1)) = (B_const / Real.log x) * (x / (Real.log x) ^ A) := by
    rw [Real.rpow_add hlogPos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']
  rw [hStepFin] at hTotB
  calc
    S ≤ (B_const / Real.log x) * (x / (Real.log x) ^ A) := hTotB
    _ ≤ (δ / 2) * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_right hLogFinal (by positivity)
    _ = (δ / 2) * x / (Real.log x) ^ A := by ring


private lemma cor13_sum_piDisc_goodQ_le (a : ℤ)
    {δ η e_small A A' C_M C_pp C_may B_const x Q : ℝ} {GoodQ : Finset ℕ}
    (hδ0 : 0 < δ) (hδ55 : δ < (1 : ℝ) / 55) (hη0 : 0 < η) (hη1 : η ≤ δ / 500)
    (heSmall200 : e_small ≤ η / 200) (_heSmall100 : e_small ≤ (1 : ℝ) / 100)
    (hA0 : 0 < A) (hA'eq : A' = 3 * A + 10)
    (hCMpos : 0 < C_M) (hCppPos : 0 < C_pp) (hCmayPos : 0 < C_may) (hBconstPos : 0 < B_const)
    (hBdef : 100 + 40 * C_M + 20 * C_pp + 16 * (2 : ℝ) ^ A' * C_may ≤ B_const)
    (hx16 : 16 ≤ x) (hlogX100 : 100 ≤ Real.log x) (hLogBig : 4 * B_const / δ ≤ Real.log x)
    (_hPowEta : 4 ≤ x ^ (η / 200)) (hLogSmall : (Real.log x) ^ (A + 3) ≤ x ^ e_small)
    (hLogPP : (Real.log x) ^ (3 * A + 12) ≤ x ^ ((1 : ℝ) / 12)) (hX12 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 12))
    (hQ1 : 1 ≤ Q) (hQhi : Q ≤ x ^ ((1 : ℝ) / 2 + δ))
    (hGoodSub : GoodQ ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊)
    (hSumInvPhi : (∑ q ∈ GoodQ, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ 6 * C_M * Real.log x)
    (hPPx : ∀ y : ℝ, 3 ≤ y → y ≤ x →
      (∑ q ∈ GoodQ, |thetaDisc a y q - psiDisc a y q|) ≤
        C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x))
    (hEndPsiFn : ∀ y : ℝ, 3 ≤ y → y ≤ x → x ^ (1 - e_small) ≤ y → (1 / 2) * Real.log x ≤ Real.log y →
      (∑ q ∈ GoodQ, |psiDisc a y q|) ≤ (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') :
    (∑ q ∈ GoodQ, |piDisc a x q|) ≤ (δ / 2) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := by linarith
  let T₀ : ℝ := x / (Real.log x) ^ (A + 3)
  let K : ℕ := ⌊(Real.log x) ^ (2 * A + 6)⌋₊
  let t : ℕ → ℝ := fun j => T₀ + (j : ℝ) * (x - T₀) / (K : ℝ)
  let u : ℕ → ℕ := fun j => ⌊t j⌋₊
  have hT0GePow : x ^ (1 - e_small) ≤ T₀ := by
    dsimp [T₀]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos _)]
    calc
      x ^ (1 - e_small) * (Real.log x) ^ (A + 3)
          ≤ x ^ (1 - e_small) * x ^ e_small :=
        mul_le_mul_of_nonneg_left hLogSmall (by positivity)
      _ = x := by rw [← Real.rpow_add hxPos]; ring_nf; exact Real.rpow_one x
  have hT0ge3 : 3 ≤ T₀ := by
    have h2 : x ^ ((1 : ℝ) / 12) ≤ x ^ (1 - e_small) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith [hX12, h2, hT0GePow]
  have hT0leX : T₀ ≤ x :=
    div_le_self hxPos.le (Real.one_le_rpow (by linarith) (by linarith))
  have hKge2 : 2 ≤ K := by
    apply Nat.le_floor
    have : (2 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hK1 : 1 ≤ K := by omega
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKgeHalf : (1 / 2) * (Real.log x) ^ (2 * A + 6) ≤ (K : ℝ) := by
    have h1 : (Real.log x) ^ (2 * A + 6) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKge2
    linarith
  have hKlePow : (K : ℝ) ≤ (Real.log x) ^ (2 * A + 6) := Nat.floor_le (by positivity)
  have htRange : ∀ j ∈ Finset.Icc 0 K, T₀ ≤ t j ∧ t j ≤ x := by
    intro j hj
    have hjLe : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    dsimp [t]
    constructor
    · have : 0 ≤ (j : ℝ) * (x - T₀) / (K : ℝ) := by positivity
      linarith
    · have h1 : (j : ℝ) * (x - T₀) / (K : ℝ) ≤ (K : ℝ) * (x - T₀) / (K : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjLe (by linarith)) hKRpos.le
      have h2 : (K : ℝ) * (x - T₀) / (K : ℝ) = x - T₀ := by field_simp [hKRpos.ne']
      linarith
  have hLogT0ge : (1 / 2) * Real.log x ≤ Real.log T₀ := by
    have h1 : Real.log (x ^ (1 - e_small)) ≤ Real.log T₀ :=
      Real.log_le_log (by positivity) hT0GePow
    rw [Real.log_rpow hxPos] at h1
    nlinarith [h1, _heSmall100, hlogPos]
  have hQleX : Q ≤ x := by
    have h1 : x ^ ((1 : ℝ) / 2 + δ) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h1
    exact hQhi.trans h1
  have hGoodCard : (GoodQ.card : ℝ) ≤ 3 * (⌊Q⌋₊ : ℝ) := by
    have h1 : GoodQ.card ≤ ⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ := by
      have := Finset.card_le_card hGoodSub; simpa [Nat.card_Icc] using this
    have h2 : ⌊2 * Q⌋₊ ≤ 2 * ⌊Q⌋₊ + 1 := by
      have hlt : 2 * Q < 2 * ((⌊Q⌋₊ : ℝ) + 1) := by linarith [Nat.lt_floor_add_one Q]
      have hfl : (⌊2 * Q⌋₊ : ℝ) < 2 * (⌊Q⌋₊ : ℝ) + 2 := (Nat.floor_le (by positivity)).trans_lt (by linarith)
      have hnat : ⌊2 * Q⌋₊ < 2 * ⌊Q⌋₊ + 2 := by exact_mod_cast hfl
      omega
    have hFl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor hQ1
    exact_mod_cast (show GoodQ.card ≤ 3 * ⌊Q⌋₊ by omega)
  have hGoodCardQ : (GoodQ.card : ℝ) ≤ 3 * Q :=
    hGoodCard.trans (by linarith [Nat.floor_le (show 0 ≤ Q by linarith)])
  have hSumAPCard : ∀ M : ℕ,
      (∑ q ∈ GoodQ, (((Finset.Icc 1 M).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) ≤
        3 * (M : ℝ) + 6 * Q := by
    intro M
    have hFlPos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hQ1)
    have hEach : ∀ q ∈ GoodQ,
        (((Finset.Icc 1 M).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
          (M : ℝ) / (⌊Q⌋₊ : ℝ) + 2 := by
      intro q hq
      have hqLo := (Finset.mem_Icc.mp (hGoodSub hq)).1
      have hq1 : 1 ≤ q := (Nat.le_floor hQ1).trans hqLo
      have h1 := card_ap_Icc_le M q a hq1
      have h2 : (M : ℝ) / (q : ℝ) ≤ (M : ℝ) / (⌊Q⌋₊ : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) hFlPos (by exact_mod_cast hqLo)
      linarith
    calc
      _ ≤ ∑ _q ∈ GoodQ, ((M : ℝ) / (⌊Q⌋₊ : ℝ) + 2) := Finset.sum_le_sum hEach
      _ = (GoodQ.card : ℝ) * ((M : ℝ) / (⌊Q⌋₊ : ℝ)) + (GoodQ.card : ℝ) * 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (3 * (⌊Q⌋₊ : ℝ)) * ((M : ℝ) / (⌊Q⌋₊ : ℝ)) + (3 * Q) * 2 := add_le_add (mul_le_mul_of_nonneg_right hGoodCard (by positivity)) (by linarith [hGoodCardQ])

      _ = 3 * (M : ℝ) + 6 * Q := by field_simp [hFlPos.ne']; ring
  have hLogVar : ∀ j ∈ Finset.range K, ∀ p ∈ Finset.Ioc (u j) (u (j + 1)),
      0 ≤ Real.log (p : ℝ) / Real.log (t j) - 1 ∧
      Real.log (p : ℝ) / Real.log (t j) - 1 ≤ 4 / (Real.log x) ^ (A + 3) :=
    cor13_logVar_bound hxPos hlogX100 hT0ge3 hT0leX hLogT0ge hK1 hKgeHalf rfl
  have hEndPsi : ∀ j ∈ Finset.Icc 0 K,
      (∑ q ∈ GoodQ, |psiDisc a (t j) q|) ≤ (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A' := by
    intro j hj
    obtain ⟨htjLo, htjHi⟩ := htRange j hj
    exact hEndPsiFn (t j) (hT0ge3.trans htjLo) htjHi (hT0GePow.trans htjLo)
      (hLogT0ge.trans (Real.log_le_log (by linarith) htjLo))
  have hEachPi : ∀ q ∈ GoodQ,
      |piDisc a x q| ≤
        (((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) +
        (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) +
        (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ) +
        (∑ j ∈ Finset.range K, (2 / Real.log x) *
          (|thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q| + |psiDisc a (t (j + 1)) q| +
           |thetaDisc a (t j) q - psiDisc a (t j) q| + |psiDisc a (t j) q|)) +
        (4 / (Real.log x) ^ (A + 3)) *
          ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
           (⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) :=
    fun q _ => piDisc_short_interval_abs_le a hlogPos hT0ge3 hT0leX hLogT0ge hK1 q hLogVar
  have hSum5 := Finset.sum_le_sum hEachPi
  simp only [Finset.sum_add_distrib] at hSum5
  have hP1bound : (∑ q ∈ GoodQ, (((Finset.Icc 1 (u 0)).filter
      (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ)) ≤ 3 * T₀ + 6 * Q := by
    have hsub : ∀ q ∈ GoodQ,
        (((Finset.Icc 1 (u 0)).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) ≤
        (((Finset.Icc 1 (u 0)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by
      intro q _
      refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
      obtain ⟨h1, _, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    have hu0Le : (u 0 : ℝ) ≤ T₀ := by
      have : u 0 = ⌊T₀⌋₊ := by dsimp [u, t]; simp
      rw [this]; exact Nat.floor_le (by linarith)
    exact ((Finset.sum_le_sum hsub).trans (hSumAPCard (u 0))).trans (by linarith)
  have hP2bound : (∑ q ∈ GoodQ, (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) /
      (Nat.totient q : ℝ)) ≤ 6 * C_M * T₀ * Real.log x := by
    have hcard : (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) ≤ T₀ := by
      have hc : ((Finset.Icc 1 (u 0)).filter Nat.Prime).card ≤ u 0 := by
        calc
          _ ≤ (Finset.Icc 1 (u 0)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = u 0 := by simp [Nat.card_Icc]
      have hu0Le : (u 0 : ℝ) ≤ T₀ := by
        have : u 0 = ⌊T₀⌋₊ := by dsimp [u, t]; simp
        rw [this]; exact Nat.floor_le (by linarith)
      exact (Nat.cast_le.mpr hc).trans hu0Le
    calc
      (∑ q ∈ GoodQ, (((Finset.Icc 1 (u 0)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ))
          ≤ ∑ q ∈ GoodQ, T₀ * ((1 : ℝ) / (Nat.totient q : ℝ)) := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
      _ = T₀ * (∑ q ∈ GoodQ, (1 : ℝ) / (Nat.totient q : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ T₀ * (6 * C_M * Real.log x) := mul_le_mul_of_nonneg_left hSumInvPhi (by linarith)
      _ = 6 * C_M * T₀ * Real.log x := by ring
  have hP3bound : (∑ q ∈ GoodQ, (((Finset.Ioc (u 0) (u K)).filter
      (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ)) ≤
      192 * C_M * x ^ ((1 : ℝ) / 3) * Real.log x := by
    have hEach : ∀ q ∈ GoodQ,
        (((Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) ≤
          32 * x ^ ((1 : ℝ) / 3) := by
      intro q hq
      have hqLo := (Finset.mem_Icc.mp (hGoodSub hq)).1
      have hqHi := (Finset.mem_Icc.mp (hGoodSub hq)).2
      have hq1 : 1 ≤ q := (Nat.le_floor hQ1).trans hqLo
      have hSubDiv : (Finset.Ioc (u 0) (u K)).filter (fun p : ℕ => p.Prime ∧ ¬ Nat.Coprime p q) ⊆ q.divisors := by
        intro p hp
        obtain ⟨_, hpr, hncop⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_divisors.mpr ⟨not_not.mp (hpr.coprime_iff_not_dvd.not.mp hncop), by omega⟩
      have h1 := (Nat.cast_le.mpr (Finset.card_le_card hSubDiv)).trans (divisors_card_le_16_rpow_third hq1)
      have hq2x : (q : ℝ) ≤ 2 * x :=
        ((Nat.cast_le.mpr hqHi).trans (Nat.floor_le (by positivity))).trans (by linarith)
      have h213 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show (1 : ℝ) / 3 ≤ 1 by norm_num)
      have h2 : (q : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * x ^ ((1 : ℝ) / 3) := by
        calc
          (q : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * x) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq2x (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hxPos.le
          _ ≤ 2 * x ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h213 (by positivity)
      linarith [h1, h2]
    calc
      _ ≤ ∑ q ∈ GoodQ, (32 * x ^ ((1 : ℝ) / 3)) * ((1 : ℝ) / (Nat.totient q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (hEach q hq) (Nat.cast_nonneg _)
      _ = (32 * x ^ ((1 : ℝ) / 3)) * (∑ q ∈ GoodQ, (1 : ℝ) / (Nat.totient q : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (32 * x ^ ((1 : ℝ) / 3)) * (6 * C_M * Real.log x) :=
        mul_le_mul_of_nonneg_left hSumInvPhi (by positivity)
      _ = 192 * C_M * x ^ ((1 : ℝ) / 3) * Real.log x := by ring
  have hP4bound :
      (∑ q ∈ GoodQ, ∑ j ∈ Finset.range K, (2 / Real.log x) *
        (|thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q| + |psiDisc a (t (j + 1)) q| +
         |thetaDisc a (t j) q - psiDisc a (t j) q| + |psiDisc a (t j) q|)) ≤
      4 * (Real.log x) ^ (2 * A + 5) *
        (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
         (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') := by
    rw [Finset.sum_comm]
    have hEachJ : ∀ j ∈ Finset.range K,
        (∑ q ∈ GoodQ, (2 / Real.log x) *
          (|thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q| + |psiDisc a (t (j + 1)) q| +
           |thetaDisc a (t j) q - psiDisc a (t j) q| + |psiDisc a (t j) q|)) ≤
        (4 / Real.log x) *
          (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
           (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') := by
      intro j hj
      have hjLt := Finset.mem_range.mp hj
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
      obtain ⟨htjLo, htjHi⟩ := htRange j (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      obtain ⟨htj1Lo, htj1Hi⟩ := htRange (j + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      have hA1 := hPPx (t (j + 1)) (hT0ge3.trans htj1Lo) htj1Hi
      have hA2 := hPPx (t j) (hT0ge3.trans htjLo) htjHi
      have hB1 := hEndPsi (j + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      have hB2 := hEndPsi j (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      have hSumLe :
          (∑ q ∈ GoodQ, |thetaDisc a (t (j + 1)) q - psiDisc a (t (j + 1)) q|) +
          (∑ q ∈ GoodQ, |psiDisc a (t (j + 1)) q|) +
          (∑ q ∈ GoodQ, |thetaDisc a (t j) q - psiDisc a (t j) q|) +
          (∑ q ∈ GoodQ, |psiDisc a (t j) q|) ≤
          2 * (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
               (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') := by linarith
      have hmul := mul_le_mul_of_nonneg_left hSumLe (show 0 ≤ 2 / Real.log x by positivity)
      linarith [show (2 / Real.log x) * (2 * (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
        (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A')) =
        (4 / Real.log x) * (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
        (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A') by ring]
    calc
      _ ≤ ∑ _j ∈ Finset.range K, ((4 / Real.log x) *
            (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
             (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A')) := Finset.sum_le_sum hEachJ
      _ = (K : ℝ) * ((4 / Real.log x) *
            (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
             (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A')) := by simp
      _ ≤ (Real.log x) ^ (2 * A + 6) * ((4 / Real.log x) *
            (C_pp * (x ^ ((5 : ℝ) / 6) * (Real.log x) ^ 2 + Q * Real.log x) +
             (2 : ℝ) ^ A' * C_may * x / (Real.log x) ^ A')) :=
        mul_le_mul_of_nonneg_right hKlePow (by positivity)
      _ = _ := by
        have hpow : (Real.log x) ^ (2 * A + 6) = (Real.log x) ^ (2 * A + 5) * Real.log x := by
          rw [show 2 * A + 6 = (2 * A + 5) + 1 by ring, Real.rpow_add hlogPos, Real.rpow_one]
        rw [hpow]; field_simp [hlogPos.ne']
  have hP5bound :
      (∑ q ∈ GoodQ, (4 / (Real.log x) ^ (A + 3)) *
        ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
         (⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ))) ≤
      (4 / (Real.log x) ^ (A + 3)) * (3 * x + 6 * Q + 6 * C_M * x * Real.log x) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (∑ q ∈ GoodQ, (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) ≤
        3 * x + 6 * Q :=
      (hSumAPCard ⌊x⌋₊).trans (by linarith [Nat.floor_le hxPos.le])
    have h2 : (∑ q ∈ GoodQ, (⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) ≤ 6 * C_M * x * Real.log x := by
      calc
        _ = (⌊x⌋₊ : ℝ) * (∑ q ∈ GoodQ, (1 : ℝ) / (Nat.totient q : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ ≤ x * (6 * C_M * Real.log x) :=
          mul_le_mul (Nat.floor_le hxPos.le) hSumInvPhi (by positivity) hxPos.le
        _ = 6 * C_M * x * Real.log x := by ring
    linarith
  exact cor13_combine_five_terms hδ0 hδ55 hA0 hA'eq hCMpos hCppPos hCmayPos hBconstPos hBdef
    hx16 hlogX100 hLogBig hLogPP hX12 hQ1 hQhi hQleX rfl
    (by linarith [hSum5, hP1bound, hP2bound, hP3bound, hP4bound, hP5bound])



theorem cor13_of_part1_grh (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hPart1 : Part1Statement) : Part2Statement := by
  intro a ha δ A hδ0 hδ55 hA0
  obtain ⟨x₁, _hx1ge, hSmallQ⟩ := cor13_small_Q_of_grh hGRH a A hA0
  obtain ⟨hηPos, _hExpLt, x₂, _hx2ge, hRough⟩ := non_convenient_moduli_card_le hδ0 hδ55 hA0
  let η : ℝ := min (δ / 500) (((1 : ℝ) / 10 - 27 * δ / 5) / 4)
  have hη1 : η ≤ δ / 500 := min_le_left _ _
  have hη2 : η ≤ ((1 : ℝ) / 10 - 27 * δ / 5) / 4 := min_le_right _ _
  let δ' : ℝ := δ + η / 40
  let η' : ℝ := η / 4
  let A' : ℝ := 3 * A + 10
  have hδ'0 : 0 < δ' := by dsimp [δ']; linarith
  have hδ'42 : δ' < (1 : ℝ) / 42 := by dsimp [δ']; linarith
  have hη'0 : 0 < η' := by dsimp [η']; linarith
  have hGap' : 2 * δ' + η' / 2 < min ((1 : ℝ) / 10 - 7 * δ' / 5 - η') ((1 : ℝ) / 2 - 19 * δ' - η') := by
    dsimp [δ', η']
    exact lt_min (by linarith) (by linarith)
  obtain ⟨C_may, hCmayPos, hP1⟩ := hPart1 a ha δ' η' A' hδ'0 hδ'42 hη'0 hGap' (by linarith)
  obtain ⟨C_pp, hCppPos, x_pp, _hxpp16, hPP⟩ := sum_abs_thetaDisc_sub_psiDisc_le a
  obtain ⟨C_M, hCMpos, N₀, _hN03, hMert⟩ := inv_totient_le_mertens_log
  let e_small : ℝ := min (η / 200) ((1 : ℝ) / 100)
  have heSmallPos : 0 < e_small := lt_min (by positivity) (by norm_num)
  have hT_log : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 3) ≤ x ^ e_small := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 3) heSmallPos).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
  have hT_pp : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (3 * A + 12) ≤ x ^ ((1 : ℝ) / 12) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (3 * A + 12) (show (0 : ℝ) < 1 / 12 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
  let B_const : ℝ := 100 + 40 * C_M + 20 * C_pp + 16 * (2 : ℝ) ^ A' * C_may
  have hBconstPos : 0 < B_const := by positivity
  have hAllEv : ∀ᶠ x : ℝ in atTop,
      max (max x₁ x₂) (max x_pp (2 * (N₀ : ℝ) + 16)) ≤ x ∧
      max 100 (4 * B_const / δ) ≤ Real.log x ∧
      (4 : ℝ) ≤ x ^ (η / 200) ∧
      (Real.log x) ^ (A + 3) ≤ x ^ e_small ∧
      (Real.log x) ^ (3 * A + 12) ≤ x ^ ((1 : ℝ) / 12) ∧
      (16 : ℝ) ≤ x ^ ((1 : ℝ) / 12) := by
    filter_upwards [
      eventually_ge_atTop (max (max x₁ x₂) (max x_pp (2 * (N₀ : ℝ) + 16))),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 100 (4 * B_const / δ)),
      (tendsto_rpow_atTop (show (0 : ℝ) < η / 200 by positivity)).eventually_ge_atTop (4 : ℝ),
      hT_log, hT_pp,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).eventually_ge_atTop (16 : ℝ)]
      with x h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hAllEv
  refine ⟨max 16 x₀, by linarith [le_max_left (16 : ℝ) x₀], ?_⟩
  intro x Q hxQ hQ1 hQhi
  obtain ⟨hXbase, hLogBig, hPowEta, hLogSmall, hLogPP, hX12⟩ := hx₀ x ((le_max_right 16 x₀).trans hxQ)
  have hx16 : 16 ≤ x := (le_max_left 16 x₀).trans hxQ
  have hxPos : 0 < x := by linarith
  have hlogX100 : 100 ≤ Real.log x := (le_max_left _ _).trans hLogBig
  have hlogPos : 0 < Real.log x := by linarith
  by_cases hQsmall : Q ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5)
  · refine ⟨∅, Finset.empty_subset _, by simp; positivity, ?_⟩
    intro q hqI _ hcop
    have hx1Le : x₁ ≤ x := ((le_max_left x₁ x₂).trans (le_max_left _ _)).trans hXbase
    exact hSmallQ x Q hx1Le hQ1 hQsmall q hqI hcop
  · have hQlo : x ^ ((1 : ℝ) / 2) / (Real.log x) ^ (A + 5) ≤ Q := le_of_not_ge hQsmall
    let D₁ : ℝ := x ^ (2 * δ + η / 2)
    let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η)) (x ^ ((1 : ℝ) / 2 - 19 * δ - η))
    let B_rough : Finset ℕ := (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
      (fun q : ℕ => ¬ ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂)
    let GoodQ : Finset ℕ := (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
      (fun q : ℕ => Nat.Coprime q a.natAbs ∧ ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂)
    let B_markov : Finset ℕ := GoodQ.filter
      (fun q : ℕ => x / ((Nat.totient q : ℝ) * (Real.log x) ^ A) < |piDisc a x q|)
    refine ⟨B_rough ∪ B_markov, ?_, ?_, ?_⟩
    · exact Finset.union_subset (Finset.filter_subset _ _)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    · have hRoughCard : (B_rough.card : ℝ) ≤ 17 * δ * Q := by
        have hx2Le : x₂ ≤ x := ((le_max_right x₁ x₂).trans (le_max_left _ _)).trans hXbase
        exact hRough x Q hx2Le hQlo hQhi
      have hSumPiDisc : (∑ q ∈ GoodQ, |piDisc a x q|) ≤ (δ / 2) * x / (Real.log x) ^ A := by
        have hQleX : Q ≤ x := by
          have h1 : x ^ ((1 : ℝ) / 2 + δ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [Real.rpow_one] at h1
          exact hQhi.trans h1
        have hGoodSub : GoodQ ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ := Finset.filter_subset _ _
        have hGoodCard : (GoodQ.card : ℝ) ≤ 3 * (⌊Q⌋₊ : ℝ) := by
          have h1 : GoodQ.card ≤ ⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ := by
            have := Finset.card_le_card hGoodSub; simpa [Nat.card_Icc] using this
          have h2 : ⌊2 * Q⌋₊ ≤ 2 * ⌊Q⌋₊ + 1 := by
            have hlt : 2 * Q < 2 * ((⌊Q⌋₊ : ℝ) + 1) := by linarith [Nat.lt_floor_add_one Q]
            have hfl : (⌊2 * Q⌋₊ : ℝ) < 2 * (⌊Q⌋₊ : ℝ) + 2 := (Nat.floor_le (by positivity)).trans_lt (by linarith)
            have hnat : ⌊2 * Q⌋₊ < 2 * ⌊Q⌋₊ + 2 := by exact_mod_cast hfl
            omega
          have hFl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor hQ1
          exact_mod_cast (show GoodQ.card ≤ 3 * ⌊Q⌋₊ by omega)
        have hSumInvPhi : (∑ q ∈ GoodQ, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ 6 * C_M * Real.log x := by
          have hN0Le : N₀ ≤ ⌊2 * x⌋₊ := by
            apply Nat.le_floor
            have h1 : 2 * (N₀ : ℝ) + 16 ≤ x :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans hXbase
            linarith
          have hEach : ∀ q ∈ GoodQ, (1 : ℝ) / (Nat.totient q : ℝ) ≤
              2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ) := by
            intro q hq
            obtain ⟨hqLo, hqHi⟩ := Finset.mem_Icc.mp (hGoodSub hq)
            have hq1 : 1 ≤ q := (Nat.le_floor hQ1).trans hqLo
            have hqLe2x : q ≤ ⌊2 * x⌋₊ := hqHi.trans (Nat.floor_mono (by linarith))
            have h1 := hMert ⌊2 * x⌋₊ q hN0Le hq1 hqLe2x
            have hlog2x : Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log x := by
              have hle : (⌊2 * x⌋₊ : ℝ) ≤ x ^ 2 := by
                have h2x : 2 * x ≤ x ^ 2 :=
                  (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ x by linarith) hxPos.le).trans_eq (sq x).symm
                exact (Nat.floor_le (show 0 ≤ 2 * x by linarith)).trans h2x
              calc
                Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ Real.log (x ^ 2) :=
                  Real.log_le_log (by exact_mod_cast (show 0 < ⌊2 * x⌋₊ by omega)) hle
                _ = 2 * Real.log x := by rw [Real.log_pow]; ring
            have hqGe : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqLo
            have hFlPos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hQ1)
            calc
              (1 : ℝ) / (Nat.totient q : ℝ) ≤ C_M * Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) / (q : ℝ) := h1
              _ ≤ C_M * (2 * Real.log x) / (q : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2x hCMpos.le) (by positivity)
              _ ≤ C_M * (2 * Real.log x) / (⌊Q⌋₊ : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hFlPos hqGe
              _ = 2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ) := by ring
          calc
            (∑ q ∈ GoodQ, (1 : ℝ) / (Nat.totient q : ℝ))
                ≤ ∑ _q ∈ GoodQ, (2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ)) := Finset.sum_le_sum hEach
            _ = (GoodQ.card : ℝ) * (2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ)) := by simp
            _ ≤ (3 * (⌊Q⌋₊ : ℝ)) * (2 * C_M * Real.log x / (⌊Q⌋₊ : ℝ)) :=
              mul_le_mul_of_nonneg_right hGoodCard (by positivity)
            _ = 6 * C_M * Real.log x := by
              have hFlPos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hQ1)
              field_simp [hFlPos.ne']; ring
        have hxppLe : x_pp ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hXbase
        exact cor13_sum_piDisc_goodQ_le a hδ0 hδ55 hηPos hη1 (min_le_left _ _) (min_le_right _ _)
          hA0 rfl hCMpos hCppPos hCmayPos hBconstPos (le_refl _) hx16 hlogX100
          ((le_max_right _ _).trans hLogBig) hPowEta hLogSmall hLogPP hX12 hQ1 hQhi hGoodSub hSumInvPhi
          (fun y hy3 hyX => hPP x y Q hxppLe hy3 hyX hQ1 hQleX GoodQ hGoodSub)
          (fun y hy3 hyX hyPow hLogY => cor13_goodQ_psiDisc_le a hδ0 hδ55 hηPos hη1 (min_le_left _ _)
            (by positivity) hCmayPos hx16 hPowEta hQ1 hQhi hy3 hyX hyPow hLogY
            (fun q hq => Finset.mem_filter.mp hq)
            (fun q hq1 hqLe hcop hEx => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqLe⟩, hcop, hEx⟩)
            (hP1 y hy3))
      have hMarkovCard : (B_markov.card : ℝ) ≤ δ * Q := by
        have hLow : (B_markov.card : ℝ) * (x / (2 * Q * (Real.log x) ^ A)) ≤
            ∑ q ∈ GoodQ, |piDisc a x q| := by
          calc
            (B_markov.card : ℝ) * (x / (2 * Q * (Real.log x) ^ A))
                = ∑ _q ∈ B_markov, (x / (2 * Q * (Real.log x) ^ A)) := by simp
            _ ≤ ∑ q ∈ B_markov, |piDisc a x q| := by
              refine Finset.sum_le_sum fun q hq => ?_
              obtain ⟨hqG, hgt⟩ := Finset.mem_filter.mp hq
              have hqLo := (Finset.mem_Icc.mp (Finset.filter_subset _ _ hqG)).1
              have hqHi := (Finset.mem_Icc.mp (Finset.filter_subset _ _ hqG)).2
              have hq1 : 1 ≤ q := (Nat.le_floor hQ1).trans hqLo
              have hphiPos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
              have hphiLe : (Nat.totient q : ℝ) ≤ 2 * Q :=
                (Nat.cast_le.mpr (Nat.totient_le q)).trans ((Nat.cast_le.mpr hqHi).trans (Nat.floor_le (by positivity)))
              have hdiv : x / (2 * Q * (Real.log x) ^ A) ≤ x / ((Nat.totient q : ℝ) * (Real.log x) ^ A) :=
                div_le_div_of_nonneg_left hxPos.le (mul_pos hphiPos (Real.rpow_pos_of_pos hlogPos A))
                  (mul_le_mul_of_nonneg_right hphiLe (by positivity))
              linarith
            _ ≤ ∑ q ∈ GoodQ, |piDisc a x q| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
        have h1 := hLow.trans hSumPiDisc
        have hPosFactor : 0 < x / (2 * Q * (Real.log x) ^ A) := by positivity
        rw [← le_div_iff₀ hPosFactor] at h1
        have hEq : ((δ / 2) * x / (Real.log x) ^ A) / (x / (2 * Q * (Real.log x) ^ A)) = δ * Q := by
          field_simp [hxPos.ne', (show (0 : ℝ) < Q by linarith).ne', (Real.rpow_pos_of_pos hlogPos A).ne']
        linarith [h1, hEq]
      have hCardU : ((B_rough ∪ B_markov).card : ℝ) ≤ (B_rough.card : ℝ) + (B_markov.card : ℝ) := by
        exact_mod_cast Finset.card_union_le B_rough B_markov
      linarith [hCardU, hRoughCard, hMarkovCard]
    · intro q hqI hnotB hcop
      have hnotR : q ∉ B_rough := fun h => hnotB (Finset.mem_union_left _ h)
      have hnotM : q ∉ B_markov := fun h => hnotB (Finset.mem_union_right _ h)
      have hHasDiv : ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂ := by
        by_contra hno
        exact hnotR (Finset.mem_filter.mpr ⟨hqI, hno⟩)
      have hqG : q ∈ GoodQ := Finset.mem_filter.mpr ⟨hqI, hcop, hHasDiv⟩
      by_contra! hgt
      exact hnotM (Finset.mem_filter.mpr ⟨hqG, hgt⟩)

end

end Conjectures.Goldbach.Maynard11over21
