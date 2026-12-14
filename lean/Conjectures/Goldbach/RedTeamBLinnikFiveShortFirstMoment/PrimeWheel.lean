import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SieveMoment
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxWheel

/-!
The product of small odd primes and two extensions with disjoint prime
supports. We use the Mertens bound of BlueLinnikSubpowerTripleVariance,
SieveMoment (GBLin.ShiftDisp.pieceH).
-/

open Finset Filter
namespace Five.Line

theorem prime_wheel : ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℕ in atTop, ∃ Q d : ℕ,
    0 < Q ∧ 0 < d ∧ Odd Q ∧ Squarefree Q ∧ 2^d ≡ 1 [MOD Q] ∧
    (∀ p : ℕ, p.Prime → p ≤ P → p ∣ 2 * Q) ∧
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) ∧
    (Q : ℝ) / Q.totient ≤ C * Real.log P := by
  obtain ⟨C, hC, hprod⟩ := GBLin.ShiftDisp.pieceH
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with P hP
  let S := (Nat.primesLE P).erase 2
  let Q := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    (Nat.mem_primesLE.mp (mem_erase.mp hp).2).2
  have hQ : 0 < Q := prod_pos (fun p hp => (hS p hp).pos)
  have hfac : Q.primeFactors = S := Nat.primeFactors_prod hS
  have odd : Odd Q := by
    refine Nat.coprime_two_right.mp (Nat.coprime_prod_left_iff.mpr (fun p hp => ?_))
    exact Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr ((hS p hp).eq_two_or_odd.resolve_left (mem_erase.mp hp).1))
  refine ⟨Q, Q.totient, hQ, Nat.totient_pos.mpr hQ, odd, ?_,
    Nat.ModEq.pow_totient odd.coprime_two_left, ?_, ?_, ?_⟩
  · simpa only [hfac] using Nat.squarefree_prod_primeFactors Q
  · intro p hp hle
    by_cases he : p = 2
    · rw [he]
      exact dvd_mul_right _ _
    have hm : p ∈ S := mem_erase.mpr ⟨he, Nat.mem_primesLE.mpr ⟨hle, hp⟩⟩
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ hm) _
  · intro p hp hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hQ.ne'⟩
    rw [hfac] at hmem
    exact Nat.le_of_mem_primesLE (mem_erase.mp hmem).2
  · have ht : Q.totient = ∏ p ∈ S, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, hfac,
        show (∏ p ∈ S, p) = Q from rfl, Nat.div_self hQ, one_mul]
    have hfac' (p : ℕ) (hp : p ∈ Nat.primesLE P) : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      exact (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
    calc
      _ = ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
        have ht' : (Q.totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
          rw [ht, Nat.cast_prod]
          refine prod_congr rfl (fun p hp => ?_)
          rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]
        rw [ht', prod_div_distrib, ← Nat.cast_prod (fun p => p)]
      _ ≤ ∏ p ∈ Nat.primesLE P, (p : ℝ) / ((p : ℝ) - 1) :=
        prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _)
          (fun p hp => zero_le_one.trans (hfac' p (mem_erase.mp hp).2))
          (fun p hp _ => hfac' p hp)
      _ ≤ _ := hprod P hP

theorem extend_wheel {K : ℝ} (_hK : 0 < K) (C : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ dOld Q : ℕ, 0 < dOld → 0 < Q →
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) →
    (Q : ℝ) / Q.totient ≤ C * Real.log P →
    ∃ A e B f P' : ℕ,
      Aux.GoodWheel K 0.00001 P dOld A e ∧
      Aux.GoodWheel K 0.00001 P' (dOld * e) B f ∧
      Q.Coprime A ∧ (Q*A).Coprime B ∧
      ((Q*A*B : ℕ) : ℝ) / (Q*A*B).totient ≤
        (C * Real.exp (4*(K+1))) * Real.log P := by
  have hw := Aux.wheel K 0.00001 _hK (by norm_num)
  filter_upwards [hw] with P hP
  intro dOld Q hd hQ hsmall hcost
  obtain ⟨A, e, hA⟩ := hP dOld hd
  obtain ⟨P', hlarge, hw'⟩ := ((eventually_ge_atTop (Q*A)).and hw).exists
  obtain ⟨B, f, hB⟩ := hw' (dOld*e) (Nat.mul_pos hd hA.dpos)
  have hQA : Q.Coprime A := by
    by_contra h
    obtain ⟨p, hp, hq, ha⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (hA.big p hp ha).not_ge (hsmall p hp hq)
  have hQB : (Q*A).Coprime B := by
    by_contra h
    obtain ⟨p, hp, hq, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (hB.big p hp hb).not_ge ((Nat.le_of_dvd (Nat.mul_pos hQ hA.bpos) hq).trans hlarge)
  refine ⟨A, e, B, f, P', hA, hB, hQA, hQB, ?_⟩
  calc
    _ = (Q : ℝ) / Q.totient * ((A : ℝ) / A.totient) * ((B : ℝ) / B.totient) := by
      rw [Nat.totient_mul hQB, Nat.totient_mul hQA]
      simp only [Nat.cast_mul, div_mul_div_comm]
    _ ≤ (Q : ℝ) / Q.totient * Real.exp (2*(K+1)) * Real.exp (2*(K+1)) := by
      gcongr
      · exact hA.upper
      · exact hB.upper
    _ ≤ C * Real.log P * Real.exp (2*(K+1)) * Real.exp (2*(K+1)) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show 2*(K+1)+2*(K+1) = 4*(K+1) by ring]
      ring

end Five.Line
