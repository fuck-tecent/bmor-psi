import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity

/- Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1, goldbach-19-8
   a1e203b0, ExplicitEndpoint. Independent proof using the two Goldbach
   modules above (Apache-2.0). -/
open Finset BinaryRamanujanEuler
namespace HxSeriesClassical

noncomputable def term (n q : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℂ)^2 / (q.totient : ℂ)^2) *
    ∑ b ∈ (range q).filter (fun b => b.Coprime q),
      Complex.exp (2 * Real.pi * Complex.I * n * (b : ℂ) / q)

lemma phase (n q : ℕ) (hq : 0 < q) :
    (∑ b ∈ (range q).filter (fun b => b.Coprime q),
      Complex.exp (2 * Real.pi * Complex.I * n * (b : ℂ) / q)) = (c q n : ℂ) := by
  have h := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q (n : ℤ) hq
  have hd : (q.gcd n).divisors = q.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.gcd_ne_zero_left hq.ne',
      hq.ne', ne_eq, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  simp only [Int.natAbs_natCast, Int.cast_natCast, hd] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply sum_congr rfl
    intro b _
    congr 1
    push_cast
    ring
  · unfold c
    push_cast
    rfl

lemma term_eq (n q : ℕ) (hq : 0 < q) : term n q = (a n q : ℂ) := by
  rw [term, phase n q hq, a]
  by_cases hs : Squarefree q
  · have hm : (ArithmeticFunction.moebius q : ℂ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
    rw [hm, ite_eq_left hs]
    push_cast
    ring
  · simp [hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

lemma series (n : ℕ) (hn : 0 < n) :
    (∑' q : ℕ+, term n q).re = ∏' p, (1 + W n p) := by
  have h := product_sum hn
  have hh := tsum_zero_pnat_eq_tsum_nat h.summable
  rw [show a n 0 = 0 by simp [a, not_squarefree_zero], zero_add, h.tsum_eq] at hh
  rw [← hh, tsum_congr (fun q : ℕ+ => term_eq n q q.property),
    ← Complex.ofReal_tsum, Complex.ofReal_re]

end HxSeriesClassical

theorem Conjectures.Goldbach.Hx1454Classical : (by
  classical
  exact
    let term := fun (n q : ℕ) => (((ArithmeticFunction.moebius q : ℤ) : ℂ)^2 / (q.totient : ℂ)^2) *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q)
    let S := fun n : ℕ => (∑' q : ℕ+, term n q).re
    ∀ n : ℕ, 0 < n → S n = if Even n then S 2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (((p:ℝ)-1)/(p-2)) else 0) := by
  intro term S n hn
  have hs : ∀ k : ℕ, 0 < k → S k = ∏' p, (1 + W k p) := HxSeriesClassical.series
  rw [hs n hn]
  split_ifs with he
  · have hn2 : 2 ≤ n := by
      have := even_iff_two_dvd.mp he
      omega
    rw [normalized hn2 he, hs 2 (by decide), normalized (le_refl 2) (by decide)]
    have h2 : (2 : ℕ).primeFactors.filter (fun p => 2 < p) = ∅ := by
      ext p
      simp only [Nat.prime_two.primeFactors, mem_filter, mem_singleton, notMem_empty, iff_false]
      omega
    rw [h2, prod_empty, mul_one]
  · apply tprod_of_exists_eq_zero
    refine ⟨2, ?_⟩
    have hd : ¬2 ∣ n := mt even_iff_two_dvd.mpr he
    norm_num [W, hd]
