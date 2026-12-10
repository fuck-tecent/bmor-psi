import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SmallFilter
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SiftUpper
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SieveTailAP
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Rate
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part17cDoubleFrobeniusGlobalBridge

open Finset Polynomial
open scoped Classical

namespace F2tSignPatterns

theorem mixed_bound_from_AP {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k))
    (hap : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ Q : Poly, Q.Monic →
      6*Q.natDegree ≤ d → ∀ a : Poly, |signedAP h S d Q a| ≤
        (C*(2:ℝ)^d/(d:ℝ)) * (((Q.natDegree:ℝ)+1)/(2:ℝ)^Q.natDegree))
    (herr : ∀ d : ℕ, (∀ i, (h i).natDegree < d) → ∀ R : ℕ,
      |truncatedMean h S (Char2Chowla.Part17a.smoothPrimes R) d - mixedMean h S d| ≤
        (k:ℝ)*(1/2:ℝ)^R) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d →
      |mixedMean h S d| ≤ C * Real.log (d:ℝ) / (d:ℝ) := by
  classical
  obtain ⟨C,hC,hAP⟩ := hap
  have hcount (j : ℕ) (hj : 1 ≤ j) : (Char2Chowla.Part17a.monicIrredFinset j).card ≤ 2^j := by
    simpa only [one_mul] using
      (Nat.mul_le_mul_right (Char2Chowla.Part17a.monicIrredFinset j).card hj).trans
        (GoldbachF2SignSieve.prime_degree_weight hj)
  obtain ⟨B,hB,hprod⟩ := F2tSift.sieve_product_bound k Char2Chowla.Part17a.monicIrredFinset
    (fun _ _ hp => (Char2Chowla.Part17a.mem_monicIrredFinset.mp hp).2) hcount
  let N : ℕ := 32 + ∑ i : Fin k, (h i).natDegree
  apply logarithmic_of_eventual (C := C*B + 64*(k:ℝ)) (N := N) (by positivity)
  intro d hNd
  have h32 : 32 ≤ d := by dsimp only [N] at hNd; omega
  have hd : 1 ≤ d := by omega
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hg (i : Fin k) : (h i).natDegree < d := by
    have h1 := Finset.single_le_sum (f := fun j : Fin k => (h j).natDegree)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp only [N] at hNd
    omega
  obtain ⟨R,hcut,htail⟩ := GoldbachF2SignSieve.cutoff_exists h32
  let t := Char2Chowla.Part17a.smoothPrimes R
  have hm : ∀ p ∈ t, p.Monic := fun p hmem => Char2Chowla.Part17a.monic_of_mem_smoothPrimes hmem
  have hc : ∀ P ∈ t, ∀ p ∈ t, P ≠ p → IsCoprime P p := fun P hP p hp hne =>
    Char2Chowla.Part17c.prime_isCoprime_of_ne (Char2Chowla.Part17a.prime_of_mem_smoothPrimes hP)
      (Char2Chowla.Part17a.prime_of_mem_smoothPrimes hp) hne
  have hlength : 6*(∑ p ∈ t, 2*p.natDegree) ≤ d := by
    rw [← Finset.mul_sum]
    have h := GoldbachF2SignSieve.smooth_degree_sum R
    change (∑ p ∈ t, p.natDegree) ≤ 2^(R+1) at h
    rw [pow_succ] at h
    omega
  have hAP' (Q a : Poly) (hQ : Q.Monic) (hcQ : 6*Q.natDegree ≤ d) := hAP d hd Q hQ hcQ a
  have hb := F2tSift.raw_sift_le (Finset.univ : Finset (Fin d → ZMod 2)) (monic d)
    (fun c => ∏ i ∈ S, (UniqueFactorizationMonoid.moebius (monic d c+h i):ℝ))
    (badResidues h S) t d (C*(2:ℝ)^d/(d:ℝ)) B (by positivity) hm hc hlength
    (hprod R (badResidues h S) (card_badResidues_le h S))
    (fun Q a hQ hcQ => by rw [sift_empty_eq_signedAP]; exact hAP' Q a hQ hcQ)
  have htr : |truncatedMean h S t d| ≤ C*B/(d:ℝ) := by
    rw [truncatedMean_eq_sift h S t d hm, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^d)]
    calc
      _ ≤ ((C*(2:ℝ)^d/(d:ℝ))*B)/(2:ℝ)^d := div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by field_simp
  have herror : |truncatedMean h S t d - mixedMean h S d| ≤ (k:ℝ)*(64/(d:ℝ)) :=
    (herr d hg R).trans (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _))
  calc
    |mixedMean h S d| = |truncatedMean h S t d - (truncatedMean h S t d - mixedMean h S d)| := by ring_nf
    _ ≤ |truncatedMean h S t d| + |truncatedMean h S t d - mixedMean h S d| := by
      rw [sub_eq_add_neg]; exact (abs_add_le ..).trans_eq (by rw [abs_neg])
    _ ≤ C*B/(d:ℝ) + (k:ℝ)*(64/(d:ℝ)) := add_le_add htr herror
    _ = _ := by ring

end F2tSignPatterns
