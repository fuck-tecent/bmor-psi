import Mathlib

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

open Finset

namespace SqrtPrincipalEndpoint

private def small : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}

private theorem small_primes : ∀ p : Fin 53, p.val.Prime → p.val ∈ small := by decide

private noncomputable def ratio (p : ℕ) : ℝ := p / ((p : ℝ) - 1)

private theorem ratio_pos {p : ℕ} (h : 2 ≤ p) : 0 < ratio p := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
  unfold ratio
  exact div_pos (by linarith) (by linarith)

private theorem small_prod : ∏ p ∈ small, ratio p ≤ 8 := by
  norm_num [small, ratio, Finset.prod_insert]

private theorem large {p : ℕ} (h : 53 ≤ p) : ratio p ≤ (p : ℝ)^(1/160 : ℝ) := by
  have hp : (53 : ℝ) ≤ p := by exact_mod_cast h
  have hratio : ratio p ≤ 53/52 := by
    unfold ratio
    apply (div_le_iff₀ (by linarith)).2
    linarith
  refine hratio.trans ?_
  rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
  exact (by norm_num : (53/52 : ℝ)^(160 : ℝ) ≤ 53).trans hp

theorem totient_bound {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ 8*(n : ℝ)^(1/160 : ℝ) := by
  classical
  let a := n.primeFactors.filter (· < 53)
  let b := n.primeFactors.filter (fun p => ¬ p < 53)
  have prime {p} (hp : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have ha : a ⊆ small := by
    intro p hp
    obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hp
    exact small_primes ⟨p,hlt⟩ (prime hmem)
  have ha' : ∏ p ∈ a, ratio p ≤ 8 := by
    refine le_trans (Finset.prod_le_prod_of_subset_of_one_le₀ ha ?_ ?_) small_prod
    · exact fun p h => (ratio_pos (prime (Finset.mem_filter.mp h).1).two_le).le
    · intro p hp _
      have h2 : 2 ≤ p := by
        simp [small] at hp
        omega
      have h : (2 : ℝ) ≤ p := by exact_mod_cast h2
      exact (le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)).2 (by linarith)
  have hb' : (∏ p ∈ b, ratio p) ≤ (n:ℝ)^(1/160 : ℝ) := by
    calc
      _ ≤ ∏ p ∈ b, (p:ℝ)^(1/160 : ℝ) := Finset.prod_le_prod₀
        (fun p hp => (ratio_pos (prime (Finset.mem_filter.mp hp).1).two_le).le)
        (fun p hp => large (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2))
      _ = (↑(∏ p ∈ b, p) : ℝ)^(1/160 : ℝ) := by
        rw [Nat.cast_prod,Real.finsetProd_rpow]; intro i hi; positivity
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact_mod_cast Nat.le_of_dvd hn (dvd_trans
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd n))
  have hd : 0 < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    apply Finset.prod_pos
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (prime hp).two_le
    linarith
  have hφ : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have h := Nat.totient_mul_prod_primeFactors n
  have h' : (n.totient:ℝ)*(∏ p ∈ n.primeFactors, (p:ℝ)) =
      (n:ℝ)*(∏ p ∈ n.primeFactors, ((p:ℝ)-1)) := by
    have hh := congrArg (fun t : ℕ => (t : ℝ)) h
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    rw [hh]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    exact Nat.cast_sub (prime hp).one_le
  calc
    (n:ℝ)/n.totient = ∏ p ∈ n.primeFactors, ratio p := by
      simp only [ratio,Finset.prod_div_distrib]
      exact (div_eq_div_iff hφ.ne' hd.ne').mpr (by linarith only [h'])
    _ = (∏ p ∈ a, ratio p)*(∏ p ∈ b, ratio p) := (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ _ := mul_le_mul ha' hb' (Finset.prod_nonneg (fun p hp =>
      (ratio_pos (prime (Finset.mem_filter.mp hp).1).two_le).le)) (by norm_num)
end SqrtPrincipalEndpoint

end LaplaceMajorModelPackage
