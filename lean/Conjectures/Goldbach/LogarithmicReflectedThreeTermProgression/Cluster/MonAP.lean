import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.APCRT
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.LocalMean
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.PolyBasic

/- Derived from FixedDiameterClusterPowerExceptions.MonAP in the same project. -/

/-!
# Correlations of Ramanujan monomials on progressions

Use the union of the prime supports as the common squarefree period.
Collect all slots containing each prime before taking its local average.
-/

namespace FixedCluster.Corr

open Finset

private theorem by_prime {ι : Type} (s : Finset ι) (d : ι → ℕ) (h : ι → ℕ → ℤ) (n : ℕ) :
    (∏ i ∈ s, mon (d i) (h i) n) =
      ∏ p ∈ s.biUnion (fun i => (d i).primeFactors),
        ∏ i ∈ s.filter (fun i => p ∈ (d i).primeFactors), rp p ((n : ℤ) - h i p) := by
  simp only [mon, prod_filter]
  conv_rhs => rw [prod_comm]
  refine prod_congr rfl fun i hi => ?_
  rw [← prod_filter]
  congr 1
  ext p
  rw [mem_filter]
  exact ⟨fun hp => ⟨mem_biUnion.mpr ⟨i, hi, hp⟩, hp⟩, And.right⟩

private theorem prod_abs_le {ι : Type} (s : Finset ι) (d : ι → ℕ) (h : ι → ℕ → ℤ) (n : ℕ) :
    |∏ i ∈ s, mon (d i) (h i) n| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => abs_mon_le (d i) (h i) n

private theorem biUnion_prime {ι : Type} {s : Finset ι} {d : ι → ℕ} {p : ℕ}
    (hp : p ∈ s.biUnion fun i => (d i).primeFactors) : p.Prime := by
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors h

/-- Factor the complete mean prime by prime and retain the interval error. -/
theorem sum_mon_approx {ι : Type} {s : Finset ι} {d : ι → ℕ} {h : ι → ℕ → ℤ}
    {W L U b : ℕ} (hW : 0 < W)
    (hd : ∀ i ∈ s, (d i).Coprime W ∧ Squarefree (d i)) :
    |(∑ n ∈ (Ioc L U).filter (fun n => n % W = b), ∏ i ∈ s, mon (d i) (h i) n) -
      (((Ioc L U).filter (fun n => n % W = b)).card : ℝ) *
        ∏ p ∈ s.biUnion (fun i => (d i).primeFactors),
          (∑ n ∈ range p, ∏ i ∈ s.filter (fun i => p ∈ (d i).primeFactors),
            rp p ((n : ℤ) - h i p)) / (p : ℝ)| ≤ 2 * ∏ i ∈ s, (d i : ℝ) := by
  let S := s.biUnion (fun i => (d i).primeFactors)
  let F : ℕ → ℕ → ℝ := fun p n =>
    ∏ i ∈ s.filter (fun i => p ∈ (d i).primeFactors), rp p ((n : ℤ) - h i p)
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => biUnion_prime hp
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hc : W.Coprime (∏ p ∈ S, p) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp hp
    exact (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp') (hd i hi).1).symm
  have hle : (∏ p ∈ S, p) ≤ ∏ i ∈ s, d i := by
    refine Nat.le_of_dvd (prod_pos fun i hi => Nat.pos_of_ne_zero (hd i hi).2.ne_zero) ?_
    refine prod_primes_dvd _ (fun p hp => (hS p hp).prime) fun p hp => ?_
    obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp hp
    exact dvd_trans (Nat.dvd_of_mem_primeFactors hp') (dvd_prod_of_mem d hi)
  have hF : ∀ p ∈ S, ∀ {u v}, u ≡ v [MOD p] → F p u = F p v := by
    intro p _ u v huv
    refine prod_congr rfl fun i _ => ?_
    have hh := ((Int.natCast_modEq_iff.mpr huv).sub_right (h i p)).dvd_iff
    simp only [rp, hh]
  have hper : ∀ {u v}, u ≡ v [MOD ∏ p ∈ S, p] →
      (∏ p ∈ S, F p u) = ∏ p ∈ S, F p v := by
    intro u v huv
    exact prod_congr rfl fun p hp => hF p hp (huv.of_dvd (dvd_prod_of_mem id hp))
  have h1 : ∀ n, |∏ p ∈ S, F p n| ≤ 1 := by
    intro n
    exact (by_prime s d h n) ▸ prod_abs_le s d h n
  have hm := sum_ap_approx (L := L) (U := U) (b := b) hW hpos hc
    (fun n => ∏ p ∈ S, F p n) hper h1
  dsimp only at hm
  rw [mean_prime_product S hS F hF] at hm
  simp_rw [by_prime s d h]
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact_mod_cast hle

private theorem sum_bound {z m P B : ℝ} (he : |z - m| ≤ B) (hm : |m| ≤ P) :
    |z| ≤ P + B := by
  calc
    |z| = |m + (z - m)| := by rw [add_sub_cancel]
    _ ≤ |m| + |z - m| := abs_add_le _ _
    _ ≤ _ := add_le_add hm he

/-- Bound the complete means using the integer that covers all root collisions. -/
theorem abs_sum_mon_le {ι : Type} {s : Finset ι} {d : ι → ℕ} {h : ι → ℕ → ℤ}
    {W V L U b : ℕ} (hW : 0 < W)
    (hd : ∀ i ∈ s, (d i).Coprime W ∧ Squarefree (d i))
    (hV : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ (d i).primeFactors,
      p ∈ (d j).primeFactors → (p : ℤ) ∣ h i p - h j p → p ∣ V) :
    |∑ n ∈ (Ioc L U).filter (fun n => n % W = b), ∏ i ∈ s, mon (d i) (h i) n| ≤
      (((Ioc L U).filter (fun n => n % W = b)).card : ℝ) *
        ∏ p ∈ s.biUnion (fun i => (d i).primeFactors), localBound V p +
      2 * ∏ i ∈ s, (d i : ℝ) := by
  refine sum_bound (sum_mon_approx (h := h) hW hd) ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_prod]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_) (Nat.cast_nonneg _)
  intro p hp
  have hp2 := (biUnion_prime hp).two_le
  have hne : (s.filter fun i => p ∈ (d i).primeFactors).Nonempty := by
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    exact ⟨i, mem_filter.mpr ⟨hi,hpi⟩⟩
  refine local_rp_mean hp2 hne (fun i => h i p) ?_
  intro i hi j hj hij
  obtain ⟨hi, hpi⟩ := mem_filter.mp hi
  obtain ⟨hj, hpj⟩ := mem_filter.mp hj
  exact hV i hi j hj hij p hpi hpj

end FixedCluster.Corr
