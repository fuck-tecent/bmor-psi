import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs
import Conjectures.Goldbach.R32JohnstonThomas.BrunSieve

/-! Apply the finite Brun inequalities of R32JT with one block and unit weights. -/

open Finset
namespace ProbeSieve

theorem brun (B : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) (k m : ℕ) (hm : Even m)
    (h : ∀ D ∈ P.powerset, |(((Finset.range B).filter fun x => ∀ p ∈ D, x % p ∈ R p).card : ℝ) -
      B * ∏ p ∈ D, (k:ℝ) / p| ≤ ∏ p ∈ D, (p:ℝ)) :
    ((sift B P R).card : ℝ) ≤
      B * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
        (-1:ℝ)^D.card * ∏ p ∈ D, (k:ℝ) / p) +
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m), ∏ p ∈ D, (p:ℝ) := by
  classical
  let I (i : ℕ) := if i = 0 then P else ∅
  have hd (i j : ℕ) (hne : i ≠ j) : Disjoint (I i) (I j) := by
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by omega
      simp [I,hj]
    · simp [I,hi]
  have he : R32JT.totalSet I 1 = P := by
    rw [show 1 = (0 : ℕ) + 1 by rfl, R32JT.totalSet_succ]
    simp [I, R32JT.totalSet]
  have hv : (R32JT.totalSet I 1).powerset.filter (R32JT.brunValid I (fun _ => m) 1) =
      P.powerset.filter (fun D => D.card ≤ m) := by
    rw [he]
    ext D
    simp only [mem_filter, mem_powerset]
    refine and_congr_right fun hD => ?_
    have hi : D ∩ R32JT.prefixSet I 0 = D := by
      rw [R32JT.prefixSet_eq_totalSet_succ, he, inter_eq_left.mpr hD]
    constructor
    · intro hu
      simpa only [hi] using hu 0 (by decide)
    · intro hu r hr
      rw [show r = 0 by omega,hi]
      exact hu
  have hh := R32JT.brun_sieve_bounds (range B) (fun _ => 1)
    (fun p x => x % p ∈ R p) (fun _ _ => zero_le_one)
    I (fun _ => m) 1 hd (fun _ _ _ => le_rfl) B (by positivity)
    (fun p => (k : ℝ) / p) (fun D => ∏ p ∈ D, (p : ℝ))
    (by
      intro D hD
      rw [hv] at hD
      simpa only [sum_const, nsmul_eq_mul, mul_one] using h D (mem_filter.mp hD).1)
  have hupper := hh.1 (fun _ _ => hm)
  rw [hv,he] at hupper
  rw [sum_const,nsmul_eq_mul,mul_one] at hupper
  refine le_trans (le_of_eq ?_) hupper
  apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
  ext x
  unfold sift
  rw [mem_filter, mem_filter]
  rfl

end ProbeSieve
