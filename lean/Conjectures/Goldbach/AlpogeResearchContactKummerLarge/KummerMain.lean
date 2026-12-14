import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs
import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerGroup
import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerSmall
import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerScale

namespace KummerLarge
open Finset ProbeSieve
theorem assemble (hu : Upper)
    (hb : ∀ {d N : ℕ}, d ∣ N → 0 < N → ∃ R : ℕ → Finset ℕ, Valid (ps (N/d) N) R 2 ∧
      ((input N d).card:ℝ) ≤ (sift (N/d) (ps (N/d) N) R).card + 12 * cut (N/d)) :
    (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let L := Real.log (N:ℝ)
    let B := S.filter fun x => N ≤ (Nat.gcd (x-1) (N-x+1))^2
    (B.card:ℝ)*L ≤ Real.sqrt N + ∑ d ∈ (N.divisors.filter fun d => N ≤ d^2), ((N/d:ℕ):ℝ)) := by
  classical
  obtain ⟨X₀,hu'⟩ := Filter.eventually_atTop.mp hu
  obtain ⟨K,hK⟩ := transfer X₀
  obtain ⟨Y,hY⟩ := smallSum
  refine ⟨K+Y+2, ?_⟩
  intro N hn _ S L B
  let D := N.divisors.filter fun d => N ≤ d^2
  let F := D.filter fun d => (N/d)^4 < N
  have hpos : 0 < N := by omega
  have hl : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hpos)
  have small := hY N (by omega) F
    (fun d h => (mem_filter.mp (mem_filter.mp h).1).1)
    (fun d h => (mem_filter.mp h).2)
  have point (d : ℕ) (hd : d ∈ D) :
      ((input N d).card:ℝ)*L ≤
      (if (N/d)^4 < N then ((N/d:ℕ):ℝ)*L else 0) + ((N/d:ℕ):ℝ) := by
    split
    · have h : (input N d).card ≤ N/d := by
        calc
          _ ≤ (range (N/d)).card := card_le_card (filter_subset _ _)
          _ = _ := card_range _
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hl).trans
        (le_add_of_nonneg_right (by positivity))
    · rename_i h
      rw [zero_add]
      have hB : N ≤ (N/d)^4 := le_of_not_gt h
      obtain ⟨hX,room⟩ := hK N (N/d) (by omega) hB
      have hp : 0 < N/d := Nat.pos_of_ne_zero fun hzero => by
        rw [hzero] at hB
        norm_num at hB
        omega
      obtain ⟨R,hv,hs⟩ := hb (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hpos
      apply room _ (by positivity)
      exact hu' (N/d) hX (N/d) N 2 R (input N d) (Nat.le_pow (by decide)) le_rfl hpos
        (hB.trans (Nat.pow_le_pow_right hp (by decide))) (by decide) (by decide) hv hs
  have hcard : B.card ≤ ∑ d ∈ D, (input N d).card := groupBound N (by omega)
  have hm : (B.card:ℝ) ≤ ∑ d ∈ D, ((input N d).card:ℝ) := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hm hl).trans ?_
  rw [sum_mul]
  apply (sum_le_sum point).trans
  rw [sum_add_distrib, ← sum_filter, ← sum_mul]
  exact add_le_add_left small _

end KummerLarge
