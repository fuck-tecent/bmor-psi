import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.GenBrun
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SieveMainTerm
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PrimeProgressions

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

/-- The reduced root condition used in the progression estimate is equivalent to
divisibility of the integer product at the original representative. -/
theorem mem_roots_mod {r d q : ℕ} (hd : 0 < d) (N : ℤ) (a : Fin r → ℕ) :
    q % d ∈ roots N a d ↔ q.Coprime d ∧
      d ∣ (∏ i : Fin r, ((a i : ℤ) * (q : ℤ) + N)).natAbs := by
  have hc (t : ℕ) : t.Coprime d ↔ IsUnit (t : ZMod d) := (ZMod.isUnit_iff_coprime t d).symm
  simp only [roots, mem_filter, mem_range, Nat.mod_lt _ hd, true_and, hc, ZMod.natCast_mod]
  apply and_congr_right
  intro _
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- The pointwise Brun truncation in Lemma 15.2. All divisibility tests use the
same cofactor q and the residue classes counted in the Euler product. -/
theorem tuple_brun_truncation {r P q : ℕ} (N : ℤ) (a : Fin r → ℕ)
    (hP : Squarefree P) (hq : q.Coprime P) (R : ℕ) :
    |(∑ d ∈ P.divisors.filter (fun d => q % d ∈ roots N a d ∧ d.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius d : ℝ)) -
      (if (∏ i : Fin r, ((a i : ℤ) * (q : ℤ) + N)).natAbs.Coprime P then 1 else 0)| ≤
      ((P.divisors.filter (fun d => q % d ∈ roots N a d ∧ d.primeFactors.card = R + 1)).card : ℝ) := by
  classical
  let v := (∏ i : Fin r, ((a i : ℤ) * (q : ℤ) + N)).natAbs
  have hs := hP.squarefree_of_dvd (Nat.gcd_dvd_right v P)
  have hb := brun_truncation hs R
  rw [divisors_gcd_eq v P hP.ne_zero, filter_filter, filter_filter] at hb
  have hfilter (f : ℕ → Prop) [DecidablePred f] :
      P.divisors.filter (fun d => q % d ∈ roots N a d ∧ f d) =
      P.divisors.filter (fun d => d ∣ v ∧ f d) := by
    apply filter_congr
    intro d hd
    have hdP := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_dvd_of_pos hdP (Nat.pos_of_ne_zero hP.ne_zero)
    rw [mem_roots_mod hdpos, and_iff_right (hq.coprime_dvd_right hdP)]
  rw [hfilter, hfilter]
  exact hb

end KcShiftTuple
