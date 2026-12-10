import Conjectures.Goldbach.F2tAllSignPatternsEquidist.DegreeProduct
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.ProgressionSieve

open Polynomial Finset
open scoped Classical

namespace F2tSift

theorem raw_sift_le {ι : Type*} (xs : Finset ι) (z : ι → A) (w : ι → ℝ)
    (bad : A → Finset A) (s : Finset A) (D : ℕ) (C B : ℝ) (hC : 0 ≤ C)
    (hmono : ∀ P ∈ s, P.Monic)
    (hcop : ∀ P ∈ s, ∀ p ∈ s, P ≠ p → IsCoprime P p)
    (hlength : 6*(∑ p ∈ s, 2*p.natDegree) ≤ D)
    (hB : (∏ p ∈ s, (1 + ((bad p).card : ℝ) * degreeWeight p.natDegree)) ≤ B)
    (hbase : ∀ Q a : A, Q.Monic → 6*Q.natDegree ≤ D →
      |sift xs z w bad ∅ (fun x => Q ∣ z x-a)| ≤ C * (((Q.natDegree : ℝ)+1) / 2^Q.natDegree)) :
    |sift xs z w bad s (fun _ => True)| ≤ C*B := by
  have hbase' : ∀ Q a : A, Q.Monic → Q.natDegree ≤ D/6 →
      |sift xs z w bad ∅ (fun x => Q ∣ z x-a)| ≤ C * penalty Q := by
    intro Q a hQ hD
    simpa only [penalty, one_div_pow, mul_one_div] using hbase Q a hQ (by omega)
  have hl : (1:A).natDegree + ∑ p ∈ s, 2*p.natDegree ≤ D/6 := by
    rw [Polynomial.natDegree_one, zero_add]; omega
  have hb := sift_bound xs z w bad (D/6) C hC hbase' s hmono hcop (1:A) 0
    Polynomial.monic_one (fun p _ => isCoprime_one_left) hl
  have hc : (fun x : ι => (1:A) ∣ z x-0) = (fun _ => True) := by funext x; simp
  rw [hc] at hb
  have e (p : A) : factor p = degreeWeight p.natDegree := by
    unfold factor degreeWeight; push_cast; rfl
  simp only [penalty, Polynomial.natDegree_one, Nat.cast_zero, zero_add, pow_zero, mul_one, e] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hB hC)

end F2tSift
