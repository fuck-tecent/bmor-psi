import Conjectures.PlanarJacobian.DegreeWindowClassification.Exclude72108
import Conjectures.PlanarJacobian.DegreeWindowClassification.VerticalExclusion
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case6699
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case4864
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case6496
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case5684
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case5075
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case80112

noncomputable section
namespace WindowClass

open MvPolynomial DegreeWindow WindowClass.Chain

private theorem standardPQ_totalDegree_left {k : Type*} [Field k]
    {P Q : MvPolynomial (Fin 2) k} {p q a b : ℕ}
    (s : StandardPQ P Q p q a b) : P.totalDegree = p * (a + b) := by
  classical
  apply le_antisymm
  · rw [totalDegree]
    apply Finset.sup_le
    intro e he
    have h := s.left e he
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    have : p * a + p * b = p * (a + b) := (Nat.mul_add p a b).symm
    omega
  · obtain ⟨e, he, h0, h1⟩ := s.leftTop
    have hle := le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, h0, h1, ← Nat.mul_add] at hle
    exact hle

private theorem standardPQ_totalDegree_right {k : Type*} [Field k]
    {P Q : MvPolynomial (Fin 2) k} {p q a b : ℕ}
    (s : StandardPQ P Q p q a b) : Q.totalDegree = q * (a + b) := by
  classical
  apply le_antisymm
  · rw [totalDegree]
    apply Finset.sup_le
    intro e he
    have h := s.right e he
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    have : q * a + q * b = q * (a + b) := (Nat.mul_add q a b).symm
    omega
  · obtain ⟨e, he, h0, h1⟩ := s.rightTop
    have hle := le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, h0, h1, ← Nat.mul_add] at hle
    exact hle

theorem no_counterexample_below_125 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (P0 Q0 : MvPolynomial (Fin 2) k)
    (hJ : IsUnit (pderiv 0 P0 * pderiv 1 Q0 - pderiv 1 P0 * pderiv 0 Q0))
    (hmax : max P0.totalDegree Q0.totalDegree < 125)
    (hbad : ¬ DegreeWindow.invertiblePair P0 Q0) : False := by
  obtain ⟨P, Q, p, q, a, b, s, hbound⟩ := exists_standardPQ_below_125 hJ hmax hbad
  have hall := classify_below_125 s.p_ge s.pq_lt s.coprime s.positive s.order hbound s.complete
  simp only [allowedCorner, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with (⟨⟨rfl, rfl⟩, h23⟩ | ⟨⟨rfl, rfl⟩, h34⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · rcases h23 with (((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
        ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact C50.exclude_5_20_23 s
    · exact exclude_7_21_23 s
    · exact exclude_5_25_23 s
    · exact exclude_8_24_23 s
    · exact exclude_9_24_23 s
    · exact exclude_5_30_23 s
    · exact exclude_7_28_23 s
    · exact exclude_72_108 P Q (standardPQ_totalDegree_left s) (standardPQ_totalDegree_right s)
        s.jacobian s.bad
    · exact exclude_72_108 P Q (standardPQ_totalDegree_left s) (standardPQ_totalDegree_right s)
        s.jacobian s.bad
    · exact exclude_5_35_23 s
    · exact exclude_8_32_23 s
  · rcases h34 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact exclude_4_12_34 s
    · exact exclude_4_16_34 s
    · exact exclude_4_20_34 s
    · exact exclude_4_24_34 s
  · exact C80.exclude_4_12_57 s

end WindowClass
