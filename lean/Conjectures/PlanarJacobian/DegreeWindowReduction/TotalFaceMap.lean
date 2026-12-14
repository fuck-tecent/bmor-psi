import Conjectures.PlanarJacobian.DegreeWindowReduction.Minimum
import Conjectures.PlanarJacobian.DegreeWindowReduction.Swap

noncomputable section
namespace DegreeWindow
open MvPolynomial

variable {k : Type*} [Field k] {P Q : Plane k} {H J : Fin 2 → Plane k}

/-- A reversible change that leaves the degree sum unchanged stays in the
minimal stratum. -/
theorem MinimalPair.linear_preserve (s : MinimalPair P Q) (m : Mutual H J)
    (hp : (bind₁ H P).totalDegree = P.totalDegree)
    (hq : (bind₁ H Q).totalDegree = Q.totalDegree) :
    MinimalPair (bind₁ H P) (bind₁ H Q) := by
  refine ⟨unit_after_substitution m.1 s.jacobian, m.bad s.bad, ?_⟩
  intro A B h
  rw [hp, hq, bind₁_bind₁, bind₁_bind₁]
  exact s.least _ _ (h.comp m)

def flipXY : Fin 2 → Plane k := fun i => X (switchVar i)

theorem flipXY_mutual : Mutual (flipXY (k := k)) flipXY := by
  constructor <;> funext i <;> simp [flipXY, switchVar]

theorem flipXY_bind (P : Plane k) : bind₁ flipXY P = rename switchVar P := by
  have h := bind₁_rename (X : Fin 2 → Plane k) switchVar P
  rw [bind₁_X_left, AlgHom.id_apply] at h
  exact h.symm

theorem flipXY_support (P : Plane k) :
    (bind₁ flipXY P).support = P.support.image (Finsupp.mapDomain switchVar) := by
  rw [flipXY_bind, support_rename_of_injective switchVar.injective]

theorem switchVar_coords (e : Exp) :
    (e.mapDomain switchVar) 0 = e 1 ∧ (e.mapDomain switchVar) 1 = e 0 := by
  have h₀ := Finsupp.mapDomain_apply_of_injective switchVar.injective e 1
  have h₁ := Finsupp.mapDomain_apply_of_injective switchVar.injective e 0
  rw [show switchVar 1 = 0 by decide] at h₀
  rw [show switchVar 0 = 1 by decide] at h₁
  exact ⟨h₀,h₁⟩

theorem flipXY_degree (P : Plane k) : (bind₁ flipXY P).totalDegree = P.totalDegree := by
  rw [flipXY_bind]
  exact totalDegree_renameEquiv switchVar P

theorem MinimalPair.flip (s : MinimalPair P Q) :
    MinimalPair (bind₁ flipXY P) (bind₁ flipXY Q) :=
  s.linear_preserve flipXY_mutual (flipXY_degree P) (flipXY_degree Q)

def linearShift (a : k) : Fin 2 → Plane k := ![X 0, X 1 + C a * X 0]

theorem linearShift_mutual (a : k) : Mutual (linearShift a) (linearShift (-a)) := by
  constructor <;> funext i <;> fin_cases i <;> simp [linearShift] <;> ring

private theorem linearShift_degree_le (a : k) (P : Plane k) :
    (bind₁ (linearShift a) P).totalDegree ≤ P.totalDegree := by
  have ub : (linearShift a 1).totalDegree ≤ 1 := by
    apply le_trans (totalDegree_add (X 1) (C a * X 0))
    apply max_le
    · exact (totalDegree_X _).le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, totalDegree_X]
  have n (i : Fin 2) : linearShift a i ≠ 0 := by
    have h := (linearShift_mutual a).symm.inverse_positive i
    intro hz
    rw [hz, totalDegree_zero] at h
    exact (lt_irrefl _ h)
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [rectangle_term_degree _ (n 0) (n 1) e (mem_support_iff.mp he),
    show (linearShift a 0).totalDegree = 1 from totalDegree_X _, mul_one]
  have l := le_totalDegree (p := P) he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at l
  have h := Nat.mul_le_mul_left (e 1) ub
  omega

theorem linearShift_degree (a : k) (P : Plane k) :
    (bind₁ (linearShift a) P).totalDegree = P.totalDegree := by
  refine le_antisymm (linearShift_degree_le a P) ?_
  have h := linearShift_degree_le (-a) (bind₁ (linearShift a) P)
  rwa [(linearShift_mutual a).symm.restore] at h

theorem MinimalPair.linearShift_pair (s : MinimalPair P Q) (a : k) :
    MinimalPair (bind₁ (linearShift a) P) (bind₁ (linearShift a) Q) :=
  s.linear_preserve (linearShift_mutual a) (linearShift_degree a P) (linearShift_degree a Q)

end DegreeWindow
