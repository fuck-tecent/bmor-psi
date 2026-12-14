import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open Polynomial
namespace FctCube10.Clean
variable {K : Type*} [Field K]

theorem resultant_square_small {f A B : K[X]} (hf : f.natDegree = 5)
    (hm : A.Monic) (hA : 0 < A.natDegree) (hA' : A.natDegree ≤ 2)
    (hB : B.natDegree ≤ 1) (hdiv : A ∣ B^2 - f) :
    IsSquare (A.resultant f A.natDegree f.natDegree) := by
  have hsmall : (B^2).natDegree ≤ f.natDegree := by
    rw [natDegree_pow, hf]
    omega
  obtain ⟨p,hp⟩ := (dvd_neg.mp (by simpa only [neg_sub] using hdiv : A ∣ -(f - B^2)) :
    A ∣ f - B^2)
  have hdeg : p.natDegree + A.natDegree ≤ f.natDegree := by
    by_cases hpz : p = 0
    · simp [hpz]; omega
    · rw [add_comm, ← natDegree_mul hm.ne_zero hpz, ← hp]
      exact (natDegree_sub_le _ _).trans (max_le le_rfl hsmall)
  have he : B^2 + A*p = f := by rw [← hp]; ring
  have hres : A.resultant f A.natDegree f.natDegree =
      A.resultant (B^2) A.natDegree (B^2).natDegree := by
    calc
      _ = A.resultant (B^2 + A*p) A.natDegree f.natDegree := by rw [he]
      _ = A.resultant (B^2) A.natDegree f.natDegree :=
        resultant_add_mul_right _ _ _ _ _ hdeg le_rfl
      _ = _ := by
        have h := resultant_add_right_deg A (B^2) A.natDegree (B^2).natDegree
          (f.natDegree - (B^2).natDegree) le_rfl
        rw [Nat.add_sub_of_le hsmall, hm.coeff_natDegree, one_pow, one_mul] at h
        exact h
  rw [hres]
  by_cases hz : B = 0
  · simp [hz, zero_pow (Nat.ne_of_gt hA)]
  · rw [resultant_pow_right A B A.natDegree 2 le_rfl
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hz))]
    exact ⟨_, pow_two _⟩

theorem norm_mk_eq_resultant [CharZero K] {f : K[X]} [Fact (Irreducible f)]
    (hm : f.Monic) (A : K[X]) :
    Algebra.norm K (AdjoinRoot.mk f A) = f.resultant A := by
  classical
  let E := AlgebraicClosure K
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  letI : FiniteDimensional K (AdjoinRoot f) := pb.finite
  let e := AdjoinRoot.equiv E K f hm.ne_zero
  apply (algebraMap K E).injective
  rw [Algebra.norm_eq_prod_embeddings (L := AdjoinRoot f) K E]
  change (∏ σ : AdjoinRoot f →ₐ[K] E, σ (AdjoinRoot.mk f A)) =
    algebraMap K E (f.resultant A)
  rw [Fintype.prod_equiv e _ (fun x => (A.map (algebraMap K E)).eval x.1)]
  · have hN : (f.aroots E).Nodup := Polynomial.nodup_roots ((Fact.out : Irreducible f).separable.map : (f.map (algebraMap K E)).Separable)
    rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hN] <;> try rfl
    unfold Polynomial.aroots
    rw [← resultant_map_map]
    have hfdeg := natDegree_map_eq_of_injective (algebraMap K E).injective (p := f)
    have hAdeg := natDegree_map_eq_of_injective (algebraMap K E).injective (p := A)
    rw [← hfdeg, ← hAdeg, resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _)]
    rw [(hm.map _).leadingCoeff, one_pow, one_mul] <;> first | rfl | (intro x; rfl)
    all_goals try (intro x; rfl)
  · intro σ
    rw [eval_map_algebraMap, ← AdjoinRoot.aeval_eq]
    change σ (aeval (AdjoinRoot.root f) A) = aeval (σ (AdjoinRoot.root f)) A
    rw [aeval_algHom, AlgHom.comp_apply]

theorem norm_signed_mk_isSquare [CharZero K] {f : K[X]} [Fact (Irreducible f)]
    (hm : f.Monic) (hf : f.natDegree = 5) {A B : K[X]}
    (hA : A.Monic) (hd : A.natDegree ≤ 2) (hdiv : A ∣ B^2 - f) :
    IsSquare (Algebra.norm K ((-1 : AdjoinRoot f)^A.natDegree * AdjoinRoot.mk f A)) := by
  by_cases hz : A.natDegree = 0
  · have ha : A = 1 := hA.natDegree_eq_zero.mp hz
    subst A
    simp
  let b := B %ₘ A
  have ha : A ≠ 1 := by
    intro h
    exact hz (by simp [h])
  have hbd := natDegree_modByMonic_lt B hA ha
  have hb : b.natDegree ≤ 1 := by
    change (B %ₘ A).natDegree ≤ 1
    omega
  have ht : b + A * (B /ₘ A) = B := modByMonic_add_div B A
  have he : b^2 - f = (B^2 - f) + A * (-(B+b) * (B /ₘ A)) := by
    linear_combination (B+b)*ht
  have hv : A ∣ b^2 - f := he ▸ dvd_add hdiv (dvd_mul_right _ _)
  have hres := resultant_square_small hf hA (Nat.pos_of_ne_zero hz) hd hb hv
  have hr : Module.finrank K (AdjoinRoot f) = f.natDegree := finrank_quotient_span_eq_natDegree
  have hn := Algebra.norm_algebraMap (R := K) (S := AdjoinRoot f) (-1 : K)
  simp only [map_neg, map_one, hr] at hn
  rw [map_mul, map_pow, hn, norm_mk_eq_resultant hm, resultant_comm,
    ← mul_assoc, ← pow_mul, Nat.mul_comm f.natDegree A.natDegree, ← pow_add]
  have hs : (-1 : K) ^ (A.natDegree*f.natDegree + A.natDegree*f.natDegree) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rwa [hs, one_mul]

end FctCube10.Clean
