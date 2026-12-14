import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace Fermat57.Descent
variable {K : Type*} [Field K]

theorem resultant_of_mumford {A B f : K[X]} (hA : A.Monic) (h : A ∣ B ^ 2 - f) :
    A.resultant f = (A.resultant B) ^ 2 := by
  classical
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  have hi := (algebraMap K L).injective
  have hdeg (g : K[X]) : (g.map ι).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective hi g
  have prod (g : K[X]) : ι (A.resultant g) =
      ((A.map ι).roots.map fun x => (g.map ι).eval x).prod := by
    rw [← resultant_map_map, ← hdeg A, resultant_eq_prod_eval _ _ _
      (hdeg g).le (IsAlgClosed.splits _), (hA.map ι).leadingCoeff, one_pow, one_mul]
  apply hi
  change ι (A.resultant f) = ι ((A.resultant B) ^ 2)
  rw [prod, map_pow, prod, ← Multiset.prod_map_pow]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro x hx
  have hroot := (mem_roots (hA.map ι).ne_zero).mp hx
  have hr := hroot.dvd (Polynomial.map_dvd ι h)
  rw [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, eval_sub, eval_pow,
    sub_eq_zero] at hr
  exact hr.symm

end Fermat57.Descent

open Polynomial

namespace Fermat57.Descent
variable {K : Type*} [Field K] [CharZero K] {f : K[X]} [Fact (Irreducible f)]

theorem norm_eval (hf : f.Monic) (A : K[X]) :
    Algebra.norm K (AdjoinRoot.mk f A) = f.resultant A := by
  classical
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  have : FiniteDimensional K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let e := AdjoinRoot.equiv L K f hf.ne_zero
  have roots : (f.map ι).roots.Nodup :=
    nodup_roots (Fact.out : Irreducible f).separable.map
  let t := (f.map ι).roots.toFinset
  have val : t.val = (f.map ι).roots := by
    rw [show t = (f.map ι).roots.toFinset from rfl, Multiset.toFinset_val, roots.dedup]
  have base : ι (f.resultant A) = ∏ x ∈ t, (A.map ι).eval x := by
    rw [← resultant_map_map, ← natDegree_map_eq_of_injective ι.injective f,
      resultant_eq_prod_eval _ _ _ (natDegree_map_le) (IsAlgClosed.splits _),
      (hf.map ι).leadingCoeff, one_pow, one_mul, Finset.prod_eq_multiset_prod, val]
  apply ι.injective
  rw [base, show ι = algebraMap K L from rfl, Algebra.norm_eq_prod_embeddings]
  refine Finset.prod_bij (fun σ _ => σ (AdjoinRoot.root f)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Multiset.mem_toFinset.mpr (e σ).property
  · intro σ _ τ _ h
    exact e.injective (Subtype.ext h)
  · intro b hb
    let x : {x // x ∈ f.aroots L} := ⟨b, Multiset.mem_toFinset.mp hb⟩
    exact ⟨e.symm x, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply x)⟩
  · intro σ _
    rw [← AdjoinRoot.aeval_eq, eval_map_algebraMap, aeval_algHom]
    rfl

theorem signed_norm_of_mumford (hf : f.Monic) {A B : K[X]} (hA : A.Monic) (h : A ∣ B ^ 2 - f) :
    Algebra.norm K ((-1 : AdjoinRoot f)^A.natDegree * AdjoinRoot.mk f A) =
      (A.resultant B) ^ 2 := by
  have hsign : Algebra.norm K (-1 : AdjoinRoot f) = (-1 : K) ^ f.natDegree := by
    have d : Module.finrank K (AdjoinRoot f) = f.natDegree := finrank_quotient_span_eq_natDegree
    simpa only [map_neg, map_one, d] using
      Algebra.norm_algebraMap (R := K) (S := AdjoinRoot f) (-1 : K)
  rw [map_mul, map_pow, hsign, norm_eval hf, ← pow_mul, resultant_comm f A,
    resultant_of_mumford hA h, ← mul_assoc, ← pow_two, ← pow_mul,
    Nat.mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]

end Fermat57.Descent

open Polynomial

namespace Fermat57.Descent

noncomputable def septic (a : ℚ) : ℚ[X] := X ^ 7 - C (-(a / 4))

theorem septic_irred {a : ℚ} (ha : a ≠ 0) (h : padicValRat 2 a = 0) :
    Irreducible (septic a) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 7)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 4 = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  rw [padicValRat.pow, padicValRat.neg, padicValRat.div ha (by norm_num), h, hfour] at hval
  norm_num at hval
  omega

theorem c7_irred : Irreducible (septic 1) := septic_irred (by norm_num) (by simp)

theorem d7_irred : Irreducible (septic (5 ^ 9)) := by
  have h : padicValRat 2 5 = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  exact septic_irred (by norm_num) (by rw [padicValRat.pow, h, mul_zero])

theorem norm_point {a : ℚ} [Fact (Irreducible (septic a))] (x : ℚ) :
    Algebra.norm ℚ (AdjoinRoot.of (septic a) x - AdjoinRoot.root (septic a)) =
      x ^ 7 + a / 4 := by
  have ns := norm_eval (f := septic a) (monic_X_pow_sub_C _ (by decide : 7 ≠ 0)) (X - C x)
  have dim : Module.finrank ℚ (AdjoinRoot (septic a)) = 7 :=
    finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow_sub_C (-(a / 4)))
  have deg : (septic a).natDegree = 7 := natDegree_X_pow_sub_C _
  have hm : Algebra.norm ℚ (-1 : AdjoinRoot (septic a)) = -1 := by
    simpa only [map_neg, map_one, dim, show (-1:ℚ)^7 = -1 by norm_num] using
      Algebra.norm_algebraMap (R := ℚ) (S := AdjoinRoot (septic a)) (-1 : ℚ)
  rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, resultant_comm,
    natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl, deg] at ns
  rw [← neg_sub (AdjoinRoot.root _) (AdjoinRoot.of _ _), ← neg_one_mul, map_mul, hm, ns]
  simp only [septic, eval_sub, eval_pow, eval_X, eval_C, sub_neg_eq_add]
  ring

theorem c7_norm {x y : ℚ} (h : y^2 = 20*x^7+5) :
    Algebra.norm ℚ ((5 : AdjoinRoot (septic 1)) *
      (AdjoinRoot.of (septic 1) x - AdjoinRoot.root (septic 1))) =
        (125*y/2)^2 := by
  have : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩
  have dim : Module.finrank ℚ (AdjoinRoot (septic 1)) = 7 :=
    finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow_sub_C (-(1 / 4)))
  have hn : Algebra.norm ℚ (5 : AdjoinRoot (septic 1)) = 5^7 := by
    simpa only [map_ofNat, dim] using
      Algebra.norm_algebraMap (R := ℚ) (S := AdjoinRoot (septic 1)) (5 : ℚ)
  rw [map_mul, hn, norm_point, div_pow, mul_pow, h]
  ring

theorem d7_norm {x y : ℚ} (h : y^2 = 4*x^7+5^9) :
    Algebra.norm ℚ (AdjoinRoot.of (septic (5^9)) x - AdjoinRoot.root (septic (5^9))) =
        (y/2)^2 := by
  have : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩
  rw [norm_point, div_pow, h]
  ring
end Fermat57.Descent
