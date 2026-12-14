import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted for this bundle from SuperPolyChar2.Part56NativeFrobeniusCoordinate. See entry for licenses and changes.
section Part56NativeFrobeniusCoordinate
namespace SuperPolyChar2.Part56NativeFrobeniusCoordinate

variable {F : Type*} [Field F] [CharP F 2]

set_option maxHeartbeats 4000000 in
theorem telescope (z f : F) (hz : z^2+z=f) (r : ℕ) :
    z^(2^r) = z + ∑ i ∈ Finset.range r, f^(2^i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ (2:ℕ), pow_mul (z:F)]
    have hpow : (z^(2^r))^2 + z^(2^r) = f^(2^r) := by
      rw [← hz, add_pow_char_pow, ← pow_mul z 2, Nat.mul_comm 2, pow_mul z (2^r) 2]
    linear_combination hpow + ih - (CharP.cast_eq_zero F 2)*(z^(2^r))

omit [CharP F 2] in

set_option maxHeartbeats 4000000 in
theorem chord_slope (x z S : F) (q : ℕ)
    (hden : x+x^q ≠ 0) (hz : z^q=z+S) :
    ((x*z)+(x*z)^q+x^q)/(x+x^q) =
      z+x^q*(S+1)/(x+x^q) := by
  rw [mul_pow,hz]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
theorem chord_output (x z c v : F) (q : ℕ)
    (hf : z^2+z=x+c/x^2) :
    (z+v)^2+(z+v)+x+x^q = x^q+c/x^2+v^2+v := by
  rw [CharTwo.add_sq]
  linear_combination hf + (CharP.cast_eq_zero F 2)*x

set_option maxHeartbeats 4000000 in
theorem infinity_reexpression (x c S v w : F) (r : ℕ)
    (hS : S^2+S=(x+c/x^2)^(2^r)+(x+c/x^2))
    (hv : v=S+1+w) :
    x^(2^r)+c/x^2+v^2+v = x+c^(2^r)/x^(2*2^r)+w^2+w := by
  rw [hv, CharTwo.add_sq, CharTwo.add_sq, one_pow,
    (add_pow_char_pow), div_pow, ← pow_mul] at *
  linear_combination hS + (CharP.cast_eq_zero F 2) * (x^(2^r)+c/x^2+1)

set_option maxHeartbeats 4000000 in
theorem frobenius_minus_id_x (x z c : F) (r : ℕ)
    (hf : z^2+z=x+c/x^2) (hden : x+x^(2^r) ≠ 0) :
    let q := 2^r
    let lam := ((x*z)+(x*z)^q+x^q)/(x+x^q)
    let S := ∑ i ∈ Finset.range r, (x+c/x^2)^(2^i)
    let v := x^q*(S+1)/(x+x^q)
    lam^2+lam+x+x^q = x^q+c/x^2+v^2+v := by
  dsimp only
  rw [chord_slope x z _ _ hden (telescope z _ hf r)]
  exact chord_output x z c _ _ hf

open WeierstrassCurve.Affine in

set_option maxHeartbeats 4000000 in
theorem affine_frobenius_minus_id_x [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (h1 : W.a₁=1) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (x z c : F) (r : ℕ) (hf : z^2+z=x+c/x^2) (hden : x+x^(2^r) ≠ 0) :
    let q := 2^r
    let S := ∑ i ∈ Finset.range r, (x+c/x^2)^(2^i)
    let v := x^q*(S+1)/(x+x^q)
    W.addX x (x^q) (W.slope x (x^q) (x*z) (W.negY (x^q) ((x*z)^q))) =
      x^q+c/x^2+v^2+v := by
  dsimp only
  have hx : x ≠ x^(2^r) := by
    intro E
    exact hden (by rw [← E, CharTwo.add_self_eq_zero])
  rw [slope_of_X_ne hx]
  have slope_eq :
      (x*z-W.negY (x^(2^r)) ((x*z)^(2^r)))/(x-x^(2^r)) =
      ((x*z)+(x*z)^(2^r)+x^(2^r))/(x+x^(2^r)) := by
    simp [negY,h1,h3,sub_eq_add_neg,CharTwo.neg_eq,add_assoc]
  rw [slope_eq]
  simpa only [addX,h1,h2,one_mul,sub_eq_add_neg,CharTwo.neg_eq,add_zero] using
    frobenius_minus_id_x x z c r hf hden

end SuperPolyChar2.Part56NativeFrobeniusCoordinate

end Part56NativeFrobeniusCoordinate

-- Adapted for this bundle from SuperPolyChar2.Part56NativeFrobeniusPoles. See entry for licenses and changes.
section Part56NativeFrobeniusPoles
namespace SuperPolyChar2.Part56NativeFrobeniusPoles

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def numerator (q : ℕ) (c : K) (d A : K[X]) : K[X] :=
  X^q*(X*d)^2+C c*d^2+A^2+A*(X*d)

set_option maxHeartbeats 4000000 in
theorem numerator_eval_zero (q : ℕ) (c : K) (d A : K[X])
    (hd : d.eval 0 = 1) (hA : (A.eval 0)^2 = c) :
    (numerator q c d A).eval 0 = 0 := by
  simp [numerator,hd,hA,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 4000000 in
theorem numerator_derivative_zero (q : ℕ) (c : K) (d A : K[X])
    (hd : d.eval 0 = 1) :
    (numerator q c d A).derivative.eval 0 = A.eval 0 := by
  simp [numerator,pow_two,derivative_add,derivative_mul,hd,
    mul_comm,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 4000000 in
theorem exact_zero_factor (q : ℕ) (c : K) (d A : K[X])
    (hd : d.eval 0 = 1) (hA : (A.eval 0)^2 = c) (h0 : A.eval 0 ≠ 0) :
    X ∣ numerator q c d A ∧ ¬ X^2 ∣ numerator q c d A := by
  constructor
  · have E := numerator_eval_zero q c d A hd hA
    have H : X-C (0:K) ∣ numerator q c d A := dvd_iff_isRoot.mpr E
    simpa using H
  · rintro ⟨B,e⟩
    have E := numerator_derivative_zero q c d A hd
    rw [e] at E
    have Z : (derivative (X^2 * B)).eval 0 = 0 := by
      simp [pow_two,derivative_mul]
    exact h0 (E.symm.trans Z)

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem nonzero_place_cancellation (q : ℕ) (c : K) (d A : K[X]) (a : K)
    (hd : d.eval a = 0) :
    ((X-C a)^2 ∣ numerator q c d A ↔ A.eval a = 0) ∧
    (X-C a ∣ numerator q c d A ↔ A.eval a = 0) := by
  have evaln : (numerator q c d A).eval a = (A.eval a)^2 := by simp [numerator,hd]
  have first : X-C a ∣ numerator q c d A ↔ A.eval a = 0 := by
    rw [dvd_iff_isRoot, IsRoot.def,evaln,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)]
  refine ⟨⟨fun h => first.mp ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h),?_⟩,first⟩
  intro h
  obtain ⟨B,hB⟩ : X-C a ∣ d := dvd_iff_isRoot.mpr hd
  obtain ⟨E,hE⟩ : X-C a ∣ A := dvd_iff_isRoot.mpr h
  rw [hB,hE,numerator]
  refine ⟨X^q*(X*B)^2+C c*B^2+E^2+E*(X*B),?_⟩
  ring

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
noncomputable def traceNum (c : K) : ℕ → K[X]
  | 0 => 0
  | r+1 => (traceNum c r)^2 + X^(2^(r+1)-2)*(X^3+C c)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem traceNum_at_zero (c : K) (r : ℕ) :
    (traceNum c (r+1)).eval 0 = c^(2^r) := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    have hr : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
    have he : 2^(r+1+1)-2 ≠ 0 := by
      rw [pow_succ, pow_succ]
      omega
    rw [traceNum, eval_add, eval_pow, ih, eval_mul, eval_pow, eval_X,
      zero_pow he, zero_mul, add_zero, pow_succ (2:ℕ) r, pow_mul]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
noncomputable def actualA (c : K) (r : ℕ) : K[X] := traceNum c r+X^(2^r)

set_option maxHeartbeats 4000000 in
noncomputable def actualD (K : Type*) [Field K] (r : ℕ) : K[X] := 1+X^(2^r-1)

set_option maxHeartbeats 4000000 in
theorem actual_zero_factor [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) (hc : c ≠ 0) :
    X ∣ numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) ∧
    ¬ X^2 ∣ numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) := by
  have hr : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
  have H : 2^(r+1)-1 ≠ 0 := by rw [pow_succ]; omega
  have a : (actualA c (r+1)).eval 0 = c^(2^r) := by
    simp [actualA,traceNum_at_zero,zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))]
  apply exact_zero_factor
  · simp [actualD, zero_pow H]
  · rw [a,←pow_mul,←pow_succ,←hq]
    exact FiniteField.pow_card c
  · rw [a]
    exact pow_ne_zero _ hc

set_option maxHeartbeats 4000000 in
theorem traceNum_eval (c a z : K) (ha : a ≠ 0)
    (hf : z^2+z=a+c/a^2) (r : ℕ) :
    (traceNum c r).eval a = a^(2^r)*(z^(2^r)+z) := by
  induction r with
  | zero => simp [traceNum,CharTwo.add_self_eq_zero]
  | succ r ih =>
    have h2 : 2 ≤ 2^(r+1) := by
      have H : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
    have ep : a^(2^(r+1)-2)*a^2=a^(2^(r+1)) := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    have term : a^(2^(r+1)-2)*(a^3+c)=a^(2^(r+1))*(a+c/a^2) := by
      rw [← ep]
      field_simp
    have hz : (z^(2^r)+z)^2+(a+c/a^2)=(z^(2^r))^2+z := by
      rw [CharTwo.add_sq]
      linear_combination -hf + (CharP.cast_eq_zero K 2)*z^2
    rw [traceNum,eval_add,eval_pow,ih,eval_mul,eval_pow,eval_X,
      eval_add,eval_pow,eval_X,eval_C,term,pow_succ (2:ℕ) r,
      pow_mul a,pow_mul z,mul_pow,← mul_add,hz]

set_option maxHeartbeats 4000000 in
theorem actualA_at_rational_point [Fintype K] (c a z : K) (ha : a ≠ 0)
    (hf : z^2+z=a+c/a^2) {r : ℕ} (hq : Fintype.card K = 2^r) :
    (actualA c r).eval a = a := by
  have ap : a^(2^r)=a := hq ▸ FiniteField.pow_card a
  have zp : z^(2^r)=z := hq ▸ FiniteField.pow_card z
  simp [actualA,traceNum_eval c a z ha hf r,ap,zp,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 4000000 in
theorem traceNum_eval_sum (c a : K) (ha : a ≠ 0) (r : ℕ) :
    (traceNum c r).eval a = a^(2^r) *
      (∑ i ∈ Finset.range r, (a+c/a^2)^(2^i)) := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    have h2 : 2 ≤ 2^(r+1) := by
      have H : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
    have ep : a^(2^(r+1)-2)*a^2=a^(2^(r+1)) := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    have term : a^(2^(r+1)-2)*(a^3+c)=a^(2^(r+1))*(a+c/a^2) := by
      rw [← ep]
      field_simp
    rw [traceNum,eval_add,eval_pow,ih,eval_mul,eval_pow,eval_X,
      eval_add,eval_pow,eval_X,eval_C,term,pow_succ (2:ℕ) r,
      pow_mul a,mul_pow,← mul_add, Finset.sum_range_succ']
    congr 1
    rw [sum_pow_char 2 (Finset.range r) (fun i => (a+c/a^2)^(2^i))]
    simp only [pow_zero,pow_one,pow_succ (2:ℕ),pow_mul]

set_option maxHeartbeats 4000000 in
theorem actual_nonzero_factor [Fintype K] (c a : K) (ha : a ≠ 0) {r : ℕ}
    (hq : Fintype.card K = 2^(r+1)) :
    (X-C a)^2 ∣ numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) ↔
      (∑ i ∈ Finset.range (r+1), (a+c/a^2)^(2^i)) = 1 := by
  have d : (actualD K (r+1)).eval a = 0 := by
    have p := FiniteField.pow_card_sub_one_eq_one a ha
    rw [hq] at p
    simp [actualD,p,CharTwo.add_self_eq_zero]
  rw [(nonzero_place_cancellation _ _ _ _ _ d).1]
  have ap := FiniteField.pow_card a
  rw [hq] at ap
  rw [actualA,eval_add,eval_pow,eval_X,traceNum_eval_sum c a ha, ap]
  let S := ∑ i ∈ Finset.range (r+1), (a+c/a^2)^(2^i)
  change a*S+a=0 ↔ S=1
  rw [show a*S+a=a*(S+1) by ring, mul_eq_zero, or_iff_right ha]
  exact ⟨fun e => by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left e,
    fun e => by rw [e,CharTwo.add_self_eq_zero]⟩

end SuperPolyChar2.Part56NativeFrobeniusPoles

end Part56NativeFrobeniusPoles

-- Adapted for this bundle from SuperPolyChar2.Part56NativeDegreeAggregate. See entry for licenses and changes.
section Part56NativeDegreeAggregate
namespace SuperPolyChar2.Part56NativeDegreeAggregate

open Polynomial Finset GCDMonoid Part56NativeFrobeniusPoles
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

set_option maxHeartbeats 4000000 in
noncomputable def rawDen (K : Type*) [Field K] (r : ℕ) : K[X] :=
  (X*actualD K (r+1))^2

set_option maxHeartbeats 4000000 in
noncomputable def rawNum (c : K) (r : ℕ) : K[X] :=
  numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1))

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem unsquared_den_eq (r : ℕ) :
    X*actualD K (r+1) = (X : K[X])^(2^(r+1)) - X := by
  have hp : 0 < 2^(r+1) := by positivity
  have e : 1+(2^(r+1)-1)=2^(r+1) := by omega
  calc
    _ = X + (X:K[X])^1 * X^(2^(r+1)-1) := by simp [actualD,mul_add]
    _ = _ := by rw [←pow_add,e]; simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]

set_option maxHeartbeats 4000000 in
theorem rawDen_nonzero (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    rawDen K r ≠ 0 := by
  rw [rawDen,unsquared_den_eq,←hq]
  exact pow_ne_zero _ (X_pow_sub_X_ne_zero Fintype.one_lt_card)

set_option maxHeartbeats 4000000 in
theorem rawDen_roots (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    (rawDen K r).roots = 2 • (univ : Finset K).val := by
  rw [rawDen,roots_pow,unsquared_den_eq,←hq,FiniteField.roots_X_pow_card_sub_X]

set_option maxHeartbeats 4000000 in
theorem rawDen_degree (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    (rawDen K r).natDegree = 2 * Fintype.card K := by
  rw [rawDen,natDegree_pow,unsquared_den_eq,←hq]
  have deg : ((X : K[X])^(Fintype.card K) - X).natDegree = Fintype.card K := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using Fintype.one_lt_card (α:=K)),
      natDegree_X_pow]
  rw [deg,Nat.mul_comm]

set_option maxHeartbeats 4000000 in
theorem rawDen_splits (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    (rawDen K r).Splits := by
  rw [splits_iff_card_roots,rawDen_roots r hq,rawDen_degree r hq,Multiset.card_nsmul]
  rfl

set_option maxHeartbeats 4000000 in
theorem rawDen_multiplicity (r : ℕ) (hq : Fintype.card K = 2^(r+1)) (a : K) :
    rootMultiplicity a (rawDen K r) = 2 := by
  rw [← count_roots,rawDen_roots r hq,Multiset.count_nsmul]
  simp

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem gcd_mul_root_le_iff {N D : K[X]} (hD : D ≠ 0) (a : K) (j : ℕ) :
    j ≤ rootMultiplicity a (gcd N D) ↔ (X-C a)^j ∣ N ∧ (X-C a)^j ∣ D := by
  have hG : gcd N D ≠ 0 := fun e => hD (zero_dvd_iff.mp (e ▸ gcd_dvd_right N D))
  rw [le_rootMultiplicity_iff hG]
  exact ⟨fun h => ⟨h.trans (gcd_dvd_left _ _), h.trans (gcd_dvd_right _ _)⟩,
    fun h => dvd_gcd h.1 h.2⟩

set_option maxHeartbeats 4000000 in
noncomputable def cancelMass (c : K) (r : ℕ) (a : K) : ℕ :=
  if a=0 then 1 else
  if (∑ i ∈ range (r+1), (a+c/a^2)^(2^i))=1 then 2 else 0

set_option maxHeartbeats 4000000 in
theorem gcd_root_count (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) (a : K) :
    rootMultiplicity a (gcd (rawNum c r) (rawDen K r)) = cancelMass c r a := by
  let N := rawNum c r
  let D := rawDen K r
  let m := rootMultiplicity a (gcd N D)
  have d0 : D ≠ 0 := rawDen_nonzero r hq
  have Dm : rootMultiplicity a D=2 := rawDen_multiplicity r hq a
  have Ddiv : ∀ j, (X-C a)^j ∣ D ↔ j≤2 := fun j => by
    rw [←Dm,le_rootMultiplicity_iff d0]
  have general : ∀ j, j ≤ m ↔ (X-C a)^j ∣ N ∧ j≤2 := fun j => by
    rw [gcd_mul_root_le_iff d0,Ddiv]
  change m = cancelMass c r a
  have mle : m ≤ 2 := ((general m).mp le_rfl).2
  by_cases a0 : a=0
  · subst a
    simp only [cancelMass,ite_true]
    obtain ⟨h1,h2⟩ := actual_zero_factor c r hq hc
    have hm1 := (general 1).mpr ⟨by simpa [N,rawNum] using h1,by decide⟩
    have hm2 : ¬ 2≤ m := fun h => h2 (by simpa [N,rawNum] using ((general 2).mp h).1)
    omega
  · have dv := actual_nonzero_factor c a a0 hq
    simp only [cancelMass,a0,ite_false]
    by_cases S : (∑ i ∈ range (r+1), (a+c/a^2)^(2^i))=1
    · have hm2 := (general 2).mpr ⟨dv.mpr S, le_rfl⟩
      simp [S]
      omega
    · have Droot : (actualD K (r+1)).eval a = 0 := by
        have p := FiniteField.pow_card_sub_one_eq_one a a0
        rw [hq] at p
        simp [actualD,p,CharTwo.add_self_eq_zero]
      have E := nonzero_place_cancellation (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) a Droot
      have hm1 : ¬ 1 ≤ m := fun h => S (dv.mp (E.1.mpr (E.2.mp (by
        simpa [N,rawNum] using ((general 1).mp h).1))))
      simp [S]
      omega

set_option maxHeartbeats 4000000 in
theorem gcd_degree (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) :
    (gcd (rawNum c r) (rawDen K r)).natDegree = ∑ a : K, cancelMass c r a := by
  let g := gcd (rawNum c r) (rawDen K r)
  have gs : g.Splits := (rawDen_splits r hq).of_dvd (rawDen_nonzero r hq) (gcd_dvd_right _ _)
  change g.natDegree = _
  calc _ = g.roots.card := gs.natDegree_eq_card_roots
       _ = ∑ a : K, g.roots.count a := (Multiset.sum_count_eq_card (fun _ _ => mem_univ _)).symm
       _ = _ := sum_congr rfl (fun a _ => by rw [count_roots]; exact gcd_root_count c hc r hq a)

open scoped Polynomial in
set_option maxHeartbeats 4000000 in
noncomputable def frobRational (c : K) (r : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (rawNum c r) /
    algebraMap K[X] (RatFunc K) (rawDen K r)

set_option maxHeartbeats 4000000 in
theorem denominator_degree (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) :
    (frobRational c r).denom.natDegree =
      2*Fintype.card K - ∑ a : K, cancelMass c r a := by
  let N := rawNum c r
  let D := rawDen K r
  let g := gcd N D
  have d0 : D ≠ 0 := rawDen_nonzero r hq
  have g0 : g ≠ 0 := fun e => d0 (zero_dvd_iff.mp (e ▸ gcd_dvd_right N D))
  have eq : (D/g)*g = D := by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_right N D)
  have v0 : D/g ≠ 0 := fun e => d0 (by rw [← eq,e,zero_mul])
  have e := congrArg Polynomial.natDegree eq
  rw [natDegree_mul v0 g0,rawDen_degree r hq,gcd_degree c hc r hq] at e
  rw [frobRational, RatFunc.denom_div _ d0,
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr v0))]
  change (D/g).natDegree = _
  omega

end SuperPolyChar2.Part56NativeDegreeAggregate

end Part56NativeDegreeAggregate

-- Adapted for this bundle from SuperPolyChar2.Part56NativeInfinity. See entry for licenses and changes.
section Part56NativeInfinity
namespace SuperPolyChar2.Part56NativeInfinity

open Polynomial GCDMonoid Part56NativeFrobeniusPoles Part56NativeDegreeAggregate
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem trace_addend (c : K) (q : ℕ) (hq : 0 < q) :
    X^(q*2-2)*(X^3+C c) =
      ((X:K[X])^q)^2*X + C c*(X^(q-1))^2 := by
  have e : (q*2-2)+3=q*2+1 := by omega
  have e' : (q-1)*2=q*2-2 := by omega
  rw [mul_add, ←pow_add, e, pow_add _ _ 1, pow_one, pow_mul,
    show ((X:K[X])^(q-1))^2 = X^(q*2-2) by rw [←pow_mul,e'],mul_comm _ (C c)]

set_option maxHeartbeats 4000000 in
theorem traceNum_telescope (c : K) (r : ℕ) :
    let q := 2^r
    let B := traceNum c r
    let Y : K[X] := X^q
    let Z : K[X] := X^(q-1)
    B^2+B*Y=Y^3+C (c^q)+Y^2*X+C c*Z^2 := by
  dsimp only
  induction r with
  | zero =>
    simp only [traceNum,pow_zero,pow_one,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul,zero_add,Nat.sub_self]
    rw [show (X:K[X])^2*X=X^3 by ring]
    linear_combination -(CharP.cast_eq_zero K[X] 2)*((X:K[X])^3+C c)
  | succ r ih =>
    let q := 2^r
    let Y : K[X] := X^q
    let Z : K[X] := X^(q-1)
    let B := traceNum c r
    let M := Y^2*X+C c*Z^2
    have q0 : 0 < q := by dsimp [q]; positivity
    have zE : Z*X=Y := by
      dsimp [Z,Y]
      rw [show X^(q-1)*X = (X:K[X])^(q-1+1) by rw [pow_add,pow_one],
        Nat.sub_add_cancel q0]
    have qE : q*2-1=(q-1)*2+1 := by omega
    have shift : traceNum c (r+1)=B^2+M := by
      rw [traceNum,pow_succ (2:ℕ) r, trace_addend c q q0]
    have hyp : B^2+B*Y=Y^3+C (c^q)+Y^2*X+C c*Z^2 := ih
    rw [shift, pow_succ (2:ℕ) r]
    change (B^2+M)^2+(B^2+M)*(X:K[X])^(q*2) =
      ((X:K[X])^(q*2))^3+C (c^(q*2))+((X:K[X])^(q*2))^2*X+
        C c*(X^(q*2-1))^2
    have Zpow : (X:K[X])^(q*2-1)=Z^2*X := by
      dsimp [Z]
      rw [qE,pow_add (X:K[X]) ((q-1)*2) 1,pow_one,pow_mul (X:K[X]) (q-1) 2]
    rw [Zpow,pow_mul (X:K[X]) q 2,pow_mul c q 2,map_pow]
    change (B^2+M)^2+(B^2+M)*Y^2 =
      (Y^2)^3+(C (c^q))^2+(Y^2)^2*X+C c*(Z^2*X)^2
    calc
      _ = (B^2+B*Y)^2+M^2+M*Y^2 := by
        simp only [CharTwo.add_sq,mul_pow]
        ring
      _ = _ := by
        rw [hyp,← zE]
        dsimp [M]
        rw [← zE]
        simp only [CharTwo.add_sq,mul_pow]
        ring_nf
        simp only [show (2:K[X])=0 from CharP.cast_eq_zero _ 2,mul_zero,add_zero]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem traceNum_degree_bound (c : K) (r : ℕ) :
    2*(traceNum c r).natDegree ≤ 3*2^r := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    let B := traceNum c r
    let q := 2^r
    let R : K[X] := X^(q*2-2)*(X^3+C c)
    have q0 : 0< q := by dsimp [q]; positivity
    have dB : (B^2).natDegree ≤ 3*q := by rw [natDegree_pow]; exact ih
    have dC : ((X:K[X])^3+C c).natDegree ≤ 3 := by
      exact (natDegree_add_le _ _).trans (by simp)
    have dR : R.natDegree ≤ 3*q := by
      have H := natDegree_mul_le_of_le (p:=(X:K[X])^(q*2-2))
        (q:=(X:K[X])^3+C c) (m:=q*2-2) (n:=3) (by simp) dC
      change R.natDegree ≤ _ at H
      omega
    change 2*(traceNum c (r+1)).natDegree ≤ _
    rw [show traceNum c (r+1)=B^2+R by rfl,pow_succ (2:ℕ) r]
    have H := (natDegree_add_le (B^2) R).trans (max_le dB dR)
    change 2*(B^2+R).natDegree ≤ 3*(q*2)
    omega

set_option maxHeartbeats 4000000 in
theorem rawNum_expansion [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    let Y : K[X] := X^(2^(r+1))
    rawNum c r = Y^2*X+Y*X^2+Y*X+(traceNum c (r+1))*X := by
  let q := 2^(r+1)
  let Y : K[X] := X^q
  let Z : K[X] := X^(q-1)
  let B := traceNum c (r+1)
  have cq : c^q=c := by change c^(2^(r+1))=c; rw [← hq]; exact FiniteField.pow_card c
  have H : B^2+B*Y=Y^3+C (c^q)+Y^2*X+C c*Z^2 := traceNum_telescope c (r+1)
  rw [cq] at H
  change rawNum c r = Y^2*X+Y*X^2+Y*X+B*X
  have D : X*actualD K (r+1)=X+Y := by
    rw [unsquared_den_eq]
    change Y-X=X+Y
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  rw [rawNum,numerator,D]
  change Y*(X+Y)^2+C c*(1+Z)^2+(B+Y)^2+(B+Y)*(X+Y)=_
  simp only [CharTwo.add_sq,one_pow]
  linear_combination H + (CharP.cast_eq_zero K[X] 2)*(Y^3+C c+C c*Z^2+Y^2)

set_option maxHeartbeats 4000000 in
theorem rawNum_degree [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    (rawNum c r).natDegree = 2*Fintype.card K+1 := by
  let q := 2^(r+1)
  let Y : K[X] := X^q
  let B := traceNum c (r+1)
  have hq2 : 2≤ q := by
    dsimp [q]; rw [pow_succ]
    have h : 1≤2^r := Nat.one_le_pow _ _ (by decide)
    omega
  have db : 2*B.natDegree≤3*q := traceNum_degree_bound c (r+1)
  have dY : Y.natDegree=q := natDegree_X_pow q
  have dY2X : (Y^2*X).natDegree=q*2+1 := by
    dsimp [Y]; rw [←pow_mul,show (X:K[X])^(q*2)*X=X^(q*2+1) by rw [pow_add,pow_one],
      natDegree_X_pow]
  have dBX : (B*X).natDegree≤ B.natDegree+1 :=
    natDegree_mul_le_of_le le_rfl (by simp)
  have dyX : (Y*X).natDegree≤ q+1 := natDegree_mul_le_of_le dY.le (by simp)
  have dyX2 : (Y*X^2).natDegree≤ q+2 := natDegree_mul_le_of_le dY.le (by simp)
  have H1 : ((Y*X+B*X)).natDegree< q*2+1 := by
    have H := natDegree_add_le (Y*X) (B*X)
    have H' : max (q+1) (B.natDegree+1) < q*2+1 := max_lt (by omega) (by omega)
    exact lt_of_le_of_lt (H.trans (max_le_max dyX dBX)) H'
  have H2 : (Y*X^2+(Y*X+B*X)).natDegree < q*2+1 := by
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) H1)
  have E : rawNum c r = Y^2*X+(Y*X^2+(Y*X+B*X)) := by
    rw [rawNum_expansion c r hq]
    change Y^2*X+Y*X^2+Y*X+B*X=_
    ring
  rw [E,natDegree_add_eq_left_of_natDegree_lt (by rwa [dY2X]),dY2X,hq]
  change q*2+1=2*q+1
  omega

set_option maxHeartbeats 4000000 in
theorem reduced_degree_gap [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    (frobRational c r).num.natDegree=(frobRational c r).denom.natDegree+1 := by
  let N := rawNum c r
  let D := rawDen K r
  let g := gcd N D
  have d0 : D ≠ 0 := rawDen_nonzero r hq
  have n0 : N ≠ 0 := by
    intro E
    have h := rawNum_degree c r hq
    change N.natDegree = _ at h
    rw [E,natDegree_zero] at h
    omega
  have g0 : g ≠ 0 := fun e => d0 (zero_dvd_iff.mp (e ▸ gcd_dvd_right N D))
  have EgD : g*(D/g)=D := EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_right N D)
  have EgN : g*(N/g)=N := EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_left N D)
  have vd : D/g ≠ 0 := fun e => d0 (by rw [← EgD,e,mul_zero])
  have vn : N/g ≠ 0 := fun e => n0 (by rw [← EgN,e,mul_zero])
  have ed := congrArg Polynomial.natDegree EgD
  have en := congrArg Polynomial.natDegree EgN
  rw [natDegree_mul g0 vd, rawDen_degree r hq] at ed
  rw [natDegree_mul g0 vn, rawNum_degree c r hq] at en
  rw [frobRational,RatFunc.num_div,RatFunc.denom_div _ d0,
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr vd)),
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr vd))]
  change (N/g).natDegree=(D/g).natDegree+1
  omega

set_option maxHeartbeats 4000000 in
theorem projective_degree_formula [Fintype K] (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    max (frobRational c r).num.natDegree (frobRational c r).denom.natDegree =
      2*Fintype.card K - (∑ a : K, cancelMass c r a) + 1 := by
  rw [reduced_degree_gap c r hq,max_eq_left (by omega),denominator_degree c hc r hq]

end SuperPolyChar2.Part56NativeInfinity

end Part56NativeInfinity

-- Adapted for this bundle from SuperPolyChar2.Part56NativeGenericSubstitution. See entry for licenses and changes.
section Part56NativeGenericSubstitution
namespace SuperPolyChar2.Part56NativeGenericSubstitution

open Polynomial Finset Part56NativeFrobeniusPoles Part56NativeDegreeAggregate
open Part56NativeFrobeniusCoordinate
open WeierstrassCurve.Affine
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
  [Algebra (RatFunc K) L]

set_option maxHeartbeats 4000000 in
noncomputable def polyToExtension : K[X] →+* L :=
  (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))

omit [CharP K 2] [CharP L 2] [Algebra (RatFunc K) L] in
set_option maxHeartbeats 4000000 in
theorem map_traceNum_eval (e : K[X] →+* L) (c : K) (r : ℕ) :
    e (traceNum c r) = (traceNum (e (C c)) r).eval (e X) := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    simp only [traceNum,map_add,map_mul,map_pow,eval_add,eval_mul,eval_pow,eval_X,eval_C,ih]

set_option maxHeartbeats 4000000 in
theorem generic_frobenius_minus_id_substitution [DecidableEq L]
    (c : K) (r : ℕ) (W : WeierstrassCurve.Affine L)
    (h1 : W.a₁=1) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (z : L) :
    let e : K[X] →+* L := polyToExtension
    let x := e X
    let Cx := e (C c)
    let q := 2^(r+1)
    z^2+z=x+Cx/x^2 → x+x^q≠0 →
      algebraMap (RatFunc K) L (frobRational c r) =
        W.addX x (x^q) (W.slope x (x^q) (x*z) (W.negY (x^q) ((x*z)^q))) := by
  dsimp only
  let e : K[X] →+* L := polyToExtension
  let x := e X
  let Cx := e (C c)
  let q := 2^(r+1)
  let S := ∑ i ∈ range (r+1), (x+Cx/x^2)^(2^i)
  change z^2+z=x+Cx/x^2 → x+x^q≠0 → _
  intro H hn
  have hx : x ≠ 0 := by
    intro h
    have q0 : q ≠ 0 := by dsimp [q]; positivity
    exact hn (by simp [h,zero_pow q0])
  have A : e (actualA c (r+1))=x^q*(S+1) := by
    rw [actualA,map_add,map_pow,map_traceNum_eval,traceNum_eval_sum _ _ hx]
    change x^q*S+x^q=_
    ring
  have D : e (X*actualD K (r+1))=x+x^q := by
    rw [unsquared_den_eq (K:=K),map_sub,map_pow]
    change x^q-x=x+x^q
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  have D' : e (actualD K (r+1))=(x+x^q)/x := by
    apply (eq_div_iff hx).mpr
    rw [←D,map_mul,mul_comm]
  have F := affine_frobenius_minus_id_x W h1 h2 h3 x z Cx (r+1) H hn
  change _ = x^q+Cx/x^2+(x^q*(S+1)/(x+x^q))^2+x^q*(S+1)/(x+x^q) at F
  rw [F]
  rw [frobRational,map_div₀ (algebraMap (RatFunc K) L)]
  change e (rawNum c r)/e (rawDen K r)=_
  rw [rawNum,rawDen,numerator]
  simp only [map_add,map_mul,map_pow]
  rw [D',A]
  change (x^q*(x*((x+x^q)/x))^2+Cx*((x+x^q)/x)^2+
    (x^q*(S+1))^2+x^q*(S+1)*(x*((x+x^q)/x)))/
    ((x*((x+x^q)/x))^2) = _
  have xD : x*((x+x^q)/x)=x+x^q := by field_simp
  rw [xD]
  field_simp

set_option maxHeartbeats 4000000 in
theorem generic_frobenius_minus_id [Fintype K] [DecidableEq L]
    (c : K) (r : ℕ) (hq : Fintype.card K=2^(r+1))
    (W : WeierstrassCurve.Affine L) (h1 : W.a₁=1) (h2 : W.a₂=0) (h3 : W.a₃=0)
    (z : L) :
    let e : K[X] →+* L := polyToExtension
    let x := e X
    let Cx := e (C c)
    let q := 2^(r+1)
    z^2+z=x+Cx/x^2 →
      algebraMap (RatFunc K) L (frobRational c r) =
        W.addX x (x^q) (W.slope x (x^q) (x*z) (W.negY (x^q) ((x*z)^q))) := by
  dsimp only
  intro hz
  apply generic_frobenius_minus_id_substitution c r W h1 h2 h3 z hz
  let e : K[X] →+* L := polyToExtension
  change e X+(e X)^(2^(r+1))≠0
  have I : Function.Injective e :=
    (algebraMap (RatFunc K) L).injective.comp (RatFunc.algebraMap_injective K)
  have D : (X:K[X])+X^(2^(r+1)) ≠ 0 := by
    have H : (X:K[X])^(Fintype.card K)-X ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
    rw [hq,sub_eq_add_neg,CharTwo.neg_eq,add_comm] at H
    exact H
  intro E
  apply D
  apply I
  simpa only [map_add,map_pow,map_zero] using E

end SuperPolyChar2.Part56NativeGenericSubstitution

end Part56NativeGenericSubstitution

-- Adapted for this bundle from SuperPolyChar2.Part56NativeASField. See entry for licenses and changes.
section Part56NativeASField
namespace SuperPolyChar2.Part56NativeASField

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
private theorem degree_add_of_lt {a b : RatFunc K} (h : b.intDegree < a.intDegree)
    (ha : a ≠ 0) : (a+b).intDegree = a.intDegree := by
  have hab : a+b ≠ 0 := by
    intro H
    have A : a = -b := eq_neg_of_add_eq_zero_left H
    have B := congrArg RatFunc.intDegree A
    rw [RatFunc.intDegree_neg] at B
    omega
  have H := RatFunc.intDegree_add_le hab
  have E : (a+b)+(-b)=a := by ring
  have h' : (a+b)+(-b) ≠ 0 := by rwa [E]
  have H' := RatFunc.intDegree_add_le h'
  rw [E,RatFunc.intDegree_neg] at H'
  omega

set_option maxHeartbeats 4000000 in
theorem not_as_of_degree_one (a : RatFunc K) (ha : a.intDegree = 1) (z : RatFunc K) :
    z^2+z ≠ a := by
  intro H
  have hz : z ≠ 0 := by
    intro hz
    have ha' : a = 0 := by simpa [hz] using H.symm
    rw [ha',RatFunc.intDegree_zero] at ha
    omega
  have h2 : (z^2).intDegree = z.intDegree+z.intDegree := by
    rw [pow_two,RatFunc.intDegree_mul hz hz]
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hsum : z^2+z ≠ 0 := H ▸ ha0
  have hu := RatFunc.intDegree_add_le hsum
  rw [h2,H,ha] at hu
  have hp : 0 < z.intDegree := by omega
  have he := degree_add_of_lt (a := z^2) (b := z) (by omega) (pow_ne_zero _ hz)
  rw [h2,H,ha] at he
  omega

set_option maxHeartbeats 4000000 in
def rhs (c : K) : RatFunc K := RatFunc.X+RatFunc.C c/RatFunc.X^2

set_option maxHeartbeats 4000000 in
theorem rhs_degree (c : K) : (rhs c).intDegree = 1 := by
  by_cases h : c = 0
  · simp [rhs,h]
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hC : RatFunc.C c ≠ 0 := fun hc => h (RatFunc.C_injective (by simpa using hc))
  have d : (RatFunc.C c / (RatFunc.X : RatFunc K)^2).intDegree = -2 := by
    rw [RatFunc.intDegree_div hC (pow_ne_zero _ hx),pow_two,RatFunc.intDegree_mul hx hx]
    simp
  unfold rhs
  rw [degree_add_of_lt (by rw [d,RatFunc.intDegree_X]; decide) hx,RatFunc.intDegree_X]

set_option maxHeartbeats 4000000 in
theorem rhs_not_as (c : K) (z : RatFunc K) : z^2+z ≠ rhs c :=
  not_as_of_degree_one _ (rhs_degree c) z

set_option maxHeartbeats 4000000 in
def poly (c : K) : Polynomial (RatFunc K) := X^2+X-C (rhs c)

set_option maxHeartbeats 4000000 in
theorem poly_degree (c : K) : (poly c).natDegree = 2 := by
  have h : (X:Polynomial (RatFunc K)).natDegree <
      ((X:Polynomial (RatFunc K))^2).natDegree := by simp [natDegree_pow]
  have h2 : ((X:Polynomial (RatFunc K))^2+X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt h]
    simp [natDegree_pow]
  unfold poly
  rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt]
  · exact h2
  · simp [h2]

set_option maxHeartbeats 4000000 in
theorem poly_irreducible (c : K) : Irreducible (poly c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [poly_degree]
  intro z hz
  apply rhs_not_as c z
  apply sub_eq_zero.mp
  simpa [IsRoot,poly] using hz

set_option maxHeartbeats 4000000 in
instance (c : K) : Fact (Irreducible (poly c)) := ⟨poly_irreducible c⟩

set_option maxHeartbeats 4000000 in
abbrev Extension (c : K) := AdjoinRoot (poly c)

set_option maxHeartbeats 4000000 in
theorem extension_degree (c : K) : Module.finrank (RatFunc K) (Extension c)=2 := by
  change Module.finrank (RatFunc K) ((Polynomial (RatFunc K)) ⧸ Ideal.span {poly c}) = 2
  rw [finrank_quotient_span_eq_natDegree,poly_degree]

set_option maxHeartbeats 4000000 in
theorem root_relation (c : K) :
    let z : Extension c := AdjoinRoot.root (poly c)
    z^2+z = algebraMap (RatFunc K) (Extension c) (rhs c) := by
  dsimp only
  apply sub_eq_zero.mp
  have he := AdjoinRoot.eval₂_root (poly c)
  conv at he => enter [1,3]; rw [poly]
  simpa only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C,
    AdjoinRoot.algebraMap_eq] using he
end
end SuperPolyChar2.Part56NativeASField

end Part56NativeASField

-- Adapted for this bundle from SuperPolyChar2.Part56NativeASInvolution. See entry for licenses and changes.
section Part56NativeASInvolution
namespace SuperPolyChar2.Part56NativeASInvolution
open Polynomial Part56NativeASField
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
abbrev ordinate (c : K) : Extension c := AdjoinRoot.root (poly c)

set_option maxHeartbeats 4000000 in
theorem span_two (c : K) (v : Extension c) : ∃ a b : RatFunc K,
    v = algebraMap (RatFunc K) (Extension c) a +
      algebraMap (RatFunc K) (Extension c) b * ordinate c := by
  let P := AdjoinRoot.powerBasis (poly_irreducible c).ne_zero
  have hd : P.dim = 2 := poly_degree c
  let B := P.basis.reindex (finCongr hd)
  have H := B.sum_repr v
  rw [Fin.sum_univ_two] at H
  have B0 : B 0 = 1 := by
    simp only [B, Module.Basis.reindex_apply]
    change P.basis ((finCongr hd).symm 0) = 1
    rw [P.basis_eq_pow]
    simp
  have B1 : B 1 = ordinate c := by
    simp only [B, Module.Basis.reindex_apply]
    change P.basis ((finCongr hd).symm 1) = ordinate c
    rw [P.basis_eq_pow]
    simp [P]
  exact ⟨B.repr v 0, B.repr v 1, by simpa [B0,B1,Algebra.smul_def] using H.symm⟩

section Binary
variable [CharP K 2]

set_option maxHeartbeats 4000000 in
instance (c : K) : CharP (Extension c) 2 :=
  charP_of_injective_algebraMap (algebraMap (RatFunc K) (Extension c)).injective 2

set_option maxHeartbeats 4000000 in
private theorem twice_one (c : K) : (1 : Extension c)+1=0 := by
  simpa only [Nat.cast_ofNat,one_add_one_eq_two] using
    (CharP.cast_eq_zero (Extension c) 2 : ((2 : ℕ) : Extension c) = 0)

set_option maxHeartbeats 4000000 in
private theorem shifted_root (c : K) :
    (poly c).eval₂ (Algebra.ofId (RatFunc K) (Extension c)) (ordinate c+1) = 0 := by
  have o := root_relation c
  dsimp only at o
  conv => enter [1,3]; rw [poly]
  simp only [eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C]
  change (ordinate c+1)^2+(ordinate c+1)-algebraMap (RatFunc K) (Extension c) (rhs c)=0
  linear_combination o + (ordinate c+1)*twice_one c

set_option maxHeartbeats 4000000 in
def conjHom (c : K) : Extension c →ₐ[RatFunc K] Extension c :=
  AdjoinRoot.liftAlgHom (poly c) (Algebra.ofId (RatFunc K) (Extension c))
    (ordinate c+1) (shifted_root c)

set_option maxHeartbeats 4000000 in
@[simp] theorem conjHom_ordinate (c : K) : conjHom c (ordinate c) = ordinate c+1 := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

set_option maxHeartbeats 4000000 in
theorem conjHom_sq (c : K) :
    (conjHom c).comp (conjHom c) = AlgHom.id (RatFunc K) (Extension c) := by
  apply AdjoinRoot.algHom_ext
  change (conjHom c) ((conjHom c) (ordinate c)) = ordinate c
  rw [conjHom_ordinate,map_add,conjHom_ordinate,map_one,add_assoc,twice_one,add_zero]

set_option maxHeartbeats 4000000 in
def conjugation (c : K) : Extension c ≃ₐ[RatFunc K] Extension c :=
  AlgEquiv.ofAlgHom (conjHom c) (conjHom c) (conjHom_sq c) (conjHom_sq c)

set_option maxHeartbeats 4000000 in
@[simp] theorem conjugation_ordinate (c : K) : conjugation c (ordinate c) = ordinate c+1 :=
  conjHom_ordinate c

set_option maxHeartbeats 4000000 in
theorem conjugation_fixed_iff (c : K) (v : Extension c) :
    conjugation c v = v ↔ ∃ a : RatFunc K, algebraMap (RatFunc K) (Extension c) a = v := by
  constructor
  · intro H
    obtain ⟨a,b,hv⟩ := span_two c v
    let A := algebraMap (RatFunc K) (Extension c) a
    let B := algebraMap (RatFunc K) (Extension c) b
    change v = A+B*ordinate c at hv
    rw [hv,map_add,map_mul,conjugation_ordinate] at H
    have hA : conjugation c A = A := (conjugation c).commutes a
    have hB : conjugation c B = B := (conjugation c).commutes b
    rw [hA,hB] at H
    have zer : B = 0 := by linear_combination H
    exact ⟨a,by simpa only [zer,zero_mul,add_zero] using hv.symm⟩
  · rintro ⟨a,rfl⟩
    exact (conjugation c).commutes a

end Binary
end
end SuperPolyChar2.Part56NativeASInvolution

end Part56NativeASInvolution

-- Adapted for this bundle from SuperPolyChar2.Part63TraceDual. See entry for licenses and changes.
section Part63TraceDual
namespace SuperPolyChar2.Part63

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [Algebra.IsSeparable k K]

set_option maxHeartbeats 4000000 in
theorem exists_trace_mul_eq_one {c : K} (hc : c ≠ 0) :
    ∃ x : K, Algebra.trace k K (c*x) = 1 := by
  obtain ⟨y,hy⟩ := Algebra.trace_surjective k K (1 : k)
  refine ⟨c⁻¹*y,?_⟩
  rwa [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

set_option maxHeartbeats 4000000 in
theorem trace_pairing_coeff_injective :
    Function.Injective (fun c : K => fun x : K => Algebra.trace k K (c*x)) := by
  intro a b h
  by_contra hn
  obtain ⟨x,hx⟩ := exists_trace_mul_eq_one (k := k) (sub_ne_zero.mpr hn)
  have h' : Algebra.trace k K (a*x) = Algebra.trace k K (b*x) := congrFun h x
  rw [sub_mul, map_sub, h', sub_self] at hx
  exact zero_ne_one hx

end SuperPolyChar2.Part63

end Part63TraceDual

-- Adapted for this bundle from SuperPolyChar2.Part63ResidueTrace. See entry for licenses and changes.
section Part63ResidueTrace
namespace SuperPolyChar2.Part63
open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [Algebra.IsSeparable k K]

set_option maxHeartbeats 4000000 in
theorem residue_trace_detects {E a : K[X]} (hE : E.Monic) (ha : a ≠ 0)
    (hdeg : a.natDegree < E.natDegree) :
    ∃ x : K[X], x.natDegree < E.natDegree ∧
      Algebra.trace k K (((a*x) %ₘ E).coeff (E.natDegree-1)) = 1 := by
  obtain ⟨c,hc⟩ := exists_trace_mul_eq_one (k := k) (leadingCoeff_ne_zero.mpr ha)
  have hcn : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  let s := E.natDegree - 1 - a.natDegree
  let x := monomial s c
  have hxd : x.natDegree = s := natDegree_monomial_eq s hcn
  have hpos : s + a.natDegree = E.natDegree - 1 := by
    dsimp [s]
    omega
  have hx0 : x ≠ 0 := by
    intro hzero
    exact hcn (by simpa [x] using congrArg (fun p : K[X] => p.coeff s) hzero)
  have hax : a*x ≠ 0 := mul_ne_zero ha hx0
  have haxd : (a*x).natDegree < E.natDegree := by
    rw [natDegree_mul ha hx0, hxd, add_comm, hpos]
    omega
  refine ⟨x, hxd ▸ (show s < E.natDegree by omega), ?_⟩
  rw [(modByMonic_eq_self_iff hE).mpr (by
    rw [degree_eq_natDegree hax, degree_eq_natDegree hE.ne_zero]
    exact_mod_cast haxd)]
  change Algebra.trace k K ((a*monomial s c).coeff (E.natDegree-1)) = 1
  rw [← hpos, add_comm s, coeff_mul_monomial, coeff_natDegree]
  exact hc

end SuperPolyChar2.Part63

end Part63ResidueTrace

-- Adapted for this bundle from SuperPolyChar2.Part63ReciprocalAlgebra. See entry for licenses and changes.
section Part63ReciprocalAlgebra
namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical

section Ring
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 4000000 in
def reciprocalNumerator (x y z w : R) : R :=
  (x+y)*(z*w) + (z+w)*(x*y)

set_option maxHeartbeats 4000000 in
theorem reciprocal_clear_modulus {E η x y z w X₁ X₂ X₃ X₄ : R}
    (h₁ : E ∣ x * X₁ - 1) (h₂ : E ∣ y * X₂ - 1)
    (h₃ : E ∣ z * X₃ - 1) (h₄ : E ∣ w * X₄ - 1)
    (hs : E ∣ η * (X₁ + X₂ + X₃ + X₄)) :
    E ∣ η * reciprocalNumerator x y z w := by
  have hd := dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_left h₁ (y*z*w)) (dvd_mul_of_dvd_left h₂ (x*z*w)))
    (dvd_mul_of_dvd_left h₃ (x*y*w))) (dvd_mul_of_dvd_left h₄ (x*y*z))
  rw [show η * reciprocalNumerator x y z w =
      η * (X₁ + X₂ + X₃ + X₄) * (x*y*z*w) -
        η * ((x*X₁-1)*(y*z*w) + (y*X₂-1)*(x*z*w) +
          (z*X₃-1)*(x*y*w) + (w*X₄-1)*(x*y*z)) by unfold reciprocalNumerator; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hd _)

set_option maxHeartbeats 4000000 in
theorem reciprocal_factor_square {a b z w : R}
    (h : a*(z*w) + (z+w)*b = 0) : (a*z+b)*(a*w+b) = b^2 := by
  calc
    _ = b^2 + a*(a*(z*w) + (z+w)*b) := by ring
    _ = _ := by rw [h, mul_zero, add_zero]

set_option maxHeartbeats 4000000 in
theorem reciprocal_restore_modulus {E η E₀ g η₀ N : R}
    (he : E = g * E₀) (hf : η = g * η₀) (hd : E₀ ∣ N) : E ∣ η * N := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨η₀*t, ?_⟩
  rw [he, hf, ht]
  ring

variable [IsDomain R] [CharP R 2]

set_option maxHeartbeats 4000000 in
theorem reciprocal_diagonal_iff {x z w : R} (hx : x ≠ 0) :
    reciprocalNumerator x x z w = 0 ↔ z = w := by
  unfold reciprocalNumerator
  rw [CharTwo.add_self_eq_zero, zero_mul, zero_add, mul_eq_zero,
    ← CharTwo.sub_eq_add, sub_eq_zero]
  simp [hx]

set_option maxHeartbeats 4000000 in
theorem reciprocal_square_code_injective {x y z w z' w' : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (h : reciprocalNumerator x y z w = 0) (h' : reciprocalNumerator x y z' w' = 0)
    (he : (x+y)*z + x*y = (x+y)*z' + x*y) : z = z' ∧ w = w' := by
  have ha : x+y ≠ 0 := by rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr hxy
  have hz := mul_left_cancel₀ ha (add_right_cancel he)
  subst z'
  have h₁ := reciprocal_factor_square (a := x+y) (b := x*y) (z := z) (w := w) h
  have h₂ := reciprocal_factor_square (a := x+y) (b := x*y) (z := z) (w := w') h'
  have hf : (x+y)*z + x*y ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at h₁
    exact pow_ne_zero 2 (mul_ne_zero hx hy) h₁.symm
  exact ⟨rfl, mul_left_cancel₀ ha (add_right_cancel
    (mul_left_cancel₀ hf (h₁.trans h₂.symm)))⟩

end Ring

section Polynomials
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
noncomputable def reciprocalDivisorCount (p : K[X]) : ℕ :=
  Nat.card {d : K[X] // d ∣ p}

set_option maxHeartbeats 4000000 in
theorem reciprocal_divisors_finite {p : K[X]} (hp : p ≠ 0) :
    Finite {d : K[X] // d ∣ p} := by
  let code : {d : K[X] // d ∣ p} → (Fin (p.natDegree+1) → K) :=
    fun t j => t.val.coeff j
  apply Finite.of_injective code
  intro x y hxy
  apply Subtype.ext
  ext j
  by_cases hj : j < p.natDegree+1
  · exact congrFun hxy ⟨j,hj⟩
  · have hj' : p.natDegree < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_le_of_dvd x.property hp).trans_lt hj'),
      coeff_eq_zero_of_natDegree_lt ((natDegree_le_of_dvd y.property hp).trans_lt hj')]

set_option maxHeartbeats 4000000 in
theorem reciprocal_nonzero_support_le (S : Finset K[X]) {η N : K[X]}
    (hη : η ≠ 0) (hN : N ≠ 0) :
    (S.filter fun E => E ∣ η*N).card ≤ reciprocalDivisorCount (η*N) := by
  let _ := reciprocal_divisors_finite (mul_ne_zero hη hN)
  let B := S.filter fun E => E ∣ η*N
  let code : B → {d : K[X] // d ∣ η*N} := fun r =>
    ⟨r.val, (mem_filter.mp r.property).2⟩
  have hi : Function.Injective code := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun r : {d : K[X] // d ∣ η*N} => r.val) hpq)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, B, reciprocalDivisorCount] using
    Nat.card_le_card_of_injective code hi

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem reciprocal_zero_fibre_le (A : Finset K[X]) {x y : K[X]}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ((A ×ˢ A).filter fun p => reciprocalNumerator x y p.1 p.2 = 0).card ≤
      reciprocalDivisorCount ((x*y)^2) := by
  let _ := reciprocal_divisors_finite (pow_ne_zero 2 (mul_ne_zero hx hy))
  let B := (A ×ˢ A).filter fun p => reciprocalNumerator x y p.1 p.2 = 0
  let code : B → {d : K[X] // d ∣ (x*y)^2} := fun p =>
    ⟨(x+y)*p.val.1 + x*y, (x+y)*p.val.2 + x*y,
      (reciprocal_factor_square (a := x+y) (b := x*y) (z := p.val.1) (w := p.val.2)
        (mem_filter.mp p.property).2).symm⟩
  have hi : Function.Injective code := by
    intro p q h
    have he := reciprocal_square_code_injective (z := p.val.1) (w := p.val.2)
      (z' := q.val.1) (w' := q.val.2) hx hy hxy
      (mem_filter.mp p.property).2 (mem_filter.mp q.property).2 (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext he.1 he.2)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, B, reciprocalDivisorCount] using
    Nat.card_le_card_of_injective code hi

omit [CharP K 2] [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem reciprocal_numerator_natDegree_le {x y z w : K[X]} {u : ℕ}
    (hx : x.natDegree ≤ u) (hy : y.natDegree ≤ u)
    (hz : z.natDegree ≤ u) (hw : w.natDegree ≤ u) :
    (reciprocalNumerator x y z w).natDegree ≤ 3*u := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · have h1 := (natDegree_add_le x y).trans (max_le hx hy)
    have h2 : (z*w).natDegree ≤ u+u := natDegree_mul_le.trans (add_le_add hz hw)
    exact natDegree_mul_le.trans ((add_le_add h1 h2).trans (by omega))
  · have h1 := (natDegree_add_le z w).trans (max_le hz hw)
    have h2 : (x*y).natDegree ≤ u+u := natDegree_mul_le.trans (add_le_add hx hy)
    exact natDegree_mul_le.trans ((add_le_add h1 h2).trans (by omega))

set_option maxHeartbeats 4000000 in
noncomputable def reciprocalIncidences (A S : Finset K[X]) (η : K[X]) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ A ×ˢ A,
    (S.filter fun E => E ∣ η * reciprocalNumerator x y p.1 p.2).card

set_option maxHeartbeats 4000000 in
theorem reciprocal_incidences_le (A S : Finset K[X]) {η : K[X]} {u D : ℕ}
    (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hD : ∀ f : K[X], f ≠ 0 → f.natDegree ≤ max (4*u) (η.natDegree + 3*u) →
      reciprocalDivisorCount f ≤ D) :
    reciprocalIncidences A S η ≤ S.card * A.card^2 * (1 + D) + A.card^4 * D := by
  let N (x y : K[X]) (p : K[X] × K[X]) := reciprocalNumerator x y p.1 p.2
  let Z (x y : K[X]) := ((A ×ˢ A).filter fun p => N x y p = 0).card
  have hZ (x : K[X]) (hx : x ∈ A) (y : K[X]) (hy : y ∈ A) :
      Z x y ≤ (if x=y then A.card else 0) + D := by
    by_cases he : x = y
    · subst y
      rw [ite_eq_left rfl]
      apply le_trans _ (Nat.le_add_right A.card D)
      unfold Z
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p hp q hq h
        have ep : p.1 = p.2 := (reciprocal_diagonal_iff (hA x hx).1).mp (mem_filter.mp hp).2
        have eq : q.1 = q.2 := (reciprocal_diagonal_iff (hA x hx).1).mp (mem_filter.mp hq).2
        exact Prod.ext h (ep.symm.trans (h.trans eq))
    · rw [ite_eq_right he, zero_add]
      apply (reciprocal_zero_fibre_le A (hA x hx).1 (hA y hy).1 he).trans
      apply hD _ (pow_ne_zero 2 (mul_ne_zero (hA x hx).1 (hA y hy).1))
      apply le_trans _ (le_max_left _ _)
      have hu : (x*y).natDegree ≤ u+u := natDegree_mul_le.trans
        (add_le_add (hA x hx).2 (hA y hy).2)
      exact natDegree_pow_le.trans (by omega)
  have hpoint (x : K[X]) (hx : x ∈ A) (y : K[X]) (hy : y ∈ A)
      (p : K[X] × K[X]) (hp : p ∈ A ×ˢ A) :
      (S.filter fun E => E ∣ η*N x y p).card ≤
        S.card * (if N x y p = 0 then 1 else 0) + D := by
    by_cases he : N x y p = 0
    · rw [ite_eq_left he, mul_one]
      exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right he, mul_zero, zero_add]
      apply (reciprocal_nonzero_support_le S hη he).trans
      apply hD _ (mul_ne_zero hη he)
      apply le_trans _ (le_max_right _ _)
      exact natDegree_mul_le.trans (Nat.add_le_add_left
        (reciprocal_numerator_natDegree_le (hA x hx).2 (hA y hy).2
          (hA p.1 (mem_product.mp hp).1).2 (hA p.2 (mem_product.mp hp).2).2) _)
  have hpair (x : K[X]) (hx : x ∈ A) (y : K[X]) (hy : y ∈ A) :
      (∑ p ∈ A ×ˢ A, (S.filter fun E => E ∣ η*N x y p).card) ≤
        S.card * ((if x=y then A.card else 0) + D) + A.card * A.card * D := by
    apply (sum_le_sum (hpoint x hx y hy)).trans
    rw [sum_add_distrib, ← Finset.mul_sum, ← card_filter, sum_const, card_product,
      smul_eq_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hZ x hx y hy)) _
  have hrow (x : K[X]) (hx : x ∈ A) :
      (∑ y ∈ A, ∑ p ∈ A ×ˢ A, (S.filter fun E => E ∣ η*N x y p).card) ≤
        S.card * (A.card + A.card * D) + A.card * (A.card * A.card * D) := by
    apply (sum_le_sum (hpair x hx)).trans
    rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, sum_ite_eq, ite_eq_left hx]
    simp only [sum_const, smul_eq_mul, le_refl]
  apply (sum_le_sum hrow).trans
  rw [sum_const, smul_eq_mul]
  exact le_of_eq (by ring)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem reciprocal_box_finite (u : ℕ) :
    Finite {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u} := by
  let code : {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u} → (Fin (u+1) → K) :=
    fun t j => t.val.coeff j
  apply Finite.of_injective code
  intro x y hxy
  apply Subtype.ext
  ext j
  by_cases hj : j < u+1
  · exact congrFun hxy ⟨j,hj⟩
  · have hj' : u < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt (x.property.2.trans_lt hj'),
      coeff_eq_zero_of_natDegree_lt (y.property.2.trans_lt hj')]

set_option maxHeartbeats 4000000 in
noncomputable def reciprocalDivisorMaximum (K : Type*) [Field K] [Fintype K] (u : ℕ) : ℕ :=
  let _ := reciprocal_box_finite (K := K) u
  let _ := Fintype.ofFinite {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u}
  Finset.univ.sup fun p : {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u} =>
    reciprocalDivisorCount p.val

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem reciprocal_count_le_maximum {u : ℕ} {p : K[X]} (hp : p ≠ 0)
    (hd : p.natDegree ≤ u) : reciprocalDivisorCount p ≤ reciprocalDivisorMaximum K u := by
  unfold reciprocalDivisorMaximum
  let _ := reciprocal_box_finite (K := K) u
  let _ := Fintype.ofFinite {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u}
  let t : {r : K[X] // r ≠ 0 ∧ r.natDegree ≤ u} := ⟨p,hp,hd⟩
  exact Finset.le_sup (f := fun v => reciprocalDivisorCount v.val) (mem_univ t)

set_option maxHeartbeats 4000000 in
noncomputable def reciprocalInverseEnergy (A : Finset K[X]) (E η : K[X])
    (ι : K[X] → K[X]) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, ((A ×ˢ A).filter fun p =>
    E ∣ x * ι x - 1 ∧ E ∣ y * ι y - 1 ∧ E ∣ p.1 * ι p.1 - 1 ∧ E ∣ p.2 * ι p.2 - 1 ∧
    E ∣ η * (ι x + ι y + ι p.1 + ι p.2)).card

omit [CharP K 2] [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem reciprocal_energy_le_incidences (A S : Finset K[X]) (η : K[X])
    (ι : K[X] → K[X] → K[X]) :
    (∑ E ∈ S, reciprocalInverseEnergy A E η (ι E)) ≤ reciprocalIncidences A S η := by
  unfold reciprocalInverseEnergy reciprocalIncidences
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro E _
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (reciprocal_clear_modulus h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).elim
  all_goals exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
theorem reciprocal_inverse_energy_sum_le (A S : Finset K[X]) (ι : K[X] → K[X] → K[X])
    {η : K[X]} {u : ℕ} (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, reciprocalInverseEnergy A E η (ι E)) ≤
      S.card * A.card^2 * (1+D) + A.card^4 * D := by
  exact (reciprocal_energy_le_incidences A S η ι).trans
    (reciprocal_incidences_le A S hη hA (fun _ hf hdeg => reciprocal_count_le_maximum hf hdeg))

set_option maxHeartbeats 4000000 in
theorem reciprocal_reduced_energy_sum_le (A S : Finset K[X]) (E₀ : K[X] → K[X])
    (ι : K[X] → K[X] → K[X]) {η : K[X]} {u : ℕ}
    (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hfac : ∀ E ∈ S, ∃ g η₀, E = g * E₀ E ∧ η = g * η₀) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, reciprocalInverseEnergy A (E₀ E) 1 (ι E)) ≤
      S.card * A.card^2 * (1+D) + A.card^4 * D := by
  refine le_trans ?_ (reciprocal_incidences_le A S hη hA
    (fun _ hf hdeg => reciprocal_count_le_maximum hf hdeg))
  unfold reciprocalInverseEnergy reciprocalIncidences
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro E hE
  obtain ⟨g, η₀, he, hf⟩ := hfac E hE
  split_ifs with h h'
  · exact le_rfl
  · have hd := reciprocal_clear_modulus h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    rw [one_mul] at hd
    exact (h' (reciprocal_restore_modulus he hf hd)).elim
  all_goals exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
theorem reciprocal_corner_budget {u v j n g : ℕ} (hn : 100 ≤ n)
    (hi : 499*n ≤ 1000*(u+v)) (hi' : 1000*(u+v) ≤ 501*n)
    (hj : 499*n ≤ 1000*j) (hj' : 1000*j ≤ 501*n)
    (hu : u+v ≤ 4*u) (hv : u+v ≤ 4*v)
    (hg : 400*g ≤ n+800) :
    25*j+3*n ≤ 25*(v+2*u) ∧ 3*n ≤ 25*v ∧ v+g < j ∧ u+g < j := by
  omega

omit [CharP K 2] [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem reciprocal_count_le_monic {p : K[X]} (hp : p ≠ 0) (M : Finset K[X])
    (hbinary : ∀ c : K, c = 0 ∨ c = 1)
    (hM : ∀ d : K[X], d.Monic → d ∣ p → d ∈ M) :
    reciprocalDivisorCount p ≤ M.card := by
  have hm (d : K[X]) (hd : d ∣ p) : d.Monic :=
    (hbinary d.leadingCoeff).resolve_left
      (leadingCoeff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hp hd))
  let code : {d : K[X] // d ∣ p} → M :=
    fun t => ⟨t.val, hM t.val (hm t.val t.property) t.property⟩
  have hi : Function.Injective code := by
    intro x y h
    exact Subtype.ext (congrArg (fun t : M => t.val) h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, reciprocalDivisorCount] using
    Nat.card_le_card_of_injective code hi

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem reciprocal_maximum_le_of_forall {u D : ℕ}
    (hd : ∀ p : K[X], p ≠ 0 → p.natDegree ≤ u → reciprocalDivisorCount p ≤ D) :
    reciprocalDivisorMaximum K u ≤ D := by
  unfold reciprocalDivisorMaximum
  exact Finset.sup_le (fun v _ => hd v.val v.property.1 v.property.2)

omit [CharP K 2] [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem reciprocal_short_inverse_injective {E x y a b : K[X]}
    (hx : x.natDegree < E.natDegree) (hy : y.natDegree < E.natDegree)
    (ha : E ∣ x * a - 1) (hb : E ∣ y * b - 1) (hab : E ∣ a - b) :
    x = y := by
  have hd : E ∣ x-y := by
    rw [show x-y = (x*a-1)*y - (y*b-1)*x - (a-b)*(x*y) by ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left ha y) (dvd_mul_of_dvd_left hb x))
      (dvd_mul_of_dvd_left hab _)
  by_contra h
  exact (not_lt_of_ge (natDegree_le_of_dvd hd (sub_ne_zero.mpr h)))
    ((natDegree_sub_le x y).trans_lt (max_lt hx hy))

end Polynomials
end SuperPolyChar2.Part63

end Part63ReciprocalAlgebra

-- Adapted for this bundle from SuperPolyChar2.Part63FourthHolder. See entry for licenses and changes.
section Part63FourthHolder
namespace SuperPolyChar2.Part63

open Finset

variable {ι κ : Type*}

set_option maxHeartbeats 4000000 in
theorem sum_fourth_le_card_cube_mul_sum_fourth (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have h (g : ι → ℝ) :
      (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  have h₂ : (∑ i ∈ s, f i ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 4 := by
    refine (h (fun i => f i ^ 2)).trans (le_of_eq ?_)
    apply congrArg (fun x : ℝ => (s.card : ℝ) * x)
    exact sum_congr rfl (fun i _ => show (f i ^ 2) ^ 2 = f i ^ 4 by ring)
  calc
    _ = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (h f) 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := mul_pow _ _ 2
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 4) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem norm_sum_mul_fourth_le {R : Type*} [SeminormedRing R]
    (s : Finset ι) (α S : ι → R) {A : ℝ} (hα : ∀ i ∈ s, ‖α i‖ ≤ A) :
    ‖∑ i ∈ s, α i * S i‖ ^ 4 ≤
      (s.card : ℝ) ^ 3 * A ^ 4 * ∑ i ∈ s, ‖S i‖ ^ 4 := by
  have h : ‖∑ i ∈ s, α i * S i‖ ≤ A * ∑ i ∈ s, ‖S i‖ := by
    rw [mul_sum]
    refine (norm_sum_le s _).trans (sum_le_sum fun i hi => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hα i hi) (norm_nonneg _))
  calc
    _ ≤ (A * ∑ i ∈ s, ‖S i‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h 4
    _ = A ^ 4 * (∑ i ∈ s, ‖S i‖) ^ 4 := mul_pow _ _ 4
    _ ≤ A ^ 4 * ((s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖S i‖ ^ 4) :=
      mul_le_mul_of_nonneg_left (sum_fourth_le_card_cube_mul_sum_fourth s (fun i => ‖S i‖))
        (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem norm_sum_mul_fourth_le_of_injOn {R : Type*} [SeminormedRing R]
    (s : Finset ι) (t : Finset κ) (α : ι → R) (S : κ → R) (φ : ι → κ)
    {A E : ℝ} (hα : ∀ i ∈ s, ‖α i‖ ≤ A) (hφ : Set.InjOn φ ↑s)
    (hmap : ∀ i ∈ s, φ i ∈ t) (hE : (∑ x ∈ t, ‖S x‖ ^ 4) ≤ E) :
    ‖∑ i ∈ s, α i * S (φ i)‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * A ^ 4 * E := by
  classical
  refine (norm_sum_mul_fourth_le s α (fun i => S (φ i)) hα).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hE
  apply sum_le_sum_of_injOn φ hφ (image_subset_iff.mpr hmap)
  · exact fun _ _ => le_rfl
  · exact fun x _ _ => by positivity

set_option maxHeartbeats 4000000 in
theorem complex_sum_mul_fourth_le (s : Finset ι) (α S : ι → ℂ)
    {A : ℝ} (hα : ∀ i ∈ s, ‖α i‖ ≤ A) :
    ‖∑ i ∈ s, α i * S i‖ ^ 4 ≤
      (s.card : ℝ) ^ 3 * A ^ 4 * ∑ i ∈ s, ‖S i‖ ^ 4 :=
  norm_sum_mul_fourth_le s α S hα

set_option maxHeartbeats 4000000 in
theorem abs_sum_mul_fourth_le (s : Finset ι) (α S : ι → ℝ)
    {A : ℝ} (hα : ∀ i ∈ s, |α i| ≤ A) :
    |∑ i ∈ s, α i * S i| ^ 4 ≤
      (s.card : ℝ) ^ 3 * A ^ 4 * ∑ i ∈ s, |S i| ^ 4 := by
  simpa only [Real.norm_eq_abs] using
    norm_sum_mul_fourth_le s α S (A := A) (by simpa only [Real.norm_eq_abs] using hα)

set_option maxHeartbeats 4000000 in
theorem abs_sum_mul_fourth_le_of_energy [Fintype κ]
    (s : Finset ι) (α : ι → ℝ) (S : κ → ℝ) (φ : ι → κ)
    {A energy : ℝ} (hα : ∀ i ∈ s, |α i| ≤ A) (hφ : Set.InjOn φ ↑s)
    (hE : (∑ x : κ, S x ^ 4) ≤ energy) :
    |∑ i ∈ s, α i * S (φ i)| ^ 4 ≤ (s.card : ℝ) ^ 3 * A ^ 4 * energy := by
  have hfour (r : ℝ) : ‖r‖ ^ 4 = r ^ 4 := by
    rw [Real.norm_eq_abs, (by decide : Even (4 : ℕ)).pow_abs]
  have hE' : (∑ x : κ, ‖S x‖ ^ 4) ≤ energy := by
    simpa only [hfour] using hE
  simpa only [Real.norm_eq_abs] using
    norm_sum_mul_fourth_le_of_injOn s univ α S φ (A := A)
      (by simpa only [Real.norm_eq_abs] using hα) hφ (fun _ _ => mem_univ _) hE'

section PolynomialBox

open Polynomial

set_option maxHeartbeats 4000000 in
theorem reciprocal_outer_fourth_le {K : Type*} [Field K] [Fintype K]
    (A V : Finset K[X]) (E η : K[X]) [Fintype (degreeLT K E.natDegree)]
    (inv : K[X] → K[X]) (α : K[X] → ℝ) (S : degreeLT K E.natDegree → ℝ)
    (φ : K[X] → degreeLT K E.natDegree) {C B : ℝ}
    (hα : ∀ v ∈ V, |α v| ≤ C) (hdeg : ∀ v ∈ V, v.natDegree < E.natDegree)
    (hinv : ∀ v ∈ V, E ∣ v * (φ v).val - 1)
    (hE : (∑ x : degreeLT K E.natDegree, S x ^ 4) ≤
      (Fintype.card K : ℝ)^E.natDegree * B^4 * (reciprocalInverseEnergy A E η inv : ℝ)) :
    |∑ v ∈ V, α v * S (φ v)| ^ 4 ≤ (V.card : ℝ)^3 * C^4 *
      ((Fintype.card K : ℝ)^E.natDegree * B^4 * (reciprocalInverseEnergy A E η inv : ℝ)) := by
  refine abs_sum_mul_fourth_le_of_energy V α S φ hα ?_ hE
  intro x hx y hy hxy
  exact reciprocal_short_inverse_injective (hdeg x hx) (hdeg y hy)
    (hinv x hx) (hinv y hy) (by rw [hxy, sub_self]; exact dvd_zero E)

set_option maxHeartbeats 4000000 in
theorem reciprocal_moduli_fourth_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (A T : Finset K[X]) (inv : K[X] → K[X] → K[X]) (Z : K[X] → ℝ)
    {η : K[X]} {u : ℕ} {R : ℝ} (hη : η ≠ 0) (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hZ : ∀ E ∈ T, |Z E| ^ 4 ≤ R * (reciprocalInverseEnergy A E η (inv E) : ℝ)) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ T, |Z E| ^ 4) ≤
      R * ((T.card * A.card^2 * (1+D) + A.card^4 * D : ℕ) : ℝ) := by
  dsimp only
  refine (sum_le_sum hZ).trans ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (reciprocal_inverse_energy_sum_le A T inv hη hA)) hR

end PolynomialBox

end SuperPolyChar2.Part63

end Part63FourthHolder

-- Adapted for this bundle from SuperPolyChar2.Part63FiniteOrthogonality. See entry for licenses and changes.
section Part63FiniteOrthogonality
namespace SuperPolyChar2.Part63
open Polynomial Finset
open scoped Classical

section Translation

set_option maxHeartbeats 4000000 in
theorem additive_translate_zero {G R : Type*} [AddGroup G] [Fintype G]
    [CommRing R] [IsDomain R] (χ : AddChar G R) (hχ : χ ≠ 0) :
    (∑ x : G, χ x) = 0 := by
  obtain ⟨y, hy⟩ := AddChar.ne_zero_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left hy ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft y) _ _
    (fun x => (χ.map_add_eq_mul y x).symm)

end Translation

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [CommRing R]

set_option maxHeartbeats 4000000 in
noncomputable def residueFTPhase (ψ : AddChar k R) (E a x : K[X]) : R :=
  ψ (Algebra.trace k K (((a*x) %ₘ E).coeff (E.natDegree-1)))

set_option maxHeartbeats 4000000 in
theorem residue_phase_add (ψ : AddChar k R) (E a b x : K[X]) :
    residueFTPhase ψ E (a+b) x = residueFTPhase ψ E a x * residueFTPhase ψ E b x := by
  unfold residueFTPhase
  rw [add_mul, add_modByMonic, coeff_add, map_add, ψ.map_add_eq_mul]

set_option maxHeartbeats 4000000 in
noncomputable def residueFTCharacter (ψ : AddChar k R) (E a : K[X]) :
    AddChar (degreeLT K E.natDegree) R where
  toFun x := residueFTPhase ψ E a x.val
  map_zero_eq_one' := by simp [residueFTPhase]
  map_add_eq_mul' x y := by
    change residueFTPhase ψ E a (x.val+y.val) =
      residueFTPhase ψ E a x.val * residueFTPhase ψ E a y.val
    unfold residueFTPhase
    rw [mul_add, add_modByMonic, coeff_add, map_add, ψ.map_add_eq_mul]

variable [FiniteDimensional k K] [Algebra.IsSeparable k K]

set_option maxHeartbeats 4000000 in
theorem residue_character_nontrivial (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E a : K[X]} (hE : E.Monic) (ha : ¬ E ∣ a) :
    residueFTCharacter ψ E a ≠ 0 := by
  have hn : a %ₘ E ≠ 0 := mt (modByMonic_eq_zero_iff_dvd hE).mp ha
  have hd : (a %ₘ E).natDegree < E.natDegree := by
    rw [natDegree_lt_iff_degree_lt hn, ← degree_eq_natDegree hE.ne_zero]
    exact degree_modByMonic_lt _ hE
  obtain ⟨x,hx,hpair⟩ := residue_trace_detects (k := k) hE hn hd
  have hbox : x ∈ degreeLT K E.natDegree :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hx))
  have heq : ((a %ₘ E)*x) %ₘ E = (a*x) %ₘ E := by
    apply modByMonic_eq_of_dvd_sub hE
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub a E) _
  rw [heq] at hpair
  refine AddChar.ne_zero_iff.mpr ⟨⟨x,hbox⟩, ?_⟩
  change residueFTPhase ψ E a x ≠ 1
  unfold residueFTPhase
  rwa [hpair]

variable [Fintype K] [IsDomain R]

noncomputable local instance residueFTBox (d : ℕ) : Fintype (degreeLT K d) :=
  Fintype.ofEquiv (Fin d → K) (degreeLTEquiv K d).toEquiv.symm

set_option maxHeartbeats 4000000 in
theorem residue_trace_orthogonality (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) (a : K[X]) :
    (∑ x : degreeLT K E.natDegree, residueFTPhase ψ E a x.val) =
      if E ∣ a then (Fintype.card K : R) ^ E.natDegree else 0 := by
  by_cases ha : E ∣ a
  · rw [ite_eq_left ha]
    have hc : Fintype.card (degreeLT K E.natDegree) = Fintype.card K ^ E.natDegree := by
      rw [Fintype.card_congr (degreeLTEquiv K E.natDegree).toEquiv]
      simp
    have hp (x : degreeLT K E.natDegree) : residueFTPhase ψ E a x.val = 1 := by
      have hz := (modByMonic_eq_zero_iff_dvd hE).mpr (dvd_mul_of_dvd_left ha x.val)
      simp [residueFTPhase, hz]
    simp [hp, hc]
  · rw [ite_eq_right ha]
    exact additive_translate_zero _ (residue_character_nontrivial ψ hψ hE ha)

set_option maxHeartbeats 4000000 in
theorem residue_trace_difference (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) (a b : K[X]) :
    (∑ x : degreeLT K E.natDegree, residueFTPhase ψ E (a-b) x.val) =
      if E ∣ a-b then (Fintype.card K : R) ^ E.natDegree else 0 :=
  residue_trace_orthogonality ψ hψ hE (a-b)

set_option maxHeartbeats 4000000 in
theorem residue_trace_fourth_moment {I : Type*} (A : Finset I) (W : I → R)
    (f : I → K[X]) (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) :
    (∑ x : degreeLT K E.natDegree,
      (∑ i ∈ A, W i * residueFTPhase ψ E (f i) x.val)^4) =
    ∑ i ∈ A, ∑ j ∈ A, ∑ r ∈ A, ∑ s ∈ A,
      (W i * W j * W r * W s) *
        (if E ∣ f i + f j + f r + f s then (Fintype.card K : R) ^ E.natDegree else 0) := by
  calc
    _ = ∑ x : degreeLT K E.natDegree, ∑ i ∈ A, ∑ j ∈ A, ∑ r ∈ A, ∑ s ∈ A,
      (W i * W j * W r * W s) * residueFTPhase ψ E (f i + f j + f r + f s) x.val := by
      apply sum_congr rfl
      intro x _
      rw [pow_succ, pow_succ, pow_two]
      simp only [sum_mul, mul_sum, residue_phase_add]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← Finset.mul_sum, residue_trace_orthogonality ψ hψ hE]

set_option maxHeartbeats 4000000 in
def binaryTraceChar (R : Type*) [CommRing R] : AddChar (ZMod 2) R where
  toFun t := if t = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero]

omit [IsDomain R] in
set_option maxHeartbeats 4000000 in
theorem binary_trace_nontrivial [CharZero R] : binaryTraceChar R 1 ≠ 1 := by
  change (if (1 : ZMod 2) = 0 then (1 : R) else -1) ≠ 1
  rw [ite_eq_right one_ne_zero, Ne, neg_eq_iff_add_eq_zero, one_add_one_eq_two]
  exact two_ne_zero

set_option maxHeartbeats 4000000 in
theorem binary_trace_orthogonality [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [Algebra.IsSeparable (ZMod 2) K] {E : K[X]} (hE : E.Monic) (a b : K[X]) :
    (∑ x : degreeLT K E.natDegree, residueFTPhase (binaryTraceChar ℤ) E (a-b) x.val) =
      if E ∣ a-b then (Fintype.card K : ℤ) ^ E.natDegree else 0 :=
  residue_trace_difference _ binary_trace_nontrivial hE a b

set_option maxHeartbeats 4000000 in
theorem reciprocal_fourth_moment_le (A : Finset K[X]) (W : K[X] → ℝ)
    (ι : K[X] → K[X]) (η : K[X]) (ψ : AddChar k ℝ) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) {B : ℝ} (hW : ∀ x ∈ A, |W x| ≤ B)
    (hunit : ∀ x ∈ A, W x ≠ 0 → E ∣ x * ι x - 1) :
    (∑ x : degreeLT K E.natDegree,
      (∑ i ∈ A, W i * residueFTPhase ψ E (η * ι i) x.val)^4) ≤
      (Fintype.card K : ℝ)^E.natDegree * B^4 * (reciprocalInverseEnergy A E η ι : ℝ) := by
  rw [residue_trace_fourth_moment A W (fun i => η * ι i) ψ hψ hE]
  unfold reciprocalInverseEnergy
  simp only [card_filter, Finset.sum_product, Nat.cast_sum, Finset.mul_sum, ← mul_add]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hW i hi)
  have hq : 0 ≤ (Fintype.card K : ℝ)^E.natDegree := pow_nonneg (Nat.cast_nonneg _) _
  by_cases hu : E ∣ i * ι i - 1 ∧ E ∣ j * ι j - 1 ∧ E ∣ r * ι r - 1 ∧
      E ∣ s * ι s - 1 ∧ E ∣ η * (ι i + ι j + ι r + ι s)
  · rw [ite_eq_left hu, ite_eq_left hu.2.2.2.2, Nat.cast_one, mul_one, mul_comm _ (B^4)]
    apply mul_le_mul_of_nonneg_right _ hq
    apply (le_abs_self _).trans
    simp only [abs_mul]
    rw [show B^4 = B*B*B*B by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hW i hi) (hW j hj) (abs_nonneg _) hB)
      (hW r hr) (abs_nonneg _) (mul_nonneg hB hB))
      (hW s hs) (abs_nonneg _) (mul_nonneg (mul_nonneg hB hB) hB)
  · rw [ite_eq_right hu, Nat.cast_zero, mul_zero]
    by_cases hh : E ∣ η * (ι i + ι j + ι r + ι s)
    · have hz : W i * W j * W r * W s = 0 := by
        by_contra h
        simp only [mul_eq_zero, not_or] at h
        exact hu ⟨hunit i hi h.1.1.1, hunit j hj h.1.1.2, hunit r hr h.1.2, hunit s hs h.2, hh⟩
      rw [hz, zero_mul]
    · rw [ite_eq_right hh, mul_zero]

set_option maxHeartbeats 4000000 in
theorem reciprocal_bilinear_fourth_le (A V : Finset K[X]) (E η : K[X])
    (ι : K[X] → K[X]) (W α : K[X] → ℝ) (φ : K[X] → degreeLT K E.natDegree)
    (ψ : AddChar k ℝ) (hψ : ψ 1 ≠ 1) (hE : E.Monic) {C B : ℝ}
    (hα : ∀ v ∈ V, |α v| ≤ C) (hdeg : ∀ v ∈ V, v.natDegree < E.natDegree)
    (hinv : ∀ v ∈ V, E ∣ v * (φ v).val - 1) (hW : ∀ x ∈ A, |W x| ≤ B)
    (hunit : ∀ x ∈ A, W x ≠ 0 → E ∣ x * ι x - 1) :
    |∑ v ∈ V, α v * ∑ i ∈ A, W i * residueFTPhase ψ E (η * ι i) (φ v).val| ^ 4 ≤
      (V.card : ℝ)^3 * C^4 * ((Fintype.card K : ℝ)^E.natDegree * B^4 *
        (reciprocalInverseEnergy A E η ι : ℝ)) :=
  reciprocal_outer_fourth_le A V E η ι α
    (fun x => ∑ i ∈ A, W i * residueFTPhase ψ E (η * ι i) x.val) φ hα hdeg hinv
    (reciprocal_fourth_moment_le A W ι η ψ hψ hE hW hunit)

set_option maxHeartbeats 4000000 in
theorem reciprocal_bilinear_sum_le [CharP K 2]
    (A S : Finset K[X]) (V : K[X] → Finset K[X])
    (ι : K[X] → K[X] → K[X]) (W α : K[X] → K[X] → ℝ)
    (φ : ∀ E : K[X], K[X] → degreeLT K E.natDegree)
    (ψ : AddChar k ℝ) (hψ : ψ 1 ≠ 1) {η : K[X]} {u j T : ℕ} {C B : ℝ}
    (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hE : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ j)
    (hV : ∀ E ∈ S, (V E).card ≤ T)
    (hα : ∀ E ∈ S, ∀ v ∈ V E, |α E v| ≤ C)
    (hdeg : ∀ E ∈ S, ∀ v ∈ V E, v.natDegree < E.natDegree)
    (hinv : ∀ E ∈ S, ∀ v ∈ V E, E ∣ v * (φ E v).val - 1)
    (hW : ∀ E ∈ S, ∀ x ∈ A, |W E x| ≤ B)
    (hunit : ∀ E ∈ S, ∀ x ∈ A, W E x ≠ 0 → E ∣ x * ι E x - 1) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, |∑ v ∈ V E, α E v *
      ∑ i ∈ A, W E i * residueFTPhase ψ E (η * ι E i) (φ E v).val| ^ 4) ≤
      (T : ℝ)^3 * C^4 * ((Fintype.card K : ℝ)^j * B^4 *
        ((S.card * A.card^2 * (1 + D) + A.card^4 * D : ℕ) : ℝ)) := by
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hbound := reciprocal_inverse_energy_sum_le A S ι hη hA
  apply le_trans (b := (T : ℝ)^3 * C^4 * ((Fintype.card K : ℝ)^j * B^4 *
    ((∑ E ∈ S, reciprocalInverseEnergy A E η (ι E) : ℕ) : ℝ)))
  · rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro E he
    have hr := reciprocal_bilinear_fourth_le A (V E) E η (ι E) (W E) (α E)
      (φ E) ψ hψ (hE E he).1 (hα E he) (hdeg E he) (hinv E he) (hW E he) (hunit E he)
    refine hr.trans ?_
    have hv : ((V E).card : ℝ) ≤ T := by exact_mod_cast hV E he
    have hd := (hE E he).2
    gcongr
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.cast_le.mpr hbound

end SuperPolyChar2.Part63

end Part63FiniteOrthogonality

-- Adapted for this bundle from SuperPolyChar2.Part63BucketMoment. See entry for licenses and changes.
section Part63BucketMoment
namespace SuperPolyChar2.Part63
open Finset

set_option maxHeartbeats 4000000 in
theorem second_moment_le_of_bucket_card {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (label : X → Y) (amplitude : Y → ℝ)
    (M : ℕ) (hmap : ∀ x ∈ s, label x ∈ t)
    (hsize : ∀ y ∈ t, (s.filter fun x => label x = y).card ≤ M) :
    (∑ x ∈ s, (amplitude (label x))^2) ≤ (M : ℝ) * ∑ y ∈ t, (amplitude y)^2 := by
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  apply sum_le_sum
  intro y hy
  have e : (∑ x ∈ s.filter (fun x => label x = y), (amplitude (label x))^2) =
      ∑ _x ∈ s.filter (fun x => label x = y), (amplitude y)^2 := by
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [e, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize y hy) (sq_nonneg _)

end SuperPolyChar2.Part63

end Part63BucketMoment

