import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterWeightAggregation

namespace SelectionLeinster

open BigOperators Polynomial

open scoped Classical in
theorem sum_raw_affine_switches_rat {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p K : ℤ) (e f : Bool) (q : ι → A → Prop) (n : A → ℕ) :
    (∑ a : A, ∑ bits : ι → Bool,
      C (((K*p) * (binaryValue ((Fintype.card ι : ZMod 2) +
        ∑ i, booleanValue (bits i) + booleanValue e) -
       binaryValue ((Fintype.card ι : ZMod 2) +
        ∑ i, booleanValue (bits i) + booleanValue f)) *
        ∏ i, if bits i then 1+p*(if q i a then 1 else 0) else 1 : ℤ) : ℚ) * X^(n a)) =
      C ((K*(((if e then 1 else 0) - (if f then 1 else 0))*p^(Fintype.card ι+1)) : ℤ) : ℚ) *
        ∑ a : A, if ∀ i, q i a then X^(n a) else 0 := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (sum_raw_affine_switches p K e f q n)
  have hm (q : Prop) [Decidable q] (P Q : Polynomial ℤ) :
      Polynomial.map (Int.castRingHom ℚ) (if q then P else Q)=
        if q then Polynomial.map (Int.castRingHom ℚ) P else Polynomial.map (Int.castRingHom ℚ) Q := by
    split_ifs <;> rfl
  simpa only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,hm,Polynomial.map_zero,Int.coe_castRingHom] using h

open scoped Classical in
theorem scalar_change_polynomial_rat {R H I T k : ℕ} {a : ℤ} (p : ℤ)
    (F : Polynomial ℚ) (ha : |a| ≤ H)
    (hR : 0 < R) (hB : R ≤ 2^T) (hH : 2*H < R^(I+1)) :
    (∑ i ∈ Finset.range (I+1), ∑ t ∈ Finset.range T,
      C (((R:ℤ)^i * (2:ℤ)^t * digitChange R H a i t * p^(k+1) : ℤ) : ℚ) * F) =
      C ((a*p^(k+1) : ℤ) : ℚ) * F := by
  have hs : (∑ i ∈ Finset.range (I+1), ∑ t ∈ Finset.range T,
      (R:ℤ)^i * (2:ℤ)^t * digitChange R H a i t * p^(k+1))=a*p^(k+1) := by
    simp_rw [mul_assoc,← Finset.mul_sum,← mul_assoc,← Finset.sum_mul,← mul_assoc]
    rw [← Finset.sum_mul,sum_digitChange ha hR hB hH]
  simp_rw [← Finset.sum_mul,← map_sum]
  congr 2
  exact_mod_cast hs

end SelectionLeinster
