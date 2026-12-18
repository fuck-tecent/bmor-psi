import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterRationalAggregation
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterValidInputs
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSuffix

namespace SelectionLeinster

open BigOperators Polynomial LeinsterLattice LeinsterSelector

open scoped Classical in
noncomputable def rawAffinePoint {k b : ℕ} (K p : ℤ) (e f : Bool)
    (j : Fin (k*b+1)) (L : NonemptyAffineSubspaces (V := Blocks k b))
    (bits : Fin k → Bool) : Polynomial ℚ :=
  C (((K*p) * (binaryValue ((k : ZMod 2) + ∑ a, booleanValue (bits a) + booleanValue e) -
    binaryValue ((k : ZMod 2) + ∑ a, booleanValue (bits a) + booleanValue f)) *
    ∏ a, if bits a then 1+p*(if BlockVanishes j L a then 1 else 0) else 1 : ℤ) : ℚ) *
      X^(Module.finrank (ZMod 2) L.1.direction+1)

open scoped Classical in
theorem sum_tail_rawAffinePoint {k b : ℕ} (K p : ℤ) (e f : Bool)
    (j : Fin (k*b+1)) (L : NonemptyAffineSubspaces (V := Blocks k b))
    (bits : Fin k → Bool) (t : ℕ) :
    (∑ _ζ : Fin t → ZMod 2, rawAffinePoint K p e f j L bits)=
      rawAffinePoint (K*2^t) p e f j L bits := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,nsmul_eq_mul,rawAffinePoint]
  push_cast
  simp only [C_mul,C_pow,C_ofNat]
  ring

open scoped Classical in
theorem sum_affine_point_slice {k b : ℕ} (K p : ℤ) (e f : Bool)
    (j : Fin (k*b+1)) (t : ℕ) :
    (∑ bits : Fin k → Bool, ∑ ζ : Fin t → ZMod 2,
      ∑ L : NonemptyAffineSubspaces (V := Blocks k b), rawAffinePoint K p e f j L bits)=
      C ((K*2^t*((if e then 1 else 0)-(if f then 1 else 0))*p^(k+1) : ℤ) : ℚ) *
        affinePolynomial j := by
  have ht (bits : Fin k → Bool) :
      (∑ ζ : Fin t → ZMod 2, ∑ L : NonemptyAffineSubspaces (V := Blocks k b),
        rawAffinePoint K p e f j L bits)=
      ∑ L : NonemptyAffineSubspaces (V := Blocks k b), rawAffinePoint (K*2^t) p e f j L bits := by
    rw [Finset.sum_comm]
    simp_rw [sum_tail_rawAffinePoint]
  simp_rw [ht]
  rw [Finset.sum_comm]
  have hs := sum_raw_affine_switches_rat (ι := Fin k) p (K*2^t) e f
    (fun a (L : NonemptyAffineSubspaces (V := Blocks k b)) => BlockVanishes j L a)
    (fun L => Module.finrank (ZMod 2) L.1.direction+1)
  simp only [Fintype.card_fin] at hs
  change _=C ((K*2^t*((if e then 1 else 0)-(if f then 1 else 0))*p^(k+1) : ℤ) : ℚ)*_
  rw [show (∑ L : NonemptyAffineSubspaces (V := Blocks k b), ∑ bits : Fin k → Bool,
      rawAffinePoint (K*2^t) p e f j L bits)=_ from hs]
  have hf : (∑ L : NonemptyAffineSubspaces (V := Blocks k b),
      if ∀ a, BlockVanishes j L a then (X^(Module.finrank (ZMod 2) L.1.direction+1) : Polynomial ℚ) else 0)=
        affinePolynomial j := affine_suffix_polynomial (k := k) (b := b) j
  calc
    _ = C (((K*2^t)*(((if e then 1 else 0)-(if f then 1 else 0))*p^(k+1)) : ℤ) : ℚ)*affinePolynomial j := by
      congr 1
      convert hf using 1
      apply Finset.sum_congr rfl
      intro L _
      split_ifs <;> rfl
    _ = _ := by
      congr 2
      congr 1
      ring

open scoped Classical in
noncomputable def digitAffinePoint {k b I T : ℕ} (R H d : ℕ)
    (a : CoefficientArray (k*b)) (x : ValidInputParameters k b I T)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) : Polynomial ℚ :=
  rawAffinePoint ((R:ℤ)^(x.2.2.1:ℕ)) (termMultiplier (d+(x.1:ℕ)))
    (binaryDigit (positionDigit R (signedOffset H (a x.1 x.2.1)) (x.2.2.1:ℕ)) (x.2.2.2.1:ℕ))
    (binaryDigit (positionDigit R H (x.2.2.1:ℕ)) (x.2.2.2.1:ℕ)) x.2.1 L x.2.2.2.2.1

open scoped Classical in
theorem sum_digitAffinePoint {k b I T : ℕ} (R H d : ℕ)
    (a : CoefficientArray (k*b)) (ha : ∀ η j, |a η j| ≤ H)
    (hR : 0<R) (hB : R ≤ 2^T) (hH : 2*H < R^(I+1)) :
    (∑ x : ValidInputParameters k b I T,
      ∑ L : NonemptyAffineSubspaces (V := Blocks k b), digitAffinePoint R H d a x L)=
      deltaPolynomial d k (k*b) a := by
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,digitAffinePoint]
  simp_rw [sum_affine_point_slice]
  unfold deltaPolynomial
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ i : Fin (I+1), ∑ t : Fin T,
      C (((R:ℤ)^(i:ℕ) * 2^(t:ℕ) * digitChange R H (a η j) (i:ℕ) (t:ℕ) *
        (termMultiplier (d+(η:ℕ)):ℤ)^(k+1) : ℤ) : ℚ)*affinePolynomial j)=
      C (((a η j)*(termMultiplier (d+(η:ℕ)):ℤ)^(k+1) : ℤ) : ℚ)*affinePolynomial j := by
    have ht (i : ℕ) := Fin.sum_univ_eq_sum_range (fun t : ℕ =>
      C (((R:ℤ)^i*2^t*digitChange R H (a η j) i t*
        (termMultiplier (d+(η:ℕ)):ℤ)^(k+1) : ℤ) : ℚ)*affinePolynomial j) T
    simp_rw [ht]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ t ∈ Finset.range T,
      C (((R:ℤ)^i*2^t*digitChange R H (a η j) i t*
        (termMultiplier (d+(η:ℕ)):ℤ)^(k+1) : ℤ) : ℚ)*affinePolynomial j) (I+1)]
    exact scalar_change_polynomial_rat _ _ (ha η j) hR hB hH
  change (∑ i : Fin (I+1), ∑ t : Fin T,
      C (((R:ℤ)^(i:ℕ)*2^(t:ℕ)*digitChange R H (a η j) (i:ℕ) (t:ℕ)*
        (termMultiplier (d+(η:ℕ)):ℤ)^(k+1) : ℤ) : ℚ)*affinePolynomial j)=_
  rw [he]
  simp only [scaleWeight,Int.cast_mul,Int.cast_pow,Int.cast_natCast,C_mul]
  ring

open scoped Classical in
theorem sum_valid_input_point_changes {k b I T U : ℕ} (hb : 0<b) (R H d : ℕ)
    (a : CoefficientArray (k*b)) (ha : ∀ η j, |a η j| ≤ H)
    (hR : 0<R) (hB : R ≤ 2^T) (hH : 2*H < R^(I+1))
    (w : Input k b I T U → NonemptyAffineSubspaces (V := Blocks k b) → Polynomial ℚ)
    (hpoint : ∀ x L, w (encodedValidInput hb x) L=digitAffinePoint R H d a x L)
    (hout : ∀ z, ¬Valid z → ∀ L, w z L=0) :
    (∑ z : Input k b I T U, ∑ L : NonemptyAffineSubspaces (V := Blocks k b), w z L)=
      deltaPolynomial d k (k*b) a := by
  let f := fun z : Input k b I T U => ∑ L : NonemptyAffineSubspaces (V := Blocks k b), w z L
  have hbad : (∑ z : {z : Input k b I T U // ¬Valid z}, f z.1)=0 := by
    apply Finset.sum_eq_zero
    intro z _
    dsimp only [f]
    simp_rw [hout z.1 z.2]
    simp
  have hv := Fintype.sum_subtype_add_sum_subtype (Valid (k := k) (b := b) (I := I) (T := T) (U := U)) f
  rw [hbad,add_zero] at hv
  have he := Fintype.sum_equiv (validInputEquiv (U := U) hb)
    (fun x : ValidInputParameters k b I T =>
      ∑ L : NonemptyAffineSubspaces (V := Blocks k b), digitAffinePoint R H d a x L)
    (fun z : {z : Input k b I T U // Valid z} => f z.1) (by
      intro x
      dsimp only [f,validInputEquiv,Equiv.ofBijective,Equiv.coe_fn_mk]
      simp_rw [hpoint x])
  change (∑ z : Input k b I T U, f z)=_
  rw [← hv,← he]
  exact sum_digitAffinePoint R H d a ha hR hB hH

end SelectionLeinster
