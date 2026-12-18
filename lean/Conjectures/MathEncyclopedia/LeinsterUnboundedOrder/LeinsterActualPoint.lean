import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterActualWeight

namespace SelectionLeinster

open LeinsterSelector BigOperators Polynomial LeinsterLattice
open scoped Matrix Classical

variable {k b I T U g W : ℕ}

set_option maxHeartbeats 900000 in
private noncomputable abbrev pointInput (hb : 0<b) (γ : Fin 2) (j : Fin (k*b+1))
    (i : Fin (I+1)) (t : Fin T) (bits : Fin k → Bool) (ζ : Fin (t:ℕ) → ZMod 2) :
    Input k b I T U := encodedValidInput hb ⟨γ,j,i,t,bits,ζ⟩

set_option maxHeartbeats 900000 in
theorem blockCondition_encoded (hb : 0<b) (γ η : Fin 2) (j : Fin (k*b+1))
    (i : Fin (I+1)) (t : Fin T) (bits : Fin k → Bool) (ζ : Fin (t:ℕ) → ZMod 2)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) (a : Fin k) :
    BlockMatrixCondition η a (pointInput (U := U) hb γ j i t bits ζ) L ↔
      η=γ ∧ bits a=true ∧ BlockVanishes j L a := by
  let z := pointInput (U := U) hb γ j i t bits ζ
  let cut := (cutDigitEquiv k b hb).symm j
  have hγ : gamma z = (ZMod.finEquiv 2) γ := rfl
  have hl : lam z a = booleanValue (bits a) := rfl
  have hp : p z = basis cut.1.1 := rfl
  have hq : q z = basis cut.1.2 := rfl
  have hcut := (cutDigitEquiv k b hb).apply_symm_apply j
  have hval : cutDigitEquiv k b hb ⟨(cut.1.1,cut.1.2),cut.2⟩=j := hcut
  have hg : gammaForm η (1,z)*zForm (lamCoord a) (1,z)=1 ↔
      η=γ ∧ bits a=true := by
    rw [gammaForm_one,hγ,eta_ofFin]
    simp only [(ZMod.finEquiv 2).injective.eq_iff]
    change (if γ=η then (1:ZMod 2) else 0)*lam z a=1 ↔ _
    rw [hl]
    by_cases hη : η=γ
    · subst η
      cases h : bits a <;> simp [booleanValue,h]
    · simp [hη,Ne.symm hη]
  change LeinsterActual.CoordinateConditions _ _ _ _ _ z (fun f : SliceIndex L => f.1) ↔ _
  rw [LeinsterActual.CoordinateConditions,hg]
  have hcon := blockForms_condition_iff a cut.1.1 cut.1.2 z hp hq cut.2 hb L
  rw [hval] at hcon
  have hsub : (∀ u : Fin (2*b), blockFormsLeft a u (1,z)*blockFormsRight u (1,z)=1 →
        ∀ f : SliceIndex L, f.1 (blockSelectorCoordinate a u)=0) ↔
      (∀ u : Fin (2*b), blockFormsLeft a u (1,z)*blockFormsRight u (1,z)=1 →
        ∀ f ∈ L.1, f (blockSelectorCoordinate a u)=0) := by
    constructor
    · intro h u hu f hf
      exact h u hu ⟨f,hf⟩
    · intro h u hu f
      exact h u hu f.1 f.2
  rw [hsub,hcon,and_assoc]

set_option maxHeartbeats 900000 in
theorem tau_encoded_generic (hb : 0<b) (γ η : Fin 2) (j : Fin (k*b+1))
    (i : Fin (I+1)) (t : Fin T) (bits : Fin k → Bool) (ζ : Fin (t:ℕ) → ZMod 2)
    (e : Digits k b I T) :
    let cut := (cutDigitEquiv k b hb).symm j
    tau e ((ZMod.finEquiv 2) η) (pointInput (U := U) hb γ j i t bits ζ) =
      if η=γ then (k:ZMod 2)+(∑ a, booleanValue (bits a))+
        e ((ZMod.finEquiv 2) η) cut.1.1 cut.1.2 i t else 0 := by
  let cut := (cutDigitEquiv k b hb).symm j
  let z := pointInput (U := U) hb γ j i t bits ζ
  have hg : gamma z = (ZMod.finEquiv 2) γ := rfl
  have hl : lam z = fun a => booleanValue (bits a) := rfl
  have hp : p z = basis cut.1.1 := rfl
  have hq : q z = basis cut.1.2 := rfl
  have hv : v z = basis i := rfl
  have hw : w z = basis t := rfl
  have hz : LeinsterSelector.TailZero (zeta z) t :=
    ((tailZeroEquiv (Nat.le_of_lt t.isLt)).symm ζ).2
  have hu : ∀ u, unused z u=0 := fun _ => rfl
  change tau e ((ZMod.finEquiv 2) η) z = _
  rw [tau_selected e _ z cut.1.1 cut.1.2 i t hp hq hv hw]
  have he :
      ((cut.1.1:ℕ)*b+(cut.1.2:ℕ)≤k*b ∧
        LeinsterSelector.TailZero (zeta z) t ∧ (∀ u,unused z u=0) ∧
          gamma z=(ZMod.finEquiv 2) η) ↔ η=γ := by
    constructor
    · intro h
      exact ((ZMod.finEquiv 2).injective (hg.symm.trans h.2.2.2)).symm
    · intro h
      exact ⟨cut.2,hz,hu,hg.trans (congrArg (ZMod.finEquiv 2) h.symm)⟩
  simp only [he,hl]
  rfl

set_option maxHeartbeats 900000 in
theorem arrayDigits_selected (hb : 0<b) (R H : ℕ) (a : CoefficientArray (k*b))
    (γ : Fin 2) (j : Fin (k*b+1)) (i : Fin (I+1)) (t : Fin T) :
    let cut := (cutDigitEquiv k b hb).symm j
    arrayDigits R H a ((ZMod.finEquiv 2) γ) cut.1.1 cut.1.2 i t =
      booleanValue (binaryDigit (positionDigit R (signedOffset H (a γ j)) i) t) := by
  let cut := (cutDigitEquiv k b hb).symm j
  have he : ⟨k*b-((cut.1.1:ℕ)*b+(cut.1.2:ℕ)), by omega⟩=j :=
    (cutDigitEquiv k b hb).apply_symm_apply j
  change arrayDigits R H a _ cut.1.1 cut.1.2 i t = _
  unfold arrayDigits
  rw [dif_pos cut.2, (ZMod.finEquiv 2).symm_apply_apply,he]

set_option maxHeartbeats 900000 in
theorem fullWeight_encoded (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits : Digits k b I T)
    (d₀ d : ℕ) (hd : 1 ≤ d) (hb : 0<b) (γ : Fin 2) (j : Fin (k*b+1))
    (i : Fin (I+1)) (t : Fin T) (bits : Fin k → Bool) (ζ : Fin (t:ℕ) → ZMod 2)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    let z := pointInput (U := U) hb γ j i t bits ζ
    let R : ℕ := (1+2^b)^2
    let P := (termMultiplier (d+(γ:ℕ)):ℚ)
    let cut := (cutDigitEquiv k b hb).symm j
    fullWeight d₀ d e sel digits (affineLineSubspace z L) =
      ((R:ℚ)^(i:ℕ)) *
      (∏ a : Fin k, if bits a then 1+P*(if BlockVanishes j L a then 1 else 0) else 1) *
      (1+P*(binaryValue ((k:ZMod 2)+(∑ a, booleanValue (bits a))+
        digits ((ZMod.finEquiv 2) γ) cut.1.1 cut.1.2 i t) : ℚ)) := by
  let z := pointInput (U := U) hb γ j i t bits ζ
  let A := affineLineSubspace z L
  let R : ℕ := (1+2^b)^2
  let P := (termMultiplier (d+(γ:ℕ)):ℚ)
  let cut := (cutDigitEquiv k b hb).symm j
  have hv : v z=basis i := rfl
  change fullWeight d₀ d e sel digits A = (R:ℚ)^(i:ℕ)*_*(1+P*_)
  rw [fullWeight_product,gammaMatrix_weight,one_mul,scalarMatrix_weight e i z hv L]
  have hblock (η : Fin 2) (a : Fin k) : weightAt (d+(η:ℕ)) (blockMatrix e η a) A =
      if η=γ ∧ bits a=true then
        1+(termMultiplier (d+(η:ℕ)) : ℚ)*(if BlockVanishes j L a then 1 else 0) else 1 := by
    obtain ⟨hr,hl⟩ := blockMatrix_ranks e η a z L
    unfold weightAt
    rw [hr,hl,weight_for_common_bit (d+(η:ℕ)) _ (by omega) rfl]
    have ht := blockCondition_encoded (U := U) hb γ η j i t bits ζ L a
    by_cases he : η=γ ∧ bits a=true
    · have ht' : BlockMatrixCondition η a z L ↔ BlockVanishes j L a := by
        change _ ↔ _
        exact ht.trans (and_assoc.symm.trans (and_iff_right he))
      rw [ite_eq_left he]
      by_cases hQ : BlockVanishes j L a
      · simp [hQ,ht'.mpr hQ]
      · have hn : ¬BlockMatrixCondition η a z L := fun hc => hQ (ht'.mp hc)
        simp [hQ,hn]
    · have hn : ¬ BlockMatrixCondition η a z L := fun h => he ⟨(ht.1 h).1,(ht.1 h).2.1⟩
      simp [he,hn]
  have hs (η : Fin 2) : weightAt (d+(η:ℕ)) (sel.matrix digits η) A =
      if η=γ then 1+P*(binaryValue ((k:ZMod 2)+(∑ a, booleanValue (bits a))+
        digits ((ZMod.finEquiv 2) γ) cut.1.1 cut.1.2 i t) : ℚ) else 1 := by
    rw [weight_selector _ (by omega),tau_encoded_generic (U := U) hb γ η j i t bits ζ digits]
    by_cases hh : η=γ
    · subst η
      simp [P,cut]
    · simp [hh,binaryValue]
  rw [mul_assoc]
  congr 1
  rw [Finset.prod_eq_single γ]
  · simp [hblock,hs,P,cut]
  · intro η _ hne
    simp [hblock,hs,hne]
  · simp

set_option maxHeartbeats 900000 in
theorem fullWeight_difference_encoded (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (H d₀ d : ℕ) (hd : 1 ≤ d) (hb : 0<b)
    (a : CoefficientArray (k*b)) (x : ValidInputParameters k b I T)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    let R : ℕ := (1+2^b)^2
    let z := encodedValidInput (U := U) hb x
    let A := affineLineSubspace z L
    C (fullWeight d₀ d e sel (arrayDigits R H a) A - fullWeight d₀ d e sel (referenceDigits R H) A) *
      X^(Module.finrank (ZMod 2) L.1.direction+1) = digitAffinePoint R H d a x L := by
  rcases x with ⟨γ,j,i,t,bits,ζ⟩
  let R : ℕ := (1+2^b)^2
  let z := pointInput (U := U) hb γ j i t bits ζ
  let A := affineLineSubspace z L
  change C (fullWeight d₀ d e sel (arrayDigits R H a) A - fullWeight d₀ d e sel (referenceDigits R H) A) *
    X^(Module.finrank (ZMod 2) L.1.direction+1) =
      digitAffinePoint R H d a ⟨γ,j,i,t,bits,ζ⟩ L
  rw [fullWeight_encoded e sel _ d₀ d hd hb γ j i t bits ζ L,
    fullWeight_encoded e sel _ d₀ d hd hb γ j i t bits ζ L]
  simp only [arrayDigits_selected hb R H a γ j i t,referenceDigits,
    digitAffinePoint,rawAffinePoint,Int.cast_mul,Int.cast_sub,Int.cast_pow,
    Int.cast_natCast,Int.cast_prod]
  congr 2
  have h (s : Fin k) :
      ((↑(if bits s then
        (1:ℤ)+(termMultiplier (d+(γ:ℕ)):ℤ)*(if BlockVanishes j L s then 1 else 0) else 1)) : ℚ) =
      if bits s then 1+(termMultiplier (d+(γ:ℕ)) : ℚ)*
        (if BlockVanishes j L s then 1 else 0) else 1 := by
    by_cases hb : bits s = true <;> by_cases hp : BlockVanishes j L s <;> simp [hb,hp]
  simp_rw [h]
  ring

end SelectionLeinster
