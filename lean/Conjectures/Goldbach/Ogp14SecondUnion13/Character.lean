import Conjectures.Goldbach.Ogp14SecondUnion13.Part2Rank
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T42

-- Adapted from Ogp14FirstUnion13.Part3Saturation at 25b08373e.

noncomputable section
namespace SecondUnion.Saturation
open WeierstrassCurve Affine

-- The rows give discrete logarithms after multiplication by the indicated
-- cofactor.  The chosen base is the image of the point of certified order.
abbrev Rows (l : ℕ) := Matrix (Fin 6) (Fin 6) (ZMod l)

def rows3 : Rows 3 :=
  !![0,0,1,1,2,0; 0,1,1,1,2,2; 2,1,1,2,2,1; 0,1,1,2,0,1; 0,0,2,0,1,1; 1,0,1,0,1,2]

def rows5 : Rows 5 :=
  !![4,1,1,2,4,1; 0,1,0,4,3,1; 2,3,0,1,3,0; 1,1,2,0,3,3; 1,1,3,3,2,1; 3,1,0,1,1,4]

def realize (P : Fin 6 → E.Point) {l : ℕ} (M : Rows l) : Prop :=
  ∀ i, ∃ f : E.Point →+ ZMod l, ∀ j, f (P j) = M i j

namespace Character

-- Use the good reduction homomorphism of the Tau Ceti contributors, as
-- in Ogp14Artin.Part6Division, here over the field of p-adic numbers.
open IsLocalRing
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

abbrev O (p : ℕ) [Fact p.Prime] := (NormedField.valuation (K := ℚ_[p])).valuationSubring
abbrev k (p : ℕ) [Fact p.Prime] := ResidueField (O p)

lemma base_twice {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (W.baseChange A).map f = W.baseChange B := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (Subsingleton.elim _ _)

structure Reduction (p : ℕ) [Fact p.Prime] (C : WeierstrassCurve (k p)) where
  f : (W.baseChange ℚ_[p]).toAffine.Point →+ C.toAffine.Point
  onInt : ∀ x y : ℤ, ∀ h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y,
    ∃ h' : C.toAffine.Nonsingular x y, f (.some _ _ h) = .some _ _ h'

set_option maxHeartbeats 1000000 in
lemma reducePadic (hd : (W.Δ : ZMod p) ≠ 0) : Nonempty (Reduction p (W.baseChange (k p))) := by
  let v := NormedField.valuation (K := ℚ_[p])
  have : WeierstrassCurve.IsIntegral (O p) (W.baseChange ℚ_[p]) :=
    ⟨⟨W.baseChange (O p), (base_twice _).symm⟩⟩
  have hi : integralModel (O p) (W.baseChange ℚ_[p]) = W.baseChange (O p) := by
    apply WeierstrassCurve.map_injective (f := algebraMap (O p) ℚ_[p]) Subtype.val_injective
    exact (baseChange_integralModel_eq _ _).trans (base_twice _).symm
  have : (integralModel (O p) (W.baseChange ℚ_[p])).IsElliptic := by
    rw [hi]
    constructor
    rw [WeierstrassCurve.baseChange, map_Δ, algebraMap_int_eq, ← residue_ne_zero_iff_isUnit]
    change residue (O p) (W.Δ : O p) ≠ 0
    rw [map_intCast]
    let e : k p ≃+* ZMod p := PadicInt.residueField
    intro he
    exact hd (by simpa using congrArg e he)
  have eq : (integralModel (O p) (W.baseChange ℚ_[p])).map (residue (O p)) =
      W.baseChange (k p) := by rw [hi, base_twice]; rfl
  rw [← eq]
  have : (integralModel v.valuationSubring (W.baseChange ℚ_[p]).toAffine).IsElliptic := this
  refine ⟨Affine.Point.reductionHom v, ?_⟩
  intro x y h
  have hx : v x ≤ 1 := (v.mem_valuationSubring_iff _).mp (x : O p).2
  have h' := (Affine.some_mem_nonsingularReduction_iff v h hx).mp
    (by rw [Affine.nonsingularReduction_eq_top]; exact AddSubgroup.mem_top _)
  have he := Affine.Point.reductionHom_some_of_valuation_le_one v h hx h'
  change ((integralModel (O p) (W.baseChange ℚ_[p])).map (residue (O p))).toAffine.Nonsingular
    (residue (O p) (x : O p)) (residue (O p) (y : O p)) at h'
  rw [map_intCast, map_intCast] at h'
  refine ⟨h', he.trans ?_⟩
  apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
  exact ⟨map_intCast (residue (O p)) x, map_intCast (residue (O p)) y⟩

def extend {A B : Type} [Field A] [Field B] [DecidableEq A] [DecidableEq B]
    (f : A →+* B) :
    (W.baseChange A).toAffine.Point →+ (W.baseChange B).toAffine.Point :=
  Affine.Point.map (W' := W) f.toIntAlgHom

lemma extend_ns {A B : Type} [Field A] [Field B]
    (f : A →+* B) (x y : A) :
    (W.baseChange B).toAffine.Nonsingular (f x) (f y) ↔
      (W.baseChange A).toAffine.Nonsingular x y :=
  W.toAffine.baseChange_nonsingular f.toIntAlgHom.injective x y

set_option maxHeartbeats 1000000 in
lemma reduce (hd : (W.Δ : ZMod p) ≠ 0) :
    ∃ f : E.Point →+ Pt p, ∀ x y : ℤ, ∀ h : E.Nonsingular x y,
      ∃ h' : (red p).Nonsingular x y, f (.some _ _ h) = .some _ _ h' := by
  obtain ⟨R⟩ := reducePadic hd
  let i := algebraMap ℚ ℚ_[p]
  let e : k p →+* ZMod p := PadicInt.residueField.toRingHom
  let a := extend i
  let b := extend e
  refine ⟨b.comp (R.f.comp a), fun x y h => ?_⟩
  have h1 : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y := by
    simpa using (extend_ns i x y).mpr h
  have e1 : a (.some _ _ h) = .some _ _ h1 := by
    apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
    exact ⟨map_intCast i x, map_intCast i y⟩
  obtain ⟨h2,e2⟩ := R.onInt x y h1
  have h3 : (red p).Nonsingular x y := by
    have hs := (extend_ns e x y).mpr h2
    rw [map_intCast,map_intCast] at hs
    exact hs
  refine ⟨h3, ?_⟩
  change b (R.f (a (.some _ _ h))) = _
  rw [e1, e2]
  apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
  exact ⟨map_intCast e x, map_intCast e y⟩

-- The same two-ordinate injection as Ogp14Artin.Part2Height, keeping
-- the sharper constant before rounding.
lemma points_card (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Pt p) ≤ 2*p+1 := by
  let T (x : ZMod p) := {y : ZMod p | (red p).Nonsingular x y}
  let y0 (x : ZMod p) : ZMod p := if h : (T x).Nonempty then h.choose else 0
  let f : Pt p → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x,decide (y = y0 x))
  have aux {x y : ZMod p} (h : (red p).Nonsingular x y) (e : y ≠ y0 x) :
      y = (red p).negY x (y0 x) := by
    have hn : (T x).Nonempty := ⟨y,h⟩
    have hh : (red p).Nonsingular x (y0 x) := by
      unfold y0
      rw [dite_eq_left hn]
      exact hn.choose_spec
    exact (Y_eq_of_X_eq h.1 hh.1 rfl).resolve_left e
  have inj : Function.Injective f := by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,k⟩) he <;> simp [f] at he ⊢
    obtain ⟨rfl,he⟩ := he
    refine ⟨rfl,?_⟩
    by_cases e : y = y0 x
    · exact e.trans (he.mp e).symm
    · exact (aux h e).trans (aux k (mt he.mpr e)).symm
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := Option _),Fintype.card_option,Fintype.card_prod,
    ZMod.card,Fintype.card_bool] at h
  have := hp.out.pos
  omega

lemma dualOne (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (v : V) (hv : v ≠ 0) : ∃ f : V →+ K, f v = 1 := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hv
  exact ⟨φ.toAddMonoidHom,hφ⟩

lemma separate {V : Type} [AddCommGroup V] (l : ℕ) [Fact l.Prime]
    (h : ∀ x : V, l • x = 0) (v : V) (hv : v ≠ 0) :
    ∃ f : V →+ ZMod l, f v = 1 := by
  let : Module (ZMod l) V := AddCommGroup.zmodModule h
  exact dualOne (ZMod l) v hv

-- Splitting the image of multiplication by the prime-to-l part of
-- the group order only requires an upper bound on the group order.
lemma extract {G : Type} [AddCommGroup G] [Finite G] {l m : ℕ} [Fact l.Prime]
    (g b : G) (ho : addOrderOf g = m*l) (hc : Nat.card G < m*l*l)
    (hb : m • b ≠ 0) (ht : (m*l) • b = 0)
    (Q : Fin 6 → G) (r : Fin 6 → ZMod l)
    (hr : ∀ i, m • Q i = (r i).val • m • b) :
    ∃ f : G →+ ZMod l, ∀ i, f (Q i) = r i := by
  obtain ⟨d, hd⟩ := (show m*l ∣ Nat.card G by rw [← ho]; exact addOrderOf_dvd_natCard g)
  have hpos : 0 < Nat.card G := Nat.card_pos
  rw [hd] at hc hpos
  have hdl : d < l := lt_of_mul_lt_mul_left hc (Nat.zero_le _)
  have hdp : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hpos)
  let a := nsmulAddMonoidHom (α := G) (d*m)
  have kill (x : a.range) : l • x = 0 := by
    obtain ⟨x,y,e⟩ := x
    apply Subtype.ext
    change l • x = 0
    rw [← e]
    change l • (d*m) • y = 0
    rw [← mul_smul, show l*(d*m) = Nat.card G by rw [hd]; ring]
    exact card_nsmul_eq_zero'
  have ne : a.rangeRestrict b ≠ 0 := by
    intro e
    have he : (d*m) • b = 0 := congrArg Subtype.val e
    rw [mul_smul] at he
    have horder : addOrderOf (m • b) = l :=
      addOrderOf_eq_prime (by rw [← mul_smul, mul_comm, ht]) hb
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero he
    rw [horder] at hdiv
    exact hdl.not_ge (Nat.le_of_dvd hdp hdiv)
  obtain ⟨φ,hφ⟩ := separate l kill _ ne
  refine ⟨φ.comp a.rangeRestrict, fun i => ?_⟩
  have he : a.rangeRestrict (Q i) = (r i).val • a.rangeRestrict b := by
    apply Subtype.ext
    change (d*m) • Q i = (r i).val • (d*m) • b
    rw [mul_smul, hr, mul_smul, smul_comm]
  rw [AddMonoidHom.comp_apply,he,map_nsmul,hφ,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

def ys : Fin 6 → ℤ := ![135,171,209,293,228,219]

def point (p : ℕ) [Fact p.Prime] (j : Fin 6) : Pt p :=
  let x : ZMod p := Descent.xs j
  let y : ZMod p := ys j
  let : Decidable ((red p).Equation x y) :=
    decidable_of_iff _ (Affine.equation_iff (W := red p) x y).symm
  let : Decidable ((red p).Nonsingular x y) :=
    decidable_of_iff _ (Affine.nonsingular_iff' (W := red p) x y).symm
  if h : (red p).Nonsingular x y then .some _ _ h else 0

lemma images (P : Fin 6 → E.Point) (hP : coords P) (hd : (W.Δ : ZMod p) ≠ 0) :
    ∃ f : E.Point →+ Pt p, ∀ j, f (P j) = point p j := by
  obtain ⟨f,hf⟩ := reduce hd
  refine ⟨f, fun j => ?_⟩
  obtain ⟨h,e⟩ := hP j
  have hx : (xy j).1 = (Descent.xs j : ℚ) := by fin_cases j <;> norm_num [xy,Descent.xs]
  have hy : (xy j).2 = (ys j : ℚ) := by fin_cases j <;> norm_num [xy,ys]
  rw [hx,hy] at h
  have ep : P j = .some _ _ h := by rw [e,Point.some.injEq]; exact ⟨hx,hy⟩
  obtain ⟨h',he⟩ := hf _ _ h
  rw [ep,he]
  unfold point
  exact (dite_eq_left h').symm

lemma row (P : Fin 6 → E.Point) (hP : coords P) {l : ℕ} [Fact l.Prime]
    (r : Fin 6 → ZMod l) (p : ℕ) [Fact p.Prime] (m : ℕ) (g b : Fin 6)
    (hd : (W.Δ : ZMod p) ≠ 0)
    (hb : 2*p+1 < m*l*l)
    (hg : (m*l) • point p g = 0)
    (hq : ∀ q ∈ (m*l).primeFactors, (m*l / q) • point p g ≠ 0)
    (hn : m • point p b ≠ 0)
    (ht : (m*l) • point p b = 0)
    (hr : ∀ j, m • point p j = (r j).val • m • point p b) :
    ∃ f : E.Point →+ ZMod l, ∀ j, f (P j) = r j := by
  let := ptFinite p
  obtain ⟨u,hu⟩ := images P hP hd
  have ho : addOrderOf (point p g) = m*l := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul hg
    exact fun q hq' hq'' => hq _ (Nat.mem_primeFactors.mpr ⟨hq',hq'',by intro h; rw [h, zero_mul] at hb; omega⟩)
  obtain ⟨f,hf⟩ := extract _ _ ho ((points_card p).trans_lt hb) hn ht _ _ hr
  exact ⟨f.comp u, fun j => by rw [AddMonoidHom.comp_apply,hu,hf]⟩

end Character
open Character

-- Auxiliary primes 7, 29, 31, 61, 67, 71.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem test3 (P : Fin 6 → E.Point) (hP : coords P) : realize P rows3 := by
  intro i
  fin_cases i
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 0) 7 ⟨by norm_num⟩ 4 2 2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 1) 29 ⟨by norm_num⟩ 12 2 2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 2) 31 ⟨by norm_num⟩ 14 5 5
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 3) 61 ⟨by norm_num⟩ 24 1 1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 4) 67 ⟨by norm_num⟩ 26 4 4
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 5) 71 ⟨by norm_num⟩ 27 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

-- Auxiliary primes 5, 43, 47, 53, 79, 109.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem test5 (P : Fin 6 → E.Point) (hP : coords P) : realize P rows5 := by
  intro i
  fin_cases i
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 0) 5 ⟨by norm_num⟩ 2 1 1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 1) 43 ⟨by norm_num⟩ 11 1 1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 2) 47 ⟨by norm_num⟩ 6 3 3
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 3) 53 ⟨by norm_num⟩ 13 1 1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 4) 79 ⟨by norm_num⟩ 19 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 5) 109 ⟨by norm_num⟩ 24 1 1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

def left3 : Rows 3 :=
  !![0,0,1,2,2,2; 1,0,2,2,1,2; 2,2,0,1,1,0; 2,1,1,1,0,1; 0,0,1,2,1,1; 2,2,2,2,1,2]

def left5 : Rows 5 :=
  !![3,3,1,2,1,3; 3,1,4,3,2,0; 4,4,3,2,1,0; 0,1,4,1,1,0; 0,0,1,2,2,3; 2,1,2,2,3,1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma inverse3 : left3 * rows3 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  revert i j
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma inverse5 : left5 * rows5 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  revert i j
  decide +kernel

lemma test {P : Fin 6 → E.Point} {l : ℕ} {M L : Rows l}
    (h : realize P M) (inv : L * M = 1)
    (a : Fin 6 → ℤ) (Q : E.Point) (ha : (∑ i, a i • P i) = l • Q) (j : Fin 6) :
    (l : ℤ) ∣ a j := by
  let x : Fin 6 → ZMod l := fun i => a i
  have hx : M.mulVec x = 0 := by
    funext i
    obtain ⟨f, hf⟩ := h i
    have he := congrArg f ha
    simp only [map_sum, map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, hf,
      ZMod.natCast_self, zero_mul] at he
    simpa only [Matrix.mulVec, dotProduct, x, Pi.zero_apply, mul_comm] using he
  have hz : x = 0 := by
    simpa only [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec, Matrix.mulVec_zero] using
      congrArg L.mulVec hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz j)

end SecondUnion.Saturation
end
