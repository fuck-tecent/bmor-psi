import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart1
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
variable {k Ω : Type*} [Field k] [Field Ω] [Fintype k] [Algebra k Ω]

theorem closedPointPeriod (x : Ω) (hi : IsIntegral k x) :
    x^(Fintype.card k)^(minpoly k x).natDegree = x := by
  classical
  let K := IntermediateField.adjoin k ({x} : Set Ω)
  let : FiniteDimensional k K := IntermediateField.adjoin.finiteDimensional hi
  let : Finite K := Module.finite_of_finite k
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = (Fintype.card k)^(minpoly k x).natDegree := by
    rw [Module.card_eq_pow_finrank (K := k), IntermediateField.adjoin.finrank hi]
  let r : K := ⟨x,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have h := congrArg K.val (FiniteField.pow_card r)
  rw [map_pow,hcard] at h
  exact h

theorem cycledProduct {M : Type*} [CommMonoid M] (u : ℕ → M) (d : ℕ) (he : u d = u 0) :
    (∏ i ∈ Finset.range d, u (i+1)) = ∏ i ∈ Finset.range d, u i := by
  cases d with
  | zero => rfl
  | succ n =>
    rw [Finset.prod_range_succ (fun i => u (i+1)), Finset.prod_range_succ' u n,he]

noncomputable def orbitMonic {Ω : Type*} [Field Ω] (q : ℕ) (x : Ω) (d : ℕ) :
    Ω[X] := ∏ i ∈ Finset.range d, (X-C (x^(q^i)))

theorem orbitMonicFixed (p e : ℕ) [ExpChar Ω p] (x : Ω) (d : ℕ) (hx : x^(p^e)^d = x) :
    (orbitMonic (p^e) x d).map (iterateFrobenius Ω p e) = orbitMonic (p^e) x d := by
  let q := p^e
  let f := fun i : ℕ => (X-C (x^(q^i)) : Ω[X])
  have h0 : f d = f 0 := by simp only [f, pow_zero, pow_one]; rw [show x^q^d = x from hx]
  change (∏ i ∈ Finset.range d, f i).map (iterateFrobenius Ω p e) = _
  rw [Polynomial.map_prod]
  refine (Finset.prod_congr rfl (fun i _ => ?_)).trans (cycledProduct f d h0)
  change (X-C (x^q^i)).map (iterateFrobenius Ω p e) = X-C (x^q^(i+1))
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  change (x^(q^i))^q = x^q^(i+1)
  rw [← pow_mul, pow_succ]

theorem closedPointMinpolyProduct (p e : ℕ) [ExpChar Ω p] (hc : Fintype.card k = p^e)
    (x : Ω) (hi : IsIntegral k x) :
    (minpoly k x).map (algebraMap k Ω) =
      orbitMonic (Fintype.card k) x (minpoly k x).natDegree := by
  classical
  let q := Fintype.card k
  let d := (minpoly k x).natDegree
  let P := orbitMonic q x d
  let j := algebraMap k Ω
  have hperiod : x^(p^e)^d = x := hc ▸ closedPointPeriod x hi
  have hfix : P.map (iterateFrobenius Ω p e) = P := by
    change (orbitMonic (Fintype.card k) x d).map _ = orbitMonic (Fintype.card k) x d
    rw [hc]; exact orbitMonicFixed p e x d hperiod
  have lifts : P ∈ Polynomial.lifts j := by
    apply (Polynomial.lifts_iff_coeff_lifts P).mpr
    intro i
    apply finiteFieldFixedScalar j
    have h := congrArg (fun Q : Ω[X] => Q.coeff i) hfix
    simpa only [hc,coeff_map,iterateFrobenius_def] using h
  obtain ⟨H,hH⟩ := lifts
  change H.map j = P at hH
  have pm : P.Monic := monic_prod_X_sub_C _ _
  have dm : P.natDegree = d := by simp only [P,orbitMonic,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_range]
  have hm : H.Monic := monic_map_iff.mp (hH ▸ pm)
  have dh : H.natDegree = d := by rwa [← hH,natDegree_map] at dm
  have root : aeval x H = 0 := by
    change H.eval₂ j x = 0
    rw [eval₂_eq_eval_map,hH]
    change (∏ i ∈ Finset.range d, (X-C (x^(q^i)) : Ω[X])).eval x = 0
    rw [eval_prod]
    apply Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (minpoly.natDegree_pos hi))
    simp
  have eqH := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd k x root) dh.le
  exact (congrArg (fun Q : k[X] => Q.map j) eqH.symm).trans hH

theorem reverseOrbitMonic {Ω : Type*} [Field Ω] (q : ℕ) (x : Ω) (d : ℕ) :
    (orbitMonic q x d).reverse = ∏ i ∈ Finset.range d, (1-C (x^(q^i))*X) := by
  have factor (b : Ω) : (X-C b).reverse = 1-C b*X := by
    rw [reverse,natDegree_X_sub_C, reflect_sub,reflect_one_X,reflect_C,pow_one]
  induction d with
  | zero => simp only [orbitMonic,Finset.range_zero,Finset.prod_empty,reverse,natDegree_one,reflect_one,pow_zero]
  | succ n ih =>
    rw [show orbitMonic q x (n+1) = orbitMonic q x n * (X-C (x^(q^n))) from Finset.prod_range_succ _ _,
      reverse_mul_of_domain,ih,factor,Finset.prod_range_succ]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial
variable {K L : Type*} [Field K] [Field L]

noncomputable def baseUnitMap (A : K →+* L) (g : K[X]) :
    (AdjoinRoot g)ˣ →* (AdjoinRoot (g.map A))ˣ :=
  Units.map (AdjoinRoot.map A g (g.map A) (dvd_refl _)).toMonoidHom

noncomputable def finiteResidueFrob [Fintype K] (p e : ℕ) [ExpChar L p]
    (hc : Fintype.card K = p^e) (A : K →+* L) (g : K[X]) :
    (AdjoinRoot (g.map A))ˣ →* (AdjoinRoot (g.map A))ˣ :=
  Units.map (AdjoinRoot.map (iterateFrobenius L p e) (g.map A) (g.map A)
    (dvd_of_eq (residueConstantsFixed p e hc A g).symm)).toMonoidHom

theorem baseUnitFixed [Fintype K] (p e : ℕ) [ExpChar L p]
    (hc : Fintype.card K = p^e) (A : K →+* L) (g : K[X]) (b : (AdjoinRoot g)ˣ) :
    finiteResidueFrob p e hc A g (baseUnitMap A g b) = baseUnitMap A g b := by
  apply Units.ext
  let f := AdjoinRoot.map A g (g.map A) (dvd_refl _)
  change AdjoinRoot.map _ _ _ _ (f (b : AdjoinRoot g)) = f ↑b
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (b : AdjoinRoot g)
  rw [← hP]
  change AdjoinRoot.map _ _ _ _ (AdjoinRoot.map _ _ _ _ (AdjoinRoot.mk g P)) =
    AdjoinRoot.map _ _ _ _ (AdjoinRoot.mk g P)
  rw [residueBaseMapMk, quotientCoeffMapMk, residueConstantsFixed p e hc A P]

theorem langFiniteFibre [Fintype K] [IsAlgClosed L] (p e : ℕ) [ExpChar L p]
    (hc : Fintype.card K = p^e) (A : K →+* L) (g : K[X]) (hg : g.Monic)
    (b : (AdjoinRoot (g.map A))ˣ) :
    ∃ u : (AdjoinRoot (g.map A))ˣ, finiteResidueFrob p e hc A g u = u*b ∧
      ∀ v : (AdjoinRoot (g.map A))ˣ,
        finiteResidueFrob p e hc A g v = v*b ↔
          ∃! a : (AdjoinRoot g)ˣ, baseUnitMap A g a * u = v := by
  let F := finiteResidueFrob p e hc A g
  let I := baseUnitMap A g
  have hinj : Function.Injective I := Units.map_injective (residueBaseMapInjective A g hg)
  have hs : 1 < p^e := hc ▸ Fintype.one_lt_card
  obtain ⟨u, hu⟩ := langResidueUnits hs (g.map A) (hg.map A) (residueConstantsFixed p e hc A g) b
  change F u = u*b at hu
  refine ⟨u, hu, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    change F v = v*b at hv
    have hf : F (v/u) = v/u := by
      calc F (v/u) = F v / F u := by simp only [div_eq_mul_inv, map_mul, map_inv]
           _ = v/u := by rw [hv, hu, mul_div_mul_right_eq_div]
    obtain ⟨a, ha⟩ := fixedResidueUnitLift p e hc A g hg (v/u) hf
    change I a = v/u at ha
    have hrep : I a * u = v := (eq_div_iff_mul_eq').mp ha
    refine ⟨a, hrep, ?_⟩
    intro t ht
    exact hinj (mul_right_cancel (ht.trans hrep.symm))
  · rintro ⟨a, ⟨ha, _⟩⟩
    rw [← ha, map_mul, baseUnitFixed, hu, mul_assoc]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k Ω : Type*} [Field k] [Field Ω] [Fintype k] [Algebra k Ω]

theorem orbitMonicBlocks (q : ℕ) (x : Ω) (d : ℕ) (hd : x^q^d = x) (j : ℕ) :
    orbitMonic q x (d*j) = (orbitMonic q x d)^j ∧ x^q^(d*j) = x := by
  induction j with
  | zero => simp only [Nat.mul_zero,orbitMonic,Finset.range_zero,Finset.prod_empty,pow_zero,pow_one,and_self]
  | succ j ih =>
    have reset (i : ℕ) : x^q^(d*j+i) = x^q^i := by
      rw [pow_add,pow_mul,ih.2]
    rw [Nat.mul_succ]
    constructor
    · change (∏ i ∈ Finset.range (d*j+d), (X-C (x^q^i))) = _
      rw [Finset.prod_range_add]
      change orbitMonic q x (d*j) * _ = _
      simp only [reset,ih.1,pow_succ]
      rfl
    · rw [reset,hd]

omit [Fintype k] [Algebra k Ω] in
theorem reverseMapsField (j : k →+* Ω) (P : k[X]) : P.reverse.map j = (P.map j).reverse := by
  rw [reverse,reverse,natDegree_map,reflect_map]

theorem closedPointNormPowers (p e : ℕ) [ExpChar Ω p] (hc : Fintype.card k = p^e)
    (x : Ω) (hi : IsIntegral k x) (m : ℕ) (hd : (minpoly k x).natDegree ∣ m) :
    let P := (minpoly k x)^(m/(minpoly k x).natDegree)
    P.map (algebraMap k Ω) = orbitMonic (Fintype.card k) x m ∧
      P.reverse.map (algebraMap k Ω) =
        ∏ i ∈ Finset.range m, (1-C (x^(Fintype.card k)^i)*X) := by
  let d := (minpoly k x).natDegree
  let j := m/d
  have dm : d*j=m := Nat.mul_div_cancel' hd
  have r := (orbitMonicBlocks (Fintype.card k) x d (closedPointPeriod x hi) j).1
  rw [dm] at r
  have h : ((minpoly k x)^j).map (algebraMap k Ω) = orbitMonic (Fintype.card k) x m := by
    rw [Polynomial.map_pow,closedPointMinpolyProduct p e hc x hi,r]
  exact ⟨h,(reverseMapsField _ _).trans ((congrArg Polynomial.reverse h).trans (reverseOrbitMonic _ _ _))⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k Ω : Type*} [Field k] [Field Ω] [Fintype k] [Algebra k Ω]

omit [Fintype k] in
theorem cutOutExceptions (g : k[X]) (bad : Finset Ω) :
    ∃ B : k[X], B.Monic ∧ IsCoprime g B ∧ ∀ (P : k[X]), P.Monic → Irreducible P →
      IsCoprime g P → IsCoprime B P → ∀ x : Ω, aeval x P = 0 → x ∉ bad := by
  classical
  let T := bad.filter (fun x => IsIntegral k x ∧ IsCoprime g (minpoly k x))
  let B := ∏ x ∈ T, minpoly k x
  have ht {x : Ω} (h : x ∈ T) := (Finset.mem_filter.mp h).2
  refine ⟨B,monic_prod_of_monic _ _ (fun x hx => minpoly.monic (ht hx).1),
    IsCoprime.prod_right (fun x hx => (ht hx).2),?_⟩
  intro P m irr cop cB x hx xb
  have hi : IsIntegral k x := ⟨P,m,hx⟩
  have he := minpoly.eq_of_irreducible_of_monic irr hx m
  have xt : x ∈ T := Finset.mem_filter.mpr ⟨xb,hi,he ▸ cop⟩
  have dv : P ∣ B := he ▸ Finset.dvd_prod_of_mem (fun y : Ω => minpoly k y) xt
  exact irr.not_isUnit (cB.symm.isUnit_of_dvd dv)

theorem orbitMinpolyRoot (p e : ℕ) [ExpChar Ω p] (hc : Fintype.card k=p^e)
    (x : Ω) (hi : IsIntegral k x) (P : k[X]) (hp : P=minpoly k x) (i : ℕ)
    (hd : i < P.natDegree) : aeval (x^(Fintype.card k)^i) P = 0 := by
  subst P
  change ((minpoly k x).eval₂ (algebraMap k Ω) _) = _
  rw [eval₂_eq_eval_map,closedPointMinpolyProduct p e hc x hi]
  change (∏ j ∈ Finset.range _,(X-C (x^(Fintype.card k)^j)) : Ω[X]).eval _ = _
  rw [eval_prod]
  exact Finset.prod_eq_zero (i:=i) (Finset.mem_range.mpr hd) (by simp)

theorem existsGoodClosedRoot [IsAlgClosed Ω] (p e : ℕ) [ExpChar Ω p] (hc : Fintype.card k=p^e)
    (g B : k[X]) (bad : Finset Ω)
    (exc : ∀ (P : k[X]), P.Monic → Irreducible P → IsCoprime g P → IsCoprime B P →
      ∀ x : Ω, aeval x P = 0 → x ∉ bad)
    (P : k[X]) (m : P.Monic) (irr : Irreducible P) (cg : IsCoprime g P) (cb : IsCoprime B P) :
    ∃ x : Ω, P=minpoly k x ∧ x^(Fintype.card k)^P.natDegree=x ∧
      ∀ i < P.natDegree, x^(Fintype.card k)^i ∉ bad := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P (m.degree_pos_of_not_isUnit irr.not_isUnit).ne'
  have hi : IsIntegral k x := ⟨P,m,hx⟩
  have hp := minpoly.eq_of_irreducible_of_monic irr hx m
  exact ⟨x,hp,by rw [hp]; exact closedPointPeriod x hi,fun i hd =>
    exc P m irr cg cb _ (orbitMinpolyRoot p e hc x hi P hp i hd)⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial

variable {k L : Type*} [Field k] [Field L] [Fintype k]

theorem quotientsOfSolutions (p e : ℕ) [ExpChar L p] (hc : Fintype.card k = p^e)
    (A : k →+* L) (g : k[X]) (hg : g.Monic) (B P Q : L[X])
    (hB : IsCoprime (g.map A) B) (hP : IsCoprime (g.map A) P) (hQ : IsCoprime (g.map A) Q)
    (hp : g.map A ∣ P.map (iterateFrobenius L p e) - P*B)
    (hq : g.map A ∣ Q.map (iterateFrobenius L p e) - Q*B) :
    ∃ D : k[X], g.map A ∣ Q - P*D.map A := by
  let G := g.map A
  let m := AdjoinRoot.mk G
  let F := finiteResidueFrob p e hc A g
  let b := ((coprimeIffResidueUnit G B).mp hB).unit
  let u := ((coprimeIffResidueUnit G P).mp hP).unit
  let v := ((coprimeIffResidueUnit G Q).mp hQ).unit
  have hr (R : L[X]) (hR : IsCoprime G R) (hd : G ∣ R.map (iterateFrobenius L p e)-R*B) :
      let r := ((coprimeIffResidueUnit G R).mp hR).unit
      F r = r*b := by
    dsimp only
    apply Units.ext
    change AdjoinRoot.map _ G G _ _ = _ * _
    rw [IsUnit.unit_spec, IsUnit.unit_spec, quotientCoeffMapMk, ← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hd
  have hu : F u = u*b := hr P hP hp
  have hv : F v = v*b := hr Q hQ hq
  have hf : F (v/u) = v/u := by
    calc F (v/u) = F v / F u := by simp only [div_eq_mul_inv, map_mul, map_inv]
         _ = _ := by rw [hu,hv,mul_div_mul_right_eq_div]
  obtain ⟨a, ha⟩ := fixedResidueUnitLift p e hc A g hg (v/u) hf
  obtain ⟨D, hD⟩ := AdjoinRoot.mk_surjective (a : AdjoinRoot g)
  change baseUnitMap A g a = v/u at ha
  have h := congrArg (fun w : (AdjoinRoot G)ˣ => (w : AdjoinRoot G))
    (eq_div_iff_mul_eq'.mp ha)
  change AdjoinRoot.map A g G _ (a : AdjoinRoot g) * (u : AdjoinRoot G) = (v : AdjoinRoot G) at h
  rw [← hD, residueBaseMapMk, IsUnit.unit_spec, IsUnit.unit_spec] at h
  refine ⟨D, AdjoinRoot.mk_eq_mk.mp ?_⟩
  rw [map_mul, mul_comm]
  exact h.symm

theorem conjugateIsBaseTranslate (p e : ℕ) [ExpChar L p] (hc : Fintype.card k = p^e)
    (A : k →+* L) (g : k[X]) (hg : g.Monic) (B P : L[X]) (s : L →+* L)
    (hAg : s.comp A = A) (hBs : B.map s = B)
    (hB : IsCoprime (g.map A) B) (hP : IsCoprime (g.map A) P)
    (hdeg : P.degree < (g.map A).degree)
    (hp : g.map A ∣ P.map (iterateFrobenius L p e)-P*B) :
    ∃ D : k[X], P.map s = (P*D.map A) %ₘ (g.map A) := by
  let F := iterateFrobenius L p e
  have hg' : (g.map A).map s = g.map A := by rw [Polynomial.map_map, hAg]
  have hQ := hP.map (Polynomial.mapRingHom s)
  change IsCoprime ((g.map A).map s) (P.map s) at hQ
  rw [hg'] at hQ
  have hright := Polynomial.map_dvd s hp
  simp only [Polynomial.map_sub, Polynomial.map_mul, hg',hBs] at hright
  have hcomm : (P.map F).map s = (P.map s).map F := by
    rw [Polynomial.map_map, Polynomial.map_map, s.iterateFrobenius_comm]
  change g.map A ∣ (P.map F).map s - P.map s * B at hright
  rw [hcomm] at hright
  obtain ⟨D,hD⟩ := quotientsOfSolutions p e hc A g hg B P (P.map s) hB hP hQ hp hright
  refine ⟨D, ?_⟩
  calc
    P.map s = (P.map s) %ₘ (g.map A) :=
      ((modByMonic_eq_self_iff (hg.map A)).mpr (by simpa only [degree_map] using hdeg)).symm
    _ = _ := modByMonic_eq_of_dvd_sub (hg.map A) hD

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial
variable {K L : Type*} [Field K] [Field L]

noncomputable def originResidue (g : K[X]) (hg : g.eval 0 = 0) : AdjoinRoot g →+* K :=
  AdjoinRoot.lift (f := g) (RingHom.id K) 0 (by simpa only [eval₂_id] using hg)

noncomputable def originUnit (g : K[X]) (hg : g.eval 0 = 0) : (AdjoinRoot g)ˣ →* Kˣ :=
  Units.map (originResidue g hg).toMonoidHom

noncomputable def scalarResidueUnit (g : K[X]) : Kˣ →* (AdjoinRoot g)ˣ :=
  Units.map (AdjoinRoot.of g).toMonoidHom

theorem originUnitSection (g : K[X]) (hg : g.eval 0 = 0) (c : Kˣ) :
    originUnit g hg (scalarResidueUnit g c) = c := by
  apply Units.ext
  change AdjoinRoot.lift (f := g) (RingHom.id K) 0 _ (AdjoinRoot.of g (c : K)) = c
  rw [AdjoinRoot.lift_of, RingHom.id_apply]

theorem mapOriginZero (A : K →+* L) (g : K[X]) (hg : g.eval 0 = 0) :
    (g.map A).eval 0 = 0 := by
  simpa only [map_zero] using (Polynomial.eval_map_apply (p := g) A (0 : K)).trans (congrArg A hg)

theorem originUnitBase (A : K →+* L) (g : K[X]) (hg : g.eval 0 = 0)
    (a : (AdjoinRoot g)ˣ) :
    originUnit (g.map A) (mapOriginZero A g hg) (baseUnitMap A g a) =
      Units.map A.toMonoidHom (originUnit g hg a) := by
  apply Units.ext
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (a : AdjoinRoot g)
  change AdjoinRoot.lift (RingHom.id L) 0 _ (AdjoinRoot.map _ _ _ _ (a : AdjoinRoot g)) =
    A (AdjoinRoot.lift (RingHom.id K) 0 _ (a : AdjoinRoot g))
  rw [← hP, residueBaseMapMk, AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, eval₂_id, eval₂_id]
  simpa only [map_zero] using Polynomial.eval_map_apply (p := P) A (0 : K)

theorem originUnitFrob [Fintype K] (p e : ℕ) [ExpChar L p]
    (hc : Fintype.card K = p^e) (A : K →+* L) (g : K[X]) (hg : g.eval 0 = 0)
    (u : (AdjoinRoot (g.map A))ˣ) :
    originUnit _ (mapOriginZero A g hg) (finiteResidueFrob p e hc A g u) =
      Units.map (iterateFrobenius L p e).toMonoidHom (originUnit _ (mapOriginZero A g hg) u) := by
  apply Units.ext
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot (g.map A))
  change AdjoinRoot.lift (RingHom.id L) 0 _ (AdjoinRoot.map _ _ _ _ (u : AdjoinRoot (g.map A))) =
    iterateFrobenius L p e (AdjoinRoot.lift (RingHom.id L) 0 _ (u : AdjoinRoot (g.map A)))
  rw [← hP, quotientCoeffMapMk, AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, eval₂_id, eval₂_id]
  simpa only [map_zero] using Polynomial.eval_map_apply (p := P) (iterateFrobenius L p e) (0 : L)

theorem scalarUnitFrob [Fintype K] (p e : ℕ) [ExpChar L p]
    (hc : Fintype.card K = p^e) (A : K →+* L) (g : K[X]) (c : Lˣ) :
    finiteResidueFrob p e hc A g (scalarResidueUnit _ c) =
      scalarResidueUnit _ (Units.map (iterateFrobenius L p e).toMonoidHom c) := by
  apply Units.ext
  change AdjoinRoot.map _ _ _ _ (AdjoinRoot.of _ (c : L)) = AdjoinRoot.of _ _
  exact AdjoinRoot.map_of _ _ _ _ _

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
universe u
variable {k Ω : Type u} [Field k] [Field Ω] [Fintype k] [Algebra k Ω] [IsAlgClosed Ω]
variable {E : Type*} [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [IsGalois (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]

theorem primeModelAction (p e : ℕ) [ExpChar Ω p] [PerfectRing Ω p] (hc : Fintype.card k = p^e)
    (g : k[X]) (B : Subalgebra k E) [Algebra.FiniteType k B]
    (st : ∀ (s : E ≃ₐ[RatFunc k] E) (z : E), z ∈ B → s z ∈ B)
    (bX : B) (hX : bX.val = algebraMap (RatFunc k) E RatFunc.X) (T : Finset B) :
    ∃ H : k[X], H.Monic ∧ IsCoprime g H ∧
      ∀ P : k[X], P.Monic → Irreducible P → IsCoprime g P → IsCoprime H P →
        ∃ (x : Ω) (v : B →+* Ω) (s : E ≃ₐ[RatFunc k] E), P=minpoly k x ∧ v bX = x ∧
          (∀ a, v (algebraMap k B a) = algebraMap k Ω a) ∧
          ∀ b ∈ T, v (atModel st s b) = (v b)^(Fintype.card k)^P.natDegree := by
  obtain ⟨v,bad,hv,closed⟩ := goodModelClosedOrbits (algebraMap k Ω) p e hc B st bX hX T
  obtain ⟨H,hM,hg,exc⟩ := cutOutExceptions g bad
  refine ⟨H,hM,hg,fun P m irr cg cb => ?_⟩
  obtain ⟨x,hx,per,orbit⟩ := existsGoodClosedRoot p e hc g H bad exc P m irr cg cb
  obtain ⟨spec,s,hs⟩ := closed x P.natDegree (m.natDegree_pos_of_not_isUnit irr.not_isUnit) orbit per
  exact ⟨x,v x,s,hx,spec,hv x,fun b hb => (hs _ hb).symm⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra K L]

theorem reducedTranslateCoefficients (S : IntermediateField K L) (A : k →+* K)
    (g D : k[X]) (hg : g.Monic) (P : L[X]) (hP : ∀ i, P.coeff i ∈ S) :
    let j := (algebraMap K L).comp A
    ∀ i, ((P*D.map j) %ₘ (g.map j)).coeff i ∈ S := by
  let j := (algebraMap K L).comp A
  let b := (algebraMap K S).comp A
  let s := S.val.toRingHom
  have hc (V : k[X]) : (V.map b).map s = V.map j := by
    rw [Polynomial.map_map]
    rfl
  have hp : P ∈ Polynomial.lifts s := by
    apply (Polynomial.lifts_iff_coeff_lifts P).mpr
    intro i
    exact ⟨⟨P.coeff i, hP i⟩, rfl⟩
  obtain ⟨v, hv⟩ := Polynomial.mem_lifts P |>.mp hp
  have hval : ((v*D.map b) %ₘ (g.map b)).map s = (P*D.map j) %ₘ (g.map j) := by
    rw [Polynomial.map_modByMonic s (hg.map b), Polynomial.map_mul, hv, hc, hc]
  change ∀ i : ℕ, ((P*D.map j) %ₘ (g.map j)).coeff i ∈ S
  intro i
  rw [← hval, coeff_map]
  exact ((v*D.map b) %ₘ (g.map b)).coeff i |>.property

theorem conjugateCoeffsStay [Fintype k] (p e : ℕ) [ExpChar L p] (hc : Fintype.card k = p^e)
    (S : IntermediateField K L) (A : k →+* K) (g : k[X]) (hg : g.Monic) (B : K[X])
    (P : L[X]) (hs : ∀ i, P.coeff i ∈ S) (s : L →ₐ[K] L)
    (hB : IsCoprime (g.map ((algebraMap K L).comp A)) (B.map (algebraMap K L)))
    (hP : IsCoprime (g.map ((algebraMap K L).comp A)) P)
    (hdeg : P.degree < (g.map ((algebraMap K L).comp A)).degree)
    (hp : g.map ((algebraMap K L).comp A) ∣ P.map (iterateFrobenius L p e) - P*B.map (algebraMap K L)) :
    ∀ i, s (P.coeff i) ∈ S := by
  let j := (algebraMap K L).comp A
  have haj : s.toRingHom.comp j = j := RingHom.ext fun y => s.commutes (A y)
  have hbfix : (B.map (algebraMap K L)).map s.toRingHom = B.map (algebraMap K L) := by
    rw [Polynomial.map_map]
    exact congrArg (fun t : K →+* L => B.map t) (RingHom.ext (fun y => s.commutes y))
  obtain ⟨D,hD⟩ := conjugateIsBaseTranslate p e hc j g hg _ P s.toRingHom haj hbfix hB hP hdeg hp
  intro i
  have hi := congrArg (fun V : L[X] => V.coeff i) hD
  change s.toRingHom (P.coeff i) ∈ S
  rw [← coeff_map, hi]
  exact reducedTranslateCoefficients S A g D hg P hs i

theorem sourceNormalOfStable {U V : L[X]} [Normal K L]
    (stable : ∀ s : L →ₐ[K] L, ∀ i, s (U.coeff i) ∈ sourceField K U V ∧
      s (V.coeff i) ∈ sourceField K U V) : Normal K (sourceField K U V) := by
  apply IntermediateField.normal_iff_forall_map_le.mpr
  intro s
  apply IntermediateField.map_le_iff_le_comap.mpr
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact (stable s i).1
  · exact (stable s i).2

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial
variable {K L : Type*} [Field K] [Field L]

theorem langPrincipalFibre [Fintype K] [IsAlgClosed L] (p e : ℕ) [ExpChar L p]
    (hc : Fintype.card K = p^e) (A : K →+* L) (g : K[X]) (hg : g.Monic)
    (ho : g.eval 0 = 0) (b : (AdjoinRoot (g.map A))ˣ)
    (hb : originUnit _ (mapOriginZero A g ho) b = 1) :
    ∃ u : (AdjoinRoot (g.map A))ˣ,
      originUnit _ (mapOriginZero A g ho) u = 1 ∧ finiteResidueFrob p e hc A g u = u*b ∧
      ∀ v : (AdjoinRoot (g.map A))ˣ, originUnit _ (mapOriginZero A g ho) v = 1 →
        (finiteResidueFrob p e hc A g v = v*b ↔
          ∃! a : (AdjoinRoot g)ˣ, originUnit g ho a = 1 ∧ baseUnitMap A g a * u = v) := by
  let F := finiteResidueFrob p e hc A g
  let cl := originUnit _ (mapOriginZero A g ho)
  let s := scalarResidueUnit (g.map A)
  let I := baseUnitMap A g
  let fk := Units.map (iterateFrobenius L p e).toMonoidHom
  obtain ⟨v, hv, _⟩ := langFiniteFibre p e hc A g hg b
  have hscalar : fk (cl v) = cl v := by
    change Units.map _ (originUnit _ _ v) = _
    rw [← originUnitFrob p e hc A g ho, hv, map_mul, hb, mul_one]
  let u := v / s (cl v)
  have hu0 : cl u = 1 := by
    calc cl u = cl v / cl (s (cl v)) := by simp only [u, div_eq_mul_inv, map_mul, map_inv]
         _ = 1 := by rw [originUnitSection, div_self']
  have hu : F u = u*b := by
    calc F u = F v / F (s (cl v)) := by simp only [u, div_eq_mul_inv, map_mul, map_inv]
         _ = (v*b) / s (cl v) := by rw [hv, scalarUnitFrob, hscalar]
         _ = _ := by
           change v * b / s (cl v) = (v / s (cl v)) * b
           simp only [div_eq_mul_inv, mul_right_comm]
  refine ⟨u, hu0, hu, ?_⟩
  intro w hw
  change cl w = 1 at hw
  constructor
  · intro hFw
    change F w = w*b at hFw
    have hf : F (w/u) = w/u := by
      calc F (w/u) = F w / F u := by simp only [div_eq_mul_inv, map_mul, map_inv]
           _ = w/u := by rw [hFw, hu, mul_div_mul_right_eq_div]
    obtain ⟨a, ha⟩ := fixedResidueUnitLift p e hc A g hg (w/u) hf
    change I a = w/u at ha
    have hk : originUnit g ho a = 1 := by
      apply Units.map_injective A.injective (f := A.toMonoidHom)
      rw [map_one, ← originUnitBase A g ho a]
      change cl (I a) = 1
      rw [ha]
      calc cl (w/u) = cl w / cl u := by simp only [div_eq_mul_inv, map_mul, map_inv]
           _ = 1 := by rw [hw, hu0, div_self']
    have hmul : I a * u = w := eq_div_iff_mul_eq'.mp ha
    refine ⟨a, ⟨hk, hmul⟩, ?_⟩
    intro a' ha'
    exact Units.map_injective (residueBaseMapInjective A g hg) (mul_right_cancel (ha'.2.trans hmul.symm))
  · rintro ⟨a, ⟨⟨_, ha⟩, _⟩⟩
    rw [← ha, map_mul, baseUnitFixed, hu, mul_assoc]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial

theorem langSeparablePrincipal {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] (p e : ℕ) [ExpChar K p] [ExpChar L p]
    (hs : 1 < p^e) (g B : K[X]) (hg : g.Monic) (hb : IsCoprime g B)
    (h0 : g.eval 0 = 0) (hb0 : B.eval 0 = 1)
    (hf : (g.map (algebraMap K L)).map (iterateFrobenius L p e) = g.map (algebraMap K L)) :
    ∃ U : L[X], U.degree < (g.map (algebraMap K L)).degree ∧ U.eval 0 = 1 ∧
      IsCoprime (g.map (algebraMap K L)) U ∧
      g.map (algebraMap K L) ∣ U.map (iterateFrobenius L p e) - U * B.map (algebraMap K L) ∧
      ∀ i, IsSeparable K (U.coeff i) := by
  classical
  let A := algebraMap K L
  let G := g.map A
  let T := B.map A
  let F := iterateFrobenius L p e
  obtain ⟨U, hu, hc, hd, hsep⟩ := langSeparablePolynomial p e hs g B hg hb hf
  have hG : G.eval 0 = 0 := mapOriginZero A g h0
  have hT : T.eval 0 = 1 := by rw [show T = B.map A from rfl, eval_zero_map, hb0, map_one]
  have hne : U.eval 0 ≠ 0 := by
    intro hz
    obtain ⟨j,m,hjm⟩ := hc
    have h := congrArg (fun t : L[X] => t.eval 0) hjm
    change (j * G + m * U).eval 0 = (1 : L[X]).eval 0 at h
    simp only [eval_add, eval_mul, hG, hz, mul_zero, zero_add, eval_one] at h
    exact zero_ne_one h
  let c := (U.eval 0)⁻¹
  have hcn : c ≠ 0 := inv_ne_zero hne
  have hd' : G ∣ U.map F-U*T := hd
  have hfix : F (U.eval 0) = U.eval 0 := by
    obtain ⟨s, hs⟩ := hd'
    have h := congrArg (fun t : L[X] => t.eval 0) hs
    simpa only [eval_sub, eval_zero_map, eval_mul, hG, zero_mul, hT, mul_one,
      sub_eq_zero] using h
  have hfc : F c = c := by rw [show c = (U.eval 0)⁻¹ from rfl, map_inv₀, hfix]
  have hU : IsUnit (C c : L[X]) := isUnit_C.mpr hcn.isUnit
  refine ⟨C c * U, (degree_C_mul hcn).trans_lt hu, ?_,
    (isCoprime_mul_unit_left_right hU _ _).mpr hc, ?_, ?_⟩
  · rw [eval_mul, eval_C, show c = (U.eval 0)⁻¹ from rfl, inv_mul_cancel₀ hne]
  · change G ∣ (C c * U).map F - (C c * U) * T
    rw [Polynomial.map_mul, Polynomial.map_C, hfc, mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right hd' _
  · intro i
    apply mem_separableClosure_iff.mp
    rw [coeff_C_mul]
    apply (separableClosure K L).mul_mem _ (mem_separableClosure_iff.mpr (hsep i))
    apply (separableClosure K L).inv_mem
    rw [← coeff_zero_eq_eval_zero]
    exact mem_separableClosure_iff.mpr (hsep 0)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k K E Ω : Type*} [Field k] [Field K] [Field E] [Field Ω]
    [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E]

theorem stablePolynomialModel [FiniteDimensional K E] (S : Finset E) (L : Finset E[X]) :
    ∃ B : Subalgebra k E, Algebra.FiniteType k B ∧ (∀ x ∈ S, x ∈ B) ∧
      (∀ (s : E ≃ₐ[K] E) (z : E), z ∈ B → s z ∈ B) ∧
      ∀ P ∈ L, ∃ W : B[X], W.map B.val.toRingHom = P := by
  classical
  let F := fun (P : E[X]) => (polynomialCoefficientRangeFinite P).toFinset
  let U := S ∪ L.biUnion F
  obtain ⟨B,ft,inc,st⟩ := existsStableFiniteModel (k:=k) (K:=K) U
  refine ⟨B,ft,fun x h => inc x (Finset.mem_union_left _ h),st,fun P h => ?_⟩
  apply (Polynomial.lifts_iff_coeff_lifts P).mpr
  intro i
  have hi : P.coeff i ∈ F P := by
    change P.coeff i ∈ (polynomialCoefficientRangeFinite P).toFinset
    simp only [Set.Finite.mem_toFinset]; exact ⟨i,rfl⟩
  exact ⟨⟨P.coeff i,inc _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P,h,hi⟩))⟩,rfl⟩

def modelHom {B : Subalgebra k E} (st : ∀ (s : E ≃ₐ[K] E) (z : E), z ∈ B → s z ∈ B)
    (s : E ≃ₐ[K] E) : B →+* B where
  toFun := atModel st s
  map_zero' := Subtype.ext (map_zero s)
  map_one' := Subtype.ext (map_one s)
  map_mul' _ _ := Subtype.ext (map_mul s _ _)
  map_add' _ _ := Subtype.ext (map_add s _ _)

theorem transportPolynomialRelation {R : Type*} [CommRing R] (j : R →+* E)
    (hj : Function.Injective j) (v : R →+* Ω) (G P : R[X]) (hg : G.Monic)
    (h : G.map j ∣ P.map j) : G.map v ∣ P.map v :=
  Polynomial.map_dvd v ((Polynomial.map_dvd_map j hj hg).mp h)

theorem mapLangDifference {R S : Type*} [CommRing R] [CommRing S] (p e : ℕ)
    [ExpChar R p] [ExpChar S p] (f : R →+* S) (W b : R[X]) :
    (W.map (iterateFrobenius R p e)-W*b).map f =
      (W.map f).map (iterateFrobenius S p e)-W.map f*b.map f := by
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_map,f.iterateFrobenius_comm]

theorem transportLangRelation (p e : ℕ) [ExpChar E p] [ExpChar Ω p]
    (B : Subalgebra k E) (v : B →+* Ω) (G W b : B[X]) (hg : G.Monic)
    (h : G.map B.val.toRingHom ∣ (W.map B.val.toRingHom).map (iterateFrobenius E p e) -
        W.map B.val.toRingHom * b.map B.val.toRingHom) :
    G.map v ∣ (W.map v).map (iterateFrobenius Ω p e)-W.map v*b.map v := by
  let j := B.val.toRingHom
  let : ExpChar B p := j.expChar Subtype.val_injective p
  let T := W.map (iterateFrobenius B p e)-W*b
  rw [← mapLangDifference p e v W b]
  exact transportPolynomialRelation j Subtype.val_injective v G T hg ((mapLangDifference p e j W b) ▸ h)

omit [Algebra k K] [IsScalarTower k K E] in
theorem transportModelDisplacement (B : Subalgebra k E)
    (st : ∀ (s : E ≃ₐ[K] E) (z : E), z ∈ B → s z ∈ B)
    (s : E ≃ₐ[K] E) (v : B →+* Ω) (φ : Ω →+* Ω) (G W D : B[X]) (hg : G.Monic)
    (hc : ∀ i, v (atModel st s (W.coeff i))=φ (v (W.coeff i)))
    (h : G.map B.val.toRingHom ∣ (W.map B.val.toRingHom).map s.toRingHom -
        W.map B.val.toRingHom * D.map B.val.toRingHom) :
    G.map v ∣ (W.map v).map φ-W.map v*D.map v := by
  let j := B.val.toRingHom
  let T := W.map (modelHom st s)-W*D
  have hin : T.map j=(W.map j).map s.toRingHom-W.map j*D.map j := by
    rw [show T = _ from rfl,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_map]
    rfl
  have hout : T.map v=(W.map v).map φ-W.map v*D.map v := by
    rw [show T = _ from rfl,Polynomial.map_sub,Polynomial.map_mul]
    congr 1
    ext i
    simp only [coeff_map]; exact hc i
  rw [← hout]
  exact transportPolynomialRelation j Subtype.val_injective v G T hg (hin ▸ h)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial
variable {K L : Type*} [Field K] [Field L]

noncomputable def jetModulus (K : Type*) [Field K] (l : ℕ) : K[X] := X ^ (l+1)

theorem jetModulusMonic (K : Type*) [Field K] (l : ℕ) : (jetModulus K l).Monic := monic_X_pow _

theorem jetModulusOrigin (K : Type*) [Field K] (l : ℕ) : (jetModulus K l).eval 0 = 0 := by
  simp [jetModulus]

abbrev mixedBase (g : K[X]) (l : ℕ) :=
  (AdjoinRoot g)ˣ × (AdjoinRoot (jetModulus K l))ˣ

abbrev mixedOver (A : K →+* L) (g : K[X]) (l : ℕ) :=
  (AdjoinRoot (g.map A))ˣ × (AdjoinRoot ((jetModulus K l).map A))ˣ

noncomputable def mixedBaseLift (A : K →+* L) (g : K[X]) (l : ℕ) :
    mixedBase g l →* mixedOver A g l :=
  (baseUnitMap A g).prodMap (baseUnitMap A (jetModulus K l))

noncomputable def mixedFrob [Fintype K] (p e : ℕ) [ExpChar L p] (hc : Fintype.card K = p^e)
    (A : K →+* L) (g : K[X]) (l : ℕ) : mixedOver A g l →* mixedOver A g l :=
  (finiteResidueFrob p e hc A g).prodMap (finiteResidueFrob p e hc A (jetModulus K l))

def mixedBasePrincipal (g : K[X]) (l : ℕ) (v : mixedBase g l) : Prop :=
  originUnit _ (jetModulusOrigin K l) v.2 = 1

def mixedOverPrincipal (A : K →+* L) (g : K[X]) (l : ℕ) (v : mixedOver A g l) : Prop :=
  originUnit _ (mapOriginZero A _ (jetModulusOrigin K l)) v.2 = 1

theorem mixedHayesLangFibre [Fintype K] [IsAlgClosed L] (p e : ℕ) [ExpChar L p]
    (hc : Fintype.card K = p^e) (A : K →+* L) (g : K[X]) (hg : g.Monic) (l : ℕ)
    (b : mixedOver A g l) (hb : mixedOverPrincipal A g l b) :
    ∃ u : mixedOver A g l, mixedOverPrincipal A g l u ∧ mixedFrob p e hc A g l u = u*b ∧
      ∀ v : mixedOver A g l, mixedOverPrincipal A g l v →
        (mixedFrob p e hc A g l v = v*b ↔
          ∃! a : mixedBase g l, mixedBasePrincipal g l a ∧ mixedBaseLift A g l a * u = v) := by
  obtain ⟨u1, hu1, h1⟩ := langFiniteFibre p e hc A g hg b.1
  obtain ⟨u2, ho, hu2, h2⟩ := langPrincipalFibre p e hc A (jetModulus K l)
    (jetModulusMonic K l) (jetModulusOrigin K l) b.2 hb
  let u : mixedOver A g l := (u1,u2)
  have hu : mixedFrob p e hc A g l u = u*b := Prod.ext hu1 hu2
  refine ⟨u, ho, hu, ?_⟩
  intro v hv
  constructor
  · intro hs
    obtain ⟨a, ha, hua⟩ := (h1 v.1).mp (congrArg Prod.fst hs)
    obtain ⟨c, ⟨hco,hc⟩, huc⟩ := (h2 v.2 hv).mp (congrArg Prod.snd hs)
    refine ⟨(a,c), ⟨hco, Prod.ext ha hc⟩, ?_⟩
    rintro ⟨a',c'⟩ ⟨hco', ht⟩
    exact Prod.ext (hua _ (congrArg Prod.fst ht)) (huc _ ⟨hco',congrArg Prod.snd ht⟩)
  · rintro ⟨a, ⟨⟨_, ha⟩, _⟩⟩
    have hfix : mixedFrob p e hc A g l (mixedBaseLift A g l a) = mixedBaseLift A g l a :=
      Prod.ext (baseUnitFixed p e hc A g a.1) (baseUnitFixed p e hc A _ a.2)
    rw [← ha, map_mul, hfix, hu, mul_assoc]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial

theorem hayesPointUnits {K : Type*} [Field K] (g : K[X]) (x : K) (hx : g.eval x ≠ 0)
    (l : ℕ) : IsCoprime g (X - C x) ∧
      IsCoprime (jetModulus K l) (1 - C x * X) ∧ (1 - C x * X : K[X]).eval 0 = 1 := by
  have hl : IsCoprime (X - C x) g :=
    ((irreducible_X_sub_C x).isCoprime_or_dvd g).resolve_right (fun h => hx (dvd_iff_isRoot.mp h))
  have h0 : IsCoprime (X : K[X]) (1 - C x * X) :=
    ⟨C x, 1, by rw [one_mul, add_sub_cancel]⟩
  exact ⟨hl.symm, h0.pow_left, by simp⟩

theorem hayesSeparableGenericPoint {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] (p e : ℕ) [ExpChar K p] [ExpChar L p]
    (hs : 1 < p^e) (g : K[X]) (hg : g.Monic) (x : K) (hx : g.eval x ≠ 0) (l : ℕ)
    (hf : (g.map (algebraMap K L)).map (iterateFrobenius L p e) = g.map (algebraMap K L)) :
    let A := algebraMap K L
    let F := iterateFrobenius L p e
    let h := jetModulus K l
    ∃ U V : L[X], U.degree < (g.map A).degree ∧ V.degree < (h.map A).degree ∧
      IsCoprime (g.map A) U ∧ IsCoprime (h.map A) V ∧ V.eval 0 = 1 ∧
      g.map A ∣ U.map F - U * (X-C (A x)) ∧
      h.map A ∣ V.map F - V * (1-C (A x)*X) ∧
      ∀ i, IsSeparable K (U.coeff i) ∧ IsSeparable K (V.coeff i) := by
  let A := algebraMap K L
  let F := iterateFrobenius L p e
  obtain ⟨hb1, hb2, hconst⟩ := hayesPointUnits g x hx l
  obtain ⟨U, hU, hcU, hEqU, hsU⟩ := langSeparablePolynomial p e hs g (X-C x) hg hb1 hf
  have hj : ((jetModulus K l).map A).map F = (jetModulus K l).map A := by
    simp only [jetModulus, Polynomial.map_pow, Polynomial.map_X]
  obtain ⟨V, hV, hV0, hcV, hEqV, hsV⟩ := langSeparablePrincipal p e hs (jetModulus K l)
    (1-C x*X) (jetModulusMonic K l) hb2 (jetModulusOrigin K l) hconst hj
  refine ⟨U,V,hU,hV,hcU,hcV,hV0,?_,?_,fun i => ⟨hsU i, hsV i⟩⟩
  · simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hEqU
  · simpa only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C] using hEqV

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k E : Type*} [Field k] [Field E]

theorem coeffOverModulus (j : k →+* E) (g : k[X]) (s : E →+* E) (h : s.comp j = j) :
    (g.map j).map s = g.map j := by rw [Polynomial.map_map, h]

noncomputable def coeffOverRing (j : k →+* E) (g : k[X]) (s : E →+* E) (h : s.comp j = j) :
    AdjoinRoot (g.map j) →+* AdjoinRoot (g.map j) :=
  AdjoinRoot.map s _ _ (dvd_of_eq (coeffOverModulus j g s h).symm)

noncomputable def coeffOverUnits (j : k →+* E) (g : k[X]) (s : E →+* E) (h : s.comp j = j) :
    (AdjoinRoot (g.map j))ˣ →* (AdjoinRoot (g.map j))ˣ :=
  Units.map (coeffOverRing j g s h).toMonoidHom

theorem coeffOverRingMk (j : k →+* E) (g : k[X]) (s : E →+* E) (h : s.comp j = j)
    (P : E[X]) : coeffOverRing j g s h (AdjoinRoot.mk _ P) = AdjoinRoot.mk _ (P.map s) :=
  quotientCoeffMapMk _ _ _ _

theorem coeffOverUnitsComp (j : k →+* E) (g : k[X]) (s t : E →+* E)
    (hs : s.comp j = j) (ht : t.comp j = j) (hc : (s.comp t).comp j = j)
    (w : (AdjoinRoot (g.map j))ˣ) :
    coeffOverUnits j g (s.comp t) hc w = coeffOverUnits j g s hs (coeffOverUnits j g t ht w) := by
  apply Units.ext
  change coeffOverRing _ _ _ _ (w : AdjoinRoot (g.map j)) =
    coeffOverRing _ _ _ _ (coeffOverRing _ _ _ _ (w : AdjoinRoot (g.map j)))
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (w : AdjoinRoot (g.map j))
  rw [← hP, coeffOverRingMk, coeffOverRingMk, coeffOverRingMk, Polynomial.map_map]

theorem coeffOverUnitsBase (j : k →+* E) (g : k[X]) (s : E →+* E) (h : s.comp j = j)
    (a : (AdjoinRoot g)ˣ) : coeffOverUnits j g s h (baseUnitMap j g a) = baseUnitMap j g a := by
  apply Units.ext
  change coeffOverRing j g s h (AdjoinRoot.map j _ _ _ (a : AdjoinRoot g)) =
    AdjoinRoot.map j _ _ _ (a : AdjoinRoot g)
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (a : AdjoinRoot g)
  rw [← hP, residueBaseMapMk, coeffOverRingMk, Polynomial.map_map, h]

theorem coeffOverUnitsFrob [Fintype k] (p e : ℕ) [ExpChar E p] (hc : Fintype.card k = p^e)
    (j : k →+* E) (g : k[X]) (s : E →+* E) (hs : s.comp j = j)
    (w : (AdjoinRoot (g.map j))ˣ) :
    finiteResidueFrob p e hc j g (coeffOverUnits j g s hs w) =
      coeffOverUnits j g s hs (finiteResidueFrob p e hc j g w) := by
  apply Units.ext
  change AdjoinRoot.map (iterateFrobenius E p e) _ _ _ (coeffOverRing _ _ _ _ (w : AdjoinRoot (g.map j))) =
    coeffOverRing _ _ _ _ (AdjoinRoot.map (iterateFrobenius E p e) _ _ _ (w : AdjoinRoot (g.map j)))
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (w : AdjoinRoot (g.map j))
  rw [← hP, coeffOverRingMk, quotientCoeffMapMk, quotientCoeffMapMk, coeffOverRingMk,
    Polynomial.map_map, Polynomial.map_map, s.iterateFrobenius_comm]

theorem coeffOverUnitsOrigin (j : k →+* E) (g : k[X]) (hg : g.eval 0 = 0)
    (s : E →+* E) (hs : s.comp j = j) (w : (AdjoinRoot (g.map j))ˣ) :
    originUnit _ (mapOriginZero j g hg) (coeffOverUnits j g s hs w) =
      Units.map s.toMonoidHom (originUnit _ (mapOriginZero j g hg) w) := by
  apply Units.ext
  change AdjoinRoot.lift (RingHom.id E) 0 _ (coeffOverRing _ _ _ _ (w : AdjoinRoot (g.map j))) =
    s (AdjoinRoot.lift (RingHom.id E) 0 _ (w : AdjoinRoot (g.map j)))
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (w : AdjoinRoot (g.map j))
  rw [← hP, coeffOverRingMk, AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, eval₂_id, eval₂_id]
  simpa only [map_zero] using Polynomial.eval_map_apply (p := P) s (0 : E)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField

variable {k K L : Type*} [Field k] [Field K] [Field L] [Fintype k] [Algebra K L]

structure sourceSpec (p e : ℕ) [ExpChar L p] (g : K[X]) (x : K) (l : ℕ)
    (U V : L[X]) : Prop where
  degF : U.degree < (g.map (algebraMap K L)).degree
  degI : V.degree < ((jetModulus K l).map (algebraMap K L)).degree
  unitF : IsCoprime (g.map (algebraMap K L)) U
  unitI : IsCoprime ((jetModulus K l).map (algebraMap K L)) V
  origin : V.eval 0 = 1
  eqF : g.map (algebraMap K L) ∣ U.map (iterateFrobenius L p e) - U*(X-C (algebraMap K L x))
  eqI : (jetModulus K l).map (algebraMap K L) ∣
    V.map (iterateFrobenius L p e) - V*(1-C (algebraMap K L x)*X)
  sep : ∀ i, IsSeparable K (U.coeff i) ∧ IsSeparable K (V.coeff i)

theorem hayesSourceGalois [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (p e : ℕ) [ExpChar K p] [ExpChar L p] (hc : Fintype.card k = p^e)
    (A : k →+* K) (g : k[X]) (hg : g.Monic) (x : K) (hx : (g.map A).eval x ≠ 0) (l : ℕ) :
    ∃ U V : L[X], sourceSpec p e (g.map A) x l U V ∧
      FiniteDimensional K (sourceField K U V) ∧ IsGalois K (sourceField K U V) ∧
      ∃ y : sourceField K U V, adjoin K ({y} : Set (sourceField K U V)) = ⊤ := by
  let j := (algebraMap K L).comp A
  let gk := g.map A
  let jk := jetModulus K l
  let j0 := jetModulus k l
  let B1 : K[X] := X-C x
  let B2 : K[X] := 1-C x*X
  have gm : gk.map (algebraMap K L) = g.map j := Polynomial.map_map _ _ _
  have jm : jk.map (algebraMap K L) = j0.map j := by
    simp only [jk, j0, jetModulus, Polynomial.map_pow, Polynomial.map_X]
  have hm : (gk.map (algebraMap K L)).map (iterateFrobenius L p e) = gk.map (algebraMap K L) := by
    rw [gm, residueConstantsFixed p e hc j g]
  have hs : 1 < p^e := hc ▸ Fintype.one_lt_card
  obtain ⟨U,V,du,dv,cu,cv,v0,eu,ev,sep⟩ :=
    hayesSeparableGenericPoint (L := L) p e hs gk (hg.map A) x hx l hm
  have spec : sourceSpec p e gk x l U V := ⟨du,dv,cu,cv,v0,eu,ev,sep⟩
  obtain ⟨fd,se,prim⟩ := sourceFieldFiniteSepPrimitive U V sep
  let : IsAlgClosure K L := ⟨inferInstance,inferInstance⟩
  let S := sourceField K U V
  have iu (i : ℕ) : U.coeff i ∈ S :=
    subset_adjoin K _ (Or.inl ⟨i,rfl⟩)
  have iv (i : ℕ) : V.coeff i ∈ S :=
    subset_adjoin K _ (Or.inr ⟨i,rfl⟩)
  have basec := hayesPointUnits gk x hx l
  have base1 : IsCoprime (g.map j) (B1.map (algebraMap K L)) := by
    rw [← gm]
    exact basec.1.map (Polynomial.mapRingHom (algebraMap K L))
  have base2 : IsCoprime (j0.map j) (B2.map (algebraMap K L)) := by
    rw [← jm]
    exact basec.2.1.map (Polynomial.mapRingHom (algebraMap K L))
  have eu' : gk.map (algebraMap K L) ∣ U.map (iterateFrobenius L p e) - U * B1.map (algebraMap K L) := by
    simpa only [B1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using eu
  have ev' : jk.map (algebraMap K L) ∣ V.map (iterateFrobenius L p e) - V * B2.map (algebraMap K L) := by
    simpa only [B2, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C] using ev
  rw [gm] at du cu eu'
  change V.degree < (jk.map (algebraMap K L)).degree at dv
  change IsCoprime (jk.map (algebraMap K L)) V at cv
  rw [jm] at dv cv ev'
  have nrm : Normal K S := sourceNormalOfStable (fun s i => ⟨
    conjugateCoeffsStay p e hc S A g hg B1 U iu s base1 cu du eu' i,
    conjugateCoeffsStay p e hc S A j0 (jetModulusMonic k l) B2 V iv s base2 cv dv ev' i⟩)
  exact ⟨U,V,spec,fd,isGalois_iff.mpr ⟨se,nrm⟩,prim⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra K E]

noncomputable def hayesPrincipalGroup (g : k[X]) (l : ℕ) : Subgroup (mixedBase g l) :=
  ((originUnit _ (jetModulusOrigin k l)).comp (MonoidHom.snd _ _)).ker

theorem mixedLiftIsInjective (j : k →+* E) (g : k[X]) (hg : g.Monic) (l : ℕ) :
    Function.Injective (mixedBaseLift j g l) := by
  intro a b h
  exact Prod.ext (Units.map_injective (residueBaseMapInjective j g hg) (congrArg Prod.fst h))
    (Units.map_injective (residueBaseMapInjective j _ (jetModulusMonic k l)) (congrArg Prod.snd h))

theorem fixedMixedLift [Fintype k] (p e : ℕ) [ExpChar E p] (hc : Fintype.card k = p^e)
    (j : k →+* E) (g : k[X]) (hg : g.Monic) (l : ℕ) (v : mixedOver j g l)
    (hp : mixedOverPrincipal j g l v) (hf : mixedFrob p e hc j g l v = v) :
    ∃ a : hayesPrincipalGroup g l, mixedBaseLift j g l a = v := by
  obtain ⟨b,hb⟩ := fixedResidueUnitLift p e hc j g hg v.1 (congrArg Prod.fst hf)
  obtain ⟨c,hc'⟩ := fixedResidueUnitLift p e hc j _ (jetModulusMonic k l) v.2 (congrArg Prod.snd hf)
  change baseUnitMap j _ c = v.2 at hc'
  have he : originUnit _ (jetModulusOrigin k l) c = 1 := by
    apply Units.map_injective j.injective
    rw [← originUnitBase, hc', map_one]
    exact hp
  exact ⟨⟨(b,c), he⟩, Prod.ext hb hc'⟩

theorem autConstantEmbedding (A : k →+* K) (s : E ≃ₐ[K] E) :
    s.toRingHom.comp ((algebraMap K E).comp A) = (algebraMap K E).comp A :=
  RingHom.ext fun x => s.commutes (A x)

noncomputable def mixedCoeffAction (A : k →+* K) (g : k[X]) (l : ℕ) (s : E ≃ₐ[K] E) :
    mixedOver ((algebraMap K E).comp A) g l →* mixedOver ((algebraMap K E).comp A) g l :=
  (coeffOverUnits _ g s.toRingHom (autConstantEmbedding A s)).prodMap
    (coeffOverUnits _ (jetModulus k l) s.toRingHom (autConstantEmbedding A s))

theorem mixedCoeffActionBase (A : k →+* K) (g : k[X]) (l : ℕ) (s : E ≃ₐ[K] E)
    (a : mixedBase g l) :
    mixedCoeffAction A g l s (mixedBaseLift ((algebraMap K E).comp A) g l a) =
      mixedBaseLift ((algebraMap K E).comp A) g l a :=
  Prod.ext (coeffOverUnitsBase _ _ _ _ _) (coeffOverUnitsBase _ _ _ _ _)

theorem mixedCoeffActionMul (A : k →+* K) (g : k[X]) (l : ℕ) (s t : E ≃ₐ[K] E)
    (a : mixedOver ((algebraMap K E).comp A) g l) :
    mixedCoeffAction A g l (s*t) a = mixedCoeffAction A g l s (mixedCoeffAction A g l t a) :=
  Prod.ext (coeffOverUnitsComp _ _ s.toRingHom t.toRingHom _ _ _ _)
    (coeffOverUnitsComp _ _ s.toRingHom t.toRingHom _ _ _ _)

theorem autDisplacementExists [Fintype k] (p e : ℕ) [ExpChar E p] (hc : Fintype.card k = p^e)
    (A : k →+* K) (g : k[X]) (hg : g.Monic) (l : ℕ)
    (b u : mixedOver ((algebraMap K E).comp A) g l)
    (hp : mixedOverPrincipal _ g l u) (hu : mixedFrob p e hc _ g l u = u*b)
    (hb : ∀ s : E ≃ₐ[K] E, mixedCoeffAction A g l s b = b) (s : E ≃ₐ[K] E) :
    ∃ a : hayesPrincipalGroup g l, mixedCoeffAction A g l s u =
      mixedBaseLift ((algebraMap K E).comp A) g l a * u := by
  let j := (algebraMap K E).comp A
  let F := mixedFrob p e hc j g l
  let T := mixedCoeffAction A g l s
  have hcomm : F (T u) = T (F u) :=
    Prod.ext (coeffOverUnitsFrob p e hc _ _ _ _ _) (coeffOverUnitsFrob p e hc _ _ _ _ _)
  have hf : F (T u / u) = T u / u := by
    calc F (T u / u) = F (T u) / F u := by simp only [div_eq_mul_inv, map_mul, map_inv]
         _ = _ := by rw [hcomm, show F u = u*b from hu, map_mul, show T b = b from hb s,
                          mul_div_mul_right_eq_div]
  have hconst : mixedOverPrincipal j g l (T u / u) := by
    change originUnit _ (mapOriginZero j _ (jetModulusOrigin k l)) ((T u).2 / u.2) = 1
    change originUnit _ (mapOriginZero j _ (jetModulusOrigin k l)) u.2 = 1 at hp
    rw [div_eq_mul_inv, map_mul, map_inv, show (T u).2 = coeffOverUnits _ _ _ _ u.2 from rfl,
      coeffOverUnitsOrigin j _ (jetModulusOrigin k l), hp, map_one, inv_one, mul_one]
  obtain ⟨a, ha⟩ := fixedMixedLift p e hc j g hg l _ hconst hf
  exact ⟨a, (eq_div_iff_mul_eq'.mp ha).symm⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem liftIntermediatePolynomial (S : IntermediateField K L) (P : L[X])
    (h : ∀ i, P.coeff i ∈ S) : ∃ W : S[X], W.map S.val.toRingHom = P := by
  apply (Polynomial.lifts_iff_coeff_lifts P).mpr
  intro i
  exact ⟨⟨P.coeff i,h i⟩, rfl⟩

theorem residueLayerDescends (p e : ℕ) [ExpChar K p] [ExpChar L p]
    (S : IntermediateField K L) (g B : K[X]) (hg : g.Monic) (P : L[X]) (W : S[X])
    (hw : W.map S.val.toRingHom = P)
    (hd : P.degree < (g.map (algebraMap K L)).degree)
    (hu : IsCoprime (g.map (algebraMap K L)) P)
    (he : g.map (algebraMap K L) ∣ P.map (iterateFrobenius L p e)-P*B.map (algebraMap K L)) :
    W.degree < (g.map (algebraMap K S)).degree ∧ IsCoprime (g.map (algebraMap K S)) W ∧
    g.map (algebraMap K S) ∣ W.map (iterateFrobenius S p e)-W*B.map (algebraMap K S) := by
  let v := S.val.toRingHom
  have hv (T : K[X]) : (T.map (algebraMap K S)).map v = T.map (algebraMap K L) := by
    rw [Polynomial.map_map]; rfl
  have hm : (W.map (iterateFrobenius S p e)).map v = P.map (iterateFrobenius L p e) := by
    rw [← hw, Polynomial.map_map, Polynomial.map_map, v.iterateFrobenius_comm]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← hw, degree_map] using hd
  · apply (Polynomial.isCoprime_map v).mp
    rw [hv, show W.map v = P from hw]
    exact hu
  · apply (Polynomial.map_dvd_map v v.injective (hg.map _)).mp
    rw [hv, Polynomial.map_sub, hm, Polynomial.map_mul, show W.map v = P from hw, hv]
    exact he

theorem sourceCoordinateDescends (p e : ℕ) [ExpChar K p] [ExpChar L p]
    (g : K[X]) (hg : g.Monic) (x : K) (l : ℕ) (U V : L[X])
    (h : sourceSpec p e g x l U V) :
    let S := sourceField K U V
    ∃ W Z : S[X], W.map S.val.toRingHom = U ∧ Z.map S.val.toRingHom = V ∧
      sourceSpec p e g x l W Z := by
  let S := sourceField K U V
  obtain ⟨W,hW⟩ := liftIntermediatePolynomial S U (fun i => subset_adjoin K _ (Or.inl ⟨i,rfl⟩))
  obtain ⟨Z,hZ⟩ := liftIntermediatePolynomial S V (fun i => subset_adjoin K _ (Or.inr ⟨i,rfl⟩))
  have hF := residueLayerDescends p e S g (X-C x) hg U W hW h.degF h.unitF (by
    simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h.eqF)
  have hI := residueLayerDescends p e S (jetModulus K l) (1-C x*X) (jetModulusMonic K l)
    V Z hZ h.degI h.unitI (by simpa only [Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using h.eqI)
  refine ⟨W,Z,hW,hZ,⟨hF.1,hI.1,hF.2.1,hI.2.1,?_,?_,?_,?_⟩⟩
  · apply S.val.injective
    change S.val.toRingHom (Z.eval 0) = S.val.toRingHom 1
    rw [map_one]
    rw [← eval_zero_map, hZ, h.origin]
  · simpa only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X] using hF.2.2
  · simpa only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X] using hI.2.2
  · intro i
    refine ⟨IsSeparable.of_algHom K S.val ?_, IsSeparable.of_algHom K S.val ?_⟩
    · change IsSeparable K (S.val.toRingHom (W.coeff i))
      rw [← coeff_map, hW]; exact (h.sep i).1
    · change IsSeparable K (S.val.toRingHom (Z.coeff i))
      rw [← coeff_map, hZ]; exact (h.sep i).2

theorem sourceAutDetermined (U V : L[X]) (W Z : (sourceField K U V)[X])
    (hW : W.map (sourceField K U V).val.toRingHom = U)
    (hZ : Z.map (sourceField K U V).val.toRingHom = V)
    (s t : (sourceField K U V) ≃ₐ[K] (sourceField K U V))
    (hs : ∀ i, s (W.coeff i) = t (W.coeff i))
    (ht : ∀ i, s (Z.coeff i) = t (Z.coeff i)) : s = t := by
  have hv₁ (i : ℕ) : (W.coeff i).val = U.coeff i := by
    exact (coeff_map (p := W) (sourceField K U V).val.toRingHom i).symm.trans (congrArg (fun T : L[X] => T.coeff i) hW)
  have hv₂ (i : ℕ) : (Z.coeff i).val = V.coeff i := by
    exact (coeff_map (p := Z) (sourceField K U V).val.toRingHom i).symm.trans (congrArg (fun T : L[X] => T.coeff i) hZ)
  apply AlgEquiv.ext
  have hst : s.toAlgHom = t.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro y (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · have h0 : (⟨U.coeff i,subset_adjoin K _ (Or.inl ⟨i,rfl⟩)⟩ : sourceField K U V) = W.coeff i := Subtype.ext (hv₁ i).symm
      exact (congrArg s h0).trans ((hs i).trans (congrArg t h0).symm)
    · have h0 : (⟨V.coeff i,subset_adjoin K _ (Or.inr ⟨i,rfl⟩)⟩ : sourceField K U V) = Z.coeff i := Subtype.ext (hv₂ i).symm
      exact (congrArg s h0).trans ((ht i).trans (congrArg t h0).symm)
  exact fun v => DFunLike.congr_fun hst v

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k : Type*} [Field k]

theorem monicReflectSeed (V : k[X]) (m : ℕ) (hd : V.natDegree ≤ m) (h0 : V.coeff 0 = 1) :
    (V.reflect m).Monic ∧ (V.reflect m).natDegree = m := by
  have h : (V.reflect m).natDegree ≤ m := natDegree_reflect_le.trans (max_eq_left hd).le
  have he : (V.reflect m).coeff m = 1 := by rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one m h he,
    natDegree_eq_of_le_of_coeff_ne_zero h (he ▸ one_ne_zero)⟩

theorem principalJetRep (l : ℕ) (u : (AdjoinRoot (jetModulus k l))ˣ)
    (hu : originUnit _ (jetModulusOrigin k l) u = 1) :
    ∃ V : k[X], AdjoinRoot.mk _ V = (u : AdjoinRoot (jetModulus k l)) ∧
      V.natDegree ≤ l ∧ V.coeff 0 = 1 := by
  let h := jetModulus k l
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot h)
  let V := P %ₘ h
  have he : AdjoinRoot.mk h V = (u : AdjoinRoot h) := by
    rw [← hP]; exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
  have hd : V.degree < h.degree := degree_modByMonic_lt _ (jetModulusMonic k l)
  have hor := congrArg (fun v : kˣ => (v : k)) hu
  change AdjoinRoot.lift (RingHom.id k) 0 _ (u : AdjoinRoot h) = 1 at hor
  rw [← he, AdjoinRoot.lift_mk, eval₂_id, ← coeff_zero_eq_eval_zero] at hor
  have hn : V ≠ 0 := by intro z; rw [z, coeff_zero] at hor; exact zero_ne_one hor
  rw [degree_eq_natDegree hn, show h = X^(l+1) from rfl, degree_X_pow] at hd
  exact ⟨V,he, Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hd),hor⟩

theorem exactMixedClassSurjection (g B : k[X]) (hg : g.Monic) (hB : B.Monic)
    (hcop : IsCoprime g B) (l m : ℕ) (hm : g.natDegree+B.natDegree+l ≤ m)
    (a : hayesPrincipalGroup g l) : ∃ P : k[X], P.Monic ∧ P.natDegree = m ∧
      AdjoinRoot.mk g P = (a.val.1 : AdjoinRoot g) ∧
      AdjoinRoot.mk (jetModulus k l) P.reverse = (a.val.2 : AdjoinRoot (jetModulus k l)) ∧
      B ∣ P-1 := by
  obtain ⟨r,hr⟩ := AdjoinRoot.mk_surjective (a.val.1 : AdjoinRoot g)
  obtain ⟨V,hV,hd,h0⟩ := principalJetRep l a.val.2 a.property
  have hl : l ≤ m := by omega
  obtain ⟨hs,hN⟩ := monicReflectSeed V m (hd.trans hl) h0
  obtain ⟨P,hP,hn,hr',hb',hpre⟩ := prefixAndCoprimeResidues g B r 1 (V.reflect m) hg hB hs hcop
    (l := l) (by rw [hN]; exact hm)
  rw [hN] at hn hpre
  refine ⟨P,hP,hn, (AdjoinRoot.mk_eq_mk.mpr hr').trans hr, ?_,hb'⟩
  apply Eq.trans _ hV
  apply AdjoinRoot.mk_eq_mk.mpr
  apply X_pow_dvd_iff.mpr
  intro d hd'
  have hdm : d ≤ m := by omega
  rw [coeff_sub, coeff_reverse, hn, revAt_le hdm, hpre (m-d) (by omega), coeff_reflect,
    revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hdm, sub_self]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra K E]

theorem existsDisplacementHom [Fintype k] (p e : ℕ) [ExpChar E p] (hc : Fintype.card k = p^e)
    (A : k →+* K) (g : k[X]) (hg : g.Monic) (l : ℕ)
    (b u : mixedOver ((algebraMap K E).comp A) g l)
    (hp : mixedOverPrincipal _ g l u) (hu : mixedFrob p e hc _ g l u = u*b)
    (hb : ∀ s : E ≃ₐ[K] E, mixedCoeffAction A g l s b = b) :
    ∃ r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l, ∀ s, mixedCoeffAction A g l s u =
      mixedBaseLift ((algebraMap K E).comp A) g l (r s) * u := by
  classical
  let j := (algebraMap K E).comp A
  have hex := autDisplacementExists p e hc A g hg l b u hp hu hb
  let a : (E ≃ₐ[K] E) → hayesPrincipalGroup g l := fun s => (hex s).choose
  have ha (s : E ≃ₐ[K] E) : mixedCoeffAction A g l s u =
      mixedBaseLift j g l (a s) * u := (hex s).choose_spec
  have hm (s t : E ≃ₐ[K] E) : a (s*t) = a s * a t := by
    apply Subtype.ext
    apply mixedLiftIsInjective j g hg l
    apply mul_right_cancel (b := u)
    change mixedBaseLift j g l (a (s*t)) * u =
      mixedBaseLift j g l ((a s).val * (a t).val) * u
    rw [← ha, mixedCoeffActionMul, ha t, map_mul, mixedCoeffActionBase, ha s, map_mul]
    ac_rfl
  exact ⟨MonoidHom.mk' a hm, ha⟩

theorem coeffFromUnitAction (j : k →+* E) (g : k[X]) (hg : g.Monic)
    (s t : E →+* E) (hs : s.comp j = j) (ht : t.comp j = j)
    (P : E[X]) (hP : P.degree < (g.map j).degree) (u : (AdjoinRoot (g.map j))ˣ)
    (hu : (u : AdjoinRoot (g.map j)) = AdjoinRoot.mk _ P)
    (he : coeffOverUnits j g s hs u = coeffOverUnits j g t ht u) :
    ∀ i, s (P.coeff i) = t (P.coeff i) := by
  have hv := congrArg (fun z : (AdjoinRoot (g.map j))ˣ => (z : AdjoinRoot (g.map j))) he
  change coeffOverRing j g s hs (u : AdjoinRoot (g.map j)) =
    coeffOverRing j g t ht (u : AdjoinRoot (g.map j)) at hv
  rw [hu, coeffOverRingMk, coeffOverRingMk, AdjoinRoot.mk_eq_mk] at hv
  have hr := modByMonic_eq_of_dvd_sub (hg.map j) hv
  rw [(modByMonic_eq_self_iff (hg.map j)).mpr (by rwa [degree_map]),
      (modByMonic_eq_self_iff (hg.map j)).mpr (by rwa [degree_map])] at hr
  exact fun i => by simpa only [coeff_map] using congrArg (fun T : E[X] => T.coeff i) hr

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra K E]

noncomputable def polyResidueUnit (G P : E[X]) (h : IsCoprime G P) : (AdjoinRoot G)ˣ :=
  ((coprimeIffResidueUnit G P).mp h).unit

theorem polyResidueVal (G P : E[X]) (h : IsCoprime G P) :
    (polyResidueUnit G P h : AdjoinRoot G) = AdjoinRoot.mk G P := IsUnit.unit_spec _

theorem residueUnitLangStep [Fintype k] (p e : ℕ) [ExpChar E p] (hc : Fintype.card k = p^e)
    (j : k →+* E) (g : k[X]) (B P : E[X])
    (hB : IsCoprime (g.map j) B) (hP : IsCoprime (g.map j) P)
    (hr : g.map j ∣ P.map (iterateFrobenius E p e)-P*B) :
    finiteResidueFrob p e hc j g (polyResidueUnit _ _ hP) =
      polyResidueUnit _ _ hP * polyResidueUnit _ _ hB := by
  apply Units.ext
  change AdjoinRoot.map _ _ _ _ (polyResidueUnit _ _ hP : AdjoinRoot (g.map j)) =
    (polyResidueUnit _ _ hP : AdjoinRoot (g.map j)) * (polyResidueUnit _ _ hB : AdjoinRoot (g.map j))
  rw [polyResidueVal, polyResidueVal, quotientCoeffMapMk, ← map_mul]
  exact AdjoinRoot.mk_eq_mk.mpr hr

theorem residueUnitConjugateFix (j : k →+* E) (g : k[X]) (P : E[X])
    (hP : IsCoprime (g.map j) P) (s : E →+* E) (hs : s.comp j = j) (hf : P.map s = P) :
    coeffOverUnits j g s hs (polyResidueUnit _ _ hP) = polyResidueUnit _ _ hP := by
  apply Units.ext
  change coeffOverRing j g s hs (polyResidueUnit _ _ hP : AdjoinRoot (g.map j)) = _
  rw [polyResidueVal, coeffOverRingMk, hf]

theorem sourceTranslations [Fintype k] (p e : ℕ) [ExpChar E p] (hc : Fintype.card k = p^e)
    (A : k →+* K) (g : k[X]) (hg : g.Monic) (x : K) (hx : (g.map A).eval x ≠ 0)
    (l : ℕ) (U V : E[X]) (spec : sourceSpec p e (g.map A) x l U V) :
    let j := (algebraMap K E).comp A
    ∃ u : mixedOver j g l, (u.1 : AdjoinRoot (g.map j)) = AdjoinRoot.mk _ U ∧
      (u.2 : AdjoinRoot ((jetModulus k l).map j)) = AdjoinRoot.mk _ V ∧
      ∃ r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l, ∀ s,
        mixedCoeffAction A g l s u = mixedBaseLift j g l (r s) * u := by
  let j := (algebraMap K E).comp A
  let f := algebraMap K E
  let h := jetModulus k l
  let Bu : E[X] := X-C (f x)
  let Bv : E[X] := 1-C (f x)*X
  have gm : (g.map A).map f = g.map j := Polynomial.map_map _ _ _
  have jm : (jetModulus K l).map f = h.map j := by simp only [h,jetModulus,Polynomial.map_pow,Polynomial.map_X]
  have gval : (g.map j).eval (f x) ≠ 0 := by
    rw [← gm, Polynomial.eval_map_apply]
    exact (map_ne_zero f).mpr hx
  obtain ⟨hgB,hjB,_⟩ := hayesPointUnits (g.map j) (f x) gval l
  have hjEq : jetModulus E l = h.map j := by simp only [h,jetModulus,Polynomial.map_pow,Polynomial.map_X]
  rw [hjEq] at hjB
  have hU := spec.unitF
  have hV := spec.unitI
  rw [gm] at hU
  rw [jm] at hV
  let u : mixedOver j g l := (polyResidueUnit _ _ hU, polyResidueUnit _ _ hV)
  let b : mixedOver j g l := (polyResidueUnit _ Bu hgB, polyResidueUnit _ Bv hjB)
  have hp : mixedOverPrincipal j g l u := by
    apply Units.ext
    change AdjoinRoot.lift (RingHom.id E) 0 _ (polyResidueUnit _ _ hV : AdjoinRoot (h.map j)) = 1
    rw [polyResidueVal, AdjoinRoot.lift_mk, eval₂_id, spec.origin]
  have heF := spec.eqF
  have heI := spec.eqI
  rw [gm] at heF
  rw [jm] at heI
  have he : mixedFrob p e hc j g l u = u*b :=
    Prod.ext (residueUnitLangStep p e hc j g Bu U hgB hU heF)
      (residueUnitLangStep p e hc j h Bv V hjB hV heI)
  have hb (s : E ≃ₐ[K] E) : mixedCoeffAction A g l s b = b := by
    have fix : s.toRingHom (f x) = f x := s.commutes x
    apply Prod.ext
    · refine residueUnitConjugateFix j g Bu hgB s.toRingHom (autConstantEmbedding A s) ?_
      simp only [Bu,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,fix]
    · refine residueUnitConjugateFix j h Bv hjB s.toRingHom (autConstantEmbedding A s) ?_
      simp only [Bv,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
        Polynomial.map_X,Polynomial.map_C,fix]
  exact ⟨u, polyResidueVal _ _ hU, polyResidueVal _ _ hV, existsDisplacementHom p e hc A g hg l b u hp he hb⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
variable {k K L : Type*} [Field k] [Field K] [Field L] [Fintype k] [Algebra K L]

theorem faithfulSourceTranslations (p e : ℕ) [ExpChar K p] [ExpChar L p] (hc : Fintype.card k = p^e)
    (A : k →+* K) (g : k[X]) (hg : g.Monic) (x : K) (hx : (g.map A).eval x ≠ 0)
    (l : ℕ) (U V : L[X]) (spec : sourceSpec p e (g.map A) x l U V) :
    let S := sourceField K U V
    let j := (algebraMap K S).comp A
    ∃ (W Z : S[X]) (u : mixedOver j g l) (r : (S ≃ₐ[K] S) →* hayesPrincipalGroup g l),
      W.map S.val.toRingHom = U ∧ Z.map S.val.toRingHom = V ∧
      (u.1 : AdjoinRoot (g.map j)) = AdjoinRoot.mk _ W ∧
      (u.2 : AdjoinRoot ((jetModulus k l).map j)) = AdjoinRoot.mk _ Z ∧
      Function.Injective r ∧ ∀ s, mixedCoeffAction A g l s u = mixedBaseLift j g l (r s) * u := by
  let S := sourceField K U V
  let j := (algebraMap K S).comp A
  obtain ⟨W,Z,hW,hZ,hs⟩ := sourceCoordinateDescends p e (g.map A) (hg.map A) x l U V spec
  obtain ⟨u,hw,hz,r,hr⟩ := sourceTranslations p e hc A g hg x hx l W Z hs
  refine ⟨W,Z,u,r,hW,hZ,hw,hz,?_,hr⟩
  have degF : W.degree < (g.map j).degree := by simpa only [degree_map] using hs.degF
  have degI : Z.degree < ((jetModulus k l).map j).degree := by
    simpa only [jetModulus, Polynomial.map_pow, Polynomial.map_X, degree_X_pow] using hs.degI
  intro s t he
  have hsame : mixedCoeffAction A g l s u = mixedCoeffAction A g l t u := by rw [hr,hr,he]
  apply sourceAutDetermined U V W Z hW hZ s t
  · exact coeffFromUnitAction j g hg s.toRingHom t.toRingHom _ _ W degF u.1 hw (congrArg Prod.fst hsame)
  · exact coeffFromUnitAction j _ (jetModulusMonic k l) s.toRingHom t.toRingHom _ _
      Z degI u.2 hz (congrArg Prod.snd hsame)

theorem hayesGaloisEmbedding [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (p e : ℕ) [ExpChar K p] [ExpChar L p] (hc : Fintype.card k = p^e)
    (A : k →+* K) (g : k[X]) (hg : g.Monic) (x : K) (hx : (g.map A).eval x ≠ 0) (l : ℕ) :
    ∃ U V : L[X], sourceSpec p e (g.map A) x l U V ∧
      FiniteDimensional K (sourceField K U V) ∧ IsGalois K (sourceField K U V) ∧
      ∃ r : (sourceField K U V ≃ₐ[K] sourceField K U V) →* hayesPrincipalGroup g l,
        Function.Injective r := by
  obtain ⟨U,V,h,fd,gal,_⟩ := hayesSourceGalois (L := L) p e hc A g hg x hx l
  obtain ⟨_,_,_,r,_,_,_,_,hi,_⟩ := faithfulSourceTranslations p e hc A g hg x hx l U V h
  exact ⟨U,V,h,fd,gal,r,hi⟩

end GoldbachDesk.Hayes

end
