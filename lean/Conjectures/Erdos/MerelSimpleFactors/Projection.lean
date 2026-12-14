import Mathlib
import Conjectures.Erdos.MerelSimpleFactors.Relation

/- We work over the algebraic closure for the retraction and only then
   express the resulting endomorphism on points over the original field.
   The maps in the final quantifiers come from the pullback universal
   property. Positive dimension and surjectivity of multiplication
   rule out both degenerate endomorphisms. -/

section

/- The T1 fibre argument is adapted from
   Conjectures.Erdos.MerelEndomorphismRank.IntegralDim, and the field
   base-change setup from Conjectures.Erdos.MerelProjectorBaseChange,
   goldbach-proofs contributors, Apache 2.0. The height equality uses
   specialization lifting under a closed map. -/

namespace Mgp
open AlgebraicGeometry CategoryTheory

private lemma integral_base {X Y Z : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f]
    (g : Z ⟶ Y) : IsIntegralHom (Limits.pullback.snd f g) := by
  exact MorphismProperty.of_isPullback (P := @IsIntegralHom)
    (IsPullback.of_hasPullback f g) ‹IsIntegralHom f›

private lemma fiber_t1 {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f] (y : Y) :
    T1Space (f ⁻¹' {y}) := by
  have : IsIntegralHom (f.fiberToSpecResidueField y) := by
    exact integral_base f (Y.fromSpecResidueField y)
  let A := Γ(f.fiber y, ⊤)
  let e := Scheme.isoSpec (f.fiber y)
  obtain ⟨a, ha⟩ := Spec.map_surjective (e.inv ≫ f.fiberToSpecResidueField y)
  have hai : a.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, ha]
    infer_instance
  have : T1Space (Spec A) := by
    change T1Space (PrimeSpectrum A)
    constructor
    intro x
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap a.hom hai x.asIdeal
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (PrimeSpectrum.comap a.hom x)).mp
        (show IsClosed ({PrimeSpectrum.comap a.hom x} : Set (PrimeSpectrum (Y.residueField y)))
          from isClosed_singleton))
  have : T1Space (f.fiber y) := e.hom.homeomorph.symm.t1Space
  exact (f.fiberHomeo y).t1Space

theorem dim_integral_surjective {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  let _ : PartialOrder X := specializationOrder X
  let _ : PartialOrder Y := specializationOrder Y
  have hmono : StrictMono f := by
    intro x y h
    refine lt_of_le_of_ne (f.continuous.specialization_monotone h.le) ?_
    intro he
    have : T1Space (f ⁻¹' {f y}) := fiber_t1 f (f y)
    have hc : (⟨y, rfl⟩ : ↥(f ⁻¹' {f y})) ⤳ (⟨x, he⟩ : ↥(f ⁻¹' {f y})) :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp h.le
    exact h.ne' (congrArg Subtype.val hc.eq)
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  have lift : ∀ x : X, ∀ y : Y, y < f x → ∃ z : X, z < x ∧ f z = y := by
    intro x y hy
    obtain ⟨z,hz,hf⟩ := f.isClosedMap.specializingMap (a := x) (b := y) hy.le
    exact ⟨z,lt_of_le_of_ne hz (fun h => hy.ne (hf.symm.trans (congrArg f h))),hf⟩
  rw [Order.krullDim_eq_iSup_height, Order.krullDim_eq_iSup_height]
  apply le_antisymm
  · exact iSup_le fun x => le_iSup_of_le (f x)
      (WithBot.coe_mono (Order.height_le_height_apply_of_strictMono f hmono x))
  · refine iSup_le fun y => ?_
    obtain ⟨x,rfl⟩ := f.surjective y
    exact le_iSup_of_le x (WithBot.coe_mono (Order.height_eq_of_strictMono f hmono lift x).ge)

theorem dim_change_algebraic {k K : Type} [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] {X : Over (Spec (CommRingCat.of k))} :
    topologicalKrullDim (Limits.pullback X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{0}) =
      topologicalKrullDim X.left := by
  let h := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : Surjective h := by
    rw [surjective_iff]
    exact fun _ => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩
  have : IsIntegralHom h := by
    unfold h
    rw [IsIntegralHom.SpecMap_iff]
    exact fun x => Algebra.IsIntegral.isIntegral x
  exact dim_integral_surjective (Limits.pullback.fst X.hom h)

theorem dim_change {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (g : ℕ) (_hg : 1 ≤ g) (hx : topologicalKrullDim X.left = g) :
    topologicalKrullDim (Limits.pullback X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) : Scheme.{0}) = g :=
  (dim_change_algebraic (K := AlgebraicClosure k) (X := X)).trans hx

end Mgp

end

section

/- Adapted from Conjectures.Erdos.MerelMulEtale (the private affine
   lifting argument) and Conjectures.Erdos.MerelProjectorImage
   (GeoMul.mulSurjective), goldbach-proofs contributors, Apache 2.0.
   We work over a characteristic zero field and use properness directly
   to close the image, without passing through finiteness. -/

namespace Mgp

section
open AlgebraicGeometry CategoryTheory

namespace GeoMul

private noncomputable abbrev Pt (K : Type) [Field K] (R : Type) [CommRing R] [Algebra K R] :
    Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

variable {K : Type} [Field K] {A R : Type} [CommRing A] [CommRing R]
  [Algebra K A] [Algebra K R] {X : Over (Spec (.of K))}

private noncomputable def ind (φ : A →ₐ[K] R) : Pt K R ⟶ Pt K A :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : K →+* R => Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap)

variable [G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X)]

private def Natural (X : Over (Spec (.of K))) [∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X)] : Prop :=
  ∀ (Y Z : Over (Spec (.of K))) (f : Y ⟶ Z) (u v : Z ⟶ X), f ≫ (u + v) = f ≫ u + f ≫ v

private noncomputable def pre (hN : Natural X) {Y Z : Over (Spec (.of K))} (f : Y ⟶ Z) :
    (Z ⟶ X) →+ (Y ⟶ X) :=
  AddMonoidHom.mk' (fun u => f ≫ u) (hN Y Z f)

end GeoMul
end

section
open AlgebraicGeometry CategoryTheory
namespace GeoMul

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  [Algebra K A] [Algebra K B] [Algebra K R]

private noncomputable def E (e : Pt K A ⟶ X) (φ : A →ₐ[K] R) := ind φ ≫ e

private lemma indcomp (p : B →ₐ[K] R) (u : A →ₐ[K] B) : ind (p.comp u) = ind p ≫ ind u := by
  ext1
  exact Spec.map_comp (CommRingCat.ofHom u.toRingHom) (CommRingCat.ofHom p.toRingHom)

private lemma Ecomp (e : Pt K A ⟶ X) (p : B →ₐ[K] R) (u : A →ₐ[K] B) :
    ind p ≫ E e u = E e (p.comp u) := by
  rw [E, E, ← Category.assoc, ← indcomp]

private lemma Einj (e : Pt K A ⟶ X) [IsOpenImmersion e.left] :
    Function.Injective (E (R := R) e) := by
  intro a b h
  have ht := congrArg (fun f : Pt K R ⟶ X => f.left) h
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ e.left =
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫ e.left at ht
  have u := Spec.map_injective ((cancel_mono e.left).mp ht)
  exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom u)

private lemma factor (e : Pt K A ⟶ X) [IsOpenImmersion e.left] (z : Pt K R ⟶ X)
    (h : Set.range z.left ⊆ Set.range e.left) : ∃ x : A →ₐ[K] R, E e x = z := by
  let q := IsOpenImmersion.lift e.left z.left h
  have hq : q ≫ e.left = z.left := IsOpenImmersion.lift_fac _ _ _
  have hw : q ≫ (Pt K A).hom = (Pt K R).hom := by
    rw [← Over.w e, ← Category.assoc, hq, Over.w]
  let u : A →ₐ[K] R := {
    toRingHom := (Spec.preimage q).hom
    commutes' := by
      intro a
      have ht : CommRingCat.ofHom (algebraMap K A) ≫ Spec.preimage q =
          CommRingCat.ofHom (algebraMap K R) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage]
        exact hw
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ht) a }
  refine ⟨u, ?_⟩
  ext1
  change Spec.map (Spec.preimage q) ≫ e.left = z.left
  rw [Spec.map_preimage, hq]

private lemma liftNil (e : Pt K A ⟶ X) [IsOpenImmersion e.left]
    (t : B →ₐ[K] R) (hs : Function.Surjective t)
    (hk : IsNilpotent (RingHom.ker t.toRingHom))
    (z : Pt K B ⟶ X) (o : A →ₐ[K] R) (ho : ind t ≫ z = E e o) :
    ∃ w : A →ₐ[K] B, E e w = z := by
  apply factor
  have surj : Function.Surjective (ind t).left := by
    change Function.Surjective (PrimeSpectrum.comap t.toRingHom)
    apply Set.range_eq_univ.mp
    rw [range_comap_of_surjective R t.toRingHom hs, PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro x hx
    obtain ⟨n, hh⟩ := hk
    apply show IsNilpotent x → x ∈ (nilradical B : Set B) from fun h => h
    refine ⟨n, ?_⟩
    have hx' := Ideal.pow_mem_pow hx n
    rwa [hh, Ideal.zero_eq_bot, Ideal.mem_bot] at hx'
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := surj a
  use (ind o).left b
  exact congrArg (fun f : Pt K R ⟶ X => f.left b) ho.symm

variable [G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X)]

private lemma zeroChart (hN : Natural X) (R : Type) [CommRing R] [Algebra K R] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (e : Pt K A ⟶ X)
      (_ : IsOpenImmersion e.left) (o : A →ₐ[K] R), E e o = 0 := by
  let z := (0 : Pt K K ⟶ X)
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := X.left) (x := z.left (IsLocalRing.closedPoint K)) (U := ⊤) (by trivial)
  let A := Γ(X.left, U)
  let φ := Spec.preimage (hU.fromSpec ≫ X.hom)
  let : Algebra K A := φ.hom.toAlgebra
  let e : Pt K A ⟶ X := Over.homMk hU.fromSpec (Spec.map_preimage _).symm
  have hi : IsOpenImmersion e.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  obtain ⟨oK, hoK⟩ := factor e z (by
    rintro _ ⟨y, rfl⟩
    have he : y = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [he]
    change _ ∈ Set.range hU.fromSpec
    rw [hU.range_fromSpec]
    exact hx)
  refine ⟨A, inferInstance, inferInstance, e, hi, (Algebra.ofId K R).comp oK, ?_⟩
  rw [← Ecomp, hoK]
  exact map_zero (pre hN (ind (Algebra.ofId K R)))

end GeoMul
end

section
private lemma sqAlg {K R A : Type} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] (I : Ideal R) (hI : I^2 = ⊥)
    (x y o : A →ₐ[K] R) (hx : ∀ a, x a - o a ∈ I) (hy : ∀ a, y a - o a ∈ I) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (u v : A →ₐ[K] B) (p q t δ : B →ₐ[K] R),
      p.comp u = x ∧ p.comp v = o ∧ q.comp u = o ∧ q.comp v = y ∧
      t.comp u = o ∧ t.comp v = o ∧
      (∀ b, δ b = p b + q b - t b) ∧ Function.Surjective t ∧
      IsNilpotent (RingHom.ker t.toRingHom) := by
  have sq {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
    have h := Ideal.mul_mem_mul ha hb
    rwa [← pow_two, hI, Ideal.mem_bot] at h
  have ma {a b c d : R} (h : a - c ∈ I) (h' : b - d ∈ I) :
      a + b - (c + d) ∈ I := by
    rw [add_sub_add_comm]
    exact I.add_mem h h'
  have mm {a b c d : R} (h : a - c ∈ I) (h' : b - d ∈ I) :
      a * b - c * d ∈ I := by
    rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
    exact I.add_mem (I.mul_mem_right b h) (I.mul_mem_left c h')
  have same (a : R) : a - a ∈ I := by rw [sub_self]; exact I.zero_mem
  let S : Set (R × R × R) := {a | a.1 - a.2.2 ∈ I ∧ a.2.1 - a.2.2 ∈ I}
  let P := Subsemigroup.mk S (fun ha hb => ⟨mm ha.1 hb.1, mm ha.2 hb.2⟩)
  let U := Submonoid.mk P ⟨same 1, same 1⟩
  let V := Subsemiring.mk U (fun ha hb => ⟨ma ha.1 hb.1, ma ha.2 hb.2⟩) ⟨same 0, same 0⟩
  let B : Subalgebra K (R × R × R) :=
    Subalgebra.mk V (fun c => ⟨same (algebraMap K R c), same (algebraMap K R c)⟩)
  let u : A →ₐ[K] B := (x.prod (o.prod o)).codRestrict B fun a => ⟨hx a, same (o a)⟩
  let v : A →ₐ[K] B := (o.prod (y.prod o)).codRestrict B fun a => ⟨same (o a), hy a⟩
  let p : B →ₐ[K] R := (AlgHom.fst K R (R × R)).comp B.val
  let r : B →ₐ[K] R × R := (AlgHom.snd K R (R × R)).comp B.val
  let q : B →ₐ[K] R := (AlgHom.fst K R R).comp r
  let t : B →ₐ[K] R := (AlgHom.snd K R R).comp r
  have hp (a : B) : p a - t a ∈ I := a.property.1
  have hq (a : B) : q a - t a ∈ I := a.property.2
  let δ : B →ₐ[K] R := {
    toFun := fun a => p a + q a - t a
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intro a b; rw [map_add, map_add, map_add]; ring
    map_mul' := by
      intro a b
      rw [map_mul, map_mul, map_mul]
      calc
        _ = (p a + q a - t a) * (p b + q b - t b) -
            ((p a - t a) * (q b - t b) + (q a - t a) * (p b - t b)) := by ring
        _ = _ := by rw [sq (hp a) (hq b), sq (hq a) (hp b), add_zero, sub_zero]
    commutes' := by intro k; rw [p.commutes, q.commutes, t.commutes, add_sub_cancel_right] }
  refine ⟨B, inferInstance, inferInstance, u, v, p, q, t, δ,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
    fun a => ⟨⟨(a,a,a), same a, same a⟩, rfl⟩, 2, ?_⟩
  rw [pow_two]
  apply le_bot_iff.mp
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change t a = 0 at ha
  change t b = 0 at hb
  have hp' (z : B) (hz : t z = 0) : p z ∈ I := by simpa only [hz, sub_zero] using hp z
  have hq' (z : B) (hz : t z = 0) : q z ∈ I := by simpa only [hz, sub_zero] using hq z
  rw [Ideal.mem_bot]
  apply Subtype.ext
  exact Prod.ext (sq (hp' a ha) (hp' b hb))
    (Prod.ext (sq (hq' a ha) (hq' b hb)) (by change t a * t b = 0; rw [ha, zero_mul]))

private lemma sqDiv {K R A : Type} [Field K] [CharZero K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] (I : Ideal R) (hI : I^2 = ⊥)
    (x o : A →ₐ[K] R) (hx : ∀ a, x a - o a ∈ I) (n : ℕ) (hn : 1 ≤ n) :
    ∃ y : A →ₐ[K] R, (∀ a, y a - o a ∈ I) ∧
      (∀ a, (n:R) * (y a - o a) = x a - o a) := by
  let k := algebraMap K R ((n : K)⁻¹)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hnk : (n : R) * k = 1 := by
    simpa only [k, map_mul, map_natCast, map_one] using
      congrArg (algebraMap K R) (mul_inv_cancel₀ hnK)
  have sq (a b : A) : (x a - o a) * (x b - o b) = 0 := by
    have h := Ideal.mul_mem_mul (hx a) (hx b)
    rwa [← pow_two, hI, Ideal.mem_bot] at h
  let y : A →ₐ[K] R := {
    toFun := fun a => o a + k * (x a - o a)
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intro a b; rw [map_add, map_add]; ring
    map_mul' := by
      intro a b
      rw [map_mul, map_mul]
      calc
        _ = (o a + k * (x a - o a)) * (o b + k * (x b - o b)) +
            (k - k^2) * ((x a - o a) * (x b - o b)) := by ring
        _ = _ := by rw [sq, mul_zero, add_zero]
    commutes' := by intro c; rw [o.commutes, x.commutes, sub_self, mul_zero, add_zero] }
  have diff (a : A) : y a - o a = k * (x a - o a) :=
    sub_eq_iff_eq_add.mpr (add_comm (o a) (k * (x a - o a)))
  refine ⟨y, fun a => ?_, fun a => ?_⟩
  · rw [diff]
    exact I.mul_mem_left k (hx a)
  · rw [diff, ← mul_assoc, hnk, one_mul]
end

section
open AlgebraicGeometry CategoryTheory
namespace GeoMul

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  [Algebra K A] [Algebra K B] [Algebra K R]

variable [G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X)]

private lemma Eadd (hN : Natural X) (e : Pt K A ⟶ X) [IsOpenImmersion e.left]
    (I : Ideal R) (hI : I ^ 2 = ⊥)
    (x y o : A →ₐ[K] R) (ho : E e o = 0)
    (hx : ∀ a, x a - o a ∈ I) (hy : ∀ a, y a - o a ∈ I) :
    ∃ w : A →ₐ[K] R, E e w = E e x + E e y ∧ ∀ a, w a = x a + y a - o a := by
  obtain ⟨B, _, _, u, v, p, q, t, δ, hpu, hpv, hqu, hqv, htu, htv, hδ, hs, hk⟩ :=
    sqAlg I hI x y o hx hy
  unfold Natural at hN
  obtain ⟨r, hr⟩ := liftNil e t hs hk (E e u + E e v) o (by
    rw [hN, Ecomp, Ecomp, htu, htv, ho, zero_add])
  have pr : p.comp r = x := Einj e (by
    rw [← Ecomp, hr, hN, Ecomp, Ecomp, hpu, hpv, ho, add_zero])
  have qr : q.comp r = y := Einj e (by
    rw [← Ecomp, hr, hN, Ecomp, Ecomp, hqu, hqv, ho, zero_add])
  have tr : t.comp r = o := Einj e (by
    rw [← Ecomp, hr, hN, Ecomp, Ecomp, htu, htv, ho, zero_add])
  have du : δ.comp u = x := by
    ext a
    rw [AlgHom.comp_apply, hδ]
    change (p.comp u) a + (q.comp u) a - (t.comp u) a = _
    rw [hpu, hqu, htu, add_sub_cancel_right]
  have dv : δ.comp v = y := by
    ext a
    rw [AlgHom.comp_apply, hδ]
    change (p.comp v) a + (q.comp v) a - (t.comp v) a = _
    rw [hpv, hqv, htv, add_sub_cancel_left]
  refine ⟨δ.comp r, ?_, fun a => ?_⟩
  · rw [← Ecomp, hr, hN, Ecomp, Ecomp, du, dv]
  · rw [AlgHom.comp_apply, hδ]
    change (p.comp r) a + (q.comp r) a - (t.comp r) a = _
    rw [pr, qr, tr]

private lemma Epow (hN : Natural X) (e : Pt K A ⟶ X) [IsOpenImmersion e.left]
    (I : Ideal R) (hI : I ^ 2 = ⊥) (x o : A →ₐ[K] R) (ho : E e o = 0)
    (hx : ∀ a, x a - o a ∈ I) (n : ℕ) :
    ∃ w : A →ₐ[K] R, E e w = n • E e x ∧ ∀ a, w a - o a = (n : R) * (x a - o a) := by
  induction n with
  | zero =>
    refine ⟨o, by rw [zero_smul, ho], fun a => ?_⟩
    rw [Nat.cast_zero, zero_mul, sub_self]
  | succ n ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨z, hz, h⟩ := Eadd hN e I hI y x o ho (fun a => by
      rw [he]; exact I.mul_mem_left _ (hx a)) hx
    refine ⟨z, by rw [hz, hy, succ_nsmul], fun a => ?_⟩
    rw [h, Nat.cast_succ, add_mul, one_mul, ← he]
    ring

end GeoMul
end

section
open AlgebraicGeometry CategoryTheory
namespace GeoMul

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  [Algebra K A] [Algebra K B] [Algebra K R]

variable [G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X)]

private lemma zeroFiber (hN : Natural X) (e : Pt K A ⟶ X) [IsOpenImmersion e.left]
    (I : Ideal R) (hI : I ^ 2 = ⊥) (o : A →ₐ[K] R) (ho : E e o = 0)
    (x : Pt K R ⟶ X) (hx : ind (Ideal.Quotient.mkₐ K I) ≫ x = 0) :
    ∃ z : A →ₐ[K] R, E e z = x ∧ ∀ a, z a - o a ∈ I := by
  let π := Ideal.Quotient.mkₐ K I
  have hk : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [show RingHom.ker π.toRingHom = I from Ideal.Quotient.mkₐ_ker K I, hI]
    rfl
  have hz : ind π ≫ x = E e (π.comp o) := by
    rw [← Ecomp, ho, hx]
    exact (map_zero (pre hN (ind π))).symm
  obtain ⟨z, he⟩ := liftNil e π (Ideal.Quotient.mkₐ_surjective K I) hk x (π.comp o) hz
  have hq : π.comp z = π.comp o := Einj e (by rw [← Ecomp, he, hz])
  exact ⟨z, he, fun a => Ideal.Quotient.eq.mp (DFunLike.congr_fun hq a)⟩

private lemma uniqueRoot [CharZero K] (hN : Natural X) (n : ℕ) (hn : 1 ≤ n)
    (R : Type) [CommRing R] [Algebra K R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (x : Pt K R ⟶ X) (hx : ind (Ideal.Quotient.mkₐ K I) ≫ x = 0) :
    ∃! z : Pt K R ⟶ X, ind (Ideal.Quotient.mkₐ K I) ≫ z = 0 ∧ n • z = x := by
  obtain ⟨A, _, _, e, _, o, ho⟩ := zeroChart hN R
  obtain ⟨u, he, hu⟩ := zeroFiber hN e I hI o ho x hx
  obtain ⟨v, hv, hd⟩ := sqDiv I hI u o hu n hn
  have hq : (Ideal.Quotient.mkₐ K I).comp v = (Ideal.Quotient.mkₐ K I).comp o := by
    ext a
    exact Ideal.Quotient.eq.mpr (hv a)
  refine ⟨E e v, ⟨?_, ?_⟩, ?_⟩
  · rw [Ecomp, hq, ← Ecomp, ho]
    exact map_zero (pre hN _)
  · obtain ⟨w, hw, hf⟩ := Epow hN e I hI v o ho hv n
    have h : w = u := by
      ext a
      exact sub_left_inj.mp ((hf a).trans (hd a))
    rw [← hw, h, he]
  · rintro z ⟨h0, hz⟩
    obtain ⟨v', hv', hm⟩ := zeroFiber hN e I hI o ho z h0
    obtain ⟨w, hw, hf⟩ := Epow hN e I hI v' o ho hm n
    have he' : w = u := Einj e (by rw [hw, hv', hz, he])
    have hnK : IsUnit (n : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
    have hnR : IsUnit (n : R) := by
      simpa only [map_natCast] using hnK.map (algebraMap K R)
    have hh : v' = v := by
      ext a
      apply (sub_left_inj (a := o a)).mp
      apply hnR.mul_right_inj.mp
      rw [← hf, hd, he']
    rw [← hv', hh]

end GeoMul
end

section
open CategoryTheory AlgebraicGeometry

private lemma sqLift {K : Type} [Field K] {A : CommRingCat} (α : CommRingCat.of K ⟶ A)
    [Smooth (Spec.map α)] {R : Type} [CommRing R] [Algebra K R]
    (I : Ideal R) (hI : I ^ 2 = ⊥) (x : Spec (.of (R ⧸ I)) ⟶ Spec A)
    (hx : x ≫ Spec.map α = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    ∃ z : Spec (.of R) ⟶ Spec A,
      z ≫ Spec.map α = Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z = x := by
  let : Algebra K A := α.hom.toAlgebra
  have hs : RingHom.Smooth α.hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance
  have : Algebra.Smooth K A := hs.toAlgebra
  have he : α ≫ Spec.preimage x = CommRingCat.ofHom (algebraMap K R) ≫
      CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hx]
  let f : A →ₐ[K] R ⧸ I := {
    toRingHom := (Spec.preimage x).hom
    commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) r }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ f
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ?_, ?_⟩
  · rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact g.commutes r
  · have h : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
        Spec.preimage x := by
      apply CommRingCat.hom_ext
      exact congrArg AlgHom.toRingHom hg
    rw [← Spec.map_comp, h, Spec.map_preimage]
end

section
open CategoryTheory AlgebraicGeometry

private lemma sqRing {A B : CommRingCat.{0}} (g : A ⟶ B) (hfp : g.hom.FinitePresentation)
    (h : ∀ (R : Type) [CommRing R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ (x : Spec (.of (R ⧸ I)) ⟶ Spec B) (y : Spec (.of R) ⟶ Spec A),
      x ≫ Spec.map g = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y →
      ∃! z : Spec (.of R) ⟶ Spec B,
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z = x ∧
        z ≫ Spec.map g = y) : g.hom.Etale := by
  let := g.hom.toAlgebra
  change Algebra.Etale A B
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, hfp⟩
  intro R instR algR I hI
  rw [Function.bijective_iff_existsUnique]
  intro φ
  have hsq : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map g =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact φ.commutes a
  obtain ⟨z, ⟨hz, hc⟩, hu⟩ := h R I hI _ _ hsq
  have hz' : Spec.preimage z ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
      CommRingCat.ofHom φ.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hz]
  have hc' : g ≫ Spec.preimage z = CommRingCat.ofHom (algebraMap A R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hc]
  let ψ : B →ₐ[A] R := {
    toRingHom := (Spec.preimage z).hom
    commutes' := fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc') a }
  refine ⟨ψ, AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom hz'), ?_⟩
  intro w hw
  have he : Spec.map (CommRingCat.ofHom w.toRingHom) = z := by
    apply hu
    constructor
    · rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact congrArg AlgHom.toRingHom hw
    · rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact w.commutes a
  apply AlgHom.toRingHom_injective
  change w.toRingHom = (Spec.preimage z).hom
  rw [← he, Spec.preimage_map, CommRingCat.hom_ofHom]
end

section
open CategoryTheory AlgebraicGeometry

private lemma sqRange {R : Type} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    {X Z : Scheme.{0}} (i : Z ⟶ X) (z : Spec (.of R) ⟶ X)
    (x : Spec (.of (R ⧸ I)) ⟶ Z)
    (h : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z = x ≫ i) :
    Set.range z ⊆ Set.range i := by
  have hnil : I ≤ nilradical R := by
    intro r hr
    have hr2 := Ideal.pow_mem_pow hr 2
    rw [hI] at hr2
    exact ⟨2, hr2⟩
  have hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hnil).surjective
  rintro _ ⟨p, rfl⟩
  obtain ⟨u, hu⟩ := hsurj p
  refine ⟨x u, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
  exact congrArg z hu

private lemma sqFP {K : Type} [Field K] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (k : Y ⟶ Spec (.of K)) [Smooth (f ≫ k)] [Smooth k]
    {A B : CommRingCat.{0}} (g : A ⟶ B) (i : Spec B ⟶ X) (j : Spec A ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] (h : Spec.map g ≫ j = i ≫ f) :
    g.hom.FinitePresentation := by
  let a := Spec.preimage (j ≫ k)
  have ha : Spec.map a = j ≫ k := Spec.map_preimage _
  apply RingHom.FinitePresentation.of_comp_finiteType a.hom
  · rw [← CommRingCat.hom_comp]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp
    rw [Spec.map_comp, ha, ← Category.assoc, h, Category.assoc]
    infer_instance
  · apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [ha]
    infer_instance

private lemma sqCriterion {K : Type} [Field K] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (k : Y ⟶ Spec (.of K)) [Smooth (f ≫ k)] [Smooth k]
    (corr : ∀ (R : Type) [CommRing R] [Algebra K R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ (x : Spec (.of R) ⟶ X) (y : Spec (.of R) ⟶ Y),
      x ≫ f ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      y ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y →
      ∃! z : Spec (.of R) ⟶ X,
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ x ∧ z ≫ f = y) : Etale f := by
  constructor
  intro U hU V hV e
  let i := hV.fromSpec
  let j := hU.fromSpec
  let g := f.appLE U V e
  have h : Spec.map g ≫ j = i ≫ f := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e
  refine sqRing g (sqFP f k g i j h) ?_
  intro R instR I hI x y hxy
  let α := Spec.preimage (i ≫ f ≫ k)
  have ha : Spec.map α = i ≫ f ≫ k := Spec.map_preimage _
  have : Smooth (Spec.map α) := by rw [ha]; infer_instance
  let : Algebra K R := (Spec.preimage (y ≫ j ≫ k)).hom.toAlgebra
  have hy : y ≫ j ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
    (Spec.map_preimage _).symm
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hxy' : x ≫ i ≫ f = q ≫ y ≫ j := by
    rw [← h, ← Category.assoc, hxy, Category.assoc]
  have hx : x ≫ Spec.map α = q ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [ha, ← Category.assoc i, ← Category.assoc, hxy', Category.assoc, Category.assoc, hy]
  obtain ⟨u, hu, hux⟩ := sqLift α I hI x hx
  rw [ha] at hu
  have hq : q ≫ (u ≫ i) ≫ f = q ≫ y ≫ j := by
    rw [Category.assoc, ← Category.assoc q, hux, hxy']
  obtain ⟨z, ⟨hz, hzf⟩, unique⟩ := corr R I hI (u ≫ i) (y ≫ j)
    (by rw [Category.assoc, hu]) (by rw [Category.assoc, hy]) hq
  have hzx : q ≫ z = x ≫ i := by rw [hz, ← Category.assoc, hux]
  have hr := sqRange I hI i z x hzx
  let v := IsOpenImmersion.lift i z hr
  have hv : v ≫ i = z := IsOpenImmersion.lift_fac i z hr
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc, hv, hzx]
  · apply (cancel_mono j).mp
    rw [Category.assoc, h, ← Category.assoc, hv, hzf]
  · rintro w ⟨hwx, hwy⟩
    apply (cancel_mono i).mp
    rw [hv]
    apply unique
    constructor
    · rw [← Category.assoc, hwx, ← Category.assoc, hux]
    · rw [Category.assoc, ← h, ← Category.assoc, hwy]
end

section
open CategoryTheory AlgebraicGeometry

namespace GeoMul

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  [G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X)]

private lemma sqCombine (hN : Natural X) [Smooth X.hom] (n : ℕ)
    (corrRoot : ∀ (R : Type) [CommRing R] [Algebra K R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ x : Pt K R ⟶ X, ind (Ideal.Quotient.mkₐ K I) ≫ x = 0 →
      ∃! z : Pt K R ⟶ X, ind (Ideal.Quotient.mkₐ K I) ≫ z = 0 ∧ n • z = x) :
    Etale (n • (𝟙 X : X ⟶ X)).left := by
  let f := n • (𝟙 X : X ⟶ X)
  have : Smooth (f.left ≫ X.hom) := by rw [Over.w]; infer_instance
  apply sqCriterion f.left X.hom
  intro R _ _ I hI x y hx hy hxy
  let x' : Pt K R ⟶ X := Over.homMk x (by rw [Over.w] at hx; exact hx)
  let y' : Pt K R ⟶ X := Over.homMk y hy
  let q := ind (Ideal.Quotient.mkₐ K I)
  let P := pre hN q
  have hf (a : Pt K R ⟶ X) : a ≫ f = n • a := by
    change pre hN a (n • (𝟙 X : X ⟶ X)) = _
    rw [map_nsmul]
    change n • (a ≫ 𝟙 X) = _
    rw [Category.comp_id]
  have he : P (n • x') = P y' := by
    rw [← hf]
    ext1
    exact hxy
  have hd : P (y' - n • x') = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨u, ⟨h0, hu⟩, un⟩ := corrRoot R I hI (y' - n • x') hd
  change P u = 0 at h0
  refine ⟨(u + x').left, ⟨?_, ?_⟩, ?_⟩
  · have h : P (u + x') = P x' := by rw [map_add, h0, zero_add]
    exact congrArg (fun a => a.left) h
  · have h : (u + x') ≫ f = y' := by rw [hf, smul_add, hu, sub_add_cancel]
    exact congrArg (fun a => a.left) h
  · rintro z ⟨hz, hzf⟩
    let z' : Pt K R ⟶ X := Over.homMk z (by rw [← Over.w f, ← Category.assoc, hzf]; exact hy)
    have hz' : P z' = P x' := by ext1; exact hz
    have hz'f : z' ≫ f = y' := by ext1; exact hzf
    have h : z' - x' = u := by
      apply un
      constructor
      · change P (z' - x') = 0
        rw [map_sub, hz', sub_self]
      · rw [smul_sub, ← hf, hz'f]
    exact congrArg (fun a => a.left) (sub_eq_iff_eq_add.mp h)

end GeoMul
end

section
open CategoryTheory AlgebraicGeometry GeoMul

theorem mul_surj {k : Type} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    (G : ∀ T, AddCommGroup (T ⟶ X)) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom]
    (hG : ∀ T U (f : T ⟶ U) (x y : U ⟶ X), f ≫ (@Add.add _ (G U).toAdd x y) =
      @Add.add _ (G T).toAdd (f ≫ x) (f ≫ y))
    (n : ℕ) (hn : 1 ≤ n) :
    letI := G X
    Surjective (n • (𝟙 X : X ⟶ X)).left := by
  have hN : Natural X := hG
  let f := n • (𝟙 X : X ⟶ X)
  have : Etale f.left := sqCombine hN n (uniqueRoot hN n hn)
  have : IsProper f.left :=
    (IsProper.comp_iff (g := X.hom)).mp (by rw [Over.w]; infer_instance)
  have := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have hc : IsClopen (Set.range f.left) :=
    ⟨f.left.isClosedMap.isClosed_range, f.left.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩

end
end Mgp

end

section

open AlgebraicGeometry CategoryTheory

namespace Mgp

theorem genuine {k : Type} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))}
    (G : ∀ T, AddCommGroup (T ⟶ X)) (J : ∀ T, AddCommGroup (T ⟶ Y))
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    (hG : ∀ T U (f : T ⟶ U) (x y : U ⟶ X), f ≫ (@Add.add _ (G U).toAdd x y) =
      @Add.add _ (G T).toAdd (f ≫ x) (f ≫ y))
    (hJ : ∀ T U (f : T ⟶ U) (x y : U ⟶ Y), f ≫ (@Add.add _ (J U).toAdd x y) =
      @Add.add _ (J T).toAdd (f ≫ x) (f ≫ y))
    (hdim : 0 < topologicalKrullDim Y.left)
    (hlt : topologicalKrullDim Y.left < topologicalKrullDim X.left)
    (i : Y ⟶ X) (hi : IsClosedImmersion i.left) (n : ℕ) (hn : 1 ≤ n)
    (r : X ⟶ Y) (he : letI := J Y; i ≫ r = n • (𝟙 Y : Y ⟶ Y)) :
    letI := G X
    r ≫ i ≠ 0 ∧ r ≫ i ≠ n • (𝟙 X : X ⟶ X) := by
  constructor
  · intro hz
    have hsurj : Surjective (i ≫ r).left := by
      rw [he]
      exact mul_surj J hJ n hn
    let pt := Over.mk (𝟙 (Spec (CommRingCat.of k)))
    let s : X ⟶ pt := Over.homMk X.hom (Category.comp_id _)
    have hzero : s ≫ (0 : pt ⟶ X) = 0 :=
      map_zero (AddMonoidHom.mk' (fun a : pt ⟶ X => s ≫ a) (hG X pt s))
    have hs : Subsingleton Y.left := by
      constructor
      intro a b
      obtain ⟨u,rfl⟩ := (i ≫ r).left.surjective a
      obtain ⟨v,rfl⟩ := (i ≫ r).left.surjective b
      apply hi.isClosedEmbedding.injective
      change ((i ≫ r) ≫ i).left u = ((i ≫ r) ≫ i).left v
      rw [Category.assoc,hz,← hzero]
      exact congrArg (0 : pt ⟶ X).left
        (Subsingleton.elim (α := PrimeSpectrum k) (X.hom (i.left u)) (X.hom (i.left v)))
    exact (not_le_of_gt hdim) (topologicalKrullDim_zero_of_discreteTopology Y.left)
  · intro hn'
    have hcomp : Surjective (r.left ≫ i.left) := by
      change Surjective (r ≫ i).left
      rw [hn']
      exact mul_surj G hG n hn
    have : Surjective i.left := Surjective.of_comp r.left i.left
    let e := hi.isClosedEmbedding.toIsEmbedding.toHomeomorphOfSurjective i.left.surjective
    exact hlt.ne (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph)

end Mgp

end

section

open CategoryTheory AlgebraicGeometry

namespace Mgp
noncomputable section

variable {S : Scheme} {X Y q : Over S}

def down {S : Scheme} (q : Over S) := Over.map q.hom

def ys {S : Scheme} {Y q : Over S} (p : Y ⟶ q) : Over q.left := Over.mk p.left

private def back (p : Y ⟶ q) {T : Over q.left} (y : T ⟶ ys p) :
    (down q).obj T ⟶ Y :=
  Over.homMk y.left (by
    rw [← Over.w p]
    exact Over.w_assoc y q.hom)

def inc (p : Y ⟶ q) (i : Y ⟶ X) {T : Over q.left} (y : T ⟶ ys p) :
    (down q).obj T ⟶ X :=
  Over.homMk (y.left ≫ i.left) (Over.w (back p y ≫ i))

lemma inc_natural (p : Y ⟶ q) (i : Y ⟶ X) {T U : Over q.left}
    (f : T ⟶ U) (y : U ⟶ ys p) :
    inc p i (f ≫ y) = (down q).map f ≫ inc p i y := by
  apply Over.OverMorphism.ext
  exact Category.assoc f.left y.left i.left

private lemma inc_inj (p : Y ⟶ q) (i : Y ⟶ X)
    (inj : ∀ T, Function.Injective (fun y : T ⟶ Y => (y ≫ p, y ≫ i)))
    (T : Over q.left) : Function.Injective (fun y : T ⟶ ys p => inc p i y) := by
  intro v w hv
  have he : back p v = back p w := by
    apply inj ((down q).obj T)
    apply Prod.ext
    · apply Over.OverMorphism.ext
      exact (Over.w v).trans (Over.w w).symm
    · exact hv
  apply Over.OverMorphism.ext
  exact congrArg (fun z : (down q).obj T ⟶ Y => z.left) he

private lemma transfer {A B : Type*} [AddCommGroup B] (f : A → B)
    (hf : Function.Injective f) (D : AddSubgroup B)
    (hr : ∀ x, x ∈ D ↔ ∃ a, f a = x) :
    ∃ J : AddCommGroup A, ∀ x y, f (@Add.add _ J.toAdd x y) = f x + f y := by
  let g : A → D := fun x => ⟨f x, (hr _).mpr ⟨x,rfl⟩⟩
  have hb : Function.Bijective g := by
    refine ⟨fun _ _ he => hf (congrArg Subtype.val he),?_⟩
    intro x
    obtain ⟨a,ha⟩ := (hr x.val).mp x.property
    exact ⟨a,Subtype.ext ha⟩
  let e := Equiv.ofBijective g hb
  refine ⟨e.addCommGroup,fun x y => ?_⟩
  exact congrArg (fun z : D => z.val) (e.apply_symm_apply (e x + e y))

theorem sub_group
    (G : ∀ T, AddCommGroup (T ⟶ X))
    (hG : ∀ T U (f : T ⟶ U) (x y : U ⟶ X),
      f ≫ (@Add.add _ (G U).toAdd x y) = @Add.add _ (G T).toAdd (f ≫ x) (f ≫ y))
    (p : Y ⟶ q) (i : Y ⟶ X)
    (inj : ∀ T, Function.Injective (fun y : T ⟶ Y => (y ≫ p, y ≫ i)))
    (sub : ∀ (T : Over S) (t : T ⟶ q), letI := G T
      ∃ D : AddSubgroup (T ⟶ X), ∀ x, x ∈ D ↔ ∃ y : T ⟶ Y, y ≫ p = t ∧ y ≫ i = x) :
    ∃ (J : ∀ T, AddCommGroup (T ⟶ ys p)),
      (∀ T U (f : T ⟶ U) (x y : U ⟶ ys p),
        f ≫ (@Add.add _ (J U).toAdd x y) = @Add.add _ (J T).toAdd (f ≫ x) (f ≫ y)) ∧
      (∀ T, Function.Injective (fun y : T ⟶ ys p => inc p i y)) ∧
      ∀ T (x y : T ⟶ ys p), inc p i (@Add.add _ (J T).toAdd x y) =
        @Add.add _ (G ((down q).obj T)).toAdd (inc p i x) (inc p i y) := by
  have point (T : Over q.left) :
      ∃ J : AddCommGroup (T ⟶ ys p), ∀ x y : T ⟶ ys p, inc p i (@Add.add _ J.toAdd x y) =
        @Add.add _ (G ((down q).obj T)).toAdd (inc p i x) (inc p i y) := by
    let _ := G ((down q).obj T)
    let t : (down q).obj T ⟶ q := Over.homMk T.hom rfl
    obtain ⟨D,hD⟩ := sub ((down q).obj T) t
    refine transfer (fun z : T ⟶ ys p => inc p i z) (inc_inj p i inj T) D ?_
    intro x
    rw [hD]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Over.homMk y.left (congrArg CommaMorphism.left hy),rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨back p y,Over.OverMorphism.ext (Over.w y),rfl⟩
  choose J hJ using point
  refine ⟨J,?_,inc_inj p i inj,hJ⟩
  intro T U f x y
  apply inc_inj p i inj T
  change inc p i _ = inc p i _
  rw [inc_natural,hJ,hJ,inc_natural,inc_natural,hG]

end
end Mgp

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Mgp
noncomputable section
variable {S : Scheme} {X Y q : Over S}

def liftX (X q : Over S) : Over q.left :=
  Over.mk (pullback.snd X.hom q.hom)

def tr (X q : Over S) (T : Over q.left) :
    (T ⟶ liftX X q) ≃ ((down q).obj T ⟶ X) where
  toFun x := Over.homMk (x.left ≫ pullback.fst X.hom q.hom) (by
    exact (Category.assoc x.left (pullback.fst X.hom q.hom) X.hom).trans
      ((congrArg (x.left ≫ ·) pullback.condition).trans (Over.w_assoc x q.hom)))
  invFun x := Over.homMk (pullback.lift x.left T.hom (Over.w x)) (by
    exact pullback.lift_snd _ _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w x).symm
  right_inv x := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

theorem tr_comp {T U : Over q.left} (f : T ⟶ U) (x : U ⟶ liftX X q) :
    tr X q T (f ≫ x) = (down q).map f ≫ tr X q U x := by
  apply Over.OverMorphism.ext
  exact Category.assoc f.left x.left _

def NatPlus {B : Scheme} {A : Over B} (G : ∀ T, AddCommGroup (T ⟶ A)) : Prop :=
  ∀ (T U : Over B) (f : T ⟶ U) (x y : U ⟶ A),
    f ≫ (@Add.add _ (G U).toAdd x y) = @Add.add _ (G T).toAdd (f ≫ x) (f ≫ y)

variable (G : ∀ T, AddCommGroup (T ⟶ X))

abbrev base (q : Over S) (T : Over q.left) : AddCommGroup (T ⟶ liftX X q) :=
  letI := G ((down q).obj T)
  (tr X q T).addCommGroup

theorem tr_add {T : Over q.left} (x y : T ⟶ liftX X q) :
    tr X q T (@Add.add _ (base G q T).toAdd x y) =
      @Add.add _ (G ((down q).obj T)).toAdd (tr X q T x) (tr X q T y) := by
  exact (tr X q T).apply_symm_apply _

theorem base_plus (q : Over S) (hG : NatPlus G) : NatPlus (base G q) := by
  intro T U f x y
  apply (tr X q T).injective
  rw [tr_add,tr_comp,tr_add,tr_comp,tr_comp,hG]

def embedding (p : Y ⟶ q) (i : Y ⟶ X) : ys p ⟶ liftX X q :=
  (tr X q (ys p)).symm (inc p i (𝟙 _))

theorem tr_embed (p : Y ⟶ q) (i : Y ⟶ X) {T : Over q.left} (y : T ⟶ ys p) :
    tr X q T (y ≫ embedding p i) = inc p i y := by
  rw [tr_comp,embedding,Equiv.apply_symm_apply,← inc_natural,Category.comp_id]

theorem embed_mono (p : Y ⟶ q) (i : Y ⟶ X)
    (inj : ∀ T, Function.Injective (fun y : T ⟶ ys p => inc p i y)) :
    Mono (embedding p i) := by
  constructor
  intro T f g h
  apply inj T
  change inc p i f = inc p i g
  rw [← tr_embed,← tr_embed,h]

end
end Mgp

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Mgp
noncomputable section
variable {S : Scheme} {X Y q : Over S}

def forgetId (p : Y ⟶ q) : (down q).obj (ys p) ⟶ Y :=
  Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w p).symm)

def pack (X : Over S) (p : Y ⟶ q) : (Y ⟶ X) ≃ (ys p ⟶ liftX X q) :=
  Equiv.trans
    { toFun := fun x => forgetId p ≫ x
      invFun := fun u => Over.homMk u.left ((Over.w u).trans (Over.w p))
      left_inv := fun x => Over.OverMorphism.ext (Category.id_comp x.left)
      right_inv := fun u => Over.OverMorphism.ext (Category.id_comp u.left) }
    (tr X q (ys p)).symm

def overMap {T U : Over S} (f : T ⟶ U) (p : U ⟶ q) : ys (f ≫ p) ⟶ ys p :=
  Over.homMk f.left rfl

theorem pack_tr (p : Y ⟶ q) (x : Y ⟶ X) :
    tr X q (ys p) (pack X p x) = forgetId p ≫ x :=
  (tr X q (ys p)).apply_symm_apply _

theorem pack_comp {T U : Over S} (f : T ⟶ U) (p : U ⟶ q) (x : U ⟶ X) :
    pack X (f ≫ p) (f ≫ x) = overMap f p ≫ pack X p x := by
  apply (tr X q _).injective
  rw [pack_tr,tr_comp,pack_tr,← Category.assoc,← Category.assoc]
  congr 1

def ptEq (G : ∀ T, AddCommGroup (T ⟶ X)) (hG : NatPlus G) (p : Y ⟶ q) :
    letI := G Y
    letI := base G q (ys p)
    (Y ⟶ X) ≃+ (ys p ⟶ liftX X q) :=
  letI := G Y
  letI := base G q (ys p)
  { pack X p with
    map_add' := by
      intro x y
      apply (tr X q _).injective
      change tr X q (ys p) (pack X p (x + y)) =
        tr X q (ys p) (@Add.add _ (base G q (ys p)).toAdd (pack X p x) (pack X p y))
      rw [tr_add,pack_tr,pack_tr,pack_tr]
      exact hG _ _ _ _ _ }

def proj (T : Over q.left) : (down q).obj T ⟶ q := Over.homMk T.hom rfl

theorem test {T : Over q.left} (x : T ⟶ liftX X q) :
    ∃ u : (down q).obj T ⟶ X, pack X (proj T) u = x :=
  (pack X (proj T)).surjective x

end
end Mgp

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Mgp
noncomputable section
variable {S : Scheme} {X Y q : Over S}

def Lin {B : Scheme} {U V : Over B} (A : ∀ T, AddCommGroup (T ⟶ U))
    (C : ∀ T, AddCommGroup (T ⟶ V)) (i : U ⟶ V) : Prop :=
  ∀ T (x y : T ⟶ U), (@Add.add _ (A T).toAdd x y) ≫ i =
    @Add.add _ (C T).toAdd (x ≫ i) (y ≫ i)

def op (e : liftX X q ⟶ liftX X q) (T : Over S) (p : T ⟶ q) (x : T ⟶ X) : T ⟶ X :=
  (pack X p).symm (pack X p x ≫ e)

theorem op_pack (e : liftX X q ⟶ liftX X q) {T : Over S} (p : T ⟶ q) (x : T ⟶ X) :
    pack X p (op e T p x) = pack X p x ≫ e :=
  (pack X p).apply_symm_apply _

theorem op_natural (e : liftX X q ⟶ liftX X q) (T U : Over S) (u : T ⟶ U)
    (p : U ⟶ q) (x : U ⟶ X) : u ≫ op e U p x = op e T (u ≫ p) (u ≫ x) := by
  apply (pack X (u ≫ p)).injective
  rw [op_pack,pack_comp,pack_comp,op_pack,Category.assoc]

variable (G : ∀ T, AddCommGroup (T ⟶ X))

theorem op_add (hG : NatPlus G) (e : liftX X q ⟶ liftX X q)
    (he : Lin (base G q) (base G q) e) (T : Over S) (p : T ⟶ q) (x y : T ⟶ X) :
    op e T p (@Add.add _ (G T).toAdd x y) =
    @Add.add _ (G T).toAdd (op e T p x) (op e T p y) := by
  let _ := G T
  let _ := base G q (ys p)
  have ha (u v : T ⟶ X) :
      pack X p (@Add.add _ (G T).toAdd u v) =
      @Add.add _ (base G q (ys p)).toAdd (pack X p u) (pack X p v) :=
    (ptEq G hG p).map_add u v
  apply (pack X p).injective
  rw [ha,op_pack,op_pack,op_pack,ha,he]

theorem op_square (hG : NatPlus G) (e : liftX X q ⟶ liftX X q) (n : ℕ)
    (hs : ∀ T (x : T ⟶ liftX X q), letI := base G q T
      (x ≫ e) ≫ e = n • (x ≫ e))
    (T : Over S) (p : T ⟶ q) (x : T ⟶ X) :
    letI := G T
    op e T p (op e T p x) = n • op e T p x := by
  let _ := G T
  let _ := base G q (ys p)
  have ha (u : T ⟶ X) : pack X p (n • u) = n • pack X p u := map_nsmul (ptEq G hG p) n u
  apply (pack X p).injective
  rw [ha,op_pack,op_pack]
  exact hs _ _

theorem op_tests (hG : NatPlus G) (e : liftX X q ⟶ liftX X q) (n : ℕ)
    (hne : letI := base G q (liftX X q)
      e ≠ 0 ∧ e ≠ n • (𝟙 _ : liftX X q ⟶ liftX X q)) :
    (∃ (T : Over S) (p : T ⟶ q) (x : T ⟶ X), letI := G T; op e T p x ≠ 0) ∧
    (∃ (T : Over S) (p : T ⟶ q) (x : T ⟶ X), letI := G T; op e T p x ≠ n • x) := by
  let E := liftX X q
  let U := (down q).obj E
  let p : U ⟶ q := proj E
  let _ := G U
  let _ := base G q (ys p)
  let x := (pack X p).symm (𝟙 E)
  have hx : pack X p x = 𝟙 E := (pack X p).apply_symm_apply _
  have he : pack X p (op e U p x) = e := by
    rw [op_pack,hx]
    exact Category.id_comp _
  refine ⟨⟨U,p,x,?_⟩,⟨U,p,x,?_⟩⟩
  · intro hz
    apply hne.1
    rw [← he,hz]
    exact map_zero (ptEq G hG p)
  intro hz
  apply hne.2
  have ha : pack X p (n • x) = n • pack X p x := map_nsmul (ptEq G hG p) n x
  rw [← he,hz,ha,hx]
  rfl

end
end Mgp

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Mgp
noncomputable section
variable {S : Scheme} {X Y q : Over S}

theorem closed {B : Scheme} {A C : Over B} [IsProper A.hom] [IsProper C.hom]
    (f : A ⟶ C) [Mono f] : IsClosedImmersion f.left := by
  have _ : IsProper (f.left ≫ C.hom) := by rw [Over.w]; infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp f.left C.hom,inferInstance⟩

theorem linear_embed (G : ∀ T, AddCommGroup (T ⟶ X)) (p : Y ⟶ q) (i : Y ⟶ X)
    (J : ∀ T, AddCommGroup (T ⟶ ys p))
    (hi : ∀ T (x y : T ⟶ ys p), inc p i (@Add.add _ (J T).toAdd x y) =
      @Add.add _ (G ((down q).obj T)).toAdd (inc p i x) (inc p i y)) :
    Lin J (base G q) (embedding p i) := by
  intro T x y
  apply (tr X q T).injective
  rw [tr_embed,hi,tr_add,tr_embed,tr_embed]

variable {B : Scheme} {A C : Over B} (G : ∀ T, AddCommGroup (T ⟶ A))
    (J : ∀ T, AddCommGroup (T ⟶ C)) (i : C ⟶ A) (r : A ⟶ C)

theorem composite (hi : Lin J G i) (hr : Lin G J r) : Lin G G (r ≫ i) := by
  intro T x y
  rw [← Category.assoc,hr,hi,Category.assoc,Category.assoc]

theorem scaled (hJ : NatPlus J) (hi : Lin J G i)
    (n : ℕ) (he : letI := J C; i ≫ r = n • (𝟙 C : C ⟶ C))
    (T : Over B) (x : T ⟶ A) :
    letI := G T
    (x ≫ (r ≫ i)) ≫ r ≫ i = n • (x ≫ r ≫ i) := by
  let _ := G T
  let _ := J T
  let _ := J C
  have h₁ : (x ≫ r) ≫ (n • (𝟙 C : C ⟶ C)) = n • ((x ≫ r) ≫ 𝟙 C) :=
    map_nsmul (AddMonoidHom.mk' (fun f : C ⟶ C => (x ≫ r) ≫ f) (hJ T C (x ≫ r))) n _
  have h₂ : (n • (x ≫ r)) ≫ i = n • ((x ≫ r) ≫ i) :=
    map_nsmul (AddMonoidHom.mk' (fun f : T ⟶ C => f ≫ i) (hi T)) n _
  calc
    _ = ((x ≫ r) ≫ (i ≫ r)) ≫ i := by simp only [Category.assoc]
    _ = _ := by rw [he,h₁,Category.comp_id,h₂,Category.assoc]

end
end Mgp

end

section

/- Adapted from the proof of Conjectures.Erdos.MerelPoincareRetraction,
   andyblocker and goldbach-proofs contributors, Apache License 2.0, commit 8dbb0afa3.
   Source file in the goldbach-proofs repository, lean/Conjectures/Erdos/MerelPoincareRetraction.lean
   We use the generic-point construction over any characteristic-zero field
   and take the monomorphism hypothesis directly. -/

namespace Mgp
open CategoryTheory AlgebraicGeometry MsfMerelProjNorm MsfMerelDifferential MsfMerelDifferential.Trace

set_option maxHeartbeats 2800000 in
theorem retract {k : Type} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
    (G : ∀ T, AddCommGroup (T ⟶ X)) (J : ∀ T, AddCommGroup (T ⟶ Y))
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    (hG : ∀ T U (f : T ⟶ U) (x y : U ⟶ X),
      f ≫ (@Add.add _ (G U).toAdd x y) = @Add.add _ (G T).toAdd (f ≫ x) (f ≫ y))
    (hJ : ∀ T U (f : T ⟶ U) (x y : U ⟶ Y),
      f ≫ (@Add.add _ (J U).toAdd x y) = @Add.add _ (J T).toAdd (f ≫ x) (f ≫ y))
    (i : Y ⟶ X) [Mono i]
    (hi : ∀ T (x y : T ⟶ Y), (@Add.add _ (J T).toAdd x y) ≫ i =
      @Add.add _ (G T).toAdd (x ≫ i) (y ≫ i)) :
    letI := J Y
    ∃ n : ℕ, 1 ≤ n ∧ ∃ r : X ⟶ Y,
      (∀ T (x y : T ⟶ X), (@Add.add _ (G T).toAdd x y) ≫ r =
        @Add.add _ (J T).toAdd (x ≫ r) (y ≫ r)) ∧
      i ≫ r = n • (𝟙 Y : Y ⟶ Y) := by
  classical
  have _ : IsIntegral X.left := integral_all G hG
  have _ : IsIntegral Y.left := integral_all J hJ
  obtain ⟨u,x,hη⟩ := generic_exists (X := X)
  have _ : CharZero X.left.functionField := (RingHom.charZero_iff u.hom.injective).mp inferInstance
  have _ : Mono x.left := by
    unfold Generic at hη
    rw [hη]
    infer_instance
  obtain ⟨L,_,E,_,δ,_,a,hfin,halg,⟨P⟩⟩ :=
    frame_exists G hG J hJ i x hη
  obtain ⟨n,hn,r,hr⟩ := P.obtain_relation hG hJ hi halg hfin
  exact ⟨n,hn,finish G hG J hJ hη i r n hr⟩

end Mgp

end

section
open AlgebraicGeometry CategoryTheory Mgp

theorem Msf.projection : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    sub →
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    let P := fun (B : O) (n : ℕ) (f : E B) => lin B f ∧
      (∀ (T : O) (p : H T B) (x : H T X),
        letI := G T
        f T p (f T p x) = n • f T p x) ∧
      (∃ (T : O) (p : H T B) (x : H T X), letI := G T; f T p x ≠ 0) ∧
      (∃ (T : O) (p : H T B) (x : H T X), letI := G T; f T p x ≠ n • x)
    ∃ n : ℕ, 1 ≤ n ∧ ∃ f : E q, P q n f) := by
  classical
  intro K _ _ g hg S O H m pt AV X G hX hdim q sub hsub E lin P
  obtain ⟨b,hb,hbg,Y,p,i,hp,hs,hc,hy,hinj,hgroup⟩ := hsub
  have _ : IsProper X.hom := hX.1
  have _ : Smooth X.hom := hX.2.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have hx : NatPlus G := hX.2.2.2
  obtain ⟨J,hJ,monoJ,addJ⟩ := sub_group G hx p i hinj hgroup
  have _ : IsProper (ys p).hom := hp
  have _ : Smooth (ys p).hom := hs
  have _ : GeometricallyConnected (ys p).hom := hc
  have _ : IsProper (liftX X q).hom :=
    inferInstanceAs (IsProper (Limits.pullback.snd X.hom q.hom))
  have _ : Smooth (liftX X q).hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd X.hom q.hom))
  have _ : GeometricallyConnected (liftX X q).hom :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd X.hom q.hom))
  let j := embedding p i
  have _ : Mono j := embed_mono p i monoJ
  have hj : Lin J (base G q) j := linear_embed G p i J addJ
  have hG := base_plus G q hx
  obtain ⟨n,hn,r,hr,he⟩ := Mgp.retract (k := AlgebraicClosure K)
    (X := liftX X q) (Y := ys p) (base G q) J hG hJ j hj
  have hy' : topologicalKrullDim (ys p).left = b := hy
  have hx' : topologicalKrullDim (liftX X q).left = g := dim_change (X := X) g hg hdim
  have hd : 0 < topologicalKrullDim (ys p).left := by rw [hy']; exact_mod_cast hb
  have hl : topologicalKrullDim (ys p).left < topologicalKrullDim (liftX X q).left := by
    rw [hy',hx']
    exact_mod_cast hbg
  have hnz := Mgp.genuine (k := AlgebraicClosure K) (X := liftX X q) (Y := ys p)
    (base G q) J hG hJ hd hl j (Mgp.closed j) n hn r he
  refine ⟨n,hn,op (r ≫ j),⟨op_natural _,op_add G hx _ ?_⟩,op_square G hx _ n ?_,
    op_tests G hx _ n hnz⟩
  · exact composite (base G q) J j r hj hr
  exact scaled (base G q) J j r hJ hj n he

end
