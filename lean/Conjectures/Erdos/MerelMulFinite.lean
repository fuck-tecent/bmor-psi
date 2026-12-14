import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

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
open AlgebraicGeometry CategoryTheory

namespace GeoMul

private lemma quasiFiniteOfEtale {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (h : φ.Etale) : φ.QuasiFinite := by
  let := φ.toAlgebra
  have : Algebra.Etale A B := h
  exact inferInstanceAs (Algebra.QuasiFinite A B)

private lemma mulFinite {S : Scheme.{0}} {X : Over S} [IsProper X.hom]
    (f : X ⟶ X) [Etale f.left] : IsFinite f.left := by
  have : IsProper f.left := IsProper.comp_iff (g := X.hom) |>.mp (by rw [Over.w]; infer_instance)
  have : LocallyQuasiFinite f.left := by
    constructor
    intro U hU V hV e
    exact quasiFiniteOfEtale _ (f.left.etale_appLE hU hV e)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end GeoMul
end

section
open CategoryTheory AlgebraicGeometry GeoMul

theorem Conjectures.Erdos.MerelMulFinite : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g n : ℕ), 1 ≤ g → 1 ≤ n →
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
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    AlgebraicGeometry.IsFinite f.left) := by
  classical
  intro K _ _ g n _ hn S O H m pt AV X G hAV _ f
  have : Smooth X.hom := hAV.2.1
  have hN : Natural X := hAV.2.2.2
  have : IsProper X.hom := hAV.1
  have : Etale f.left := sqCombine hN n (uniqueRoot hN n hn)
  exact mulFinite f
end
