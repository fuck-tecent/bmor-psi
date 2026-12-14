import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Unramified.Field
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.Topology.Connected.TotallyDisconnected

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

private lemma mulSurjective {K : Type} [Field K] {X : Over (Spec (.of K))}
    [IsProper X.hom] [GeometricallyConnected X.hom]
    (f : X ⟶ X) [Etale f.left] : Surjective f.left := by
  have := mulFinite f
  have := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have hc : IsClopen (Set.range f.left) :=
    ⟨f.left.isClosedMap.isClosed_range, f.left.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩

end GeoMul
end

section
open CategoryTheory AlgebraicGeometry Limits GeoMul
namespace Projector
variable {K : Type} [Field K] {X F Y T : Over (Spec (.of K))}
  [G : ∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ X)]

private def Lin {A B : Over (Spec (.of K))}
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ A)]
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ B)] (f : A ⟶ B) : Prop :=
  ∀ (U : Over (Spec (.of K))) (x y : U ⟶ A), (x + y) ≫ f = x ≫ f + y ≫ f

private lemma subGroup (hN : Natural X) (i : Y ⟶ X) [Mono i]
    (hz : ∀ T : Over (Spec (.of K)), ∃ z : T ⟶ Y, z ≫ i = 0)
    (hd : ∀ (T : Over (Spec (.of K))) (x y : T ⟶ Y), ∃ z : T ⟶ Y, z ≫ i = x ≫ i - y ≫ i) :
    ∃ _J : ∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ Y), Natural Y ∧ Lin i := by
  let H (T : Over (Spec (.of K))) : AddSubgroup (T ⟶ X) :=
    AddSubgroup.ofSub (Set.range (fun x : T ⟶ Y => x ≫ i)) ⟨0,hz T⟩ (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      simpa only [Set.mem_range, sub_eq_add_neg] using hd T x y)
  let e (T : Over (Spec (.of K))) : (T ⟶ Y) ≃ H T :=
    Equiv.ofBijective (fun a => ⟨a ≫ i, a, rfl⟩) (by
      constructor
      · intro a b he
        exact (cancel_mono i).mp (congrArg Subtype.val he)
      · rintro ⟨_, a, rfl⟩
        exact ⟨a, rfl⟩)
  let J (T : Over (Spec (.of K))) := (e T).addCommGroup
  have hl : Lin i := by
    intro T x y
    change ((e T) ((e T).symm ((e T) x + (e T) y)) : H T).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨J, ?_, hl⟩
  intro T U p x y
  apply (cancel_mono i).mp
  unfold Lin at hl
  unfold Natural at hN
  rw [Category.assoc, hl, hN, hl, Category.assoc, Category.assoc]

private lemma lin_transfer {A B C : Over (Spec (.of K))}
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ A)]
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ B)]
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ C)]
    (r : A ⟶ B) (i : B ⟶ C) [Mono i] (hi : Lin i) (hr : Lin (r ≫ i)) : Lin r := by
  intro T x y
  apply (cancel_mono i).mp
  unfold Lin at hi hr
  rw [hi, Category.assoc, Category.assoc, Category.assoc, hr]

private lemma lin_sub (f : X ⟶ X) (hf : Lin f) (x y : T ⟶ X) : (x - y) ≫ f = x ≫ f - y ≫ f :=
  map_sub (AddMonoidHom.mk' (fun z : T ⟶ X => z ≫ f) (hf T)) x y

private lemma ncomp (hN : Natural X) (n : ℕ) (x : T ⟶ X) :
    x ≫ (n • (𝟙 X : X ⟶ X)) = n • x := by
  change pre hN x (n • (𝟙 X : X ⟶ X)) = _
  rw [map_nsmul]
  change n • (x ≫ 𝟙 X) = _
  rw [Category.comp_id]

private lemma eqGroup (hN : Natural X) (n : ℕ) (f : X ⟶ X) (hf : Lin f) :
    let Y := equalizer f (n • (𝟙 X : X ⟶ X))
    let i := equalizer.ι f (n • (𝟙 X : X ⟶ X))
    ∃ _J : ∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ Y), Natural Y ∧ Lin i := by
  intro Y i
  apply subGroup hN i
  · intro T
    have h : (0 : T ⟶ X) ≫ f = 0 :=
      map_zero (AddMonoidHom.mk' (fun z : T ⟶ X => z ≫ f) (hf T))
    exact ⟨equalizer.lift 0 (by rw [h, ncomp hN, smul_zero]), equalizer.lift_ι ..⟩
  · intro T x y
    refine ⟨equalizer.lift _ ?_, equalizer.lift_ι ..⟩
    have he : i ≫ f = i ≫ (n • (𝟙 X : X ⟶ X)) := equalizer.condition _ _
    rw [lin_sub f hf, Category.assoc, Category.assoc, he, ← Category.assoc,
      ← Category.assoc, ncomp hN, ncomp hN, ncomp hN, smul_sub]

end Projector
end

section
open CategoryTheory AlgebraicGeometry Limits GeoMul
namespace Projector
variable {K : Type} [Field K] {X F Y T : Over (Spec (.of K))}

private def LiftAlong (i : F ⟶ X) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (I : Ideal R), I ^ 2 = ⊥ →
    ∀ (y : Pt K (R ⧸ I) ⟶ F) (x : Pt K R ⟶ X),
      ind (Ideal.Quotient.mkₐ K I) ≫ x = y ≫ i →
      ∃ z : Pt K R ⟶ F, ind (Ideal.Quotient.mkₐ K I) ≫ z = y

private lemma smoothOpen {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Smooth X.hom] [LocallyOfFinitePresentation F.hom]
    (i : F ⟶ X) (h : LiftAlong i)
    (a : Pt K A ⟶ X) (b : Pt K B ⟶ F) [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (he : Set.range (b.left ≫ i.left) ⊆ Set.range a.left) :
    Smooth (b.left ≫ F.hom) := by
  have ha : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    change Smooth (Pt K A).hom
    rw [← Over.w a]
    infer_instance
  have hs : RingHom.Smooth (algebraMap K A) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ha
  have hsA : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp hs
  have hfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    change LocallyOfFinitePresentation (Pt K B).hom
    rw [← Over.w b]
    infer_instance
  have hfp' : RingHom.FinitePresentation (algebraMap K B) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hfp
  rw [Over.w]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K B)))
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap K B).Smooth
  rw [RingHom.smooth_algebraMap]
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    RingHom.finitePresentation_algebraMap.mp hfp'⟩
  intro R _ _ I hI φ
  let π := Ideal.Quotient.mkₐ K I
  obtain ⟨q, hq⟩ := factor a (E b φ ≫ i) (by
    rintro _ ⟨u, rfl⟩
    exact he ⟨(ind φ).left u, rfl⟩)
  obtain ⟨w, hw⟩ := Algebra.FormallySmooth.iff_comp_surjective.mp hsA.formallySmooth I hI q
  obtain ⟨z, hz⟩ := h R I hI (E b φ) (E a w) (by rw [Ecomp, hw, hq])
  have hk : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [show RingHom.ker π.toRingHom = I from Ideal.Quotient.mkₐ_ker K I, hI]
    rfl
  obtain ⟨ψ, heq⟩ := liftNil b π (Ideal.Quotient.mkₐ_surjective K I) hk z φ hz
  exact ⟨ψ, Einj b (by rw [← Ecomp, heq, hz])⟩

private lemma smoothOfLift [Smooth X.hom] (i : F ⟶ X) [IsClosedImmersion i.left]
    (h : LiftAlong i) : Smooth F.hom := by
  have hft : LocallyOfFiniteType F.hom := by rw [← Over.w i]; infer_instance
  have hfp : LocallyOfFinitePresentation F.hom := inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := X.left) (x := i.left x) (U := ⊤) (by trivial)
  let V := i.left ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage i.left
  let A := Γ(X.left, U)
  let B := Γ(F.left, V)
  let : Algebra K A := (Spec.preimage (hU.fromSpec ≫ X.hom)).hom.toAlgebra
  let : Algebra K B := (Spec.preimage (hV.fromSpec ≫ F.hom)).hom.toAlgebra
  let a : Pt K A ⟶ X := Over.homMk hU.fromSpec (Spec.map_preimage _).symm
  let b : Pt K B ⟶ F := Over.homMk hV.fromSpec (Spec.map_preimage _).symm
  have : IsOpenImmersion a.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : IsOpenImmersion b.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have : Smooth (hV.fromSpec ≫ F.hom) := smoothOpen i h a b (by
    change Set.range (hV.fromSpec ≫ i.left) ⊆ Set.range hU.fromSpec
    rw [hU.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    change hV.fromSpec p ∈ (V : Set F.left)
    rw [← hV.range_fromSpec]
    exact Set.mem_range_self p)
  obtain ⟨p, rfl⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
  change p ∈ hV.fromSpec ⁻¹ᵁ F.hom.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

end Projector
end

section
open CategoryTheory AlgebraicGeometry Limits GeoMul
namespace Projector
variable {K : Type} [Field K] {X F Y T : Over (Spec (.of K))}
  [G : ∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ X)]

private lemma liftEqualizer [CharZero K] (hN : Natural X) (n : ℕ) (hn : 1 ≤ n)
    (f : X ⟶ X) (hf : Lin f) (hff : f ≫ f = n • f) :
    LiftAlong (equalizer.ι f (n • (𝟙 X : X ⟶ X))) := by
  let i := equalizer.ι f (n • (𝟙 X : X ⟶ X))
  have he : i ≫ f = i ≫ (n • (𝟙 X : X ⟶ X)) := equalizer.condition _ _
  intro R _ _ I hI y x hx
  let π := ind (Ideal.Quotient.mkₐ K I)
  let P := pre hN π
  let F := AddMonoidHom.mk' (fun z : Pt K R ⟶ X => z ≫ f) (hf (Pt K R))
  let d := x ≫ f - n • x
  have hd : P d = 0 := by
    dsimp only [d]
    rw [map_sub, map_nsmul]
    change π ≫ x ≫ f - n • (π ≫ x) = 0
    change π ≫ x = y ≫ i at hx
    rw [← Category.assoc, hx, Category.assoc, he, ← Category.assoc, ncomp hN, sub_self]
  obtain ⟨p, ⟨hp, hp'⟩, _⟩ := uniqueRoot hN n hn R I hI d hd
  have hnul : n • (p ≫ f) = 0 := by
    change n • F p = 0
    rw [← map_nsmul, hp']
    dsimp only [d]
    rw [map_sub, map_nsmul]
    change (x ≫ f) ≫ f - n • (x ≫ f) = 0
    rw [Category.assoc, hff]
    exact sub_eq_zero.mpr (map_nsmul (pre hN x) n f)
  have hred : π ≫ p ≫ f = 0 := by
    change π ≫ p = 0 at hp
    rw [← Category.assoc, hp]
    exact map_zero (AddMonoidHom.mk' (fun z : Pt K (R ⧸ I) ⟶ X => z ≫ f) (hf _))
  have hpf : p ≫ f = 0 := by
    obtain ⟨z, _, hu⟩ := uniqueRoot hN n hn R I hI 0 (map_zero P)
    exact (hu _ ⟨hred, hnul⟩).trans (hu 0 ⟨map_zero P, smul_zero n⟩).symm
  have hsol : (p + x) ≫ f = (p + x) ≫ (n • (𝟙 X : X ⟶ X)) := by
    unfold Lin at hf
    rw [hf, hpf, zero_add, ncomp hN, smul_add, hp']
    exact (sub_add_cancel _ _).symm
  refine ⟨equalizer.lift (p + x) hsol, ?_⟩
  apply (cancel_mono i).mp
  change π ≫ p = 0 at hp
  change π ≫ x = y ≫ i at hx
  have hl : equalizer.lift (p + x) hsol ≫ i = p + x := equalizer.lift_ι _ _
  change (π ≫ equalizer.lift (p + x) hsol) ≫ i = y ≫ i
  unfold Natural at hN
  rw [Category.assoc, hl, hN, hp, zero_add, hx]

end Projector
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

private lemma irreducibleOfTransitive {Z : Scheme.{0}}
    [NoetherianSpace Z] [ConnectedSpace Z] [JacobsonSpace Z]
    (act : ∀ (x y : Z), IsClosed ({x} : Set Z) → IsClosed ({y} : Set Z) →
      ∃ e : Z ≅ Z, e.hom x = y) : IrreducibleSpace Z := by
  obtain ⟨p⟩ := (inferInstance : Nonempty Z)
  obtain ⟨U, ho, hu, hs⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    _ (irreducibleComponent_mem_irreducibleComponents p)
  have hU : IsPreirreducible U := isIrreducible_irreducibleComponent.2.open_subset ho hs
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hu ho.isLocallyClosed
  have hi : closure U ⊆ interior (closure U) := by
    by_contra h
    have hn : (closure U \ interior (closure U)).Nonempty := Set.not_subset.mp h
    obtain ⟨x, ⟨hx, hnx⟩, hxc⟩ := nonempty_inter_closedPoints hn
      (isClosed_closure.sdiff isOpen_interior).isLocallyClosed
    obtain ⟨e, he⟩ := act x y hxc hyc
    have hv : IsOpen (e.hom ⁻¹' U) := ho.preimage e.hom.continuous
    have hxv : x ∈ e.hom ⁻¹' U := by
      change e.hom x ∈ U
      rwa [he]
    have hsv := subset_closure_inter_of_isPreirreducible_of_isOpen
      (hU.preimage e.hom.isOpenEmbedding) ho (mem_closure_iff.mp hx _ hv hxv)
    exact hnx (interior_maximal (hsv.trans (closure_mono Set.inter_subset_right)) hv hxv)
  have hc : IsClopen (closure U) := ⟨isClosed_closure, by
    convert isOpen_interior (s := closure U) using 1
    exact Set.Subset.antisymm hi interior_subset⟩
  have hfull := hc.eq_univ hu.closure
  have : PreirreducibleSpace Z := ⟨by rw [← hfull]; exact hU.closure⟩
  exact ⟨⟨p⟩⟩

private lemma translateSections {K : Type} [Field K] {X : Over (Spec (.of K))}
    [G : ∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ X)]
    (hN : GeoMul.Natural X) {T : Scheme.{0}} (t : T ⟶ Spec (.of K))
    (p q : T ⟶ pullback X.hom t)
    (hp : p ≫ pullback.snd X.hom t = 𝟙 T) (hq : q ≫ pullback.snd X.hom t = 𝟙 T) :
    ∃ e : pullback X.hom t ≅ pullback X.hom t, p ≫ e.hom = q := by
  let A := Over.mk t
  let P := Over.mk (pullback.snd X.hom t ≫ t)
  let π : P ⟶ X := Over.homMk _ pullback.condition
  let j : P ⟶ A := Over.homMk (pullback.snd X.hom t) rfl
  let p' : A ⟶ P := Over.homMk p (by
    change p ≫ pullback.snd X.hom t ≫ t = t
    rw [← Category.assoc, hp, Category.id_comp])
  let q' : A ⟶ P := Over.homMk q (by
    change q ≫ pullback.snd X.hom t ≫ t = t
    rw [← Category.assoc, hq, Category.id_comp])
  have hpj : p' ≫ j = 𝟙 A := by apply Over.OverMorphism.ext; exact hp
  have hqj : q' ≫ j = 𝟙 A := by apply Over.OverMorphism.ext; exact hq
  let tr (r : A ⟶ X) : P ⟶ P := Over.homMk
    (pullback.lift (π + j ≫ r).left (pullback.snd X.hom t) (Over.w _))
    (by
      change pullback.lift _ _ _ ≫ pullback.snd X.hom t ≫ t = pullback.snd X.hom t ≫ t
      rw [pullback.lift_snd_assoc])
  have trπ (r : A ⟶ X) : tr r ≫ π = π + j ≫ r := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  have trj (r : A ⟶ X) : tr r ≫ j = j := by
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _
  have ext {B : Over (Spec (.of K))} (u v : B ⟶ P) (hu : u ≫ π = v ≫ π)
      (hv : u ≫ j = v ≫ j) : u.left = v.left := by
    apply pullback.hom_ext
    · exact congrArg Over.Hom.left hu
    · exact congrArg Over.Hom.left hv
  have inv (r : A ⟶ X) : (tr r).left ≫ (tr (-r)).left = 𝟙 _ := by
    apply ext (tr r ≫ tr (-r)) (𝟙 _)
    · have hn : j ≫ (-r) = -(j ≫ r) := map_neg (GeoMul.pre hN j) r
      rw [Category.assoc, trπ, hN, trπ, ← Category.assoc, trj, hn, add_neg_cancel_right,
        Category.id_comp]
    · rw [Category.assoc, trj, trj, Category.id_comp]
  let d := (q' ≫ π) - (p' ≫ π)
  refine ⟨⟨(tr d).left, (tr (-d)).left, inv d, by simpa only [neg_neg] using! inv (-d)⟩, ?_⟩
  apply ext (p' ≫ tr d) q'
  · rw [Category.assoc, trπ, hN, ← Category.assoc, hpj, Category.id_comp]
    exact add_sub_cancel _ _
  · rw [Category.assoc, trj, hpj, hqj]

private lemma irredBaseChange {K C : Type} [Field K] [Field C] [IsAlgClosed C]
    {X : Over (Spec (.of K))}
    [G : ∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ X)]
    [GeometricallyConnected X.hom] [IsProper X.hom]
    (hN : GeoMul.Natural X) (t : Spec (.of C) ⟶ Spec (.of K)) :
    IrreducibleSpace ↥(pullback X.hom t) := by
  let g := pullback.snd X.hom t
  have := LocallyOfFiniteType.jacobsonSpace g
  have := GeometricallyConnected.connectedSpace_of_subsingleton g
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace ↥(pullback X.hom t) := (quasiCompact_iff_compactSpace g).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian (pullback X.hom t) := {}
  apply irreducibleOfTransitive
  intro x y hx hy
  obtain ⟨e, he⟩ := translateSections hN t (pointOfClosedPoint g x hx)
    (pointOfClosedPoint g y hy) (pointOfClosedPoint_comp ..) (pointOfClosedPoint_comp ..)
  refine ⟨e, ?_⟩
  let a : Spec (.of C) := IsLocalRing.closedPoint C
  have hxy := congrArg (fun p : Spec (.of C) ⟶ pullback X.hom t => p a) he
  simpa only [Scheme.Hom.comp_apply, pointOfClosedPoint_apply] using hxy

private lemma groupIrred {K : Type} [Field K] [CharZero K] {X : Over (Spec (.of K))}
    [G : ∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ X)]
    [GeometricallyConnected X.hom] [Smooth X.hom] [IsProper X.hom]
    (hN : GeoMul.Natural X) : IrreducibleSpace X.left := by
  let C := AlgebraicClosure K
  let t := Spec.map (CommRingCat.ofHom (algebraMap K C))
  have := irredBaseChange hN t
  exact (pullback.fst X.hom t).surjective.irreducibleSpace (pullback.fst X.hom t).continuous
end

section
open CategoryTheory
open AlgebraicGeometry hiding IsReduced
open scoped TensorProduct

private lemma reducedOfEtaleDomain {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    (f : R →+* S) (hf : f.Etale) : IsReduced S := by
  let _ := f.toAlgebra
  have : Algebra.Etale R S := hf
  have : IsReduced (FractionRing R ⊗[R] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight :
    S →ₐ[R] FractionRing R ⊗[R] S)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R)))

private lemma reducedOverField {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U, _, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  have : Nonempty U := ⟨⟨f x, e hx⟩⟩
  have : IsDomain Γ(Spec (.of K), U) := inferInstance
  obtain ⟨n, g, _, hg⟩ := hs.exists_etale_mvPolynomial
  have hr : IsReduced Γ(X, V) := reducedOfEtaleDomain g hg
  let y : V := ⟨x, hx⟩
  let _ : Algebra Γ(X, V) (X.presheaf.stalk y) := (X.presheaf.germ V x hx).hom.toAlgebra
  have := hV.isLocalization_stalk y
  exact isReduced_localizationPreserves (hV.primeIdealOf y).asIdeal.primeCompl
    (X.presheaf.stalk y) hr
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private lemma geoConnSurj {S : Scheme.{0}} {X Y : Over S} [GeometricallyConnected X.hom]
    (r : X ⟶ Y) [Surjective r.left] : GeometricallyConnected Y.hom := by
  constructor
  intro K _ k Z a b hb
  have hp := (IsPullback.of_hasPullback r.left a).paste_vert hb
  rw [Over.w r] at hp
  have : ConnectedSpace ↥(pullback r.left a) :=
    GeometricallyConnected.geometrically_connectedSpace k _ _ hp
  exact (pullback.snd r.left a).surjective.connectedSpace (pullback.snd r.left a).continuous

private lemma trivialImage {K : Type} [Field K] {X Y : Over (Spec (.of K))} [Smooth Y.hom]
    [IsProper Y.hom] [Subsingleton Y.left]
    (o : Over.mk (𝟙 (Spec (.of K))) ⟶ Y) (r r' : X ⟶ Y) : r = r' := by
  have hs : o.left ≫ Y.hom = 𝟙 _ := Over.w o
  have : IsClosedImmersion (o.left ≫ Y.hom) := by rw [hs]; infer_instance
  have : IsClosedImmersion o.left := IsClosedImmersion.of_comp o.left Y.hom
  have : Surjective o.left := ⟨fun y => ⟨Y.hom y, Subsingleton.elim _ _⟩⟩
  have := reducedOverField Y.hom
  have := isIso_of_isClosedImmersion_of_surjective o.left
  have ho : Y.hom ≫ o.left = 𝟙 _ := by
    apply (cancel_epi o.left).mp
    rw [← Category.assoc, hs, Category.id_comp, Category.comp_id]
  ext1
  calc
    r.left = (r.left ≫ Y.hom) ≫ o.left := by rw [Category.assoc, ho, Category.comp_id]
    _ = (r'.left ≫ Y.hom) ≫ o.left := by rw [Over.w r, Over.w r']
    _ = r'.left := by rw [Category.assoc, ho, Category.comp_id]
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoMul
namespace Projector

private lemma imageLiftSurj {S : Scheme.{0}} {X Y T : Over S}
    (r : X ⟶ Y) [Surjective r.left] (x : T ⟶ Y) :
    ∃ (U : Over S) (p : U ⟶ T) (u : U ⟶ X),
      Function.Surjective p.left ∧ u ≫ r = p ≫ x := by
  let U := Over.mk (pullback.snd r.left x.left ≫ T.hom)
  let p : U ⟶ T := Over.homMk (pullback.snd r.left x.left) rfl
  let u : U ⟶ X := Over.homMk (pullback.fst r.left x.left) (by
    change _ = pullback.snd r.left x.left ≫ T.hom
    rw [← Over.w r, ← Category.assoc, pullback.condition, Category.assoc, Over.w])
  refine ⟨U, p, u, (pullback.snd r.left x.left).surjective, ?_⟩
  ext1
  exact pullback.condition

private lemma imageGroup {K : Type} [Field K] {X F Y : Over (Spec (.of K))}
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ X)]
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ F)]
    (hN : Natural F) (a : Y ⟶ F) [IsOpenImmersion a.left] (r : X ⟶ Y)
    [Surjective r.left] (hr : Lin (r ≫ a)) :
    ∃ _J : ∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ Y), Natural Y ∧ Lin a := by
  have : Mono a := by
    constructor
    intro T x y h
    ext1
    apply (cancel_mono a.left).mp
    exact congrArg (fun u : T ⟶ F => u.left) h
  apply subGroup hN a
  · intro T
    refine ⟨(0 : T ⟶ X) ≫ r, ?_⟩
    rw [Category.assoc]
    exact map_zero (AddMonoidHom.mk' (fun t : T ⟶ X => t ≫ r ≫ a) (hr T))
  · intro T x y
    obtain ⟨U, p, u, hp, hu⟩ := imageLiftSurj r x
    obtain ⟨V, q, v, hq, hv⟩ := imageLiftSurj r (p ≫ y)
    let d := x ≫ a - y ≫ a
    let z := ((q ≫ u) - v) ≫ r
    have hz : z ≫ a = (q ≫ p) ≫ d := by
      have hl : ((q ≫ u) - v) ≫ r ≫ a = (q ≫ u) ≫ r ≫ a - v ≫ r ≫ a :=
        map_sub (AddMonoidHom.mk' (fun t : V ⟶ X => t ≫ r ≫ a) (hr V)) _ _
      have hd : (q ≫ p) ≫ d = (q ≫ p) ≫ x ≫ a - (q ≫ p) ≫ y ≫ a :=
        map_sub (pre hN (q ≫ p)) _ _
      unfold z
      rw [Category.assoc, hl, hd, Category.assoc q u, ← Category.assoc u, hu,
        ← Category.assoc v, hv]
      simp only [Category.assoc]
    have hsub : Set.range d.left ⊆ Set.range a.left := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, rfl⟩ := hp t
      obtain ⟨w, rfl⟩ := hq s
      exact ⟨z.left w, congrArg (fun f : V ⟶ F => f.left w) hz⟩
    let b := IsOpenImmersion.lift a.left d.left hsub
    have hb : b ≫ a.left = d.left := IsOpenImmersion.lift_fac _ _ _
    refine ⟨Over.homMk b (by rw [← Over.w a, ← Category.assoc, hb, Over.w]), ?_⟩
    ext1
    exact hb

end Projector
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order

private lemma dimStrictOnClosedImage {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [IrreducibleSpace V] (f : U → V) (hf : Topology.IsClosedEmbedding f)
    (hi : ¬ Function.Surjective f) {g : ℕ} (hd : topologicalKrullDim V = g) :
    topologicalKrullDim U < g := by
  let Z : IrreducibleCloseds V := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ V, isClosed_univ⟩
  have less (c : IrreducibleCloseds U) : IrreducibleCloseds.map f hf.continuous c < Z := by
    refine lt_of_le_of_ne (Set.subset_univ _) ?_
    intro h
    apply hi
    have ht : closure (f '' (c : Set U)) = Set.univ :=
      congrArg (fun z : IrreducibleCloseds V => (z : Set V)) h
    rw [(hf.isClosedMap _ c.isClosed).closure_eq] at ht
    intro v
    obtain ⟨u, _, hu⟩ := (show v ∈ f '' (c : Set U) by rw [ht]; exact Set.mem_univ _)
    exact ⟨u, hu⟩
  apply krullDim_lt_coe_iff.mpr
  intro l
  let m := LTSeries.map l _ (IrreducibleCloseds.map_strictMono_of_isInducing hf.isInducing)
  let t : LTSeries (IrreducibleCloseds V) := m.snoc Z (less l.last)
  have h : (t.length : WithBot ℕ∞) ≤ g :=
    (Order.LTSeries.length_le_krullDim t).trans hd.le
  exact Nat.cast_le.mp h

private lemma projDim {K : Type} [Field K] {X Y : Over (Spec (.of K))}
    [IrreducibleSpace X.left] [AlgebraicGeometry.IsReduced X.left]
    [IsProper X.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    (g : ℕ) (_hg : 1 ≤ g) (hd : topologicalKrullDim X.left = g)
    (i : Y ⟶ X) [IsClosedImmersion i.left] (hi : ¬Surjective i.left)
    (hy : ¬Subsingleton Y.left) :
    ∃ b : ℕ, 1 ≤ b ∧ b < g ∧ topologicalKrullDim Y.left = b := by
  have hhi : topologicalKrullDim Y.left < g :=
    dimStrictOnClosedImage _ (IsClosedImmersion.isClosedEmbedding i.left)
      (fun hs => hi ⟨hs⟩) hd
  have hlo : 0 < topologicalKrullDim Y.left := by
    apply lt_of_not_ge
    intro h
    have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    have : IsLocallyArtinian Y.left := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
    have : ConnectedSpace Y.left := GeometricallyConnected.connectedSpace_of_subsingleton Y.hom
    apply hy
    exact Set.subsingleton_univ_iff.mp
      (isPreconnected_univ.isDiscrete_iff_subsingleton.mp DiscreteTopology.isDiscrete)
  obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp (bot_le.trans_lt hlo).ne'
  rw [← hu] at hhi hlo
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
    ((show u < (g : ℕ∞) from WithBot.coe_lt_coe.mp hhi).trans_le le_top).ne
  rw [← hb] at hhi hlo hu
  refine ⟨b, ?_, ?_, hu.symm⟩
  · exact_mod_cast hlo
  · exact_mod_cast hhi
end

section
open CategoryTheory AlgebraicGeometry GeoMul

private lemma factorClopen {S : Scheme.{0}} {X F : Over S} (a : X ⟶ F)
    (ha : IsClopen (Set.range a.left)) :
    ∃ (Y : Over S) (j : Y ⟶ F) (r : X ⟶ Y),
      IsOpenImmersion j.left ∧ IsClosedImmersion j.left ∧ Surjective r.left ∧ r ≫ j = a := by
  let U : F.left.Opens := ⟨Set.range a.left, ha.2⟩
  let Y := Over.mk (U.ι ≫ F.hom)
  let j : Y ⟶ F := Over.homMk U.ι rfl
  have hU : Set.range U.ι = Set.range a.left := U.range_ι
  let r₀ := IsOpenImmersion.lift U.ι a.left hU.ge
  have hr₀ : r₀ ≫ U.ι = a.left := IsOpenImmersion.lift_fac ..
  let r : X ⟶ Y := Over.homMk r₀ (by
    change r₀ ≫ U.ι ≫ F.hom = X.hom
    rw [← Category.assoc, hr₀, Over.w])
  refine ⟨Y, j, r, ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsOpenImmersion U.ι)
  · exact IsClosedImmersion.of_isPreimmersion U.ι (hU.symm ▸ ha.1)
  · change Surjective r₀
    constructor
    intro y
    obtain ⟨x, hx⟩ := hU.le (show U.ι y ∈ Set.range U.ι from ⟨y, rfl⟩)
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hr₀, hx]
  · exact Over.OverMorphism.ext hr₀

private lemma openImage {K : Type} [Field K] [CharZero K] {X F : Over (Spec (.of K))}
    [∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ X)]
    [∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ F)]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [Smooth F.hom] [IsProper F.hom]
    (hX : GeoMul.Natural X) (hF : GeoMul.Natural F) (n : ℕ) (hn : 1 ≤ n)
    (a : X ⟶ F) (i : F ⟶ X) (h : i ≫ a = n • (𝟙 F : F ⟶ F)) (ha : Projector.Lin a) :
    ∃ (Y : Over (Spec (.of K))) (j : Y ⟶ F) (r : X ⟶ Y),
      IsOpenImmersion j.left ∧ IsClosedImmersion j.left ∧ Surjective r.left ∧ r ≫ j = a := by
  let mF := n • (𝟙 F : F ⟶ F)
  let mX := n • (𝟙 X : X ⟶ X)
  have : Etale mF.left := sqCombine hF n (uniqueRoot hF n hn)
  have : Etale mX.left := sqCombine hX n (uniqueRoot hX n hn)
  have := GeoMul.mulSurjective mX
  have hcomm : mX ≫ a = a ≫ mF := by
    let A : (X ⟶ X) →+ (X ⟶ F) := AddMonoidHom.mk' (fun z => z ≫ a) (ha X)
    change A (n • (𝟙 X : X ⟶ X)) = _
    rw [map_nsmul, Projector.ncomp hF]
    change n • (𝟙 X ≫ a) = _
    rw [Category.id_comp]
  have heq : Set.range a.left = Set.range mF.left := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := mX.left.surjective x
      refine ⟨a.left y, ?_⟩
      have he : mX.left ≫ a.left = a.left ≫ mF.left := congrArg Over.Hom.left hcomm
      rw [← Scheme.Hom.comp_apply, ← he, Scheme.Hom.comp_apply]
    · rintro _ ⟨y, rfl⟩
      have he : i.left ≫ a.left = mF.left := congrArg Over.Hom.left h
      exact ⟨i.left y, by rw [← Scheme.Hom.comp_apply, he]⟩
  have : IsProper a.left :=
    (IsProper.comp_iff (g := F.hom)).mp (by rw [Over.w]; infer_instance)
  apply factorClopen a
  exact ⟨a.left.isClosedMap.isClosed_range, heq.symm ▸ mF.left.isOpenMap.isOpen_range⟩
end

section
open CategoryTheory AlgebraicGeometry Limits GeoMul
namespace Projector
variable {K : Type} [Field K] {X F Y T : Over (Spec (.of K))}
  [G : ∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ X)]

private lemma lin_comp {A B C : Over (Spec (.of K))}
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ A)]
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ B)]
    [∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ C)]
    (r : A ⟶ B) (i : B ⟶ C) (hr : Lin r) (hi : Lin i) : Lin (r ≫ i) := by
  intro T x y
  unfold Lin at hi hr
  rw [← Category.assoc, hr, hi, Category.assoc, Category.assoc]

private lemma imageDim [CharZero K] [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [J : ∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ Y)]
    [Smooth Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    (hN : Natural X) (g : ℕ) (hg : 1 ≤ g) (hd : topologicalKrullDim X.left = g)
    (f w : X ⟶ X) (h0 : f ≠ 0) (hw : f ≠ w)
    (i : Y ⟶ X) [IsClosedImmersion i.left] (hi : Lin i) (r : X ⟶ Y)
    (hr : r ≫ i = f) (he : i ≫ f = i ≫ w) :
    ∃ b : ℕ, 1 ≤ b ∧ b < g ∧ topologicalKrullDim Y.left = b := by
  have := reducedOverField X.hom
  have := groupIrred hN
  apply projDim g hg hd i
  · intro hu
    have := isIso_of_isClosedImmersion_of_surjective i.left
    apply hw
    ext1
    apply (cancel_epi i.left).mp
    exact congrArg (fun t => t.left) he
  · intro hu
    apply h0
    rw [← hr, trivialImage 0 r 0]
    exact map_zero (AddMonoidHom.mk' (fun z : X ⟶ Y => z ≫ i) (hi X))

private lemma project [CharZero K] [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (hN : Natural X) (g : ℕ) (hg : 1 ≤ g) (hd : topologicalKrullDim X.left = g)
    (n : ℕ) (hn : 1 ≤ n) (f : X ⟶ X) (hf : Lin f) (hff : f ≫ f = n • f)
    (h0 : f ≠ 0) (hw : f ≠ n • (𝟙 X : X ⟶ X)) :
    ∃ (b : ℕ), 1 ≤ b ∧ b < g ∧
      ∃ (Y : Over (Spec (.of K)))
        (_J : ∀ U : Over (Spec (.of K)), AddCommGroup (U ⟶ Y)),
        (IsProper Y.hom ∧ Smooth Y.hom ∧ GeometricallyConnected Y.hom ∧ Natural Y) ∧
        topologicalKrullDim Y.left = b ∧
        ∃ i : Y ⟶ X, IsClosedImmersion i.left ∧ Lin i ∧
        ∃ r : X ⟶ Y, Lin r ∧ Surjective r.left ∧ r ≫ i = f := by
  let w := n • (𝟙 X : X ⟶ X)
  let F := equalizer f w
  let i : F ⟶ X := equalizer.ι f w
  have hcl : IsClosedImmersion i.left := isClosedImmersion_equalizer_ι_left f w
  have : IsProper F.hom := by rw [← Over.w i]; infer_instance
  have : Smooth F.hom := smoothOfLift i (liftEqualizer hN n hn f hf hff)
  obtain ⟨J, hF, hi⟩ := eqGroup hN n f hf
  have he : i ≫ f = i ≫ w := equalizer.condition f w
  have hfw : f ≫ f = f ≫ w := hff.trans (ncomp hN n f).symm
  let a : X ⟶ F := equalizer.lift f hfw
  have hai : a ≫ i = f := equalizer.lift_ι f hfw
  have ha : Lin a := lin_transfer a i hi (by rw [hai]; exact hf)
  have hia : i ≫ a = n • (𝟙 F : F ⟶ F) := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hai, he]
    have hmul := map_nsmul (AddMonoidHom.mk' (fun z : F ⟶ F => z ≫ i) (hi F)) n (𝟙 F)
    change (n • (𝟙 F : F ⟶ F)) ≫ i = n • (𝟙 F ≫ i) at hmul
    rw [hmul, Category.id_comp]
    exact ncomp hN n i
  obtain ⟨Y, j, r, hj, hj', hs, hr⟩ := openImage hN hF n hn a i hia ha
  have : Mono j := by
    constructor
    intro T x y h
    ext1
    apply (cancel_mono j.left).mp
    exact congrArg (fun u : T ⟶ F => u.left) h
  have : IsProper Y.hom := by rw [← Over.w j]; infer_instance
  have : Smooth Y.hom := by rw [← Over.w j]; infer_instance
  have : GeometricallyConnected Y.hom := geoConnSurj r
  have hraj : Lin (r ≫ j) := by rw [hr]; exact ha
  obtain ⟨L, hY, hjlin⟩ := imageGroup hF j r hraj
  have hji : Lin (j ≫ i) := lin_comp j i hjlin hi
  have hcl' : IsClosedImmersion (j ≫ i).left := IsClosedImmersion.comp j.left i.left
  have hrji : r ≫ j ≫ i = f := by rw [← Category.assoc, hr, hai]
  have he' : (j ≫ i) ≫ f = (j ≫ i) ≫ w := by rw [Category.assoc, he, Category.assoc]
  obtain ⟨b, hb, hb', hdim⟩ := imageDim hN g hg hd f w h0 hw (j ≫ i) hji r hrji he'
  exact ⟨b, hb, hb', Y, L, ⟨inferInstance, inferInstance, inferInstance, hY⟩, hdim,
    j ≫ i, hcl', hji, r, lin_transfer r j hjlin hraj, hs, hrji⟩

end Projector

theorem Conjectures.Erdos.MerelProjectorImage : (by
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
    let lin := fun {U V : O} (A : ∀ T : O, AddCommGroup (H T U))
        (B : ∀ T : O, AddCommGroup (H T V)) (h : H U V) =>
      ∀ (T : O) (x y : H T U), m (@Add.add _ (A T).toAdd x y) h =
        @Add.add _ (B T).toAdd (m x h) (m y h)
    letI : AddCommGroup (H X X) := G X
    ∀ (n : ℕ), 1 ≤ n → ∀ f : H X X, lin G G f →
    m f f = n • f → f ≠ 0 → f ≠ n • (CategoryTheory.CategoryStruct.id X : H X X) →
    ∃ (b : ℕ), 1 ≤ b ∧ b < g ∧
    ∃ (Y : O) (J : ∀ T : O, AddCommGroup (H T Y)), AV Y J ∧
    topologicalKrullDim Y.left = b ∧
    ∃ i : H Y X, AlgebraicGeometry.IsClosedImmersion i.left ∧ lin J G i ∧
    ∃ r : H X Y, lin G J r ∧ AlgebraicGeometry.Surjective r.left ∧ m r i = f) := by
  classical
  intro K _ _ g hg S O H m pt AV X G hAV hd lin n hn f hf hff h0 hw
  have : IsProper X.hom := hAV.1
  have : Smooth X.hom := hAV.2.1
  have : GeometricallyConnected X.hom := hAV.2.2.1
  exact Projector.project (X := X) hAV.2.2.2 g hg hd n hn f hf hff h0 hw
end
