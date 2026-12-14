import Mathlib
import Conjectures.Erdos.MerelFrobeniusEtale

set_option maxHeartbeats 1500000 in
private theorem mfsOwnCountFromEtale : (by
  classical
  exact
    ∀ (F A : Type) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
      [Module.Finite F A] [Algebra.Etale F A],
    Set.encard (Set.univ : Set (A →ₐ[F] F)) = (Module.finrank F A : ENat)) := by
  classical
  intro F A _ _ _ _ _ _
  let _ : IsArtinianRing A := IsArtinianRing.of_finite F A
  let _ : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  let e : A ≃ₐ[F] (PrimeSpectrum A → F) :=
    Algebra.FormallyEtale.equivPiOfIsSepClosed F A
  let proj (p : PrimeSpectrum A) : A →ₐ[F] F :=
    (Pi.evalAlgHom F (fun _ : PrimeSpectrum A => F) p).comp e.toAlgHom
  have hf : Function.Bijective proj := by
    constructor
    · intro p q h
      by_contra hpq
      let a := e.symm (Pi.single p (1 : F))
      have hh : e a p = e a q := congrArg (fun f : A →ₐ[F] F => f a) h
      have ea : e a = Pi.single p (1 : F) := e.apply_symm_apply _
      rw [ea, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hpq)] at hh
      exact one_ne_zero hh
    · intro f
      let p : PrimeSpectrum F := ⟨⊥, inferInstance⟩
      refine ⟨p.comap f, ?_⟩
      ext x
      change e x (p.comap f) = f x
      exact (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap f x p).trans
        (Algebra.FormallyEtale.equivPiOfIsSepClosed_self_apply (f x) p)
  let q := Equiv.ofBijective proj hf
  let _ : Fintype (A →ₐ[F] F) := Fintype.ofEquiv (PrimeSpectrum A) q
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Fintype.card_congr q]
  exact congrArg (fun n : ℕ => (n : ENat))
    ((Module.finrank_fintype_fun_eq_card F).symm.trans e.toLinearEquiv.finrank_eq.symm)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MFSLocalSections

private noncomputable def liftSections {X Y T : Scheme.{0}} (f : X ⟶ Y) (p : T ⟶ Y) :
    {x : T ⟶ X // x ≫ f = p} ≃
      {s : T ⟶ pullback f p // s ≫ pullback.snd f p = 𝟙 T} where
  toFun x := ⟨pullback.lift (f := f) (g := p) x.1 (𝟙 T) (by rw [x.2, Category.id_comp]),
    pullback.lift_snd _ _ _⟩
  invFun s := ⟨s.1 ≫ pullback.fst f p, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.2, Category.id_comp]⟩
  left_inv x := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv s := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans s.2.symm

set_option maxHeartbeats 1400000 in
private lemma sections {F : Type} [Field F] [IsAlgClosed F]
    {S : Scheme.{0}} [IsAffine S] (g : S ⟶ Spec (CommRingCat.of F))
    [IsFinite g] [Etale g] (d : ℕ) (hd : ∀ t, g.finrank t = d) :
    ENat.card {s : Spec (CommRingCat.of F) ⟶ S // s ≫ g = 𝟙 _} = (d : ENat) := by
  classical
  let A : CommRingCat := Γ(S, ⊤)
  let e : S ≅ Spec A := S.isoSpec
  let u : CommRingCat.of F ⟶ A := Spec.preimage (e.inv ≫ g)
  let _ : Algebra F A := u.hom.toAlgebra
  have h : Spec.algebraMap F A = e.inv ≫ g := Spec.map_preimage _
  have hF : IsFinite (Spec.algebraMap F A) := by rw [h]; infer_instance
  have hE : Etale (Spec.algebraMap F A) := by rw [h]; infer_instance
  have hfin : Module.Finite F A := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap F A))).mp hF)
  have het : Algebra.Etale F A := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap F A))).mp hE)
  have hr : Module.finrank F A = d := by
    let t : PrimeSpectrum F := ⟨⊥, inferInstance⟩
    have eq : (Spec.algebraMap F A).finrank t = d := by
      rw [h, Scheme.Hom.finrank_comp_left_of_isIso]
      exact hd t
    change (Spec.map (CommRingCat.ofHom (algebraMap F A))).finrank t = d at eq
    rw [Scheme.Hom.finrank_SpecMap_algebraMap F A t,
      Module.rankAtStalk_eq_finrank_of_free] at eq
    exact eq
  let E : (Spec (CommRingCat.of F) ⟶ S) ≃ (Spec (CommRingCat.of F) ⟶ Spec A) :=
    { toFun := fun s => s ≫ e.hom
      invFun := fun s => s ≫ e.inv
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have hE' : {s : Spec (CommRingCat.of F) ⟶ S // s ≫ g = 𝟙 _} ≃ (A →ₐ[F] F) := by
    refine (E.subtypeEquiv ?_).trans (Spec.homEquivAlgHom (R := F) (A := A) (B := F))
    intro s
    change s ≫ g = 𝟙 _ ↔ (s ≫ e.hom) ≫ Spec.algebraMap F A = Spec.algebraMap F F
    have hi : Spec.algebraMap F F = 𝟙 _ := Spec.map_id _
    rw [h, hi, Category.assoc, e.hom_inv_id_assoc]
  have he := mfsOwnCountFromEtale F A
  rw [Set.encard_univ, hr] at he
  exact (ENat.card_congr hE').trans he

end MFSLocalSections

set_option maxHeartbeats 700000 in
theorem MFSLocalSections.pointCount : (
by
  classical
  exact
    ∀ (F : Type) [Field F] [IsAlgClosed F],
    let T := AlgebraicGeometry.Spec (CommRingCat.of F)
    ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom X Y),
    AlgebraicGeometry.IsFinite f → AlgebraicGeometry.Etale f →
    ∀ d : ℕ, (∀ y : Y, AlgebraicGeometry.Scheme.Hom.finrank f y = d) →
    ∀ p : Quiver.Hom T Y,
    Set.encard {x : Quiver.Hom T X | CategoryTheory.CategoryStruct.comp x f = p} = (d : ENat)
) := by
  classical
  intro F _ _ T X Y f hf he d hd p
  refine (ENat.card_congr (MFSLocalSections.liftSections f p)).trans ?_
  apply MFSLocalSections.sections (F := F) (pullback.snd f p) d
  intro t
  rw [Scheme.Hom.finrank_pullback_snd, hd]

namespace MerelFrobSupport

open Polynomial

private lemma force_unit (m t : ℤ)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 1 + 3 * (m * t) → (p : ℤ) ∣ m) :
    1 + 3 * (m * t) = 1 := by
  let u : ℤ := 1 + 3 * (m * t)
  have hu : u.natAbs = 1 := by
    by_contra he
    obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd he
    have hd : (p : ℤ) ∣ u := by
      have h' : (p : ℤ) ∣ (u.natAbs : ℤ) := by exact_mod_cast hpu
      rwa [Int.natCast_natAbs,dvd_abs] at h'
    have hm := h p hp hd
    have h1 : (p : ℤ) ∣ 1 := by
      have hh := dvd_sub hd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hm t) 3)
      simpa only [u,add_sub_cancel_right] using hh
    exact hp.not_dvd_one (by exact_mod_cast h1)
  unfold u at hu
  omega

set_option maxHeartbeats 800000 in
private lemma schur (R : ℤ[X]) (hr : R.eval 1 ≠ 0)
    (q : ℕ) (hq : 0 < q) (m : ℤ) (hm : m ≠ 0)
    (h : ∀ n : ℕ, Nat.Coprime n q → ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ R.eval (n : ℤ) → (p : ℤ) ∣ m) :
    R = C (R.eval 1) := by
  let b := R.eval 1
  let d := 3 * b.natAbs ^ 2 * m.natAbs ^ 2
  let n (k : ℕ) : ℕ := 1 + q * (d*k)
  have hb : b ≠ 0 := hr
  have hd : 0 < d := by
    have hb' : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    have hm' : 0 < m.natAbs := Int.natAbs_pos.mpr hm
    unfold d
    positivity
  have inj : Function.Injective (fun k => (n k : ℤ)) := by
    intro a c h'
    have ha : n a = n c := Int.ofNat_inj.mp h'
    exact Nat.eq_of_mul_eq_mul_left hd
      (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel ha))
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective inj).mono ?_)
  rintro _ ⟨k,rfl⟩
  rw [Set.mem_ofPred_eq,eval_C]
  have hc : Nat.Coprime (n k) q := (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
  obtain ⟨v,hv⟩ := Polynomial.sub_dvd_eval_sub (n k : ℤ) 1 R
  let t := (q : ℤ) * b * m * k * v
  have hn : (n k : ℤ) = 1 + q * (3 * b^2 * m^2 * (k : ℤ)) := by
    simp only [n,d,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
      Int.natCast_natAbs,sq_abs]
  have he : R.eval (n k : ℤ) = b * (1 + 3 * (m * t)) := by
    calc
      _ = b + ((n k : ℤ) - 1) * v := by rw [← hv]; unfold b; ring
      _ = _ := by rw [hn]; unfold t; ring
  have hu := force_unit m t (by
    intro p hp hpu
    apply h (n k) hc p hp
    rw [he]
    exact dvd_mul_of_dvd_right hpu _)
  rw [he,hu,mul_one]

set_option maxHeartbeats 950000 in
lemma support (P Q : ℤ[X]) (hP : P.Monic) (hp1 : P.eval 1 ≠ 0)
    (q : ℕ) (hq : 0 < q)
    (h : ∀ n : ℕ, Nat.Coprime n q → ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ P.eval (n : ℤ) → (p : ℤ) ∣ Q.eval (n : ℤ)) :
    ∀ z : ℂ, Polynomial.aeval z P = 0 → Polynomial.aeval z Q = 0 := by
  intro z hz
  by_contra hqz
  let R := minpoly ℤ z
  let ι := algebraMap ℤ ℚ
  have hi : IsIntegral ℤ z := ⟨P,hP,hz⟩
  have hr : R ∣ P := minpoly.isIntegrallyClosed_dvd hi hz
  have hr1 : R.eval 1 ≠ 0 := by
    intro he
    exact hp1 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hr he)
  have heq : R.map ι = minpoly ℚ z :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi).symm
  have hcop : IsCoprime (R.map ι) (Q.map ι) := by
    rw [heq]
    apply (minpoly.irreducible (show IsIntegral ℚ z from hi.tower_top)).coprime_iff_not_dvd.mpr
    intro hd
    apply hqz
    rw [Polynomial.aeval_eq_aeval_map (φ := ι)
      (show (algebraMap ℚ ℂ).comp ι = algebraMap ℤ ℂ from (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm)]
    obtain ⟨a,ha⟩ := hd
    rw [ha,map_mul,minpoly.aeval,zero_mul]
  have hm : R.resultant Q ≠ 0 := by
    have hn := Polynomial.resultant_ne_zero _ _ hcop
    have hi' : Function.Injective ι := Int.cast_injective
    rw [natDegree_map_eq_of_injective hi',natDegree_map_eq_of_injective hi',resultant_map_map] at hn
    exact fun e => hn (by rw [e,map_zero])
  have hdeg : 0 < R.natDegree := minpoly.natDegree_pos hi
  obtain ⟨A,B,_,_,hAB⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    R Q le_rfl le_rfl (.inl hdeg.ne')
  have hc := schur R hr1 q hq (R.resultant Q) hm (by
    intro n hn p hp hpr
    have hpq := h n hn p hp (dvd_trans hpr (Polynomial.eval_dvd hr))
    have e := congrArg (Polynomial.eval (n : ℤ)) hAB
    rw [eval_add,eval_mul,eval_mul,eval_C] at e
    rw [← e]
    exact dvd_add (dvd_mul_of_dvd_left hpr _) (dvd_mul_of_dvd_left hpq _))
  rw [hc,natDegree_C] at hdeg
  exact (lt_irrefl 0) hdeg

end MerelFrobSupport

open AlgebraicGeometry CategoryTheory

namespace MerelFrobSupport

variable {K : CommRingCat.{0}} (X : Over (Spec K))
variable (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
  (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
    f ≫ (@Add.add _ (G Z).toAdd u v) =
    @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))

noncomputable def pull {Y Z : Over (Spec K)} (f : Y ⟶ Z) :
    let _ := G Z
    let _ := G Y
    (Z ⟶ X) →+ (Y ⟶ X) :=
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  { toFun := fun u => f ≫ u
    map_add' := hG Y Z f
    map_zero' := by
      have h : f ≫ ((0 : Z ⟶ X) + 0) = f ≫ (0 : Z ⟶ X) + f ≫ (0 : Z ⟶ X) :=
        hG Y Z f _ _
      rw [add_zero] at h
      exact add_eq_left.mp h.symm }

lemma divides {V : Type*} [AddCommGroup V] (a : V →+ V) (n : ℕ)
    (Q : Polynomial ℤ)
    (hQ : ∀ x : V, (∑ i ∈ Q.support, Q.coeff i • ((fun z : V => a z)^[i] x)) = 0)
    (δ : V →+ V) (he : ∀ x, δ x = n • x - a x) (d : ℕ)
    (hd : Set.encard {x : V | δ x = 0} = (d : ENat)) :
    (d : ℤ) ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (d : ℤ) → (p : ℤ) ∣ Q.eval n := by
  classical
  have _ : Finite δ.ker := (Set.finite_of_encard_eq_coe hd).to_subtype
  have hk : Nat.card δ.ker = d := by
    have hc := congrArg ENat.toNat hd
    rw [Set.encard,ENat.toNat_card,ENat.toNat_natCast] at hc
    exact hc
  refine ⟨?_,?_⟩
  · rw [← hk]
    exact_mod_cast (Nat.card_pos (α := δ.ker)).ne'
  intro p hp hpd
  have _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Nat.card δ.ker := by rw [hk]; exact_mod_cast hpd
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have hy : a x = n • (x : V) := by
    have hy' : δ x = 0 := x.property
    rw [he,sub_eq_zero] at hy'
    exact hy'.symm
  have it (i : ℕ) : (fun z : V => a z)^[i] (x : V) = n^i • (x : V) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih]
      rw [map_nsmul,hy,← mul_smul,pow_succ]
  have ht : Q.eval (n : ℤ) • (x : V) = 0 := by
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.sum_smul]
    have e := hQ (x : V)
    simp_rw [it] at e
    simpa only [mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul] using e
  have ht' : Q.eval (n : ℤ) • x = 0 := by
    apply Subtype.ext
    exact ht
  rw [← hx]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr ht'

end MerelFrobSupport

open MerelFrobSupport

set_option maxHeartbeats 2400000 in
theorem Conjectures.Erdos.MerelFrobeniusSupport : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let L := AlgebraicClosure K
    let q := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K L)))
    let π := AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom)
    ∀ g : ℕ, 1 ≤ g →
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let frob := fun F : H X X => ∀ x : H q X,
      (m x F).left = CategoryTheory.CategoryStruct.comp π x.left
    ∀ F : H X X, frob F →
    letI : AddCommGroup (H X X) := G X
    let D := fun n : ℕ => n • (CategoryTheory.CategoryStruct.id X : H X X) - F
    let degree := fun P : Polynomial ℤ =>
      P.Monic ∧ P.natDegree = 2*g ∧
      ∀ n : ℕ, Nat.Coprime n (Fintype.card K) →
        ∀ y : X.left, P.eval (n : ℤ) = (AlgebraicGeometry.Scheme.Hom.finrank (D n).left y : ℤ)
    letI : AddCommGroup (H q X) := G q
    let kills := fun Q : Polynomial ℤ => ∀ x : H q X,
      (∑ i ∈ Q.support, Q.coeff i • ((fun z : H q X => m z F)^[i] x)) = 0
    ∀ P Q : Polynomial ℤ, degree P → kills Q →
      ∀ z : ℂ, Polynomial.aeval z P = 0 → Polynomial.aeval z Q = 0) := by
  classical
  intro K _ _ S O H m _pt L q π g hg AV X G hX hx frob F hf D degree kills P Q hP hQ
  let _ : AddCommGroup (H q X) := G q
  let _ : AddCommGroup (H X X) := G X
  have hπ : π ≫ q.hom = q.hom := by
    change Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact (FiniteField.frobeniusAlgHom K L).commutes z
  let t : H q q := Over.homMk π hπ
  let a : H q X →+ H q X := pull X G hX.2.2.2 t
  have e (x : H q X) : x ≫ F = a x := Over.OverMorphism.ext (hf x)
  have kill : ∀ x : H q X, (∑ i ∈ Q.support, Q.coeff i •
      ((fun z : H q X => a z)^[i] x)) = 0 := by
    change ∀ x : H q X, (∑ i ∈ Q.support, Q.coeff i •
      ((fun z : H q X => z ≫ F)^[i] x)) = 0 at hQ
    rw [funext e] at hQ
    exact hQ
  have step (n : ℕ) (hn : Nat.Coprime n (Fintype.card K)) :
      P.eval (n : ℤ) ≠ 0 ∧ ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ P.eval (n : ℤ) → (p : ℤ) ∣ Q.eval (n : ℤ) := by
    let f := D n
    obtain ⟨hfin,het⟩ := Conjectures.Erdos.MerelFrobeniusEtale K g hg X G hX hx F hf n hn
    let z : H q X := 0
    let d := f.left.finrank (z.left (IsLocalRing.closedPoint L))
    have ep : P.eval (n : ℤ) = (d : ℤ) := hP.2.2 n hn (z.left (IsLocalRing.closedPoint L))
    have hr (v : X.left) : f.left.finrank v = d :=
      Int.ofNat_inj.mp ((hP.2.2 n hn v).symm.trans ep)
    let δ : H q X →+ H q X := n • AddMonoidHom.id _ - a
    have eδ (v : H q X) : δ v = n • v - a v := rfl
    have act (x : H q X) : x ≫ f = δ x := by
      let l := pull X G hX.2.2.2 x
      change l (n • (𝟙 X : H X X) - F) = _
      rw [map_sub,map_nsmul,eδ]
      change n • (x ≫ 𝟙 X) - (x ≫ F) = _
      rw [Category.comp_id,e]
    let raw : H q X → (q.left ⟶ X.left) := fun x => x.left
    have inj : Function.Injective raw := fun _ _ h => Over.OverMorphism.ext h
    have him : raw '' {x : H q X | δ x = z} =
        {x : q.left ⟶ X.left | x ≫ f.left = z.left} := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact congrArg raw ((act v).trans hv)
      · intro h
        change x ≫ f.left = z.left at h
        have hw : x ≫ X.hom = q.hom := by
          have hw' := congrArg (fun b => b ≫ X.hom) h
          simpa only [Category.assoc,Over.w] using hw'
        let u : H q X := Over.homMk x hw
        refine ⟨u,?_,rfl⟩
        change δ u = z
        rw [← act]
        exact inj h
    rw [ep]
    refine MerelFrobSupport.divides a n Q kill δ eδ d ?_
    change Set.encard {x : H q X | δ x = z} = _
    rw [← inj.encard_image,him]
    exact MFSLocalSections.pointCount L X.left X.left f.left hfin het d hr z.left
  have hp1 : P.eval 1 ≠ 0 := by simpa only [Nat.cast_one] using (step 1 (Nat.coprime_one_left _)).1
  exact MerelFrobSupport.support P Q hP.1 hp1 _ Fintype.card_pos (fun n hn => (step n hn).2)
