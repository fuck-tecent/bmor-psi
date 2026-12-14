import Mathlib

namespace MERLocalFinite

private lemma ringQuasi {R S : Type} [CommRing R] [CommRing S] (u : R →+* S)
    (hf : u.FiniteType) (hu : u.FormallyUnramified) : u.QuasiFinite := by
  algebraize [u]
  change Algebra.QuasiFinite R S
  refine ⟨fun P _ => ?_⟩
  exact Algebra.FormallyUnramified.finite_of_free P.ResidueField (P.Fiber S)

open CategoryTheory AlgebraicGeometry

lemma quasi {X Y : Scheme.{0}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] : LocallyQuasiFinite f := by
  refine ⟨fun {_} hU {_} hV e => ?_⟩
  exact ringQuasi _ (f.finiteType_appLE hU hV e) (f.formallyUnramified_appLE hU hV e)

lemma finite {T X : Scheme.{0}} (g : X ⟶ T) [IsProper g] (f : X ⟶ X)
    (hw : f ≫ g = g) [FormallyUnramified f] : IsFinite f := by
  have hcomp : IsProper (f ≫ g) := by rw [hw]; infer_instance
  have hprop : IsProper f := IsProper.of_comp f g
  have hq := quasi f
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end MERLocalFinite

open CategoryTheory AlgebraicGeometry

namespace MERLocalFinite

set_option maxHeartbeats 1300000 in
lemma interpolation (n : ℕ) {R S : CommRingCat.{0}} (φ : R ⟶ S)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥) :
    ∃ (D : CommRingCat.{0}) (d : R ⟶ D) (π : Option (Fin n) → (D ⟶ R)) (δ : D ⟶ R),
      (∀ i, d ≫ π i = 𝟙 R) ∧ (d ≫ δ = 𝟙 R) ∧
      (∀ x y : D, (∀ i, π i x = π i y) → x = y) ∧
      (∀ x : D, π none x = 0 → x*x=0) ∧
      (∀ (B : CommRingCat.{0}) (h : Option (Fin n) → (B ⟶ R)),
        (∀ i, h i ≫ φ = h none ≫ φ) → ∃ q : B ⟶ D, ∀ i, q ≫ π i = h i) ∧
      (∀ x : D, δ x = π none x + ∑ i : Fin n, (π (some i) x - π none x)) := by
  classical
  have nullMul {a b : R} (ha : φ.hom a = 0) (hb : φ.hom b = 0) : a * b = 0 := by
    have hh : a*b ∈ RingHom.ker φ.hom ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr ha) (RingHom.mem_ker.mpr hb)
    rwa [hker, Ideal.mem_bot] at hh
  let r (i : Option (Fin n)) : (Option (Fin n) → R) →+* S :=
    φ.hom.comp (Pi.evalRingHom (fun _ => R) i)
  let D : Subring (Option (Fin n) → R) := ⨅ i, (r i).eqLocus (r none)
  have hD (x : Option (Fin n) → R) : x ∈ D ↔ ∀ i, φ.hom (x i) = φ.hom (x none) := by
    unfold D
    rw [Subring.mem_iInf]
    exact Iff.rfl
  let d : R →+* D :=
    { toFun := fun x => ⟨fun _ => x, (hD _).mpr (fun _ => rfl)⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let π (i : Option (Fin n)) : D →+* R :=
    { toFun := fun x => x.1 i
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let w (x : D) := ∑ i : Fin n, (π (some i) x - π none x)
  have hw (x : D) (i : Fin n) : φ.hom (π (some i) x - π none x) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (hD _).mp x.2 (some i)
  have hz (x : D) : φ.hom (w x) = 0 := by
    unfold w
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hw x i
  have wm (x y : D) : w (x*y) = π none x * w y + w x * π none y := by
    unfold w
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]
    linear_combination nullMul (hw x i) (hw y i)
  have wa (x y : D) : w (x+y) = w x + w y := by
    unfold w
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add]
    ring
  let δ : D →+* R :=
    { toFun := fun x => π none x + w x
      map_zero' := by simp [w]
      map_one' := by simp [w]
      map_add' := by
        intro x y
        rw [map_add, wa]
        ring
      map_mul' := by
        intro x y
        rw [map_mul, wm]
        linear_combination -nullMul (hz x) (hz y) }
  refine ⟨CommRingCat.of D, CommRingCat.ofHom d, fun i => CommRingCat.ofHom (π i),
    CommRingCat.ofHom δ, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro i
    exact CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change x + ∑ _i : Fin n, (x - x) = x
    simp
  · intro x y h
    exact Subtype.ext (funext h)
  · intro x hx
    have h (i : Option (Fin n)) : φ.hom (π i x) = 0 := by
      have h' : φ.hom (π i x) = φ.hom (π none x) := (hD _).mp x.2 i
      change π none x = 0 at hx
      rw [h', hx, map_zero]
    exact Subtype.ext (funext fun i => nullMul (h i) (h i))
  · intro B h hh
    let q : B →+* D :=
      { toFun := fun b => ⟨fun i => h i b, (hD _).mpr (fun i => congrArg (fun g : B ⟶ S => g b) (hh i))⟩
        map_zero' := Subtype.ext (funext fun i => map_zero (h i).hom)
        map_one' := Subtype.ext (funext fun i => map_one (h i).hom)
        map_mul' := fun b c => Subtype.ext (funext fun i => map_mul (h i).hom b c)
        map_add' := fun b c => Subtype.ext (funext fun i => map_add (h i).hom b c) }
    exact ⟨CommRingCat.ofHom q, fun _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl)⟩

end MERLocalFinite

open CategoryTheory AlgebraicGeometry

namespace MERLocalFinite

lemma coverOfThickening {R T : CommRingCat.{0}} (φ : R ⟶ T)
    (hs : Function.Surjective φ) (hk : ∀ x : R, φ x = 0 → x*x = 0) :
    Function.Surjective (Spec.map φ) := by
  change Function.Surjective (PrimeSpectrum.comap φ.hom)
  intro p
  change p ∈ Set.range (PrimeSpectrum.comap φ.hom)
  rw [range_comap_of_surjective T φ.hom hs, PrimeSpectrum.mem_zeroLocus]
  intro x hx
  have h : x * x ∈ p.asIdeal := by
    rw [hk x (RingHom.mem_ker.mp hx)]
    exact p.asIdeal.zero_mem
  exact (p.isPrime.mem_or_mem h).elim id id

lemma liftToAffine {R B : CommRingCat.{0}} {X : Scheme.{0}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (u : Spec R ⟶ X)
    (hu : Set.range u ⊆ Set.range j) : ∃ a : B ⟶ R, Spec.map a ≫ j = u := by
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j u hu)
  exact ⟨a,by rw [ha, IsOpenImmersion.lift_fac]⟩

lemma liftByProjection {R D B : CommRingCat.{0}} {X : Scheme.{0}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (p : D ⟶ R) (hp : Function.Surjective (Spec.map p))
    (u : Spec D ⟶ X) (v : Spec R ⟶ X) (hu : Spec.map p ≫ u = v)
    (hv : Set.range v ⊆ Set.range j) : ∃ a : B ⟶ D, Spec.map a ≫ j = u := by
  apply liftToAffine j
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := hp x
  apply hv
  exact ⟨y,congrArg (fun f : Spec R ⟶ X => f y) hu.symm⟩

lemma coordinates {R D B : CommRingCat.{0}} {X : Scheme.{0}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (a : B ⟶ D) (b : B ⟶ R) (p : D ⟶ R)
    (h : Spec.map p ≫ Spec.map a ≫ j = Spec.map b ≫ j) : a ≫ p = b := by
  rw [← Spec.map_comp_assoc, cancel_mono, Spec.map_inj] at h
  exact h

lemma joint {D R T : CommRingCat.{0}} {n : ℕ} (π : Option (Fin n) → (D ⟶ R))
    (hπ : ∀ x y : D, (∀ i, π i x = π i y) → x = y)
    (a b : Spec D ⟶ Spec T) (h : ∀ i, Spec.map (π i) ≫ a = Spec.map (π i) ≫ b) :
    a = b := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective a
  obtain ⟨b,rfl⟩ := Spec.map_surjective b
  apply congrArg Spec.map
  refine CommRingCat.hom_ext (RingHom.ext fun x => hπ _ _ fun i => ?_)
  have hi := h i
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at hi
  exact congrArg (fun t : T ⟶ R => t x) hi

lemma coordSingle {B R D : CommRingCat.{0}} {n : ℕ}
    (π : Option (Fin n) → (D ⟶ R)) (δ : D ⟶ R)
    (hδ : ∀ x : D, δ x = π none x + ∑ i : Fin n, (π (some i) x - π none x))
    (l : Fin n) (a : B ⟶ D) (b c : B ⟶ R)
    (ha : ∀ i, a ≫ π i = if i = some l then c else b) : a ≫ δ = c := by
  classical
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  change δ (a x) = c x
  have h (i : Option (Fin n)) : π i (a x) = (if i = some l then c else b) x :=
    congrArg (fun t : B ⟶ R => t x) (ha i)
  rw [hδ, Finset.sum_eq_single l]
  · rw [h none, h (some l)]
    simp
  · intro i _ hi
    rw [h (some i), h none]
    simp [hi]
  · simp

lemma coordAll {B R D : CommRingCat.{0}} {n : ℕ}
    (π : Option (Fin n) → (D ⟶ R)) (δ : D ⟶ R)
    (hδ : ∀ x : D, δ x = π none x + ∑ i : Fin n, (π (some i) x - π none x))
    (a : B ⟶ D) (b c : B ⟶ R) (hb : a ≫ π none = b)
    (hc : ∀ i, a ≫ π (some i) = c) (hd : a ≫ δ = b) (hn : IsUnit (n : R)) : c = b := by
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  have h₀ : π none (a x) = b x := congrArg (fun t : B ⟶ R => t x) hb
  have h₁ (i : Fin n) : π (some i) (a x) = c x :=
    congrArg (fun t : B ⟶ R => t x) (hc i)
  have he : δ (a x) = b x := congrArg (fun t : B ⟶ R => t x) hd
  rw [hδ] at he
  simp only [h₀, h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have ht : (n : R) * (c x - b x) = 0 := add_eq_left.mp he
  obtain ⟨t,ht'⟩ := hn
  apply sub_eq_zero.mp
  change c x - b x = 0
  rw [← t.inv_mul_cancel_left (c x - b x),ht',ht,mul_zero]

end MERLocalFinite

open MERLocalFinite



set_option maxHeartbeats 10000000 in
theorem MERLocal.finite : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g n : ℕ), 1 ≤ g → 1 ≤ n →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    AlgebraicGeometry.IsFinite f.left) := by
  classical
  intro K _ _ _ n _ hn S O H m _ X G hX _ f
  let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
  let _ : ∀ Y : O, AddCommGroup (H Y X) := G
  have _ : IsProper X.hom := hX.1
  let pull {Y Z : O} (t : H Y Z) : H Z X →+ H Y X :=
    { toFun := fun z => m t z
      map_add' := hX.2.2.2 Y Z t
      map_zero' := by
        have ht : m t ((0 : H Z X) + 0) = m t (0 : H Z X) + m t (0 : H Z X) :=
          hX.2.2.2 Y Z t _ _
        rw [add_zero] at ht
        exact add_eq_left.mp ht.symm }
  have hpull {Y : O} (y : H Y X) : n • y = m y f := by
    change n • y = pull y (n • (𝟙 X : H X X))
    rw [map_nsmul, show pull y (𝟙 X) = y from Category.comp_id y]
  have hformal : FormallyUnramified f.left := by
    apply FormallyUnramified.of_hom_ext
    intro R T φ hs hk g₁ g₂ hred heq
    let v := g₁ ≫ X.hom
    have vg : g₂ ≫ X.hom = v := by
      have h := congrArg (fun z : Spec R ⟶ X.left => z ≫ X.hom) heq
      simp only [Category.assoc, Over.w] at h
      exact h.symm
    let Y : O := Over.mk v
    let y₁ : H Y X := Over.homMk g₁ rfl
    let y₂ : H Y X := Over.homMk g₂ vg
    let q : H Y X := y₁ - y₂
    have hq : n • q = 0 := by
      unfold q
      rw [smul_sub, hpull, hpull, sub_eq_zero]
      exact Over.OverMorphism.ext heq
    let Y' : O := Over.mk (Spec.map φ ≫ v)
    let r : H Y' Y := Over.homMk (Spec.map φ) rfl
    have hq' : pull r q = 0 := by
      unfold q
      rw [map_sub, sub_eq_zero]
      exact Over.OverMorphism.ext hred
    have eq0 : Spec.map φ ≫ q.left = Spec.map φ ≫ (0 : H Y X).left :=
      congrArg (fun z : H Y' X => z.left) (hq'.trans (map_zero (pull r)).symm)
    let z := (0 : H pt X).left
    let w : S := Classical.arbitrary S
    let U := X.left.affineOpenCover
    let B := U.X (U.idx (z w))
    let j : Spec B ⟶ X.left := U.f (U.idx (z w))
    have _ : IsOpenImmersion j := by unfold j; infer_instance
    have hrange : Set.range (0 : H Y X).left ⊆ Set.range j := by
      let t : H Y pt := Over.homMk v (Category.comp_id _)
      have hh : v ≫ z = (0 : H Y X).left :=
        congrArg (fun z : H Y X => z.left) (map_zero (pull t))
      rw [← hh]
      rintro _ ⟨a,rfl⟩
      change z (v a) ∈ Set.range j
      rw [Subsingleton.elim (v a) w]
      exact U.covers (z w)
    have hsur := coverOfThickening φ hs (by
      intro x hx
      have h : x ∈ RingHom.ker φ.hom := RingHom.mem_ker.mpr hx
      have h' := Ideal.mul_mem_mul h h
      rw [← sq,hk] at h'
      exact h')
    obtain ⟨b,hb⟩ := liftToAffine j (0 : H Y X).left hrange
    obtain ⟨c,hc⟩ := liftByProjection j φ hsur q.left
      (Spec.map φ ≫ (0 : H Y X).left) eq0 (by
        rintro _ ⟨a,rfl⟩
        exact hrange ⟨Spec.map φ a,rfl⟩)
    have hcφ : c ≫ φ = b ≫ φ := by
      rw [← hc,← hb,← Spec.map_comp_assoc,← Spec.map_comp_assoc,cancel_mono,Spec.map_inj] at eq0
      exact eq0
    obtain ⟨D,d,π,δ,hd,hδ,hπ,hπ₀,hinterp,hadd⟩ := interpolation n φ hk
    let Z : O := Over.mk (Spec.map d ≫ v)
    let ev (p : D ⟶ R) (h : d ≫ p = 𝟙 R) : H Y Z :=
      Over.homMk (Spec.map p) (by
        change Spec.map p ≫ Spec.map d ≫ v = v
        rw [← Spec.map_comp_assoc,h,Spec.map_id,Category.id_comp])
    let aπ (i : Option (Fin n)) := ev (π i) (hd i)
    let aδ := ev δ hδ
    have single (l : Fin n) : ∃ u : H Z X, pull aδ u = q ∧
        pull (aπ none) u = 0 ∧ ∀ i, pull (aπ (some i)) u = if i = l then q else 0 := by
      let θ := fun i : Option (Fin n) => if i = some l then c else b
      have hθ (i : Option (Fin n)) : θ i ≫ φ = θ none ≫ φ := by
        by_cases h : i = some l
        · simp [θ,h,hcφ]
        · simp [θ,h]
      obtain ⟨a,ha⟩ := hinterp B θ hθ
      let y := Spec.map a ≫ j
      have hcomp (i : Option (Fin n)) :
          Spec.map (π i) ≫ y = if i = some l then q.left else (0 : H Y X).left := by
        unfold y
        rw [← Spec.map_comp_assoc, ha]
        unfold θ
        split
        · exact hc
        · exact hb
      have hy : y ≫ X.hom = Spec.map d ≫ v := by
        refine joint π hπ _ _ fun i => ?_
        rw [← Category.assoc, hcomp, ← Spec.map_comp_assoc, hd i, Spec.map_id, Category.id_comp]
        split
        · exact Over.w q
        · exact Over.w (0 : H Y X)
      let u : H Z X := Over.homMk y hy
      refine ⟨u, ?_, ?_, ?_⟩
      · apply Over.OverMorphism.ext
        change Spec.map δ ≫ Spec.map a ≫ j = q.left
        rw [← Spec.map_comp_assoc, coordSingle π δ hadd l a b c ha, hc]
      · apply Over.OverMorphism.ext
        change Spec.map (π none) ≫ y = (0 : H Y X).left
        simpa using hcomp none
      · intro i
        apply Over.OverMorphism.ext
        change Spec.map (π (some i)) ≫ y = (if i = l then q else 0 : H Y X).left
        rw [hcomp]
        by_cases h : i = l <;> simp [h]
    choose z' hz' hz₀ hz₁ using single
    let sumPoint : H Z X := ∑ l, z' l
    have sz : pull aδ sumPoint = 0 := by
      unfold sumPoint
      rw [map_sum]
      simp only [hz',Finset.sum_const,Finset.card_univ,Fintype.card_fin,hq]
    have s₀ : pull (aπ none) sumPoint = 0 := by
      unfold sumPoint
      rw [map_sum]
      simp only [hz₀, Finset.sum_const_zero]
    have s₁ (i : Fin n) : pull (aπ (some i)) sumPoint = q := by
      unfold sumPoint
      rw [map_sum]
      simp [hz₁]
    have hs₀ : Function.Surjective (Spec.map (π none)) := by
      apply coverOfThickening _ _ hπ₀
      intro x
      exact ⟨d x, congrArg (fun p : R ⟶ R => p x) (hd none)⟩
    obtain ⟨a,ha⟩ := liftByProjection j (π none) hs₀ sumPoint.left (0 : H Y X).left
      (congrArg (fun y : H Y X => y.left) s₀) hrange
    have hn' : IsUnit (n : R) := by
      obtain ⟨ρ,_⟩ := Spec.map_surjective v
      have hnK : IsUnit (n : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
      simpa only [map_natCast] using hnK.map (show K →+* R from ρ.hom)
    have hcb : c = b := by
      refine coordAll π δ hadd a b c ?_ ?_ ?_ hn'
      · apply coordinates j
        rw [ha,hb]
        exact congrArg (fun y : H Y X => y.left) s₀
      · intro i
        apply coordinates j
        rw [ha,hc]
        exact congrArg (fun y : H Y X => y.left) (s₁ i)
      · apply coordinates j
        rw [ha,hb]
        exact congrArg (fun y : H Y X => y.left) sz
    have hqz : q = 0 := Over.OverMorphism.ext (by rw [← hc, ← hb, hcb])
    have he : y₁ = y₂ := sub_eq_zero.mp hqz
    exact congrArg (fun y : H Y X => y.left) he
  exact MERLocalFinite.finite X.hom f.left (Over.w f)
