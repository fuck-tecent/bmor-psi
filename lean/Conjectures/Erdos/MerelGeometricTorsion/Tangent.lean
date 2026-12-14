import Mathlib

open CategoryTheory AlgebraicGeometry

namespace MGTLocalTangent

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

end MGTLocalTangent

open CategoryTheory AlgebraicGeometry

namespace MGTLocalTangent

set_option maxHeartbeats 1500000 in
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

set_option maxHeartbeats 1500000 in
lemma liftToAffine {R B : CommRingCat.{0}} {X : Scheme.{0}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (u : Spec R ⟶ X)
    (hu : Set.range u ⊆ Set.range j) : ∃ a : B ⟶ R, Spec.map a ≫ j = u := by
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j u hu)
  exact ⟨a,by rw [ha, IsOpenImmersion.lift_fac]⟩

set_option maxHeartbeats 1500000 in
lemma liftByProjection {R D B : CommRingCat.{0}} {X : Scheme.{0}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (p : D ⟶ R) (hp : Function.Surjective (Spec.map p))
    (u : Spec D ⟶ X) (v : Spec R ⟶ X) (hu : Spec.map p ≫ u = v)
    (hv : Set.range v ⊆ Set.range j) : ∃ a : B ⟶ D, Spec.map a ≫ j = u := by
  apply liftToAffine j
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := hp x
  apply hv
  exact ⟨y,congrArg (fun f : Spec R ⟶ X => f y) hu.symm⟩

set_option maxHeartbeats 1500000 in
lemma coordinates {R D B : CommRingCat.{0}} {X : Scheme.{0}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (a : B ⟶ D) (b : B ⟶ R) (p : D ⟶ R)
    (h : Spec.map p ≫ Spec.map a ≫ j = Spec.map b ≫ j) : a ≫ p = b := by
  rw [← Spec.map_comp_assoc, cancel_mono, Spec.map_inj] at h
  exact h

set_option maxHeartbeats 1500000 in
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

set_option maxHeartbeats 1500000 in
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

set_option maxHeartbeats 1500000 in
lemma add_coordinates {K R S B : CommRingCat.{0}} (φ : R ⟶ S)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥) (κ : K ⟶ R) (X : Over (Spec K))
    (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
    (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
      f ≫ (@Add.add _ (G Z).toAdd u v) =
        @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))
    (j : Spec B ⟶ X.left) [IsOpenImmersion j]
    (P Q : Over.mk (Spec.map κ) ⟶ X) (e p q w : B ⟶ R)
    (he : Spec.map e ≫ j = (let _ := G (Over.mk (Spec.map κ));
      (0 : Over.mk (Spec.map κ) ⟶ X).left))
    (hp : Spec.map p ≫ j = P.left) (hq : Spec.map q ≫ j = Q.left)
    (hw : Spec.map w ≫ j = (@Add.add _ (G (Over.mk (Spec.map κ))).toAdd P Q).left)
    (hp0 : p ≫ φ = e ≫ φ) (hq0 : q ≫ φ = e ≫ φ) :
    ∀ z : B, w z = p z + q z - e z := by
  classical
  let O := Over (Spec K)
  let H := fun Y Z : O => Quiver.Hom Y Z
  let _ : ∀ Y : O, AddCommGroup (H Y X) := G
  let v := Spec.map κ
  let Y : O := Over.mk v
  let pull {Y Z : O} (t : H Y Z) : H Z X →+ H Y X :=
    { toFun := fun z => t ≫ z
      map_add' := hG Y Z t
      map_zero' := by
        have ht : t ≫ ((0 : H Z X) + 0) = t ≫ (0 : H Z X) + t ≫ (0 : H Z X) :=
          hG Y Z t _ _
        rw [add_zero] at ht
        exact add_eq_left.mp ht.symm }
  obtain ⟨D,d,π,δ,hd,hδ,hπ,hπ₀,hinterp,hadd⟩ := interpolation 2 φ hker
  let Z : O := Over.mk (Spec.map d ≫ v)
  let ev (p : D ⟶ R) (h : d ≫ p = 𝟙 R) : H Y Z :=
    Over.homMk (Spec.map p) (by
      change Spec.map p ≫ Spec.map d ≫ v = v
      rw [← Spec.map_comp_assoc,h,Spec.map_id,Category.id_comp])
  let aπ (i : Option (Fin 2)) := ev (π i) (hd i)
  let aδ := ev δ hδ
  have single (l : Fin 2) (q : H Y X) (c : B ⟶ R) (hc : Spec.map c ≫ j = q.left)
      (hcφ : c ≫ φ = e ≫ φ) : ∃ u : H Z X, pull aδ u = q ∧
      pull (aπ none) u = 0 ∧ ∀ i, pull (aπ (some i)) u = if i = l then q else 0 := by
    let θ := fun i : Option (Fin 2) => if i = some l then c else e
    have hθ (i : Option (Fin 2)) : θ i ≫ φ = θ none ≫ φ := by
      by_cases h : i = some l
      · simp [θ,h,hcφ]
      · simp [θ,h]
    obtain ⟨a,ha⟩ := hinterp B θ hθ
    let y := Spec.map a ≫ j
    have hcomp (i : Option (Fin 2)) :
        Spec.map (π i) ≫ y = if i = some l then q.left else (0 : H Y X).left := by
      unfold y
      rw [← Spec.map_comp_assoc, ha]
      unfold θ
      split
      · exact hc
      · exact he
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
      rw [← Spec.map_comp_assoc, coordSingle π δ hadd l a e c ha, hc]
    · apply Over.OverMorphism.ext
      change Spec.map (π none) ≫ y = (0 : H Y X).left
      simpa using hcomp none
    · intro i
      apply Over.OverMorphism.ext
      change Spec.map (π (some i)) ≫ y = (if i = l then q else 0 : H Y X).left
      rw [hcomp]
      by_cases h : i = l <;> simp [h]
  obtain ⟨u,hu,hu₀,hu₁⟩ := single 0 P p hp hp0
  obtain ⟨v',hv,hv₀,hv₁⟩ := single 1 Q q hq hq0
  let sumPoint : H Z X := u + v'
  have sz : pull aδ sumPoint = P + Q := by
    unfold sumPoint
    rw [map_add,hu,hv]
  have s₀ : pull (aπ none) sumPoint = 0 := by
    unfold sumPoint
    rw [map_add,hu₀,hv₀,zero_add]
  have sp : pull (aπ (some 0)) sumPoint = P := by
    unfold sumPoint
    rw [map_add,hu₁,hv₁]
    simp
  have sq : pull (aπ (some 1)) sumPoint = Q := by
    unfold sumPoint
    rw [map_add,hu₁,hv₁]
    simp
  have hrange : Set.range (0 : H Y X).left ⊆ Set.range j := by
    have hz : Spec.map e ≫ j = (0 : H Y X).left := he
    rw [← hz]
    rintro _ ⟨x,rfl⟩
    exact ⟨Spec.map e x,rfl⟩
  have hs₀ : Function.Surjective (Spec.map (π none)) := by
    apply coverOfThickening _ _ hπ₀
    intro x
    exact ⟨d x, congrArg (fun p : R ⟶ R => p x) (hd none)⟩
  obtain ⟨a,ha⟩ := liftByProjection j (π none) hs₀ sumPoint.left (0 : H Y X).left
    (congrArg (fun y : H Y X => y.left) s₀) hrange
  have h0 : a ≫ π none = e := by
    apply coordinates j
    rw [ha,he]
    exact congrArg (fun y : H Y X => y.left) s₀
  have h1 : a ≫ π (some 0) = p := by
    apply coordinates j
    rw [ha,hp]
    exact congrArg (fun y : H Y X => y.left) sp
  have h2 : a ≫ π (some 1) = q := by
    apply coordinates j
    rw [ha,hq]
    exact congrArg (fun y : H Y X => y.left) sq
  have h3 : a ≫ δ = w := by
    apply coordinates j
    rw [ha,hw]
    exact congrArg (fun y : H Y X => y.left) sz
  intro z
  have hz0 : π none (a z) = e z := congrArg (fun g : B ⟶ R => g z) h0
  have hz1 : π (some 0) (a z) = p z := congrArg (fun g : B ⟶ R => g z) h1
  have hz2 : π (some 1) (a z) = q z := congrArg (fun g : B ⟶ R => g z) h2
  have hz3 : δ (a z) = w z := congrArg (fun g : B ⟶ R => g z) h3
  rw [← hz3,hadd,Fin.sum_univ_two,hz0,hz1,hz2]
  abel


set_option maxHeartbeats 800000 in
lemma nsmul_coordinates {K R S B : CommRingCat.{0}} (φ : R ⟶ S)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥) (κ : K ⟶ R) (X : Over (Spec K))
    (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
    (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
      f ≫ (@Add.add _ (G Z).toAdd u v) =
        @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))
    (j : Spec B ⟶ X.left) [IsOpenImmersion j]
    (P : Over.mk (Spec.map κ) ⟶ X) (e p : B ⟶ R)
    (he : Spec.map e ≫ j = (let _ := G (Over.mk (Spec.map κ));
      (0 : Over.mk (Spec.map κ) ⟶ X).left))
    (hp : Spec.map p ≫ j = P.left) (hp0 : p ≫ φ = e ≫ φ)
    (hφ : Function.Surjective φ) (n : ℕ) :
    let _ := G (Over.mk (Spec.map κ))
    ∃ w : B ⟶ R, Spec.map w ≫ j = (n • P).left ∧ w ≫ φ = e ≫ φ ∧
      ∀ z : B, w z - e z = n • (p z - e z) := by
  dsimp only
  classical
  let O := Over (Spec K)
  let H := fun Y Z : O => Quiver.Hom Y Z
  let _ : ∀ Y : O, AddCommGroup (H Y X) := G
  let v := Spec.map κ
  let Y : O := Over.mk v
  let pull {Y Z : O} (t : H Y Z) : H Z X →+ H Y X :=
    { toFun := fun z => t ≫ z
      map_add' := hG Y Z t
      map_zero' := by
        have ht : t ≫ ((0 : H Z X) + 0) = t ≫ (0 : H Z X) + t ≫ (0 : H Z X) :=
          hG Y Z t _ _
        rw [add_zero] at ht
        exact add_eq_left.mp ht.symm }
  let Y₀ : O := Over.mk (Spec.map φ ≫ v)
  let ρ : H Y₀ Y := Over.homMk (Spec.map φ) rfl
  have he' : Spec.map e ≫ j = (0 : H Y X).left := he
  have hPφ : pull ρ P = pull ρ (0 : H Y X) := by
    apply Over.OverMorphism.ext
    change Spec.map φ ≫ P.left = Spec.map φ ≫ (0 : H Y X).left
    rw [← hp, ← he', ← Spec.map_comp_assoc, hp0, Spec.map_comp_assoc]
  have hsurj : Function.Surjective (Spec.map φ) := by
    apply coverOfThickening φ hφ
    intro x hx
    have hx' : x * x ∈ RingHom.ker φ.hom ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hx)
    rwa [hker, Ideal.mem_bot] at hx'
  have hrange : Set.range (Spec.map φ ≫ (0 : H Y X).left) ⊆ Set.range j := by
    rw [← he']
    rintro _ ⟨x,rfl⟩
    exact ⟨Spec.map e (Spec.map φ x),rfl⟩
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨e,he,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,hwr,hwz⟩ := ih
    have ht : pull ρ (n.succ • P) = pull ρ (0 : H Y X) := by
      rw [map_nsmul,hPφ,map_zero,smul_zero]
    have ht' : Spec.map φ ≫ (n.succ • P).left = Spec.map φ ≫ (0 : H Y X).left :=
      congrArg (fun y : H Y₀ X => y.left) ht
    obtain ⟨w',hw'⟩ := liftByProjection j φ hsurj (n.succ • P).left _ ht' hrange
    have hwr' : w' ≫ φ = e ≫ φ := by
      apply coordinates j
      rw [hw', Spec.map_comp_assoc, he']
      exact ht'
    refine ⟨w',hw',hwr',?_⟩
    rw [succ_nsmul] at hw'
    intro z
    have hs := add_coordinates φ hker κ X G hG j (n • P) P e w p w' he hw hp hw' hwr hp0 z
    rw [succ_nsmul, ← hwz z, hs]
    abel

end MGTLocalTangent
