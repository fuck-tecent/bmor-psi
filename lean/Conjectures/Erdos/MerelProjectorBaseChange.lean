import Conjectures.Erdos.MerelLevelFieldDegree
import Conjectures.Erdos.MerelPointInjection
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.KrullDimension
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.NumberTheory.NumberField.Basic

open CategoryTheory AlgebraicGeometry

private lemma pbc_spec_map_surjective (K L : Type) [Field K] [Field L] [Algebra K L] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [surjective_iff]
  intro y
  exact ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩

private lemma pbc_spec_map_isIntegral (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [IsIntegralHom.SpecMap_iff]
  have : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  exact fun x => Algebra.IsIntegral.isIntegral x

private lemma pbc_integral_incomparability {Y X : Scheme.{0}}
    (f : Y ⟶ X) [IsIntegralHom f] {y₁ y₂ : Y} (hspec : y₁ ⤳ y₂) (heq : f y₁ = f y₂) :
    y₁ = y₂ := by
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f y₁) (U := (⊤ : X.Opens)) trivial
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have hy₁V : y₁ ∈ f ⁻¹ᵁ U := hyU
  have hy₂V : y₂ ∈ f ⁻¹ᵁ U := by
    change f y₂ ∈ U
    rw [← heq]
    exact hyU
  let : IsAffine (U : Scheme.{0}) := hU
  let : IsAffine ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}) := hV
  let g : ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}) ⟶ (U : Scheme.{0}) := f ∣_ U
  have hg_int : (g.appTop).hom.IsIntegral :=
    g.isIntegral_app ⊤ (isAffineOpen_top (U : Scheme.{0}))
  let p₁ : PrimeSpectrum Γ(((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}), ⊤) :=
    ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}).isoSpec.hom ⟨y₁, hy₁V⟩
  let p₂ : PrimeSpectrum Γ(((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}), ⊤) :=
    ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}).isoSpec.hom ⟨y₂, hy₂V⟩
  have hsub_spec : (⟨y₁, hy₁V⟩ : (f ⁻¹ᵁ U : Y.Opens)) ⤳ ⟨y₂, hy₂V⟩ :=
    (Topology.IsInducing.subtypeVal.specializes_iff).1 hspec
  have hp_spec : p₁ ⤳ p₂ :=
    hsub_spec.map ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}).isoSpec.hom.continuous
  have hp_le : p₁.asIdeal ≤ p₂.asIdeal := (PrimeSpectrum.le_iff_specializes p₁ p₂).2 hp_spec
  have hnat := Scheme.isoSpec_hom_naturality g
  have hcomap_pt : Spec.map g.appTop p₁ = Spec.map g.appTop p₂ := by
    change ((((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}).isoSpec.hom ≫ Spec.map g.appTop) ⟨y₁, hy₁V⟩) =
      ((((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}).isoSpec.hom ≫ Spec.map g.appTop) ⟨y₂, hy₂V⟩)
    rw [hnat]
    change (U : Scheme.{0}).isoSpec.hom (g ⟨y₁, hy₁V⟩) = (U : Scheme.{0}).isoSpec.hom (g ⟨y₂, hy₂V⟩)
    congr 1
    let z₁ : ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}) := ⟨y₁, hy₁V⟩
    let z₂ : ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}) := ⟨y₂, hy₂V⟩
    have hι : g ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
    have hgz : U.ι (g z₁) = U.ι (g z₂) := by
      have h1 : U.ι (g z₁) = (g ≫ U.ι) z₁ := (Scheme.Hom.comp_apply g U.ι z₁).symm
      have h2 : U.ι (g z₂) = (g ≫ U.ι) z₂ := (Scheme.Hom.comp_apply g U.ι z₂).symm
      rw [h1, h2, hι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact heq
    exact Subtype.ext hgz
  have hcomap_eq : p₁.asIdeal.comap g.appTop.hom = p₂.asIdeal.comap g.appTop.hom :=
    congrArg PrimeSpectrum.asIdeal hcomap_pt
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    have hlt : p₁.asIdeal < p₂.asIdeal := lt_of_le_of_ne hp_le (fun h => hne (PrimeSpectrum.ext h))
    obtain ⟨r, hr2, hr1⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨q, hq_monic, hq_eval⟩ := hg_int r
    have hcomap_lt : p₁.asIdeal.comap g.appTop.hom < p₂.asIdeal.comap g.appTop.hom := by
      refine Ideal.comap_lt_comap_of_root_mem_sdiff hp_le ⟨hr2, hr1⟩
        (Polynomial.map_monic_ne_zero hq_monic) ?_
      rw [hq_eval]
      exact p₁.asIdeal.zero_mem
    exact ne_of_lt hcomap_lt hcomap_eq
  have hsub_eq : (⟨y₁, hy₁V⟩ : (f ⁻¹ᵁ U : Y.Opens)) = ⟨y₂, hy₂V⟩ := by
    have hinj : Function.Injective ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}).isoSpec.hom :=
      (Scheme.Hom.homeomorph ((f ⁻¹ᵁ U : Y.Opens) : Scheme.{0}).isoSpec.hom).injective
    exact hinj hp_eq
  exact congrArg Subtype.val hsub_eq

private lemma pbc_image_closure_singleton {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → X} (hcont : Continuous f) (hclosed : IsClosedMap f) (y : Y) :
    closure {f y} = f '' closure {y} := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.singleton_subset_iff.2 ⟨y, subset_closure rfl, rfl⟩)
      (hclosed _ isClosed_closure)
  · exact (image_closure_subset_closure_image hcont).trans (by simp)

private lemma pbc_krullDim_eq {Y X : Scheme.{0}}
    (f : Y ⟶ X) [IsIntegralHom f] [Surjective f] :
    topologicalKrullDim Y = topologicalKrullDim X := by
  have hclosed : IsClosedMap f := f.isClosedMap
  have hcont : Continuous f := f.continuous
  have hspec_map : SpecializingMap f := hclosed.specializingMap
  have hsurj : Function.Surjective f := f.surjective
  apply le_antisymm
  · -- topologicalKrullDim Y ≤ topologicalKrullDim X
    let mapIC : TopologicalSpace.IrreducibleCloseds Y → TopologicalSpace.IrreducibleCloseds X :=
      fun Z => ⟨f '' (Z : Set Y), Z.isIrreducible.image f hcont.continuousOn, hclosed _ Z.isClosed⟩
    have hstrict : StrictMono mapIC := by
      intro Z₁ Z₂ hlt
      have hle : mapIC Z₁ ≤ mapIC Z₂ := Set.image_mono hlt.le
      refine lt_of_le_of_ne hle fun heq_img => ?_
      obtain ⟨y₁, hy₁⟩ := QuasiSober.sober Z₁.isIrreducible Z₁.isClosed
      obtain ⟨y₂, hy₂⟩ := QuasiSober.sober Z₂.isIrreducible Z₂.isClosed
      have hy₁_eq : closure {y₁} = (Z₁ : Set Y) := hy₁
      have hy₂_eq : closure {y₂} = (Z₂ : Set Y) := hy₂
      have hy₁_mem : y₁ ∈ (Z₁ : Set Y) := hy₁_eq ▸ subset_closure rfl
      have hspec : y₂ ⤳ y₁ := by
        rw [specializes_iff_mem_closure, hy₂_eq]
        exact hlt.le hy₁_mem
      have hne_y : y₂ ≠ y₁ := by
        intro h
        apply ne_of_lt hlt
        apply TopologicalSpace.IrreducibleCloseds.ext
        change (Z₁ : Set Y) = (Z₂ : Set Y)
        rw [← hy₁_eq, ← hy₂_eq, h]
      have hgen1 : IsGenericPoint (f y₁) (mapIC Z₁ : Set X) := by
        change closure {f y₁} = f '' (Z₁ : Set Y)
        rw [pbc_image_closure_singleton hcont hclosed y₁, hy₁_eq]
      have hgen2 : IsGenericPoint (f y₂) (mapIC Z₂ : Set X) := by
        change closure {f y₂} = f '' (Z₂ : Set Y)
        rw [pbc_image_closure_singleton hcont hclosed y₂, hy₂_eq]
      rw [← heq_img] at hgen2
      have hfeq : f y₂ = f y₁ := hgen2.eq hgen1
      exact hne_y (pbc_integral_incomparability f hspec hfeq)
    exact Order.krullDim_le_of_strictMono mapIC hstrict
  · -- topologicalKrullDim X ≤ topologicalKrullDim Y
    unfold topologicalKrullDim Order.krullDim
    refine iSup_le fun s => ?_
    have hx_ex : ∀ i : Fin (s.length + 1), ∃ x : X, IsGenericPoint x (s i : Set X) :=
      fun i => QuasiSober.sober (s i).isIrreducible (s i).isClosed
    choose x hx using hx_ex
    have hx_spec : ∀ i : Fin s.length, x i.succ ⤳ x i.castSucc := by
      intro i
      have hcl : closure {x i.succ} = (s i.succ : Set X) := hx i.succ
      have hmem : x i.castSucc ∈ (s i.castSucc : Set X) :=
        (show closure {x i.castSucc} = (s i.castSucc : Set X) from hx i.castSucc) ▸ subset_closure rfl
      rw [specializes_iff_mem_closure, hcl]
      exact (s.strictMono (Fin.castSucc_lt_succ (i := i))).le hmem
    have hx_ne : ∀ i : Fin s.length, x i.succ ≠ x i.castSucc := by
      intro i h
      have hlt := s.strictMono (Fin.castSucc_lt_succ (i := i))
      apply ne_of_lt hlt
      apply TopologicalSpace.IrreducibleCloseds.ext
      change (s i.castSucc : Set X) = (s i.succ : Set X)
      have h1 : closure {x i.castSucc} = (s i.castSucc : Set X) := hx i.castSucc
      have h2 : closure {x i.succ} = (s i.succ : Set X) := hx i.succ
      rw [← h1, ← h2, h]
    have hlift : ∀ (k : ℕ) (hk : k ≤ s.length),
        ∃ y : Fin (k + 1) → Y,
          (∀ j : Fin (k + 1), f (y j) = x ⟨s.length - k + j.val, by omega⟩) ∧
          (∀ j : Fin k, y j.succ ⤳ y j.castSucc) := by
      intro k
      induction k with
      | zero =>
        intro hk
        obtain ⟨y0, hy0⟩ := hsurj (x ⟨s.length, by omega⟩)
        refine ⟨fun _ => y0, ?_, fun j => Fin.elim0 j⟩
        intro j
        convert hy0 using 2
        ext; dsimp; omega
      | succ k ih =>
        intro hk
        obtain ⟨y, hyf, hyspec⟩ := ih (by omega)
        have hstep_spec : f (y ⟨0, by omega⟩) ⤳ x ⟨s.length - (k + 1), by omega⟩ := by
          rw [hyf ⟨0, by omega⟩]
          have h1 := hx_spec ⟨s.length - (k + 1), by omega⟩
          have hl : (⟨s.length - k + 0, by omega⟩ : Fin (s.length + 1)) =
              (⟨s.length - (k + 1), by omega⟩ : Fin s.length).succ := by
            ext; dsimp; omega
          rw [hl]
          exact h1
        obtain ⟨y_new, hy_new_spec, hy_new_f⟩ := hspec_map hstep_spec
        refine ⟨fun j => if hj : j.val = 0 then y_new else y ⟨j.val - 1, by omega⟩, ?_, ?_⟩
        · intro j
          by_cases hj : j.val = 0
          · simp only [hj, ↓reduceDIte]
            simpa [hj] using hy_new_f
          · simp only [hj, ↓reduceDIte]
            rw [hyf ⟨j.val - 1, by omega⟩]
            congr 1; ext; dsimp; omega
        · intro j
          by_cases hj : j.val = 0
          · simp only [Fin.val_succ, Fin.val_castSucc, hj, ↓reduceDIte, Nat.zero_add, Nat.sub_self]
            exact hy_new_spec
          · have hjs : j.val + 1 ≠ 0 := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, hj, hjs, ↓reduceDIte]
            have h := hyspec ⟨j.val - 1, by omega⟩
            have hl1 : (⟨j.val + 1 - 1, by omega⟩ : Fin (k + 1)) =
                (⟨j.val - 1, by omega⟩ : Fin k).succ := by
              ext; dsimp; omega
            rw [hl1]
            exact h
    obtain ⟨y, hyf, hyspec⟩ := hlift s.length (le_refl _)
    let Z : Fin (s.length + 1) → TopologicalSpace.IrreducibleCloseds Y :=
      fun j => ⟨closure {y j}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hZ_step : ∀ j : Fin s.length, Z j.castSucc < Z j.succ := by
      intro j
      have hle : Z j.castSucc ≤ Z j.succ := by
        change closure {y j.castSucc} ⊆ closure {y j.succ}
        exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 (hyspec j)))
          isClosed_closure
      refine lt_of_le_of_ne hle fun heq => ?_
      have hcl : closure {y j.castSucc} = closure {y j.succ} :=
        congrArg TopologicalSpace.IrreducibleCloseds.carrier heq
      have hyeq : y j.castSucc = y j.succ := by
        have hs1 : y j.castSucc ⤳ y j.succ := by
          rw [specializes_iff_mem_closure, hcl]
          exact subset_closure rfl
        have hs2 : y j.succ ⤳ y j.castSucc := hyspec j
        exact (hs1.antisymm hs2).eq
      have hfeq : f (y j.succ) = f (y j.castSucc) := by rw [hyeq]
      rw [hyf j.succ, hyf j.castSucc] at hfeq
      have hne := hx_ne j
      apply hne
      convert hfeq using 1 <;> (congr 1; ext; dsimp; omega)
    let t : LTSeries (TopologicalSpace.IrreducibleCloseds Y) :=
      { length := s.length
        toFun := Z
        step := hZ_step }
    exact le_iSup_of_le t le_rfl

private lemma pbc_map_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (F : A → B) (hadd : ∀ x y, F (x + y) = F x + F y) : F 0 = 0 := by
  have h : F 0 + F 0 = F 0 + 0 := by
    rw [← hadd, add_zero, add_zero]
  exact add_left_cancel h

private lemma pbc_map_nsmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (F : A → B) (hadd : ∀ x y, F (x + y) = F x + F y) (k : ℕ) (x : A) :
    F (k • x) = k • F x := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul]; exact pbc_map_zero F hadd
  | succ k ih => rw [succ_nsmul, succ_nsmul, hadd, ih]

theorem Conjectures.Erdos.MerelProjectorBaseChange : (by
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
    ∀ n : ℕ, 1 ≤ n →
    ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
    ∀ f : E B, P B n f →
    let T0 := pt
    let H0 := H
    letI := G T0
    let S := AlgebraicGeometry.Spec (CommRingCat.of L)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∃ (Y : O) (J : ∀ T : O, AddCommGroup (H T Y)), AV Y J ∧
      topologicalKrullDim Y.left = g ∧
      ∃ (U : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of K)))
        (p : H0 U B) (b : H0 U X) (e : H Y Y),
        CategoryTheory.IsPullback b.left p.left X.hom B.hom ∧
        ∃ w : Quiver.Hom Y.left U.left, CategoryTheory.IsIso w ∧
          CategoryTheory.CategoryStruct.comp w p.left = Y.hom ∧
          CategoryTheory.CategoryStruct.comp e.left (CategoryTheory.CategoryStruct.comp w b.left) =
            CategoryTheory.CategoryStruct.comp w (f U p b).left ∧
        (∀ (T : O) (x y : H T Y), letI := J T; m (x+y) e = m x e + m y e) ∧
        (letI := J Y
         m e e = n • e ∧ e ≠ 0 ∧ e ≠ n • (CategoryTheory.CategoryStruct.id Y : H Y Y)) ∧
        (letI := J pt
         ∃ j : H0 T0 X →+ H pt Y, Function.Injective j ∧
           ∀ x, CategoryTheory.CategoryStruct.comp (j x).left (CategoryTheory.CategoryStruct.comp w b.left) =
             CategoryTheory.CategoryStruct.comp B.hom x.left)) := by
  classical
  intro K _ _ g _ S0 O0 H0 m0 pt0 AV0 X G hAV hdim E lin P n _ L hFinL B f hPf
  dsimp only
  let : IsProper X.hom := hAV.1
  let : Smooth X.hom := hAV.2.1
  let : GeometricallyConnected X.hom := hAV.2.2.1
  have hGfun := hAV.2.2.2
  have hBsurj : Surjective B.hom := pbc_spec_map_surjective K L
  have hBint : IsIntegralHom B.hom := pbc_spec_map_isIntegral K L
  let S1 := Spec (CommRingCat.of L)
  let O1 := Over S1
  let H1 := fun U V : O1 => Quiver.Hom U V
  let pt1 : O1 := Over.mk (𝟙 S1)
  let Y : O1 := Over.mk (Limits.pullback.snd X.hom B.hom)
  let TK : O1 → O0 := fun T => Over.mk (T.hom ≫ B.hom)
  let U : O0 := TK Y
  let p : H0 U B := Over.homMk Y.hom rfl
  let b : H0 U X := Over.homMk (Limits.pullback.fst X.hom B.hom) Limits.pullback.condition
  let toX : ∀ (T : O1), H1 T Y → H0 (TK T) X := fun T h =>
    Over.homMk (h.left ≫ b.left) (by
      change (h.left ≫ Limits.pullback.fst X.hom B.hom) ≫ X.hom = T.hom ≫ B.hom
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ B.hom) h.w)
  let ofX : ∀ (T : O1), H0 (TK T) X → H1 T Y := fun T x =>
    Over.homMk (Limits.pullback.lift x.left T.hom x.w) (Limits.pullback.lift_snd _ _ _)
  have h_toX_ofX : ∀ (T : O1) (x : H0 (TK T) X), toX T (ofX T x) = x := by
    intro T x
    ext
    exact Limits.pullback.lift_fst x.left T.hom x.w
  have h_ofX_toX : ∀ (T : O1) (h : H1 T Y), ofX T (toX T h) = h := by
    intro T h
    ext
    apply Limits.pullback.hom_ext
    · exact Limits.pullback.lift_fst _ _ _
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = h.left ≫ Y.hom
      rw [Limits.pullback.lift_snd, h.w]
  have h_toX_inj : ∀ (T : O1), Function.Injective (toX T) := by
    intro T h₁ h₂ heq
    rw [← h_ofX_toX T h₁, ← h_ofX_toX T h₂, heq]
  let eqv : ∀ T : O1, H1 T Y ≃ H0 (TK T) X := fun T =>
    { toFun := toX T
      invFun := ofX T
      left_inv := h_ofX_toX T
      right_inv := h_toX_ofX T }
  let J : ∀ T : O1, AddCommGroup (H1 T Y) := fun T =>
    letI := G (TK T)
    (eqv T).addCommGroup
  have h_toX_add : ∀ (T : O1) (x y : H1 T Y),
      let : AddCommGroup (H1 T Y) := J T
      let : AddCommGroup (H0 (TK T) X) := G (TK T)
      toX T (x + y) = toX T x + toX T y := by
    intro T x y
    exact h_toX_ofX T _
  have h_toX_zero : ∀ (T : O1),
      let : AddCommGroup (H1 T Y) := J T
      let : AddCommGroup (H0 (TK T) X) := G (TK T)
      toX T 0 = 0 := by
    intro T
    exact h_toX_ofX T _
  have h_toX_nsmul : ∀ (T : O1) (k : ℕ) (x : H1 T Y),
      let : AddCommGroup (H1 T Y) := J T
      let : AddCommGroup (H0 (TK T) X) := G (TK T)
      toX T (k • x) = k • toX T x :=
    fun T k x => @pbc_map_nsmul _ _ (J T) (G (TK T)) (toX T) (h_toX_add T) k x
  let liftMor : ∀ {T₁ T₂ : O1}, H1 T₁ T₂ → H0 (TK T₁) (TK T₂) := fun u =>
    Over.homMk u.left (by
      change u.left ≫ (_ ≫ B.hom) = _ ≫ B.hom
      rw [← Category.assoc, u.w])
  have h_toX_comp : ∀ {T₁ T₂ : O1} (u : H1 T₁ T₂) (h : H1 T₂ Y),
      toX T₁ (u ≫ h) = liftMor u ≫ toX T₂ h := by
    intro T₁ T₂ u h
    ext
    change (u.left ≫ h.left) ≫ b.left = u.left ≫ (h.left ≫ b.left)
    rw [Category.assoc]
  have hGfun' : ∀ (T₁ T₂ : O0) (u : H0 T₁ T₂) (x y : H0 T₂ X),
      let : AddCommGroup (H0 T₁ X) := G T₁
      let : AddCommGroup (H0 T₂ X) := G T₂
      u ≫ (x + y) = u ≫ x + u ≫ y :=
    fun T₁ T₂ u x y => hGfun T₁ T₂ u x y
  have hJfun : ∀ (T₁ T₂ : O1) (u : H1 T₁ T₂) (x y : H1 T₂ Y),
      let : AddCommGroup (H1 T₁ Y) := J T₁
      let : AddCommGroup (H1 T₂ Y) := J T₂
      u ≫ (x + y) = u ≫ x + u ≫ y := by
    intro T₁ T₂ u x y
    let : AddCommGroup (H1 T₁ Y) := J T₁
    let : AddCommGroup (H1 T₂ Y) := J T₂
    let : AddCommGroup (H0 (TK T₁) X) := G (TK T₁)
    let : AddCommGroup (H0 (TK T₂) X) := G (TK T₂)
    apply h_toX_inj T₁
    rw [h_toX_comp, h_toX_add T₂, hGfun', h_toX_add T₁, h_toX_comp, h_toX_comp]
  have hJfun_zero : ∀ {T₁ T₂ : O1} (u : H1 T₁ T₂),
      let : AddCommGroup (H1 T₁ Y) := J T₁
      let : AddCommGroup (H1 T₂ Y) := J T₂
      u ≫ (0 : H1 T₂ Y) = 0 :=
    fun {T₁ T₂} u => @pbc_map_zero _ _ (J T₂) (J T₁) (fun z => u ≫ z) (hJfun T₁ T₂ u)
  have hJfun_nsmul : ∀ {T₁ T₂ : O1} (u : H1 T₁ T₂) (k : ℕ) (x : H1 T₂ Y),
      let : AddCommGroup (H1 T₁ Y) := J T₁
      let : AddCommGroup (H1 T₂ Y) := J T₂
      u ≫ (k • x) = k • (u ≫ x) :=
    fun {T₁ T₂} u k x => @pbc_map_nsmul _ _ (J T₂) (J T₁) (fun z => u ≫ z) (hJfun T₁ T₂ u) k x
  have hGfun_zero : ∀ {T₁ T₂ : O0} (u : H0 T₁ T₂),
      let : AddCommGroup (H0 T₁ X) := G T₁
      let : AddCommGroup (H0 T₂ X) := G T₂
      u ≫ (0 : H0 T₂ X) = 0 :=
    fun {T₁ T₂} u => @pbc_map_zero _ _ (G T₂) (G T₁) (fun z => u ≫ z) (hGfun' T₁ T₂ u)
  have hGfun_nsmul : ∀ {T₁ T₂ : O0} (u : H0 T₁ T₂) (k : ℕ) (x : H0 T₂ X),
      let : AddCommGroup (H0 T₁ X) := G T₁
      let : AddCommGroup (H0 T₂ X) := G T₂
      u ≫ (k • x) = k • (u ≫ x) :=
    fun {T₁ T₂} u k x => @pbc_map_nsmul _ _ (G T₂) (G T₁) (fun z => u ≫ z) (hGfun' T₁ T₂ u) k x
  have hAV_Y : IsProper Y.hom ∧ Smooth Y.hom ∧ GeometricallyConnected Y.hom ∧
      ∀ (T₁ T₂ : O1) (u : H1 T₁ T₂) (x y : H1 T₂ Y),
        u ≫ (@Add.add _ (J T₂).toAdd x y) = @Add.add _ (J T₁).toAdd (u ≫ x) (u ≫ y) := by
    refine ⟨?_, ?_, ?_, fun T₁ T₂ u x y => hJfun T₁ T₂ u x y⟩
    · change IsProper (Limits.pullback.snd X.hom B.hom); infer_instance
    · change Smooth (Limits.pullback.snd X.hom B.hom); infer_instance
    · change GeometricallyConnected (Limits.pullback.snd X.hom B.hom); infer_instance
  have hdim_Y : topologicalKrullDim Y.left = g := by
    rw [← hdim]
    exact pbc_krullDim_eq (Limits.pullback.fst X.hom B.hom)
  let e : H1 Y Y := ofX Y (f U p b)
  have h_toX_e : toX Y e = f U p b := h_toX_ofX Y (f U p b)
  have h_toX_comp_e : ∀ (T : O1) (h : H1 T Y),
      toX T (h ≫ e) = f (TK T) (Over.homMk T.hom rfl) (toX T h) := by
    intro T h
    have hnat : liftMor h ≫ f U p b = f (TK T) (liftMor h ≫ p) (liftMor h ≫ b) :=
      hPf.1.1 (TK T) U (liftMor h) p b
    rw [h_toX_comp h e, h_toX_e, hnat]
    have hp1 : liftMor h ≫ p = Over.homMk T.hom rfl := by
      ext; exact h.w
    have hb1 : liftMor h ≫ b = toX T h := by
      ext; rfl
    rw [hp1, hb1]
  have hf_add : ∀ (T : O0) (q : H0 T B) (x y : H0 T X),
      let : AddCommGroup (H0 T X) := G T
      f T q (x + y) = f T q x + f T q y :=
    fun T q x y => hPf.1.2 T q x y
  refine ⟨Y, J, hAV_Y, hdim_Y, U, p, b, e, IsPullback.of_hasPullback X.hom B.hom,
    𝟙 Y.left, inferInstance, Category.id_comp _, ?_, ?_, ?_, ?_⟩
  · change e.left ≫ (𝟙 Y.left ≫ b.left) = 𝟙 Y.left ≫ (f U p b).left
    rw [Category.id_comp, Category.id_comp]
    exact Limits.pullback.lift_fst (f U p b).left Y.hom (f U p b).w
  · intro T x y
    let : AddCommGroup (H1 T Y) := J T
    let : AddCommGroup (H0 (TK T) X) := G (TK T)
    apply h_toX_inj T
    rw [h_toX_comp_e, h_toX_add T, hf_add, h_toX_add T, h_toX_comp_e, h_toX_comp_e]
  · let : AddCommGroup (H1 Y Y) := J Y
    let : AddCommGroup (H0 U X) := G U
    refine ⟨?_, ?_, ?_⟩
    · apply h_toX_inj Y
      rw [h_toX_comp_e Y e, h_toX_e, h_toX_nsmul Y n e, h_toX_e]
      have hp_eq : (Over.homMk Y.hom rfl : H0 (TK Y) B) = p := rfl
      rw [hp_eq]
      exact hPf.2.1 U p b
    · intro he0
      rcases hPf.2.2.1 with ⟨T₀, p₀, x₀, hne⟩
      let : AddCommGroup (H0 T₀ X) := G T₀
      let TL : O1 := Over.mk p₀.left
      let : AddCommGroup (H1 TL Y) := J TL
      let : AddCommGroup (H0 (TK TL) X) := G (TK TL)
      let u₀ : H0 T₀ (TK TL) := Over.homMk (𝟙 T₀.left) (by
        change 𝟙 T₀.left ≫ (p₀.left ≫ B.hom) = T₀.hom
        rw [Category.id_comp, p₀.w])
      let u₀inv : H0 (TK TL) T₀ := Over.homMk (𝟙 T₀.left) (by
        change 𝟙 T₀.left ≫ T₀.hom = p₀.left ≫ B.hom
        rw [Category.id_comp, p₀.w])
      let y₀ : H1 TL Y := ofX TL (u₀inv ≫ x₀)
      have hy0e : y₀ ≫ e = 0 := by
        rw [he0]; exact hJfun_zero y₀
      have h1 : u₀ ≫ toX TL (y₀ ≫ e) = 0 := by
        rw [hy0e, h_toX_zero TL, hGfun_zero u₀]
      rw [h_toX_comp_e TL y₀, h_toX_ofX TL (u₀inv ≫ x₀)] at h1
      have hnat0 : u₀ ≫ f (TK TL) (Over.homMk TL.hom rfl) (u₀inv ≫ x₀) =
          f T₀ (u₀ ≫ Over.homMk TL.hom rfl) (u₀ ≫ (u₀inv ≫ x₀)) :=
        hPf.1.1 T₀ (TK TL) u₀ _ (u₀inv ≫ x₀)
      rw [hnat0] at h1
      have hp_eq : u₀ ≫ (Over.homMk TL.hom rfl : H0 (TK TL) B) = p₀ := by
        ext; exact Category.id_comp _
      have hx_eq : u₀ ≫ (u₀inv ≫ x₀) = x₀ := by
        ext; change 𝟙 T₀.left ≫ (𝟙 T₀.left ≫ x₀.left) = x₀.left
        rw [Category.id_comp, Category.id_comp]
      rw [hp_eq, hx_eq] at h1
      exact hne h1
    · intro hen
      rcases hPf.2.2.2 with ⟨T₀, p₀, x₀, hne⟩
      let : AddCommGroup (H0 T₀ X) := G T₀
      let TL : O1 := Over.mk p₀.left
      let : AddCommGroup (H1 TL Y) := J TL
      let : AddCommGroup (H0 (TK TL) X) := G (TK TL)
      let u₀ : H0 T₀ (TK TL) := Over.homMk (𝟙 T₀.left) (by
        change 𝟙 T₀.left ≫ (p₀.left ≫ B.hom) = T₀.hom
        rw [Category.id_comp, p₀.w])
      let u₀inv : H0 (TK TL) T₀ := Over.homMk (𝟙 T₀.left) (by
        change 𝟙 T₀.left ≫ T₀.hom = p₀.left ≫ B.hom
        rw [Category.id_comp, p₀.w])
      let y₀ : H1 TL Y := ofX TL (u₀inv ≫ x₀)
      have hy0e : y₀ ≫ e = n • y₀ := by
        rw [hen, hJfun_nsmul y₀ n (𝟙 Y), Category.comp_id]
      have h1 : u₀ ≫ toX TL (y₀ ≫ e) = n • (u₀ ≫ (u₀inv ≫ x₀)) := by
        rw [hy0e, h_toX_nsmul TL n y₀, h_toX_ofX TL (u₀inv ≫ x₀), hGfun_nsmul u₀ n (u₀inv ≫ x₀)]
      rw [h_toX_comp_e TL y₀, h_toX_ofX TL (u₀inv ≫ x₀)] at h1
      have hnat0 : u₀ ≫ f (TK TL) (Over.homMk TL.hom rfl) (u₀inv ≫ x₀) =
          f T₀ (u₀ ≫ Over.homMk TL.hom rfl) (u₀ ≫ (u₀inv ≫ x₀)) :=
        hPf.1.1 T₀ (TK TL) u₀ _ (u₀inv ≫ x₀)
      rw [hnat0] at h1
      have hp_eq : u₀ ≫ (Over.homMk TL.hom rfl : H0 (TK TL) B) = p₀ := by
        ext; exact Category.id_comp _
      have hx_eq : u₀ ≫ (u₀inv ≫ x₀) = x₀ := by
        ext; change 𝟙 T₀.left ≫ (𝟙 T₀.left ≫ x₀.left) = x₀.left
        rw [Category.id_comp, Category.id_comp]
      rw [hp_eq, hx_eq] at h1
      exact hne h1
  · let : AddCommGroup (H1 pt1 Y) := J pt1
    let : AddCommGroup (H0 pt0 X) := G pt0
    let : AddCommGroup (H0 (TK pt1) X) := G (TK pt1)
    let πB : H0 (TK pt1) pt0 := Over.homMk B.hom (by
      change B.hom ≫ 𝟙 S0 = 𝟙 S1 ≫ B.hom
      rw [Category.comp_id, Category.id_comp])
    let jfun : H0 pt0 X → H1 pt1 Y := fun x => ofX pt1 (πB ≫ x)
    let jhom : H0 pt0 X →+ H1 pt1 Y :=
      { toFun := jfun
        map_zero' := by
          apply h_toX_inj pt1
          rw [h_toX_ofX, h_toX_zero pt1, hGfun_zero]
        map_add' := fun x y => by
          apply h_toX_inj pt1
          rw [h_toX_ofX, h_toX_add pt1, h_toX_ofX, h_toX_ofX, hGfun'] }
    refine ⟨jhom, ?_, ?_⟩
    · intro x₁ x₂ hjeq
      have hcomp : B.hom ≫ x₁.left = B.hom ≫ x₂.left := by
        have h1 := congrArg (fun h : H1 pt1 Y => (toX pt1 h).left) hjeq
        dsimp [jhom, jfun] at h1
        rw [h_toX_ofX, h_toX_ofX] at h1
        exact h1
      have hleft : x₁.left = x₂.left :=
        Conjectures.Erdos.MerelPointInjection K L X.left hcomp
      ext
      exact hleft
    · intro x
      change (ofX pt1 (πB ≫ x)).left ≫ (𝟙 Y.left ≫ b.left) = B.hom ≫ x.left
      rw [Category.id_comp]
      exact Limits.pullback.lift_fst (B.hom ≫ x.left) pt1.hom (πB ≫ x).w
