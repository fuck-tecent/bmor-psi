import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import Conjectures.QuantumProblems.SicAllDimensions.P053

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
namespace SIC.Representation
variable (k G ι : Type*) [CommRing k] [Group G] [MulAction G ι]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
structure PermutedFamily where
  map : ∀ (g : G) (i j : ι), g • i = j → V i ≃ₗ[k] V j
  map_one : ∀ i, map 1 i i (one_smul G i) = LinearEquiv.refl k (V i)
  map_mul : ∀ (g h : G) (i j l : ι) (hij : h • i = j) (hjl : g • j = l),
    map (g * h) i l ((mul_smul g h i).trans (by rw [hij, hjl])) =
      (map h i j hij).trans (map g j l hjl)
variable {k G ι V}
namespace PermutedFamily
variable (F : PermutedFamily k G ι V)
private lemma map_apply_congr (g : G) {a b c : ι} (hab : a = b)
    (ha : g • a = c) (hb : g • b = c) (x : ∀ i, V i) :
    F.map g a c ha (x a) = F.map g b c hb (x b) := by
  cases hab
  rfl
def sections (F : PermutedFamily k G ι V) : Representation k G (∀ i, V i) := by
  refine {
    toFun := fun g => LinearMap.pi fun j =>
      (F.map g (g⁻¹ • j) j (smul_inv_smul g j)).toLinearMap.comp
        (LinearMap.proj (g⁻¹ • j))
    map_one' := ?_
    map_mul' := ?_
  }
  · ext x j
    change (F.map 1 (1⁻¹ • j) j (smul_inv_smul 1 j)) (x (1⁻¹ • j)) = x j
    convert congrArg (fun e : V j ≃ₗ[k] V j => e (x j)) (F.map_one j) using 1
    · exact F.map_apply_congr 1 (by simp) _ _ x
    · simp
  · intro g h
    ext x j
    have hi : (g * h)⁻¹ • j = h⁻¹ • g⁻¹ • j := by
      rw [mul_inv_rev, mul_smul]
    have hij : h • (h⁻¹ • g⁻¹ • j) = g⁻¹ • j := smul_inv_smul h (g⁻¹ • j)
    have hjl : g • (g⁻¹ • j) = j := smul_inv_smul g j
    have hm := F.map_mul g h (h⁻¹ • g⁻¹ • j) (g⁻¹ • j) j hij hjl
    change (F.map (g * h) ((g * h)⁻¹ • j) j (smul_inv_smul (g * h) j))
        (x ((g * h)⁻¹ • j)) =
      (F.map g (g⁻¹ • j) j (smul_inv_smul g j))
        ((F.map h (h⁻¹ • g⁻¹ • j) (g⁻¹ • j) (smul_inv_smul h (g⁻¹ • j)))
          (x (h⁻¹ • g⁻¹ • j)))
    convert congrArg (fun e : V (h⁻¹ • g⁻¹ • j) ≃ₗ[k] V j =>
      e (x (h⁻¹ • g⁻¹ • j))) hm using 1
    · exact F.map_apply_congr (g * h) hi _ _ x
    · simp only [LinearEquiv.trans_apply]
@[simp] theorem sections_apply (g : G) (x : ∀ i, V i) (j : ι) :
    F.sections g x j = F.map g (g⁻¹ • j) j (smul_inv_smul g j) (x (g⁻¹ • j)) := rfl
def fiber (F : PermutedFamily k G ι V) (i : ι) :
    Representation k (MulAction.stabilizer G i) (V i) := by
  refine {
    toFun := fun s => (F.map s.1 i i (MulAction.mem_stabilizer_iff.mp s.2)).toLinearMap
    map_one' := ?_
    map_mul' := ?_
  }
  · ext x
    change (F.map (1 : G) i i (one_smul G i)) x = x
    exact congrArg (fun e : V i ≃ₗ[k] V i => e x) (F.map_one i)
  · intro s t
    ext x
    have hs : (s : G) • i = i := MulAction.mem_stabilizer_iff.mp s.2
    have ht : (t : G) • i = i := MulAction.mem_stabilizer_iff.mp t.2
    have hm := F.map_mul (s : G) (t : G) i i i ht hs
    change (F.map ((s * t : MulAction.stabilizer G i) : G) i i
        (MulAction.mem_stabilizer_iff.mp (s * t).2)) x =
      (F.map (s : G) i i hs) ((F.map (t : G) i i ht) x)
    simpa only [Subgroup.coe_mul, LinearEquiv.trans_apply] using
      congrArg (fun e : V i ≃ₗ[k] V i => e x) hm
@[simp] theorem fiber_apply (i : ι) (s : MulAction.stabilizer G i) (x : V i) :
    F.fiber i s x = F.map s.1 i i (MulAction.mem_stabilizer_iff.mp s.2) x := rfl
theorem sections_apply_image (g : G) (a b : ι) (hab : g • a = b)
    (x : ∀ j, V j) : F.sections g x b = F.map g a b hab (x a) := by
  rw [F.sections_apply]
  apply F.map_apply_congr
  rw [← hab, inv_smul_smul]
theorem sections_stabilizer_apply (i : ι) (s : MulAction.stabilizer G i)
    (x : ∀ j, V j) : F.sections (s : G) x i = F.fiber i s (x i) := by
  simpa only [F.fiber_apply] using
    F.sections_apply_image (s : G) i i (MulAction.mem_stabilizer_iff.mp s.2) x
private def toCoind (i : ι) : (∀ j, V j) →ₗ[k]
    Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i) := by
  refine {
    toFun := fun x => ⟨fun g => F.sections g x i, ?_⟩
    map_add' := ?_
    map_smul' := ?_
  }
  · intro s g
    change F.sections ((s : G) * g) x i = F.fiber i s (F.sections g x i)
    rw [F.sections.map_mul (s : G) g, Module.End.mul_apply]
    exact F.sections_stabilizer_apply i s (F.sections g x)
  · intro x y
    ext g
    exact congrArg (fun z => z i) (map_add (F.sections g) x y)
  · intro a x
    ext g
    exact congrArg (fun z => z i) (map_smul (F.sections g) a x)
private def representative (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j) (j : ι) : G :=
  Classical.choose (htrans j)
private lemma representative_spec (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j)
    (j : ι) : representative i htrans j • i = j := Classical.choose_spec (htrans j)
private def fromCoind (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j)
    (f : Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i))
    (j : ι) : V j :=
  F.map (representative i htrans j) i j (representative_spec i htrans j)
    (f.1 (representative i htrans j)⁻¹)
private lemma fromCoind_toCoind (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j)
    (x : ∀ j, V j) : F.fromCoind i htrans (F.toCoind i x) = x := by
  funext j
  let g := representative i htrans j
  have hg : g • i = j := representative_spec i htrans j
  change (F.map g i j hg) (F.sections g⁻¹ x i) = x j
  calc
    _ = F.sections g (F.sections g⁻¹ x) j :=
      (F.sections_apply_image g i j hg (F.sections g⁻¹ x)).symm
    _ = x j := congrFun (Representation.self_inv_apply F.sections g x) j
private lemma toCoind_fromCoind (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j)
    (f : Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i)) :
    F.toCoind i (F.fromCoind i htrans f) = f := by
  ext g
  let j := g⁻¹ • i
  let r := representative i htrans j
  have hr : r • i = j := representative_spec i htrans j
  have hg : g • j = i := smul_inv_smul g i
  let s : MulAction.stabilizer G i := ⟨g * r, by
    change (g * r) • i = i
    rw [mul_smul, hr, hg]⟩
  have hcov : f.1 g = F.fiber i s (f.1 r⁻¹) := by
    have h := f.2 s r⁻¹
    simpa [s, mul_assoc] using h
  have hm := F.map_mul g r i j i hr hg
  change F.sections g (F.fromCoind i htrans f) i = f.1 g
  rw [F.sections_apply_image g j i hg]
  change (F.map g j i hg) ((F.map r i j hr) (f.1 r⁻¹)) = f.1 g
  have hcomp : (F.map g j i hg) ((F.map r i j hr) (f.1 r⁻¹)) =
      F.fiber i s (f.1 r⁻¹) := by
    simpa only [F.fiber_apply, LinearEquiv.trans_apply] using
      (congrArg (fun e : V i ≃ₗ[k] V i => e (f.1 r⁻¹)) hm).symm
  exact hcomp.trans hcov.symm
def coindEquiv (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j) :
    (F.sections).Equiv
      (Representation.coind (MulAction.stabilizer G i).subtype (F.fiber i)) := by
  let e : (∀ j, V j) ≃ₗ[k]
      Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i) :=
    { F.toCoind i with
      invFun := F.fromCoind i htrans
      left_inv := F.fromCoind_toCoind i htrans
      right_inv := F.toCoind_fromCoind i htrans }
  refine Representation.Equiv.mk e ?_
  intro g
  ext x h
  change F.sections h (F.sections g x) i = F.sections (h * g) x i
  rw [F.sections.map_mul]
  rfl
end PermutedFamily
end SIC.Representation
end
end

section
noncomputable section
open NumberField
open scoped SIC.LiesOverCompat SIC.InfinitePlace
namespace SIC
namespace InfinitePlace
section Places
variable {L L' L'' : Type*} [Field L] [Field L'] [Field L'']
def mapEquiv (σ : L ≃+* L') : NumberField.InfinitePlace L ≃ NumberField.InfinitePlace L' where
  toFun w := w.comap σ.symm.toRingHom
  invFun w' := w'.comap σ.toRingHom
  left_inv w := by
    ext x
    simp [NumberField.InfinitePlace.comap_apply]
  right_inv w' := by
    ext x
    simp [NumberField.InfinitePlace.comap_apply]
@[simp]
theorem mapEquiv_apply_apply (σ : L ≃+* L') (w : NumberField.InfinitePlace L) (x : L) :
    mapEquiv σ w (σ x) = w x := by
  simp [mapEquiv]
@[simp]
theorem mapEquiv_symm (σ : L ≃+* L') : (mapEquiv σ).symm = mapEquiv σ.symm := by
  rfl
theorem mapEquiv_trans (σ : L ≃+* L') (τ : L' ≃+* L'') (w : NumberField.InfinitePlace L) :
    mapEquiv (σ.trans τ) w = mapEquiv τ (mapEquiv σ w) := by
  ext x
  simp [mapEquiv]
@[simp]
theorem mapEquiv_refl (w : NumberField.InfinitePlace L) :
    mapEquiv (RingEquiv.refl L) w = w := by
  ext x
  simp [mapEquiv]
theorem mapEquiv_toRingEquiv {K : Type*} [Field K] [Algebra K L] (σ : L ≃ₐ[K] L)
    (w : NumberField.InfinitePlace L) : mapEquiv σ.toRingEquiv w = σ • w :=
  rfl
end Places
section Completion
variable {L L' L'' : Type*} [Field L] [Field L'] [Field L''] (σ : L ≃+* L')
  (w : NumberField.InfinitePlace L) (w' : NumberField.InfinitePlace L')
  (h : mapEquiv σ w = w')
include h in
theorem isometry_withAbsCongr : Isometry (WithAbs.congr w.1 w'.1 σ) := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  intro x
  change w' (σ x.ofAbs) = w x.ofAbs
  rw [← h, mapEquiv_apply_apply]
include h in
theorem isometry_withAbsCongr_symm : Isometry (WithAbs.congr w.1 w'.1 σ).symm := by
  have hs : mapEquiv σ.symm w' = w := by
    rw [← h, ← mapEquiv_symm, Equiv.symm_apply_apply]
  rw [WithAbs.congr_symm]
  exact isometry_withAbsCongr σ.symm w' w hs
def completionEquiv : w.Completion ≃+* w'.Completion :=
  ((AbsoluteValue.Completion.equiv w.1).trans
    (UniformSpace.Completion.mapRingEquiv _ (isometry_withAbsCongr σ w w' h).continuous
      (isometry_withAbsCongr_symm σ w w' h).continuous)).trans
    (AbsoluteValue.Completion.equiv w'.1).symm
theorem isometry_completionEquiv : Isometry (completionEquiv σ w w' h) := by
  exact (AbsoluteValue.Completion.isometry_ofCompletion w'.1).comp
    ((UniformSpace.Completion.isometry_mapRingHom (isometry_withAbsCongr σ w w' h)).comp
      (AbsoluteValue.Completion.isometry_toCompletion w.1))
@[simp]
theorem completionEquiv_algebraMap (x : L) :
    completionEquiv σ w w' h (algebraMap L w.Completion x) =
      algebraMap L' w'.Completion (σ x) := by
  apply AbsoluteValue.Completion.toCompletion_injective w'.1
  change (UniformSpace.Completion.mapRingHom (WithAbs.congr w.1 w'.1 σ).toRingHom
    (isometry_withAbsCongr σ w w' h).continuous)
      (↑(WithAbs.toAbs w.1 x)) = ↑(WithAbs.toAbs w'.1 (σ x))
  exact UniformSpace.Completion.mapRingHom_coe
    (f := (WithAbs.congr w.1 w'.1 σ).toRingHom)
    (isometry_withAbsCongr σ w w' h).continuous (WithAbs.toAbs w.1 x)
theorem completionEquiv_symm :
    (completionEquiv σ w w' h).symm =
      completionEquiv σ.symm w' w (by rw [← h, ← mapEquiv_symm, Equiv.symm_apply_apply]) := by
  rfl
theorem completionEquiv_trans (τ : L' ≃+* L'') (w'' : NumberField.InfinitePlace L'')
    (h' : mapEquiv τ w' = w'') :
    (completionEquiv σ w w' h).trans (completionEquiv τ w' w'' h') =
      completionEquiv (σ.trans τ) w w'' (by rw [mapEquiv_trans, h, h']) := by
  apply RingEquiv.ext
  intro y
  have heq := SIC.InfinitePlace.funext_completion w
    ((isometry_completionEquiv τ w' w'' h').continuous.comp
      (isometry_completionEquiv σ w w' h).continuous)
    (isometry_completionEquiv (σ.trans τ) w w''
      (by rw [mapEquiv_trans, h, h'])).continuous
    (by
      intro x
      change completionEquiv τ w' w'' h'
          (completionEquiv σ w w' h (algebraMap L w.Completion x)) =
        completionEquiv (σ.trans τ) w w''
          (by rw [mapEquiv_trans, h, h']) (algebraMap L w.Completion x)
      rw [completionEquiv_algebraMap σ w w' h x,
        completionEquiv_algebraMap τ w' w'' h' (σ x),
        completionEquiv_algebraMap (σ.trans τ) w w'' _ x]
      rfl)
  exact congrFun heq y
@[simp]
theorem completionEquiv_refl :
    completionEquiv (RingEquiv.refl L) w w (mapEquiv_refl w) = RingEquiv.refl _ := by
  apply RingEquiv.ext
  intro y
  have heq := SIC.InfinitePlace.funext_completion w
    (isometry_completionEquiv (RingEquiv.refl L) w w (mapEquiv_refl w)).continuous
    continuous_id (by
      intro x
      change completionEquiv (RingEquiv.refl L) w w (mapEquiv_refl w)
        (algebraMap L w.Completion x) = algebraMap L w.Completion x
      rw [completionEquiv_algebraMap]
      rfl)
  exact congrFun heq y
theorem extensionEmbeddingOfIsReal_completionEquiv (hw : w.IsReal) (hw' : w'.IsReal)
    (x : w.Completion) :
    NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw'
        (completionEquiv σ w w' h x) =
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw x := by
  let e : ℝ →+* ℝ :=
    (((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.trans
      (completionEquiv σ w w' h)).trans
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw')).toRingHom
  have he : e = RingHom.id ℝ := Subsingleton.elim _ _
  have hx := congrArg (fun f : ℝ →+* ℝ =>
    f ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw) x)) he
  change (((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.trans
      (completionEquiv σ w w' h)).trans
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw'))
      ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw) x) =
    (RingHom.id ℝ) ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw) x) at hx
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingHom.id_apply] at hx
  simpa only [NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal_apply] using hx
end Completion
section Algebra
variable {K L L' : Type*} [Field K] [Field L] [Field L'] [NumberField K] [NumberField L]
  [NumberField L'] [Algebra K L] [Algebra K L'] (σ : L ≃ₐ[K] L')
  (v : NumberField.InfinitePlace K)
omit [NumberField K] [NumberField L] [NumberField L'] in
theorem liesOver_mapEquiv (w : NumberField.InfinitePlace L) [w.LiesOver v] :
    (mapEquiv σ.toRingEquiv w).LiesOver v := by
  refine ⟨?_⟩
  apply AbsoluteValue.ext
  intro x
  change w (σ.symm (algebraMap K L' x)) = v x
  rw [show σ.symm (algebraMap K L' x) = algebraMap K L x by simp]
  exact NumberField.InfinitePlace.comp_of_comap_eq
    (NumberField.InfinitePlace.LiesOver.comap_eq w v) x
def PlaceAbove.mapEquiv : PlaceAbove (L := L) v ≃ PlaceAbove (L := L') v where
  toFun w := ⟨InfinitePlace.mapEquiv σ.toRingEquiv w.1, liesOver_mapEquiv σ v w.1⟩
  invFun w' := ⟨InfinitePlace.mapEquiv σ.symm.toRingEquiv w'.1, liesOver_mapEquiv σ.symm v w'.1⟩
  left_inv w := by
    apply Subtype.ext
    change InfinitePlace.mapEquiv σ.symm.toRingEquiv
      (InfinitePlace.mapEquiv σ.toRingEquiv w.1) = w.1
    rw [AlgEquiv.symm_toRingEquiv, ← InfinitePlace.mapEquiv_symm,
      Equiv.symm_apply_apply]
  right_inv w' := by
    apply Subtype.ext
    change InfinitePlace.mapEquiv σ.toRingEquiv
      (InfinitePlace.mapEquiv σ.symm.toRingEquiv w'.1) = w'.1
    rw [AlgEquiv.symm_toRingEquiv, ← InfinitePlace.mapEquiv_symm,
      Equiv.apply_symm_apply]
variable (w : NumberField.InfinitePlace L) (w' : NumberField.InfinitePlace L')
  [w.LiesOver v] [w'.LiesOver v] (h : InfinitePlace.mapEquiv σ.toRingEquiv w = w')
omit [NumberField K] [NumberField L] [NumberField L'] in
@[simp]
theorem completionEquiv_completionMap (a : v.Completion) :
    completionEquiv σ.toRingEquiv w w' h (SIC.LiesOverCompat.completionMap (w := w) a) =
      SIC.LiesOverCompat.completionMap (w := w') a := by
  have heq := SIC.InfinitePlace.funext_completion v
    ((isometry_completionEquiv σ.toRingEquiv w w' h).continuous.comp
      SIC.LiesOverCompat.continuous_completionMap)
    SIC.LiesOverCompat.continuous_completionMap
    (by
      intro x
      change completionEquiv σ.toRingEquiv w w' h
          (SIC.LiesOverCompat.completionMap (w := w) (algebraMap K v.Completion x)) =
        SIC.LiesOverCompat.completionMap (w := w') (algebraMap K v.Completion x)
      have hw : SIC.LiesOverCompat.completionMap (w := w)
          (algebraMap K v.Completion x) = algebraMap K w.Completion x := by
        exact (IsScalarTower.algebraMap_apply K v.Completion w.Completion x).symm
      have hw' : SIC.LiesOverCompat.completionMap (w := w')
          (algebraMap K v.Completion x) = algebraMap K w'.Completion x := by
        exact (IsScalarTower.algebraMap_apply K v.Completion w'.Completion x).symm
      rw [hw, hw']
      have hk : algebraMap K w.Completion x =
          algebraMap L w.Completion (algebraMap K L x) := by
        rfl
      have hk' : algebraMap K w'.Completion x =
          algebraMap L' w'.Completion (algebraMap K L' x) := by
        rfl
      rw [hk, hk', completionEquiv_algebraMap]
      exact congrArg (algebraMap L' w'.Completion) (σ.commutes x))
  exact congrFun heq a
def completionAlgEquiv : w.Completion ≃ₐ[v.Completion] w'.Completion :=
  AlgEquiv.ofRingEquiv (f := completionEquiv σ.toRingEquiv w w' h)
    (completionEquiv_completionMap σ v w w' h)
omit [NumberField K] [NumberField L] [NumberField L'] in
@[simp]
theorem localNorm_completionEquiv (x : w.Completionˣ) :
    localNorm v w'
        (Units.map (completionEquiv σ.toRingEquiv w w' h : w.Completion →* w'.Completion) x) =
      localNorm v w x := by
  apply Units.ext
  exact Algebra.norm_eq_of_algEquiv (completionAlgEquiv σ v w w' h) (x : w.Completion)
end Algebra
section Action
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
instance liesOver_smul (v : NumberField.InfinitePlace K) (σ : L ≃ₐ[K] L)
    (w : NumberField.InfinitePlace L) [w.LiesOver v] : (σ • w).LiesOver v := by
  simpa only [mapEquiv_toRingEquiv] using liesOver_mapEquiv σ v w
theorem completionEquiv_mul (σ τ : L ≃ₐ[K] L) {w w' w'' : NumberField.InfinitePlace L}
    (hτ : τ • w = w') (hσ : σ • w' = w'') (y : w.Completion) :
    completionEquiv (σ * τ).toRingEquiv w w''
      (by rw [mapEquiv_toRingEquiv, mul_smul, hτ, hσ]) y =
      completionEquiv σ.toRingEquiv w' w'' hσ (completionEquiv τ.toRingEquiv w w' hτ y) := by
  have heq := completionEquiv_trans τ.toRingEquiv w w' hτ σ.toRingEquiv w'' hσ
  have hmul : (σ * τ).toRingEquiv = τ.toRingEquiv.trans σ.toRingEquiv := by
    ext a
    rfl
  simpa only [hmul, RingEquiv.trans_apply] using
    congrArg (fun e : w.Completion ≃+* w''.Completion ↦ e y) heq.symm
variable [NumberField K] [NumberField L] (v : NumberField.InfinitePlace K)
instance PlaceAbove.mulAction : MulAction (L ≃ₐ[K] L) (PlaceAbove (L := L) v) where
  smul σ w := PlaceAbove.mapEquiv σ v w
  one_smul w := by
    apply Subtype.ext
    change SIC.InfinitePlace.mapEquiv (1 : L ≃ₐ[K] L).toRingEquiv w.1 = w.1
    exact SIC.InfinitePlace.mapEquiv_refl w.1
  mul_smul σ τ w := by
    apply Subtype.ext
    change SIC.InfinitePlace.mapEquiv (σ * τ).toRingEquiv w.1 =
      SIC.InfinitePlace.mapEquiv σ.toRingEquiv
        (SIC.InfinitePlace.mapEquiv τ.toRingEquiv w.1)
    exact SIC.InfinitePlace.mapEquiv_trans τ.toRingEquiv σ.toRingEquiv w.1
omit [NumberField K] [NumberField L] in
theorem PlaceAbove.mapEquiv_coe_eq_of_smul_eq (σ : L ≃ₐ[K] L)
    (w w' : PlaceAbove (L := L) v) (h : σ • w = w') :
    SIC.InfinitePlace.mapEquiv σ.toRingEquiv w.1 = w'.1 := by
  have h' := congrArg Subtype.val h
  change SIC.InfinitePlace.mapEquiv σ.toRingEquiv w.1 = w'.1 at h'
  exact h'
omit [NumberField K] [NumberField L] in
theorem below_smul (σ : L ≃ₐ[K] L) (w : NumberField.InfinitePlace L) :
    below (K := K) (σ • w) = below (K := K) w := by
  exact below_eq_of_liesOver (below (K := K) w) (σ • w)
omit [NumberField K] [NumberField L] in
theorem mult_smul (σ : L ≃ₐ[K] L) (w : NumberField.InfinitePlace L) :
    (σ • w).mult = w.mult := by
  unfold NumberField.InfinitePlace.mult
  rw [NumberField.InfinitePlace.isReal_smul_iff]
end Action
end InfinitePlace
end SIC
end
end

section
noncomputable section
namespace SIC
namespace Representation
variable {k G V W U : Type*} [CommRing k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (ρ : Representation k G V) (σ : Representation k G W)
  (τ : Representation k G U)
theorem range_norm_le_invariants : LinearMap.range ρ.norm ≤ ρ.invariants := by
  rintro x ⟨v, rfl⟩
  exact (ρ.mem_invariants _).2 fun g ↦ ρ.self_norm_apply g v
theorem coinvariantsKer_le_ker_norm :
    Representation.Coinvariants.ker ρ ≤ LinearMap.ker ρ.norm := by
  apply Submodule.span_le.mpr
  rintro x ⟨⟨g, v⟩, rfl⟩
  simp [ρ.norm_self_apply]
def normSubmodule : Submodule k ρ.invariants :=
  (LinearMap.range ρ.norm).comap ρ.invariants.subtype
def augmentationSubmodule : Submodule k (LinearMap.ker ρ.norm) :=
  (Representation.Coinvariants.ker ρ).comap (LinearMap.ker ρ.norm).subtype
abbrev TateZero := ρ.invariants ⧸ normSubmodule ρ
abbrev TateNegOne := LinearMap.ker ρ.norm ⧸ augmentationSubmodule ρ
theorem TateZero.mk_eq_zero_iff (x : ρ.invariants) :
    (Submodule.Quotient.mk x : TateZero ρ) = 0 ↔ (x : V) ∈ LinearMap.range ρ.norm := by
  exact (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_comap
theorem TateNegOne.mk_eq_zero_iff (x : LinearMap.ker ρ.norm) :
    (Submodule.Quotient.mk x : TateNegOne ρ) = 0 ↔
      (x : V) ∈ Representation.Coinvariants.ker ρ := by
  exact (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_comap
theorem mem_coinvariantsKer_iff_exists_sum (x : V) :
    x ∈ Representation.Coinvariants.ker ρ ↔ ∃ y : G → V, ∑ g, (ρ g (y g) - y g) = x := by
  classical
  let d : (G → V) →ₗ[k] V := {
    toFun := fun y => ∑ g : G, (ρ g (y g) - y g)
    map_add' := by
      intro y z
      simp only [Pi.add_apply, map_add, add_sub_add_comm, Finset.sum_add_distrib]
    map_smul' := by
      intro c y
      simp [Pi.smul_apply, smul_sub, Finset.smul_sum]
  }
  have hd : LinearMap.range d = Representation.Coinvariants.ker ρ := by
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      change (∑ g : G, (ρ g (y g) - y g)) ∈ Representation.Coinvariants.ker ρ
      apply Submodule.sum_mem
      intro g _
      exact Representation.Coinvariants.sub_mem_ker g (y g)
    · apply Submodule.span_le.mpr
      rintro x ⟨⟨g, v⟩, rfl⟩
      refine ⟨fun h => if h = g then v else 0, ?_⟩
      change (∑ h : G, (ρ h (if h = g then v else 0) - (if h = g then v else 0))) =
        ρ g v - v
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      calc
        (∑ h : G, ρ h (if h = g then v else 0)) =
            ∑ h : G, if h = g then ρ h v else 0 := by
              apply Finset.sum_congr rfl
              intro h _
              split_ifs <;> simp
        _ = ρ g v := by simp
  rw [← hd]
  rfl
variable {ρ σ τ}
theorem IntertwiningMap.map_norm (f : ρ.IntertwiningMap σ) (v : V) :
    f (ρ.norm v) = σ.norm (f v) := by
  simp [Representation.norm, f.isIntertwining]
def IntertwiningMap.invariantsMap (f : ρ.IntertwiningMap σ) : ρ.invariants →ₗ[k] σ.invariants :=
  f.toLinearMap.restrict fun v hv g ↦ by
    change σ g (f v) = f v
    rw [← f.isIntertwining, (ρ.mem_invariants v).mp hv g]
def IntertwiningMap.kerNormMap (f : ρ.IntertwiningMap σ) :
    LinearMap.ker ρ.norm →ₗ[k] LinearMap.ker σ.norm :=
  f.toLinearMap.restrict fun v hv ↦ by
    change σ.norm (f v) = 0
    rw [← IntertwiningMap.map_norm f v, LinearMap.mem_ker.mp hv, map_zero]
def TateZero.map (f : ρ.IntertwiningMap σ) : TateZero ρ →ₗ[k] TateZero σ :=
  (normSubmodule ρ).mapQ (normSubmodule σ) (IntertwiningMap.invariantsMap f) fun x hx ↦ by
    obtain ⟨v, hv⟩ : (x : V) ∈ LinearMap.range ρ.norm := hx
    change (f (x : V)) ∈ LinearMap.range σ.norm
    exact ⟨f v, by rw [← IntertwiningMap.map_norm f v, ← hv]⟩
def TateNegOne.map (f : ρ.IntertwiningMap σ) : TateNegOne ρ →ₗ[k] TateNegOne σ :=
  (augmentationSubmodule ρ).mapQ (augmentationSubmodule σ) (IntertwiningMap.kerNormMap f)
    fun x hx ↦ by
    change (x : V) ∈ Representation.Coinvariants.ker ρ at hx
    change f (x : V) ∈ Representation.Coinvariants.ker σ
    have h : Representation.Coinvariants.ker ρ ≤
        (Representation.Coinvariants.ker σ).comap f.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨g, v⟩, rfl⟩
      change f (ρ g v - v) ∈ Representation.Coinvariants.ker σ
      simpa only [map_sub, f.isIntertwining] using
        Representation.Coinvariants.sub_mem_ker (ρ := σ) g (f v)
    exact h hx
theorem TateZero.hom_ext {f g : TateZero ρ →ₗ[k] TateZero σ}
    (h : ∀ x : ρ.invariants,
      f (Submodule.Quotient.mk x) = g (Submodule.Quotient.mk x)) : f = g := by
  apply Submodule.linearMap_qext (normSubmodule ρ)
  ext x
  exact h x
theorem TateNegOne.hom_ext {f g : TateNegOne ρ →ₗ[k] TateNegOne σ}
    (h : ∀ x : LinearMap.ker ρ.norm,
      f (Submodule.Quotient.mk x) = g (Submodule.Quotient.mk x)) : f = g := by
  apply Submodule.linearMap_qext (augmentationSubmodule ρ)
  ext x
  exact h x
@[simp]
theorem TateZero.map_id :
    TateZero.map (Representation.IntertwiningMap.id ρ) = LinearMap.id := by
  apply TateZero.hom_ext
  intro x
  rfl
theorem TateZero.map_comp (f : σ.IntertwiningMap τ) (g : ρ.IntertwiningMap σ) :
    TateZero.map (f.comp g) = TateZero.map f ∘ₗ TateZero.map g := by
  apply TateZero.hom_ext
  intro x
  rfl
@[simp]
theorem TateNegOne.map_id :
    TateNegOne.map (Representation.IntertwiningMap.id ρ) = LinearMap.id := by
  apply TateNegOne.hom_ext
  intro x
  rfl
theorem TateNegOne.map_comp (f : σ.IntertwiningMap τ) (g : ρ.IntertwiningMap σ) :
    TateNegOne.map (f.comp g) = TateNegOne.map f ∘ₗ TateNegOne.map g := by
  apply TateNegOne.hom_ext
  intro x
  rfl
section Transport
variable {H : Type*} [Group H] [Fintype H]
omit [Fintype G] [Fintype H] in
theorem invariants_comp_equiv (τ : Representation k H V) (e : G ≃* H) :
    Representation.invariants (τ.comp e.toMonoidHom) = τ.invariants := by
  ext v
  change (∀ g : G, τ (e g) v = v) ↔ (∀ h : H, τ h v = v)
  constructor
  · intro hv h
    obtain ⟨g, rfl⟩ := e.surjective h
    exact hv g
  · intro hv g
    exact hv (e g)
theorem norm_comp_equiv (τ : Representation k H V) (e : G ≃* H) :
    Representation.norm (τ.comp e.toMonoidHom) = τ.norm := by
  ext v
  simp only [Representation.norm, LinearMap.sum_apply]
  exact e.toEquiv.sum_comp (fun h : H => τ h v)
omit [Fintype G] [Fintype H] in
theorem coinvariantsKer_comp_equiv (τ : Representation k H V) (e : G ≃* H) :
    Representation.Coinvariants.ker (τ.comp e.toMonoidHom) =
      Representation.Coinvariants.ker τ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨⟨g, v⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker (ρ := τ) (e g) v
  · apply Submodule.span_le.mpr
    rintro x ⟨⟨h, v⟩, rfl⟩
    obtain ⟨g, rfl⟩ := e.surjective h
    exact Representation.Coinvariants.sub_mem_ker (ρ := τ.comp e.toMonoidHom) g v
private def quotientComapEquiv (P Q R S : Submodule k V) (hP : P = Q) (hR : R = S) :
    (P ⧸ R.comap P.subtype) ≃ₗ[k] (Q ⧸ S.comap Q.subtype) := by
  cases hP
  cases hR
  exact LinearEquiv.refl k _
def tateZeroEquiv (e : ρ.Equiv σ) : TateZero ρ ≃ₗ[k] TateZero σ := by
  apply LinearEquiv.ofLinearMap (TateZero.map e.toIntertwiningMap)
    (TateZero.map e.symm.toIntertwiningMap)
  · rw [← TateZero.map_comp, ← Representation.Equiv.toIntertwiningMap_trans,
      e.symm_trans, Representation.Equiv.toIntertwiningMap_refl, TateZero.map_id]
  · rw [← TateZero.map_comp, ← Representation.Equiv.toIntertwiningMap_trans,
      e.trans_symm, Representation.Equiv.toIntertwiningMap_refl, TateZero.map_id]
def tateNegOneEquiv (e : ρ.Equiv σ) : TateNegOne ρ ≃ₗ[k] TateNegOne σ := by
  apply LinearEquiv.ofLinearMap (TateNegOne.map e.toIntertwiningMap)
    (TateNegOne.map e.symm.toIntertwiningMap)
  · rw [← TateNegOne.map_comp, ← Representation.Equiv.toIntertwiningMap_trans,
      e.symm_trans, Representation.Equiv.toIntertwiningMap_refl, TateNegOne.map_id]
  · rw [← TateNegOne.map_comp, ← Representation.Equiv.toIntertwiningMap_trans,
      e.trans_symm, Representation.Equiv.toIntertwiningMap_refl, TateNegOne.map_id]
def tateZeroCompEquiv (τ : Representation k H V) (e : G ≃* H) :
    TateZero (τ.comp e.toMonoidHom) ≃ₗ[k] TateZero τ := by
  exact quotientComapEquiv
    (Representation.invariants (τ.comp e.toMonoidHom)) τ.invariants
    (LinearMap.range (Representation.norm (τ.comp e.toMonoidHom)))
    (LinearMap.range τ.norm) (invariants_comp_equiv τ e)
    (congrArg LinearMap.range (norm_comp_equiv τ e))
def tateNegOneCompEquiv (τ : Representation k H V) (e : G ≃* H) :
    TateNegOne (τ.comp e.toMonoidHom) ≃ₗ[k] TateNegOne τ := by
  exact quotientComapEquiv
    (LinearMap.ker (Representation.norm (τ.comp e.toMonoidHom)))
    (LinearMap.ker τ.norm)
    (Representation.Coinvariants.ker (τ.comp e.toMonoidHom))
    (Representation.Coinvariants.ker τ)
    (congrArg LinearMap.ker (norm_comp_equiv τ e)) (coinvariantsKer_comp_equiv τ e)
end Transport
end Representation
end SIC
end
end

section
noncomputable section
namespace SIC
namespace Representation
variable {k G V W U : Type*} [CommRing k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (ρ : Representation k G V) (σ : Representation k G W)
  (τ : Representation k G U)
variable {ρ σ τ}
private structure TwoPeriodic (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M] where
  a : M →ₗ[k] M
  b : M →ₗ[k] M
  Z : Submodule k M
  Z' : Submodule k M
  B : Submodule k M
  B' : Submodule k M
  hZ : Z = a.ker
  hZ' : Z' = b.ker
  hB : B = b.range
  hB' : B' = a.range
  ab : a.comp b = 0
  ba : b.comp a = 0
private abbrev TwoPeriodic.flip (P : TwoPeriodic k V) : TwoPeriodic k V where
  a := P.b
  b := P.a
  Z := P.Z'
  Z' := P.Z
  B := P.B'
  B' := P.B
  hZ := P.hZ'
  hZ' := P.hZ
  hB := P.hB'
  hB' := P.hB
  ab := P.ba
  ba := P.ab
private abbrev cycleQuotient (Z B : Submodule k V) := Z ⧸ B.comap Z.subtype
private abbrev TwoPeriodic.H (P : TwoPeriodic k V) := cycleQuotient P.Z P.B
private structure TwoPeriodic.Hom (P : TwoPeriodic k V) (Q : TwoPeriodic k W) where
  map : V →ₗ[k] W
  comm_a : map.comp P.a = Q.a.comp map
  comm_b : map.comp P.b = Q.b.comp map
private def TwoPeriodic.Hom.flip {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) : P.flip.Hom Q.flip where
  map := F.map
  comm_a := F.comm_b
  comm_b := F.comm_a
private def TwoPeriodic.Hom.homology {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) : P.H →ₗ[k] Q.H := by
  let zmap : P.Z →ₗ[k] Q.Z := F.map.restrict (by
    intro x hx
    rw [Q.hZ]
    apply LinearMap.mem_ker.mpr
    have ha : P.a x = 0 := LinearMap.mem_ker.mp (P.hZ ▸ hx)
    have hcomm := congrArg (fun m : V →ₗ[k] W => m x) F.comm_a
    change F.map (P.a x) = Q.a (F.map x) at hcomm
    rw [← hcomm, ha, map_zero])
  exact (P.B.comap P.Z.subtype).mapQ (Q.B.comap Q.Z.subtype) zmap (by
    intro x hx
    change F.map (x : V) ∈ Q.B
    rw [P.hB] at hx
    rw [Q.hB]
    obtain ⟨v, hv⟩ := hx
    refine ⟨F.map v, ?_⟩
    have hcomm := congrArg (fun m : V →ₗ[k] W => m v) F.comm_b
    change F.map (P.b v) = Q.b (F.map v) at hcomm
    rw [← hcomm, hv]
    rfl)
private theorem TwoPeriodic.Hom.homology_mk {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) (x : P.Z) :
    F.homology (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨F.map x, by
        rw [Q.hZ]
        apply LinearMap.mem_ker.mpr
        have ha : P.a x = 0 := LinearMap.mem_ker.mp (P.hZ ▸ x.property)
        have hcomm := congrArg (fun m : V →ₗ[k] W => m x) F.comm_a
        change F.map (P.a x) = Q.a (F.map x) at hcomm
        rw [← hcomm, ha, map_zero]⟩ := rfl
private theorem quotient_exact_middle
    {ZV : Submodule k V} {ZW : Submodule k W} {ZU : Submodule k U}
    {BV : Submodule k V} {BW : Submodule k W} {BU : Submodule k U}
    {bW : W →ₗ[k] W} {bU : U →ₗ[k] U} {f : V →ₗ[k] W} {g : W →ₗ[k] U}
    {F₀ : cycleQuotient ZV BV →ₗ[k] cycleQuotient ZW BW}
    {G₀ : cycleQuotient ZW BW →ₗ[k] cycleQuotient ZU BU}
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hbZ : ∀ w, bW w ∈ ZW) (hreflect : ∀ v, f v ∈ ZW → v ∈ ZV)
    (hbg : ∀ w, g (bW w) = bU (g w))
    (hBW : BW = bW.range) (hBU : BU = bU.range)
    (hFmk : ∀ x : ZV, ∃ y : ZW, (y : W) = f x ∧
      F₀ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y)
    (hGmk : ∀ x : ZW, ∃ y : ZU, (y : U) = g x ∧
      G₀ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) :
    Function.Exact F₀ G₀ := by
  intro q
  induction q using Quotient.inductionOn with | _ x =>
  constructor
  · intro hx
    obtain ⟨u, hu, hGu⟩ := hGmk x
    change G₀ (Submodule.Quotient.mk x) = 0 at hx
    rw [hGu] at hx
    have huB' := (Submodule.Quotient.mk_eq_zero (BU.comap ZU.subtype)).mp hx
    have huB : (u : U) ∈ BU := huB'
    rw [hBU] at huB
    obtain ⟨v, hv⟩ := huB
    obtain ⟨w, hw⟩ := hg v
    have hgw : g ((x : W) - bW w) = 0 := by
      calc
        g ((x : W) - bW w) = g (x : W) - bU (g w) := by rw [map_sub, hbg]
        _ = (u : U) - bU v := by rw [hu, hw]
        _ = 0 := by rw [hv, sub_self]
    obtain ⟨v', hv'⟩ := (hfg _).mp hgw
    have hvZ : v' ∈ ZV := hreflect v' (by
      rw [hv']
      exact ZW.sub_mem x.property (hbZ w))
    obtain ⟨y, hy, hFy⟩ := hFmk ⟨v', hvZ⟩
    refine ⟨Submodule.Quotient.mk ⟨v', hvZ⟩, ?_⟩
    change F₀ (Submodule.Quotient.mk ⟨v', hvZ⟩) = Submodule.Quotient.mk x
    rw [hFy]
    apply (Submodule.Quotient.eq _).mpr
    change (y : W) - (x : W) ∈ BW
    rw [hBW, hy, hv']
    exact ⟨-w, by simp⟩
  · rintro ⟨p, hp⟩
    induction p using Quotient.inductionOn with | _ y =>
    rw [← hp]
    obtain ⟨z, hz, hFz⟩ := hFmk y
    change G₀ (F₀ (Submodule.Quotient.mk y)) = 0
    rw [hFz]
    obtain ⟨u, hu, hGu⟩ := hGmk z
    rw [hGu]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (u : U) ∈ BU
    rw [hu, hz, hfg.apply_apply_eq_zero y]
    exact Submodule.zero_mem _
private theorem TwoPeriodic.exact_middle {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {R : TwoPeriodic k U} {F : P.Hom Q} {J : Q.Hom R}
    (hf : Function.Injective F.map) (hg : Function.Surjective J.map)
    (hfg : Function.Exact F.map J.map) :
    Function.Exact F.homology J.homology := by
  apply quotient_exact_middle hg hfg
    (bW := Q.b) (bU := R.b) (hBW := Q.hB) (hBU := R.hB)
  · intro w
    rw [Q.hZ]
    apply LinearMap.mem_ker.mpr
    have hab := congrArg (fun m : W →ₗ[k] W => m w) Q.ab
    exact hab
  · intro v hv
    rw [P.hZ]
    apply LinearMap.mem_ker.mpr
    apply hf
    have hcomm := congrArg (fun m : V →ₗ[k] W => m v) F.comm_a
    change F.map (P.a v) = Q.a (F.map v) at hcomm
    rw [hcomm]
    simpa using LinearMap.mem_ker.mp (Q.hZ ▸ hv)
  · intro w
    have hcomm := congrArg (fun m : W →ₗ[k] U => m w) J.comm_b
    exact hcomm
  · intro x
    refine ⟨⟨F.map x, ?_⟩, rfl, F.homology_mk x⟩
    rw [Q.hZ]
    apply LinearMap.mem_ker.mpr
    have hcomm := congrArg (fun m : V →ₗ[k] W => m x) F.comm_a
    change F.map (P.a x) = Q.a (F.map x) at hcomm
    have hx : P.a x = 0 := LinearMap.mem_ker.mp (P.hZ ▸ x.property)
    simp [← hcomm, hx]
  · intro x
    refine ⟨⟨J.map x, ?_⟩, rfl, J.homology_mk x⟩
    rw [R.hZ]
    apply LinearMap.mem_ker.mpr
    have hcomm := congrArg (fun m : W →ₗ[k] U => m x) J.comm_a
    change J.map (Q.a x) = R.a (J.map x) at hcomm
    have hx : Q.a x = 0 := LinearMap.mem_ker.mp (Q.hZ ▸ x.property)
    simp [← hcomm, hx]
private abbrev TwoPeriodic.M (P : TwoPeriodic k V) := V ⧸ P.B
private abbrev TwoPeriodic.N (P : TwoPeriodic k V) := P.Z'
private def TwoPeriodic.i (P : TwoPeriodic k V) : P.M →ₗ[k] P.N :=
  P.B.liftQ (P.a.codRestrict P.Z' (by
    intro x
    rw [P.hZ']
    exact LinearMap.mem_ker.mpr (congrArg (fun m : V →ₗ[k] V => m x) P.ba))) (by
    intro x hx
    rw [P.hB] at hx
    obtain ⟨y, rfl⟩ := hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact congrArg (fun m : V →ₗ[k] V => m y) P.ab)
private def TwoPeriodic.ι (P : TwoPeriodic k V) : P.H →ₗ[k] P.M :=
  (P.B.comap P.Z.subtype).liftQ (P.B.mkQ.comp P.Z.subtype) (by
    intro x hx
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx))
private def TwoPeriodic.π (P : TwoPeriodic k V) : P.N →ₗ[k] P.flip.H :=
  (P.B'.comap P.Z'.subtype).mkQ
private def TwoPeriodic.Hom.top {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) : P.M →ₗ[k] Q.M :=
  P.B.mapQ Q.B F.map (by
    intro x hx
    rw [P.hB] at hx
    rw [Q.hB]
    obtain ⟨y, rfl⟩ := hx
    refine ⟨F.map y, ?_⟩
    exact (congrArg (fun m : V →ₗ[k] W => m y) F.comm_b).symm)
private def TwoPeriodic.Hom.bottom {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) : P.N →ₗ[k] Q.N :=
  F.map.restrict (by
    intro x hx
    change F.map x ∈ Q.Z'
    rw [Q.hZ']
    apply LinearMap.mem_ker.mpr
    have h := congrArg (fun m : V →ₗ[k] W => m x) F.comm_b
    change F.map (P.b x) = Q.b (F.map x) at h
    have hx0 : P.b x = 0 := by
      apply LinearMap.mem_ker.mp
      rw [← P.hZ']
      exact hx
    rw [← h, hx0, map_zero])
private theorem TwoPeriodic.top_exact {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {R : TwoPeriodic k U} {F : P.Hom Q} {J : Q.Hom R}
    (hg : Function.Surjective J.map) (hfg : Function.Exact F.map J.map) :
    Function.Exact F.top J.top := by
  apply (hfg.exact_mapQ_iff _ _).2
  intro x hx
  obtain ⟨hxJ, hxB⟩ := hx
  rw [R.hB] at hxB
  obtain ⟨u, hu⟩ := hxB
  obtain ⟨w, hw⟩ := hg u
  refine ⟨Q.b w, ?_, ?_⟩
  · rw [Q.hB]
    exact ⟨w, rfl⟩
  · have h := congrArg (fun m : W →ₗ[k] U => m w) J.comm_b
    change J.map (Q.b w) = R.b (J.map w) at h
    rw [hw] at h
    exact h.trans hu
private theorem TwoPeriodic.top_surjective {Q : TwoPeriodic k W} {R : TwoPeriodic k U}
    {J : Q.Hom R} (hg : Function.Surjective J.map) : Function.Surjective J.top := by
  intro x
  induction x using Quotient.inductionOn with | _ u =>
    obtain ⟨w, hw⟩ := hg u
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    change (Submodule.Quotient.mk (J.map w) : R.M) = Submodule.Quotient.mk u
    rw [hw]
private theorem TwoPeriodic.bottom_exact {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {R : TwoPeriodic k U} {F : P.Hom Q} {J : Q.Hom R}
    (hf : Function.Injective F.map) (hfg : Function.Exact F.map J.map) :
    Function.Exact F.bottom J.bottom := by
  intro x
  constructor
  · intro hx
    have hx' : J.map (x : W) = 0 := congrArg Subtype.val hx
    obtain ⟨v, hv⟩ := (hfg _).mp hx'
    have hvZ : v ∈ P.Z' := by
      rw [P.hZ']
      apply LinearMap.mem_ker.mpr
      apply hf
      have h := congrArg (fun m : V →ₗ[k] W => m v) F.comm_b
      change F.map (P.b v) = Q.b (F.map v) at h
      rw [h, hv, LinearMap.mem_ker.mp (Q.hZ' ▸ x.property), map_zero]
    exact ⟨⟨v, hvZ⟩, Subtype.ext hv⟩
  · rintro ⟨v, rfl⟩
    apply Subtype.ext
    exact hfg.apply_apply_eq_zero v
private theorem TwoPeriodic.bottom_injective {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {F : P.Hom Q} (hf : Function.Injective F.map) : Function.Injective F.bottom := by
  intro x y h
  exact Subtype.ext (hf (congrArg Subtype.val h))
private theorem TwoPeriodic.Hom.square {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) : F.bottom.comp P.i = Q.i.comp F.top := by
  apply Submodule.linearMap_qext P.B
  ext x
  change F.map (P.a x) = Q.a (F.map x)
  exact congrArg (fun m : V →ₗ[k] W => m x) F.comm_a
private theorem TwoPeriodic.exact_ι_i (P : TwoPeriodic k V) :
    Function.Exact P.ι P.i := by
  intro q
  induction q using Quotient.inductionOn with | _ x =>
  constructor
  · intro hx
    have hax : P.a x = 0 := congrArg Subtype.val hx
    have hxZ : x ∈ P.Z := by
      rw [P.hZ]
      exact LinearMap.mem_ker.mpr hax
    exact ⟨Submodule.Quotient.mk ⟨x, hxZ⟩, rfl⟩
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with | _ y =>
    have hy : P.a (y : V) = 0 := LinearMap.mem_ker.mp (P.hZ ▸ y.property)
    rw [← hz]
    apply Subtype.ext
    exact hy
private theorem TwoPeriodic.exact_i_π (P : TwoPeriodic k V) :
    Function.Exact P.i P.π := by
  intro x
  constructor
  · intro hx
    change (Submodule.Quotient.mk x : P.flip.H) = 0 at hx
    have hxB : x ∈ P.B'.comap P.Z'.subtype := (Submodule.Quotient.mk_eq_zero _).mp hx
    change (x : V) ∈ P.B' at hxB
    rw [P.hB'] at hxB
    obtain ⟨v, hv⟩ := hxB
    exact ⟨Submodule.Quotient.mk v, Subtype.ext hv⟩
  · rintro ⟨q, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    induction q using Quotient.inductionOn with | _ v =>
      change P.a v ∈ P.B'
      rw [P.hB']
      exact ⟨v, rfl⟩
private theorem TwoPeriodic.ι_injective (P : TwoPeriodic k V) : Function.Injective P.ι := by
  apply LinearMap.ker_eq_bot.mp
  ext q
  induction q using Quotient.inductionOn with | _ x =>
  change (Submodule.Quotient.mk ((x : V) : V) : P.M) = 0 ↔
    (Submodule.Quotient.mk x : P.H) = 0
  simp only [Submodule.Quotient.mk_eq_zero]
  rfl
private theorem TwoPeriodic.π_surjective (P : TwoPeriodic k V) : Function.Surjective P.π :=
  Submodule.mkQ_surjective _
private theorem TwoPeriodic.Hom.top_ι {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) : F.top.comp P.ι = Q.ι.comp F.homology := by
  apply Submodule.linearMap_qext (P.B.comap P.Z.subtype)
  ext x
  rfl
private theorem TwoPeriodic.Hom.bottom_π {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    (F : P.Hom Q) : F.flip.homology.comp P.π = Q.π.comp F.bottom := by
  ext x
  rfl
private def TwoPeriodic.snake {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {R : TwoPeriodic k U} {F : P.Hom Q} {J : Q.Hom R}
    (hf : Function.Injective F.map) (hg : Function.Surjective J.map)
    (hfg : Function.Exact F.map J.map) : R.H →ₗ[k] P.flip.H :=
  SnakeLemma.δ' P.i Q.i R.i F.top J.top
    (top_exact hg hfg) F.bottom J.bottom (bottom_exact hf hfg)
    F.square J.square R.ι R.exact_ι_i P.π P.exact_i_π
    (top_surjective hg) (bottom_injective hf)
private theorem TwoPeriodic.snake_mk {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {R : TwoPeriodic k U} {F : P.Hom Q} {J : Q.Hom R}
    (hf : Function.Injective F.map) (hg : Function.Surjective J.map)
    (hfg : Function.Exact F.map J.map) (x : R.Z) (w : W) (v : P.Z')
    (hw : J.map w = (x : U)) (hv : F.map (v : V) = Q.a w) :
    snake hf hg hfg (Submodule.Quotient.mk x) = Submodule.Quotient.mk v := by
  have htop : J.top (Submodule.Quotient.mk w) = R.ι (Submodule.Quotient.mk x) := by
    change (Submodule.Quotient.mk (J.map w) : R.M) = Submodule.Quotient.mk (x : U)
    rw [hw]
  have hbottom : F.bottom v = Q.i (Submodule.Quotient.mk w) := Subtype.ext hv
  exact SnakeLemma.δ'_eq P.i Q.i R.i F.top J.top
    (top_exact hg hfg) F.bottom J.bottom (bottom_exact hf hfg)
    F.square J.square R.ι R.exact_ι_i P.π P.exact_i_π
    (top_surjective hg) (bottom_injective hf)
    (Submodule.Quotient.mk x) (Submodule.Quotient.mk w) htop v hbottom
private theorem TwoPeriodic.snake_right {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {R : TwoPeriodic k U} {F : P.Hom Q} {J : Q.Hom R}
    (hf : Function.Injective F.map) (hg : Function.Surjective J.map)
    (hfg : Function.Exact F.map J.map) :
    Function.Exact J.homology (snake hf hg hfg) :=
  SnakeLemma.exact_δ'_right P.i Q.i R.i F.top J.top
    (top_exact hg hfg) F.bottom J.bottom (bottom_exact hf hfg)
    F.square J.square Q.ι Q.exact_ι_i R.ι R.exact_ι_i P.π P.exact_i_π
    (top_surjective hg) (bottom_injective hf)
    J.homology J.top_ι R.ι_injective
private theorem TwoPeriodic.snake_left {P : TwoPeriodic k V} {Q : TwoPeriodic k W}
    {R : TwoPeriodic k U} {F : P.Hom Q} {J : Q.Hom R}
    (hf : Function.Injective F.map) (hg : Function.Surjective J.map)
    (hfg : Function.Exact F.map J.map) :
    Function.Exact (snake hf hg hfg) F.flip.homology :=
  SnakeLemma.exact_δ'_left P.i Q.i R.i F.top J.top
    (top_exact hg hfg) F.bottom J.bottom (bottom_exact hf hfg)
    F.square J.square R.ι R.exact_ι_i P.π P.exact_i_π Q.π Q.exact_i_π
    (top_surjective hg) (bottom_injective hf)
    F.flip.homology F.bottom_π P.π_surjective
private def tatePeriodic (ρ : Representation k G V) (s : G)
    (hs : ∀ x : G, x ∈ Subgroup.zpowers s) : TwoPeriodic k V where
  a := ρ s - LinearMap.id
  b := ρ.norm
  Z := ρ.invariants
  Z' := LinearMap.ker ρ.norm
  B := LinearMap.range ρ.norm
  B' := Representation.Coinvariants.ker ρ
  hZ := by
    ext x
    simp only [Representation.mem_invariants_iff_of_forall_mem_zpowers ρ s hs x,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  hZ' := rfl
  hB := rfl
  hB' := Representation.FiniteCyclicGroup.coinvariantsKer_eq_range ρ s hs
  ab := by
    ext x
    simp [LinearMap.sub_apply]
  ba := by
    ext x
    simp [LinearMap.sub_apply]
private def tatePeriodicHom {f : ρ.IntertwiningMap σ} (s : G)
    (hs : ∀ x : G, x ∈ Subgroup.zpowers s) :
    (tatePeriodic ρ s hs).Hom (tatePeriodic σ s hs) where
  map := f.toLinearMap
  comm_a := by
    ext v
    simp [tatePeriodic, LinearMap.sub_apply,
      Representation.IntertwiningMap.isIntertwining ρ σ f s v]
  comm_b := by
    ext v
    exact IntertwiningMap.map_norm f v
theorem TateZero.exact_middle {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Exact (TateZero.map f) (TateZero.map g) := by
  apply quotient_exact_middle (f := f.toLinearMap) (g := g.toLinearMap)
    (bW := σ.norm) (bU := τ.norm) (BW := LinearMap.range σ.norm)
    (BU := LinearMap.range τ.norm) hg hfg
    (hBW := rfl) (hBU := rfl)
  · intro w
    exact range_norm_le_invariants σ ⟨w, rfl⟩
  · intro v hv
    rw [Representation.mem_invariants] at hv ⊢
    intro γ
    apply hf
    calc
      f (ρ γ v) = σ γ (f v) :=
        Representation.IntertwiningMap.isIntertwining ρ σ f γ v
      _ = f v := hv γ
  · intro w
    exact IntertwiningMap.map_norm g w
  · intro x
    exact ⟨IntertwiningMap.invariantsMap f x, rfl, rfl⟩
  · intro x
    exact ⟨IntertwiningMap.invariantsMap g x, rfl, rfl⟩
theorem TateNegOne.exact_middle [IsCyclic G]
    {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Exact (TateNegOne.map f) (TateNegOne.map g) := by
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := G)
  let F := tatePeriodicHom (f := f) s hs
  let J := tatePeriodicHom (f := g) s hs
  change Function.Exact F.flip.homology J.flip.homology
  exact TwoPeriodic.exact_middle (F := F.flip) (J := J.flip) hf hg hfg
def TateZero.δ {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (s : G) (hs : ∀ x : G, x ∈ Subgroup.zpowers s) :
    {d : TateZero τ →ₗ[k] TateNegOne ρ //
      ∀ (x : τ.invariants) (w : W) (v : LinearMap.ker ρ.norm),
        g w = (x : U) → f (v : V) = (σ s - LinearMap.id : W →ₗ[k] W) w →
          d (Submodule.Quotient.mk x) = Submodule.Quotient.mk v} := by
  refine ⟨TwoPeriodic.snake (F := tatePeriodicHom (f := f) s hs)
    (J := tatePeriodicHom (f := g) s hs) hf hg hfg, ?_⟩
  intro x w v hw hv
  exact TwoPeriodic.snake_mk (F := tatePeriodicHom (f := f) s hs)
    (J := tatePeriodicHom (f := g) s hs) hf hg hfg x w v hw hv
def TateNegOne.δ {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (s : G) (hs : ∀ x : G, x ∈ Subgroup.zpowers s) :
    {d : TateNegOne τ →ₗ[k] TateZero ρ //
      ∀ (x : LinearMap.ker τ.norm) (w : W) (v : ρ.invariants),
        g w = (x : U) → f (v : V) = σ.norm w →
          d (Submodule.Quotient.mk x) = Submodule.Quotient.mk v} := by
  refine ⟨TwoPeriodic.snake (F := (tatePeriodicHom (f := f) s hs).flip)
    (J := (tatePeriodicHom (f := g) s hs).flip) hf hg hfg, ?_⟩
  intro x w v hw hv
  exact TwoPeriodic.snake_mk (F := (tatePeriodicHom (f := f) s hs).flip)
    (J := (tatePeriodicHom (f := g) s hs).flip) hf hg hfg x w v hw hv
theorem exact_zero_right {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (s : G) (hs : ∀ x : G, x ∈ Subgroup.zpowers s) :
    Function.Exact (TateZero.map g) (TateZero.δ hf hg hfg s hs).val :=
  TwoPeriodic.snake_right (F := tatePeriodicHom (f := f) s hs)
    (J := tatePeriodicHom (f := g) s hs) hf hg hfg
theorem exact_neg_left {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (s : G) (hs : ∀ x : G, x ∈ Subgroup.zpowers s) :
    Function.Exact (TateZero.δ hf hg hfg s hs).val (TateNegOne.map f) :=
  TwoPeriodic.snake_left (F := tatePeriodicHom (f := f) s hs)
    (J := tatePeriodicHom (f := g) s hs) hf hg hfg
theorem exact_neg_right {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (s : G) (hs : ∀ x : G, x ∈ Subgroup.zpowers s) :
    Function.Exact (TateNegOne.map g) (TateNegOne.δ hf hg hfg s hs).val :=
  TwoPeriodic.snake_right (F := (tatePeriodicHom (f := f) s hs).flip)
    (J := (tatePeriodicHom (f := g) s hs).flip) hf hg hfg
theorem exact_zero_left {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (s : G) (hs : ∀ x : G, x ∈ Subgroup.zpowers s) :
    Function.Exact (TateNegOne.δ hf hg hfg s hs).val (TateZero.map f) :=
  TwoPeriodic.snake_left (F := (tatePeriodicHom (f := f) s hs).flip)
    (J := (tatePeriodicHom (f := g) s hs).flip) hf hg hfg
end Representation
end SIC
end
end

section
namespace SIC.Representation
section Subrepresentations
variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}
def Subrepresentation.subtype (W : Subrepresentation ρ) :
    W.toRepresentation.IntertwiningMap ρ where
  toLinearMap := W.toSubmodule.subtype
  isIntertwining' := by intro g; ext x; rfl
@[simp]
theorem Subrepresentation.subtype_apply (W : Subrepresentation ρ) (x : W.toSubmodule) :
    Subrepresentation.subtype W x = x := rfl
theorem Subrepresentation.subtype_injective (W : Subrepresentation ρ) :
    Function.Injective (Subrepresentation.subtype W) := Subtype.val_injective
def Subrepresentation.inclusion {W W' : Subrepresentation ρ} (h : W ≤ W') :
    W.toRepresentation.IntertwiningMap W'.toRepresentation where
  toLinearMap := Submodule.inclusion h
  isIntertwining' := by intro g; ext x; rfl
theorem Subrepresentation.inclusion_injective {W W' : Subrepresentation ρ} (h : W ≤ W') :
    Function.Injective (Subrepresentation.inclusion h) := Submodule.inclusion_injective h
end Subrepresentations
section RangeRestriction
variable {k G V W U : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
  {ρ : Representation k G V} {σ : Representation k G W}
  {τ : Representation k G U} (f : ρ.IntertwiningMap σ)
namespace IntertwiningMap
def rangeRestrict : ρ.IntertwiningMap f.range.toRepresentation where
  toLinearMap := f.toLinearMap.rangeRestrict
  isIntertwining' := by
    intro γ
    ext x
    exact Representation.IntertwiningMap.isIntertwining ρ σ f γ x
theorem rangeRestrict_surjective : Function.Surjective (rangeRestrict f) :=
  f.toLinearMap.surjective_rangeRestrict
theorem exact_rangeRestrict_iff (g : σ.IntertwiningMap τ) :
    Function.Exact f (rangeRestrict g) ↔ Function.Exact f g :=
  (g.range.toSubmodule.subtype_injective.comp_exact_iff_exact).symm
end IntertwiningMap
end RangeRestriction
def integral {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) : Representation ℤ G V where
  toFun g := (ρ g).restrictScalars ℤ
  map_one' := by ext; simp
  map_mul' g h := by ext; simp
@[simp] theorem integral_apply {R G V : Type*} [Ring R] [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (g : G) (v : V) :
    integral ρ g v = ρ g v := rfl
section Products
variable {k G ι : Type*} [CommRing k] [Group G]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
def pi (ρ : ∀ i, Representation k G (V i)) :
    Representation k G (∀ i, V i) where
  toFun g := LinearMap.piMap fun i => ρ i g
  map_one' := by ext x i; simp
  map_mul' g h := by ext x i; simp
@[simp] theorem pi_apply (ρ : ∀ i, Representation k G (V i))
    (g : G) (x : ∀ i, V i) (i : ι) : (pi ρ g x) i = ρ i g (x i) := rfl
end Products
end SIC.Representation
end

section
noncomputable section
namespace SIC
namespace Representation
variable {k G V W U : Type*} [CommRing k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (ρ : Representation k G V) (σ : Representation k G W)
  (τ : Representation k G U)
def herbrandQuotient : ℚ :=
  (Nat.card (TateZero ρ) : ℚ) / Nat.card (TateNegOne ρ)
structure HasHerbrandQuotient : Prop where
  finite_tateZero : Finite (TateZero ρ)
  finite_tateNegOne : Finite (TateNegOne ρ)
theorem hasHerbrandQuotient_iff_ne_zero :
    HasHerbrandQuotient ρ ↔ herbrandQuotient ρ ≠ 0 := by
  simp only [herbrandQuotient, div_ne_zero_iff, Nat.cast_ne_zero, Nat.card_ne_zero]
  constructor
  · intro h
    exact ⟨⟨⟨0⟩, h.finite_tateZero⟩, ⟨⟨0⟩, h.finite_tateNegOne⟩⟩
  · rintro ⟨⟨_, h₀⟩, ⟨_, h₁⟩⟩
    exact ⟨h₀, h₁⟩
theorem hasHerbrandQuotient_iff_of_eq' {ρ : Representation k G V}
    {σ : Representation k G W} (h : herbrandQuotient ρ = herbrandQuotient σ) :
    HasHerbrandQuotient ρ ↔ HasHerbrandQuotient σ := by
  rw [hasHerbrandQuotient_iff_ne_zero, hasHerbrandQuotient_iff_ne_zero, h]
theorem herbrandQuotient_eq_of_iff' {ρ : Representation k G V}
    {σ : Representation k G W}
    (hiff : HasHerbrandQuotient ρ ↔ HasHerbrandQuotient σ)
    (heq : HasHerbrandQuotient σ → herbrandQuotient ρ = herbrandQuotient σ) :
    herbrandQuotient ρ = herbrandQuotient σ := by
  by_cases hσ : HasHerbrandQuotient σ
  · exact heq hσ
  · have hρ : ¬HasHerbrandQuotient ρ := fun h => hσ (hiff.mp h)
    have hzρ : herbrandQuotient ρ = 0 := by
      by_contra hz
      exact hρ ((hasHerbrandQuotient_iff_ne_zero ρ).2 hz)
    have hzσ : herbrandQuotient σ = 0 := by
      by_contra hz
      exact hσ ((hasHerbrandQuotient_iff_ne_zero σ).2 hz)
    exact hzρ.trans hzσ.symm
theorem hasHerbrandQuotient_of_subsingleton (h₀ : Subsingleton (TateZero ρ))
    (h₁ : Subsingleton (TateNegOne ρ)) : HasHerbrandQuotient ρ := by
  exact ⟨@Finite.of_subsingleton _ h₀, @Finite.of_subsingleton _ h₁⟩
theorem herbrandQuotient_eq_card_tateZero (h₁ : Subsingleton (TateNegOne ρ)) :
    herbrandQuotient ρ = Nat.card (TateZero ρ) := by
  have hc₁ : Nat.card (TateNegOne ρ) = 1 := @Nat.card_unique _ ⟨0⟩ h₁
  rw [herbrandQuotient, hc₁]
  norm_num
theorem herbrandQuotient_eq_one_of_subsingleton (h₀ : Subsingleton (TateZero ρ))
    (h₁ : Subsingleton (TateNegOne ρ)) : herbrandQuotient ρ = 1 := by
  rw [herbrandQuotient_eq_card_tateZero ρ h₁, @Nat.card_unique _ ⟨0⟩ h₀]
  norm_num
theorem subsingleton_tateZero_of_herbrandQuotient_eq_one (h : HasHerbrandQuotient ρ)
    (h₁ : Subsingleton (TateNegOne ρ)) (hone : herbrandQuotient ρ = 1) :
    Subsingleton (TateZero ρ) := by
  have hc : Nat.card (TateZero ρ) = 1 := by
    exact_mod_cast (herbrandQuotient_eq_card_tateZero ρ h₁).symm.trans hone
  exact (@Finite.card_le_one_iff_subsingleton _ h.finite_tateZero).mp hc.le
theorem hasHerbrandQuotient_of_finite [Finite V] : HasHerbrandQuotient ρ := by
  have h₀ : Finite ρ.invariants := Finite.of_injective _ Subtype.val_injective
  have h₁ : Finite (LinearMap.ker ρ.norm) :=
    Finite.of_injective _ Subtype.val_injective
  exact ⟨@Quotient.finite _ h₀ _, @Quotient.finite _ h₁ _⟩
private theorem card_invariants_eq_norm_mul_tateZero :
    Nat.card ρ.invariants = Nat.card ρ.norm.range * Nat.card (TateZero ρ) := by
  calc
    _ = Nat.card (normSubmodule ρ) * Nat.card (TateZero ρ) :=
      Submodule.card_eq_card_quotient_mul_card _
    _ = _ := congrArg (· * Nat.card (TateZero ρ))
      (Nat.card_congr
        (Submodule.comapSubtypeEquivOfLe (range_norm_le_invariants ρ)).toEquiv)
private theorem card_kerNorm_eq_aug_mul_tateNegOne :
    Nat.card ρ.norm.ker =
      Nat.card (Representation.Coinvariants.ker ρ) * Nat.card (TateNegOne ρ) := by
  calc
    _ = Nat.card (augmentationSubmodule ρ) * Nat.card (TateNegOne ρ) :=
      Submodule.card_eq_card_quotient_mul_card _
    _ = _ := congrArg (· * Nat.card (TateNegOne ρ))
      (Nat.card_congr
        (Submodule.comapSubtypeEquivOfLe (coinvariantsKer_le_ker_norm ρ)).toEquiv)
private theorem card_eq_ker_mul_range {A B : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (a : A →ₗ[k] B) :
    Nat.card A = Nat.card a.ker * Nat.card a.range := by
  rw [Submodule.card_eq_card_quotient_mul_card a.ker,
    Nat.card_congr (a.quotKerEquivRange).toEquiv]
theorem herbrandQuotient_eq_one_of_finite [IsCyclic G] [Finite V] :
    herbrandQuotient ρ = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let D : V →ₗ[k] V := ρ g - LinearMap.id
  have hInv : ρ.invariants = D.ker := by
    ext x
    simp only [Representation.mem_invariants_iff_of_forall_mem_zpowers ρ g hg x,
      LinearMap.mem_ker, D, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have hAug : Representation.Coinvariants.ker ρ = D.range := by
    exact Representation.FiniteCyclicGroup.coinvariantsKer_eq_range ρ g hg
  have hD := card_eq_ker_mul_range D
  have hN := card_eq_ker_mul_range ρ.norm
  have hNormPos : 0 < Nat.card ρ.norm.range :=
    @Nat.card_pos _ ⟨0⟩ (Finite.of_injective _ Subtype.val_injective)
  have hDPos : 0 < Nat.card D.range :=
    @Nat.card_pos _ ⟨0⟩ (Finite.of_injective _ Subtype.val_injective)
  have hZero' : Nat.card D.ker =
      Nat.card ρ.norm.range * Nat.card (TateZero ρ) := by
    rw [← hInv]
    exact card_invariants_eq_norm_mul_tateZero ρ
  have hNeg' : Nat.card ρ.norm.ker =
      Nat.card D.range * Nat.card (TateNegOne ρ) := by
    rw [← hAug]
    exact card_kerNorm_eq_aug_mul_tateNegOne ρ
  have hCard : Nat.card (TateZero ρ) = Nat.card (TateNegOne ρ) := by
    have h : Nat.card ρ.norm.range * Nat.card (TateZero ρ) * Nat.card D.range =
        Nat.card D.range * Nat.card (TateNegOne ρ) * Nat.card ρ.norm.range := by
      calc
        _ = Nat.card D.ker * Nat.card D.range := by rw [← hZero']
        _ = Nat.card V := hD.symm
        _ = Nat.card ρ.norm.ker * Nat.card ρ.norm.range := hN
        _ = _ := by rw [hNeg']
    apply Nat.mul_left_cancel hNormPos
    apply Nat.mul_right_cancel hDPos
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  have hNegPos : (Nat.card (TateNegOne ρ) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos _ ⟨0⟩
      (hasHerbrandQuotient_of_finite ρ).finite_tateNegOne).ne'
  simp [herbrandQuotient, hCard, hNegPos]
omit [Fintype G] in
private abbrev trivialInt : Representation ℤ G ℤ :=
  Representation.trivial ℤ G ℤ
private theorem trivialInt_norm (x : ℤ) :
    (trivialInt (G := G)).norm x = Fintype.card G * x := by
  simp [trivialInt, Representation.norm]
omit [Fintype G] in
private theorem trivialInt_invariants : (trivialInt (G := G)).invariants = ⊤ :=
  Representation.invariants_eq_top (Representation.trivial ℤ G ℤ)
private theorem trivialInt_norm_range : LinearMap.range (trivialInt (G := G)).norm =
    (Ideal.span {(Fintype.card G : ℤ)} : Submodule ℤ ℤ) := by
  ext x
  simp only [LinearMap.mem_range, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [trivialInt_norm]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [trivialInt_norm]⟩
private def trivialInt_tateZeroEquiv :
    TateZero (trivialInt (G := G)) ≃ ZMod (Fintype.card G) := by
  let e : (trivialInt (G := G)).invariants ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofEq _ _ trivialInt_invariants).trans Submodule.topEquiv
  have he (x : (trivialInt (G := G)).invariants) : e x = (x : ℤ) := rfl
  have hmap : Submodule.map (e : _ →ₗ[ℤ] ℤ) (normSubmodule (trivialInt (G := G))) =
      (Ideal.span {(Fintype.card G : ℤ)} : Submodule ℤ ℤ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (y : ℤ) ∈ LinearMap.range (trivialInt (G := G)).norm at hy
      simpa only [LinearEquiv.coe_coe, he, ← trivialInt_norm_range] using hy
    · intro hx
      have hxinv : x ∈ (trivialInt (G := G)).invariants := by
        rw [trivialInt_invariants]
        trivial
      refine ⟨⟨x, hxinv⟩, ?_, ?_⟩
      · change x ∈ LinearMap.range (trivialInt (G := G)).norm
        rwa [trivialInt_norm_range]
      · rfl
  exact ((Submodule.Quotient.equiv _ _ e hmap).toEquiv).trans
    (Int.quotientSpanNatEquivZMod (Fintype.card G)).toEquiv
private theorem trivialInt_tateNegOne_subsingleton :
    Subsingleton (TateNegOne (trivialInt (G := G))) := by
  have hn : (Fintype.card G : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinj : Function.Injective (trivialInt (G := G)).norm := by
    intro x y h
    rw [trivialInt_norm, trivialInt_norm] at h
    exact (mul_left_cancel₀ hn) h
  have htop : augmentationSubmodule (trivialInt (G := G)) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hx : (x : ℤ) = 0 := hinj (by simpa only [LinearMap.mem_ker, map_zero] using x.property)
    have hx' : x = 0 := Subtype.ext hx
    simp [hx']
  change Subsingleton (LinearMap.ker (trivialInt (G := G)).norm ⧸
    augmentationSubmodule (trivialInt (G := G)))
  rw [htop]
  infer_instance
theorem hasHerbrandQuotient_trivial :
    HasHerbrandQuotient (Representation.trivial ℤ G ℤ) := by
  exact ⟨Finite.of_equiv _ (trivialInt_tateZeroEquiv (G := G)).symm,
    @Finite.of_subsingleton _ (trivialInt_tateNegOne_subsingleton (G := G))⟩
theorem herbrandQuotient_trivial :
    herbrandQuotient (Representation.trivial ℤ G ℤ) = Fintype.card G := by
  change herbrandQuotient (trivialInt (G := G)) = Fintype.card G
  have hzero : Nat.card (TateZero (trivialInt (G := G))) = Fintype.card G := by
    rw [Nat.card_congr (trivialInt_tateZeroEquiv (G := G)), Nat.card_zmod]
  have hneg : Nat.card (TateNegOne (trivialInt (G := G))) = 1 :=
    @Nat.card_unique _ ⟨0⟩ (trivialInt_tateNegOne_subsingleton (G := G))
  simp [herbrandQuotient, hzero, hneg]
variable {ρ σ τ}
private theorem card_exact_hexagon {A B C D E F : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (a : A →ₗ[k] B) (b : B →ₗ[k] C) (c : C →ₗ[k] D)
    (d : D →ₗ[k] E) (e : E →ₗ[k] F) (f : F →ₗ[k] A)
    (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hcd : Function.Exact c d) (hde : Function.Exact d e)
    (hef : Function.Exact e f) (hfa : Function.Exact f a) :
    Nat.card A * Nat.card C * Nat.card E =
      Nat.card B * Nat.card D * Nat.card F := by
  have hA : Nat.card A = Nat.card f.range * Nat.card a.range := by
    rw [card_eq_ker_mul_range a]
    congr 1
    exact Nat.card_congr (LinearEquiv.ofEq _ _ (by ext x; exact hfa x)).toEquiv
  have hB : Nat.card B = Nat.card a.range * Nat.card b.range := by
    rw [card_eq_ker_mul_range b]
    congr 1
    exact Nat.card_congr (LinearEquiv.ofEq _ _ (by ext x; exact hab x)).toEquiv
  have hC : Nat.card C = Nat.card b.range * Nat.card c.range := by
    rw [card_eq_ker_mul_range c]
    congr 1
    exact Nat.card_congr (LinearEquiv.ofEq _ _ (by ext x; exact hbc x)).toEquiv
  have hD : Nat.card D = Nat.card c.range * Nat.card d.range := by
    rw [card_eq_ker_mul_range d]
    congr 1
    exact Nat.card_congr (LinearEquiv.ofEq _ _ (by ext x; exact hcd x)).toEquiv
  have hE : Nat.card E = Nat.card d.range * Nat.card e.range := by
    rw [card_eq_ker_mul_range e]
    congr 1
    exact Nat.card_congr (LinearEquiv.ofEq _ _ (by ext x; exact hde x)).toEquiv
  have hF : Nat.card F = Nat.card e.range * Nat.card f.range := by
    rw [card_eq_ker_mul_range f]
    congr 1
    exact Nat.card_congr (LinearEquiv.ofEq _ _ (by ext x; exact hef x)).toEquiv
  rw [hA, hB, hC, hD, hE, hF]
  ring
private theorem finite_of_exact_middle {A B C : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] (hA : Finite A) (hC : Finite C)
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hfg : Function.Exact f g) : Finite B := by
  have heq : f.range = g.ker := by
    ext b
    exact (hfg b).symm
  have hk : Finite g.ker := by
    rw [← heq]
    exact @Finite.of_surjective _ _ hA f.rangeRestrict f.surjective_rangeRestrict
  have hr : Finite g.range := @Finite.of_injective _ _ hC _ Subtype.val_injective
  have hq : Finite (B ⧸ g.ker) :=
    @Finite.of_equiv _ g.range hr (g.quotKerEquivRange).symm.toEquiv
  have hq' : Finite (B ⧸ g.ker.toAddSubgroup) := by
    change Finite (B ⧸ g.ker)
    exact hq
  exact @Finite.of_addSubgroup_quotient _ _ g.ker.toAddSubgroup hk hq'
theorem HasHerbrandQuotient.of_left_of_right [IsCyclic G] {f : ρ.IntertwiningMap σ}
    {g : σ.IntertwiningMap τ} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h₁ : HasHerbrandQuotient ρ) (h₃ : HasHerbrandQuotient τ) :
    HasHerbrandQuotient σ := by
  have hzero : Finite (TateZero σ) :=
    finite_of_exact_middle h₁.finite_tateZero h₃.finite_tateZero
      (TateZero.map f) (TateZero.map g)
      (TateZero.exact_middle hf hg hfg)
  have hneg : Finite (TateNegOne σ) :=
    finite_of_exact_middle h₁.finite_tateNegOne h₃.finite_tateNegOne
      (TateNegOne.map f) (TateNegOne.map g)
      (TateNegOne.exact_middle hf hg hfg)
  exact ⟨hzero, hneg⟩
theorem HasHerbrandQuotient.of_middle_of_right [IsCyclic G] {f : ρ.IntertwiningMap σ}
    {g : σ.IntertwiningMap τ} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h₂ : HasHerbrandQuotient σ) (h₃ : HasHerbrandQuotient τ) :
    HasHerbrandQuotient ρ := by
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := G)
  have hzero : Finite (TateZero ρ) :=
    finite_of_exact_middle h₃.finite_tateNegOne h₂.finite_tateZero
      (TateNegOne.δ hf hg hfg s hs).val (TateZero.map f)
      (exact_zero_left hf hg hfg s hs)
  have hneg : Finite (TateNegOne ρ) :=
    finite_of_exact_middle h₃.finite_tateZero h₂.finite_tateNegOne
      (TateZero.δ hf hg hfg s hs).val (TateNegOne.map f)
      (exact_neg_left hf hg hfg s hs)
  exact ⟨hzero, hneg⟩
theorem HasHerbrandQuotient.of_left_of_middle [IsCyclic G] {f : ρ.IntertwiningMap σ}
    {g : σ.IntertwiningMap τ} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h₁ : HasHerbrandQuotient ρ) (h₂ : HasHerbrandQuotient σ) :
    HasHerbrandQuotient τ := by
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := G)
  have hzero : Finite (TateZero τ) :=
    finite_of_exact_middle h₂.finite_tateZero h₁.finite_tateNegOne
      (TateZero.map g) (TateZero.δ hf hg hfg s hs).val
      (exact_zero_right hf hg hfg s hs)
  have hneg : Finite (TateNegOne τ) :=
    finite_of_exact_middle h₂.finite_tateNegOne h₁.finite_tateZero
      (TateNegOne.map g) (TateNegOne.δ hf hg hfg s hs).val
      (exact_neg_right hf hg hfg s hs)
  exact ⟨hzero, hneg⟩
theorem herbrandQuotient_eq_mul [IsCyclic G] {f : ρ.IntertwiningMap σ}
    {g : σ.IntertwiningMap τ} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h₁ : HasHerbrandQuotient ρ) (h₃ : HasHerbrandQuotient τ) :
    herbrandQuotient σ = herbrandQuotient ρ * herbrandQuotient τ := by
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := G)
  have h₂ := HasHerbrandQuotient.of_left_of_right hf hg hfg h₁ h₃
  have hcard := card_exact_hexagon
    (TateZero.map f) (TateZero.map g) (TateZero.δ hf hg hfg s hs).val
    (TateNegOne.map f) (TateNegOne.map g) (TateNegOne.δ hf hg hfg s hs).val
    (TateZero.exact_middle hf hg hfg) (exact_zero_right hf hg hfg s hs)
    (exact_neg_left hf hg hfg s hs) (TateNegOne.exact_middle hf hg hfg)
    (exact_neg_right hf hg hfg s hs) (exact_zero_left hf hg hfg s hs)
  have h₁pos : (Nat.card (TateNegOne ρ) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos _ ⟨0⟩ h₁.finite_tateNegOne).ne'
  have h₂pos : (Nat.card (TateNegOne σ) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos _ ⟨0⟩ h₂.finite_tateNegOne).ne'
  have h₃pos : (Nat.card (TateNegOne τ) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos _ ⟨0⟩ h₃.finite_tateNegOne).ne'
  dsimp [herbrandQuotient]
  field_simp [h₁pos, h₂pos, h₃pos]
  have hcard' : (Nat.card (TateZero σ) : ℚ) * Nat.card (TateNegOne ρ) *
      Nat.card (TateNegOne τ) =
      (Nat.card (TateZero ρ) : ℚ) * Nat.card (TateZero τ) *
        Nat.card (TateNegOne σ) := by
    exact_mod_cast hcard.symm
  calc
    _ = (Nat.card (TateZero ρ) : ℚ) * Nat.card (TateZero τ) *
        Nat.card (TateNegOne σ) := hcard'
    _ = _ := by ring
section Factorization
variable (f : ρ.IntertwiningMap σ)
private abbrev kerRep := f.ker.toRepresentation
private abbrev rangeRep := f.range.toRepresentation
private abbrev cokerRep := σ.quotient f.range.toSubmodule f.range.apply_mem_toSubmodule
private def cokerProj : σ.IntertwiningMap (cokerRep f) where
  toLinearMap := f.range.toSubmodule.mkQ
  isIntertwining' := by intro γ; ext x; rfl
omit [Fintype G] in
private theorem ker_range_exact :
    Function.Exact (Subrepresentation.subtype f.ker) (IntertwiningMap.rangeRestrict f) := by
  intro x
  constructor
  · intro hx
    have hfx : f x = 0 := congrArg Subtype.val hx
    exact ⟨⟨x, hfx⟩, rfl⟩
  · rintro ⟨a, ha⟩
    rw [← ha]
    apply Subtype.ext
    exact a.property
omit [Fintype G] in
private theorem range_coker_exact :
    Function.Exact (Subrepresentation.subtype f.range) (cokerProj f) := by
  intro x
  constructor
  · intro hx
    have hx' : x ∈ f.range.toSubmodule :=
      (Submodule.Quotient.mk_eq_zero f.range.toSubmodule).mp hx
    exact ⟨⟨x, hx'⟩, rfl⟩
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact (Submodule.Quotient.mk_eq_zero f.range.toSubmodule).mpr a.property
omit [Fintype G] in
private theorem cokerProj_surjective : Function.Surjective (cokerProj f) :=
  f.range.toSubmodule.mkQ_surjective
end Factorization
theorem hasHerbrandQuotient_iff_of_finite_ker_coker [IsCyclic G] (f : ρ.IntertwiningMap σ)
    (hker : Finite (LinearMap.ker f.toLinearMap))
    (hcoker : Finite (W ⧸ LinearMap.range f.toLinearMap)) :
    HasHerbrandQuotient ρ ↔ HasHerbrandQuotient σ := by
  have : Finite f.ker.toSubmodule := hker
  have hK : HasHerbrandQuotient (kerRep f) := hasHerbrandQuotient_of_finite _
  have : Finite (W ⧸ f.range.toSubmodule) := hcoker
  have hC : HasHerbrandQuotient (cokerRep f) := hasHerbrandQuotient_of_finite _
  constructor
  · intro hV
    have hR : HasHerbrandQuotient (rangeRep f) :=
      HasHerbrandQuotient.of_left_of_middle (Subrepresentation.subtype_injective f.ker)
        (IntertwiningMap.rangeRestrict_surjective f) (ker_range_exact f) hK hV
    exact HasHerbrandQuotient.of_left_of_right (Subrepresentation.subtype_injective f.range)
      (cokerProj_surjective f) (range_coker_exact f) hR hC
  · intro hW
    have hR : HasHerbrandQuotient (rangeRep f) :=
      HasHerbrandQuotient.of_middle_of_right (Subrepresentation.subtype_injective f.range)
        (cokerProj_surjective f) (range_coker_exact f) hW hC
    exact HasHerbrandQuotient.of_left_of_right (Subrepresentation.subtype_injective f.ker)
      (IntertwiningMap.rangeRestrict_surjective f) (ker_range_exact f) hK hR
theorem herbrandQuotient_eq_of_finite_ker_coker [IsCyclic G] (f : ρ.IntertwiningMap σ)
    (hker : Finite (LinearMap.ker f.toLinearMap))
    (hcoker : Finite (W ⧸ LinearMap.range f.toLinearMap)) :
    herbrandQuotient ρ = herbrandQuotient σ := by
  apply herbrandQuotient_eq_of_iff'
    (hasHerbrandQuotient_iff_of_finite_ker_coker f hker hcoker)
  intro h
  have : Finite f.ker.toSubmodule := hker
  have hK : HasHerbrandQuotient (kerRep f) := hasHerbrandQuotient_of_finite _
  have : Finite (W ⧸ f.range.toSubmodule) := hcoker
  have hC : HasHerbrandQuotient (cokerRep f) := hasHerbrandQuotient_of_finite _
  have hR : HasHerbrandQuotient (rangeRep f) :=
    HasHerbrandQuotient.of_middle_of_right (Subrepresentation.subtype_injective f.range)
      (cokerProj_surjective f) (range_coker_exact f) h hC
  have hVR := herbrandQuotient_eq_mul (Subrepresentation.subtype_injective f.ker)
    (IntertwiningMap.rangeRestrict_surjective f) (ker_range_exact f) hK hR
  have hRW := herbrandQuotient_eq_mul (Subrepresentation.subtype_injective f.range)
    (cokerProj_surjective f) (range_coker_exact f) hR hC
  have hKone : herbrandQuotient (kerRep f) = 1 :=
    herbrandQuotient_eq_one_of_finite _
  have hCone : herbrandQuotient (cokerRep f) = 1 :=
    herbrandQuotient_eq_one_of_finite _
  rw [hKone, one_mul] at hVR
  rw [hCone, mul_one] at hRW
  exact hVR.trans hRW.symm
theorem herbrandQuotient_eq_of_injective_of_finite_coker [IsCyclic G]
    (f : ρ.IntertwiningMap σ) (hinj : Function.Injective f)
    (hcoker : Finite (W ⧸ LinearMap.range f.toLinearMap)) :
    herbrandQuotient ρ = herbrandQuotient σ := by
  have hker : Finite (LinearMap.ker f.toLinearMap) := by
    rw [LinearMap.ker_eq_bot.mpr hinj]
    infer_instance
  exact herbrandQuotient_eq_of_finite_ker_coker f hker hcoker
theorem HasHerbrandQuotient.of_exact_of_finite_coker [IsCyclic G]
    {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hcoker : Finite (U ⧸ LinearMap.range g.toLinearMap))
    (h₁ : HasHerbrandQuotient ρ) (h₂ : HasHerbrandQuotient σ) :
    HasHerbrandQuotient τ := by
  have hR := HasHerbrandQuotient.of_left_of_middle hf
    (IntertwiningMap.rangeRestrict_surjective g)
    ((IntertwiningMap.exact_rangeRestrict_iff f g).mpr hfg) h₁ h₂
  have : Finite (U ⧸ g.range.toSubmodule) := hcoker
  have hC : HasHerbrandQuotient (cokerRep g) := hasHerbrandQuotient_of_finite _
  exact HasHerbrandQuotient.of_left_of_right (Subrepresentation.subtype_injective g.range)
    (cokerProj_surjective g) (range_coker_exact g) hR hC
theorem herbrandQuotient_eq_mul_of_finite_coker [IsCyclic G]
    {f : ρ.IntertwiningMap σ} {g : σ.IntertwiningMap τ}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hcoker : Finite (U ⧸ LinearMap.range g.toLinearMap))
    (h₁ : HasHerbrandQuotient ρ) (h₃ : HasHerbrandQuotient τ) :
    herbrandQuotient σ = herbrandQuotient ρ * herbrandQuotient τ := by
  have : Finite (U ⧸ g.range.toSubmodule) := hcoker
  have hC : HasHerbrandQuotient (cokerRep g) := hasHerbrandQuotient_of_finite _
  have hR := HasHerbrandQuotient.of_middle_of_right
    (Subrepresentation.subtype_injective g.range) (cokerProj_surjective g)
    (range_coker_exact g) h₃ hC
  have hRC := herbrandQuotient_eq_mul (Subrepresentation.subtype_injective g.range)
    (cokerProj_surjective g) (range_coker_exact g) hR hC
  have hCone : herbrandQuotient (cokerRep g) = 1 :=
    herbrandQuotient_eq_one_of_finite _
  rw [hCone, mul_one] at hRC
  rw [hRC]
  exact herbrandQuotient_eq_mul hf (IntertwiningMap.rangeRestrict_surjective g)
    ((IntertwiningMap.exact_rangeRestrict_iff f g).mpr hfg) h₁ hR
section Transport
variable {H : Type*} [Group H] [Fintype H]
theorem herbrandQuotient_eq_of_equivs
    (ρ : Representation k G V) (τ : Representation k H W)
    (eZero : TateZero ρ ≃ TateZero τ) (eNegOne : TateNegOne ρ ≃ TateNegOne τ) :
    herbrandQuotient ρ = herbrandQuotient τ := by
  unfold herbrandQuotient
  rw [Nat.card_congr eZero, Nat.card_congr eNegOne]
theorem herbrandQuotient_equiv (e : ρ.Equiv σ) :
    herbrandQuotient ρ = herbrandQuotient σ := by
  exact herbrandQuotient_eq_of_equivs ρ σ
    (tateZeroEquiv e).toEquiv (tateNegOneEquiv e).toEquiv
end Transport
end Representation
end SIC
end
end
