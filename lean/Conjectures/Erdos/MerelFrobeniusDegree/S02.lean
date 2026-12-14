import Mathlib.RingTheory.TensorProduct.Pi
import Conjectures.Erdos.MerelFrobeniusDegree.S01

-- Seesaw.Equations
section

/-! The Čech differential together with a normalization along a chosen section.
Here A denotes a product of chart rings and B a product of overlap rings. -/

namespace MerelFD.Seesaw

open TensorProduct

noncomputable section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (l r : A →ₐ[R] B) (e : A →ₐ[R] R) (t : B)

/-- Compatibility reads l(a) = t r(a). The second component fixes the value
on a section of the projection. -/
def equations : A →ₗ[R] B × R :=
  (l.toLinearMap - (LinearMap.mulLeft R t).comp r.toLinearMap).prod e.toLinearMap

theorem equations_apply (x : A) : equations l r e t x = (l x - t * r x, e x) := rfl

theorem equations_target (x : A) :
    equations l r e t x = (0, 1) ↔ l x = t * r x ∧ e x = 1 := by
  rw [equations_apply, Prod.mk.injEq, sub_eq_zero]

variable (K : Type*) [CommRing K] [Algebra R K]

/-- Extension of one of the two restrictions to a fibre. -/
def extendMap (u : A →ₐ[R] B) : K ⊗[R] A →ₐ[K] K ⊗[R] B :=
  Algebra.TensorProduct.map (AlgHom.id K K) u

theorem extendMap_tmul (u : A →ₐ[R] B) (k : K) (a : A) :
    extendMap K u (k ⊗ₜ[R] a) = k ⊗ₜ[R] (u a) := rfl

/-- Evaluation on the base-changed section. -/
def extendEval : K ⊗[R] A →ₐ[K] K :=
  (Algebra.TensorProduct.rid R K K).toAlgHom.comp (extendMap K e)

theorem extendEval_tmul (k : K) (a : A) :
    extendEval e K (k ⊗ₜ[R] a) = e a • k := rfl

theorem equations_tensor (z : K ⊗[R] A) :
    Algebra.TensorProduct.prodRight R K K B R ((equations l r e t).lTensor K z) =
      (extendMap K l z - (1 ⊗ₜ[R] t) * extendMap K r z, extendMap K e z) := by
  induction z using TensorProduct.inductionOn with
  | tmul k a =>
    rw [LinearMap.lTensor_tmul, equations_apply, Algebra.TensorProduct.prodRight_tmul,
      extendMap_tmul, extendMap_tmul, extendMap_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, tmul_sub]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, map_add, mul_add, Prod.mk_add_mk, add_sub_add_comm]

theorem equations_tensor_zero (z : K ⊗[R] A) :
    (equations l r e t).lTensor K z = 0 ↔
      extendMap K l z = (1 ⊗ₜ[R] t) * extendMap K r z ∧ extendEval e K z = 0 := by
  rw [← (Algebra.TensorProduct.prodRight R K K B R).injective.eq_iff, equations_tensor, map_zero]
  change (_, _) = ((0 : K ⊗[R] B), (0 : K ⊗[R] R)) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero, ← (Algebra.TensorProduct.rid R K K).injective.eq_iff
    (a := extendMap K e z), map_zero]
  rfl

theorem equations_tensor_target (z : K ⊗[R] A) :
    (equations l r e t).lTensor K z = 1 ⊗ₜ[R] ((0, 1) : B × R) ↔
      extendMap K l z = (1 ⊗ₜ[R] t) * extendMap K r z ∧ extendEval e K z = 1 := by
  rw [← (Algebra.TensorProduct.prodRight R K K B R).injective.eq_iff, equations_tensor,
    Algebra.TensorProduct.prodRight_tmul, Prod.mk.injEq, tmul_zero, sub_eq_zero]
  refine and_congr_right fun _ => ?_
  rw [← (Algebra.TensorProduct.rid R K K).injective.eq_iff, Algebra.TensorProduct.rid_tmul, one_smul]
  rfl

end

end MerelFD.Seesaw

end

-- Seesaw.Frames
section

/-! Trivializing a transition function turns twisted agreement into ordinary
agreement. This also works when some overlaps are empty (zero rings). -/

namespace MerelFD.Seesaw

open TensorProduct

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (l r : A →ₐ[R] B) (e : A →ₐ[R] R)

/-- A trivialization in the chosen coordinates, normalized to have value one. -/
def HasFrame (t : B) : Prop := ∃ a : A, IsUnit a ∧ l a = t * r a ∧ e a = 1

/-- A regular function vanishing on the distinguished section vanishes everywhere. -/
def Detects : Prop := ∀ a : A, l a = r a → e a = 0 → a = 0

theorem frame_one : HasFrame l r e 1 := ⟨1, isUnit_one, by simp, map_one _⟩

theorem normalize_frame {t : B} {a : A} (ha : IsUnit a) (hx : l a = t * r a) :
    HasFrame l r e t := by
  obtain ⟨b, hb⟩ := (ha.map e).exists_right_inv
  have hb' : IsUnit b := IsUnit.of_mul_eq_one_right _ hb
  refine ⟨a * algebraMap R A b, ha.mul (hb'.map _), ?_, ?_⟩
  · rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, hx, mul_assoc]
  · rw [map_mul, AlgHom.commutes]
    exact hb

theorem multiply_equations {t t' : B} {x y : A}
    (hx : l x = t * r x) (hy : l y = t' * r y) :
    l (x * y) = t * t' * r (x * y) := by
  rw [map_mul, map_mul, hx, hy, mul_mul_mul_comm]

theorem inverse_frame {t t' : B} (hi : t * t' = 1) (h : HasFrame l r e t) :
    HasFrame l r e t' := by
  obtain ⟨a, ha, he, _⟩ := h
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  apply normalize_frame l r e (IsUnit.of_mul_eq_one_right _ hb)
  apply (ha.map l).mul_right_inj.mp
  rw [← map_mul, hb, map_one, he, mul_mul_mul_comm, hi, one_mul, ← map_mul, hb, map_one]

theorem twisted_detection (h : Detects l r e) {t : B} (hf : HasFrame l r e t)
    (x : A) (hx : l x = t * r x) (hz : e x = 0) : x = 0 := by
  obtain ⟨a, ha, he, _⟩ := hf
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hb' : IsUnit b := IsUnit.of_mul_eq_one_right _ hb
  suffices x * b = 0 from hb'.mul_left_inj.mp (this.trans (zero_mul b).symm)
  apply h
  · apply (ha.map l).mul_left_inj.mp
    rw [← map_mul, mul_assoc, (mul_comm b a).trans hb, mul_one, hx, he,
      mul_comm (r (x * b)), mul_assoc, ← map_mul, mul_left_comm, hb, mul_one]
  · rw [map_mul, hz, zero_mul]

end MerelFD.Seesaw

end

-- Seesaw.IndexedMaps
section

/-!
# Indexed restrictions and evaluation after base change

Each output component uses a single input component. These formulas
also describe the two restrictions to a family of overlaps and the
evaluation on one chosen chart.
-/

namespace MerelFD.Seesaw

open TensorProduct

variable {R : Type*} [CommRing R] {ι κ : Type*}
    (A : ι → Type*) (B : κ → Type*)
    [∀ i, CommRing (A i)] [∀ j, CommRing (B j)]
    [∀ i, Algebra R (A i)] [∀ j, Algebra R (B j)]
    (d : κ → ι) (u : ∀ j, A (d j) →ₐ[R] B j) (i₀ : ι) (v : A i₀ →ₐ[R] R)

/-- Select an input chart and apply its restriction at each target index. -/
def indexedMap : (∀ i, A i) →ₐ[R] (∀ j, B j) :=
  AlgHom.pi fun j => (u j).comp (Pi.evalAlgHom R A (d j))

@[simp]
theorem indexedMap_apply (a : ∀ i, A i) (j : κ) :
    indexedMap A B d u a j = u j (a (d j)) := rfl

/-- Evaluate using the component at the chosen index. -/
def indexedEval : (∀ i, A i) →ₐ[R] R :=
  v.comp (Pi.evalAlgHom R A i₀)

@[simp]
theorem indexedEval_apply (a : ∀ i, A i) :
    indexedEval A i₀ v a = v (a i₀) := rfl

variable (K : Type*) [CommRing K] [Algebra R K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- After extension of scalars, each restriction still uses its chosen chart. -/
theorem extend_indexedMap (z : K ⊗[R] (∀ i, A i)) (j : κ) :
    Algebra.TensorProduct.piRight R K K B (extendMap K (indexedMap A B d u) z) j =
      extendMap K (u j) (Algebra.TensorProduct.piRight R K K A z (d j)) := by
  induction z using TensorProduct.inductionOn with
  | tmul k a => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The normalization on one chart commutes with extension of scalars. -/
theorem extend_indexedEval (z : K ⊗[R] (∀ i, A i)) :
    extendEval (indexedEval A i₀ v) K z =
      extendEval v K (Algebra.TensorProduct.piRight R K K A z i₀) := by
  induction z using TensorProduct.inductionOn with
  | tmul k a => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end MerelFD.Seesaw

end

-- Seesaw.RingSeesaw
section

/-! # The algebraic form of the see-saw argument

All residue fields are used, including the generic point. The overlap
functions need not be finite modules over the base. -/

namespace MerelFD.Seesaw

open TensorProduct

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (l r : A →ₐ[R] B) (e : A →ₐ[R] R)

/-- Evaluation on the distinguished section detects ordinary compatible
functions on each fibre. -/
def FibreDetects : Prop :=
  ∀ (p : Ideal R) [p.IsPrime], Detects (extendMap p.ResidueField l)
    (extendMap p.ResidueField r) (extendEval e p.ResidueField)

/-- The transition admits a normalized trivialization on each fibre. -/
def FibreFrame (t : B) : Prop :=
  ∀ (p : Ideal R) [p.IsPrime], HasFrame (extendMap p.ResidueField l)
    (extendMap p.ResidueField r) (extendEval e p.ResidueField) (1 ⊗ₜ[R] t)

theorem equations_injective (hd : FibreDetects l r e) {t : B} (ht : FibreFrame l r e t)
    (p : Ideal R) [p.IsPrime] :
    Function.Injective ((equations l r e t).lTensor p.ResidueField) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨hx, he⟩ := (equations_tensor_zero l r e t p.ResidueField z).mp hz
  exact twisted_detection _ _ _ (hd p) (ht p) z hx he

variable [IsDomain R] [IsNoetherianRing R] [Module.Flat R A] [Module.Flat R B]

theorem normalized_solution (hd : FibreDetects l r e) {t : B} (ht : FibreFrame l r e t) :
    ∃! a : A, l a = t * r a ∧ e a = 1 := by
  have : Module.Flat R (B × R) := flat_pair
  obtain ⟨z, _, hz, he⟩ := ht ⊥
  have h := normalized_lift (equations l r e t) (equations_injective l r e hd ht) (0, 1)
    ⟨z, (equations_tensor_target l r e t _ z).mpr ⟨hz, he⟩⟩
  simp only [equations_target] at h
  exact h

/-- Descend the frame and its inverse separately. Their product equals one
by uniqueness for the untwisted equations. -/
theorem ring_seesaw (hd : FibreDetects l r e) {t : B} (hu : IsUnit t)
    (ht : FibreFrame l r e t) : HasFrame l r e t := by
  obtain ⟨s, hs⟩ := hu.exists_right_inv
  have hs' : FibreFrame l r e s := by
    intro p hp
    apply inverse_frame _ _ _ _ (ht p)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hs]
    rfl
  obtain ⟨a, ⟨ha, ea⟩, _⟩ := normalized_solution l r e hd ht
  obtain ⟨b, ⟨hb, eb⟩, _⟩ := normalized_solution l r e hd hs'
  refine ⟨a, IsUnit.of_mul_eq_one b ?_, ha, ea⟩
  have ho : FibreFrame l r e 1 := fun _ _ => frame_one _ _ _
  apply (normalized_solution l r e hd ho).unique
  · refine ⟨?_, by rw [map_mul, ea, eb, one_mul]⟩
    rw [multiply_equations l r ha hb, hs]
  · simp

end MerelFD.Seesaw

end

-- Seesaw.IndexedSeesaw
section

/-! The see-saw criterion stated componentwise for a finite list of charts.
Indexing overlaps separately allows refinements of the intersection cover. -/

namespace MerelFD.Seesaw

open TensorProduct

variable {R : Type*} [CommRing R] {ι κ : Type*} [Finite ι] [Finite κ]
    (A : ι → Type*) (B : κ → Type*)
    [∀ i, CommRing (A i)] [∀ j, CommRing (B j)]
    [∀ i, Algebra R (A i)] [∀ j, Algebra R (B j)]
    (d d' : κ → ι) (l : ∀ j, A (d j) →ₐ[R] B j) (r : ∀ j, A (d' j) →ₐ[R] B j)
    (i₀ : ι) (v : A i₀ →ₐ[R] R) (t : ∀ j, B j)

theorem indexed_detects
    (h : ∀ (p : Ideal R) [p.IsPrime] (a : ∀ i, p.ResidueField ⊗[R] A i),
      (∀ j, extendMap p.ResidueField (l j) (a (d j)) =
        extendMap p.ResidueField (r j) (a (d' j))) →
      extendEval v p.ResidueField (a i₀) = 0 → a = 0) :
    FibreDetects (indexedMap A B d l) (indexedMap A B d' r) (indexedEval A i₀ v) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  intro p hp z hz hv
  apply (Algebra.TensorProduct.piRight R p.ResidueField p.ResidueField A).injective
  rw [map_zero]
  apply h p
  · intro j
    rw [← extend_indexedMap A B d l, ← extend_indexedMap A B d' r, hz]
  · rw [← extend_indexedEval A i₀ v, hv]

theorem indexed_frame
    (h : ∀ (p : Ideal R) [p.IsPrime], ∃ a : ∀ i, p.ResidueField ⊗[R] A i,
      IsUnit a ∧ ∀ j, extendMap p.ResidueField (l j) (a (d j)) =
        (1 ⊗ₜ[R] t j) * extendMap p.ResidueField (r j) (a (d' j))) :
    FibreFrame (indexedMap A B d l) (indexedMap A B d' r) (indexedEval A i₀ v) t := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  intro p hp
  obtain ⟨a, ha, hl⟩ := h p
  let e := Algebra.TensorProduct.piRight R p.ResidueField p.ResidueField A
  apply normalize_frame _ _ _ (ha.map e.symm)
  apply (Algebra.TensorProduct.piRight R p.ResidueField p.ResidueField B).injective
  rw [map_mul]
  funext j
  rw [Pi.mul_apply, extend_indexedMap, extend_indexedMap, Algebra.TensorProduct.piRight_tmul]
  change extendMap _ _ (e (e.symm a) (d j)) = _ * extendMap _ _ (e (e.symm a) (d' j))
  rw [AlgEquiv.apply_symm_apply]
  exact hl j

theorem indexed_seesaw [IsDomain R] [IsNoetherianRing R]
    [∀ i, Module.Flat R (A i)] [∀ j, Module.Flat R (B j)]
    (hu : IsUnit t)
    (hd : ∀ (p : Ideal R) [p.IsPrime] (a : ∀ i, p.ResidueField ⊗[R] A i),
      (∀ j, extendMap p.ResidueField (l j) (a (d j)) =
        extendMap p.ResidueField (r j) (a (d' j))) →
      extendEval v p.ResidueField (a i₀) = 0 → a = 0)
    (ht : ∀ (p : Ideal R) [p.IsPrime], ∃ a : ∀ i, p.ResidueField ⊗[R] A i,
      IsUnit a ∧ ∀ j, extendMap p.ResidueField (l j) (a (d j)) =
        (1 ⊗ₜ[R] t j) * extendMap p.ResidueField (r j) (a (d' j))) :
    ∃ a : ∀ i, A i, IsUnit a ∧ (∀ j, l j (a (d j)) = t j * r j (a (d' j))) ∧ v (a i₀) = 1 := by
  have := flat_charts (R := R) A
  have := flat_charts (R := R) B
  obtain ⟨a, ha, h, hv⟩ := ring_seesaw _ _ _
    (indexed_detects A B d d' l r i₀ v hd) hu (indexed_frame A B d d' l r i₀ v t ht)
  exact ⟨a, ha, fun j => congrFun h j, hv⟩

end MerelFD.Seesaw

end
