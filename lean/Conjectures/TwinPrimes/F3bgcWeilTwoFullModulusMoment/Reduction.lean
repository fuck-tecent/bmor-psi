import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Mixed
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Auxiliary

namespace FullMoment.Forms.Koszul
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {b : J → K} {W : J → Index I} {z : I}

def ZData (b : J → K) (W : J → Index I) (z : I) : Prop :=
  ∀ F : Index I → K, (∑ j, b j * ((W j z : K) * F (W j))) = -F (coord z)

omit [Fintype I] in
lemma ZData.test (h : ZData b W z) (F : Index I → K) :
    (∑ j, b j * F (W j)) = -F (coord z) +
      ∑ j, if W j z = 0 then b j * F (W j) else 0 := by
  have hh := h (fun m => (m z : K)⁻¹ * F m)
  rw [show coord z z = 1 by simp [coord],Nat.cast_one,inv_one,one_mul] at hh
  rw [← hh,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : W j z = 0
  · simp [hj]
  rw [ite_eq_right hj,add_zero,← mul_assoc (W j z : K),mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hj),one_mul]

omit [Fintype I] in
lemma ZData.split (h : ZData b W z) :
    ∃ (c : Option J → K) (U : Option J → Index I),
      c none = -1 ∧ U none = coord z ∧ (∀ j, j ≠ none → U j z = 0) ∧
      ∀ F : Index I → K, (∑ j, b j * F (W j)) = ∑ j, c j * F (U j) := by
  let c : Option J → K := fun j => Option.elim j (-1) (fun l => if W l z = 0 then b l else 0)
  let U : Option J → Index I :=
    fun j => Option.elim j (coord z) (fun l => if W l z = 0 then W l else 0)
  refine ⟨c,U,rfl,rfl,?_,?_⟩
  · rintro (_|j) hj
    · contradiction
    · by_cases hh : W j z = 0 <;> simp [U,hh]
  · intro F
    rw [h.test F,Fintype.sum_option,show c none = -1 from rfl,neg_one_mul]
    congr 1
    exact sum_congr rfl fun j _ => by by_cases hh : W j z = 0 <;> simp [c,U,hh]

lemma test_mixed {A : Type} [Fintype A] {c : A → K} {U : A → Index I}
    (h : ∀ F : Index I → K, (∑ j, b j * F (W j)) = ∑ j, c j * F (U j))
    (T R : Finset I) (i : I) : rawMixed T R b W i = rawMixed T R c U i := by
  have hp : rawPlain T b W i = rawPlain T c U i := by
    ext f u
    rw [rawPlain_apply,rawPlain_apply]
    congr 1
    refine Eq.trans ?_ ((h (fun m => (m i : K) * dworkGamma 3 *
      (if m ≤ u then f (u-m) else 0))).trans ?_) <;>
      exact sum_congr rfl fun _ _ => by ring
  rw [rawMixed,rawMixed,hp]

variable (e : Option L ≃ I)

def zMap : OCV I →ₗ[K] OCV L where
  toFun x := ⟨dropZ e x.val,dropZ_oc e x.property⟩
  map_add' x y := by
    apply Subtype.ext
    funext u
    exact (dropZ_hasSum e (x+y).property u).unique
      (((dropZ_hasSum e x.property u).add (dropZ_hasSum e y.property u)).congr_fun
        (fun n => by simp [zWeighted,zSlice,mul_add,smul_eq_mul]))
  map_smul' c x := by
    apply Subtype.ext
    funext u
    exact (dropZ_hasSum e (c • x).property u).unique
      (((dropZ_hasSum e x.property u).mul_left c).congr_fun
        (fun n => by simp [zWeighted,zSlice,smul_eq_mul,mul_left_comm]))

lemma zMap_surj : Function.Surjective (zMap e) := by
  intro x
  obtain ⟨f,hf⟩ := asLine_surj e (Affine.incl0 x.val)
  have ho : Affine.OC total f := by
    rw [← line_oc e,hf]
    exact Affine.OC.incl0 x.property
  refine ⟨⟨f,ho⟩,Subtype.ext ?_⟩
  change dropZ e f = x.val
  rw [dropZ,hf,Affine.zProj_incl0]

def restZ (T R : Finset I) (b : J → K) (W : J → Index I) (i : I) :
    Module.End K (OCV L) :=
  Option.elim (e.symm i) 0
    (direction (trimMask e T) (trimMask e R) b (fun j => trimIndex e (W j)))

theorem zStep {T A : Finset I} (R : Finset I) (ht : e none ∈ T) (ha : e none ∈ A)
    (h : ZData b W (e none)) :
    Step A (e none) (direction T R b W) (restZ e T R b W) (zMap e) := by
  obtain ⟨c,U,hc,hU,hs,he⟩ := h.split
  have ht' (i : L) : rawMixed (trimMask e T) (trimMask e R) b
      (fun j => trimIndex e (W j)) i =
      rawMixed (trimMask e T) (trimMask e R) c (fun j => trimIndex e (U j)) i :=
    test_mixed (fun F => he (F ∘ trimIndex e)) _ _ _
  refine ⟨ha,?_,zMap_surj e,?_,?_⟩
  · intro x y hxy
    apply Subtype.ext
    have hh : rawMixed T R b W (e none) x.val = rawMixed T R b W (e none) y.val :=
      congrArg Subtype.val hxy
    rw [test_mixed he] at hh
    exact mixed_z_injective e ht none hU hc hs x.property y.property hh
  · intro x
    rw [Subtype.ext_iff]
    change dropZ e x.val = 0 ↔ _
    rw [dropZ,← mixed_z_exact e ht none hU hc hs R x.property,← test_mixed he]
    constructor
    · rintro ⟨f,hf,hfx⟩
      exact ⟨⟨f,hf⟩,Subtype.ext hfx⟩
    · rintro ⟨y,hy⟩
      exact ⟨y.val,y.property,congrArg Subtype.val hy⟩
  · intro i hi x
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | none => exact (notMem_erase _ _ hi).elim
    | some j =>
      apply Subtype.ext
      rw [restZ,Equiv.symm_apply_apply,Option.elim_some]
      change dropZ e (rawMixed T R b W (e (some j)) x.val) =
        rawMixed (trimMask e T) (trimMask e R) b (fun l => trimIndex e (W l)) j (dropZ e x.val)
      rw [test_mixed he,ht' j]
      refine dropZ_mixed e T R c U j ?_ x.property
      intro l hl
      apply hs
      rintro rfl
      exact hl (by simp [hU,coord])

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable (e : Grouping I (Option L))

abbrev chainCoord := e (some (some (some none)))

def packH : Affine.Src (Index L × ℕ) ≃ Affine.Src (Index (Option L)) :=
  Equiv.prodCongr (Equiv.prodCongr (lineIndex (Equiv.refl _)) (Equiv.refl _)) (Equiv.refl _)

abbrev asSrcH (f : PowerSeriesCoeffs I) : Affine.Src (Index L × ℕ) → K :=
  fun z => asSrc e f (packH z)

omit [Fintype I] [Fintype L] in
lemma asSrcH_injective : Function.Injective (asSrcH e) := by
  intro f g h
  refine asSrc_injective e (funext fun z => ?_)
  obtain ⟨z,rfl⟩ := packH.surjective z
  exact congrFun h z

omit [Fintype I] [Fintype L] in
lemma asSrcH_surj : Function.Surjective (asSrcH e) := by
  intro g
  obtain ⟨f,hf⟩ := asSrc_surj e (fun z => g (packH.symm z))
  exact ⟨f,funext fun z => by rw [asSrcH,hf]; exact congrArg g (packH.symm_apply_apply z)⟩

lemma total_packH (z : Affine.Src (Index L × ℕ)) (c : ℕ) :
    Affine.srcDeg total c (packH z) = Affine.srcDeg (Affine.lineDeg total) c z := by
  change ((total (lineIndex (Equiv.refl _) z.1.1) + z.1.2) + (z.2.1 + c * z.2.2)) = _
  rw [total_line]
  rfl

lemma srcH_oc {c : ℕ} (hc : 0 < c) (f : PowerSeriesCoeffs I) :
    Affine.OC (Affine.srcDeg (Affine.lineDeg total) c) (asSrcH e f) ↔ Affine.OC total f := by
  rw [← src_oc e hc]
  constructor
  · intro hf
    have ht : Affine.OC (Affine.srcDeg total c) (fun i => asSrcH e f (packH.symm i)) :=
      hf.dilate _ (M := 1) (by decide)
        (fun i => by rw [← total_packH,Equiv.apply_symm_apply,one_mul])
    simpa only [asSrcH,Equiv.apply_symm_apply] using ht
  · intro hf
    exact hf.dilate packH (M := 1) (by decide) (fun z => by rw [total_packH,one_mul])

omit [Fintype I] [Fintype L] in
lemma hw_le (q : ℕ) (z : Affine.Src (Index L × ℕ)) :
    coord (chainCoord e) + q • coord (minor e) ≤ srcIndex e (packH z) ↔
      1 ≤ z.1.1.2 ∧ q ≤ z.2.2 := by
  constructor
  · intro h
    simpa [chainCoord,minor,srcIndex,srcCoord,coord,packH,lineIndex] using
      And.intro (h (chainCoord e)) (h (minor e))
  · rintro ⟨hh,hw⟩ i
    obtain ⟨j,rfl⟩ := e.surjective i
    match j with
    | none | some none | some (some none) | some (some (some none)) | some (some (some (some _))) =>
      simp [chainCoord,minor,srcIndex,srcCoord,coord,packH,lineIndex,hh,hw]

omit [Fintype I] [Fintype L] in
lemma hw_sub (q : ℕ) (z : Affine.Src (Index L × ℕ)) :
    srcIndex e (packH z) - (coord (chainCoord e) + q • coord (minor e)) =
      srcIndex e (packH (((z.1.1.1,z.1.1.2-1),z.1.2),z.2.1,z.2.2-q)) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  match j with
  | none | some none | some (some none) | some (some (some none)) | some (some (some (some _))) =>
    simp [chainCoord,minor,srcIndex,srcCoord,coord,packH,lineIndex]

omit [Fintype L] in
theorem asSrcH_wPerturb (M : ℕ) (a : K) (f : PowerSeriesCoeffs I) :
    asSrcH e (wPerturb e (chainCoord e) M a f) =
      (dworkGamma 3 * a * (M:K)) • Affine.shiftHW (M-1) (asSrcH e f) := by
  funext z
  simp only [asSrcH,asSrc,wPerturb,LinearMap.smul_apply,Pi.smul_apply,
    rawMov,LinearMap.coe_mk,AddHom.coe_mk,hw_le,hw_sub,Affine.shiftHW]
  by_cases h : z.1.1.2 = 0 ∨ z.2.2 < M-1
  · rw [ite_eq_left h,ite_eq_right (by omega)]
  · rw [ite_eq_right h,ite_eq_left (by omega)]

omit [Fintype L] in
theorem mixed_w_chainH (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (M : ℕ) (a : K) (hm : 0 < M) (ht : minor e ∉ T) (hr : minor e ∉ R)
    (hp : WDataChain e b W D (chainCoord e) M a) (f : PowerSeriesCoeffs I) :
    asSrcH e (rawMixed T R b W (minor e) f) =
      Affine.sourceW (dworkGamma 3) D (asSrcH e f) +
        (dworkGamma 3 * a * (M:K)) • Affine.shiftHW (M-1) (asSrcH e f) := by
  rw [← asSrcH_wPerturb]
  funext z
  rw [asSrcH,mixed_w_chain e T R b W D _ M a hm ht hr hp]
  rfl

omit [Fintype L] in
theorem mixed_v_chainH (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (ht : major e ∉ T) (hr : major e ∉ R) (hp : VData e b W D) (f : PowerSeriesCoeffs I) :
    asSrcH e (rawMixed T R b W (major e) f) =
      Affine.sourceV (dworkGamma 3) D (asSrcH e f) := by
  funext z
  rw [asSrcH,mixed_v e T R b W D ht hr hp]
  rfl

omit [Fintype L] in
theorem mixed_chainW (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (M : ℕ) (hm : 0 < M) (ht : minor e ∉ T) (hr : minor e ∉ R)
    (hp : WDataChain e b W D (chainCoord e) M 1) (f : PowerSeriesCoeffs I) :
    asSrcH e (rawMixed T R b W (minor e) f) =
      Affine.chainW (dworkGamma 3) D M (asSrcH e f) := by
  rw [mixed_w_chainH e T R b W D M 1 hm ht hr hp,mul_one]
  rfl

end
end FullMoment.Forms

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {e : Order I} {d : ℕ}
    {p : V →ₗ[K] W}

def cyc (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :
    Submodule K (Sheet I V) where
  carrier := {x | Closed e A D d x}; add_mem' {x y} hx hy s hs hd := by
    rw [map_add,Pi.add_apply,hx s hs hd,hy s hs hd,zero_add]
  zero_mem' := fun s _ _ => by rw [map_zero,Pi.zero_apply]
  smul_mem' a x hx s hs hd := by rw [map_smul,Pi.smul_apply,hx s hs hd,smul_zero]

def bnd (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :
    Submodule K (Sheet I V) where
  carrier := {x | Boundary e A D d x}; add_mem' {x y} hx hy := by
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,fun s hs hd => by rw [map_add,Pi.add_apply,hu s hs hd,hv s hs hd,Pi.add_apply]⟩
  zero_mem' := ⟨0,fun s _ _ => by rw [map_zero]⟩
  smul_mem' a x hx := by
    obtain ⟨u,hu⟩ := hx
    exact ⟨a • u,fun s hs hd => by rw [map_smul,Pi.smul_apply,hu s hs hd,Pi.smul_apply]⟩

abbrev H (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :=
  cyc e A D d ⧸ (bnd e A D d).comap (cyc e A D d).subtype

def mkH (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :
    cyc e A D d →ₗ[K] H e A D d :=
  ((bnd e A D d).comap (cyc e A D d).subtype).mkQ

lemma mkH_surj : Function.Surjective (mkH e A D d) :=
  Submodule.mkQ_surjective _

lemma mkH_zero (x : cyc e A D d) : mkH e A D d x = 0 ↔ Boundary e A D d x.val := by
  rw [mkH,← LinearMap.mem_ker,Submodule.ker_mkQ]
  rfl

lemma Step.boundary (h : Step A i D E p) {x : Sheet I V}
    (hx : Boundary e A D (d+1) x) : Boundary e (A.erase i) E d (project e i p x) := by
  obtain ⟨y,hy⟩ := hx
  refine ⟨-project e i p y,fun s hs hd => ?_⟩
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  rw [map_neg,Pi.neg_apply,← h.project_delta e _ hs,project_apply,project_apply,
    hy _ (insert_subset h.mem (hs.trans (erase_subset ..))) (by rw [card_insert_of_notMem hi,hd])]

def Step.projectCycle (h : Step A i D E p) (e : Order I) (d : ℕ) :
    cyc e A D (d+1) →ₗ[K] cyc e (A.erase i) E d :=
  ((project e i p).domRestrict _).codRestrict _ (fun x => h.closed x.property)

def Step.mapH (h : Step A i D E p) (e : Order I) (d : ℕ) :
    H e A D (d+1) →ₗ[K] H e (A.erase i) E d :=
  Submodule.liftQ _ ((mkH e (A.erase i) E d).comp (h.projectCycle e d))
    (fun _ hx => LinearMap.mem_ker.mpr ((mkH_zero _).mpr (h.boundary hx)))

lemma Step.mapH_mkH (h : Step A i D E p) (x : cyc e A D (d+1)) :
    h.mapH e d (mkH e A D (d+1) x) = mkH e (A.erase i) E d (h.projectCycle e d x) := rfl

theorem Step.mapH_inj (h : Step A i D E p) (hf : Flat e A D) (d : ℕ) :
    Function.Injective (h.mapH e d) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨y,rfl⟩ := mkH_surj x
  rw [h.mapH_mkH,mkH_zero] at hx
  exact (mkH_zero _).mpr (h.reflect hf y.property hx)

theorem Step.dim (h : Step A i D E p) (hf : Flat e A D)
    [FiniteDimensional K (H e (A.erase i) E d)] :
    FiniteDimensional K (H e A D (d+1)) ∧
      Module.finrank K (H e A D (d+1)) ≤ Module.finrank K (H e (A.erase i) E d) :=
  ⟨FiniteDimensional.of_injective _ (h.mapH_inj hf d),
    LinearMap.finrank_le_finrank_of_injective (h.mapH_inj hf d)⟩

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ} {T R : Finset I}
    {b : J → K} {W : J → Index I} {e : Order I}

theorem cut_boundary_iff {x : Sheet I (OCV I)} :
    cut d x ∈ daggerBoundaries T R b W e d ↔ Boundary e univ (direction T R b W) d x := by
  refine ⟨?_,cut_boundary⟩
  intro hx
  cases d with
  | zero =>
    rw [daggerBoundaries_zero,Submodule.mem_bot] at hx
    refine ⟨0,fun s _ hs => ?_⟩
    rw [map_zero,Pi.zero_apply]
    exact Subtype.ext (congrFun hx.symm ⟨s,hs⟩)
  | succ d =>
    obtain ⟨y,hy,hd⟩ := (daggerBoundaries_succ_iff _).mp hx
    have hh := cut_delta T R b W e d (fill hy)
    rw [cut_fill,hd] at hh
    exact ⟨fill hy,fun s _ hs => Subtype.ext (congrFun hh.symm ⟨s,hs⟩)⟩

theorem cut_cycle {x : Sheet I (OCV I)}
    (hx : Closed e univ (direction T R b W) d x) :
    cut d x ∈ daggerCycles T R b W e d := by
  refine (daggerCycles_iff _).mpr ⟨cut_oc d x,?_⟩
  rw [cut_delta]
  exact funext fun s => congrArg Subtype.val (hx s.val (subset_univ _) s.property)

def cutCycle (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    cyc e univ (direction T R b W) d →ₗ[K] daggerCycles T R b W e d :=
  ((cut d).domRestrict _).codRestrict _ (fun x => cut_cycle x.property)

lemma cutCycle_surj : Function.Surjective (cutCycle T R b W e d) := by
  intro x
  obtain ⟨ho,hc⟩ := (daggerCycles_iff _).mp x.property
  exact ⟨⟨fill ho,fill_closed ho hc⟩,Subtype.ext (cut_fill ho)⟩

def cutH (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    H e univ (direction T R b W) d →ₗ[K] daggerH T R b W e d :=
  Submodule.liftQ _ ((daggerClass T R b W e d).comp (cutCycle T R b W e d))
    (fun _ hx => LinearMap.mem_ker.mpr ((daggerClass_zero _).mpr (cut_boundary hx)))

lemma cutH_mkH (x : cyc e univ (direction T R b W) d) :
    cutH T R b W e d (mkH e univ (direction T R b W) d x) =
      daggerClass T R b W e d (cutCycle T R b W e d x) := rfl

lemma cutH_bijective : Function.Bijective (cutH T R b W e d) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨y,rfl⟩ := mkH_surj x
    rw [cutH_mkH,daggerClass_zero] at hx
    exact (mkH_zero _).mpr (cut_boundary_iff.mp hx)
  · intro x
    obtain ⟨y,rfl⟩ := (show Function.Surjective (daggerClass T R b W e d) from
      Submodule.mkQ_surjective _) x
    obtain ⟨z,rfl⟩ := cutCycle_surj y
    exact ⟨_,cutH_mkH z⟩

def daggerEquiv (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    daggerH T R b W e d ≃ₗ[K] H e univ (direction T R b W) d :=
  (LinearEquiv.ofBijective (cutH T R b W e d) (cutH_bijective (T := T) (R := R) (b := b) (W := W) (e := e) (d := d))).symm

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W U : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {A B C : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {F : I → Module.End K U}
    {p : V →ₗ[K] W} {e : Order I} {m n d : ℕ}

structure Reduces (A : Finset I) (D : I → Module.End K V) (B : Finset I)
    (E : I → Module.End K W) (m : ℕ) : Prop where
  flat : ∀ {e : Order I}, Flat e A D → Flat e B E
  clear : ∀ {e : Order I} {d : ℕ}, Flat e A D → Clear e B E d → Clear e A D (d+m)
  inj : ∀ {e : Order I}, Flat e A D → ∀ d : ℕ,
    ∃ f : H e A D (d+m) →ₗ[K] H e B E d, Function.Injective f

lemma Step.reduces (h : Step A i D E p) : Reduces A D (A.erase i) E 1 where
  flat := h.flat
  clear := fun hf hc => h.clear hf hc
  inj := fun {_} hf d => ⟨h.mapH _ d,h.mapH_inj hf d⟩

lemma Reduces.refl (A : Finset I) (D : I → Module.End K V) : Reduces A D A D 0 where
  flat := id
  clear := fun _ => id
  inj := fun _ _ => ⟨LinearMap.id,Function.injective_id⟩

lemma Reduces.trans (h : Reduces A D B E m) (k : Reduces B E C F n) :
    Reduces A D C F (m+n) where
  flat := fun hf => k.flat (h.flat hf)
  clear := by
    intro e d hf hc
    rw [add_comm m n,← add_assoc]
    exact h.clear hf (k.clear (h.flat hf) hc)
  inj := by
    intro e hf d
    rw [add_comm m n,← add_assoc]
    obtain ⟨g,hg⟩ := h.inj hf (d+n)
    obtain ⟨f,hf'⟩ := k.inj (h.flat hf) d
    exact ⟨f.comp g,hf'.comp hg⟩

theorem Reduces.dim (h : Reduces A D B E m) (hf : Flat e A D)
    [FiniteDimensional K (H e B E d)] :
    FiniteDimensional K (H e A D (d+m)) ∧
      Module.finrank K (H e A D (d+m)) ≤ Module.finrank K (H e B E d) := by
  obtain ⟨f,hf'⟩ := h.inj hf d
  exact ⟨FiniteDimensional.of_injective _ hf',LinearMap.finrank_le_finrank_of_injective hf'⟩

variable {J : Type} [Fintype J] {T R : Finset I} {b : J → K} {W₀ : J → Index I}

theorem Reduces.below (h : Reduces univ (direction T R b W₀) B E m)
    (hc : Clear e B E d) : ClearBelow T R b W₀ e (d+m) :=
  (h.clear (direction_flat T R b W₀ e) hc).below

theorem Reduces.dagger_inj (h : Reduces univ (direction T R b W₀) B E m)
    (e : Order I) (d : ℕ) :
    ∃ f : daggerH T R b W₀ e (d+m) →ₗ[K] H e B E d, Function.Injective f := by
  obtain ⟨g,hg⟩ := h.inj (direction_flat T R b W₀ e) d
  let u := daggerEquiv T R b W₀ e (d+m)
  exact ⟨g.comp u.toLinearMap,hg.comp u.injective⟩

theorem Reduces.dagger_dim (h : Reduces univ (direction T R b W₀) B E m)
    [FiniteDimensional K (H e B E d)] :
    FiniteDimensional K (daggerH T R b W₀ e (d+m)) ∧
      Module.finrank K (daggerH T R b W₀ e (d+m)) ≤ Module.finrank K (H e B E d) := by
  obtain ⟨f,hf⟩ := h.dagger_inj e d
  exact ⟨FiniteDimensional.of_injective _ hf,LinearMap.finrank_le_finrank_of_injective hf⟩

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A B : Finset I}
    {D : I → Module.End K V} {E : I → Module.End K W}
    {e : Order I} {m : ℕ}

lemma closed_zero {x : Sheet I V} :
    Closed e A D 0 x ↔ ∀ i ∈ A, D i (x ∅) = 0 := by
  constructor
  · intro h i hi
    have hh := h {i} (singleton_subset_iff.mpr hi) (card_singleton i)
    simpa [delta_apply,sign] using hh
  · intro h s hs hd
    obtain ⟨i,rfl⟩ := card_eq_one.mp hd
    simp [delta_apply,h i (singleton_subset_iff.mp hs)]

lemma boundary_zero {x : Sheet I V} : Boundary e A D 0 x ↔ x ∅ = 0 := by
  constructor
  · rintro ⟨y,hy⟩
    simpa [delta_apply] using (hy ∅ (empty_subset _) rfl).symm
  · intro hx
    exact ⟨0,fun s _ hs => by rw [map_zero,Pi.zero_apply,card_eq_zero.mp hs,hx]⟩

def horiz (A : Finset I) (D : I → Module.End K V) : Submodule K V where
  carrier := {x | ∀ i ∈ A, D i x = 0}; add_mem' {_ _} hx hy i hi := by
    rw [map_add,hx i hi,hy i hi,add_zero]
  zero_mem' := fun i _ => map_zero _
  smul_mem' a _ hx i hi := by rw [map_smul,hx i hi,smul_zero]

def evalZero (e : Order I) (A : Finset I) (D : I → Module.End K V) :
    cyc e A D 0 →ₗ[K] horiz A D where
  toFun x := ⟨x.val ∅,closed_zero.mp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evalH (e : Order I) (A : Finset I) (D : I → Module.End K V) :
    H e A D 0 →ₗ[K] horiz A D :=
  Submodule.liftQ _ (evalZero e A D)
    (fun _ hx => LinearMap.mem_ker.mpr (Subtype.ext (boundary_zero.mp hx)))

lemma evalH_bijective : Function.Bijective (evalH e A D) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨y,rfl⟩ := mkH_surj x
    exact (mkH_zero _).mpr (boundary_zero.mpr (congrArg Subtype.val hx))
  · intro x
    exact ⟨mkH e A D 0 ⟨fun _ => x.val,closed_zero.mpr x.property⟩,rfl⟩

def horizEquiv (e : Order I) (A : Finset I) (D : I → Module.End K V) :
    H e A D 0 ≃ₗ[K] horiz A D :=
  LinearEquiv.ofBijective (evalH e A D) evalH_bijective

lemma clear_zero (e : Order I) (A : Finset I) (D : I → Module.End K V) :
    Clear e A D 0 := fun _ h => (Nat.not_lt_zero _ h).elim

lemma clear_one (e : Order I) (h : ∀ x, (∀ i ∈ A, D i x = 0) → x = 0) :
    Clear e A D 1 := by
  intro d hd
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd)
  exact fun _ hx => boundary_zero.mpr (h _ (closed_zero.mp hx))

variable {J : Type} [Fintype J] {T R : Finset I} {b : J → K} {W₀ : J → Index I}

lemma Reduces.below_full (h : Reduces univ (direction T R b W₀) B E m) (e : Order I) :
    ClearBelow T R b W₀ e m := by
  simpa only [zero_add] using h.below (clear_zero e B E)

lemma Reduces.below_succ (h : Reduces univ (direction T R b W₀) B E m) (e : Order I)
    (hdeg : ∀ x, (∀ i ∈ B, E i x = 0) → x = 0) :
    ClearBelow T R b W₀ e (m+1) := by
  rw [add_comm]
  exact h.below (clear_one e hdeg)

theorem Reduces.horiz_inj (h : Reduces univ (direction T R b W₀) B E m) (e : Order I) :
    ∃ f : daggerH T R b W₀ e m →ₗ[K] horiz B E, Function.Injective f := by
  have hh := h.dagger_inj e 0
  rw [zero_add] at hh
  obtain ⟨g,hg⟩ := hh
  exact ⟨(evalH e B E).comp g,evalH_bijective.1.comp hg⟩

theorem Reduces.horiz_dim (h : Reduces univ (direction T R b W₀) B E m) (e : Order I)
    [FiniteDimensional K (horiz B E)] :
    FiniteDimensional K (daggerH T R b W₀ e m) ∧
      Module.finrank K (daggerH T R b W₀ e m) ≤ Module.finrank K (horiz B E) := by
  obtain ⟨f,hf⟩ := h.horiz_inj e
  exact ⟨FiniteDimensional.of_injective _ hf,LinearMap.finrank_le_finrank_of_injective hf⟩

end
end FullMoment.Forms.Koszul

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {f : Src I → K} {D : Polynomial K} {π : K}

def byW (f : Src I → K) : Src I → K :=
  fun z => if z.2.2 = 0 then 0 else f (z.1,z.2.1,z.2.2-1)

lemma OC.byW (hf : OC (srcDeg d 1) f) : OC (srcDeg d 1) (byW f) :=
  (hf.select (e := srcDeg d 1) (fun z => (z.1,z.2.1,z.2.2-1)) 1
    (by intro z; simp only [srcDeg,pairWt,xdeg,one_mul]; omega)).zero_if (fun z => z.2.2 = 0)

lemma toU_byW (D : Polynomial K) (f : Src I → K) :
    toU D (byW f) = byW (toU D f) := by
  funext z
  by_cases h : z.2.2 = 0 <;> simp [toU,byW,bundle,ungroupT,actT,tRow,act,h]

lemma ray_byW_pos (f : Src I → K) (i : I) (b : ℕ) {ℓ : ℤ} (h : 0 ≤ ℓ) :
    ray (byW f) i b ℓ = bump (ray f i b (ℓ+1)) := by
  funext n
  have h₁ : (ℓ+1).toNat = ℓ.toNat+1 := by omega
  have h₂ : (-(ℓ+1)).toNat = 0 := by omega
  have h₃ : (-ℓ).toNat = 0 := by omega
  simp only [ray,collect,coord,along,toAxis,byW,bump,h₁,h₂,h₃,zero_add]
  cases n with
  | zero => simp
  | succ n => rw [show ℓ.toNat+n.succ = ℓ.toNat+1+n by omega]; simp

lemma ray_byW_neg (f : Src I → K) (i : I) (b : ℕ) {ℓ : ℤ} (h : ℓ < 0) :
    ray (byW f) i b ℓ = ray f i b (ℓ+1) := by
  funext n
  have h₁ : (ℓ+1).toNat = 0 := by omega
  have h₂ : ℓ.toNat = 0 := by omega
  unfold ray collect coord along toAxis byW
  dsimp only
  rw [h₁,h₂,ite_eq_right (by omega : ¬ ((-ℓ).toNat+n=0)),
    show (-ℓ).toNat+n-1 = (-(ℓ+1)).toNat+n by omega]

lemma vProj_at {I : Type} (π : K) (u v : Row I) (i j : I)
    (h : ∀ a b, u (i,a,b) = v (j,a,b)) (n : ℕ) :
    vProj π u (i,n) = vProj π v (j,n) := by
  simp only [vProj,tailD,Scale,lastIdx,along,h]

lemma vProj_byW (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (srcDeg d 1) f)
    (i : I × Fin D.natDegree) (ℓ : ℤ) (n : ℕ) :
    vProj π (forward D 0 (byW f)) ((i,ℓ),n) =
      if 0 ≤ ℓ then plus (fun j => vProj π (forward D 0 f) ((i,ℓ+1),j)) n
      else vProj π (forward D 0 f) ((i,ℓ+1),n) := by
  by_cases h : 0 ≤ ℓ
  · rw [ite_eq_left h]
    have hu := hf.forward hd 0
    have eq (a b : ℕ) : forward D 0 (byW f) ((i,ℓ),a,b) =
        (forward D 0 f + mulS (forward D 0 f)) ((i,ℓ+1),a,b) := by
      simp only [forward,toU_byW,toPair_apply,add_zero,ray_byW_pos _ _ _ h,
        trans1_bump ((hf.toU hd).ray i b (ℓ+1)),bump,Pi.add_apply,mulS]
    rw [vProj_at π _ _ _ _ eq n,vProj_add hπ hu hu.mulS,Pi.add_apply,
      vProj_mulS hπ hu]
    rfl
  rw [ite_eq_right h]
  apply vProj_at
  intro a b
  simp only [forward,toU_byW,toPair_apply,add_zero,ray_byW_neg _ _ _ (lt_of_not_ge h)]

lemma normal_byW (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (srcDeg d 1) f)
    (i : I × Fin D.natDegree) (ℓ : ℤ) :
    (fun n => normal π D 0 (byW f) ((i,ℓ),n)) =
      U (fun n => normal π D 0 f ((i,ℓ+1),n)) := by
  rw [normal_apply,normal_apply]
  simp_rw [vProj_byW hd hπ hf]
  by_cases h : 0 ≤ ℓ
  · have h₁ : factor 0 (i,ℓ) = 0 := by simp only [factor]; omega
    have h₂ : factor 0 (i,ℓ+1) = 0 := by simp only [factor]; omega
    simp only [ite_eq_left h,h₁,h₂,pow_zero,one_apply_eq_self]
    rfl
  have h₁ : factor 0 (i,ℓ) = factor 0 (i,ℓ+1)+1 := by simp only [factor]; omega
  simp only [ite_eq_right h,h₁,pow_succ',mul_apply_eq_comp]

lemma normal_one (π : K) (D : Polynomial K) (f : Src I → K)
    (i : I × Fin D.natDegree) (ℓ : ℤ) :
    (fun n => normal π D 1 f ((i,ℓ),n)) = (fun n => normal π D 0 f ((i,ℓ+1),n)) := by
  rw [normal_apply,normal_apply]
  have hh : factor 1 (i,ℓ) = factor 0 (i,ℓ+1) := by simp [factor]
  rw [hh]
  refine congrArg (fun v : Seq => (U^(factor 0 (i,ℓ+1))) v) ?_
  funext n
  apply vProj_at
  intro a b
  simp only [forward,toPair_apply,add_zero]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {f : Src (I × ℕ) → K} {D : Polynomial K} {π : K}

lemma shiftHW_succ (q : ℕ) (f : Src (I × ℕ) → K) :
    shiftHW (q+1) f = byW (shiftHW q f) := by
  funext z
  by_cases h : z.2.2 = 0
  · simp [shiftHW,byW,h]
  simp only [shiftHW,byW,ite_eq_right h,show (z.2.2-1 < q) = (z.2.2 < q+1) by
    apply propext; omega,show z.2.2-1-q = z.2.2-(q+1) by omega]

lemma OC.shiftHW (hf : OC (srcDeg (lineDeg d) 1) f) (q : ℕ) :
    OC (srcDeg (lineDeg d) 1) (shiftHW q f) :=
  (hf.select (e := srcDeg (lineDeg d) 1)
    (fun z => (((z.1.1.1,z.1.1.2-1),z.1.2),z.2.1,z.2.2-q)) (q+1)
    (by intro z; simp only [srcDeg,pairWt,lineDeg,xdeg,one_mul]; omega)).zero_if
      (fun z => z.1.1.2 = 0 ∨ z.2.2 < q)

lemma OC.chainW (hd : Mono D) (π : K) (hf : OC (srcDeg (lineDeg d) 1) f) (M : ℕ) :
    OC (srcDeg (lineDeg d) 1) (chainW π D M f) :=
  (hf.sourceW hd π).add ((hf.shiftHW _).const _)

lemma normal_h (π : K) (D : Polynomial K) (f : Src (I × ℕ) → K)
    (i : I) (b : ℕ) (r : Fin D.natDegree) (ℓ : ℤ) :
    (fun n => normal π D 0 (shiftHW 0 f) ((((i,b),r),ℓ),n)) =
      if b = 0 then 0 else (fun n => normal π D 0 f ((((i,b-1),r),ℓ),n)) := by
  rw [normal_apply,normal_apply]
  by_cases hb : b = 0
  · rw [ite_eq_left hb]
    have hz (n : ℕ) :
        vProj π (forward D 0 (shiftHW 0 f)) ((((i,b),r),ℓ),n) = 0 := by
      simp [vProj,forward,toPair_apply,tailD,along,Scale,trans1,act,ray,collect,coord,toAxis,
        toU,bundle,actT,ungroupT,tRow,shiftHW,hb]
    simp_rw [hz]
    exact map_zero _
  rw [ite_eq_right hb]
  have hh : factor 0 (((i,b),r),ℓ) = factor 0 (((i,b-1),r),ℓ) := rfl
  rw [hh]
  refine congrArg (fun v : Seq => (U^(factor 0 (((i,b-1),r),ℓ))) v) ?_
  funext n
  apply vProj_at
  intro a m
  simp [forward,toPair_apply,trans1,act,ray,collect,coord,toAxis,along,toU,bundle,actT,
    ungroupT,tRow,shiftHW,hb]

lemma normal_shiftHW (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (lineDeg d) 1) f) (q : ℕ)
    (i : I) (b : ℕ) (r : Fin D.natDegree) (ℓ : ℤ) :
    (fun n => normal π D 0 (shiftHW q f) ((((i,b),r),ℓ),n)) =
      if b = 0 then 0 else
        (U^q) (fun n => normal π D 0 f ((((i,b-1),r),ℓ+q),n)) := by
  induction q generalizing ℓ with
  | zero => simpa using normal_h π D f i b r ℓ
  | succ q ih =>
    rw [shiftHW_succ,normal_byW hd hπ (hf.shiftHW q),ih]
    by_cases hb : b = 0
    · simp [hb]
    rw [ite_eq_right hb,ite_eq_right hb,pow_succ',mul_apply_eq_comp,
      show ℓ+1+(q:ℤ) = ℓ+(q.succ:ℤ) by omega]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

abbrev VTag (I : Type) (D : Polynomial K) := Tag (I × Fin D.natDegree)
abbrev tagDeg {I : Type} (d : I → ℕ) (D : Polynomial K) :=
  gaugeDeg (frontDeg d D.natDegree)

variable {I : Type} {d : I → ℕ} {f g : Src (I × ℕ) → K} {D : Polynomial K} {π : K}

def byTag (D : Polynomial K) (p : VTag I D) : UVCore (I × ℕ) D :=
  (((p.1.1.1,p.1.2),p.1.1.2),p.2)

def unTag (D : Polynomial K) (p : UVCore (I × ℕ) D) : VTag I D :=
  (((p.1.1.1,p.1.2),p.1.1.2),p.2)

lemma tagDeg_eq (d : I → ℕ) (D : Polynomial K) (p : VTag I D) :
    tagDeg d D p = uvDeg (lineDeg d) D (byTag D p) := by
  simp only [tagDeg,gaugeDeg,frontDeg,lineDeg,laurentDeg,uvDeg,byTag]
  omega

def vTag (π : K) (D : Polynomial K) (k : ℤ) (f : Src (I × ℕ) → K) : Line (VTag I D) :=
  fun z => normal π D k f (byTag D z.1,z.2)

lemma OC.vTag (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    OC (lineDeg (tagDeg d D)) (vTag π D k f) :=
  (hf.normal hd hπ k).select (e := lineDeg (tagDeg d D))
    (fun z => (byTag D z.1,z.2)) 0 (by intro z; simp only [lineDeg,tagDeg_eq,add_zero]; exact le_rfl)

theorem vTag_surj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    {q : Line (VTag I D)} (hq : OC (lineDeg (tagDeg d D)) q) :
    ∃ f, OC (srcDeg (lineDeg d) 1) f ∧ vTag π D k f = q := by
  have hh := hq.select (e := lineDeg (uvDeg (lineDeg d) D))
    (fun z => (unTag D z.1,z.2)) 0 (by
      intro z
      simp only [lineDeg,tagDeg_eq,add_zero]
      exact le_rfl)
  obtain ⟨u,hu,he⟩ := normal_surj hd hπ k hh
  exact ⟨u,hu,funext fun z => congrFun he (byTag D z.1,z.2)⟩

theorem vTag_exact (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    (∃ a, OC (srcDeg (lineDeg d) 1) a ∧ sourceV π D a = f) ↔ vTag π D k f = 0 := by
  rw [normal_exact hd hπ k hf]
  exact ⟨fun h => funext fun z => congrFun h (byTag D z.1,z.2),
    fun h => funext fun z => congrFun h (unTag D z.1,z.2)⟩

lemma vTag_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    (hf : OC (srcDeg (lineDeg d) 1) f) (hg : OC (srcDeg (lineDeg d) 1) g) :
    vTag π D k (f+g) = vTag π D k f + vTag π D k g :=
  funext fun z => congrFun (normal_add hd hπ k hf hg) (byTag D z.1,z.2)

lemma vTag_W (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    vTag π D 1 (sourceW π D f) = ppDer (vTag π D 0 f) :=
  funext fun z => congrFun (normal_W hd hπ hf) (byTag D z.1,z.2)

lemma vTag_shift (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (lineDeg d) 1) f) (M : ℕ) :
    vTag π D 1 ((π * (M:K)) • shiftHW (M-1) f) =
      perturb π M (Cstep M) (vTag π D 0 f) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,b⟩,ℓ⟩,n⟩ := z
  let p : VTag I D := (((i,r),b),ℓ)
  have he : getS (vTag π D 1 ((π * (M:K)) • shiftHW (M-1) f)) p =
      (π * (M:K)) • (fun j => normal π D 1 (shiftHW (M-1) f) ((((i,b),r),ℓ),j)) := by
    unfold getS vTag
    rw [normal_const]
    rfl
  refine congrFun (show getS (vTag π D 1 ((π * (M:K)) • shiftHW (M-1) f)) p =
      getS (perturb π M (Cstep M) (vTag π D 0 f)) p from ?_) n
  rw [he,normal_one,normal_shiftHW hd hπ hf,getS_perturb]
  by_cases h : b = 0
  · simp [h,p]
  simp only [p,ite_eq_right h,Cstep,LinearMap.smul_apply,smul_smul]
  cases M with
  | zero => simp
  | succ q =>
    simp only [Nat.succ_sub_one,slide,mul_one]
    rw [show ℓ+1+(q:ℤ) = ℓ+(q.succ:ℤ) by omega]
    rfl

lemma vTag_chainW (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (lineDeg d) 1) f) (M : ℕ) :
    vTag π D 1 (chainW π D M f) =
      ppDer (vTag π D 0 f) + perturb π M (Cstep M) (vTag π D 0 f) := by
  have hs : OC (srcDeg (lineDeg d) 1) ((π * (M:K)) • shiftHW (M-1) f) :=
    (hf.shiftHW _).const _
  rw [chainW,vTag_add hd hπ 1 (hf.sourceW hd π) hs,vTag_W hd hπ hf,vTag_shift hd hπ hf]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {f g : Src (I × ℕ) → K} {D : Polynomial K} {π : K}

def twistV (π : K) (D : Polynomial K) (M : ℕ) (k : ℤ)
    (f : Src (I × ℕ) → K) : Line (VTag I D) := expTwist π M (vTag π D k f)

lemma OC.twistV (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (k : ℤ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    OC (lineDeg (tagDeg d D)) (twistV π D M k f) :=
  (hf.vTag hd hπ k).expTwist hπ M

lemma twistV_surj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (k : ℤ)
    {q : Line (VTag I D)} (hq : OC (lineDeg (tagDeg d D)) q) :
    ∃ f, OC (srcDeg (lineDeg d) 1) f ∧ twistV π D M k f = q := by
  have hp : ‖-π‖^2 = (3 : ℝ)⁻¹ := by rwa [norm_neg]
  obtain ⟨a,ha,he⟩ := vTag_surj hd hπ k (hq.expTwist hp M)
  exact ⟨a,ha,by rw [twistV,he,expTwist_add,add_neg_cancel,expTwist_zero]⟩

lemma expTwist_of_zero {J : Type} (π : K) (M : ℕ) :
    expTwist π M (0 : Line (Tag J)) = 0 := by
  have h := expTwist_add_apply π M (0 : Line (Tag J)) 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

theorem twistV_exact (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (k : ℤ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    (∃ a, OC (srcDeg (lineDeg d) 1) a ∧ sourceV π D a = f) ↔ twistV π D M k f = 0 := by
  rw [vTag_exact hd hπ k hf,twistV]
  constructor
  · intro hz
    rw [hz,expTwist_of_zero]
  intro hz
  rw [← expTwist_inv π M (vTag π D k f),hz,expTwist_of_zero]

lemma twistV_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (k : ℤ)
    (hf : OC (srcDeg (lineDeg d) 1) f) (hg : OC (srcDeg (lineDeg d) 1) g) :
    twistV π D M k (f+g) = twistV π D M k f + twistV π D M k g := by
  unfold twistV
  rw [vTag_add hd hπ k hf hg,expTwist_add_apply]

lemma twistV_sub (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) (k : ℤ)
    (hf : OC (srcDeg (lineDeg d) 1) f) (hg : OC (srcDeg (lineDeg d) 1) g) :
    twistV π D M k (f-g) = twistV π D M k f - twistV π D M k g := by
  have hu : OC (srcDeg (lineDeg d) 1) (f-g) := hf.sub hg
  apply eq_sub_of_add_eq
  rw [← twistV_add hd hπ M k hu hg,sub_add_cancel]

lemma twistV_chainW (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    twistV π D M 1 (chainW π D M f) = ppDer (twistV π D M 0 f) := by
  unfold twistV
  rw [vTag_chainW hd hπ hf,ppDer_expTwist]

def chainVWProj (π : K) (D : Polynomial K) (M : ℕ) (f : Src (I × ℕ) → K) : VTag I D → K :=
  res0 (twistV π D M 1 f)

lemma OC.chainVWProj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    OC (tagDeg d D) (chainVWProj π D M f) :=
  (hf.twistV hd hπ M 1).res0

theorem chainVW_surj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {q : VTag I D → K} (hq : OC (tagDeg d D) q) :
    ∃ f, OC (srcDeg (lineDeg d) 1) f ∧ chainVWProj π D M f = q := by
  obtain ⟨u,hu,he⟩ := twistV_surj hd hπ M 1 hq.incl0
  exact ⟨u,hu,by rw [chainVWProj,he,res0_incl0]⟩

theorem chainVW_exact (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    (∃ a b, OC (srcDeg (lineDeg d) 1) a ∧ OC (srcDeg (lineDeg d) 1) b ∧
      sourceV π D a + chainW π D M b = f) ↔ chainVWProj π D M f = 0 := by
  rw [chainVWProj,funext_iff]
  change _ ↔ ∀ i, twistV π D M 1 f (i,0) = 0
  rw [← ppDer_exact (hf.twistV hd hπ M 1)]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    have hv := (twistV_exact hd hπ M 1 (ha.sourceV hd π)).mp ⟨a,ha,rfl⟩
    rw [twistV_add hd hπ M 1 (ha.sourceV hd π) (hb.chainW hd π M),hv,zero_add,
      twistV_chainW hd hπ M hb]
    exact ⟨_,hb.twistV hd hπ M 0,rfl⟩
  rintro ⟨u,hu,he⟩
  obtain ⟨b,hb,hb'⟩ := twistV_surj hd hπ M 0 hu
  have hs : OC (srcDeg (lineDeg d) 1) (f-chainW π D M b) := hf.sub (hb.chainW hd π M)
  have ht : twistV π D M 1 (f-chainW π D M b) = 0 := by
    rw [twistV_sub hd hπ M 1 hf (hb.chainW hd π M),twistV_chainW hd hπ M hb,hb',he,sub_self]
  obtain ⟨a,ha,ha'⟩ := (twistV_exact hd hπ M 1 hs).mpr ht
  exact ⟨a,b,ha,hb,by rw [ha',sub_add_cancel]⟩

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

lemma mulD_zero (D : Polynomial K) (n : ℕ) : mulD D 0 n = 0 := by
  simp [mulD]

lemma mulD_const (D : Polynomial K) (x : ℕ → K) (a : K) (n : ℕ) :
    mulD D (fun k => a*x k) n = a*mulD D x n := by
  unfold mulD
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => mul_left_comm _ _ _)

lemma mulD_plus (D : Polynomial K) (x y : ℕ → K) (n : ℕ) :
    mulD D (fun k => x k + y k) n = mulD D x n + mulD D y n := by
  simp only [mulD,mul_add,Finset.sum_add_distrib]

lemma srcV_add (π : K) (D : Polynomial K) (f g : Src I → K) :
    sourceV π D (f+g) = sourceV π D f + sourceV π D g := by
  funext z
  simp only [sourceV,Pi.add_apply,mulD_plus]
  split <;> ring

lemma srcV_const (π : K) (D : Polynomial K) (a : K) (f : Src I → K) :
    sourceV π D (a • f) = a • sourceV π D f := by
  funext z
  simp only [sourceV,Pi.smul_apply,smul_eq_mul,mulD_const]
  split <;> ring

lemma srcV_W (hd : Mono D) (π : K) {f : Src I → K} (hf : OC (srcDeg d 1) f) :
    sourceV π D (sourceW π D f) = sourceW π D (sourceV π D f) := by
  apply forward_inj hd 1 ((hf.sourceW hd π).sourceV hd π) ((hf.sourceV hd π).sourceW hd π)
  rw [forward_sourceV hd π 1 (hf.sourceW hd π),forward_sourceW hd π hf,
    forward_sourceW hd π (hf.sourceV hd π),forward_sourceV hd π 0 hf,rawV_w]

variable {f g : Src (I × ℕ) → K}

lemma srcV_shiftHW (π : K) (D : Polynomial K) (q : ℕ) (f : Src (I × ℕ) → K) :
    sourceV π D (shiftHW q f) = shiftHW q (sourceV π D f) := by
  funext z
  obtain ⟨⟨⟨i,b⟩,v⟩,t,w⟩ := z
  by_cases hb : b = 0
  · simp [sourceV,shiftHW,hb,mulD]
  rcases lt_trichotomy w q with h | h | h
  · simp [sourceV,shiftHW,hb,h,show w-1 < q by omega,mulD]
  · subst w
    by_cases hq : q = 0
    · simp [sourceV,shiftHW,hq,hb]
    simp [sourceV,shiftHW,hb,hq,show q-1 < q by omega,mulD]
  simp only [sourceV,shiftHW,hb,or_false,false_or,ite_eq_right (by omega : ¬ w < q),
    ite_eq_right (by omega : ¬ w-1 < q),ite_eq_right (by omega : w ≠ 0),
    ite_eq_right (by omega : w-q ≠ 0),show w-1-q = w-q-1 by omega]

lemma srcV_chainW (hd : Mono D) (π : K) (M : ℕ) (hf : OC (srcDeg (lineDeg d) 1) f) :
    sourceV π D (chainW π D M f) = chainW π D M (sourceV π D f) := by
  unfold chainW
  rw [srcV_add,srcV_W hd π hf,srcV_const,srcV_shiftHW]

theorem chainVW_closed (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) (hg : OC (srcDeg (lineDeg d) 1) g)
    (h : sourceV π D f + chainW π D M g = 0) :
    ∃ a, OC (srcDeg (lineDeg d) 1) a ∧ f = -chainW π D M a ∧ g = sourceV π D a := by
  have hv := (twistV_exact hd hπ M 1 (hf.sourceV hd π)).mp ⟨f,hf,rfl⟩
  have hz : twistV π D M 1 (0 : Src (I × ℕ) → K) = 0 := by
    have hh := twistV_add hd hπ M 1 (OC.zero (srcDeg (lineDeg d) 1)) (OC.zero _)
    rw [add_zero] at hh
    exact add_eq_left.mp hh.symm
  have hs := congrArg (twistV π D M 1) h
  rw [twistV_add hd hπ M 1 (hf.sourceV hd π) (hg.chainW hd π M),hv,zero_add,
    twistV_chainW hd hπ M hg,hz] at hs
  have he : twistV π D M 0 g = 0 := ppDer_inj (by rw [hs]; funext z; simp [ppDer])
  obtain ⟨a,ha,ha'⟩ := (twistV_exact hd hπ M 0 hg).mpr he
  refine ⟨a,ha,?_,ha'.symm⟩
  apply sourceV_inj hd hπ hf (show OC (srcDeg (lineDeg d) 1) (-chainW π D M a) from
    (ha.chainW hd π M).neg)
  rw [← neg_one_smul K (chainW π D M a),srcV_const,neg_one_smul,srcV_chainW hd π M ha,ha']
  exact add_eq_zero_iff_eq_neg.mp h

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

def blockScalar (a : I → K) (g : Src I → K) : Src I → K :=
  fun z => a z.1.1 * g z

lemma forward_scalar (D : Polynomial K) (k : ℤ) (a : I → K) (f : Src I → K)
    (z : Pair (UVCore I D)) :
    forward D k (blockScalar a f) z = a z.1.1.1 * forward D k f z := by
  have hu : toU D (blockScalar a f) = blockScalar (fun p => a p.1) (toU D f) := by
    funext w
    let b := ungroupT w
    exact actN_mul _ (tRow f b.1 b.2.2) (a b.1.1) b.2.1
  unfold forward
  rw [hu]
  obtain ⟨⟨i,ℓ⟩,m,b⟩ := z
  exact trans1_const (ray (toU D f) i b (ℓ+k)) (a i.1) m

lemma normal_scalar (π : K) (D : Polynomial K) (k : ℤ) (a : I → K) (f : Src I → K)
    (p : UVCore I D) :
    (fun n => normal π D k (blockScalar a f) (p,n)) =
      a p.1.1 • (fun n => normal π D k f (p,n)) := by
  have hv (n : ℕ) : vProj π (forward D k (blockScalar a f)) (p,n) =
      a p.1.1 * vProj π (forward D k f) (p,n) := by
    simp only [vProj,tailD,Scale,forward_scalar,along]
    rw [← tsum_mul_left]
    exact tsum_congr fun j => mul_left_comm _ _ _
  rw [normal_apply,normal_apply,← map_smul]
  simp only [hv]
  rfl

variable {f : Src (I × ℕ) → K}

def chainH (π : K) (M : ℕ) (f : Src (I × ℕ) → K) : Src (I × ℕ) → K :=
  blockScalar (fun p => p.2) f + π • shiftHW M f

def reducedH (π : K) (M : ℕ) (q : VTag I D → K) : VTag I D → K :=
  fun p => (p.1.2:K)*q p + if p.1.2 = 0 then 0 else π*q (slide M 1 p)

lemma OC.chainH (π : K) (M : ℕ) (hf : OC (srcDeg (lineDeg d) 1) f) :
    OC (srcDeg (lineDeg d) 1) (chainH π M f) :=
  (hf.moves (fun z => z.1.1.2)).add ((hf.shiftHW _).const _)

lemma vTag_scalar (π : K) (D : Polynomial K) (k : ℤ) (f : Src (I × ℕ) → K) :
    vTag π D k (blockScalar (fun p => p.2) f) =
      rowMap (eulerWeight (fun p => p.1.2)) (vTag π D k f) := by
  funext z
  have he := congrFun (normal_scalar π D k (fun p : I × ℕ => (p.2:K)) f
    (byTag D z.1)) z.2
  exact he

lemma vTag_hShift (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (lineDeg d) 1) f) (M : ℕ) :
    vTag π D 1 (π • shiftHW M f) = perturb π M (U^M) (vTag π D 1 f) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,b⟩,ℓ⟩,n⟩ := z
  let p : VTag I D := (((i,r),b),ℓ)
  have he : getS (vTag π D 1 (π • shiftHW M f)) p =
      π • (fun j => normal π D 1 (shiftHW M f) ((((i,b),r),ℓ),j)) := by
    unfold getS vTag
    rw [normal_const]
    rfl
  refine congrFun (show getS (vTag π D 1 (π • shiftHW M f)) p =
      getS (perturb π M (U^M) (vTag π D 1 f)) p from ?_) n
  rw [he,normal_one,normal_shiftHW hd hπ hf,getS_perturb]
  by_cases h : b = 0
  · simp [h,p]
  simp only [p,ite_eq_right h,slide,mul_one]
  have hh : getS (vTag π D 1 f) (((i,r),b-1),ℓ+(M:ℤ)) =
      (fun j => normal π D 0 f ((((i,b-1),r),ℓ+(M:ℤ)+1),j)) :=
    normal_one π D f ((i,b-1),r) (ℓ+M)
  rw [hh,show ℓ+1+(M:ℤ) = ℓ+(M:ℤ)+1 by omega]

lemma twistV_chainH (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (lineDeg d) 1) f) (M : ℕ) :
    twistV π D M 1 (chainH π M f) =
      rowMap (eulerWeight (fun p => p.1.2)) (twistV π D M 1 f) +
        perturb π M 1 (twistV π D M 1 f) := by
  have hx : OC (srcDeg (lineDeg d) 1) (blockScalar (fun p => p.2) f) :=
    hf.moves (fun z => z.1.1.2)
  have hy : OC (srcDeg (lineDeg d) 1) (π • shiftHW M f) := (hf.shiftHW _).const _
  unfold twistV
  rw [chainH,vTag_add hd hπ 1 hx hy,vTag_scalar,vTag_hShift hd hπ hf,twist_h]

theorem chainVWProj_h (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (lineDeg d) 1) f) (M : ℕ) :
    chainVWProj π D M (chainH π M f) = reducedH π M (chainVWProj π D M f) := by
  unfold chainVWProj
  rw [twistV_chainH hd hπ hf]
  funext p
  by_cases h : p.1.2 = 0 <;>
    simp [res0,rowMap,eulerWeight,perturb,getS,reducedH,h]

end FullMoment.Affine
end
