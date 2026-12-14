import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ReducedKernelTail
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelReduction

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelBoundary (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardLatticeTile

open Module Finset MeasureTheory MaynardKernelReduction MaynardLattice
open MaynardEuclideanLattice MaynardReducedKernel
open scoped Pointwise Classical

noncomputable section

variable {ι κ : Type*} [Fintype ι] {m : ℕ} {U : Matrix κ ι ℤ}
variable (b : Basis (Fin m) ℤ U.mulVecLin.ker)

theorem residue_expansion (q : ℕ) (x : U.mulVecLin.ker) :
    castVector q x.val = (reducedColumns q U b).mulVec (fun i => (b.repr x i:ZMod q)) := by
  funext i
  have he := congrArg (fun y : U.mulVecLin.ker => (y.val i : ZMod q)) (b.sum_repr x)
  symm
  apply Eq.trans _ he
  simp only [Submodule.coe_sum,Finset.sum_apply,Int.cast_sum]
  change (∑ j : Fin m, (((b j).val i:ℤ):ZMod q) * (b.repr x j:ZMod q)) = _
  apply sum_congr rfl
  intro j _
  change _ = ((b.repr x j • (b j).val i : ℤ):ZMod q)
  rw [zsmul_eq_mul,Int.cast_mul,Int.cast_id,mul_comm]

theorem congruence_iff (q : ℕ) (x x₀ : U.mulVecLin.ker) :
    castVector q x.val = castVector q x₀.val ↔
      ∀ i : Fin m, (b.repr x i : ZMod q) = (b.repr x₀ i : ZMod q) := by
  classical
  rw [residue_expansion b q x, residue_expansion b q x₀,
    (kernel_mod_injective q U b).eq_iff, funext_iff]

abbrev space := Submodule.span ℝ (Set.range (intColumn (kernelColumns U b)))

def realBasis : Basis (Fin m) ℝ (space b) :=
  Basis.span (intColumn_linearIndependent _ (independent_kernelColumns U b))

theorem realBasis_apply (i : Fin m) :
    ((realBasis b i : space b) : EuclideanSpace ℝ ι) = euclidean (b i).val := by
  rw [realBasis,Basis.coe_span_apply]
  rfl

theorem dim_space : Module.finrank ℝ (space b) = m :=
  (Module.finrank_eq_card_basis (realBasis b)).trans (Fintype.card_fin m)

def realMap (U : Matrix κ ι ℤ) : EuclideanSpace ℝ ι →ₗ[ℝ] (κ → ℝ) :=
  (U.map (Int.castRingHom ℝ)).mulVecLin.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

theorem realMap_cast (U : Matrix κ ι ℤ) (x : ι → ℤ) :
    realMap U (euclidean x) = (Int.castRingHom ℝ) ∘ U.mulVecLin x := by
  funext i
  exact ((Int.castRingHom ℝ).map_mulVec U x i).symm

theorem space_le_ker : space b ≤ (realMap U).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change euclidean (b i).val ∈ (realMap U).ker
  rw [LinearMap.mem_ker,realMap_cast,LinearMap.mem_ker.mp (b i).property]
  ext j
  simp

theorem space_eq_ker [Finite κ] : space b = (realMap U).ker := by
  let B := Module.finBasis ℤ U.mulVecLin.range
  let v := U.mulVecLin.range.subtype ∘ B
  have hi : LinearIndependent ℤ v := B.linearIndependent.map' _ U.mulVecLin.range.ker_subtype
  have hcast : LinearIndependent ℝ (fun j => (Int.castRingHom ℝ) ∘ v j) :=
    linearIndependent_algebraMap_comp_iff.mpr hi
  have hmem (j : Fin (Module.finrank ℤ U.mulVecLin.range)) :
      (Int.castRingHom ℝ) ∘ v j ∈ (realMap U).range := by
    obtain ⟨x,hx⟩ := (B j).property
    refine ⟨euclidean x,?_⟩
    rw [realMap_cast,hx]
    rfl
  let w := fun j => (⟨(Int.castRingHom ℝ) ∘ v j,hmem j⟩ : (realMap U).range)
  have hw : LinearIndependent ℝ w := hcast.of_comp (realMap U).range.subtype
  have hr := hw.fintype_card_le_finrank
  have hz := U.mulVecLin.finrank_range_add_finrank_ker
  have hR := (realMap U).finrank_range_add_finrank_ker
  rw [Fintype.card_fin] at hr
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin,Module.finrank_pi] at hz
  rw [finrank_euclideanSpace] at hR
  apply Submodule.eq_of_le_of_finrank_le (space_le_ker b)
  rw [dim_space]
  omega

theorem mem_space [Finite κ] (y : EuclideanSpace ℝ ι) :
    y ∈ space b ↔ (U.map (Int.castRingHom ℝ)).mulVec (fun i => y i) = 0 := by
  rw [space_eq_ker,LinearMap.mem_ker]
  rfl

def point (x : U.mulVecLin.ker) : space b :=
  (realBasis b).equivFun.symm (fun i => ((b.repr x i:ℤ):ℝ))

theorem repr_point (x : U.mulVecLin.ker) (i : Fin m) :
    (realBasis b).repr (point b x) i = ((b.repr x i:ℤ):ℝ) :=
  congrFun ((realBasis b).equivFun.apply_symm_apply _) i

theorem point_val (x : U.mulVecLin.ker) : (point b x).val = euclidean x.val := by
  rw [point,Basis.equivFun_symm_apply,Submodule.coe_sum]
  have he := congrArg (fun y : U.mulVecLin.ker => euclidean y.val) (b.sum_repr x)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_zsmul] at he
  simp only [Submodule.coe_smul_of_tower,realBasis_apply,Int.cast_smul_eq_zsmul]
  exact he

theorem norm_point (x : U.mulVecLin.ker) : ‖point b x‖ = ‖euclidean x.val‖ := by
  change ‖(point b x).val‖ = _
  rw [point_val]

def tile (q : ℕ) : Set (space b) :=
  {y | ∀ i, (realBasis b).repr y i ∈ Set.Ico (0:ℝ) q}

def width (q : ℕ) : ℝ := (q:ℝ) * ∑ i, basisLength b i

theorem width_nonneg (q : ℕ) : 0 ≤ width b q :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => (basisLength_pos b i).le)

theorem mem_tile (q : ℕ) (y : space b) :
    y ∈ tile b q ↔ ∀ i, (realBasis b).repr y i ∈ Set.Ico (0:ℝ) q := Iff.rfl

theorem tile_smul {q : ℕ} (hq : 0 < q) :
    tile b q = (q:ℝ) • ZSpan.fundamentalDomain (realBasis b) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  ext y
  rw [mem_tile,Set.mem_smul_set_iff_inv_smul_mem₀ hqr.ne',ZSpan.mem_fundamentalDomain]
  apply forall_congr'
  intro i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,←div_eq_inv_mul,Set.mem_Ico,Set.mem_Ico,
    div_lt_one hqr,le_div_iff₀ hqr,zero_mul]

theorem tile_measurable (q : ℕ) : MeasurableSet (tile b q) := by
  change MeasurableSet {y : space b | ∀ i, (realBasis b).equivFun y i ∈ Set.Ico (0:ℝ) q}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hc : Continuous (fun y : space b => (realBasis b).equivFun y i) :=
    (continuous_apply i).comp (realBasis b).equivFun.continuous_of_finiteDimensional
  exact measurableSet_Ico.preimage hc.measurable

theorem tile_volume {q : ℕ} (hq : 0<q) :
    volume.real (tile b q) = (q:ℝ)^m * kernelCovolume U b := by
  have hbase : kernelCovolume U b = volume.real (ZSpan.fundamentalDomain (realBasis b)) :=
    ZLattice.covolume_eq_measure_fundamentalDomain (Submodule.span ℤ (Set.range (realBasis b)))
      volume (ZSpan.isAddFundamentalDomain (realBasis b) volume)
  rw [hbase, tile_smul b hq, Measure.real, Measure.real,
    Measure.addHaar_smul_of_nonneg volume (Nat.cast_nonneg q),dim_space,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

theorem covolume_pos : 0 < kernelCovolume U b :=
  ZLattice.covolume_pos (Submodule.span ℤ (Set.range (realBasis b))) volume

theorem tile_dist {q : ℕ} {x y : space b} (hx : x ∈ tile b q) (hy : y ∈ tile b q) :
    dist x y ≤ width b q := by
  rw [dist_eq_norm, ← (realBasis b).sum_repr (x-y),width,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  obtain ⟨hx₀,hxq⟩ := hx i
  obtain ⟨hy₀,hyq⟩ := hy i
  rw [norm_smul,Real.norm_eq_abs,map_sub,Finsupp.sub_apply]
  have hb : ‖realBasis b i‖ = basisLength b i := by
    change ‖(realBasis b i).val‖ = _
    rw [realBasis_apply]
    rfl
  rw [hb]
  apply mul_le_mul_of_nonneg_right _ (basisLength_pos b i).le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tile_diam (q : ℕ) : Metric.diam (tile b q) ≤ width b q :=
  Metric.diam_le_of_forall_dist_le (width_nonneg b q) fun _ hx _ hy => tile_dist b hx hy

theorem zero_mem_tile {q : ℕ} (hq : 0<q) : (0 : space b) ∈ tile b q := by
  intro i
  simp [hq]

def tileAt (q : ℕ) (x : U.mulVecLin.ker) : Set (space b) :=
  {y | y - point b x ∈ tile b q}

theorem mem_tileAt (q : ℕ) (x : U.mulVecLin.ker) (y : space b) :
    y ∈ tileAt b q x ↔ ∀ i, (realBasis b).repr y i - ((b.repr x i:ℤ):ℝ) ∈ Set.Ico (0:ℝ) q := by
  change y - point b x ∈ tile b q ↔ _
  simp only [mem_tile,map_sub,Finsupp.sub_apply,repr_point]

theorem tileAt_dist {q : ℕ} (hq : 0<q) {x : U.mulVecLin.ker} {y : space b}
    (hy : y ∈ tileAt b q x) : dist y (point b x) ≤ width b q := by
  have h := tile_dist b (show y - point b x ∈ tile b q from hy) (zero_mem_tile b hq)
  rwa [dist_zero_right,←dist_eq_norm] at h

theorem tileAt_measurable (q : ℕ) (x : U.mulVecLin.ker) :
    MeasurableSet (tileAt b q x) := by
  exact (tile_measurable b q).preimage (measurable_id.sub_const (point b x))

theorem tileAt_volume {q : ℕ} (hq : 0<q) (x : U.mulVecLin.ker) :
    volume.real (tileAt b q x) = (q:ℝ)^m * kernelCovolume U b := by
  have he : tileAt b q x = (fun y => y + -point b x) ⁻¹' tile b q := by
    ext y
    simp only [tileAt,Set.mem_ofPred_eq,sub_eq_add_neg,Set.mem_preimage]
  rw [←tile_volume b hq,he,Measure.real,measure_preimage_add_right]
  rfl

theorem tileAt_bounded {q : ℕ} (hq : 0<q) (x : U.mulVecLin.ker) :
    Bornology.IsBounded (tileAt b q x) := by
  apply (Metric.isBounded_closedBall (x:=point b x) (r:=width b q)).subset
  exact fun _ hy => Metric.mem_closedBall.mpr (tileAt_dist b hq hy)

private theorem coordinate_unique {q : ℕ} {u v : ℤ} {t : ℝ}
    (h : (u:ZMod q) = (v:ZMod q)) (hu : t-u ∈ Set.Ico (0:ℝ) q)
    (hv : t-v ∈ Set.Ico (0:ℝ) q) : u = v := by
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub u v q).mp h
  have hd : |(v:ℝ)-u| < q := abs_lt.mpr
    ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩
  have hlt : (v-u).natAbs < (q:ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    exact hd
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hlt)).symm

theorem tileAt_unique {q : ℕ} {x w : U.mulVecLin.ker} {y : space b}
    (h : castVector q x.val = castVector q w.val)
    (hx : y ∈ tileAt b q x) (hw : y ∈ tileAt b q w) : x = w := by
  apply b.equivFun.injective
  funext i
  exact coordinate_unique ((congruence_iff b q x w).mp h i)
    ((mem_tileAt b q x y).mp hx i) ((mem_tileAt b q w y).mp hw i)

private theorem coordinate_cover {q : ℕ} (hq : 0<q) (u : ℤ) (t : ℝ) :
    ∃ v : ℤ, (v:ZMod q) = (u:ZMod q) ∧ t-v ∈ Set.Ico (0:ℝ) q := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  let j := ⌊(t-u)/(q:ℝ)⌋
  have hlo : (j:ℝ) * q ≤ t-u := (le_div_iff₀ hqr).mp (Int.floor_le _)
  have hhi : t-u < ((j:ℝ)+1) * q := (div_lt_iff₀ hqr).mp (Int.lt_floor_add_one _)
  refine ⟨u+j*(q:ℤ),?_,?_⟩
  · simp
  · rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact ⟨by linarith only [hlo],by linarith only [hhi]⟩

theorem unique_tile {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker) (y : space b) :
    ∃! x : U.mulVecLin.ker, castVector q x.val = castVector q x₀.val ∧ y ∈ tileAt b q x := by
  choose v hv htile using fun i : Fin m =>
    coordinate_cover hq (b.repr x₀ i) ((realBasis b).repr y i)
  let x := b.equivFun.symm v
  have he (i : Fin m) : b.repr x i = v i := congrFun (b.equivFun.apply_symm_apply v) i
  have hm : castVector q x.val = castVector q x₀.val := by
    apply (congruence_iff b q x x₀).mpr
    intro i
    rw [he]
    exact hv i
  have hy : y ∈ tileAt b q x := by
    rw [mem_tileAt]
    intro i
    rw [he]
    exact htile i
  exact ⟨x,⟨hm,hy⟩,fun _ hw => tileAt_unique b (hw.1.trans hm.symm) hw.2 hy⟩

def kernelPoints (U : Matrix κ ι ℤ) (B : ℝ) : Finset U.mulVecLin.ker :=
  (points U B).attach.image fun x => ⟨x.val,(mem_points.mp x.property).1⟩

theorem mem_kernelPoints {B : ℝ} {x : U.mulVecLin.ker} :
    x ∈ kernelPoints U B ↔ ‖euclidean x.val‖ ≤ B := by
  constructor
  · intro hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (mem_points.mp y.property).2
  · intro hx
    have h : x.val ∈ points U B := mem_points.mpr ⟨x.property,hx⟩
    exact mem_image.mpr ⟨⟨x.val,h⟩,mem_attach _ _,rfl⟩

def counted (q : ℕ) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b)) :
    Finset U.mulVecLin.ker :=
  (kernelPoints U B).filter fun x => castVector q x.val = castVector q x₀.val ∧ point b x ∈ R

theorem mem_counted (q : ℕ) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b))
    (x : U.mulVecLin.ker) : x ∈ counted b q x₀ B R ↔
      ‖euclidean x.val‖ ≤ B ∧ castVector q x.val = castVector q x₀.val ∧ point b x ∈ R := by
  rw [counted,mem_filter,mem_kernelPoints]

theorem tileAt_disjoint (q : ℕ) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b)) :
    (↑(counted b q x₀ B R) : Set U.mulVecLin.ker).PairwiseDisjoint (tileAt b q) := by
  apply Set.pairwiseDisjoint_iff.mpr
  rintro x hx w hw ⟨y,hy,hy'⟩
  have h₁ := ((mem_counted b q x₀ B R x).mp hx).2.1
  have h₂ := ((mem_counted b q x₀ B R w).mp hw).2.1
  exact tileAt_unique b (h₁.trans h₂.symm) hy hy'

def covered (q : ℕ) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b)) : Set (space b) :=
  ⋃ x ∈ counted b q x₀ B R, tileAt b q x

theorem covered_measurable (q : ℕ) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b)) :
    MeasurableSet (covered b q x₀ B R) :=
  Finset.measurableSet_biUnion _ (fun x _ => tileAt_measurable b q x)

theorem covered_volume {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b)) :
    volume.real (covered b q x₀ B R) =
      ((counted b q x₀ B R).card:ℝ) * ((q:ℝ)^m * kernelCovolume U b) := by
  rw [covered,measureReal_biUnion_finset (tileAt_disjoint b q x₀ B R)
    (fun x _ => tileAt_measurable b q x)
    (fun x _ => (tileAt_bounded b hq x).measure_lt_top.ne)]
  simp only [tileAt_volume b hq,sum_const,nsmul_eq_mul]

theorem covered_subset {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b)) :
    covered b q x₀ B R ⊆ Metric.cthickening (width b q) R := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
  have hr := ((mem_counted b q x₀ B R x).mp hx).2.2
  exact Metric.mem_cthickening_of_dist_le y (point b x) _ R hr (tileAt_dist b hq hxy)

theorem inner_subset {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b))
    (hR : ∀ y ∈ R, ‖y‖ ≤ B) :
    (Metric.cthickening (width b q) Rᶜ)ᶜ ⊆ covered b q x₀ B R := by
  intro y hy
  obtain ⟨x,⟨hc,hxy⟩,_⟩ := unique_tile b hq x₀ y
  have hr : point b x ∈ R := by
    by_contra h
    exact hy (Metric.mem_cthickening_of_dist_le y (point b x) _ Rᶜ h (tileAt_dist b hq hxy))
  have hx : x ∈ counted b q x₀ B R := (mem_counted b q x₀ B R x).mpr
    ⟨(norm_point b x).symm.trans_le (hR _ hr),hc,hr⟩
  exact Set.mem_iUnion₂.mpr ⟨x,hx,hxy⟩

theorem count_sandwich {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b))
    (hR : ∀ y ∈ R, ‖y‖ ≤ B) :
    volume.real (Metric.cthickening (width b q) Rᶜ)ᶜ ≤
      ((counted b q x₀ B R).card:ℝ) * ((q:ℝ)^m * kernelCovolume U b) ∧
    ((counted b q x₀ B R).card:ℝ) * ((q:ℝ)^m * kernelCovolume U b) ≤
      volume.real (Metric.cthickening (width b q) R) := by
  have hb : Bornology.IsBounded R := by
    apply (Metric.isBounded_closedBall (x:=(0:space b)) (r:=B)).subset
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hR y hy
  have hfin : volume (Metric.cthickening (width b q) R) ≠ ⊤ :=
    hb.cthickening.measure_lt_top.ne
  have hout := covered_subset b hq x₀ B R
  rw [←covered_volume b hq x₀ B R]
  exact ⟨measureReal_mono (inner_subset b hq x₀ B R hR) (measure_ne_top_of_subset hout hfin),
    measureReal_mono hout hfin⟩

theorem count_bounds {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (space b))
    (hR : ∀ y ∈ R, ‖y‖ ≤ B) :
    volume.real (Metric.cthickening (width b q) Rᶜ)ᶜ / ((q:ℝ)^m * kernelCovolume U b) ≤
      ((counted b q x₀ B R).card:ℝ) ∧
    ((counted b q x₀ B R).card:ℝ) ≤
      volume.real (Metric.cthickening (width b q) R) / ((q:ℝ)^m * kernelCovolume U b) := by
  have hp : 0 < (q:ℝ)^m * kernelCovolume U b :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hq) _) (covolume_pos b)
  rw [div_le_iff₀ hp, le_div_iff₀ hp]
  exact count_sandwich b hq x₀ B R hR

theorem ambient_count (q : ℕ) (x₀ : U.mulVecLin.ker) (B : ℝ) (R : Set (EuclideanSpace ℝ ι)) :
    ((points U B).filter (fun x => castVector q x = castVector q x₀.val ∧ euclidean x ∈ R)).card =
      (counted b q x₀ B (Subtype.val ⁻¹' R)).card := by
  classical
  symm
  apply card_bij (fun x _ => x.val)
  · intro x hx
    obtain ⟨hB,hc,hR⟩ := (mem_counted b q x₀ B _ x).mp hx
    rw [Set.mem_preimage,point_val] at hR
    exact mem_filter.mpr ⟨mem_points.mpr ⟨x.property,hB⟩,hc,hR⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨hx,hc,hR⟩ := mem_filter.mp hx
    obtain ⟨hk,hB⟩ := mem_points.mp hx
    refine ⟨⟨x,hk⟩,(mem_counted b q x₀ B _ _).mpr ⟨hB,hc,?_⟩,rfl⟩
    rw [Set.mem_preimage,point_val]
    exact hR

end
end MaynardLatticeTile

namespace MaynardKernelBoundary

open Finset MeasureTheory Module Filter Metric MaynardLatticeTile MaynardLattice
open scoped Classical Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slab (f : E →L[ℝ] ℝ) (t R r : ℝ) : Set E :=
  {x | ‖x‖ ≤ R ∧ |f x-t| ≤ r*‖f‖}

theorem slab_zero (t R r : ℝ) : slab (0 : E →L[ℝ] ℝ) t R r =
    if t = 0 then closedBall (0:E) R else ∅ := by
  ext x
  by_cases ht : t=0 <;> simp [slab,ht,mem_closedBall]

theorem slab_bounded (f : E →L[ℝ] ℝ) (t R r : ℝ) : Bornology.IsBounded (slab f t R r) :=
  (Metric.isBounded_closedBall (x:=(0:E)) (r:=R)).subset fun x hx =>
    Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le hx.1)

private theorem direction (f : E →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ ‖f‖/2 < f v := by
  obtain ⟨v,hv,ht⟩ := f.exists_lt_apply_of_lt_opNorm (half_lt_self (norm_pos_iff.mpr hf))
  rw [Real.norm_eq_abs] at ht
  rcases lt_or_ge (f v) 0 with h | h
  · exact ⟨-v,(norm_neg v).trans_le hv.le, by rwa [map_neg,←abs_of_neg h]⟩
  · exact ⟨v,hv.le,by rwa [←abs_of_nonneg h]⟩

private def shift (v : E) (r : ℝ) (i : ℕ) : E := ((i:ℝ)*(5*r)) • v

private theorem disjoint_shift {f : E →L[ℝ] ℝ} {t R r : ℝ} (hr : 0 < r)
    {v : E} (hv : ‖f‖/2 < f v) {i j : ℕ} (hij : i < j) {x : E}
    (hi : x + shift v r i ∈ slab f t R r) (hj : x + shift v r j ∈ slab f t R r) :
    False := by
  have ha := (abs_le.mp hi.2).1
  have hb := (abs_le.mp hj.2).2
  simp only [shift,map_add,map_smul,smul_eq_mul] at ha hb
  have hp : 0 < f v := (show 0 ≤ ‖f‖/2 by positivity).trans_lt hv
  have he : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ 5*r*f v by positivity)
  have hd := mul_lt_mul_of_pos_left hv hr
  linarith only [ha,hb,ht,hd,mul_nonneg hr.le (norm_nonneg f)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem slab_measurable (f : E →L[ℝ] ℝ) (t R r : ℝ) : MeasurableSet (slab f t R r) := by
  exact (measurableSet_le continuous_norm.measurable measurable_const).inter
    (measurableSet_le (f.continuous.sub (continuous_const (y:=t))).abs.measurable measurable_const)

private theorem packed_slabs (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (t : ℝ)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    (R/r) * volume.real (slab f t R r) ≤ volume.real (closedBall (0:E) (6*R)) := by
  obtain ⟨v,hv,hdir⟩ := direction f hf
  let N := ⌊R/r⌋₊ + 1
  let T (i : ℕ) := (fun x => x + shift v r i) ⁻¹' slab f t R r
  have hu (i : ℕ) (hi : i ∈ range N) : T i ⊆ closedBall (0:E) (6*R) := by
    intro x hx
    have hxr : ‖x + shift v r i‖ ≤ R := hx.1
    have hii : i ≤ ⌊R/r⌋₊ := Nat.le_of_lt_succ (mem_range.mp hi)
    have his : (i:ℝ)*r ≤ R := (le_div_iff₀ hr).mp
      ((Nat.cast_le.mpr hii).trans (Nat.floor_le (div_nonneg hR hr.le)))
    have hs : ‖shift v r i‖ ≤ 5*R := by
      rw [shift,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)*(5*r))]
      exact (mul_le_of_le_one_right (by positivity) hv).trans (by linarith only [his])
    rw [mem_closedBall,dist_zero_right]
    have hx' := norm_sub_le (x+shift v r i) (shift v r i)
    rw [add_sub_cancel_right] at hx'
    linarith only [hxr,hs,hx']
  have hdis : (↑(range N) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases hij.lt_or_gt with h | h
    · exact disjoint_shift hr hdir h hi hj
    · exact disjoint_shift hr hdir h hj hi
  have hm (i : ℕ) : MeasurableSet (T i) :=
    (slab_measurable f t R r).preimage (measurable_id.add_const _)
  have he (i : ℕ) : volume.real (T i) = volume.real (slab f t R r) := by
    dsimp only [T]
    rw [Measure.real,measure_preimage_add_right]
    rfl
  have hsub : (⋃ i ∈ range N, T i) ⊆ closedBall (0:E) (6*R) :=
    Set.iUnion₂_subset hu
  have hN : R/r ≤ (N:ℝ) := by
    rw [show N = ⌊R/r⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  calc
    _ ≤ (N:ℝ)*volume.real (slab f t R r) := mul_le_mul_of_nonneg_right hN measureReal_nonneg
    _ = ∑ i ∈ range N, volume.real (T i) := by simp only [he,sum_const,card_range,nsmul_eq_mul]
    _ = volume.real (⋃ i ∈ range N, T i) :=
      (measureReal_biUnion_finset hdis (fun i _ => hm i)
        (fun i hi => (Metric.isBounded_closedBall.subset (hu i hi)).measure_lt_top.ne)).symm
    _ ≤ _ := measureReal_mono hsub Metric.isBounded_closedBall.measure_lt_top.ne

def slabConstant (d : ℕ) : ℝ :=
  (6:ℝ)^d * (ENNReal.ofReal ((Real.sqrt Real.pi)^d / Real.Gamma ((d:ℝ)/2+1))).toReal

theorem slabConstant_nonneg (d : ℕ) : 0 ≤ slabConstant d := by unfold slabConstant; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem nontrivial_of_functional (f : E →L[ℝ] ℝ) (hf : f ≠ 0) :
    Nontrivial E := by
  obtain ⟨v,_,hv⟩ := direction f hf
  have h : v ≠ 0 := by
    intro he
    rw [he,map_zero] at hv
    exact (not_lt_of_ge (half_pos (norm_pos_iff.mpr hf)).le) hv
  exact nontrivial_of_ne v 0 h

theorem slab_bound_pos (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (t : ℝ) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) :
    volume.real (slab f t R r) ≤
      slabConstant (finrank ℝ E) * r * R^(finrank ℝ E-1) := by
  let _ : Nontrivial E := nontrivial_of_functional f hf
  have hd : 0 < finrank ℝ E := Module.finrank_pos
  have hv : volume.real (closedBall (0:E) (6*R)) =
      slabConstant (finrank ℝ E) * R^(finrank ℝ E) := by
    rw [Measure.real,InnerProductSpace.volume_closedBall,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),mul_pow,slabConstant]
    ring
  rcases hR.eq_or_lt with h0 | hR'
  · subst R
    have hs : slab f t 0 r ⊆ closedBall (0:E) (6*0) := by
      intro x hx
      rw [mem_closedBall,dist_zero_right,mul_zero]
      exact hx.1
    apply (measureReal_mono hs Metric.isBounded_closedBall.measure_lt_top.ne).trans
    rw [hv,zero_pow hd.ne',mul_zero]
    exact mul_nonneg (mul_nonneg (slabConstant_nonneg _) hr.le) (by positivity)
  · have h := packed_slabs f hf t hR hr
    rw [hv] at h
    apply le_of_mul_le_mul_left _ (div_pos hR' hr)
    apply h.trans_eq
    rw [show R^(finrank ℝ E) = R*R^(finrank ℝ E-1) by
      rw [←pow_succ',Nat.sub_add_cancel hd]]
    field_simp

theorem slab_bound (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (t : ℝ) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) :
    volume.real (slab f t R r) ≤
      slabConstant (finrank ℝ E) * r * R^(finrank ℝ E-1) := by
  have hlim : Tendsto (fun s : ℝ => slabConstant (finrank ℝ E)*s*R^(finrank ℝ E-1))
      (𝓝[>] r) (𝓝 (slabConstant (finrank ℝ E)*r*R^(finrank ℝ E-1))) :=
    (show Continuous (fun s : ℝ => slabConstant (finrank ℝ E)*s*R^(finrank ℝ E-1)) by
      fun_prop).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hlt : r < s := hs
  have hsub : slab f t R r ⊆ slab f t R s :=
    fun _ hx => ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _))⟩
  exact (measureReal_mono hsub (slab_bounded _ _ _ _).measure_lt_top.ne).trans
    (slab_bound_pos f hf t hR (hr.trans_lt hlt))

variable {ι : Type*}

def slabs (I : Finset ι) (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (R r : ℝ) : Set E :=
  ⋃ i ∈ I.filter (fun i => f i ≠ 0), slab (f i) (t i) R r

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slabs_bounded (I : Finset ι) (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (R r : ℝ) :
    Bornology.IsBounded (slabs I f t R r) := by
  apply (Metric.isBounded_closedBall (x:=(0:E)) (r:=R)).subset
  intro y hy
  obtain ⟨i,_,h⟩ := Set.mem_iUnion₂.mp hy
  exact Metric.mem_closedBall.mpr ((dist_zero_right y).trans_le h.1)

theorem slabs_bound (I : Finset ι) (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    volume.real (slabs I f t R r) ≤
      (I.card:ℝ) * slabConstant (finrank ℝ E) * r * R^(finrank ℝ E-1) := by
  let J := I.filter (fun i => f i ≠ 0)
  let C := slabConstant (finrank ℝ E) * r * R^(finrank ℝ E-1)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (slabConstant_nonneg _) hr) (pow_nonneg hR _)
  calc
    _ ≤ ∑ i ∈ J, volume.real (slab (f i) (t i) R r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ J, C := sum_le_sum fun i hi => slab_bound (f i) (mem_filter.mp hi).2 (t i) hR hr
    _ = (J.card:ℝ)*C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (I.card:ℝ)*C := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le I (fun i => f i ≠ 0))) hC
    _ = _ := by unfold C; ring

def crosses (t x y : ℝ) : Prop := (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cross_close (f : E →L[ℝ] ℝ) {t r : ℝ} {x y z : E}
    (hxy : dist y x ≤ r) (hyz : dist y z ≤ r) (hc : crosses t (f x) (f z)) :
    |f y-t| ≤ r*‖f‖ := by
  have hx := (f.dist_le_opNorm y x).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
  have hz := (f.dist_le_opNorm y z).trans (mul_le_mul_of_nonneg_left hyz (norm_nonneg _))
  rw [Real.dist_eq,abs_le] at hx hz
  rw [mul_comm,abs_le]
  rcases hc with h | h <;> constructor <;> linarith only [hx,hz,h]

theorem boundary_volume_bound (R : Set E) (I : Finset ι) (f : ι → E →L[ℝ] ℝ)
    (t : ι → ℝ) (hcross : ∀ x ∈ R, ∀ y ∉ R, ∃ i ∈ I, f i ≠ 0 ∧ crosses (t i) (f i x) (f i y))
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hR : ∀ x ∈ R, ‖x‖ ≤ B) :
    volume.real (Metric.cthickening r R ∩ Metric.cthickening r Rᶜ) ≤
      (I.card:ℝ) * slabConstant (finrank ℝ E) * r * (B+r)^(finrank ℝ E-1) := by
  let g := fun s : ℝ => (I.card:ℝ) * slabConstant (finrank ℝ E) * s * (B+s)^(finrank ℝ E-1)
  have hlim : Tendsto g (𝓝[>] r) (𝓝 (g r)) := (show Continuous g by unfold g; fun_prop).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hrs : r < s := hs
  have hpos := hr.trans_lt hrs
  have hsub : Metric.cthickening r R ∩ Metric.cthickening r Rᶜ ⊆ slabs I f t (B+s) s := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Metric.mem_thickening_iff.mp (cthickening_subset_thickening' hpos hrs R hy.1)
    obtain ⟨z,hz,hyz⟩ := Metric.mem_thickening_iff.mp (cthickening_subset_thickening' hpos hrs Rᶜ hy.2)
    obtain ⟨i,hi,hf,hc⟩ := hcross _ hx _ hz
    have hy' : ‖y‖ ≤ B+s := by
      have hadd := dist_triangle y x 0
      rw [dist_zero_right,dist_zero_right] at hadd
      linarith only [hadd,hR x hx,hxy]
    exact Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨hi,hf⟩,hy',cross_close _ hxy.le hyz.le hc⟩
  exact (measureReal_mono hsub (slabs_bounded I f t _ _).measure_lt_top.ne).trans
    (slabs_bound I f t (add_nonneg hB hpos.le) hpos.le)

private theorem volume_difference {C R T : Set E} (hC : Bornology.IsBounded C)
    (hR : Bornology.IsBounded R) (hT : Bornology.IsBounded T)
    (hout : ∀ x ∈ C, x ∉ R → x ∈ T) (hin : ∀ x ∈ R, x ∉ C → x ∈ T) :
    |volume.real C - volume.real R| ≤ volume.real T := by
  have h₁ : C ⊆ R ∪ T := fun x hx => or_iff_not_imp_left.mpr (hout x hx)
  have h₂ : R ⊆ C ∪ T := fun x hx => or_iff_not_imp_left.mpr (hin x hx)
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_iff_le_add'.mpr
    ((measureReal_mono h₁ (hR.union hT).measure_lt_top.ne).trans (measureReal_union_le ..)),
    sub_le_iff_le_add'.mpr
    ((measureReal_mono h₂ (hC.union hT).measure_lt_top.ne).trans (measureReal_union_le ..))⟩

section Kernel

variable {ν κ : Type*} [Fintype ν] {m : ℕ} {U : Matrix κ ν ℤ}
variable (b : Basis (Fin m) ℤ U.mulVecLin.ker)

theorem count_boundary_error {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker)
    (B : ℝ) (hB : 0 ≤ B) (R : Set (space b)) (I : Finset ι) (f : ι → space b →L[ℝ] ℝ)
    (t : ι → ℝ) (hcross : ∀ x ∈ R, ∀ y ∉ R, ∃ i ∈ I, f i ≠ 0 ∧ crosses (t i) (f i x) (f i y))
    (hR : ∀ x ∈ R, ‖x‖ ≤ B) :
    |((counted b q x₀ B R).card:ℝ) * ((q:ℝ)^m * kernelCovolume U b) - volume.real R| ≤
      (I.card:ℝ) * slabConstant m * width b q * (B + width b q)^(m-1) := by
  let r := width b q
  let C := covered b q x₀ B R
  let T := Metric.cthickening r R ∩ Metric.cthickening r Rᶜ
  have hr : 0 ≤ r := width_nonneg b q
  have hR' : Bornology.IsBounded R :=
    (Metric.isBounded_closedBall (x:=(0:space b)) (r:=B)).subset fun x hx =>
      Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le (hR x hx))
  have hC : Bornology.IsBounded C := hR'.cthickening.subset (covered_subset b hq x₀ B R)
  have hT : Bornology.IsBounded T := hR'.cthickening.subset Set.inter_subset_left
  have hout (y : space b) (hy : y ∈ C) (hyR : y ∉ R) : y ∈ T :=
    ⟨covered_subset b hq x₀ B R hy,Metric.self_subset_cthickening Rᶜ hyR⟩
  have hin (y : space b) (hy : y ∈ R) (hyC : y ∉ C) : y ∈ T := by
    refine ⟨Metric.self_subset_cthickening R hy,?_⟩
    by_contra h
    exact hyC (inner_subset b hq x₀ B R hR h)
  rw [←covered_volume b hq x₀ B R]
  apply (volume_difference hC hR' hT hout hin).trans
  simpa only [dim_space] using boundary_volume_bound R I f t hcross hB hr hR

theorem interval_cross {J : Set ℝ} {a c x y : ℝ}
    (hJ : J = Set.Icc a c ∨ J = Set.Ico a c ∨ J = Set.Ioc a c ∨ J = Set.Ioo a c)
    (hx : x ∈ J) (hy : y ∉ J) : crosses a x y ∨ crosses c x y := by
  have hclosed : J ⊆ Set.Icc a c := by
    rcases hJ with rfl | rfl | rfl | rfl
    · exact Set.Subset.rfl
    · exact Set.Ico_subset_Icc_self
    · exact Set.Ioc_subset_Icc_self
    · exact Set.Ioo_subset_Icc_self
  have hopen : Set.Ioo a c ⊆ J := by
    rcases hJ with rfl | rfl | rfl | rfl
    · exact Set.Ioo_subset_Icc_self
    · exact Set.Ioo_subset_Ico_self
    · exact Set.Ioo_subset_Ioc_self
    · exact Set.Subset.rfl
  obtain ⟨hxa,hxc⟩ := hclosed hx
  by_cases hya : y ≤ a
  · exact Or.inl (Or.inr ⟨hya,hxa⟩)
  · have hcy : c ≤ y := le_of_not_gt fun h => hy (hopen ⟨not_le.mp hya,h⟩)
    exact Or.inr (Or.inl ⟨hxc,hcy⟩)

theorem count_interval_error {q : ℕ} (hq : 0<q) (x₀ : U.mulVecLin.ker)
    (B : ℝ) (hB : 0 ≤ B) (R : Set (space b)) (I : Finset ι) (f : ι → space b →L[ℝ] ℝ)
    (a c : ι → ℝ) (J : ι → Set ℝ)
    (hJ : ∀ i ∈ I, J i = Set.Icc (a i) (c i) ∨ J i = Set.Ico (a i) (c i) ∨
      J i = Set.Ioc (a i) (c i) ∨ J i = Set.Ioo (a i) (c i))
    (hregion : ∀ x, x ∈ R ↔ ∀ i ∈ I, f i x ∈ J i)
    (hR : ∀ x ∈ R, ‖x‖ ≤ B) :
    |((counted b q x₀ B R).card:ℝ) * ((q:ℝ)^m * kernelCovolume U b) - volume.real R| ≤
      2 * (I.card:ℝ) * slabConstant m * width b q * (B + width b q)^(m-1) := by
  let S := I ×ˢ (univ : Finset Bool)
  let F := fun i : ι × Bool => f i.1
  let t := fun i : ι × Bool => if i.2 then c i.1 else a i.1
  have hcross (x : space b) (hx : x ∈ R) (y : space b) (hy : y ∉ R) :
      ∃ i ∈ S, F i ≠ 0 ∧ crosses (t i) (F i x) (F i y) := by
    have hbad : ¬∀ i ∈ I, f i y ∈ J i := fun h => hy ((hregion y).mpr h)
    push Not at hbad
    obtain ⟨i,hi,hout⟩ := hbad
    have hin := (hregion x).mp hx i hi
    have hf : f i ≠ 0 := by
      intro he
      rw [he] at hin hout
      exact hout hin
    rcases interval_cross (hJ i hi) hin hout with h | h
    · exact ⟨(i,false),mem_product.mpr ⟨hi,mem_univ _⟩,hf,h⟩
    · exact ⟨(i,true),mem_product.mpr ⟨hi,mem_univ _⟩,hf,h⟩
  have hs : (S.card:ℝ) = 2*(I.card:ℝ) := by simp [S,mul_comm]
  rw [←hs]
  exact count_boundary_error b hq x₀ B hB R S F t hcross hR

end Kernel

end
end MaynardKernelBoundary
