import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageSupport
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.ChangeOfVariables
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.TriangleBudget

section PartPriceLIntegral

open MeasureTheory Set Finset TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox Angle

noncomputable section

/-- Positive weights of the angular quadrature. -/
def nodeL (n : ℕ) (f : PrimeTriple → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ allTriangleIndices n, ENNReal.ofReal (trianglePolyMass n i / 6) * f i

theorem triangleWeight_nonneg (n : ℕ) (i : PrimeTriple) :
    0 ≤ trianglePolyMass n i / 6 :=
  div_nonneg (div_nonneg (cost_nonneg n i) (sq_nonneg _)) (by norm_num)

theorem nodeL_real {n : ℕ} {f : PrimeTriple → ℝ}
    (hf : ∀ i ∈ allTriangleIndices n, 0 ≤ f i) :
    nodeL n (fun i => ENNReal.ofReal (f i)) = ENNReal.ofReal (gridMass n f) := by
  unfold gridMass nodeL
  rw [Finset.sum_div,ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (triangleWeight_nonneg n i)]
    congr 1
    ring
  intro i hi
  have h := triangleWeight_nonneg n i
  rw [mul_div_assoc]
  exact mul_nonneg (hf i hi) h

theorem nodeL_const (n : ℕ) (c : ℝ≥0∞) :
    nodeL n (fun _ => c) = ENNReal.ofReal (gridMass n (fun _ => 1)) * c := by
  rw [← nodeL_real (fun _ _ => zero_le_one)]
  simp [nodeL,Finset.sum_mul]

theorem nodeL_add (n : ℕ) (f g : PrimeTriple → ℝ≥0∞) :
    nodeL n (fun i => f i+g i) = nodeL n f + nodeL n g := by
  simp only [nodeL,mul_add,Finset.sum_add_distrib]

theorem nodeL_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → PrimeTriple → ℝ≥0∞) :
    nodeL n (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, nodeL n (f j) := by
  simp only [nodeL,Finset.mul_sum]
  exact Finset.sum_comm

theorem nodeL_mono {n : ℕ} {f g : PrimeTriple → ℝ≥0∞}
    (h : ∀ i ∈ allTriangleIndices n, f i ≤ g i) :
    nodeL n f ≤ nodeL n g :=
  Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) zero_le)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem nodeL_lintegral (n : ℕ) (μ : Measure Ω) (f : PrimeTriple → Ω → ℝ≥0∞)
    (h : ∀ i, Measurable (f i)) :
    nodeL n (fun i => ∫⁻ y, f i y ∂μ) = ∫⁻ y, nodeL n (fun i => f i y) ∂μ := by
  simp only [nodeL]
  rw [lintegral_finsetSum _ (f := fun i y => ENNReal.ofReal (trianglePolyMass n i / 6) * f i y)
    (fun i _ => measurable_const.mul (h i))]
  exact Finset.sum_congr rfl (fun i _ => (lintegral_const_mul _ (h i)).symm)

theorem positive_integral_le (μ : Measure Ω) (f : Ω → ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases h : Integrable f μ
  · have hm := integral_mono h h.pos_part (fun x => le_max_left (f x) 0)
    refine (ENNReal.ofReal_le_ofReal hm).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal h.pos_part
      (Filter.Eventually.of_forall fun x => le_max_right (f x) 0)]
    exact lintegral_mono fun x => by simp
  simp [integral_undef h]

theorem gridMass_mono {n : ℕ} {f g : PrimeTriple → ℝ}
    (h : ∀ i ∈ allTriangleIndices n, f i ≤ g i) :
    gridMass n f ≤ gridMass n g := by
  unfold gridMass
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (h i hi) (div_nonneg (cost_nonneg n i) (sq_nonneg _))) (by norm_num)

theorem gridMass_nonneg {n : ℕ} {f : PrimeTriple → ℝ}
    (h : ∀ i ∈ allTriangleIndices n, 0 ≤ f i) :
    0 ≤ gridMass n f := by
  simpa [gridMass] using gridMass_mono (n:=n) (f:=fun _ => 0) (g:=f) h

theorem gridMass_const_mul (n : ℕ) (c : ℝ) (f : PrimeTriple → ℝ) :
    gridMass n (fun i => c * f i) = c * gridMass n f := by
  simp only [gridMass, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem measurable_lint {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : Ω → X → ℝ≥0∞} (h : Measurable (fun y : Ω × X => f y.1 y.2)) :
    Measurable (fun i => ∫⁻ x, f i x ∂μ) :=
  Measurable.lintegral_prod_right (f := f) h

end
end Tri.Price

end PartPriceLIntegral

section PartPriceStageAtom

open MeasureTheory Set Finset TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox Angle

noncomputable section

def stageFactor (j : ℕ) (r : Point) : ℝ :=
  uWeight j r.u * vDensity j r.v / (level r-r.p)^2

def stageAtom (n j : ℕ) (r : Point) (d : ℝ) (i : PrimeTriple) : ℝ≥0∞ :=
  ENNReal.ofReal (stageFactor j r * (stripKernel r.p d * eventFlag n j r d i))

def stageAverage (n j : ℕ) (r : Point) (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (stageFactor j r * (stripKernel r.p d * gridMass n (eventFlag n j r d)))

def fullDensity (n j : ℕ) (r : Point) : ℝ≥0∞ :=
  ENNReal.ofReal (stageFactor j r * inner n j r)

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {k p u v d : Ω → ℝ}

theorem measurableFactor (j : ℕ) (hk : Measurable k)
    (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun i => stageFactor j ⟨k i,p i,u i,v i⟩) := by
  have hL : Measurable (fun i => (5/8-k i-p i)^2) := by fun_prop
  exact (((measurableUWeight j).comp hu).mul ((measurableVDensity j).comp hv)).div hL

theorem measurableAtom (n j : ℕ) (i : PrimeTriple) (hk : Measurable k)
    (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) (hd : Measurable d) :
    Measurable (fun y => stageAtom n j ⟨k y,p y,u y,v y⟩ (d y) i) := by
  have h : Measurable (fun y => stripKernel (p y) (d y)) := by unfold stripKernel; fun_prop
  exact ((measurableFactor j hk hp hu hv).mul
    (h.mul (measurableFlag n j i hk hp hu hv hd))).ennreal_ofReal

theorem measurableAverage (n j : ℕ) (hk : Measurable k)
    (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) (hd : Measurable d) :
    Measurable (fun y => stageAverage n j ⟨k y,p y,u y,v y⟩ (d y)) := by
  have h : Measurable (fun y => stripKernel (p y) (d y)) := by unfold stripKernel; fun_prop
  exact ((measurableFactor j hk hp hu hv).mul
    (h.mul (measurableGrid n j hk hp hu hv hd))).ennreal_ofReal

theorem measurableFull (n j : ℕ) (hk : Measurable k)
    (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun y => fullDensity n j ⟨k y,p y,u y,v y⟩) :=
  ((measurableFactor j hk hp hu hv).mul (measurable_inner n j hk hp hu hv)).ennreal_ofReal

end Measurable

variable {X : ℝ × ℝ} {u v : ℝ}

theorem stageLo_bounds (j : ℕ) : 1/14 ≤ stageLo j ∧ stageLo j ≤ 1/3 := by
  unfold stageLo
  split <;> norm_num

theorem stageFactor_nonneg (j : ℕ) (hu : u ∈ Icc (1/1000:ℝ) (1/3))
    (hv : v ∈ Icc (0:ℝ) 1) (k p : ℝ) :
    0 ≤ stageFactor j ⟨k,p,u,v⟩ := by
  have hm := uWeight_nonneg j (show 0<u by linarith [hu.1]) hu.2
  have he : 0 ≤ vDensity j v := by unfold vDensity; split <;> linarith [hv.1]
  exact div_nonneg (mul_nonneg hm he) (sq_nonneg _)

theorem delta_lower (hX : X ∈ priceDomain) : 13/84 ≤ 5/8-X.1-X.2 := by
  linarith [hX.1.2,hX.2.2]

theorem physical_third_lower (hX : X ∈ priceDomain) (hu : u ∈ Icc (1/1000:ℝ) (1/3))
    (v : ℝ) : 1/10000 ≤ third ⟨X.1,X.2,u,v⟩ := by
  have hδ := delta_lower hX
  exact le_trans (by norm_num) (mul_le_mul hu.1 hδ (by norm_num) (by linarith [hu.1]))

theorem nodeL_atom (n j : ℕ) (hX : X ∈ priceDomain)
    (hu : u ∈ Icc (1/1000:ℝ) (1/3)) (hv : v ∈ Icc (0:ℝ) 1) (d : ℝ) :
    nodeL n (stageAtom n j ⟨X.1,X.2,u,v⟩ d) = stageAverage n j ⟨X.1,X.2,u,v⟩ d := by
  let r : Point := ⟨X.1,X.2,u,v⟩
  have hpos : ∀ i ∈ allTriangleIndices n,
      0 ≤ stageFactor j r * (stripKernel r.p d * eventFlag n j r d i) := by
    intro i _
    refine mul_nonneg (stageFactor_nonneg j hu hv _ _) ?_
    unfold eventFlag
    split
    · rename_i he
      have hk := stripKernel_bound (by norm_num : (0:ℝ) < 1/10000) he.1
        ((physical_third_lower hX hu v).trans he.2.2.1)
      exact mul_nonneg hk.1 zero_le_one
    rw [mul_zero]
  exact (nodeL_real hpos).trans (by rw [gridMass_const_mul,gridMass_const_mul]; rfl)

theorem grid_integrable (n j : ℕ) (hX : X ∈ priceDomain)
    (hu : u ∈ Icc (1/1000:ℝ) (1/3)) (v : ℝ) :
    let r : Point := ⟨X.1,X.2,u,v⟩
    let f := fun d => stripKernel r.p d * gridMass n (eventFlag n j r d)
    IntegrableOn f (Icc (0:ℝ) (5/24)) ∧ 0 ≤ f := by
  intro r f
  have hc : 0 ≤ gridMass n (fun _ => 1) := gridMass_nonneg fun _ _ => zero_le_one
  have hb (d : ℝ) : 0 ≤ f d ∧ f d ≤ 100000000 * gridMass n (fun _ => 1) := by
    unfold f
    by_cases he : gridMass n (eventFlag n j r d) = 0
    · rw [he,mul_zero]
      exact ⟨le_rfl,by positivity⟩
    obtain ⟨hd,_,hy⟩ := eventFlag_support he
    have hk := stripKernel_bound (by norm_num : (0:ℝ) < 1/10000) hd
      ((physical_third_lower hX hu v).trans hy)
    have hm := eventFlag_mass_nonneg n j r d
    exact ⟨mul_nonneg hk.1 hm,mul_le_mul (hk.2.trans (by norm_num))
      (gridMass_mono (fun i _ => by unfold eventFlag; split <;> norm_num)) hm (by norm_num)⟩
  have hs : Measurable (fun d => stripKernel r.p d) := by unfold stripKernel; fun_prop
  have hg : Measurable (fun d => gridMass n (eventFlag n j r d)) :=
    measurableGrid _ _ measurable_const measurable_const measurable_const measurable_const measurable_id
  exact ⟨LayerPolicy.change_integrable (hs.mul hg) (fun d _ => by
    rw [abs_of_nonneg (hb d).1]; exact (hb d).2),fun d => (hb d).1⟩

theorem average_integral (n j : ℕ) (hX : X ∈ priceDomain)
    (hu : u ∈ Icc (1/1000:ℝ) (1/3)) (hv : v ∈ Icc (0:ℝ) 1) :
    (∫⁻ d in Icc (0:ℝ) (5/24), stageAverage n j ⟨X.1,X.2,u,v⟩ d) =
      fullDensity n j ⟨X.1,X.2,u,v⟩ := by
  let r : Point := ⟨X.1,X.2,u,v⟩
  obtain ⟨hi,h₀⟩ := grid_integrable n j hX hu v
  have hpos := stageFactor_nonneg j hu hv X.1 X.2
  change (∫⁻ d in Icc (0:ℝ) (5/24), ENNReal.ofReal (stageFactor j r *
    (stripKernel r.p d * gridMass n (eventFlag n j r d)))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (Filter.Eventually.of_forall fun d => mul_nonneg hpos (h₀ d)), integral_const_mul]
  rfl

end
end Tri.Price

end PartPriceStageAtom

section PartPriceStageTonelli

open MeasureTheory Set TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox Angle

noncomputable section

def sourceAtom (n : ℕ) (i : PrimeTriple) (x : ℝ × ℝ) (u d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (LayerPolicy.continuousRaw (nodeExponent n i.1) (nodeExponent n i.2.1)
    (nodeExponent n i.2.2) x.1 x.2 d u)

def sourceGrid (n : ℕ) (x : ℝ × ℝ) (u d : ℝ) : ℝ≥0∞ :=
  nodeL n (fun i => sourceAtom n i x u d)

def stageSlice (n j : ℕ) (x : ℝ × ℝ) (u d : ℝ) : ℝ≥0∞ :=
  if stageLo j ≤ u then
    ∫⁻ v in Icc (0:ℝ) 1, stageAverage n j ⟨x.1,x.2,u,v⟩ d
  else 0

def smallSlice (n : ℕ) (x : ℝ × ℝ) (u d : ℝ) : ℝ≥0∞ :=
  if u ≤ 1/14 then ENNReal.ofReal (gridMass n (fun _ => 1)) * tailDensity x.1 x.2 u d
  else 0

def fullTotal (n j : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in priceDomain, ∫⁻ u in Icc (stageLo j) (1/3),
    ∫⁻ v in Icc (0:ℝ) 1, fullDensity n j ⟨x.1,x.2,u,v⟩

def SourceBound : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ i ∈ allTriangleIndices n, ∀ x ∈ priceDomain,
    ∀ u ∈ Icc (1/1000:ℝ) (1/3), ∀ d ∈ Icc (0:ℝ) (5/24),
    sourceAtom n i x u d ≤ (if u ≤ 1/14 then tailDensity x.1 x.2 u d else 0) +
      ∑ j ∈ Finset.range 4, if stageLo j ≤ u then
        ∫⁻ v in Icc (0:ℝ) 1, stageAtom n j ⟨x.1,x.2,u,v⟩ d i
      else 0

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω] {x : Ω → ℝ × ℝ} {u d : Ω → ℝ}

theorem measurableSourceAtom (n : ℕ) (i : PrimeTriple) (hx : Measurable x)
    (hu : Measurable u) (hd : Measurable d) :
    Measurable (fun y => sourceAtom n i (x y) (u y) (d y)) :=
  ((LayerPolicy.continuousRaw_measurable _ _ _).comp
    (hx.fst.prodMk (hx.snd.prodMk (hd.prodMk hu)))).ennreal_ofReal

theorem measurableStageSlice (n j : ℕ) (hx : Measurable x)
    (hu : Measurable u) (hd : Measurable d) :
    Measurable (fun y => stageSlice n j (x y) (u y) (d y)) := by
  unfold stageSlice
  refine Measurable.ite (measurableSet_le measurable_const hu) (measurable_lint ?_)
    measurable_const
  exact measurableAverage n j (hx.fst.comp measurable_fst) (hx.snd.comp measurable_fst)
    (hu.comp measurable_fst) measurable_snd (hd.comp measurable_fst)

theorem measurableSmallSlice (n : ℕ) (hx : Measurable x)
    (hu : Measurable u) (hd : Measurable d) :
    Measurable (fun y => smallSlice n (x y) (u y) (d y)) :=
  Measurable.ite (measurableSet_le hu measurable_const)
    (measurable_const.mul (measurable_tailDensity hx.fst hx.snd hu hd)) measurable_const

end Measurable

variable {n : ℕ} {x : ℝ × ℝ} {u d : ℝ}

theorem SourceBound.grid (h : SourceBound) (hn : 0 < n)
    (hx : x ∈ priceDomain) (hu : u ∈ Icc (1/1000:ℝ) (1/3)) (hd : d ∈ Icc (0:ℝ) (5/24)) :
    sourceGrid n x u d ≤ smallSlice n x u d + ∑ j ∈ Finset.range 4, stageSlice n j x u d := by
  refine (nodeL_mono (fun i hi => h n hn i hi x hx u hu d hd)).trans ?_
  rw [nodeL_add,nodeL_const,nodeL_sum _ _ (fun j i => if stageLo j ≤ u then
    ∫⁻ v in Icc (0:ℝ) 1, stageAtom n j ⟨x.1,x.2,u,v⟩ d i else 0)]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · unfold smallSlice
    split <;> simp
  by_cases he : stageLo j ≤ u
  · simp only [stageSlice,he,ite_true]
    rw [nodeL_lintegral n _ (fun i v => stageAtom n j ⟨x.1,x.2,u,v⟩ d i)
      (fun i => measurableAtom n j i measurable_const measurable_const measurable_const
        measurable_id measurable_const)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact (nodeL_atom n j hx hu hv d).le
  simp [he,stageSlice,nodeL]

theorem stageSlice_integral (n j : ℕ) (hx : x ∈ priceDomain)
    (hu : u ∈ Icc (1/1000:ℝ) (1/3)) :
    (∫⁻ d in Icc (0:ℝ) (5/24), stageSlice n j x u d) =
    (Ici (stageLo j)).indicator
      (fun z => ∫⁻ v in Icc (0:ℝ) 1, fullDensity n j ⟨x.1,x.2,z,v⟩) u := by
  by_cases h : stageLo j ≤ u
  · rw [Set.indicator_of_mem (mem_Ici.mpr h)]
    simp only [stageSlice,h,ite_true]
    rw [lintegral_lintegral_swap (by
      exact (measurableAverage n j (measurable_const (a:=x.1))
        (measurable_const (a:=x.2)) (measurable_const (a:=u)) measurable_snd
        measurable_fst).aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact average_integral n j hx hu hv
  simp [stageSlice,h,Set.indicator]

theorem stageSlice_total (n j : ℕ) :
    (∫⁻ x in priceDomain, ∫⁻ u in Icc (1/1000:ℝ) (1/3),
      ∫⁻ d in Icc (0:ℝ) (5/24), stageSlice n j x u d) = fullTotal n j := by
  unfold fullTotal
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
  have hi : Ici (stageLo j) ∩ Icc (1/1000:ℝ) (1/3) = Icc (stageLo j) (1/3) := by
    ext t
    simp only [mem_inter_iff,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith [(stageLo_bounds j).1,h.1],h.2⟩⟩
  calc
    _ = ∫⁻ u in Icc (1/1000:ℝ) (1/3), (Ici (stageLo j)).indicator
        (fun z => ∫⁻ v in Icc (0:ℝ) 1, fullDensity n j ⟨x.1,x.2,z,v⟩) u := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact stageSlice_integral n j hx hu
    _ = _ := by rw [lintegral_indicator measurableSet_Ici,Measure.restrict_restrict
      measurableSet_Ici,hi]

theorem smallSlice_total (n : ℕ) :
    (∫⁻ x in priceDomain, ∫⁻ u in Icc (1/1000:ℝ) (1/3),
      ∫⁻ d in Icc (0:ℝ) (5/24), smallSlice n x u d) =
      ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) := by
  unfold smallTail
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  let f := fun u => ∫⁻ d in Icc (0:ℝ) (5/24), tailDensity x.1 x.2 u d
  let C := ENNReal.ofReal (gridMass n (fun _ => 1))
  have hi : Iic (1/14:ℝ) ∩ Icc (1/1000:ℝ) (1/3) = Icc (1/1000:ℝ) (1/14) := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,by linarith [h.2]⟩⟩
  calc
    _ = ∫⁻ u in Icc (1/1000:ℝ) (1/3), (Iic (1/14:ℝ)).indicator (fun z => C*f z) u := by
      apply lintegral_congr
      intro u
      by_cases h : u ≤ 1/14
      · rw [Set.indicator_of_mem (mem_Iic.mpr h)]
        simp only [smallSlice,h,ite_true]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      simp only [Set.indicator,smallSlice,mem_Iic,h,ite_false,lintegral_zero]
    _ = _ := by rw [lintegral_indicator measurableSet_Iic,Measure.restrict_restrict
        measurableSet_Iic,hi,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end
end Tri.Price

end PartPriceStageTonelli

section PartPriceRawGrid

open MeasureTheory Set TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price

noncomputable section

private theorem sourceAtom_total (n : ℕ) (i : PrimeTriple) :
    ENNReal.ofReal (LayerPolicy.continuousNodeSurcharge n i) ≤
      ∫⁻ x in priceDomain, ∫⁻ u in Icc (1/1000:ℝ) (1/3),
        ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i x u d := by
  let g := fun k p d u => LayerPolicy.continuousRaw
    (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2) k p d u
  let h := fun x : ℝ × ℝ => ∫⁻ u in Icc (1/1000:ℝ) (1/3),
    ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i x u d
  have hh : Measurable h := measurable_lint (measurable_lint
    (measurableSourceAtom n i (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd))
  have hdom : (volume : Measure (ℝ × ℝ)).restrict priceDomain =
      (volume.restrict (Icc (0:ℝ) (3/56))).prod (volume.restrict (Icc (0:ℝ) (5/12))) :=
    (Measure.prod_restrict _ _).symm
  rw [LayerPolicy.continuousNodeSurcharge,LayerPolicy.continuousSurcharge_eq,
    hdom,lintegral_prod h hh.aemeasurable]
  refine (positive_integral_le _ _).trans (lintegral_mono fun k => ?_)
  refine (positive_integral_le _ _).trans (lintegral_mono fun p => ?_)
  change ENNReal.ofReal (∫ d in Icc (0:ℝ) (5/24),
    ∫ u in Icc (1/1000:ℝ) (1/3), g k p d u) ≤
      ∫⁻ u in Icc (1/1000:ℝ) (1/3),
        ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i (k,p) u d
  rw [lintegral_lintegral_swap ((measurableSourceAtom n i
    (measurable_const (a:=(k,p))) measurable_fst measurable_snd).aemeasurable)]
  exact (positive_integral_le _ _).trans (lintegral_mono fun d => positive_integral_le _ _)

private theorem charge_eq_nodeL (n : ℕ) :
    ENNReal.ofReal (LayerPolicy.continuousChargeSum n) =
      nodeL n (fun i => ENNReal.ofReal (LayerPolicy.continuousNodeSurcharge n i)) := by
  have h := nodeL_real (n:=n)
    (f:=fun i => max 0 (LayerPolicy.continuousNodeSurcharge n i))
    (fun _ _ => le_max_left _ _)
  simpa only [LayerPolicy.continuousChargeSum,gridMass,ENNReal.ofReal_max,ENNReal.ofReal_zero,
    zero_le,max_eq_right] using h.symm


private theorem sourceAtom_U (n : ℕ) (i : PrimeTriple) (x : ℝ × ℝ) :
    Measurable (fun u => ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i x u d) :=
  measurable_lint (measurableSourceAtom n i measurable_const measurable_fst measurable_snd)

private theorem sourceAtom_X (n : ℕ) (i : PrimeTriple) :
    Measurable (fun x => ∫⁻ u in Icc (1/1000:ℝ) (1/3),
      ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i x u d) :=
  measurable_lint (measurable_lint (measurableSourceAtom n i
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd))

private theorem nodeL_source_UD (n : ℕ) (x : ℝ × ℝ) :
    nodeL n (fun i => ∫⁻ u in Icc (1/1000:ℝ) (1/3),
      ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i x u d) ≤
    ∫⁻ u in Icc (1/1000:ℝ) (1/3), ∫⁻ d in Icc (0:ℝ) (5/24), sourceGrid n x u d := by
  refine (nodeL_lintegral n (volume.restrict (Icc (1/1000:ℝ) (1/3)))
    (fun i u => ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i x u d)
    (fun i => sourceAtom_U n i x)).le.trans (lintegral_mono fun u => ?_)
  exact (nodeL_lintegral n (volume.restrict (Icc (0:ℝ) (5/24))) (fun i d => sourceAtom n i x u d)
    (fun i => measurableSourceAtom n i measurable_const measurable_const measurable_id)).le

theorem continuous_raw_grid (n : ℕ) :
    ENNReal.ofReal (LayerPolicy.continuousChargeSum n) ≤
      ∫⁻ x in priceDomain, ∫⁻ u in Icc (1/1000:ℝ) (1/3),
        ∫⁻ d in Icc (0:ℝ) (5/24), sourceGrid n x u d := by
  rw [charge_eq_nodeL]
  refine (nodeL_mono (fun i _ => sourceAtom_total n i)).trans ?_
  exact (nodeL_lintegral n (volume.restrict priceDomain)
    (fun i x => ∫⁻ u in Icc (1/1000:ℝ) (1/3), ∫⁻ d in Icc (0:ℝ) (5/24), sourceAtom n i x u d)
    (sourceAtom_X n)).le.trans (lintegral_mono (nodeL_source_UD n))

end
end Tri.Price

end PartPriceRawGrid

section PartPriceStageTotals

open MeasureTheory Set TripleSwitch BuchstabSwitching
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox

noncomputable section

private theorem lint_rows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → ℝ≥0∞} {R : ℕ → Ω → ℝ≥0∞}
    (hR : ∀ j, Measurable (R j))
    (h : ∀ᵐ x ∂μ, F x ≤ G x + ∑ j ∈ Finset.range 4, R j x) :
    (∫⁻ x, F x ∂μ) ≤ (∫⁻ x, G x ∂μ) + ∑ j ∈ Finset.range 4, ∫⁻ x, R j x ∂μ := by
  rw [← lintegral_finsetSum (f:=R) _ (fun i _ => hR i),
    ← lintegral_add_right _ (Finset.measurable_fun_sum _ (fun j _ => hR j))]
  exact lintegral_mono_ae h

theorem SourceBound.total (h : SourceBound) (n : ℕ) (hn : 0 < n) :
    (∫⁻ x in priceDomain, ∫⁻ u in Icc (1/1000:ℝ) (1/3),
      ∫⁻ d in Icc (0:ℝ) (5/24), sourceGrid n x u d) ≤
      ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
        ∑ j ∈ Finset.range 4, fullTotal n j := by
  rw [← smallSlice_total]
  simp_rw [← stageSlice_total]
  refine lint_rows (R:=fun j x => ∫⁻ u in Icc (1/1000:ℝ) (1/3),
      ∫⁻ d in Icc (0:ℝ) (5/24), stageSlice n j x u d) ?_ ?_
  · exact fun j => measurable_lint (measurable_lint (measurableStageSlice n j
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd))
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
  refine lint_rows (R:=fun j u => ∫⁻ d in Icc (0:ℝ) (5/24), stageSlice n j x u d) ?_ ?_
  · exact fun j => measurable_lint (measurableStageSlice n j measurable_const
      measurable_fst measurable_snd)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  refine lint_rows (R:=fun j d => stageSlice n j x u d)
    (fun j => measurableStageSlice n j measurable_const measurable_const measurable_id) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
  exact h.grid hn hx hu hd

private theorem row_weight_bound (j : ℕ) {u : ℝ} (hu : u ∈ Icc (stageLo j) (1/3)) :
    uWeight j u ≤ 6000 := by
  have hu₁ : 1/14 ≤ u := (stageLo_bounds j).1.trans hu.1
  have hu₀ : 0 < u := by linarith
  have hs : 2 ≤ 1/u-1 := by
    have := (le_div_iff₀ hu₀).mpr (show 3*u ≤ 1 by linarith [hu.2])
    linarith
  have hm : marginalSlope (1/u-1) ≤ 2 := by
    have hf := (le_abs_self _).trans (profile_F_bound (show 1 ≤ 1/u-1-1 by linarith))
    rw [marginalSlope,div_le_iff₀ (by linarith)]
    linarith [buchstabf_nonneg (by norm_num : (0:ℝ) ≤ 2) (1/u-1)]
  have hM : marginalU u ≤ 6000 :=
    (div_le_div₀ (by norm_num) hm (by norm_num : (0:ℝ) < (1/14)^3)
      (pow_le_pow_left₀ (by norm_num) hu₁ 3)).trans (by norm_num)
  have h₁ : 0 ≤ fourthJHigh u := uWeight_nonneg 1 hu₀ hu.2
  have h₂ : 0 ≤ fourthJLow u := uWeight_nonneg 2 hu₀ hu.2
  have h₃ : 0 ≤ marginalU u - fourthJHigh u - fourthJLow u := uWeight_nonneg 3 hu₀ hu.2
  match j with
  | 0 => change fourthJHigh u + fourthJLow u ≤ 6000; linarith
  | 1 => change fourthJHigh u ≤ 6000; linarith
  | 2 => change fourthJLow u ≤ 6000; linarith
  | 3 => change marginalU u - fourthJHigh u - fourthJLow u ≤ 6000; linarith
  | _+4 => norm_num [uWeight]

theorem fullDensity_bound (n j : ℕ) {x : ℝ × ℝ} {u v : ℝ}
    (hx : x ∈ priceDomain) (hu : u ∈ Icc (stageLo j) (1/3)) (hv : v ∈ Icc (0:ℝ) 1) :
    fullDensity n j ⟨x.1,x.2,u,v⟩ ≤ stageDensity n j ⟨x.1,x.2,u,v⟩ +
      ENNReal.ofReal (1000000*uniformError n) := by
  let r : Point := ⟨x.1,x.2,u,v⟩
  have hu₁ : 1/1000 ≤ u := le_trans (by norm_num) ((stageLo_bounds j).1.trans hu.1)
  have hm : 0 ≤ stageFactor j r := stageFactor_nonneg j ⟨hu₁,hu.2⟩ hv x.1 x.2
  have hδ : 13/84 ≤ level r-r.p := delta_lower hx
  have hv₀ : 0 ≤ vDensity j v := by unfold vDensity; split <;> linarith [hv.1]
  have hv₁ : vDensity j v ≤ 2 := by unfold vDensity; split <;> linarith [hv.2]
  have ha : stageFactor j r ≤ 1000000 := by
    have h := mul_le_mul (row_weight_bound j hu) hv₁ hv₀ (by norm_num)
    exact (div_le_div₀ (by norm_num) h (by norm_num : (0:ℝ)<(13/84)^2)
      (pow_le_pow_left₀ (by norm_num) hδ 2)).trans (by norm_num)
  change ENNReal.ofReal (stageFactor j r * inner n j r) ≤
    ENNReal.ofReal (stageFactor j r * paid n j r) + _
  rw [← ENNReal.ofReal_add (mul_nonneg hm (paid_nonneg _ _ _))
    (mul_nonneg (by norm_num) (uniformError_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have he : inner n j r - uniformError n ≤ paid n j r := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left he hm,
    mul_le_mul_of_nonneg_right ha (uniformError_nonneg n)]

private theorem lint_error {Ω : Type*} [MeasureSpace Ω]
    {s : Set Ω} (hs : MeasurableSet s) (hm : volume s ≤ 1)
    {f g : Ω → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ i ∈ s, f i ≤ g i + C) :
    (∫⁻ i in s, f i) ≤ (∫⁻ i in s, g i) + C := by
  calc
    _ ≤ ∫⁻ i in s, g i + C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with i hi
      exact h i hi
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const,setLIntegral_const]
      exact add_le_add le_rfl (mul_le_of_le_one_right zero_le hm)

private theorem span_one {a b : ℝ} (h : b-a ≤ 1) : volume (Icc a b) ≤ 1 := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_one.mpr h

theorem fullTotal_bound (n j : ℕ) :
    fullTotal n j ≤ stageTotal n j + ENNReal.ofReal (1000000*uniformError n) := by
  unfold fullTotal stageTotal
  have hX : volume priceDomain ≤ 1 := by
    rw [priceDomain,Measure.volume_eq_prod,Measure.prod_prod]
    exact mul_le_one' (span_one (by norm_num)) (span_one (by norm_num))
  refine lint_error (measurableSet_Icc.prod measurableSet_Icc) hX ?_
  intro x hx
  refine lint_error measurableSet_Icc (span_one (by linarith [(stageLo_bounds j).1])) ?_
  intro u hu
  exact lint_error measurableSet_Icc (span_one (by norm_num)) (fun v hv =>
    fullDensity_bound n j hx hu hv)

theorem fullTotal_sum_bound (n : ℕ) :
    (∑ j ∈ Finset.range 4, fullTotal n j) ≤
      (∑ j ∈ Finset.range 4, stageTotal n j) + ENNReal.ofReal (4000000*uniformError n) := by
  refine (Finset.sum_le_sum (fun j _ => fullTotal_bound n j)).trans ?_
  rw [Finset.sum_add_distrib,← ENNReal.ofReal_sum_of_nonneg
    (f:=fun _ => 1000000*uniformError n) (fun _ _ =>
      mul_nonneg (by norm_num) (uniformError_nonneg n))]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
  rw [show 4*(1000000*uniformError n) = 4000000*uniformError n by ring]

end
end Tri.Price

end PartPriceStageTotals
