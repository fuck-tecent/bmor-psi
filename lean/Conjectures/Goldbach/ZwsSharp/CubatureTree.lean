import Conjectures.Goldbach.ZwsSharp.CubatureZero
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: CubatureMesh, CubatureVolume, CubatureAffinity, CubatureChecks, CubatureTree. Grouped and scoped for this proof. -/
/- CubatureMesh.lean -/
section
noncomputable section
open MeasureTheory Set
open Filter hiding smul_le_smul_left
open scoped ENNReal
namespace SpectralChen.Endpoint
open Cubature

inductive CellBound (v : Vert → Triple) (b : ℝ) : Prop
  | skip (h : AffineData v) (hv : ∀ i, 0 ≤ len (v i)) (hp : ∃ i, 0 < len (v i))
      (hz : Part.Vanish .full v center) (hb : 0 ≤ b)
  | active (w : Vert → ℝ) (t u : ℝ) (h : Active v w)
      (ht : Selected .even v w t) (hu : Selected .odd v w u)
      (hb : bound v w t u ≤ b)

theorem CellBound.upper {v : Vert → Triple} {b : ℝ} (h : CellBound v b) :
    0 ≤ b ∧ (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal b := by
  cases h with
  | skip h hv hp hz hb => exact ⟨hb,by rw [skip_cell hz h hv hp]; exact bot_le⟩
  | active w t u h ht hu hb =>
    obtain ⟨hn,he⟩ := h.selected_bound ht hu
    exact ⟨hn.trans hb,he.trans (ENNReal.ofReal_le_ofReal hb)⟩

variable {ι : Type} [Fintype ι]

def Covers (v : ι → Vert → Triple) (vol : ι → ℝ) :=
  simplex3.restrict chamber = ∑ i,
    ENNReal.ofReal (vol i) • (uniform 3).map (sampleCell (v i))

theorem mesh_upper {v : ι → Vert → Triple} {vol b : ι → ℝ}
    (hm : Covers v vol) (hv : ∀ i, 0 ≤ vol i) (hc : ∀ i, CellBound (v i) (b i)) :
    high ≤ ∑ i, vol i * b i := by
  have hn (i) : 0 ≤ vol i * b i := mul_nonneg (hv i) (hc i).upper.1
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => hn i))).mp
  rw [high_sorted,show simplex3.restrict chamber = _ from hm,
    lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul (hv i)]
  exact mul_le_mul_of_nonneg_left (hc i).upper.2 (bot_le)

theorem table_of_mesh {v : ι → Vert → Triple} {vol b : ι → ℝ}
    (hm : Covers v vol) (hv : ∀ i, 0 ≤ vol i) (hc : ∀ i, CellBound (v i) (b i))
    (hh : (∑ i, vol i * b i) ≤ 0.04311362)
    (ht : third ≤ 0.08448049) (h₂ : 0.831579237 ≤ massV 1) (h₃ : 0.252419037 ≤ massV 2) :
    Table := ⟨ht,(mesh_upper hm hv hc).trans hh,h₂,h₃⟩

end SpectralChen.Endpoint
end
end


/- CubatureVolume.lean -/
section
noncomputable section
open MeasureTheory Set
open Filter hiding smul_le_smul_left
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape Endpoint

def region : Set Triple :=
  {p | p.1 ∈ Ioc (0:ℝ) 1 ∧ p.2.1 ∈ Ioc 0 (1-p.1) ∧ p.2.2 ∈ Ioc 0 (1-p.1-p.2.1)}

theorem measurable_region : MeasurableSet region := by
  simp only [region, mem_Ioc]
  repeat' first | apply MeasurableSet.inter | rw [ofPred_and]
  all_goals first | apply measurableSet_le | apply measurableSet_lt
  all_goals fun_prop

theorem volume_eq : simplex3 = volume.restrict region := by
  ext s hs
  let f := s.indicator (1 : Triple → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have hg : Measurable (region.indicator f) := hf.indicator measurable_region
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, simplex3_eq hf,
    ← lintegral_indicator measurable_region]
  change _ = ∫⁻ p, region.indicator f p ∂(volume.prod (volume.prod volume))
  rw [lintegral_prod _ hg.aemeasurable]
  simp only [simplex,pad,marks,push,seg]
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro x
  rw [lintegral_prod (fun y : ℝ × ℝ => region.indicator f (x,y)) (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem hx,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioc (0:ℝ) (1-x)
    · rw [indicator_of_mem hy,← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro z
      simp only [indicator,region,mem_ofPred,hx,hy,true_and]
    · simp only [indicator,region,mem_ofPred,hx,hy,false_and,true_and,
        ite_false,lintegral_zero]
  · simp only [indicator,region,mem_ofPred,hx,false_and,ite_false,lintegral_zero]

theorem chamber_mass : simplex3.restrict chamber univ = 1 / 36 := by
  have hu : (6:ℝ≥0∞) * simplex3 univ = 1 := by
    rw [simplex3,Measure.map_apply marks_measurable MeasurableSet.univ,preimage_univ]
    have h : uniform 3 univ = 1 := measure_univ
    simpa [uniform, Nat.factorial, smul_apply,smul_eq_mul] using h
  have hs := sorted_integral (F := fun _ => 1) measurable_const
  simp only [six,lintegral_const] at hs
  norm_num at hs
  rw [hs,← mul_assoc] at hu
  have h := congrArg (fun x : ℝ≥0∞ => (36:ℝ≥0∞)⁻¹ * x) hu
  norm_num [← mul_assoc, div_eq_mul_inv] at h ⊢
  rwa [ENNReal.inv_mul_cancel (by norm_num : (36:ℝ≥0∞) ≠ 0) (by norm_num),one_mul] at h

def coordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Triple where
  toFun y := (y 0,y 1,y 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

def sides (v : Vert → Triple) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => coordEquiv.symm (v j.castSucc - v 3) i

def linear (v : Vert → Triple) : Triple →ₗ[ℝ] Triple :=
  coordEquiv.toLinearMap.comp ((sides v).toLin'.comp coordEquiv.symm.toLinearMap)

theorem det_linear (v : Vert → Triple) : LinearMap.det (linear v) = (sides v).det :=
  (LinearMap.det_conj (sides v).toLin' coordEquiv).trans (LinearMap.det_toLin' _)

def chart (v : Vert → Triple) (p : Triple) := v 3 + linear v p

theorem measurable_chart (v : Vert → Triple) : Measurable (chart v) :=
  measurable_const.add (linear v).continuous_of_finiteDimensional.measurable

theorem sample_eq (v : Vert → Triple) :
    sampleCell v =ᵐ[uniform 3] chart v ∘ marks := by
  filter_upwards [coord_barycentric 3] with r hr
  have h := hr.total
  simp [Fin.sum_univ_succ,coord] at h
  have he : r 3 = 1-r 0-r 1-r 2 := by linarith
  have hf (p : Triple) : coordEquiv.symm p = ![p.1,p.2.1,p.2.2] := rfl
  have hg (p : Fin 3 → ℝ) : coordEquiv p = (p 0,p 1,p 2) := rfl
  ext <;> simp [sampleCell,point,blend,coord,chart,linear,marks,hf,hg,
    sides,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_succ,he] <;> ring

def cellLaw (v : Vert → Triple) :=
  ENNReal.ofReal (|(sides v).det| / 6) • (uniform 3).map (sampleCell v)

theorem law_bound {v : Vert → Triple} (h : (sides v).det ≠ 0) :
    cellLaw v ≤ volume := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let : Measure.IsAddHaarMeasure (volume : Measure Triple) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
    infer_instance
  have hm : Measurable (linear v) := (linear v).continuous_of_finiteDimensional.measurable
  have hn : LinearMap.det (linear v) ≠ 0 := by rwa [det_linear]
  have he : volume.map (chart v) = ENNReal.ofReal |(sides v).det⁻¹| • volume := by
    rw [show chart v = (fun p => v 3 + p) ∘ linear v from rfl, ← Measure.map_map (by fun_prop) hm,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ hn, det_linear,
      Measure.map_smul _ (by fun_prop),map_add_left_eq_self]
  have h₁ : (uniform 3).map (sampleCell v) = (6:ℝ≥0∞) • simplex3.map (chart v) := by
    rw [Measure.map_congr (sample_eq v),← Measure.map_map (measurable_chart v) marks_measurable,
      uniform,Measure.map_smul _ marks_measurable.aemeasurable,
      Measure.map_smul _ (measurable_chart v).aemeasurable]
    norm_num [Nat.factorial,simplex3]
  have h₂ : simplex3.map (chart v) ≤ volume.map (chart v) :=
    Measure.map_mono (by rw [volume_eq]; exact Measure.restrict_le_self) (measurable_chart v)
  rw [cellLaw,h₁,smul_smul]
  refine (smul_le_smul_left _ h₂).trans ?_
  rw [he,smul_smul,show (6:ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),abs_inv,
    show |(sides v).det| / 6 * 6 * |(sides v).det|⁻¹ = 1 by
      have hd := abs_ne_zero.mpr h
      field_simp, ENNReal.ofReal_one,one_smul]

end SpectralChen.Cubature
end
end


/- CubatureAffinity.lean -/
section
noncomputable section
namespace SpectralChen.Endpoint
open Shape Wave Cubature

def Uncut (v : Vert → Triple) (f g : Triple → ℝ) :=
  (∀ i, f (v i) ≤ g (v i)) ∨ (∀ i, g (v i) ≤ f (v i))

variable {v : Vert → Triple} {f g : Triple → ℝ}

theorem linearOn.const (c : ℝ) : linearOn v (fun _ => c) :=
  fun _ hl => (blend_const hl c).symm

theorem linearOn.sum {ι : Type} [Fintype ι] {F : ι → Triple → ℝ}
    (h : ∀ i, linearOn v (F i)) : linearOn v (fun p => ∑ i, F i p) := by
  intro l hl
  simp only [fun i => h i l hl, blend, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem linearOn.mono (hf : linearOn v f) (hg : linearOn v g)
    (h : ∀ i, f (v i) ≤ g (v i)) {l : Vert → ℝ} (hl : Barycentric l) :
    f (point v l) ≤ g (point v l) := by
  rw [hf l hl,hg l hl]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hl.nonneg i)

theorem linearOn.minimum (hf : linearOn v f) (hg : linearOn v g)
    (h : Uncut v f g) : linearOn v (fun p => min (f p) (g p)) := by
  intro l hl
  rcases h with h|h
  · simp only [min_eq_left (hf.mono hg h hl),fun i => min_eq_left (h i)]
    exact hf l hl
  · simp only [min_eq_right (hg.mono hf h hl),fun i => min_eq_right (h i)]
    exact hg l hl

theorem linearOn.maximum (hf : linearOn v f) (hg : linearOn v g)
    (h : Uncut v f g) : linearOn v (fun p => max (f p) (g p)) := by
  intro l hl
  rcases h with h|h
  · simp only [max_eq_right (hf.mono hg h hl),fun i => max_eq_right (h i)]
    exact hg l hl
  · simp only [max_eq_left (hg.mono hf h hl),fun i => max_eq_left (h i)]
    exact hf l hl

def threshold (t : ℝ) (i : Mask) (p : Triple) :=
  shifted p.1 p.2.1 p.2.2 t i

def clipped (t : ℝ) (i : Mask) (p : Triple) :=
  cut (len p) p.1 p.2.1 p.2.2 t i

theorem linearOn.optional (hf : linearOn v f) (b : Bool) :
    linearOn v (fun p => if b then f p else 0) := by
  cases b
  · exact linearOn.const 0
  · exact hf

theorem linear_threshold (t : ℝ) (i : Mask) : linearOn v (threshold t i) := by
  have h₁ : linearOn v (fun p => p.1) := fun _ _ => rfl
  have h₂ : linearOn v (fun p => p.2.1) := fun _ _ => rfl
  have h₃ : linearOn v (fun p => p.2.2) := fun _ _ => rfl
  exact (((linearOn.const t).sub (h₁.optional i.1)).sub
    (h₂.optional i.2.1)).sub (h₃.optional i.2.2)

def cutsChecked (v : Vert → Triple) (t : ℝ) :=
  ∀ i, Uncut v (threshold t i) (fun _ => 0) ∧
    Uncut v len (fun p => max (threshold t i p) 0)

def pairChecked (v : Vert → Triple) (t u : ℝ) :=
  ∀ i j, Uncut v (clipped t i) (clipped u j) ∧
    Uncut v (fun p => clipped t i p + clipped u j p - len p) (fun _ => 0)

theorem linear_length : linearOn v len := fun _ hl => point_residual v hl

theorem cutsChecked.linear {t : ℝ} (h : cutsChecked v t) (i : Mask) :
    linearOn v (clipped t i) :=
  linear_length.minimum ((linear_threshold t i).maximum (linearOn.const 0) (h i).1) (h i).2

theorem cutsChecked.mass {t : ℝ} (h : cutsChecked v t) : linearOn v (m t) :=
  linearOn.sum fun i => (h.linear i).scale (weight i)

theorem pairChecked.data {t u : ℝ} (h : pairChecked v t u)
    (ht : cutsChecked v t) (hu : cutsChecked v u) :
    linearOn v (G t u) ∧ linearOn v (R t u) := by
  constructor
  · exact linearOn.sum fun i => linearOn.sum fun j =>
      ((ht.linear i).minimum (hu.linear j) (h i j).1).scale (weight i * weight j)
  · exact linearOn.sum fun i => linearOn.sum fun j =>
      ((((ht.linear i).add (hu.linear j)).sub linear_length).maximum
        (linearOn.const 0) (h i j).2).scale (weight i * weight j)

structure VertexChecks (v : Vert → Triple) : Prop where
  aCuts : cutsChecked v a
  bCuts : cutsChecked v b₀
  aa : pairChecked v a a
  ab : pairChecked v a b₀
  bb : pairChecked v b₀ b₀

theorem VertexChecks.affine (h : VertexChecks v) : AffineData v := by
  obtain ⟨haa,raa⟩ := h.aa.data h.aCuts h.aCuts
  obtain ⟨hab,rab⟩ := h.ab.data h.aCuts h.bCuts
  obtain ⟨hbb,rbb⟩ := h.bb.data h.bCuts h.bCuts
  exact ⟨h.aCuts.mass,h.bCuts.mass,haa,hab,hbb,raa,rab,rbb⟩

end SpectralChen.Endpoint
end
end


/- CubatureChecks.lean -/
section
namespace SpectralChen.Endpoint.Mesh
open Shape

def D : ℕ := 7680
def scale : ℕ := 1000000000000
def K : ℕ := 8192

structure P where
  x : ℕ
  y : ℕ
  z : ℕ

def P.rem (p : P) := D - (p.x + p.y + p.z)
def P.offset (p : P) (i : Mask) :=
  (if i.1 then p.x else 0) + (if i.2.1 then p.y else 0) + (if i.2.2 then p.z else 0)

def P.clip (p : P) (t : ℕ) (i : Mask) :=
  let h := t - p.offset i
  p.rem - (p.rem - h)

def alt (f : Mask → ℤ) :=
  f (false,false,false) + f (true,true,false) + f (true,false,true) + f (false,true,true) -
  (f (true,false,false) + f (false,true,false) + f (false,false,true) + f (true,true,true))

def P.M (p : P) (t : ℕ) := alt fun i => p.clip t i

def P.G (p : P) (t u : ℕ) :=
  alt fun i => alt fun j =>
    ((p.clip t i - (p.clip t i - p.clip u j) : ℕ) : ℤ)

def P.R (p : P) (t u : ℕ) :=
  alt fun i => alt fun j =>
    ((p.clip t i + p.clip u j - p.rem : ℕ) : ℤ)

def P.term (x y : ℕ) :=
  let d := (D-x)*(D-(x+y))
  (D*D*scale + (d-1)) / d

def P.w (p : P) : ℤ :=
  ↑(term p.x p.y + term p.y p.x + term p.x p.z + term p.z p.x +
    term p.y p.z + term p.z p.y)

structure T where
  a : P
  b : P
  c : P
  d : P

def T.sum (v : T) (f : P → ℤ) := f v.a + f v.b + f v.c + f v.d

def T.cent (v : T) (p : P) := p.w + v.sum P.w

def T.mass (v : T) (w : P → ℤ) (t : ℕ) := v.sum fun p => w p * p.M t
def T.length (v : T) (w : P → ℤ) := v.sum fun p => w p * p.rem
def T.cross (v : T) (w : P → ℤ) (t u : ℕ) := v.sum fun p => w p * p.G t u
def T.reflected (v : T) (w : P → ℤ) (t u : ℕ) := v.sum fun p => w p * p.R t u

def T.even (v : T) (t u : ℕ) :=
  (v.cross v.cent t u - v.reflected v.cent t u) * v.length v.cent

def T.odd (v : T) (t u : ℕ) :=
  (v.cross v.cent t u + v.reflected v.cent t u) * v.length v.cent -
    2 * v.mass v.cent t * v.mass v.cent u

def lo := D / 10
def hi := 2 * D / 5

def uTop (k : ℤ) := 3*k*(75*k*k + 225*k*K + 292*K*K)
def uBot (k : ℤ) := 750*K*K*(k+K)
def hTop (k : ℤ) := 28125*(K:ℤ)*K*(k+K)*(k+K)
def hBot (k : ℤ) := 6*k*(k+2*K)*(75*k+146*K)*(75*k+146*K)

def numer (k : ℤ) (q : ℕ → ℕ → ℤ) :=
  hTop k * (uTop k * uTop k * q lo lo + 2 * uTop k * uBot k * q lo hi +
    uBot k * uBot k * q hi hi)

def denom (k s : ℤ) := hBot k * uBot k * uBot k * 4 * s * D

def up (n d : ℤ) := -((-n) / d)

def T.cap (v : T) (k j : ℕ) :=
  up (numer k v.even) (denom k (v.length v.cent)) +
  up (numer j v.odd) (denom j (v.length v.cent))

def T.skip (v : T) (t : ℕ) :=
  let w := fun _ : P => (1:ℤ)
  v.cross w t t * v.length w = v.mass w t * v.mass w t

end SpectralChen.Endpoint.Mesh
end


/- CubatureTree.lean -/
section
namespace SpectralChen.Endpoint.Mesh

structure Plane where
  x : ℤ
  y : ℤ
  z : ℤ
  d : ℤ

def Plane.neg (f : Plane) : Plane := ⟨-f.x,-f.y,-f.z,-f.d⟩

def Plane.eval (f : Plane) (p : P) := f.x * p.x + f.y * p.y + f.z * p.z + f.d

def boundaries : List Plane :=
  [⟨1,0,0,0⟩,⟨-1,1,0,0⟩,⟨0,-1,1,0⟩,⟨-1,-1,-1,D⟩]

def T.all (v : T) (f : P → Bool) : Bool :=
  f v.a && f v.b && f v.c && f v.d

def T.fits (v : T) (f : Plane) :=
  v.all (fun p => decide (0 ≤ f.eval p)) && decide (0 < v.sum f.eval)

def T.slab (v : T) (x y z : ℤ) :=
  let f : Plane := ⟨x,y,z,0⟩
  let k := (v.sum f.eval / (4 * (lo:ℤ))) * lo
  v.all fun p => decide (k ≤ f.eval p ∧ f.eval p ≤ k + lo)

def T.aligned (v : T) :=
  v.slab 1 0 0 && v.slab 0 1 0 && v.slab 0 0 1 &&
  v.slab 1 1 0 && v.slab 1 (-1) 0 && v.slab 1 0 1 && v.slab 1 0 (-1) &&
  v.slab 0 1 1 && v.slab 0 1 (-1) &&
  v.slab 1 1 1 && v.slab 1 1 (-1) && v.slab 1 (-1) 1 && v.slab 1 (-1) (-1)

def diff (p q : P) : Plane :=
  ⟨(p.x:ℤ) - q.x,(p.y:ℤ) - q.y,(p.z:ℤ) - q.z,0⟩

def T.det (v : T) :=
  let r := diff v.a v.d
  let s := diff v.b v.d
  let t := diff v.c v.d
  (r.x * (s.y * t.z - s.z * t.y) + r.y * (s.z * t.x - s.x * t.z) +
    r.z * (s.x * t.y - s.y * t.x)).natAbs

def T.ok (v : T) (path : List Plane) (k j : ℕ) :=
  path.all v.fits && boundaries.all v.fits && v.aligned && decide (0 < v.det) &&
  if k = 0 then
    decide (v.cross (fun _ => 1) j j * v.length (fun _ => 1) =
      v.mass (fun _ => 1) j * v.mass (fun _ => 1) j ∧ (j = lo ∨ j = hi))
  else decide (0 < j) && v.all (fun p => decide (p.y + p.z < D))

def T.score (v : T) (k j : ℕ) : ℤ := if k = 0 then 0 else v.cap k j

inductive Tree
  | leaf (v : T) (k j : ℕ)
  | branch (f : Plane) (left right : Tree)

def Tree.valid (path : List Plane) : Tree → Bool
  | .leaf v k j => v.ok path k j
  | .branch f l r => l.valid (f :: path) && r.valid (f.neg :: path)

def Tree.size : Tree → ℕ
  | .leaf v _ _ => v.det
  | .branch _ l r => l.size + r.size

def Tree.charge : Tree → ℤ
  | .leaf v k j => v.det * v.score k j
  | .branch _ l r => l.charge + r.charge

def Chunk (path : List Plane) (n : ℕ) (q : ℤ) :=
  ∃ tree : Tree, tree.valid path = true ∧ tree.size = n ∧ tree.charge = q

theorem join {path : List Plane} (f : Plane) {n m : ℕ} {p q : ℤ}
    (l : Chunk (f :: path) n p) (r : Chunk (f.neg :: path) m q) :
    Chunk path (n+m) (p+q) := by
  obtain ⟨a,ha,rfl,rfl⟩ := l
  obtain ⟨b,hb,rfl,rfl⟩ := r
  exact ⟨.branch f a b, by simp [Tree.valid,ha,hb], rfl, rfl⟩

end SpectralChen.Endpoint.Mesh
end
