import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.EmberEdisonNumberTheory.PrimeGap186FromPhysicalIntegrals.TrialSieveMoments
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.ConvolutionCore
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.TruncateCore

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical ENNReal NNReal

namespace Physical186
noncomputable section

abbrev Config := FiniteMeasure ℝ

def below (c : ℕ) (X : Config) : Prop :=
  (X : Measure ℝ) (Set.Ioi ((c : ℝ) * (trialMesh : ℝ))) = 0

def capCell (cap a : ℕ) : Set Config :=
  {X | trialCellIndex X = a ∧ below cap X}

def capMass (cap a : ℕ) : ℝ :=
  trialPhysicalMeasure.real (capCell cap a)

theorem mesh_pos : 0 < (trialMesh : ℝ) :=
  Rat.cast_pos.mpr (by norm_num [trialMesh])

theorem below_mono {a b : ℕ} (hab : a ≤ b) {X : Config} (h : below a X) : below b X :=
  measure_mono_null (Set.Ioi_subset_Ioi (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hab) mesh_pos.le)) h

theorem below_min (a b : ℕ) (X : Config) :
    below (min a b) X ↔ below a X ∧ below b X := by
  refine ⟨fun h => ⟨below_mono (min_le_left _ _) h, below_mono (min_le_right _ _) h⟩, ?_⟩
  rintro ⟨ha,hb⟩
  rcases le_total a b with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem measurable_cellIndex : Measurable trialCellIndex := by
  have hm : Measurable (fun X : Config => (X.mass : ℝ)) := by
    have h : Measurable (fun X : Config => (X : Measure ℝ) Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h.ennreal_toReal
  exact (hm.div_const _).nat_floor

theorem measurable_below (cap : ℕ) : MeasurableSet {X | below cap X} :=
  measurableSet_eq_fun
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe) measurable_const

theorem measurable_capCell (cap a : ℕ) : MeasurableSet (capCell cap a) :=
  (measurable_cellIndex (measurableSet_singleton a)).inter (measurable_below cap)

theorem cellIndex_iff (X : Config) (a : ℕ) :
    trialCellIndex X = a ↔
      (X.mass : ℝ) ∈ Set.Ico ((a : ℝ) * (trialMesh : ℝ))
        (((a : ℝ) + 1) * (trialMesh : ℝ)) := by
  rw [trialCellIndex, Nat.floor_eq_iff (div_nonneg X.mass.coe_nonneg mesh_pos.le),
    le_div_iff₀ mesh_pos, div_lt_iff₀ mesh_pos]
  rfl

theorem trialFinite : IsFiniteMeasure trialPhysicalMeasure := by
  let μ := fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) k)
  have h : IsFiniteMeasure (Measure.infinitePi μ) := by
    by_cases hp : ∀ k, IsProbabilityMeasure (μ k)
    · infer_instance
    · rw [Measure.infinitePi,dite_eq_right hp]
      infer_instance
  have : IsFiniteMeasure (fragmentLaw (trialLargestCap : ℝ)) := by
    change IsFiniteMeasure (Measure.map finiteFragments (Measure.infinitePi μ))
    infer_instance
  exact Measure.smul_finite (fragmentLaw _) ENNReal.ofReal_ne_top

scoped instance : IsFiniteMeasure trialPhysicalMeasure := trialFinite

theorem capMass_nonneg (c j : ℕ) : 0 ≤ capMass c j := ENNReal.toReal_nonneg

theorem capMass_mono {c c' : ℕ} (h : c ≤ c') (a : ℕ) : capMass c a ≤ capMass c' a :=
  measureReal_mono (fun _ hX => ⟨hX.1, below_mono h hX.2⟩)

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical ENNReal

namespace Physical186
noncomputable section

variable {d n : ℕ}

abbrev Grid (n d : ℕ) := Fin d → Fin n

def coords (X : Fin d → Config) : Fin d → ℕ := fun i => trialCellIndex (X i)
def natGrid (j : Grid n d) : Fin d → ℕ := fun i => (j i).val
def total (j : Fin d → ℕ) := ∑ i, j i
def fits (c : ℕ) (X : Fin d → Config) := ∀ i, below c (X i)

theorem fits_mono {c c' : ℕ} (h : c ≤ c') {X : Fin d → Config} (hX : fits c X) :
    fits c' X := fun i => below_mono h (hX i)

theorem fits_min (a b : ℕ) (X : Fin d → Config) :
    fits (min a b) X ↔ fits a X ∧ fits b X := by
  simp only [fits, below_min, forall_and]

def box (c : ℕ) (j : Fin d → ℕ) : Set (Fin d → Config) :=
  Set.univ.pi (fun i => capCell c (j i))

theorem mem_box (c : ℕ) (j : Fin d → ℕ) (X : Fin d → Config) :
    X ∈ box c j ↔ coords X = j ∧ fits c X := by
  simp only [box, Set.mem_pi, Set.mem_univ, forall_const, capCell, Set.mem_ofPred_eq,
    forall_and, funext_iff, coords, fits]

theorem measurable_box (c : ℕ) (j : Fin d → ℕ) : MeasurableSet (box c j) :=
  MeasurableSet.univ_pi (fun _ => measurable_capCell _ _)

def productLaw (d : ℕ) := Measure.pi (fun _ : Fin d => trialPhysicalMeasure)

scoped instance : IsFiniteMeasure (productLaw d) := by
  unfold productLaw
  infer_instance

theorem box_mass (c : ℕ) (j : Fin d → ℕ) :
    (productLaw d).real (box c j) = ∏ i, capMass c (j i) := by
  simp only [productLaw, Measure.real, box, Measure.pi_pi, ENNReal.toReal_prod, capMass]

def radial (n : ℕ) (c : ℕ → ℕ) (f : (Fin d → ℕ) → ℝ) (X : Fin d → Config) : ℝ :=
  if total (coords X) < n ∧ fits (c (total (coords X))) X then f (coords X) else 0

def cellSum (n : ℕ) (c : ℕ → ℕ) (f : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ j : Grid n d, if total (natGrid j) < n then
    (∏ i, capMass (c (total (natGrid j))) (j i)) * f (natGrid j) else 0

theorem radial_repr (n : ℕ) (c : ℕ → ℕ) (f : (Fin d → ℕ) → ℝ) (X : Fin d → Config) :
    radial n c f X =
      ∑ j : Grid n d, (box (c (total (natGrid j))) (natGrid j)).indicator
        (fun _ => if total (natGrid j) < n then f (natGrid j) else 0) X := by
  by_cases ht : total (coords X) < n
  · let j : Grid n d := fun i => ⟨coords X i, lt_of_le_of_lt
      (single_le_sum (f := coords X) (fun _ _ => Nat.zero_le _) (mem_univ i)) ht⟩
    have hj : natGrid j = coords X := rfl
    rw [Fintype.sum_eq_single j, hj]
    · simp only [radial, Set.indicator, mem_box, ht, true_and, ite_true]
    · intro k hk
      apply Set.indicator_of_notMem
      intro hx
      have he : coords X = natGrid k := ((mem_box _ _ _).mp hx).1
      exact hk (funext fun i => Fin.ext (congrFun he i).symm)
  · rw [radial, ite_eq_right (by simp [ht])]
    symm
    apply sum_eq_zero
    intro j _
    by_cases h : X ∈ box (c (total (natGrid j))) (natGrid j)
    · rw [Set.indicator_of_mem h, ← ((mem_box _ _ _).mp h).1, ite_eq_right ht]
    · exact Set.indicator_of_notMem h _

theorem radial_integrable (n : ℕ) (c : ℕ → ℕ) (f : (Fin d → ℕ) → ℝ) :
    Integrable (radial n c f) (productLaw d) := by
  simp_rw [funext (radial_repr n c f)]
  apply integrable_finsetSum
  intro j _
  exact (integrable_const _).indicator (measurable_box _ _)

theorem radial_integral (n : ℕ) (c : ℕ → ℕ) (f : (Fin d → ℕ) → ℝ) :
    (∫ X, radial n c f X ∂productLaw d) = cellSum n c f := by
  simp_rw [radial_repr n c f]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (measurable_box _ _), box_mass, smul_eq_mul]
    split <;> simp [natGrid]
  · intro j _
    exact (integrable_const _).indicator (measurable_box _ _)

theorem integral_one (n : ℕ) (c : ℕ → ℕ) (f : ℕ → ℝ) :
    (∫ X, if trialCellIndex X < n ∧ below (c (trialCellIndex X)) X
      then f (trialCellIndex X) else 0 ∂trialPhysicalMeasure) =
    ∑ a ∈ range n, capMass (c a) a * f a := by
  have he (X : Config) :
      (if trialCellIndex X < n ∧ below (c (trialCellIndex X)) X
        then f (trialCellIndex X) else 0) =
      ∑ a ∈ range n, (capCell (c a) a).indicator (fun _ => f a) X := by
    by_cases h : trialCellIndex X < n
    · rw [sum_eq_single_of_mem (trialCellIndex X) (mem_range.mpr h)]
      · simp [Set.indicator,capCell,h]
      · intro b _ hb
        apply Set.indicator_of_notMem
        exact fun hX => hb hX.1.symm
    · rw [ite_eq_right (by simp [h])]
      symm
      apply sum_eq_zero
      intro b hb
      apply Set.indicator_of_notMem
      exact fun hX => h (hX.1.symm ▸ mem_range.mp hb)
  simp_rw [he]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun a _ => by
      rw [integral_indicator_const _ (measurable_capCell _ _), smul_eq_mul,capMass]
  · exact fun _ _ => (integrable_const _).indicator (measurable_capCell _ _)

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

abbrev N : ℕ := 98264

def shell (r : ℕ) : Fin 3 := if r ≤ 89196 then 0 else if r ≤ 95598 then 1 else 2
def ceiling (s : Fin 3) : ℕ := ![68225,49152,46580] s
def outerCap (r : ℕ) := ceiling (shell r)

theorem outerCap_eq (r : ℕ) :
    outerCap r = if r ≤ 89196 then 68225 else if r ≤ 95598 then 49152 else 46580 := by
  unfold outerCap shell
  split_ifs <;> rfl

def t (j : ℕ) : ℝ := trialCellMidpoint j
def g (j : ℕ) : ℝ := trialProfileValue j
def profile {d : ℕ} (j : Fin d → ℕ) : ℝ := ∏ i, g (j i)
def p (s : Fin 11) (r : ℕ) : ℝ :=
  (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
    (((r:ℝ) + 20) * (trialMesh:ℝ) - 9/10)
def ang {d : ℕ} (j : Fin d → ℕ) (σ : Multiset ℕ) : ℝ :=
  angularMonomial σ (fun i => t (j i))

def body (j : Fin 40 → ℕ) : ℝ :=
  ∑ s : Fin 11, p s (total j) * ang j (trialAngularSignature s)

def extraAng (j : Fin 39 → ℕ) (a : ℕ) (σ : Multiset ℕ) : ℝ :=
  (σ.map fun e => t a ^ e + ∑ i, t (j i) ^ e).prod

def extraBody (j : Fin 39 → ℕ) (a : ℕ) : ℝ :=
  ∑ s : Fin 11, p s (total j + a) * extraAng j a (trialAngularSignature s)

theorem outerMask_eq (X : Fin 40 → Config) :
    trialOuterMask X =
      if total (coords X) < N ∧ fits (outerCap (total (coords X))) X
      then 1 else 0 := by
  have h (r : ℕ) : r ≤ 98263 ↔ r < N := by unfold N; omega
  simp only [trialOuterMask, h, fits, outerCap_eq, below, total, coords]

theorem step_repr (X : Fin 40 → Config) :
    trialStepFunction X = radial N outerCap (fun j => profile j * body j) X := by
  rw [trialStepFunction_eq_cellExpression,outerMask_eq, radial]
  by_cases h : total (coords X) < N ∧ fits (outerCap (total (coords X))) X
  · simp only [h, true_and, ite_true, one_mul]
    simp only [profile,body,p,ang,g,t,total,coords]
  · simp only [h, ite_false, zero_mul]

theorem trialIH_eq_cells :
    trialIH = cellSum N outerCap (fun j => (profile j * body j) ^ 2) /
      trialPhysicalNormalizer := by
  have h (X : Fin 40 → Config) :
      trialStepFunction X ^ 2 = radial N outerCap (fun j => (profile j * body j) ^ 2) X := by
    rw [step_repr]
    unfold radial
    split <;> simp
  unfold trialIH
  simp_rw [h]
  rw [← radial_integral]
  rfl

variable (i : Fin 40) (X : Config) (Y : Fin 39 → Config)

theorem total_insert :
    total (coords (i.insertNth X Y)) = total (coords Y) + trialCellIndex X := by
  rw [total, Fin.sum_univ_succAbove _ i]
  simp only [coords, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact add_comm _ _

theorem profile_insert :
    profile (coords (i.insertNth X Y)) = profile (coords Y) * g (trialCellIndex X) := by
  rw [profile, Fin.prod_univ_succAbove _ i]
  simp only [coords, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact mul_comm _ _

theorem fits_insert (c : ℕ) :
    fits c (i.insertNth X Y) ↔ below c X ∧ fits c Y := by
  rw [fits, Fin.forall_iff_succAbove i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, fits]

theorem ang_insert (σ : Multiset ℕ) :
    ang (coords (i.insertNth X Y)) σ = extraAng (coords Y) (trialCellIndex X) σ := by
  unfold ang extraAng angularMonomial
  refine congrArg (fun f : ℕ → ℝ => (σ.map f).prod) ?_
  funext e
  rw [Fin.sum_univ_succAbove _ i]
  simp only [coords, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem body_insert :
    body (coords (i.insertNth X Y)) = extraBody (coords Y) (trialCellIndex X) := by
  simp only [body, extraBody, ang_insert, total_insert]

theorem step_insert :
    trialStepFunction (i.insertNth X Y) =
      let r := total (coords Y) + trialCellIndex X
      if r < N ∧ below (outerCap r) X ∧ fits (outerCap r) Y then
        profile (coords Y) * (g (trialCellIndex X) * extraBody (coords Y) (trialCellIndex X))
      else 0 := by
  simp only [step_repr,radial,total_insert,profile_insert,body_insert,fits_insert,mul_assoc]

def erasedTerm (j : Fin 39 → ℕ) (a : ℕ) : ℝ :=
  capMass (outerCap (total j + a)) a * (g a * extraBody j a)

theorem marginal_cells :
    trialMarginal i Y = profile (coords Y) *
      ∑ a ∈ range N,
        if total (coords Y) + a < N ∧ fits (outerCap (total (coords Y) + a)) Y then
          erasedTerm (coords Y) a else 0 := by
  let c (a : ℕ) := outerCap (total (coords Y) + a)
  let f (a : ℕ) := if total (coords Y) + a < N ∧ fits (c a) Y then
    profile (coords Y) * (g a * extraBody (coords Y) a) else 0
  have h (Z : Config) : trialStepFunction (i.insertNth Z Y) =
      if trialCellIndex Z < N ∧ below (c (trialCellIndex Z)) Z
        then f (trialCellIndex Z) else 0 := by
    rw [step_insert]
    dsimp only [f,c]
    by_cases ht : total (coords Y) + trialCellIndex Z < N
    · have : trialCellIndex Z < N := (Nat.le_add_left _ _).trans_lt ht
      simp only [ht,this,true_and]
      by_cases hc : below (outerCap (total (coords Y) + trialCellIndex Z)) Z <;> simp [hc]
    · simp [ht]
  unfold trialMarginal
  simp_rw [h]
  rw [integral_one,mul_sum]
  apply sum_congr rfl
  intro a _
  dsimp only [c,f,erasedTerm]
  split <;> ring

theorem marginal_independent (i' : Fin 40) : trialMarginal i Y = trialMarginal i' Y := by
  rw [marginal_cells,marginal_cells]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

abbrev Face := Fin 39 → Config
abbrev FaceGrid := Fin 39 → ℕ

def fiber (j : FaceGrid) (s : Fin 3) : ℝ :=
  ∑ a ∈ range N, if total j + a < N ∧ shell (total j + a) = s then erasedTerm j a else 0

def flag (c : ℕ) (Y : Face) : ℝ := if fits c Y then 1 else 0

theorem marginal_reindex (i : Fin 40) (Y : Face) :
    trialMarginal i Y = profile (coords Y) *
      ∑ s : Fin 3, flag (ceiling s) Y * fiber (coords Y) s := by
  rw [marginal_cells]
  refine congrArg (profile (coords Y) * ·) ?_
  simp only [fiber,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_eq_single (shell (total (coords Y) + a))]
  · simp only [and_true, outerCap, flag]
    by_cases hr : total (coords Y) + a < N <;> simp [hr]
  · intro s _hs
    rw [ite_eq_right (fun h => _hs h.2.symm), mul_zero]

def fiberPrefix (j : FaceGrid) (s : Fin 3) : ℝ :=
  ∑ v : Fin 3, if v ≤ s then fiber j v else 0

def delta (j : FaceGrid) (s : Fin 3) :=
  profile j ^ 2 * (fiberPrefix j s ^ 2 - (fiberPrefix j s - fiber j s) ^ 2)

theorem flag_mul {c c' : ℕ} (h : c ≤ c') (Y : Face) :
    flag c Y * flag c' Y = flag c Y := by
  by_cases hf : fits c Y
  · simp [flag,hf,fits_mono h hf]
  · simp [flag,hf]

theorem flag_min (c c' : ℕ) (Y : Face) :
    flag c Y * flag c' Y = flag (min c c') Y := by
  simp only [flag,fits_min]
  split_ifs <;> simp_all

theorem three_square (x y z a b c : ℝ)
    (hx : x*x=x) (hy : y*y=y) (hz : z*z=z)
    (hyx : y*x=y) (hzx : z*x=z) (hzy : z*y=z) :
    (x*a + y*b + z*c)^2 =
      x*(a^2 - (a-a)^2) + y*((a+b)^2 - (a+b-b)^2) +
      z*((a+b+c)^2 - (a+b+c-c)^2) := by
  linear_combination a^2*hx + b^2*hy + c^2*hz + (2*a*b)*hyx + (2*a*c)*hzx + (2*b*c)*hzy

theorem marginal_square (i : Fin 40) (Y : Face) :
    trialMarginal i Y ^ 2 = ∑ s : Fin 3, flag (ceiling s) Y * delta (coords Y) s := by
  rw [marginal_reindex, mul_pow]
  have h := three_square (flag (ceiling 0) Y) (flag (ceiling 1) Y) (flag (ceiling 2) Y)
    (fiber (coords Y) 0) (fiber (coords Y) 1) (fiber (coords Y) 2)
    (flag_mul le_rfl _) (flag_mul le_rfl _) (flag_mul le_rfl _)
    (flag_mul (by decide) _) (flag_mul (by decide) _) (flag_mul (by decide) _)
  simp only [Fin.sum_univ_three,delta,fiberPrefix]
  norm_num only [show (0:Fin 3) ≤ 0 by decide, show (0:Fin 3) ≤ 1 by decide,
    show (0:Fin 3) ≤ 2 by decide, show ¬ (1:Fin 3) ≤ 0 by decide,
    show (1:Fin 3) ≤ 1 by decide, show (1:Fin 3) ≤ 2 by decide,
    show ¬ (2:Fin 3) ≤ 0 by decide, show ¬ (2:Fin 3) ≤ 1 by decide,
    show (2:Fin 3) ≤ 2 by decide,ite_true,ite_false,add_zero]
  rw [h]
  ring

def gate (n : ℕ) (c : ℕ → ℕ) (Y : Face) :=
  if total (coords Y) < n then flag (c (total (coords Y))) Y else 0

def faceExpr (b : ℕ) (c : ℕ → ℕ) (s : Fin 3) :=
  radial b (fun r => min (c r) (ceiling s)) (fun j => delta j s)

theorem gate_repr (b : ℕ) (c : ℕ → ℕ) (i : Fin 40) (Y : Face) :
    gate b c Y * trialMarginal i Y ^ 2 = ∑ s : Fin 3, faceExpr b c s Y := by
  rw [marginal_square, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← mul_assoc]
  by_cases h : total (coords Y) < b
  · simp only [gate,h,ite_true,flag_min,faceExpr,radial,true_and]
    simp only [flag]
    split <;> simp
  · simp [gate,faceExpr,radial,h]

def faceCells (b : ℕ) (c : ℕ → ℕ) : ℝ :=
  ∑ s : Fin 3, cellSum b (fun r => min (c r) (ceiling s)) (fun j => delta j s)

theorem gate_integrable (b : ℕ) (c : ℕ → ℕ) (i : Fin 40) :
    Integrable (fun Y => gate b c Y * trialMarginal i Y ^ 2) (productLaw 39) := by
  simp_rw [gate_repr]
  exact integrable_finsetSum _ (fun _ _ => radial_integrable _ _ _)

theorem gate_integral (b : ℕ) (c : ℕ → ℕ) (i : Fin 40) :
    (∫ Y, gate b c Y * trialMarginal i Y ^ 2 ∂productLaw 39) = faceCells b c := by
  simp_rw [gate_repr]
  rw [integral_finsetSum]
  swap
  · exact fun _ _ => radial_integrable _ _ _
  exact sum_congr rfl fun _ _ => radial_integral _ _ _

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

def baseCap (r : ℕ) := if r ≤ 84930 then 68225 else if r ≤ 87194 then 44781 else 35265
def enlargedCap (r : ℕ) := if r ≤ 85161 then 68225 else if r ≤ 87249 then 44976 else 35419
def fullCap (_ : ℕ) := 68225

theorem gate_eq (n : ℕ) (c : ℕ → ℕ) (Y : Face) :
    gate n c Y = if total (coords Y) < n ∧ fits (c (total (coords Y))) Y then 1 else 0 := by
  by_cases hr : total (coords Y) < n <;> simp [gate,flag,hr]

theorem gate_last (n : ℕ) (c : ℕ → ℕ) (Y : Face) :
    (if total (coords Y) ≤ n ∧ fits (c (total (coords Y))) Y then (1:ℝ) else 0) =
      gate (n+1) c Y := by
  rw [gate_eq]
  exact if_congr (and_congr (Nat.lt_succ_iff).symm Iff.rfl) rfl rfl

theorem base_mask (Y : Face) : trialBaseMask Y = gate 89525 baseCap Y := by
  unfold trialBaseMask
  rw [gate_eq]
  exact if_congr (and_congr (Nat.lt_succ_iff (n := 89524)).symm Iff.rfl) rfl rfl

theorem enlarged_mask (Y : Face) : trialEnlargedMask Y = gate 89915 enlargedCap Y := by
  unfold trialEnlargedMask
  rw [gate_eq]
  exact if_congr (and_congr (Nat.lt_succ_iff (n := 89914)).symm Iff.rfl) rfl rfl

theorem full_mask (Y : Face) : trialFullMask Y = gate N fullCap Y := by
  have he : (trialLargestCap : ℝ) = ((68225 : ℕ) : ℝ) * (trialMesh:ℝ) := by
    rw [trialLargestCap,Rat.cast_mul,Rat.cast_ofNat,Nat.cast_ofNat]
  unfold trialFullMask
  rw [he,gate_eq]
  exact if_congr (and_congr (Nat.lt_succ_iff (n := 98263)).symm Iff.rfl) rfl rfl

theorem base_cap_le (r : ℕ) : baseCap r ≤ enlargedCap r := by
  unfold baseCap enlargedCap
  split_ifs <;> omega

theorem enlarged_cap_le (r : ℕ) : enlargedCap r ≤ fullCap r := by
  unfold fullCap enlargedCap
  split_ifs <;> omega

theorem gate_mul {a b : ℕ} (hab : a ≤ b) {c c' : ℕ → ℕ} (hcc : ∀ r, c r ≤ c' r)
    (Y : Face) : gate b c' Y * gate a c Y = gate a c Y := by
  rw [mul_comm]
  by_cases h : total (coords Y) < a
  · simp only [gate,h,h.trans_le hab,ite_true,flag_mul (hcc _)]
  · simp [gate,h]

theorem integrated_difference {a b : ℕ} (hab : a ≤ b) {c c' : ℕ → ℕ} (hcc : ∀ r, c r ≤ c' r)
    (i : Fin 40) :
    (∫ Y, gate b c' Y * (1 - gate a c Y) * trialMarginal i Y ^ 2 ∂productLaw 39) =
      faceCells b c' - faceCells a c := by
  simp only [mul_sub,mul_one,gate_mul hab hcc,sub_mul]
  rw [integral_sub (gate_integrable _ _ _) (gate_integrable _ _ _),gate_integral,gate_integral]

theorem trialJ0_eq_cells :
    trialJ0 = 40 * faceCells 89525 baseCap / trialPhysicalNormalizer := by
  unfold trialJ0
  simp_rw [base_mask]
  change (∑ i : Fin 40, ∫ Y, gate 89525 baseCap Y * trialMarginal i Y ^ 2 ∂productLaw 39) / _ = _
  simp only [gate_integral, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem trialJPlus_eq_cells :
    trialJPlus = 40 * (faceCells 89915 enlargedCap - faceCells 89525 baseCap) /
      trialPhysicalNormalizer := by
  unfold trialJPlus
  simp_rw [base_mask,enlarged_mask]
  change (∑ i : Fin 40, ∫ Y, gate 89915 enlargedCap Y * (1 - gate 89525 baseCap Y) *
    trialMarginal i Y ^ 2 ∂productLaw 39) / _ = _
  simp only [integrated_difference (by decide : 89525 ≤ 89915) base_cap_le,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem trialJTail_eq_cells :
    trialJTail = 40 * (faceCells N fullCap - faceCells 89915 enlargedCap) /
      trialPhysicalNormalizer := by
  unfold trialJTail
  simp_rw [enlarged_mask,full_mask]
  change (∑ i : Fin 40, ∫ Y, gate N fullCap Y * (1 - gate 89915 enlargedCap Y) *
    trialMarginal i Y ^ 2 ∂productLaw 39) / _ = _
  simp only [integrated_difference (by decide : 89915 ≤ N) enlarged_cap_le,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem trialJLambdaH_eq_cells :
    trialJLambdaH = 40 * (
      (1 - 2479900401 / 2500000000 + 843183 / 1000000000) * faceCells 89525 baseCap +
      (2479900401 / 2500000000) * faceCells 89915 enlargedCap -
      (843183 / 1000000000) * faceCells N fullCap) / trialPhysicalNormalizer := by
  rw [trialJLambdaH,trialJ0_eq_cells,trialJPlus_eq_cells,trialJTail_eq_cells]
  ring

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section

abbrev Basis := Fin 11

theorem signature_sub :
    ∀ s : Basis, ∀ v ∈ (trialAngularSignature s).antidiagonal,
      ∃ u : Basis, v.2 = trialAngularSignature u := by
  decide +kernel

theorem signature_inj : Function.Injective trialAngularSignature := by
  decide +kernel

def splitTerm (s u : Basis) (a : ℕ) : ℝ :=
  ((trialAngularSignature s).antidiagonal.map fun v =>
    if v.2 = trialAngularSignature u then (v.1.map (fun e => t a ^ e)).prod else 0).sum

def dot {d : ℕ} (w : Basis → ℝ) (j : Fin d → ℕ) :=
  ∑ u : Basis, w u * ang j (trialAngularSignature u)

theorem extraAng_dot (j : FaceGrid) (a : ℕ) (s : Basis) :
    extraAng j a (trialAngularSignature s) = dot (fun u => splitTerm s u a) j := by
  rw [extraAng, Multiset.prod_map_add (f := fun e => t a ^ e)
    (g := fun e => ∑ i, t (j i) ^ e)]
  unfold dot splitTerm
  simp_rw [← Multiset.sum_map_mul_right]
  rw [← Multiset.sum_map_sum]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl ?_
  intro v hv
  obtain ⟨u,hu⟩ := signature_sub s v hv
  rw [Fintype.sum_eq_single u]
  · rw [hu, ite_eq_left rfl]
    rfl
  · intro k hk
    rw [ite_eq_right (show v.2 ≠ trialAngularSignature k from
      fun he => hk (signature_inj (he.symm.trans hu))),zero_mul]

def extraCoeff (r a : ℕ) (u : Basis) : ℝ :=
  ∑ s : Basis, p s (r+a) * splitTerm s u a

theorem extraBody_dot (j : FaceGrid) (a : ℕ) :
    extraBody j a = dot (extraCoeff (total j) a) j := by
  simp only [extraBody,extraAng_dot,dot,extraCoeff,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def fiberCoeff (s : Fin 3) (r : ℕ) (u : Basis) : ℝ :=
  ∑ a ∈ range N, if r+a < N ∧ shell (r+a) = s then
    capMass (outerCap (r+a)) a * (g a * extraCoeff r a u) else 0

def prefixCoeff (s : Fin 3) (r : ℕ) (u : Basis) : ℝ :=
  ∑ v : Fin 3, if v ≤ s then fiberCoeff v r u else 0

theorem fiber_dot (j : FaceGrid) (s : Fin 3) :
    fiber j s = dot (fiberCoeff s (total j)) j := by
  simp only [fiber,erasedTerm,extraBody_dot,dot,fiberCoeff,mul_sum,sum_mul]
  rw [sum_comm (s := univ) (t := range N)]
  apply sum_congr rfl
  intro a _
  split <;> simp only [zero_mul,sum_const_zero,mul_assoc]

theorem prefix_dot (j : FaceGrid) (s : Fin 3) :
    fiberPrefix j s = dot (prefixCoeff s (total j)) j := by
  simp only [fiberPrefix,fiber_dot,dot,prefixCoeff,sum_mul]
  rw [sum_comm (s := (univ : Finset Basis))]
  apply sum_congr rfl
  intro v _
  split <;> simp only [zero_mul,sum_const_zero]

theorem dot_sub {d : ℕ} (w w' : Basis → ℝ) (j : Fin d → ℕ) :
    dot w j - dot w' j = dot (w - w') j := by
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem ang_add {d : ℕ} (j : Fin d → ℕ) (σ τ : Multiset ℕ) :
    ang j (σ + τ) = ang j σ * ang j τ := by
  simp only [ang,angularMonomial,Multiset.map_add,Multiset.prod_add]

def pairForm {d : ℕ} (A : Basis → Basis → ℝ) (j : Fin d → ℕ) :=
  ∑ s : Basis, ∑ u : Basis, A s u * ang j (trialAngularSignature s + trialAngularSignature u)

def squareForm (w : Basis → ℝ) : Basis → Basis → ℝ := fun s u => w s * w u

theorem dot_sq {d : ℕ} (w : Basis → ℝ) (j : Fin d → ℕ) :
    dot w j ^ 2 = pairForm (squareForm w) j := by
  simp only [dot,pairForm,squareForm,sq,sum_mul_sum,ang_add]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro u _
  ac_rfl

def faceTable (s : Fin 3) (r : ℕ) : Basis → Basis → ℝ :=
  squareForm (prefixCoeff s r) - squareForm (prefixCoeff s r - fiberCoeff s r)

def outerTable (r : ℕ) : Basis → Basis → ℝ := squareForm (fun s => p s r)

theorem delta_pair (j : FaceGrid) (s : Fin 3) :
    delta j s = profile j ^ 2 * pairForm (faceTable s (total j)) j := by
  rw [delta,prefix_dot,fiber_dot,dot_sub,dot_sq,dot_sq]
  simp only [faceTable,pairForm,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem body_pair (j : Fin 40 → ℕ) :
    (profile j * body j) ^ 2 = profile j ^ 2 * pairForm (outerTable (total j)) j := by
  rw [mul_pow,outerTable,← dot_sq]
  rfl

end
end Physical186
end

section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

abbrev Table := Basis → Basis → ℝ
def baseKernel (c j : ℕ) : ℝ := capMass c j * g j ^ 2

def moment (n d c : ℕ) (σ : Multiset ℕ) : ℝ[X] :=
  ∑ j : Grid n d,
    C ((∏ i, baseKernel c (j i)) * ang (natGrid j) σ) * X ^ total (natGrid j)

theorem moment_coeff (n d c : ℕ) (σ : Multiset ℕ) (r : ℕ) :
    (moment n d c σ).coeff r =
      ∑ j : Grid n d, if total (natGrid j) = r then
        (∏ i, capMass c (j i)) * profile (natGrid j)^2 * ang (natGrid j) σ else 0 := by
  simp only [moment,finsetSum_coeff,coeff_C_mul_X_pow,baseKernel,prod_mul_distrib,prod_pow,
    profile,natGrid,eq_comm (a := r)]

def merge (u : Basis × Basis) := trialAngularSignature u.1 + trialAngularSignature u.2

def weightedMoment (n d c r : ℕ) (A : Table) :=
  ∑ u : Basis × Basis, A u.1 u.2 * (moment n d c (merge u)).coeff r

theorem pairForm_prod {d : ℕ} (A : Table) (j : Fin d → ℕ) :
    pairForm A j = ∑ u : Basis × Basis, A u.1 u.2 * ang j (merge u) := by
  rw [Fintype.sum_prod_type]
  rfl

theorem weightedMoment_eq (n d c r : ℕ) (A : Table) :
    weightedMoment n d c r A =
      ∑ j : Grid n d, if total (natGrid j) = r then
        (∏ i, capMass c (j i)) * (profile (natGrid j)^2 * pairForm A (natGrid j)) else 0 := by
  simp only [weightedMoment,moment_coeff,pairForm_prod,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  split
  · apply sum_congr rfl
    intro u _
    ac_rfl
  · simp

def radialSum (n d : ℕ) (c : ℕ → ℕ) (A : ℕ → Table) :=
  ∑ r ∈ range n, weightedMoment n d (c r) r (A r)

theorem radialSum_eq (n d : ℕ) (c : ℕ → ℕ) (A : ℕ → Table) :
    radialSum n d c A =
      cellSum n c (fun j : Fin d → ℕ => profile j^2 * pairForm (A (total j)) j) := by
  simp only [radialSum,weightedMoment_eq,cellSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq]
  exact if_congr mem_range rfl rfl

def faceSum (b : ℕ) (c : ℕ → ℕ) :=
  ∑ s : Fin 3, radialSum b 39 (fun r => min (c r) (ceiling s)) (faceTable s)

theorem faceCells_eq (b : ℕ) (c : ℕ → ℕ) :
    faceCells b c = faceSum b c := by
  simp only [faceCells,faceSum,radialSum_eq,delta_pair]

theorem trialIH_eq_radialSum :
    trialIH = radialSum N 40 outerCap outerTable / trialPhysicalNormalizer := by
  simp only [trialIH_eq_cells,radialSum_eq,body_pair]

theorem trialJLambdaH_eq_radialSum :
    trialJLambdaH = 40 * (
      (1 - 2479900401 / 2500000000 + 843183 / 1000000000) * faceSum 89525 baseCap +
      (2479900401 / 2500000000) * faceSum 89915 enlargedCap -
      (843183 / 1000000000) * faceSum N fullCap) / trialPhysicalNormalizer := by
  simp only [trialJLambdaH_eq_cells,faceCells_eq]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

abbrev FiberWeight := ℕ → ℕ → ℝ

variable (W : FiberWeight)

def newFiberCoeff (s : Fin 3) (r : ℕ) (u : Basis) : ℝ :=
  ∑ a ∈ range N, if r+a < N ∧ shell (r+a) = s then
    (trialMesh:ℝ) * W (ceiling s) a * extraCoeff r a u else 0

def newPrefixCoeff (s : Fin 3) (r : ℕ) (u : Basis) : ℝ :=
  ∑ v : Fin 3, if v ≤ s then newFiberCoeff W v r u else 0

def newFaceTable (s : Fin 3) (r : ℕ) : Table :=
  squareForm (newPrefixCoeff W s r) - squareForm (newPrefixCoeff W s r - newFiberCoeff W s r)

def newCells (b : ℕ) (c : ℕ → ℕ) :=
  ∑ s : Fin 3, radialSum b 39 (fun r => min (c r) (ceiling s)) (newFaceTable W s)

def newFiber (j : FaceGrid) (s : Fin 3) : ℝ := dot (newFiberCoeff W s (total j)) j

def newPrefix (j : FaceGrid) (s : Fin 3) : ℝ :=
  ∑ v : Fin 3, if v ≤ s then newFiber W j v else 0

def newMarginal (Y : Face) : ℝ :=
  profile (coords Y) * ∑ s : Fin 3, flag (ceiling s) Y * newFiber W (coords Y) s

theorem newFiber_sum (j : FaceGrid) (s : Fin 3) :
    newFiber W j s = ∑ a ∈ range N, if total j+a < N ∧ shell (total j+a) = s then
      (trialMesh:ℝ) * W (ceiling s) a * extraBody j a else 0 := by
  simp only [newFiber,extraBody_dot,dot,newFiberCoeff,mul_sum,sum_mul]
  rw [sum_comm (s := (univ : Finset Basis))]
  apply sum_congr rfl
  intro a _
  split <;> simp only [zero_mul,sum_const_zero,mul_assoc]

theorem newMarginal_sum (Y : Face) :
    newMarginal W Y = profile (coords Y) *
      ∑ a ∈ range N, if total (coords Y) + a < N ∧ fits (outerCap (total (coords Y) + a)) Y
        then (trialMesh:ℝ) * W (outerCap (total (coords Y) + a)) a * extraBody (coords Y) a
        else 0 := by
  unfold newMarginal
  refine congrArg (profile (coords Y) * ·) ?_
  simp only [newFiber_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_eq_single (shell (total (coords Y) + a))]
  · simp only [and_true,outerCap,flag]
    by_cases hr : total (coords Y) + a < N <;> simp [hr]
  · intro s hs
    rw [ite_eq_right (fun h => hs h.2.symm),mul_zero]

theorem newPrefix_dot (j : FaceGrid) (s : Fin 3) :
    newPrefix W j s = dot (newPrefixCoeff W s (total j)) j := by
  simp only [newPrefix,newFiber,dot,newPrefixCoeff,sum_mul]
  rw [sum_comm (s := (univ : Finset Basis))]
  apply sum_congr rfl
  intro v _
  split <;> simp only [zero_mul,sum_const_zero]

def newDelta (j : FaceGrid) (s : Fin 3) :=
  profile j ^ 2 * (newPrefix W j s ^ 2 - (newPrefix W j s - newFiber W j s) ^ 2)

theorem newDelta_pair (j : FaceGrid) (s : Fin 3) :
    newDelta W j s = profile j ^ 2 * pairForm (newFaceTable W s (total j)) j := by
  rw [newDelta,newPrefix_dot,newFiber,dot_sub,dot_sq,dot_sq]
  simp only [newFaceTable,pairForm,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem newMarginal_square (Y : Face) :
    newMarginal W Y ^ 2 = ∑ s : Fin 3, flag (ceiling s) Y * newDelta W (coords Y) s := by
  rw [newMarginal,mul_pow]
  have h := three_square (flag (ceiling 0) Y) (flag (ceiling 1) Y) (flag (ceiling 2) Y)
    (newFiber W (coords Y) 0) (newFiber W (coords Y) 1) (newFiber W (coords Y) 2)
    (flag_mul le_rfl _) (flag_mul le_rfl _) (flag_mul le_rfl _)
    (flag_mul (by decide) _) (flag_mul (by decide) _) (flag_mul (by decide) _)
  simp only [Fin.sum_univ_three,newDelta,newPrefix]
  norm_num only [show (0:Fin 3) ≤ 0 by decide, show (0:Fin 3) ≤ 1 by decide,
    show (0:Fin 3) ≤ 2 by decide, show ¬ (1:Fin 3) ≤ 0 by decide,
    show (1:Fin 3) ≤ 1 by decide, show (1:Fin 3) ≤ 2 by decide,
    show ¬ (2:Fin 3) ≤ 0 by decide, show ¬ (2:Fin 3) ≤ 1 by decide,
    show (2:Fin 3) ≤ 2 by decide,ite_true,ite_false,add_zero]
  rw [h]
  ring

def newExpr (b : ℕ) (c : ℕ → ℕ) (s : Fin 3) :=
  radial b (fun r => min (c r) (ceiling s)) (fun j => newDelta W j s)

theorem newGate_repr (b : ℕ) (c : ℕ → ℕ) (Y : Face) :
    gate b c Y * newMarginal W Y ^ 2 = ∑ s : Fin 3, newExpr W b c s Y := by
  rw [newMarginal_square,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← mul_assoc]
  by_cases h : total (coords Y) < b
  · simp only [gate,h,ite_true,flag_min,newExpr,radial,true_and]
    simp only [flag]
    split <;> simp
  · simp [gate,newExpr,radial,h]

theorem newGate_integrable (b : ℕ) (c : ℕ → ℕ) :
    Integrable (fun Y => gate b c Y * newMarginal W Y ^ 2) (productLaw 39) := by
  simp_rw [newGate_repr]
  exact integrable_finsetSum _ (fun _ _ => radial_integrable _ _ _)

theorem newGate_integral (b : ℕ) (c : ℕ → ℕ) :
    (∫ Y, gate b c Y * newMarginal W Y ^ 2 ∂productLaw 39) = newCells W b c := by
  simp_rw [newGate_repr]
  rw [integral_finsetSum]
  swap
  · exact fun _ _ => radial_integrable _ _ _
  simp only [newCells,newExpr,radial_integral,radialSum_eq,newDelta_pair]

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section

def hardCap (b : Fin 6) : ℕ := ![49152,46580,44781,35265,44976,35419] b

theorem hardCap_eq (b : Fin 6) :
    (physicalSourceGroup b).cap = (hardCap b : ℚ) * trialMesh := by
  fin_cases b <;> rfl

theorem hardCap_le_one : ∀ b, hardCap b ≤ ceiling 1 := by decide

theorem hardCap_le_two : ∀ b, b ≠ 0 → hardCap b ≤ ceiling 2 := by decide

def facePrice (r : ℕ) : ℝ :=
  if r ≤ 89524 then 1 else if r ≤ 89914 then
    2479900401 / 2500000000 - 843183 / 1000000000 else 843183 / 1000000000

theorem facePrice_range (r : ℕ) : 0 ≤ facePrice r ∧ facePrice r ≤ 1 := by
  unfold facePrice
  split_ifs <;> norm_num

theorem faceWeight_range (Y : Face) :
    0 ≤ physicalSourceFaceWeight Y ∧
      physicalSourceFaceWeight Y ≤ facePrice (total (coords Y)) := by
  have hb : trialBaseMask Y = 1 → total (coords Y) ≤ 89524 := by
    rw [base_mask,gate_eq]
    split
    · rename_i h
      exact fun _ => Nat.lt_succ_iff.mp h.1
    · simp
  have he : trialEnlargedMask Y = 1 → total (coords Y) ≤ 89914 := by
    rw [enlarged_mask,gate_eq]
    split
    · rename_i h
      exact fun _ => Nat.lt_succ_iff.mp h.1
    · simp
  unfold physicalSourceFaceWeight
  by_cases h : trialBaseMask Y = 1
  · rw [ite_eq_left h,facePrice,ite_eq_left (hb h)]
    norm_num
  rw [ite_eq_right h]
  by_cases h' : trialEnlargedMask Y = 1
  · rw [ite_eq_left h',facePrice,ite_eq_left (he h')]
    split <;> norm_num
  rw [ite_eq_right h',facePrice]
  split_ifs <;> norm_num

theorem faceWeight_le_one (Y : Face) : physicalSourceFaceWeight Y ≤ 1 :=
  (faceWeight_range Y).2.trans (facePrice_range _).2

def rootSquare (j : Fin 40 → ℕ) : ℝ := (profile j * body j) ^ 2

theorem step_square_le (X : Fin 40 → Config) :
    trialStepFunction X ^ 2 ≤ rootSquare (coords X) := by
  rw [step_repr,radial]
  split
  · exact le_rfl
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

def faceSquare (s : Fin 3) (j : FaceGrid) : ℝ :=
  (profile j * fiberPrefix j s) ^ 2

def faceBound (b : Fin 6) (j : FaceGrid) : ℝ :=
  faceSquare 2 j + if b = 0 then faceSquare 1 j else 0

theorem faceSquare_pair (s : Fin 3) (j : FaceGrid) :
    faceSquare s j = profile j ^ 2 * pairForm (squareForm (prefixCoeff s (total j))) j := by
  rw [faceSquare,prefix_dot,mul_pow,dot_sq]

theorem faceBound_nonneg (b : Fin 6) (j : FaceGrid) : 0 ≤ faceBound b j := by
  unfold faceBound faceSquare
  split <;> positivity

theorem marginal_full (i : Fin 40) (Y : Face) (h : fits (ceiling 2) Y) :
    trialMarginal i Y ^ 2 = faceSquare 2 (coords Y) := by
  rw [marginal_reindex,faceSquare,fiberPrefix]
  have h0 := fits_mono (by decide : ceiling 2 ≤ ceiling 0) h
  have h1 := fits_mono (by decide : ceiling 2 ≤ ceiling 1) h
  simp only [Fin.sum_univ_three,flag,h0,h1,h,ite_true,one_mul,
    show (0:Fin 3) ≤ 2 by decide, show (1:Fin 3) ≤ 2 by decide,le_refl]

theorem marginal_mid (i : Fin 40) (Y : Face)
    (h : fits (ceiling 1) Y) (h2 : ¬fits (ceiling 2) Y) :
    trialMarginal i Y ^ 2 = faceSquare 1 (coords Y) := by
  rw [marginal_reindex,faceSquare,fiberPrefix]
  have h0 := fits_mono (by decide : ceiling 1 ≤ ceiling 0) h
  simp only [Fin.sum_univ_three,flag,h0,h,h2,ite_true,ite_false,one_mul,zero_mul,
    show (0:Fin 3) ≤ 1 by decide, show ¬ (2:Fin 3) ≤ 1 by decide,le_refl]

theorem marginal_square_le (b : Fin 6) (i : Fin 40) (Y : Face) (h : fits (hardCap b) Y) :
    trialMarginal i Y ^ 2 ≤ faceBound b (coords Y) := by
  rw [faceBound]
  by_cases h2 : fits (ceiling 2) Y
  · rw [marginal_full _ _ h2]
    exact le_add_of_nonneg_right (by split <;> [exact sq_nonneg _;exact le_rfl])
  have hb : b = 0 := by
    by_contra hn
    exact h2 (fits_mono (hardCap_le_two b hn) h)
  rw [marginal_mid _ _ (fits_mono (hardCap_le_one b) h) h2,ite_eq_left hb]
  exact le_add_of_nonneg_left (sq_nonneg _)

end
end Physical186
end

section
open PrimeGap186 Finset MeasureTheory
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ}

def rowMass (b : Fin 6) (q : ℕ) (j : Fin d → ℕ) :=
  ∫ X in box (hardCap b) j, physicalSourceCover b q X ∂productLaw d

def sourceSum (b : Fin 6) (q : ℕ) (f : (Fin d → ℕ) → ℝ) :=
  ∑ j : Grid N d, if total (natGrid j) < N then rowMass b q (natGrid j) * f (natGrid j) else 0

def sourceWindow (b : Fin 6) (q : ℕ) (f : (Fin d → ℕ) → ℝ) (X : Fin d → Config) :=
  physicalSourceCover b q X * radial N (fun _ => hardCap b) f X

def SourceRegular (b : Fin 6) (q d : ℕ) :=
  Integrable (fun X : Fin d → Config => physicalSourceCover b q X) (productLaw d) ∧
  ∀ X : Fin d → Config, 0 ≤ physicalSourceCover b q X ∧
    (physicalSourceCover b q X ≠ 0 → total (coords X) < N ∧ fits (hardCap b) X)

theorem sourceWindow_repr (b : Fin 6) (q : ℕ) (f : (Fin d → ℕ) → ℝ) (X : Fin d → Config) :
    sourceWindow b q f X = ∑ j : Grid N d, (box (hardCap b) (natGrid j)).indicator
      (fun X => physicalSourceCover b q X *
        (if total (natGrid j) < N then f (natGrid j) else 0)) X := by
  rw [sourceWindow,radial_repr,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  by_cases hx : X ∈ box (hardCap b) (natGrid j) <;> simp [hx]

theorem sourceWindow_integrable {b : Fin 6} {q : ℕ} (h : SourceRegular b q d)
    (f : (Fin d → ℕ) → ℝ) : Integrable (sourceWindow b q f) (productLaw d) := by
  rw [funext (sourceWindow_repr _ _ _)]
  exact integrable_finsetSum _ (fun _ _ =>
    (h.1.mul_const _).indicator (measurable_box _ _))

theorem sourceWindow_integral {b : Fin 6} {q : ℕ} (h : SourceRegular b q d)
    (f : (Fin d → ℕ) → ℝ) :
    (∫ X, sourceWindow b q f X ∂productLaw d) = sourceSum b q f := by
  simp_rw [sourceWindow_repr]
  rw [integral_finsetSum]
  swap
  · exact fun _ _ => (h.1.mul_const _).indicator (measurable_box _ _)
  refine sum_congr rfl ?_
  intro j _
  rw [integral_indicator (measurable_box _ _),integral_mul_const]
  split <;> simp only [rowMass,mul_zero]

theorem sourceSum_bound {b : Fin 6} {q : ℕ} (h : SourceRegular b q d)
    (f : (Fin d → ℕ) → ℝ) (F : (Fin d → Config) → ℝ)
    (hF : ∀ X, 0 ≤ F X)
    (hle : ∀ X, fits (hardCap b) X → F X ≤ f (coords X)) :
    (∫ X, physicalSourceCover b q X * F X ∂productLaw d) ≤ sourceSum b q f := by
  rw [← sourceWindow_integral h]
  refine integral_mono_of_nonneg (ae_of_all _ fun X => mul_nonneg (h.2 X).1 (hF X))
    (sourceWindow_integrable h f) (ae_of_all _ ?_)
  intro X
  by_cases hz : physicalSourceCover b q X = 0
  · simp only [sourceWindow,hz,zero_mul,le_rfl]
  have hs := (h.2 X).2 hz
  simp only [sourceWindow,radial,hs,true_and,ite_true]
  exact mul_le_mul_of_nonneg_left (hle X hs.2) (h.2 X).1

theorem normalizer_nonneg : 0 ≤ trialPhysicalNormalizer := by
  rw [trialPhysicalNormalizer]
  exact Even.pow_nonneg (by decide : Even 40) _

theorem root_estimate {b : Fin 6} {q : ℕ} (h : SourceRegular b q 40) :
    physicalSourceOuterRoot b q ≤ 40 * sourceSum b q rootSquare / trialPhysicalNormalizer := by
  unfold physicalSourceOuterRoot
  refine div_le_div_of_nonneg_right ?_ normalizer_nonneg
  have hsum : 40 * sourceSum b q rootSquare =
      ∑ _i : Fin 40, sourceSum b q rootSquare := by simp
  rw [hsum]
  refine sum_le_sum ?_
  intro i _
  simp_rw [mul_assoc]
  refine sourceSum_bound h rootSquare _ (fun X =>
    mul_nonneg (faceWeight_range _).1 (sq_nonneg _)) ?_
  intro X _
  exact (mul_le_of_le_one_left (sq_nonneg _) (faceWeight_le_one _)).trans (step_square_le X)

def erasedFace (b : Fin 6) (i : Fin 40) (j : Fin 40 → ℕ) : ℝ :=
  facePrice (total (i.removeNth j)) * faceBound b (i.removeNth j)

theorem outer_face_estimate {b : Fin 6} {q : ℕ} (h : SourceRegular b q 40) :
    physicalSourceOuterFace b q ≤
      (∑ i : Fin 40, sourceSum b q (erasedFace b i)) / trialPhysicalNormalizer := by
  unfold physicalSourceOuterFace
  refine div_le_div_of_nonneg_right ?_ normalizer_nonneg
  refine sum_le_sum ?_
  intro i _
  simp_rw [mul_assoc]
  refine sourceSum_bound h (erasedFace b i) _ (fun X =>
    mul_nonneg (faceWeight_range _).1 (sq_nonneg _)) ?_
  intro X hX
  have hf : fits (hardCap b) (i.removeNth X) := fun a => hX (i.succAbove a)
  exact mul_le_mul (faceWeight_range (i.removeNth X)).2 (marginal_square_le b i _ hf)
    (sq_nonneg _) (facePrice_range _).1

theorem inner_face_estimate {b : Fin 6} {q : ℕ} (h : SourceRegular b q 39) :
    physicalSourceInnerMass b q ≤
      40 * sourceSum b q (faceBound b) / trialPhysicalNormalizer := by
  unfold physicalSourceInnerMass
  refine div_le_div_of_nonneg_right ?_ normalizer_nonneg
  have hsum : 40 * sourceSum b q (faceBound b) =
      ∑ _i : Fin 40, sourceSum b q (faceBound b) := by simp
  rw [hsum]
  refine sum_le_sum ?_
  intro i _
  simp_rw [mul_comm _ (physicalSourceCover b q _),mul_assoc]
  refine sourceSum_bound h (faceBound b) _ ?_ ?_
  · intro X
    rw [base_mask,enlarged_mask,gate_eq,gate_eq]
    split_ifs <;> simp [sq_nonneg]
  · intro X hx
    rw [base_mask,enlarged_mask,gate_eq,gate_eq]
    split_ifs <;> simp [marginal_square_le b i X hx,faceBound_nonneg]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ}

def singleMark (j : Fin d → ℕ) (K L : ℕ → ℝ) : ℝ :=
  ∑ i : Fin d, ∏ a : Fin d, if i = a then L (j a) else K (j a)

def oneCellKernel (c : ℕ) (f : Config → ℝ) (a : ℕ) : ℝ :=
  ∫ X in capCell c a, f X ∂trialPhysicalMeasure

def markedWeight (f w : Config → ℝ) (X : Fin d → Config) :=
  (∑ i, w (X i)) * ∏ i, f (X i)

theorem one_mark_sum (f w : Config → ℝ) (X : Fin d → Config) :
    markedWeight f w X = ∑ i : Fin d, ∏ k : Fin d,
      (if i = k then w * f else f) (X k) := by
  rw [markedWeight,sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [← Fintype.prod_ite_eq i (fun k => w (X k)),← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro k _
  split <;> simp

theorem one_mark_cell (c : ℕ) (j : Fin d → ℕ) (f w : Config → ℝ)
    (hf : ∀ a, IntegrableOn f (capCell c a) trialPhysicalMeasure)
    (hw : ∀ a, IntegrableOn (w * f) (capCell c a) trialPhysicalMeasure) :
    IntegrableOn (markedWeight f w) (box c j) (productLaw d) ∧
    (∫ X in box c j, markedWeight f w X ∂productLaw d) =
      singleMark j (oneCellKernel c f) (oneCellKernel c (w * f)) := by
  let μ (i : Fin d) := trialPhysicalMeasure.restrict (capCell c (j i))
  have hμ : (productLaw d).restrict (box c j) = Measure.pi μ :=
    Measure.restrict_pi_pi _ _
  let F (i k : Fin d) : Config → ℝ := if i = k then w * f else f
  have hF (i : Fin d) : Integrable (fun X : Fin d → Config => ∏ k, F i k (X k))
      (Measure.pi μ) := by
    refine Integrable.fintype_prod (f := F i) ?_
    intro k
    unfold F
    split
    · exact hw (j k)
    · exact hf (j k)
  rw [IntegrableOn,hμ,funext (one_mark_sum f w)]
  refine ⟨integrable_finsetSum _ (fun i _ => hF i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hF i),singleMark]
  refine sum_congr rfl ?_
  intro i _
  rw [integral_fintype_prod_eq_prod (F i)]
  refine prod_congr rfl ?_
  intro k _
  unfold F
  split <;> rfl

theorem singleMark_mono {K L K' L' : ℕ → ℝ}
    (hK : ∀ i, 0 ≤ K i ∧ K i ≤ K' i) (hL : ∀ i, 0 ≤ L i ∧ L i ≤ L' i)
    (j : Fin d → ℕ) : singleMark j K L ≤ singleMark j K' L' := by
  refine sum_le_sum ?_
  intro i _
  refine prod_le_prod₀ ?_ ?_
  · intro a _
    split <;> [exact (hL _).1;exact (hK _).1]
  · intro a _
    split <;> [exact (hL _).2;exact (hK _).2]

theorem singleMark_nonneg {K L : ℕ → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hL : ∀ i, 0 ≤ L i) (j : Fin d → ℕ) :
    0 ≤ singleMark j K L := by
  refine sum_nonneg (fun _ _ => prod_nonneg ?_)
  intro a _
  split <;> [exact hL _;exact hK _]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory
open scoped Classical

namespace Physical186
noncomputable section

def bandGuard (b : Fin 6) : ℕ := ![89196,95598,84930,87194,85161,87249] b

theorem aligned_le_hardCap {b : Fin 6} {r : ℕ} (h : bandGuard b < r) :
    physicalSourceAlignedCapIndex b r ≤ hardCap b := by
  fin_cases b <;> norm_num [bandGuard,physicalSourceAlignedCapIndex,hardCap] at h ⊢ <;>
    split_ifs <;> omega

theorem low_clipping_ge (b : Fin 6) (u c : ℚ)
    (h : physicalSourceLowClipping b u = some c) :
    (physicalSourceGroup b).lowerRadius ≤ c := by
  have aux (S : Finset ℚ) (l : ℚ)
      (h : (if hs : S.Nonempty then some (max l (S.min' hs)) else none) = some c) :
      l ≤ c := by
    split at h
    · rw [← Option.some.inj h]
      exact le_max_left _ _
    · contradiction
  exact aux _ _ h

theorem band_support {b : Fin 6} {q d r : ℕ}
    (hG : ((bandGuard b + d : ℕ) : ℚ) * trialMesh ≤ (physicalSourceGroup b).lowerRadius)
    (h : physicalSourceRadialMask b q d r ≠ 0) :
    bandGuard b < r ∧ r < N ∧ physicalSourceRadialMask b q d r = 1 := by
  cases hl : (if physicalSourceComponentKind b q = 0 then
      physicalSourceLowClipping b (physicalSourceComponentEndpoints b q).2
    else some (physicalSourceGroup b).lowerRadius) with
  | none => simp [physicalSourceRadialMask,hl] at h
  | some c =>
    have hc : (physicalSourceGroup b).lowerRadius ≤ c := by
      split at hl
      · exact low_clipping_ge _ _ _ hl
      · exact le_of_eq (Option.some.inj hl)
    have hh : 0 < trialMesh := Rat.cast_pos.mp mesh_pos
    have hf : ((bandGuard b + d : ℕ) : ℤ) ≤ ⌊c / trialMesh⌋ := by
      rw [Int.le_floor]
      simp only [Int.cast_natCast]
      exact (le_div_iff₀ hh).mpr (hG.trans hc)
    simp only [physicalSourceRadialMask,hl] at h ⊢
    have test {P : Prop} [Decidable P] (h : (if P then (1:ℝ) else 0) ≠ 0) : P := by
      by_contra hn
      exact h (ite_eq_right hn)
    have ht := test h
    obtain ⟨_,htop,hr,_⟩ := ht
    refine ⟨by omega,?_,ite_eq_left (test h)⟩
    unfold N
    split_ifs at htop <;> omega

theorem cover_support {b : Fin 6} {q d : ℕ}
    (hG : ((bandGuard b + d : ℕ) : ℚ) * trialMesh ≤ (physicalSourceGroup b).lowerRadius)
    (X : Fin d → Config) (h : physicalSourceCover b q X ≠ 0) :
    total (coords X) < N ∧ fits (hardCap b) X := by
  let r := total (coords X)
  have hχ : physicalSourceRadialMask b q d r ≠ 0 := by
    intro h0
    simp only [r,total,coords] at h0
    exact h (by simp only [physicalSourceCover,h0,zero_mul,ite_self])
  obtain ⟨hr,ht,_⟩ := band_support hG hχ
  have hx : fits (physicalSourceAlignedCapIndex b r) X := by
    by_contra hn
    apply h
    exact ite_eq_right hn
  exact ⟨ht,fits_mono (aligned_le_hardCap hr) hx⟩

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory
open scoped Classical

namespace Physical186
noncomputable section

theorem band_geometry {b : Fin 6} {d : ℕ} (hd : d = if b.val < 2 then 40 else 39) :
    ((bandGuard b + d : ℕ) : ℚ) * trialMesh ≤ (physicalSourceGroup b).lowerRadius := by
  obtain ⟨_,_,_,_,_,_,_,_,hdim,h⟩ := physicalSource_cover_fixed_geometry.1 b
  rw [hd,← hdim]
  exact h

theorem source_regular {b : Fin 6} {d : ℕ} (q : ℕ) (hd : d = if b.val < 2 then 40 else 39) :
    SourceRegular b q d := by
  obtain ⟨hm,B,_,hb⟩ := physicalSourceCover_regular b q d
  refine ⟨(integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ ?_),
    fun X => ⟨(hb X).1,cover_support (band_geometry hd) X⟩⟩
  intro X
  rw [Real.norm_eq_abs,abs_of_nonneg (hb X).1]
  exact (hb X).2

theorem source_root_bound {b : Fin 6} (q : ℕ) (h : b.val < 2) :
    physicalSourceOuterRoot b q ≤ 40 * sourceSum b q rootSquare / trialPhysicalNormalizer :=
  root_estimate (source_regular _ (by simp [h]))

theorem source_outer_face_bound {b : Fin 6} (q : ℕ) (h : b.val < 2) :
    physicalSourceOuterFace b q ≤
      (∑ i : Fin 40, sourceSum b q (erasedFace b i)) / trialPhysicalNormalizer :=
  outer_face_estimate (source_regular _ (by simp [h]))

theorem source_inner_face_bound {b : Fin 6} (q : ℕ) (h : 2 ≤ b.val) :
    physicalSourceInnerMass b q ≤
      40 * sourceSum b q (faceBound b) / trialPhysicalNormalizer :=
  inner_face_estimate (source_regular _ (by simp [not_lt.mpr h]))

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset
open scoped Classical ENNReal

namespace Physical186
noncomputable section

variable {d : ℕ}

def oneCount (X : Config) : Measure ℝ :=
  physicalSourceCountMeasure (fun _ : Fin 1 => X)

theorem count_sum (X : Fin d → Config) :
    physicalSourceCountMeasure X = ∑ i, oneCount (X i) := by
  unfold oneCount physicalSourceCountMeasure
  simp only [Fin.sum_univ_one]
  rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
    withDensity_sum,Measure.sum_fintype]

theorem measurable_oneCount : Measurable oneCount :=
  (physicalSourceCountMeasure_regular 1).1.comp (show Measurable (fun X : Config => fun _ : Fin 1 => X) from Measurable.of_eval (fun _ => measurable_id))

theorem oneCount_Ioi {a : ℝ} (ha : 0 < a) (X : Config) :
    oneCount X (Set.Ioi a) ≠ ∞ ∧ (oneCount X).real (Set.Ioi a) ≤ (X.mass : ℝ) / a := by
  obtain ⟨hi,h⟩ := (physicalSourceCountMeasure_regular 1).2 _ ha (fun _ => X)
  refine ⟨isFiniteMeasure_restrict.mp hi,?_⟩
  simpa only [oneCount,Fin.sum_univ_one] using h

theorem count_real_sum {s : Set ℝ} {a : ℝ} (ha : 0 < a) (hs : s ⊆ Set.Ioi a)
    (X : Fin d → Config) :
    (physicalSourceCountMeasure X).real s = ∑ i, (oneCount (X i)).real s := by
  rw [count_sum,Measure.real,sum_apply]
  exact ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top
    (oneCount_Ioi ha (X i)).1 (measure_mono hs))

def mark (a b : ℝ) (X : Config) := (oneCount X).real (Set.Ioc a b)

def small (a : ℝ) (X : Config) := (X : Measure ℝ).real (Set.Ioc 0 a)

def tilt (a θ : ℝ) (X : Config) := Real.exp (-(θ * small a X))

theorem mark_measurable (a b : ℝ) : Measurable (mark a b) :=
  ((Measure.measurable_coe measurableSet_Ioc).comp measurable_oneCount).ennreal_toReal

theorem tilt_measurable (a θ : ℝ) : Measurable (tilt a θ) := by
  have hm : Measurable (small a) :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe).ennreal_toReal
  exact (measurable_const.mul hm).neg.exp

theorem tilt_range {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) (X : Config) :
    0 ≤ tilt a θ X ∧ tilt a θ X ≤ 1 := by
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (mul_nonneg hθ measureReal_nonneg)

theorem tilt_integrable {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    Integrable (tilt a θ) trialPhysicalMeasure := by
  refine (integrable_const (1:ℝ)).mono' (tilt_measurable _ _).aestronglyMeasurable
    (ae_of_all _ ?_)
  intro X
  rw [Real.norm_eq_abs,abs_of_nonneg (tilt_range hθ a X).1]
  exact (tilt_range hθ a X).2

theorem mark_integrable {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 < a) (b : ℝ) (c j : ℕ) :
    IntegrableOn (mark a b * tilt a θ) (capCell c j) trialPhysicalMeasure := by
  have hm : Measurable (mark a b * tilt a θ) :=
    (mark_measurable _ _).mul (tilt_measurable _ _)
  refine (integrable_const ((((j : ℝ) + 1) * (trialMesh:ℝ)) / a)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurable_capCell c j)] with X hX
  have hw : 0 ≤ mark a b X := measureReal_nonneg
  have hc := oneCount_Ioi ha X
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (tilt_range hθ a X).1)]
  refine (mul_le_of_le_one_right hw (tilt_range hθ a X).2).trans ?_
  refine (measureReal_mono (s₁ := Set.Ioc a b) (s₂ := Set.Ioi a)
    (fun _ h => h.1) hc.1).trans (hc.2.trans ?_)
  exact div_le_div_of_nonneg_right (((cellIndex_iff X j).mp hX.1).2.le) ha.le

theorem marked_integral {a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (b : ℝ) (c : ℕ) (j : Fin d → ℕ) :
    IntegrableOn (markedWeight (tilt a θ) (mark a b)) (box c j) (productLaw d) ∧
    (∫ X in box c j, markedWeight (tilt a θ) (mark a b) X ∂productLaw d) =
      singleMark j (oneCellKernel c (tilt a θ)) (oneCellKernel c (mark a b * tilt a θ)) :=
  one_mark_cell _ _ _ _ (fun _ => (tilt_integrable hθ _).integrableOn)
    (mark_integrable hθ ha _ _)

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ}

def cutLo (b : Fin 6) (q : ℕ) : ℝ := (physicalSourceComponentEndpoints b q).1
def cutHi (b : Fin 6) (q : ℕ) : ℝ := (physicalSourceComponentEndpoints b q).2
def rate (b : Fin 6) (q : ℕ) : ℝ := physicalSourceTheta b q

def lowRadial (b : Fin 6) (q d r : ℕ) : ℝ :=
  let P := physicalSourceGroup b
  physicalSourceRadialMask b q d r * Real.exp (rate b q *
    (((r : ℝ) + d) * (trialMesh : ℝ) + ((P.order : ℝ) - 1) * cutHi b q - (P.threshold : ℝ)))

def lowBase (b : Fin 6) (q : ℕ) :=
  oneCellKernel (hardCap b) (tilt (cutLo b q) (rate b q))

def lowWitness (b : Fin 6) (q : ℕ) :=
  oneCellKernel (hardCap b)
    (mark (cutLo b q) (cutHi b q) * tilt (cutLo b q) (rate b q))

theorem low_pos {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 0) :
    0 < cutLo b q ∧ 0 ≤ rate b q := by
  have hq : q < physicalSourceLowCount b := by
    unfold physicalSourceComponentKind at hk
    split_ifs at hk
    omega
  have hrow : q < physicalSourceRowCount b := by
    unfold physicalSourceRowCount
    omega
  have ha := ((physicalSource_fixed_cutoffs b).2.2 q hrow).1 (by omega)
  refine ⟨Rat.cast_pos.mpr ha,?_⟩
  have hx : 0 < (physicalSourceGroup b).activation :=
    lt_of_lt_of_le (by norm_num [trialMesh]) (physicalSource_cover_fixed_geometry.1 b).1.le
  have hp := (physicalSource_fixed_cutoffs b).2.1
  have hpos : ∀ x ∈ physicalSourceLowBoundaries b, (0 : ℚ) < x := by
    fin_cases b <;> norm_num [physicalSourceLowBoundaries] <;>
      first | exact ⟨hx,hp⟩ | exact ⟨hx,add_pos (by norm_num) hp,hp⟩
  have hu : 0 < (physicalSourceComponentEndpoints b q).2 := by
    simp only [physicalSourceComponentEndpoints,hk,ite_true]
    have hlen : q+1 < (physicalSourceLowBoundaries b).length := by
      unfold physicalSourceLowCount at hq
      omega
    exact hpos _ (List.mem_of_getElem
      ((physicalSourceLowBoundaries b).getD_eq_getElem 0 hlen).symm)
  unfold rate physicalSourceTheta
  simp only [hk,ite_true]
  by_cases he : b = 0 ∧ q = 2
  · rw [ite_eq_left he]
    norm_num
  rw [ite_eq_right he]
  have hn : (0 : ℚ) < if b = 5 then 9 else 7 := by split <;> norm_num
  have hc := (Int.ceil_pos.mpr (div_pos hn hu)).le
  exact_mod_cast hc

theorem mask_nonneg (b : Fin 6) (q d r : ℕ) : 0 ≤ physicalSourceRadialMask b q d r := by
  cases hl : (if physicalSourceComponentKind b q = 0 then
      physicalSourceLowClipping b (physicalSourceComponentEndpoints b q).2
    else some (physicalSourceGroup b).lowerRadius) with
  | none => simp [physicalSourceRadialMask,hl]
  | some c =>
    simp only [physicalSourceRadialMask,hl]
    split_ifs <;> norm_num

theorem lowRadial_nonneg (b : Fin 6) (q d r : ℕ) : 0 ≤ lowRadial b q d r :=
  mul_nonneg (mask_nonneg _ _ _ _) (Real.exp_pos _).le

theorem sum_mass_upper (X : Fin d → Config) :
    (∑ i, ((X i).mass : ℝ)) ≤
      ((total (coords X) : ℝ) + d) * (trialMesh : ℝ) := by
  calc
    _ ≤ ∑ i, ((trialCellIndex (X i) : ℝ) + 1) * (trialMesh : ℝ) :=
      sum_le_sum (fun i _ => ((cellIndex_iff (X i) _).mp rfl).2.le)
    _ = _ := by simp [← sum_mul,total,coords,sum_add_distrib]

theorem marked_tilt (X : Fin d → Config) {a : ℝ} (ha : 0 < a) (b θ : ℝ) :
    markedWeight (tilt a θ) (mark a b) X =
      (physicalSourceCountMeasure X).real (Set.Ioc a b) *
        Real.exp (-(θ * ∑ i, small a (X i))) := by
  rw [count_real_sum (s := Set.Ioc a b) ha (fun _ h => h.1)]
  simp only [markedWeight,mark,tilt,mul_sum,← sum_neg_distrib,Real.exp_sum]

theorem low_pointwise {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 0)
    (X : Fin d → Config) :
    physicalSourceCover b q X ≤ lowRadial b q d (total (coords X)) *
      markedWeight (tilt (cutLo b q) (rate b q)) (mark (cutLo b q) (cutHi b q)) X := by
  obtain ⟨ha,hθ⟩ := low_pos hk
  rw [marked_tilt X ha]
  let r := total (coords X)
  by_cases hcap : fits (physicalSourceAlignedCapIndex b r) X
  swap
  · have h0 : physicalSourceCover b q X = 0 := ite_eq_right hcap
    rw [h0]
    exact mul_nonneg (lowRadial_nonneg _ _ _ _) (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
  let P := physicalSourceGroup b
  let a := cutLo b q
  let u := cutHi b q
  let θ := rate b q
  let cnt := (physicalSourceCountMeasure X).real (Set.Ioc a u)
  let L := ∑ i, small a (X i)
  have heq : physicalSourceCover b q X = physicalSourceRadialMask b q d r *
      (cnt * Real.exp (θ * ((∑ i, ((X i).mass : ℝ)) + ((P.order:ℝ) - 1) * u -
        (P.threshold:ℝ) - L))) := by
    unfold physicalSourceCover
    dsimp only
    rw [ite_eq_left hk]
    exact ite_eq_left hcap
  rw [heq,lowRadial,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mask_nonneg _ _ _ _)
  rw [mul_left_comm _ ((physicalSourceCountMeasure X).real _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg
  rw [mul_sub θ _ L]
  rw [← sub_eq_add_neg]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add (sum_mass_upper X) le_rfl) le_rfl) hθ) le_rfl

theorem low_mass {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 0)
    (j : Fin d → ℕ) :
    rowMass b q j ≤ lowRadial b q d (total j) * singleMark j (lowBase b q) (lowWitness b q) := by
  obtain ⟨ha,hθ⟩ := low_pos hk
  obtain ⟨hi,he⟩ := marked_integral ha hθ (cutHi b q) (hardCap b) j
  obtain ⟨_,_,_,hc⟩ := physicalSourceCover_regular b q d
  unfold rowMass lowBase lowWitness
  rw [← he,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (fun X => (hc X).1)) (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem (measurable_box (hardCap b) j)] with X hx
  have h := low_pointwise hk X
  rwa [((mem_box _ _ _).mp hx).1] at h

theorem lowBase_nonneg (b : Fin 6) (q j : ℕ) : 0 ≤ lowBase b q j :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem lowWitness_nonneg (b : Fin 6) (q j : ℕ) : 0 ≤ lowWitness b q j :=
  integral_nonneg fun _ => mul_nonneg measureReal_nonneg (Real.exp_pos _).le

theorem low_mass_upper {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 0)
    {K L : ℕ → ℝ} (hK : ∀ i, lowBase b q i ≤ K i) (hL : ∀ i, lowWitness b q i ≤ L i)
    (j : Fin d → ℕ) :
    rowMass b q j ≤ lowRadial b q d (total j) * singleMark j K L :=
  (low_mass hk j).trans <| mul_le_mul_of_nonneg_left
    (singleMark_mono (fun i => ⟨lowBase_nonneg b q i,hK i⟩)
      (fun i => ⟨lowWitness_nonneg b q i,hL i⟩) j) (lowRadial_nonneg _ _ _ _)

end
end Physical186
end

section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

variable {R : Type*} [CommSemiring R]

def mixedMoment (n d : ℕ) (K x : Fin n → R) (σ : Multiset ℕ) : R[X] :=
  ∑ j : Grid n d, C ((∏ i, K (j i)) * angularMonomial σ (fun i => x (j i))) *
    X ^ total (natGrid j)

def series (n : ℕ) (K x : Fin n → R) (e : ℕ) : R[X] :=
  ∑ a : Fin n, C (K a * x a ^ e) * X ^ a.val

def contracted (d : ℕ) (P : ℕ → R[X]) (σ : Multiset ℕ) : R[X] :=
  ∑ π : Finpartition (univ : Finset (Fin σ.toList.length)),
    C (d.descFactorial π.parts.card : R) * P 0 ^ (d - π.parts.card) *
      ∏ B ∈ π.parts, P (∑ a ∈ B, σ.toList.get a)

theorem prod_indexed (σ : Multiset ℕ) (f : ℕ → R) :
    (σ.map f).prod = ∏ a : Fin σ.toList.length, f (σ.toList.get a) := by
  rw [← Fin.prod_ofFn,← Multiset.prod_map_toList]
  have h : List.ofFn (fun a => f (σ.toList.get a)) = σ.toList.map f := by
    rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rw [h]

def physicalSeries (n c : ℕ) : ℕ → ℝ[X] :=
  series n (fun a => baseKernel c a) (fun a => t a)

def mergedWeight (A : Table) (σ : Multiset ℕ) :=
  ∑ u : Basis × Basis, if merge u = σ then A u.1 u.2 else 0

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

variable {R : Type*} [CommSemiring R]

theorem mixedMoment_contracted (n d : ℕ) (K x : Fin n → R) (σ : Multiset ℕ) :
    mixedMoment n d K x σ = contracted d (series n K x) σ := by
  apply Eq.trans _ (labelled_angular_partition_identity n d _ σ.toList.get x K)
  refine sum_congr rfl ?_
  intro j _
  simp only [angularMonomial,prod_indexed,prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum,
    map_mul,total,natGrid]
  ac_rfl

theorem moment_contracted (n d c : ℕ) (σ : Multiset ℕ) :
    moment n d c σ = contracted d (physicalSeries n c) σ :=
  mixedMoment_contracted n d (fun a => baseKernel c a) (fun a => t a) σ

theorem sum_merged (A : Table) (f : Multiset ℕ → ℝ) :
    (∑ u : Basis × Basis, A u.1 u.2 * f (merge u)) =
    ∑ σ ∈ trialMergedSignatures, mergedWeight A σ * f σ := by
  have h := sum_fiberwise_of_maps_to
    (s := (univ : Finset (Basis × Basis))) (t := trialMergedSignatures) (g := merge)
    (fun u _ => mem_image.mpr ⟨u,mem_univ _,rfl⟩) (fun u => A u.1 u.2 * f (merge u))
  rw [← h]
  refine sum_congr rfl ?_
  intro σ _
  rw [mergedWeight,sum_mul,sum_filter]
  refine sum_congr rfl ?_
  intro u _
  by_cases hu : merge u = σ <;> simp [hu]

theorem weightedMoment_contracted (n d c r : ℕ) (A : Table) :
    weightedMoment n d c r A = ∑ σ ∈ trialMergedSignatures, mergedWeight A σ *
      (contracted d (physicalSeries n c) σ).coeff r := by
  simp only [weightedMoment,moment_contracted]
  exact sum_merged A (fun σ => (contracted d (physicalSeries n c) σ).coeff r)

theorem outer_merged (r : ℕ) (σ : Multiset ℕ) :
    mergedWeight (outerTable r) σ =
      (trialSquareRadialPolynomial σ).eval₂ (Rat.castHom ℝ)
        (((r : ℝ) + 20) * (trialMesh : ℝ) - 9/10) := by
  rw [mergedWeight,Fintype.sum_prod_type]
  simp [trialSquareRadialPolynomial,Polynomial.eval₂_finsetSum,apply_ite,merge,outerTable,squareForm,p]
  rfl

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

def taggedSeries (n : ℕ) (K : ℕ → R) : ℕ → R[X] :=
  series n (fun a => K a * algebraMap ℝ R (g a ^ 2)) (fun a => algebraMap ℝ R (t a))

def productAt {d : ℕ} (K : ℕ → R) (j : Fin d → ℕ) := ∏ i, K (j i)

def channel (n d : ℕ) (K : ℕ → R) (σ : Multiset ℕ) :=
  contracted d (taggedSeries n K) σ

theorem channel_poly (n d : ℕ) (K : ℕ → R) (σ : Multiset ℕ) :
    channel n d K σ =
      ∑ j : Grid n d, C (productAt K (natGrid j) *
        algebraMap ℝ R (profile (natGrid j)^2 * ang (natGrid j) σ)) *
        X ^ total (natGrid j) := by
  rw [channel,taggedSeries,← mixedMoment_contracted,mixedMoment]
  refine sum_congr rfl ?_
  intro j _
  simp only [prod_mul_distrib,productAt,natGrid,profile,ang,angularMonomial,map_mul,map_pow,
    map_multiset_prod,Multiset.map_map,Function.comp_def,map_sum,prod_pow,mul_assoc,map_prod]

theorem channel_read (n d : ℕ) (K : ℕ → R) (φ : R →ₗ[ℝ] ℝ) (σ : Multiset ℕ) (r : ℕ) :
    φ ((channel n d K σ).coeff r) =
      ∑ j : Grid n d, if total (natGrid j) = r then
        φ (productAt K (natGrid j)) * profile (natGrid j)^2 * ang (natGrid j) σ
      else 0 := by
  simp only [channel_poly,finsetSum_coeff,coeff_C_mul_X_pow,map_sum,eq_comm (a := r)]
  refine sum_congr rfl ?_
  intro j _
  split
  · rw [mul_comm (productAt K _),← Algebra.smul_def,map_smul,smul_eq_mul]
    ac_rfl
  · exact map_zero _

def contraction (n d : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ) (A : ℕ → Table) :=
  ∑ r ∈ range n, ∑ σ ∈ trialMergedSignatures,
    mergedWeight (A r) σ * φ r ((channel n d K σ).coeff r)

theorem row_contraction (n d : ℕ) (K : ℕ → R) (φ : R →ₗ[ℝ] ℝ) (A : Table) (r : ℕ) :
    (∑ σ ∈ trialMergedSignatures, mergedWeight A σ * φ ((channel n d K σ).coeff r)) =
    ∑ j : Grid n d, if total (natGrid j) = r then
      φ (productAt K (natGrid j)) * (profile (natGrid j)^2 * pairForm A (natGrid j))
      else 0 := by
  rw [← sum_merged A (fun σ => φ ((channel n d K σ).coeff r))]
  simp only [channel_read,pairForm_prod,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  split
  · refine sum_congr rfl ?_
    intro u _
    ac_rfl
  · simp

def applyGrid (n d : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ) (f : (Fin d → ℕ) → ℝ) :=
  ∑ j : Grid n d, if total (natGrid j) < n then
    φ (total (natGrid j)) (productAt K (natGrid j)) * f (natGrid j) else 0

theorem contraction_eq (n d : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ) (A : ℕ → Table) :
    contraction n d K φ A =
      applyGrid n d K φ (fun j => profile j ^ 2 * pairForm (A (total j)) j) := by
  simp only [contraction,row_contraction,applyGrid]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_ite_eq]
  exact if_congr mem_range rfl rfl

theorem sourceSum_le_grid {d : ℕ} (b : Fin 6) (q : ℕ) (K : ℕ → R)
    (φ : ℕ → R →ₗ[ℝ] ℝ) (f : (Fin d → ℕ) → ℝ) (hf : ∀ j, 0 ≤ f j)
    (h : ∀ j : Fin d → ℕ, total j < N → rowMass b q j ≤ φ (total j) (productAt K j)) :
    sourceSum b q f ≤ applyGrid N d K φ f := by
  refine sum_le_sum ?_
  intro j _
  split
  · rename_i hj
    exact mul_le_mul_of_nonneg_right (h _ hj) (hf _)
  · exact le_rfl

end
end Physical186
end

section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ}

def firstMark {R : Type*} [CommSemiring R] (a b : R) : R[X] := C a + C b * X

theorem coeff_one_marked {R : Type*} [CommSemiring R] (A B : Fin d → R) :
    (∏ i, firstMark (A i) (B i)).coeff 1 =
      ∑ i, ∏ k, if i = k then B k else A k := by
  have h (p : R[X]) : p.coeff 1 = (derivative p).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [h,derivative_prod_finset,eval_finsetSum]
  refine sum_congr rfl ?_
  intro i _
  rw [eval_mul,eval_prod,← prod_erase_mul univ (fun a => if i = a then B a else A a)
    (mem_univ i)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl ?_
    intro a ha
    have hn := (mem_erase.mp ha).1
    simp [firstMark,Ne.symm hn]
  · simp [firstMark]

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

def readWeighted (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ) (r : ℕ) := W r • ψ

def reverseSum (n : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (r : ℕ) : R :=
  ∑ a : Fin n, if r + a.val < n then W (r + a.val) • K a else 0

def readErased (n : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ) (r : ℕ) :=
  facePrice r • ψ.comp (LinearMap.mul ℝ R (reverseSum n K W r))

theorem readErased_apply (n : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ)
    (r : ℕ) (x : R) (b : ℝ) :
    (if r < n then readErased n K W ψ r x * b else 0) =
      ∑ a : Fin n, if r + a.val < n then
        readWeighted W ψ (r+a.val) (K a * x) * (facePrice r * b) else 0 := by
  by_cases hr : r < n
  · rw [ite_eq_left hr]
    change facePrice r * ψ (reverseSum n K W r * x) * b = _
    simp only [reverseSum,sum_mul,map_sum,mul_sum]
    refine sum_congr rfl ?_
    intro a _
    split
    · rw [smul_mul_assoc,map_smul,smul_eq_mul,readWeighted,LinearMap.smul_apply,smul_eq_mul]
      ac_rfl
    · simp
  · rw [ite_eq_right hr]
    symm
    refine sum_eq_zero ?_
    intro a _
    exact ite_eq_right (by omega)

theorem total_insert_index {n : ℕ} (i : Fin 40) (a : Fin n) (j : Grid n 39) :
    total (natGrid (i.insertNth a j)) = total (natGrid j) + a.val := by
  rw [total,Fin.sum_univ_succAbove _ i]
  simp only [natGrid,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact add_comm _ _

omit [Algebra ℝ R] in
theorem product_insert_index {n : ℕ} (K : ℕ → R) (i : Fin 40) (a : Fin n) (j : Grid n 39) :
    productAt K (natGrid (i.insertNth a j)) = K a * productAt K (natGrid j) := by
  rw [productAt,Fin.prod_univ_succAbove _ i]
  simp only [productAt,natGrid,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem remove_insert_index {n : ℕ} (i : Fin 40) (a : Fin n) (j : Grid n 39) :
    i.removeNth (natGrid (i.insertNth a j)) = natGrid j := by
  funext k
  simp only [Fin.removeNth,natGrid,Fin.insertNth_apply_succAbove]

theorem applyGrid_erased (n : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ)
    (b : Fin 6) (i : Fin 40) :
    applyGrid n 40 K (readWeighted W ψ) (erasedFace b i) =
      applyGrid n 39 K (readErased n K W ψ) (faceBound b) := by
  unfold applyGrid
  rw [← (Fin.insertNthEquiv (n := 39) (fun _ => Fin n) i).sum_comp,
    Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [readErased_apply]
  refine sum_congr rfl ?_
  intro a _
  simp only [Fin.insertNthEquiv_apply,total_insert_index,product_insert_index,erasedFace,
    remove_insert_index]

def faceContraction (n : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ) (b : Fin 6) :=
  let F (s : Fin 3) := contraction n 39 K φ (fun r => squareForm (prefixCoeff s r))
  F 2 + if b = 0 then F 1 else 0

theorem faceContraction_eq (n : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ) (b : Fin 6) :
    faceContraction n K φ b = applyGrid n 39 K φ (faceBound b) := by
  simp only [faceContraction,contraction_eq,applyGrid,faceBound,faceSquare_pair]
  by_cases hb : b = 0
  · rw [ite_eq_left hb,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [ite_eq_left hb]
    split <;> simp [mul_add]
  · simp only [hb,ite_false,add_zero]

theorem rootContraction_eq (n : ℕ) (K : ℕ → R) (φ : ℕ → R →ₗ[ℝ] ℝ) :
    contraction n 40 K φ outerTable = applyGrid n 40 K φ rootSquare := by
  rw [contraction_eq]
  refine congrArg (applyGrid n 40 K φ) ?_
  funext j
  exact (body_pair j).symm

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

def Dominates (b : Fin 6) (q d : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ) :=
  ∀ j : Fin d → ℕ, total j < N → rowMass b q j ≤ W (total j) * ψ (productAt K j)

def rootUpper (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ) :=
  40 * contraction N 40 K (readWeighted W ψ) outerTable / trialPhysicalNormalizer

def outerFaceUpper (b : Fin 6) (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ) :=
  40 * faceContraction N K (readErased N K W ψ) b / trialPhysicalNormalizer

def innerFaceUpper (b : Fin 6) (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ) :=
  40 * faceContraction N K (readWeighted W ψ) b / trialPhysicalNormalizer

theorem outer_contraction {b : Fin 6} {q : ℕ} (hb : b.val < 2)
    {K : ℕ → R} {W : ℕ → ℝ} {ψ : R →ₗ[ℝ] ℝ} (h : Dominates b q 40 K W ψ) :
    physicalSourceOuterRoot b q ≤ rootUpper K W ψ ∧
    physicalSourceOuterFace b q ≤ outerFaceUpper b K W ψ := by
  constructor
  · refine (source_root_bound q hb).trans ?_
    rw [rootUpper,rootContraction_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (sourceSum_le_grid _ _ _ _ _ (fun j => sq_nonneg _) h) (by norm_num))
      normalizer_nonneg
  · refine (source_outer_face_bound q hb).trans ?_
    rw [outerFaceUpper,faceContraction_eq]
    refine div_le_div_of_nonneg_right ?_ normalizer_nonneg
    let tgt := applyGrid N 39 K (readErased N K W ψ) (faceBound b)
    have hsum : 40 * tgt = ∑ _i : Fin 40, tgt := by simp
    rw [hsum]
    refine sum_le_sum ?_
    intro i _
    refine (sourceSum_le_grid b q K (readWeighted W ψ) (erasedFace b i) ?_ h).trans
      (applyGrid_erased N K W ψ b i).le
    intro j
    exact mul_nonneg (facePrice_range _).1 (faceBound_nonneg _ _)

theorem inner_contraction {b : Fin 6} {q : ℕ} (hb : 2 ≤ b.val)
    {K : ℕ → R} {W : ℕ → ℝ} {ψ : R →ₗ[ℝ] ℝ} (h : Dominates b q 39 K W ψ) :
    physicalSourceInnerMass b q ≤ innerFaceUpper b K W ψ := by
  refine (source_inner_face_bound q hb).trans ?_
  rw [innerFaceUpper,faceContraction_eq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sourceSum_le_grid _ _ _ _ _ (faceBound_nonneg _) h) (by norm_num))
    normalizer_nonneg

end
end Physical186
end

section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

def linearMark (K L : ℕ → ℝ) (j : ℕ) : ℝ[X] := C (K j) + C (L j) * X

theorem linearMark_coeff {d : ℕ} (j : Fin d → ℕ) (K L : ℕ → ℝ) :
    (productAt (linearMark K L) j).coeff 1 = singleMark j K L :=
  coeff_one_marked (fun i => K (j i)) (fun i => L (j i))

theorem low_dominates {b : Fin 6} {q : ℕ} (d : ℕ) (hk : physicalSourceComponentKind b q = 0)
    {K L : ℕ → ℝ} (hK : ∀ i, lowBase b q i ≤ K i) (hL : ∀ i, lowWitness b q i ≤ L i) :
    Dominates b q d (linearMark K L) (lowRadial b q d) (lcoeff ℝ 1) := by
  intro j _
  rw [lcoeff_apply,linearMark_coeff]
  exact low_mass_upper hk hK hL _

theorem low_outer_upper {b : Fin 6} {q : ℕ} (hb : b.val < 2)
    (hk : physicalSourceComponentKind b q = 0)
    {K L : ℕ → ℝ} (hK : ∀ i, lowBase b q i ≤ K i) (hL : ∀ i, lowWitness b q i ≤ L i) :
    physicalSourceOuterRoot b q ≤
      rootUpper (linearMark K L) (lowRadial b q 40) (lcoeff ℝ 1) ∧
    physicalSourceOuterFace b q ≤
      outerFaceUpper b (linearMark K L) (lowRadial b q 40) (lcoeff ℝ 1) :=
  outer_contraction hb (low_dominates _ hk hK hL)

theorem low_inner_upper {b : Fin 6} {q : ℕ} (hb : 2 ≤ b.val)
    (hk : physicalSourceComponentKind b q = 0)
    {K L : ℕ → ℝ} (hK : ∀ i, lowBase b q i ≤ K i) (hL : ∀ i, lowWitness b q i ≤ L i) :
    physicalSourceInnerMass b q ≤
      innerFaceUpper b (linearMark K L) (lowRadial b q 39) (lcoeff ℝ 1) :=
  inner_contraction hb (low_dominates _ hk hK hL)

theorem low_outer {b : Fin 6} {q : ℕ} (hb : b.val < 2)
    (hk : physicalSourceComponentKind b q = 0) :
    physicalSourceOuterRoot b q ≤
      rootUpper (linearMark (lowBase b q) (lowWitness b q)) (lowRadial b q 40) (lcoeff ℝ 1) ∧
    physicalSourceOuterFace b q ≤
      outerFaceUpper b (linearMark (lowBase b q) (lowWitness b q)) (lowRadial b q 40)
        (lcoeff ℝ 1) :=
  low_outer_upper hb hk (fun _ => le_rfl) (fun _ => le_rfl)

theorem low_inner {b : Fin 6} {q : ℕ} (hb : 2 ≤ b.val)
    (hk : physicalSourceComponentKind b q = 0) :
    physicalSourceInnerMass b q ≤
      innerFaceUpper b (linearMark (lowBase b q) (lowWitness b q)) (lowRadial b q 39)
        (lcoeff ℝ 1) :=
  low_inner_upper hb hk (fun _ => le_rfl) (fun _ => le_rfl)

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset MeasureTheory
open scoped Classical ENNReal

namespace Physical186
noncomputable section

variable {d : ℕ}

def countN (a : ℝ) (X : Config) := ⌊(oneCount X).real (Set.Ioi a)⌋₊

theorem countN_measurable (a : ℝ) : Measurable (countN a) :=
  ((Measure.measurable_coe measurableSet_Ioi).comp measurable_oneCount).ennreal_toReal.nat_floor

theorem oneCount_tail {a : ℝ} (ha : 0 < a) (Y : Config) (n : ℕ) (x : Fin n → ℝ)
    (hY : Y.restrict (Set.Ioc 0 a) = Y) (hx : ∀ i, a < x i) :
    (oneCount (Y + weightedEmpirical n x)).real (Set.Ioi a) = (n : ℝ) := by
  have he := physicalSourceCountMeasure_finite_tail 1 a ha (fun _ => Y) (fun _ => n)
    (fun _ => x) (fun _ => hY) (fun _ i => hx i)
  have h := congrArg (fun ν : Measure ℝ => ν Set.univ) he
  rw [Measure.restrict_apply_univ,Fin.sum_univ_one,sum_apply] at h
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  rw [Measure.real,oneCount,h,ENNReal.toReal_natCast]

theorem countN_ae {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᵐ X ∂productLaw d, ∀ i,
      (oneCount (X i)).real (Set.Ioi a) = (countN a (X i) : ℝ) := by
  refine trialPhysical_ae_finite_tail_elim_of_ae a ha d _ (fun _ => True) ?_
    (ae_of_all _ fun _ => trivial) ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter ?_
    intro i
    have hm := ((Measure.measurable_coe (measurableSet_Ioi (a := a))).comp
      measurable_oneCount).ennreal_toReal
    have hcast : Measurable (fun X : Config => (countN a X : ℝ)) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (countN_measurable a)
    exact measurableSet_eq_fun (hm.comp (measurable_pi_apply i))
      (hcast.comp (measurable_pi_apply i))
  · intro Y n x hY hx _ i
    dsimp only [countN]
    rw [oneCount_tail ha (Y i) (n i) (x i) (hY i) (fun k => (hx i k).1),Nat.floor_natCast]

theorem countN_sum_ae {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᵐ X ∂productLaw d, ⌊(physicalSourceCountMeasure X).real (Set.Ioi a)⌋₊ =
      ∑ i, countN a (X i) := by
  filter_upwards [countN_ae ha d] with X hx
  rw [count_real_sum ha (Set.Subset.rfl)]
  simp only [hx,← Nat.cast_sum,Nat.floor_natCast]

def chooseCount (a : ℝ) (k : ℕ) (X : Config) : ℝ := (countN a X).choose k

theorem chooseCount_integrable {a : ℝ} (ha : 0 < a) (k c j : ℕ) :
    IntegrableOn (chooseCount a k) (capCell c j) trialPhysicalMeasure := by
  have hm : Measurable (chooseCount a k) :=
    (measurable_of_countable (fun n : ℕ => (n.choose k : ℝ))).comp (countN_measurable a)
  refine (integrable_const (((((j : ℝ) + 1) * (trialMesh:ℝ)) / a)^k)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurable_capCell c j)] with X hx
  have hX : (countN a X : ℝ) ≤ ((j : ℝ) + 1) * (trialMesh:ℝ) / a :=
    (Nat.floor_le measureReal_nonneg).trans <| (oneCount_Ioi ha X).2.trans <|
      div_le_div_of_nonneg_right ((cellIndex_iff X j).mp hx.1).2.le ha.le
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (show ((countN a X).choose k : ℝ) ≤ (countN a X : ℝ)^k by
    exact_mod_cast Nat.choose_le_pow _ _).trans <| pow_le_pow_left₀ (Nat.cast_nonneg _) hX k

end
end Physical186
end

section
open PrimeGap186 Finset Polynomial MeasureTheory
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ}

theorem coeff_product {R : Type*} [CommSemiring R] (m : ℕ) (P : Fin d → R[X]) :
    (∏ i, P i).coeff m = ∑ l ∈ finsuppAntidiag (univ : Finset (Fin d)) m,
      ∏ i, (P i).coeff (l i) := by
  rw [← Polynomial.coeff_coe,← coeToPowerSeries.ringHom_apply,map_prod,PowerSeries.coeff_prod]
  simp only [coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe]

theorem antidiag_le {m : ℕ} {l : Fin d →₀ ℕ} (hl : l ∈ finsuppAntidiag univ m) (i : Fin d) :
    l i ≤ m := by
  rw [← (mem_finsuppAntidiag.mp hl).1]
  exact single_le_sum (f := fun k => l k) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem choose_total (m : ℕ) (n : Fin d → ℕ) :
    ((∑ i, n i).choose m : ℝ) =
      ∑ l ∈ finsuppAntidiag (univ : Finset (Fin d)) m, ∏ i, ((n i).choose (l i) : ℝ) := by
  rw [← coeff_one_add_X_pow,← prod_pow_eq_pow_sum,coeff_product]
  simp only [coeff_one_add_X_pow]

def factorialMark (m : ℕ) (K : ℕ → ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (m+1), C (K k j) * X ^ k

theorem factorialMark_coeff (m : ℕ) (K : ℕ → ℕ → ℝ) (j : Fin d → ℕ) :
    (productAt (factorialMark m K) j).coeff m =
      ∑ l ∈ finsuppAntidiag (univ : Finset (Fin d)) m, ∏ i, K (l i) (j i) := by
  rw [productAt,coeff_product]
  refine sum_congr rfl ?_
  intro l hl
  refine prod_congr rfl ?_
  intro i _
  simp only [factorialMark,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq]
  exact ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (antidiag_le hl i)))

theorem factorialMark_mono (m : ℕ) {K L : ℕ → ℕ → ℝ}
    (h : ∀ k ≤ m, ∀ a, 0 ≤ K k a ∧ K k a ≤ L k a) (j : Fin d → ℕ) :
    (productAt (factorialMark m K) j).coeff m ≤ (productAt (factorialMark m L) j).coeff m := by
  rw [factorialMark_coeff,factorialMark_coeff]
  refine sum_le_sum ?_
  intro l hl
  exact prod_le_prod₀ (fun i _ => (h _ (antidiag_le hl i) _).1)
    (fun i _ => (h _ (antidiag_le hl i) _).2)

def factorialKernel (a : ℝ) (c k : ℕ) : ℕ → ℝ := oneCellKernel c (chooseCount a k)

def factorialWeight (a : ℝ) (m : ℕ) (X : Fin d → Config) : ℝ :=
  (∑ i, countN a (X i)).choose m

theorem factorialKernel_nonneg (a : ℝ) (c k j : ℕ) : 0 ≤ factorialKernel a c k j :=
  integral_nonneg fun _ => Nat.cast_nonneg _

theorem factorial_cell {a : ℝ} (ha : 0 < a) (c m : ℕ) (j : Fin d → ℕ) :
    IntegrableOn (factorialWeight a m) (box c j) (productLaw d) ∧
    (∫ X in box c j, factorialWeight a m X ∂productLaw d) =
      (productAt (factorialMark m (factorialKernel a c)) j).coeff m := by
  have he (X : Fin d → Config) : factorialWeight a m X =
      ∑ l ∈ finsuppAntidiag (univ : Finset (Fin d)) m,
        ∏ i, chooseCount a (l i) (X i) := choose_total m (fun i => countN a (X i))
  let μ (i : Fin d) := trialPhysicalMeasure.restrict (capCell c (j i))
  have hμ : (productLaw d).restrict (box c j) = Measure.pi μ :=
    Measure.restrict_pi_pi _ _
  have hI (l : Fin d →₀ ℕ) : Integrable
      (fun X : Fin d → Config => ∏ i, chooseCount a (l i) (X i)) (Measure.pi μ) :=
    Integrable.fintype_prod (f := fun i => chooseCount a (l i))
      (fun i => chooseCount_integrable ha _ _ _)
  rw [IntegrableOn,hμ,funext he]
  refine ⟨integrable_finsetSum _ (fun l _ => hI l),?_⟩
  rw [integral_finsetSum _ (fun l _ => hI l),factorialMark_coeff]
  refine sum_congr rfl ?_
  intro l _
  exact integral_fintype_prod_eq_prod (fun i => chooseCount a (l i))

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial MeasureTheory
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ}

def splitPoint (b : Fin 6) : ℝ := (physicalSourceGroup b).split

theorem splitPoint_pos (b : Fin 6) : 0 < splitPoint b :=
  Rat.cast_pos.mpr (physicalSource_fixed_cutoffs b).2.1

def highKernel (b : Fin 6) := factorialKernel (splitPoint b) (hardCap b)

theorem high_pointwise {b : Fin 6} {q : ℕ}
    (hk : physicalSourceComponentKind b q = 2) :
    ∀ᵐ X ∂productLaw d, physicalSourceCover b q X ≤
      physicalSourceRadialMask b q d (total (coords X)) * factorialWeight (splitPoint b) 3 X := by
  filter_upwards [countN_sum_ae (splitPoint_pos b) d] with X h
  let r := total (coords X)
  by_cases hcap : fits (physicalSourceAlignedCapIndex b r) X
  · have he : physicalSourceCover b q X = physicalSourceRadialMask b q d r *
        (Nat.choose ⌊(physicalSourceCountMeasure X).real (Set.Ioi (splitPoint b))⌋₊ 3 : ℝ) := by
      unfold physicalSourceCover
      dsimp only
      simp only [hk,show ¬ (2:ℕ) = 0 by decide,show ¬ (2:ℕ) = 1 by decide,ite_false]
      exact ite_eq_left hcap
    rw [he,h]
    exact le_rfl
  · have h0 : physicalSourceCover b q X = 0 := ite_eq_right hcap
    rw [h0]
    exact mul_nonneg (mask_nonneg _ _ _ _) (Nat.cast_nonneg _)

theorem high_mass {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 2)
    (j : Fin d → ℕ) :
    rowMass b q j ≤ physicalSourceRadialMask b q d (total j) *
      (productAt (factorialMark 3 (highKernel b)) j).coeff 3 := by
  obtain ⟨hi,he⟩ := factorial_cell (splitPoint_pos b) (hardCap b) 3 j
  obtain ⟨_,_,_,hc⟩ := physicalSourceCover_regular b q d
  unfold rowMass highKernel
  rw [← he,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (fun X => (hc X).1)) (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem (measurable_box (hardCap b) j),
      ae_restrict_of_ae (high_pointwise hk (d := d))] with X hx h
  rwa [((mem_box _ _ _).mp hx).1] at h

theorem high_dominates {b : Fin 6} {q : ℕ} (d : ℕ)
    (hk : physicalSourceComponentKind b q = 2) {K : ℕ → ℕ → ℝ}
    (hK : ∀ k ≤ 3, ∀ a, highKernel b k a ≤ K k a) :
    Dominates b q d (factorialMark 3 K) (physicalSourceRadialMask b q d) (lcoeff ℝ 3) := by
  intro j _
  refine (high_mass hk j).trans <| mul_le_mul_of_nonneg_left ?_ (mask_nonneg _ _ _ _)
  rw [lcoeff_apply]
  exact factorialMark_mono 3 (fun k hk a =>
    ⟨factorialKernel_nonneg _ _ _ _,hK k hk a⟩) j

theorem high_outer {b : Fin 6} {q : ℕ} (hb : b.val < 2)
    (hk : physicalSourceComponentKind b q = 2) :
    physicalSourceOuterRoot b q ≤ rootUpper (factorialMark 3 (highKernel b))
      (physicalSourceRadialMask b q 40) (lcoeff ℝ 3) ∧
    physicalSourceOuterFace b q ≤ outerFaceUpper b (factorialMark 3 (highKernel b))
      (physicalSourceRadialMask b q 40) (lcoeff ℝ 3) :=
  outer_contraction hb (high_dominates _ hk (fun _ _ _ => le_rfl))

theorem high_inner {b : Fin 6} {q : ℕ} (hb : 2 ≤ b.val)
    (hk : physicalSourceComponentKind b q = 2) :
    physicalSourceInnerMass b q ≤ innerFaceUpper b (factorialMark 3 (highKernel b))
      (physicalSourceRadialMask b q 39) (lcoeff ℝ 3) :=
  inner_contraction hb (high_dominates _ hk (fun _ _ _ => le_rfl))

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset MeasureTheory
open scoped Classical ENNReal

namespace Physical186
noncomputable section

structure RankBand where
  lo : ℝ
  hi : ℝ
  top : ℝ
  m : ℝ
  hlo : 0 < lo
  htop : hi < top
  hm : 0 < m

namespace RankBand

variable (B : RankBand)

def threshold (q : ℝ) := (B.top - q) / B.m

theorem anti : Antitone B.threshold :=
  fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_left h B.top) B.hm.le

theorem threshold_pos : 0 < B.threshold B.hi := div_pos (sub_pos.mpr B.htop) B.hm

abbrev accepts (ν : Measure ℝ) (q : ℝ) :=
  ν (Set.Ioi q) = 0 ∧ 2 ≤ ν.real (Set.Ioc (B.threshold q) q)

def point (ν : Measure ℝ) (q : ℝ) : ℝ := if B.accepts ν q then 1 else 0

def charge (ν : Measure ℝ) : ℝ := ∫ q in Set.Ioc B.lo B.hi, B.point ν q ∂ν

theorem point_range (ν : Measure ℝ) (q : ℝ) : 0 ≤ B.point ν q ∧ B.point ν q ≤ 1 := by
  unfold point
  split <;> norm_num

theorem charge_nonneg (ν : Measure ℝ) : 0 ≤ B.charge ν :=
  integral_nonneg (fun q => (B.point_range ν q).1)

theorem integrable_point (ν : Measure ℝ) (X : Config) :
    IntegrableOn (B.point ν) (Set.Ioc B.lo B.hi) (oneCount X) := by
  have hb : oneCount X (Set.Ioc B.lo B.hi) ≠ ∞ :=
    ne_top_of_le_ne_top (oneCount_Ioi B.hlo X).1 (measure_mono (fun _ h => h.1))
  have : IsFiniteMeasure ((oneCount X).restrict (Set.Ioc B.lo B.hi)) :=
    isFiniteMeasure_restrict.mpr hb
  have ht : Antitone (fun q : ℝ => ν (Set.Ioi q)) :=
    fun _ _ h => measure_mono (Set.Ioi_subset_Ioi h)
  have hw : Monotone (fun q : ℝ => ν (Set.Ioc (B.threshold q) q)) :=
    fun _ _ h => measure_mono (Set.Ioc_subset_Ioc (B.anti h) h)
  have hp : Measurable (B.point ν) :=
    Measurable.ite ((measurableSet_eq_fun ht.measurable measurable_const).inter
      (measurableSet_le measurable_const hw.measurable.ennreal_toReal))
      measurable_const measurable_const
  refine (integrable_const (1:ℝ)).mono' hp.aestronglyMeasurable (ae_of_all _ ?_)
  intro q
  rw [Real.norm_eq_abs,abs_of_nonneg (B.point_range _ _).1]
  exact (B.point_range _ _).2

def ordinary (X : Config) : ℝ := if oneCount X (Set.Ioi B.hi) = 0 then 1 else 0

def owner (X : Config) : ℝ :=
  if (oneCount X).real (Set.Ioi (B.threshold B.lo)) < 2 then mark B.lo B.hi X else 0

def other (X : Config) : ℝ :=
  if oneCount X (Set.Ioi (B.threshold B.hi)) ≠ 0 then B.ordinary X else 0

def same (X : Config) : ℝ := B.charge (oneCount X)

theorem ordinary_range (X : Config) : 0 ≤ B.ordinary X ∧ B.ordinary X ≤ 1 := by
  unfold ordinary
  split <;> norm_num

theorem owner_range (X : Config) : 0 ≤ B.owner X ∧ B.owner X ≤ (X.mass : ℝ) / B.lo := by
  have hc := oneCount_Ioi B.hlo X
  have hb : mark B.lo B.hi X ≤ (X.mass : ℝ) / B.lo :=
    (measureReal_mono (s₁ := Set.Ioc B.lo B.hi) (s₂ := Set.Ioi B.lo)
      (fun _ h => h.1) hc.1).trans hc.2
  unfold owner
  split
  · exact ⟨measureReal_nonneg,hb⟩
  · exact ⟨le_rfl,measureReal_nonneg.trans hb⟩

theorem other_range (X : Config) : 0 ≤ B.other X ∧ B.other X ≤ 1 := by
  unfold other
  split <;> [exact B.ordinary_range X;exact ⟨le_rfl,zero_le_one⟩]

theorem same_regular :
    Measurable B.same ∧ ∀ X, 0 ≤ B.same X ∧ B.same X ≤ (X.mass : ℝ) / B.lo := by
  obtain ⟨hm,h⟩ := physicalSource_rank_cover_regular 1 _ _ _ _ B.hm B.hlo B.htop
  refine ⟨hm.comp (show Measurable (fun X : Config => fun _ : Fin 1 => X) from
    Measurable.of_eval (fun _ => measurable_id)),?_⟩
  intro X
  have hh := h (fun _ => X)
  rw [Fin.sum_univ_one] at hh
  exact hh

theorem ordinary_measurable : Measurable B.ordinary :=
  Measurable.ite (measurableSet_eq_fun
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_oneCount) measurable_const)
    measurable_const measurable_const

theorem owner_measurable : Measurable B.owner :=
  Measurable.ite (measurableSet_lt
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_oneCount).ennreal_toReal
    measurable_const) (mark_measurable _ _) measurable_const

theorem other_measurable : Measurable B.other :=
  Measurable.ite (measurableSet_eq_fun
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_oneCount) measurable_const).compl
    B.ordinary_measurable measurable_const

end RankBand
end
end Physical186
end

section
open PrimeGap186 Finset MeasureTheory
open scoped Classical ENNReal

namespace Physical186
noncomputable section
namespace RankBand

variable (B : RankBand) {d : ℕ}

def separate (X : Fin d → Config) (i : Fin d) : Prop :=
  (oneCount (X i)).real (Set.Ioi (B.threshold B.lo)) < 2 ∧
    ∃ k, k ≠ i ∧ oneCount (X k) (Set.Ioi (B.threshold B.hi)) ≠ 0

theorem all_small {X : Fin d → Config} {q : ℝ}
    (h : B.accepts (physicalSourceCountMeasure X) q) (i : Fin d) :
    oneCount (X i) (Set.Ioi q) = 0 := by
  have hh := h.1
  rw [count_sum,sum_apply] at hh
  exact nonpos_iff_eq_zero.mp ((single_le_sum
    (f := fun k => oneCount (X k) (Set.Ioi q)) (fun _ _ => bot_le) (mem_univ i)).trans hh.le)

theorem all_ordinary {X : Fin d → Config} {q : ℝ} (hq : q ∈ Set.Ioc B.lo B.hi)
    (h : B.accepts (physicalSourceCountMeasure X) q) (i : Fin d) :
    B.ordinary (X i) = 1 :=
  ite_eq_left (measure_mono_null (Set.Ioi_subset_Ioi hq.2) (B.all_small h i))

theorem owner_accepts {X : Fin d → Config} {i : Fin d} (hn : ¬ B.separate X i)
    {q : ℝ} (hq : q ∈ Set.Ioc B.lo B.hi)
    (h : B.accepts (physicalSourceCountMeasure X) q) :
    B.accepts (oneCount (X i)) q := by
  have hq0 := B.all_small h i
  refine ⟨hq0,?_⟩
  have hp := B.threshold_pos.trans_le (B.anti hq.2)
  by_cases hlarge : 2 ≤ (oneCount (X i)).real (Set.Ioi (B.threshold B.lo))
  · have htail : oneCount (X i) (Set.Ioi (B.threshold B.lo)) ≤
        oneCount (X i) (Set.Ioc (B.threshold q) q) := by
      calc
        _ ≤ oneCount (X i) (Set.Ioi (B.threshold q)) :=
          measure_mono (Set.Ioi_subset_Ioi (B.anti hq.1.le))
        _ ≤ oneCount (X i) (Set.Ioc (B.threshold q) q ∪ Set.Ioi q) :=
          measure_mono Set.Ioi_subset_Ioc_union_Ioi
        _ ≤ _ := (measure_union_le _ _).trans (by rw [hq0,add_zero])
    exact hlarge.trans (ENNReal.toReal_mono
      (ne_top_of_le_ne_top (oneCount_Ioi hp (X i)).1
        (measure_mono (fun _ hmem => hmem.1))) htail)
  have he : (physicalSourceCountMeasure X).real (Set.Ioc (B.threshold q) q) =
      (oneCount (X i)).real (Set.Ioc (B.threshold q) q) := by
    rw [count_real_sum (s := Set.Ioc (B.threshold q) q) hp (fun _ hmem => hmem.1)]
    refine Fintype.sum_eq_single i ?_
    intro k hk
    have hzero : oneCount (X k) (Set.Ioi (B.threshold B.hi)) = 0 := by
      by_contra hne
      exact hn ⟨lt_of_not_ge hlarge,k,hk,hne⟩
    have hz : oneCount (X k) (Set.Ioc (B.threshold q) q) = 0 :=
      measure_mono_null (fun _ hmem => (B.anti hq.2).trans_lt hmem.1) hzero
    rw [Measure.real,hz,ENNReal.toReal_zero]
  exact h.2.trans he.le

def leg (i k a : Fin d) : Config → ℝ :=
  if i = a then (if i = k then B.same else B.owner)
  else if k = a then B.other else B.ordinary

theorem leg_nonneg (i k a : Fin d) (X : Config) : 0 ≤ B.leg i k a X := by
  unfold leg
  split_ifs
  · exact (B.same_regular.2 X).1
  · exact (B.owner_range X).1
  · exact (B.other_range X).1
  · exact (B.ordinary_range X).1

def ownerCost (X : Fin d → Config) (i : Fin d) := ∑ k : Fin d, ∏ a, B.leg i k a (X a)

theorem ownerCost_nonneg (X : Fin d → Config) (i : Fin d) : 0 ≤ B.ownerCost X i :=
  sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => B.leg_nonneg _ _ _ _))

theorem ownerCost_term (X : Fin d → Config) (i k : Fin d) :
    (∏ a, B.leg i k a (X a)) ≤ B.ownerCost X i :=
  single_le_sum (f := fun k => ∏ a, B.leg i k a (X a))
    (fun _ _ => prod_nonneg (fun _ _ => B.leg_nonneg _ _ _ _)) (mem_univ k)

theorem ownerCost_same {X : Fin d → Config} (h : ∀ i, B.ordinary (X i) = 1) (i : Fin d) :
    B.same (X i) ≤ B.ownerCost X i := by
  refine le_trans ?_ (B.ownerCost_term X i i)
  rw [Fintype.prod_eq_single i]
  · simp [leg]
  · intro k hk
    simp [leg,Ne.symm hk,h]

theorem ownerCost_separate {X : Fin d → Config} (h : ∀ i, B.ordinary (X i) = 1)
    {i : Fin d} (he : B.separate X i) :
    mark B.lo B.hi (X i) ≤ B.ownerCost X i := by
  obtain ⟨hlo,k,hk,ht⟩ := he
  refine le_trans ?_ (B.ownerCost_term X i k)
  rw [Fintype.prod_eq_single i]
  · simp only [leg,ite_true,Ne.symm hk,ite_false,owner,hlo,le_rfl]
  · intro a ha
    by_cases heq : k = a
    · subst a
      simp [leg,Ne.symm ha,other,ht,h]
    · simp [leg,Ne.symm ha,heq,h]

theorem owner_integral_le (X : Fin d → Config) (i : Fin d) :
    (∫ q in Set.Ioc B.lo B.hi, B.point (physicalSourceCountMeasure X) q ∂oneCount (X i)) ≤
      B.ownerCost X i := by
  by_cases hex : ∃ q ∈ Set.Ioc B.lo B.hi, B.accepts (physicalSourceCountMeasure X) q
  swap
  · have hz (q : ℝ) (hq : q ∈ Set.Ioc B.lo B.hi) :
        B.point (physicalSourceCountMeasure X) q = 0 :=
      ite_eq_right (fun ha => hex ⟨q,hq,ha⟩)
    rw [setIntegral_congr_fun measurableSet_Ioc hz]
    simp only [integral_zero]
    exact B.ownerCost_nonneg X i
  obtain ⟨q,hq,ha⟩ := hex
  have ho := B.all_ordinary hq ha
  by_cases he : B.separate X i
  · refine le_trans ?_ (B.ownerCost_separate ho he)
    have hf : oneCount (X i) (Set.Ioc B.lo B.hi) ≠ ∞ :=
      ne_top_of_le_ne_top (oneCount_Ioi B.hlo _).1 (measure_mono (fun _ h => h.1))
    have : IsFiniteMeasure ((oneCount (X i)).restrict (Set.Ioc B.lo B.hi)) :=
      isFiniteMeasure_restrict.mpr hf
    rw [mark,← setIntegral_one_eq_measureReal]
    exact integral_mono (B.integrable_point _ _) (integrable_const _) (fun _ =>
      (B.point_range _ _).2)
  refine le_trans ?_ (B.ownerCost_same ho i)
  refine integral_mono_ae (B.integrable_point _ _) (B.integrable_point _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  by_cases h : B.accepts (physicalSourceCountMeasure X) u
  · rw [point,point,ite_eq_left h,ite_eq_left (B.owner_accepts he hu h)]
  · rw [point,ite_eq_right h]
    exact (B.point_range _ _).1

theorem charge_le (X : Fin d → Config) :
    B.charge (physicalSourceCountMeasure X) ≤ ∑ i, B.ownerCost X i := by
  have hμ : (physicalSourceCountMeasure X).restrict (Set.Ioc B.lo B.hi) =
      ∑ i, (oneCount (X i)).restrict (Set.Ioc B.lo B.hi) := by
    rw [count_sum,← Measure.sum_fintype,Measure.restrict_sum _ measurableSet_Ioc,
      Measure.sum_fintype]
  rw [charge,hμ,integral_finsetSum_measure (fun i _ => B.integrable_point _ (X i))]
  exact sum_le_sum (fun i _ => B.owner_integral_le X i)

end RankBand
end
end Physical186
end

section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ}

abbrev TwoTags := Polynomial (Polynomial ℝ)

def bothTags : TwoTags →ₗ[ℝ] ℝ :=
  (lcoeff ℝ 1).comp ((lcoeff (Polynomial ℝ) 1).restrictScalars ℝ)

structure Palm where
  ordinary : ℕ → ℝ
  owner : ℕ → ℝ
  other : ℕ → ℝ
  same : ℕ → ℝ

namespace Palm

variable (P : Palm)

def poly (j : ℕ) : TwoTags :=
  firstMark (firstMark (P.ordinary j) (P.other j)) (firstMark (P.owner j) (P.same j))

def leg (i k a : Fin d) (j : ℕ) :=
  if i = a then (if i = k then P.same j else P.owner j)
  else if k = a then P.other j else P.ordinary j

theorem coeff_both (j : Fin d → ℕ) :
    bothTags (productAt P.poly j) = ∑ i, ∑ k, ∏ a, P.leg i k a (j a) := by
  change ((productAt P.poly j).coeff 1).coeff 1 = _
  rw [productAt]
  unfold poly
  rw [coeff_one_marked,finsetSum_coeff]
  refine sum_congr rfl ?_
  intro i _
  let A (a : Fin d) := if i = a then P.owner (j a) else P.ordinary (j a)
  let B (a : Fin d) := if i = a then P.same (j a) else P.other (j a)
  have he (a : Fin d) : (if i = a then firstMark (P.owner (j a)) (P.same (j a))
      else firstMark (P.ordinary (j a)) (P.other (j a))) = firstMark (A a) (B a) := by
    unfold A B
    split <;> rfl
  simp_rw [he]
  rw [coeff_one_marked]
  refine sum_congr rfl ?_
  intro k _
  refine prod_congr rfl ?_
  intro a _
  unfold A B leg
  split_ifs <;> first | rfl | grind

def Encloses (Q : Palm) : Prop :=
  ∀ j, (0 ≤ P.ordinary j ∧ P.ordinary j ≤ Q.ordinary j) ∧
    (0 ≤ P.owner j ∧ P.owner j ≤ Q.owner j) ∧
    (0 ≤ P.other j ∧ P.other j ≤ Q.other j) ∧
    (0 ≤ P.same j ∧ P.same j ≤ Q.same j)

theorem monotone {Q : Palm} (h : P.Encloses Q) (j : Fin d → ℕ) :
    bothTags (productAt P.poly j) ≤ bothTags (productAt Q.poly j) := by
  rw [coeff_both,coeff_both]
  refine sum_le_sum ?_
  intro i _
  refine sum_le_sum ?_
  intro k _
  have hl (a : Fin d) : 0 ≤ P.leg i k a (j a) ∧ P.leg i k a (j a) ≤ Q.leg i k a (j a) := by
    obtain ⟨hA,hB,hC,hD⟩ := h (j a)
    unfold leg
    split_ifs <;> assumption
  exact prod_le_prod₀ (fun a _ => (hl a).1) (fun a _ => (hl a).2)

end Palm
end
end Physical186
end

section
open PrimeGap186 Finset MeasureTheory Polynomial
open scoped Classical

namespace Physical186
noncomputable section
namespace RankBand

variable (B : RankBand) {d : ℕ}

def kernel (c : ℕ) : Palm :=
  ⟨oneCellKernel c B.ordinary,oneCellKernel c B.owner,oneCellKernel c B.other,
    oneCellKernel c B.same⟩

theorem leg_integrable (c j : ℕ) (i k a : Fin d) :
    IntegrableOn (B.leg i k a) (capCell c j) trialPhysicalMeasure := by
  have f0 (f : Config → ℝ) (hm : Measurable f) (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
      IntegrableOn f (capCell c j) trialPhysicalMeasure := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
    intro X
    rw [Real.norm_eq_abs,abs_of_nonneg (h X).1]
    exact (h X).2
  have f1 (f : Config → ℝ) (hm : Measurable f) (h : ∀ X, 0 ≤ f X ∧ f X ≤ (X.mass : ℝ) / B.lo) :
      IntegrableOn f (capCell c j) trialPhysicalMeasure := by
    refine (integrable_const ((((j:ℝ)+1)*(trialMesh:ℝ))/B.lo)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurable_capCell c j)] with X hX
    rw [Real.norm_eq_abs,abs_of_nonneg (h X).1]
    exact (h X).2.trans
      (div_le_div_of_nonneg_right ((cellIndex_iff X j).mp hX.1).2.le B.hlo.le)
  unfold leg
  split_ifs
  · exact f1 B.same B.same_regular.1 B.same_regular.2
  · exact f1 B.owner B.owner_measurable B.owner_range
  · exact f0 B.other B.other_measurable B.other_range
  · exact f0 B.ordinary B.ordinary_measurable B.ordinary_range

theorem leg_integral (c j : ℕ) (i k a : Fin d) :
    (∫ X in capCell c j, B.leg i k a X ∂trialPhysicalMeasure) = (B.kernel c).leg i k a j := by
  unfold leg Palm.leg
  split_ifs <;> rfl

def chargeWeight (X : Fin d → Config) := ∑ i, B.ownerCost X i

theorem charge_cell (c : ℕ) (j : Fin d → ℕ) :
    IntegrableOn B.chargeWeight (box c j) (productLaw d) ∧
    (∫ X in box c j, B.chargeWeight X ∂productLaw d) =
      bothTags (productAt (B.kernel c).poly j) := by
  let μ (i : Fin d) := trialPhysicalMeasure.restrict (capCell c (j i))
  have hμ : (productLaw d).restrict (box c j) = Measure.pi μ :=
    Measure.restrict_pi_pi _ _
  have hI (i k : Fin d) : Integrable
      (fun X : Fin d → Config => ∏ a, B.leg i k a (X a)) (Measure.pi μ) :=
    Integrable.fintype_prod (f := B.leg i k) (fun a => B.leg_integrable c (j a) _ _ _)
  have hS (i : Fin d) : Integrable (fun X => B.ownerCost X i) (Measure.pi μ) :=
    integrable_finsetSum _ (fun k _ => hI i k)
  rw [IntegrableOn,hμ,Palm.coeff_both]
  refine ⟨integrable_finsetSum _ (fun i _ => hS i),?_⟩
  unfold chargeWeight
  rw [integral_finsetSum _ (fun i _ => hS i)]
  refine sum_congr rfl ?_
  intro i _
  unfold ownerCost
  rw [integral_finsetSum _ (fun k _ => hI i k)]
  refine sum_congr rfl ?_
  intro k _
  rw [integral_fintype_prod_eq_prod (B.leg i k)]
  exact prod_congr rfl (fun a _ => B.leg_integral c (j a) i k a)

end RankBand
end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset MeasureTheory Polynomial
open scoped Classical

namespace Physical186
noncomputable section

variable {d : ℕ} {b : Fin 6} {q : ℕ}

def rankBand (hk : physicalSourceComponentKind b q = 1) : RankBand := by
  have hj : q < physicalSourceRowCount b := by
    unfold physicalSourceComponentKind at hk
    unfold physicalSourceRowCount
    split_ifs at hk <;> omega
  obtain ⟨hm,_,hs⟩ := physicalSource_fixed_cutoffs b
  exact ⟨cutLo b q,cutHi b q,(physicalSourceGroup b).threshold,(physicalSourceGroup b).order,
    Rat.cast_pos.mpr ((hs q hj).1 (by omega)),
    Rat.cast_lt.mpr ((hs q hj).2 hk),Rat.cast_pos.mpr hm⟩

def rankKernel (hk : physicalSourceComponentKind b q = 1) : Palm := (rankBand hk).kernel (hardCap b)

theorem rank_pointwise (hk : physicalSourceComponentKind b q = 1) (X : Fin d → Config) :
    physicalSourceCover b q X ≤
      physicalSourceRadialMask b q d (total (coords X)) * (rankBand hk).chargeWeight X := by
  let r := total (coords X)
  let B := rankBand hk
  by_cases hcap : fits (physicalSourceAlignedCapIndex b r) X
  · have he : physicalSourceCover b q X =
        physicalSourceRadialMask b q d r * B.charge (physicalSourceCountMeasure X) := by
      unfold physicalSourceCover
      dsimp only
      simp only [hk,show ¬ (1:ℕ) = 0 by decide,ite_true,ite_false]
      exact ite_eq_left hcap
    rw [he]
    exact mul_le_mul_of_nonneg_left (B.charge_le X) (mask_nonneg _ _ _ _)
  · have h0 : physicalSourceCover b q X = 0 := ite_eq_right hcap
    rw [h0]
    exact mul_nonneg (mask_nonneg _ _ _ _)
      (sum_nonneg fun i _ => B.ownerCost_nonneg X i)

theorem rank_mass (hk : physicalSourceComponentKind b q = 1) (j : Fin d → ℕ) :
    rowMass b q j ≤ physicalSourceRadialMask b q d (total j) *
      bothTags (productAt (rankKernel hk).poly j) := by
  obtain ⟨hi,he⟩ := (rankBand hk).charge_cell (hardCap b) j
  obtain ⟨_,_,_,hc⟩ := physicalSourceCover_regular b q d
  unfold rowMass rankKernel
  rw [← he,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (fun X => (hc X).1)) (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem (measurable_box (hardCap b) j)] with X hx
  have h := rank_pointwise hk X
  rwa [((mem_box _ _ _).mp hx).1] at h

theorem rank_dominates (d : ℕ) (hk : physicalSourceComponentKind b q = 1) :
    Dominates b q d (rankKernel hk).poly (physicalSourceRadialMask b q d) bothTags :=
  fun j _ => rank_mass hk j

theorem rank_dominates_upper (d : ℕ) (hk : physicalSourceComponentKind b q = 1)
    {P : Palm} (hP : (rankKernel hk).Encloses P) :
    Dominates b q d P.poly (physicalSourceRadialMask b q d) bothTags := by
  intro j _
  exact (rank_mass hk j).trans <| mul_le_mul_of_nonneg_left
    (Palm.monotone _ hP j) (mask_nonneg _ _ _ _)

theorem rank_outer (hb : b.val < 2) (hk : physicalSourceComponentKind b q = 1) :
    physicalSourceOuterRoot b q ≤ rootUpper (rankKernel hk).poly
      (physicalSourceRadialMask b q 40) bothTags ∧
    physicalSourceOuterFace b q ≤ outerFaceUpper b (rankKernel hk).poly
      (physicalSourceRadialMask b q 40) bothTags :=
  outer_contraction hb (rank_dominates _ hk)

theorem rank_inner (hb : 2 ≤ b.val) (hk : physicalSourceComponentKind b q = 1) :
    physicalSourceInnerMass b q ≤ innerFaceUpper b (rankKernel hk).poly
      (physicalSourceRadialMask b q 39) bothTags :=
  inner_contraction hb (rank_dominates _ hk)

end
end Physical186
end

section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

def outerAmounts (b : Fin 6) (q : ℕ) : ℝ × ℝ :=
  if physicalSourceComponentKind b q = 0 then
    let K := linearMark (lowBase b q) (lowWitness b q)
    let W := lowRadial b q 40
    (rootUpper K W (lcoeff ℝ 1),outerFaceUpper b K W (lcoeff ℝ 1))
  else if hk : physicalSourceComponentKind b q = 1 then
    let K := (rankKernel hk).poly
    let W := physicalSourceRadialMask b q 40
    (rootUpper K W bothTags,outerFaceUpper b K W bothTags)
  else
    let K := factorialMark 3 (highKernel b)
    let W := physicalSourceRadialMask b q 40
    (rootUpper K W (lcoeff ℝ 3),outerFaceUpper b K W (lcoeff ℝ 3))

def innerAmount (b : Fin 6) (q : ℕ) : ℝ :=
  if physicalSourceComponentKind b q = 0 then
    innerFaceUpper b (linearMark (lowBase b q) (lowWitness b q)) (lowRadial b q 39) (lcoeff ℝ 1)
  else if hk : physicalSourceComponentKind b q = 1 then
    innerFaceUpper b (rankKernel hk).poly (physicalSourceRadialMask b q 39) bothTags
  else
    innerFaceUpper b (factorialMark 3 (highKernel b)) (physicalSourceRadialMask b q 39)
      (lcoeff ℝ 3)

theorem kind_high {b : Fin 6} {q : ℕ} (h0 : physicalSourceComponentKind b q ≠ 0)
    (h1 : physicalSourceComponentKind b q ≠ 1) : physicalSourceComponentKind b q = 2 := by
  unfold physicalSourceComponentKind at *
  split_ifs at * <;> omega

theorem outer_amounts {b : Fin 6} (hb : b.val < 2) (q : ℕ) :
    physicalSourceOuterRoot b q ≤ (outerAmounts b q).1 ∧
    physicalSourceOuterFace b q ≤ (outerAmounts b q).2 := by
  by_cases h0 : physicalSourceComponentKind b q = 0
  · rw [outerAmounts,ite_eq_left h0]
    exact low_outer hb h0
  rw [outerAmounts,ite_eq_right h0]
  by_cases h1 : physicalSourceComponentKind b q = 1
  · rw [dite_eq_left h1]
    exact rank_outer hb h1
  rw [dite_eq_right h1]
  exact high_outer hb (kind_high h0 h1)

theorem inner_amount {b : Fin 6} (hb : 2 ≤ b.val) (q : ℕ) :
    physicalSourceInnerMass b q ≤ innerAmount b q := by
  by_cases h0 : physicalSourceComponentKind b q = 0
  · rw [innerAmount,ite_eq_left h0]
    exact low_inner hb h0
  rw [innerAmount,ite_eq_right h0]
  by_cases h1 : physicalSourceComponentKind b q = 1
  · rw [dite_eq_left h1]
    exact rank_inner hb h1
  rw [dite_eq_right h1]
  exact high_inner hb (kind_high h0 h1)

def Imin : ℝ := 23685317816 / 10 ^ 24
def Imax : ℝ := 23685317890 / 10 ^ 24
def Jmin : ℝ := 90248755123 / 10 ^ 24

def OuterChecks (b : Fin 6) (T : List OuterBoundRow) : Prop :=
  ∀ j : Fin T.length, (outerAmounts b j.val).1 / Imin ≤ ((T.get j).2.1 : ℝ) / 10 ^ 18 ∧
    (outerAmounts b j.val).2 / Imin ≤ ((T.get j).2.2.1 : ℝ) / 10 ^ 18

def InnerChecks (b : Fin 6) (T : List InnerBoundRow) : Prop :=
  ∀ j : Fin T.length, innerAmount b j.val / Imin ≤ ((T.get j).1 : ℝ) / 10 ^ 18

structure SourceChecks : Prop where
  outerTwo : OuterChecks 0 outerOrderTwoBounds
  outerFive : OuterChecks 1 outerOrderFiveHalvesBounds
  baseTwo : InnerChecks 2 innerBaseOrderTwoBounds
  baseFive : InnerChecks 3 innerBaseOrderFiveHalvesBounds
  enlargedTwo : InnerChecks 4 innerEnlargedOrderTwoBounds
  enlargedFive : InnerChecks 5 innerEnlargedOrderFiveHalvesBounds

theorem OuterChecks.physical {b : Fin 6} {T : List OuterBoundRow} (h : OuterChecks b T)
    (hb : b.val < 2) (j : Fin T.length) :
    physicalSourceOuterRoot b j.val / Imin ≤ ((T.get j).2.1 : ℝ) / 10 ^ 18 ∧
    physicalSourceOuterFace b j.val / Imin ≤ ((T.get j).2.2.1 : ℝ) / 10 ^ 18 := by
  obtain ⟨hR,hF⟩ := outer_amounts hb j.val
  have hp : 0 ≤ Imin := by unfold Imin; positivity
  exact ⟨(div_le_div_of_nonneg_right hR hp).trans (h j).1,
    (div_le_div_of_nonneg_right hF hp).trans (h j).2⟩

theorem InnerChecks.physical {b : Fin 6} {T : List InnerBoundRow} (h : InnerChecks b T)
    (hb : 2 ≤ b.val) (j : Fin T.length) :
    physicalSourceInnerMass b j.val / Imin ≤ ((T.get j).1 : ℝ) / 10 ^ 18 := by
  have hp : 0 ≤ Imin := by unfold Imin; positivity
  exact (div_le_div_of_nonneg_right (inner_amount hb _) hp).trans (h j)

theorem SourceChecks.physical (h : SourceChecks)
    (hI : Imin ≤ trialIH ∧ trialIH ≤ Imax) (hJ : Jmin ≤ trialJLambdaH) :
    PhysicalIntegralBounds :=
  ⟨h.outerTwo.physical (by decide),h.outerFive.physical (by decide),
    h.baseTwo.physical (by decide),h.baseFive.physical (by decide),
    h.enlargedTwo.physical (by decide),h.enlargedFive.physical (by decide),
    hI.1,hI.2,hJ⟩

end
end Physical186
end

