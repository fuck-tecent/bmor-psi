import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Atoms03
open MeasureTheory Set
noncomputable section

def block (N : ℝ) := Icc 1 N
def total (μ : Measure ℝ) (t : ℝ) := μ.real (block t)
def pair (N : ℝ) (μ ν : Measure ℝ) := ∫ x in block N, total μ (N-x) ∂ν
def kernel (N x y : ℝ) : ℝ := if x+y ≤ N then 1 else 0

theorem area {N x : ℝ} (hx : x ∈ block N) (μ : Measure ℝ) :
    (∫ y in block N, kernel N x y ∂μ) = total μ (N-x) := by
  have eq : kernel N x = (Iic (N-x)).indicator (fun _ => (1:ℝ)) := by
    funext y
    simp only [kernel,indicator,mem_Iic,le_sub_iff_add_le']
  have hi : block N ∩ Iic (N-x) = block (N-x) := by
    ext y
    simp only [block,mem_inter_iff,mem_Icc,mem_Iic]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,by linarith [h.2,hx.1]⟩,h.2⟩
  rw [eq,setIntegral_indicator measurableSet_Iic,hi,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem kernel_int {N : ℝ} {μ ν : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (block N))] [IsFiniteMeasure (ν.restrict (block N))] :
    Integrable (Function.uncurry (kernel N)) ((μ.restrict (block N)).prod (ν.restrict (block N))) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1+p.2 ≤ N} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  exact (integrable_const (1:ℝ)).indicator hm

theorem integrated {N : ℝ} {μ ν : Measure ℝ}
    (hm : μ (block N) ≠ ⊤) (hn : ν (block N) ≠ ⊤) :
    IntegrableOn (fun x => total μ (N-x)) (block N) ν := by
  let : IsFiniteMeasure (μ.restrict (block N)) := isFiniteMeasure_restrict.mpr
    hm
  let : IsFiniteMeasure (ν.restrict (block N)) := isFiniteMeasure_restrict.mpr
    hn
  have hi := (kernel_int (N:=N) (μ:=ν) (ν:=μ)).integral_prod_left
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ:=ν) (show MeasurableSet (block N) from measurableSet_Icc)]
    with x hx
  exact area hx μ

theorem symmetric {N : ℝ} {μ ν : Measure ℝ}
    (hm : μ (block N) ≠ ⊤) (hn : ν (block N) ≠ ⊤) : pair N μ ν = pair N ν μ := by
  let : IsFiniteMeasure (μ.restrict (block N)) := isFiniteMeasure_restrict.mpr
    hm
  let : IsFiniteMeasure (ν.restrict (block N)) := isFiniteMeasure_restrict.mpr
    hn
  calc
    _ = ∫ x in block N, ∫ y in block N, kernel N x y ∂μ ∂ν :=
      setIntegral_congr_fun measurableSet_Icc (fun _ hx => (area hx μ).symm)
    _ = ∫ y in block N, ∫ x in block N, kernel N x y ∂ν ∂μ :=
      integral_integral_swap (kernel_int (N:=N) (μ:=ν) (ν:=μ))
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      have he : (fun x => kernel N x y) = kernel N y := by
        funext x
        unfold kernel
        rw [add_comm]
      change (∫ x in block N, kernel N x y ∂ν) = total ν (N-y)
      rw [he]
      exact area hy ν
end
end Atoms03

namespace Atoms03
open MeasureTheory Set
noncomputable section

def bias (N : ℝ) (μ : Measure ℝ) (x : ℝ) := total μ (N-x) - max 0 (N-x-1)
def centered (N : ℝ) (μ : Measure ℝ) :=
    (∫ x in block N, bias N μ x ∂μ) - ∫ x in block N, bias N μ x

theorem finite_ref (N : ℝ) : volume (block N) ≠ ⊤ :=
  ne_of_lt (measure_Icc_lt_top (μ:=volume))

theorem ref_total (t : ℝ) : total volume t = max 0 (t-1) := by
  rw [total,block,Real.volume_real_Icc,max_comm]

theorem centered_int {N : ℝ} {μ ν : Measure ℝ}
    (hm : μ (block N) ≠ ⊤) (hn : ν (block N) ≠ ⊤) :
    IntegrableOn (bias N μ) (block N) ν := by
  unfold bias
  simp_rw [←ref_total]
  exact (integrated hm hn).sub (integrated (finite_ref _) hn)

theorem identity {N : ℝ} {μ : Measure ℝ} (hm : μ (block N) ≠ ⊤) :
    centered N μ = pair N μ μ - 2*pair N μ volume + pair N volume volume := by
  have hv := finite_ref N
  unfold centered bias
  simp_rw [←ref_total]
  rw [integral_sub (integrated hm hm) (integrated hv hm),
    integral_sub (integrated hm hv) (integrated hv hv)]
  change (pair N μ μ - pair N volume μ) - (pair N μ volume - pair N volume volume) = _
  rw [symmetric hv hm]
  ring

theorem err_pair {N M : ℝ} {μ ν τ : Measure ℝ}
    (hm : μ (block N) ≠ ⊤) (hn : ν (block N) ≠ ⊤) (ht : τ (block N) ≠ ⊤)
    (hM : 0 ≤ M) (hA : ∀ t ∈ block N, |total μ t-total ν t| ≤ M) :
    |pair N μ τ - pair N ν τ| ≤ M*total τ N := by
  unfold pair
  rw [← integral_sub (integrated hm ht) (integrated hn ht),←Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr ht)
  intro x hx
  rw [Real.norm_eq_abs]
  by_cases h : 1 ≤ N-x
  · exact hA _ ⟨h,by linarith [hx.1]⟩
  · have he : block (N-x) = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge h)
    simp [total,he,hM]

theorem centered_err {N M : ℝ} {μ ν : Measure ℝ}
    (hm : μ (block N) ≠ ⊤) (hn : ν (block N) ≠ ⊤) (hN : 2 ≤ N) (hM : 0 ≤ M)
    (hs : total μ N + total ν N ≤ 3*N)
    (hA : ∀ t ∈ block N, |total μ t-total ν t| ≤ M) :
    |centered N μ - centered N ν| ≤ 5*N*M := by
  have h1 := abs_le.mp (err_pair hm hn hm hM hA)
  have h2 := abs_le.mp (err_pair hm hn hn hM hA)
  have h3 := abs_le.mp (err_pair hm hn (finite_ref N) hM hA)
  rw [symmetric hn hm] at h1
  rw [ref_total,max_eq_right (by linarith : 0 ≤ N-1)] at h3
  rw [identity hm,identity hn,abs_le]
  constructor <;> linarith only [h1,h2,h3,hM,mul_le_mul_of_nonneg_left hs hM]
end
end Atoms03

open Atoms03 in
theorem Conjectures.TriangleLogSaving.B03dV2 : (∀ (μ ν : MeasureTheory.Measure ℝ) (N M : ℝ), 2 ≤ N → 0 ≤ M →
  let I := Set.Icc (1:ℝ) N
  let A := fun (m : MeasureTheory.Measure ℝ) (x : ℝ) => (m (Set.Icc 1 x)).toReal
  let f := fun (m : MeasureTheory.Measure ℝ) (x : ℝ) => A m (N-x) - max 0 (N-x-1)
  let S := fun (m : MeasureTheory.Measure ℝ) => (∫ x in I, f m x ∂m) - ∫ x in I, f m x
  let ok := fun (m : MeasureTheory.Measure ℝ) => MeasureTheory.IntegrableOn (f m) I m ∧
    MeasureTheory.IntegrableOn (f m) I MeasureTheory.volume
  μ I ≠ ⊤ → ν I ≠ ⊤ → A μ N + A ν N ≤ 3*N →
  (∀ x ∈ I, |A μ x - A ν x| ≤ M) →
  ok μ ∧ ok ν ∧ |S μ - S ν| ≤ 5*N*M) := by
  intro μ ν N M hn hm I A f S ok hμ hν hs ha
  exact ⟨⟨centered_int hμ hμ,centered_int hμ (finite_ref N)⟩,
         ⟨centered_int hν hν,centered_int hν (finite_ref N)⟩,
         centered_err hμ hν hn hm hs ha⟩
