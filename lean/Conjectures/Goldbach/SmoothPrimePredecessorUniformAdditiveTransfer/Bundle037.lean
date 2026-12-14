import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle056

section
namespace SmoothPred.M3
open Finset Set MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate Classical
noncomputable section

variable {I L X : Type*} [Fintype I] [Fintype L] [MeasurableSpace X]

structure CellTable (μ : Measure X) (I L : Type*) where
  residue : L → I
  region : L → Set X
  area : ℝ
  area_pos : 0 < area
  meas : ∀ p, MeasurableSet (region p)
  volume : ∀ p, μ (region p) = ENNReal.ofReal area
  separate : ∀ p q, p ≠ q → residue p = residue q → Disjoint (region p) (region q)

namespace CellTable
variable {μ : Measure X} (T : CellTable μ I L)

def cellTerm {F : Type*} [Zero F] (u : L → F) (i : I) (p : L) (x : X) : F :=
  if T.residue p = i then (T.region p).indicator (fun _ => u p) x else 0

def spread (u : L → ℂ) (i : I) (x : X) : ℂ := ∑ p, T.cellTerm u i p x

theorem cellTerm_integrable {F : Type*} [NormedAddCommGroup F] (u : L → F) (i : I) (p : L) :
    Integrable (T.cellTerm u i p) μ := by
  change Integrable (fun x => T.cellTerm u i p x) μ
  by_cases h : T.residue p=i
  · simpa only [cellTerm,h,ite_true] using
      (integrable_indicator_iff (T.meas p)).2 (integrableOn_const (by rw [T.volume]; finiteness)
        : IntegrableOn (fun _ : X => u p) (T.region p) μ)
  · simp only [cellTerm,h,ite_false]
    change Integrable (0 : X → F) μ
    exact integrable_zero X F μ

omit [Fintype I] in
private theorem spread_sq_at (u : L → ℂ) (i : I) (x : X) :
    ‖T.spread u i x‖^2 = ∑ p, T.cellTerm (fun q => ‖u q‖^2) i p x := by
  by_cases he : ∃ p, T.residue p = i ∧ x ∈ T.region p
  · obtain ⟨p,hp,hx⟩ := he
    have hz (q : L) (hq : q ≠ p) : ¬ (T.residue q = i ∧ x ∈ T.region q) := by
      rintro ⟨h₁,h₂⟩
      exact (Set.disjoint_left.mp (T.separate q p hq (h₁.trans hp.symm))) h₂ hx
    have h₁ : T.spread u i x = u p := by
      unfold spread
      rw [sum_eq_single p]
      · simp [cellTerm,hp,hx]
      · intro q _ hq
        by_cases hq' : T.residue q = i
        · have hh : x ∉ T.region q := fun hg => hz q hq ⟨hq',hg⟩
          simp [cellTerm,hq',hh]
        · simp [cellTerm,hq']
      · simp
    rw [h₁,sum_eq_single p]
    · simp [cellTerm,hp,hx]
    · intro q _ hq
      by_cases hq' : T.residue q = i
      · have hh : x ∉ T.region q := fun hg => hz q hq ⟨hq',hg⟩
        simp [cellTerm,hq',hh]
      · simp [cellTerm,hq']
    · simp
  · have hz {F : Type} [Zero F] (v : L → F) (q : L) : T.cellTerm v i q x = 0 := by
      by_cases hq : T.residue q=i
      · have hh : x ∉ T.region q := fun h => he ⟨q,hq,h⟩
        simp [cellTerm,hq,hh]
      · simp [cellTerm,hq]
    unfold spread
    have hu : (∑ p, T.cellTerm u i p x) = 0 := sum_eq_zero (fun p _ => hz u p)
    have hv : (∑ p, T.cellTerm (fun q => ‖u q‖^2) i p x) = 0 :=
      sum_eq_zero (fun p _ => hz _ p)
    rw [hu,hv]
    simp

theorem spread_integrable_sq (u : L → ℂ) (i : I) :
    Integrable (fun x => ‖T.spread u i x‖^2) μ := by
  simp_rw [T.spread_sq_at]
  exact integrable_finsetSum _ (fun p _ => T.cellTerm_integrable _ _ p)

theorem spread_memLp (u : L → ℂ) (i : I) : MemLp (T.spread u i) 2 μ := by
  have hInt : Integrable (T.spread u i) μ :=
    integrable_finsetSum _ (fun p _ => T.cellTerm_integrable _ _ p)
  exact (memLp_two_iff_integrable_sq_norm hInt.aestronglyMeasurable).mpr
    (T.spread_integrable_sq u i)

omit [Fintype I] [Fintype L] in
private theorem integral_cellTerm (u : L → ℝ) (i : I) (p : L) :
    (∫ x, T.cellTerm u i p x ∂μ) = if T.residue p=i then T.area*u p else 0 := by
  by_cases h : T.residue p=i
  · simp only [cellTerm,h,ite_true]
    rw [integral_indicator_const _ (T.meas p),Measure.real,T.volume,
      ENNReal.toReal_ofReal T.area_pos.le,smul_eq_mul]
  · simp [cellTerm,h]



theorem spread_energy (u : L → ℂ) :
    (∑ i, l2Energy μ (T.spread u i)) = T.area * ∑ p, ‖u p‖^2 := by
  simp only [l2Energy,T.spread_sq_at]
  simp_rw [integral_finsetSum _ (fun p _ => T.cellTerm_integrable _ _ p),T.integral_cellTerm]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p _
  simp



end CellTable
end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {I L M X Y : Type*} [Fintype I] [Fintype L] [Fintype M]
  [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

namespace CellTable
set_option maxHeartbeats 1500000 in
omit [Fintype I] [Fintype L] in
theorem cellTerm_conj (T : CellTable μ I L) (u : L → ℂ) (i : I) (p : L) (x : X) :
    conj (T.cellTerm u i p x) = T.cellTerm (fun q => conj (u q)) i p x := by
  by_cases hr : T.residue p=i <;> by_cases hx : x ∈ T.region p <;>
    simp [cellTerm,hr,hx]

set_option maxHeartbeats 1500000 in
omit [Fintype I] [Fintype L] in
theorem cell_mul_data (T : CellTable μ I L) (u : L → ℂ) (i : I) (p : L)
    (f : X → ℂ) (hf : IntegrableOn f (T.region p) μ) :
    Integrable (fun x => T.cellTerm u i p x * f x) μ ∧
    (∫ x, T.cellTerm u i p x*f x ∂μ) =
      if T.residue p=i then u p * ∫ x in T.region p, f x ∂μ else 0 := by
  by_cases hr : T.residue p=i
  · have he : (fun x => T.cellTerm u i p x*f x) =
      (T.region p).indicator (fun x => u p*f x) := by
      funext x
      by_cases hx : x∈T.region p <;> simp [cellTerm,hr,hx]
    rw [he,ite_eq_left hr,integral_indicator (T.meas p),integral_const_mul]
    exact ⟨(integrable_indicator_iff (T.meas p)).2 (hf.const_mul (u p)),rfl⟩
  · have he : (fun x => T.cellTerm u i p x*f x) = fun _ => 0 := by
      funext x
      simp [cellTerm,hr]
    rw [he,ite_eq_right hr,integral_zero]
    exact ⟨integrable_zero _ _ _,rfl⟩
end CellTable

set_option maxHeartbeats 1500000 in
omit [MeasurableSpace X] in
private theorem realAct_spread (T : CellTable ν I M) (K : X → Y → ℂ)
    (g : M → ℂ) (i : I) (x : X)
    (hK : ∀ q, IntegrableOn (K x) (T.region q) ν) :
    realAct ν K (T.spread g i) x =
      ∑ q, if T.residue q=i then g q*∫ y in T.region q, K x y ∂ν else 0 := by
  unfold realAct
  simp only [CellTable.spread,mul_comm (K x _)]
  simp only [sum_mul]
  rw [integral_finsetSum _ (fun p _ => (T.cell_mul_data g i p (K x) (hK p)).1)]
  exact sum_congr rfl (fun p _ => (T.cell_mul_data g i p (K x) (hK p)).2)

set_option maxHeartbeats 1500000 in
private theorem tensor_spread (T : CellTable ν I M) (B : Matrix I I ℂ) (K : X → Y → ℂ)
    (g : M → ℂ) (i : I) (x : X)
    (hK : ∀ q, IntegrableOn (K x) (T.region q) ν) :
    tensorAct ν B K (T.spread g) i x =
      ∑ q, (B i (T.residue q)*g q)*(∫ y in T.region q, K x y ∂ν) := by
  unfold tensorAct Matrix.mulVec dotProduct
  simp_rw [realAct_spread T K g _ x hK,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (T.residue q)]
  · simp [mul_assoc]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

set_option maxHeartbeats 1500000 in
def cellAverage (T : CellTable μ I L) (S : CellTable ν I M)
    (K : X → Y → ℂ) (p : L) (q : M) : ℂ :=
  ∫ x in T.region p, ∫ y in S.region q, K x y ∂ν ∂μ

set_option maxHeartbeats 1500000 in
def finitePair (H : L → M → ℂ) (f : L → ℂ) (g : M → ℂ) : ℂ :=
  ∑ p, ∑ q, conj (f p)*g q*H p q



set_option maxHeartbeats 1500000 in
theorem tensor_spread_pair_eq (T : CellTable μ I L) (S : CellTable ν I M)
    (B : Matrix I I ℂ) (K : X → Y → ℂ) (f : L → ℂ) (g : M → ℂ)
    (hY : ∀ x q, IntegrableOn (K x) (S.region q) ν)
    (hX : ∀ p q, IntegrableOn (fun x => ∫ y in S.region q, K x y ∂ν) (T.region p) μ) :
    (∑ i, ∫ x, conj (T.spread f i x)*tensorAct ν B K (S.spread g) i x ∂μ) =
      finitePair (fun p q => B (T.residue p) (S.residue q)*cellAverage T S K p q) f g := by
  let H (i : I) (q : M) (x : X) := (B i (S.residue q)*g q)*(∫ y in S.region q, K x y ∂ν)
  have ha (i : I) (x : X) : tensorAct ν B K (S.spread g) i x = ∑ q, H i q x :=
    tensor_spread S B K g i x (hY x)
  have hInt (i : I) (p : L) (q : M) :
      Integrable (fun x => T.cellTerm (fun j => conj (f j)) i p x * H i q x) μ :=
    (T.cell_mul_data (fun j => conj (f j)) i p (H i q)
      ((hX p q).const_mul (B i (S.residue q)*g q))).1
  have hint (i : I) :
      (∫ x, conj (T.spread f i x)*tensorAct ν B K (S.spread g) i x ∂μ) =
      ∑ p, ∑ q, if T.residue p=i then
        conj (f p)*((B i (S.residue q)*g q)*cellAverage T S K p q) else 0 := by
    have he (x : X) :
        conj (T.spread f i x)*tensorAct ν B K (S.spread g) i x =
        ∑ p, ∑ q, T.cellTerm (fun j => conj (f j)) i p x * H i q x := by
      simp only [CellTable.spread,map_sum,T.cellTerm_conj,ha]
      rw [sum_mul]
      simp only [mul_sum]
    simp_rw [he]
    rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hInt i p q))]
    apply sum_congr rfl
    intro p _
    rw [integral_finsetSum _ (fun q _ => hInt i p q)]
    apply sum_congr rfl
    intro q _
    rw [(T.cell_mul_data _ i p (H i q) ((hX p q).const_mul _)).2]
    simp [H,integral_const_mul,cellAverage]
  simp_rw [hint, finitePair]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (T.residue p)]
  · simp only [ite_true]
    ring
  · intro i _ hi
    simp [Ne.symm hi]
  · simp


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]

theorem l2Energy_nonneg (μ : Measure X) (f : X → ℂ) : 0 ≤ l2Energy μ f :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem norm_pair_scalar (μ : Measure X) {f g : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, conj (f x)*g x ∂μ‖ ≤ sqrt (l2Energy μ f)*sqrt (l2Energy μ g) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  have h2 : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq h2
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  simpa only [rpow_two,← sqrt_eq_rpow,l2Energy] using hh

theorem norm_pair_finite (μ : Measure X) (f g : I → X → ℂ)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    ‖∑ i, ∫ x, conj (f i x)*g i x ∂μ‖ ≤
      sqrt (∑ i, l2Energy μ (f i))*sqrt (∑ i, l2Energy μ (g i)) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => norm_pair_scalar μ (hf i) (hg i))).trans
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun i => sqrt (l2Energy μ (f i))) (fun i => sqrt (l2Energy μ (g i)))
  simp_rw [sq_sqrt (l2Energy_nonneg _ _)] at h
  have hx : 0 ≤ ∑ i, l2Energy μ (f i) := sum_nonneg (fun i _ => l2Energy_nonneg _ _)
  have hy : 0 ≤ ∑ i, l2Energy μ (g i) := sum_nonneg (fun i _ => l2Energy_nonneg _ _)
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rwa [mul_pow,sq_sqrt hx,sq_sqrt hy]



theorem tensor_bilinear (μ : Measure X) (ν : Measure Y) (B : Matrix I I ℂ)
    (K : X → Y → ℂ) (f : I → X → ℂ) (g : I → Y → ℂ) {b c : ℝ}
    (hb : ‖B‖ ≤ b) (hc : 0 ≤ c)
    (hreal : ∀ i, l2Energy μ (realAct ν K (g i)) ≤ c^2 * l2Energy ν (g i))
    (hRealInt : ∀ i, Integrable (fun x => ‖realAct ν K (g i) x‖^2) μ)
    (hOut : ∀ i, MemLp (tensorAct ν B K g i) 2 μ) (hf : ∀ i, MemLp (f i) 2 μ) :
    ‖∑ i, ∫ x, conj (f i x)*tensorAct ν B K g i x ∂μ‖ ≤
      (b*c)*sqrt (∑ i, l2Energy μ (f i))*sqrt (∑ i, l2Energy ν (g i)) := by
  have hB := (norm_nonneg B).trans hb
  have hT := tensor_energy μ ν B K g hb hreal hRealInt
    (fun i => (memLp_two_iff_integrable_sq_norm (hOut i).aestronglyMeasurable).mp (hOut i))
  refine (norm_pair_finite μ f _ hf hOut).trans ?_
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hT) (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_mul (sq_nonneg (b*c)),sqrt_sq (mul_nonneg hB hc)]
  ring


end
end SmoothPred.M3

end
