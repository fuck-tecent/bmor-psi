import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor
import Conjectures.QuantumProblems.SicAllDimensions.P007
import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P020
import Conjectures.QuantumProblems.SicAllDimensions.P023
import Conjectures.QuantumProblems.SicAllDimensions.P025
import Conjectures.QuantumProblems.SicAllDimensions.P026
import Conjectures.QuantumProblems.SicAllDimensions.P027

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real Filter Set
open scoped Topology MatrixGroups
namespace SIC
def fiveTermParameterStrip (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ : ℂ) : Set ℂ :=
  {w | 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re ∧
    ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0}
@[simp] theorem mem_fiveTermParameterStrip (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ w : ℂ) :
    w ∈ fiveTermParameterStrip γ ℓ p y τ ↔
      0 < ((((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re ∧
      ((((γ 1 0 : ℤ) : ℂ) * (w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0 :=
  Iff.rfl
theorem isOpen_fiveTermParameterStrip (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ : ℂ) :
    IsOpen (fiveTermParameterStrip γ ℓ p y τ) := by
  change IsOpen {w : ℂ | 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re ∧
    ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0}
  exact (isOpen_lt (by fun_prop) (by fun_prop)).and
    (isOpen_lt (by fun_prop) (by fun_prop))
theorem eventually_mem_fiveTermParameterStrip (γ : SL(2, ℤ)) (ℓ p : ℤ) (y w τ₀ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ ≠ 0)
    (hw : w ∈ fiveTermParameterStrip γ ℓ p y τ₀) :
    ∀ᶠ τ : ℂ in 𝓝 τ₀, w ∈ fiveTermParameterStrip γ ℓ p y τ := by
  obtain ⟨hUpper, hLower⟩ :=
    (mem_fiveTermParameterStrip γ ℓ p y τ₀ w).mp hw
  have hUpperContinuous : ContinuousAt (fun τ : ℂ =>
      ((((γ 1 0 : ℤ) : ℂ) * w /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re) τ₀ := by
    unfold fltDenominator at hε ⊢
    fun_prop
  have hLowerContinuous : ContinuousAt (fun τ : ℂ =>
      ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re) τ₀ := by
    unfold fltDenominator at hε ⊢
    fun_prop
  have hUpperEventually := hUpperContinuous.tendsto.eventually_const_lt hUpper
  have hLowerEventually := hLowerContinuous.tendsto.eventually_lt_const hLower
  filter_upwards [hUpperEventually, hLowerEventually] with τ hτUpper hτLower
  exact (mem_fiveTermParameterStrip γ ℓ p y τ w).mpr
    ⟨hτUpper, hτLower⟩
private lemma convex_re_affine_gt (a b : ℂ) :
    Convex ℝ {w : ℂ | 0 < (a * w + b).re} := by
  exact (((convex_halfSpace_re_gt (0 : ℝ)).translate_preimage_left b).linear_preimage
    (LinearMap.mulLeft ℝ a))
private lemma convex_re_affine_lt (a b : ℂ) :
    Convex ℝ {w : ℂ | (a * w + b).re < 0} := by
  exact (((convex_halfSpace_re_lt (0 : ℝ)).translate_preimage_left b).linear_preimage
    (LinearMap.mulLeft ℝ a))
theorem convex_fiveTermParameterStrip (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ : ℂ) :
    Convex ℝ (fiveTermParameterStrip γ ℓ p y τ) := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let a : ℂ := ((γ 1 0 : ℤ) : ℂ) / ε
  have heq : fiveTermParameterStrip γ ℓ p y τ =
      {w : ℂ | 0 < (a * w + ℓ).re} ∩
        {w : ℂ | (a * w + (a * y + ℓ + p - 1)).re < 0} := by
    have h₁ (w : ℂ) : a * w + ℓ =
        ((γ 1 0 : ℤ) : ℂ) * w / ε + ℓ := by
      dsimp [a]
      ring
    have h₂ (w : ℂ) : a * w + (a * y + ℓ + p - 1) =
        ((γ 1 0 : ℤ) : ℂ) * (w + y) / ε + ℓ + p - 1 := by
      dsimp [a]
      ring
    ext w
    simp only [mem_fiveTermParameterStrip, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [h₁, h₂]
  rw [heq]
  exact (convex_re_affine_gt a ℓ).inter (convex_re_affine_lt a (a * y + ℓ + p - 1))
def fiveTermUpperRate (γ : SL(2, ℤ)) (ℓ : ℤ) (w τ : ℝ) : ℝ :=
  (γ 1 0 : ℝ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ
def fiveTermLowerRate (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℝ) : ℝ :=
  (γ 1 0 : ℝ) * (w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1
theorem mem_fiveTermParameterStrip_ofReal_iff (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℝ) :
    (w : ℂ) ∈ fiveTermParameterStrip γ ℓ p y τ ↔
      0 < fiveTermUpperRate γ ℓ w τ ∧ fiveTermLowerRate γ ℓ p w y τ < 0 := by
  simp [mem_fiveTermParameterStrip, fiveTermUpperRate, fiveTermLowerRate,
    ← ofReal_fltDenominator]
private lemma fiveTerm_vertical_re (c : ℤ) (z ε : ℂ) (t : ℝ) (hε : ε ≠ 0) :
    (((c : ℂ) * (z + (t : ℂ) * ε * I) / ε)).re =
      (((c : ℂ) * z / ε)).re := by
  have h : (c : ℂ) * (z + (t : ℂ) * ε * I) / ε =
      (c : ℂ) * z / ε + ((c : ℂ) * t) * I := by
    field_simp
  rw [h, add_re]
  simp
private lemma mem_fiveTermParameterStrip_vertical_shift
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ w : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hw : w ∈ fiveTermParameterStrip γ ℓ p y τ) (t : ℝ) :
    w + (t : ℂ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * I ∈
      fiveTermParameterStrip γ ℓ p y τ := by
  obtain ⟨h₁, h₂⟩ := (mem_fiveTermParameterStrip γ ℓ p y τ w).mp hw
  apply (mem_fiveTermParameterStrip γ ℓ p y τ _).mpr
  constructor
  · simpa only [Complex.add_re, fiveTerm_vertical_re _ w _ t hε] using h₁
  · have hz : (w + (t : ℂ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * I) + y =
        (w + y) + (t : ℂ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * I := by abel
    rw [hz]
    simpa only [Complex.add_re, Complex.sub_re,
      fiveTerm_vertical_re _ (w + y) _ t hε] using h₂
private lemma fiveTerm_vertical_im (z ε : ℂ) (t : ℝ) :
    (z + (t : ℂ) * ε * I).im = z.im + t * ε.re := by
  simp [add_im, mul_im, mul_re]
private lemma fiveTerm_vertical_im_div (z ε : ℂ) (t : ℝ) (hε : ε ≠ 0) :
    ((z + (t : ℂ) * ε * I) / ε).im = (z / ε).im + t := by
  have h : (z + (t : ℂ) * ε * I) / ε = z / ε + (t : ℂ) * I := by
    field_simp
  rw [h, add_im]
  simp
private lemma exists_fiveTerm_positive_shift (r A B : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, 0 < A + t * r ∧ 0 < B + t := by
  let t : ℝ := max (-A / r) (-B) + 1
  have htA : -A / r < t := by
    dsimp [t]
    linarith [le_max_left (-A / r) (-B)]
  have htB : -B < t := by
    dsimp [t]
    linarith [le_max_right (-A / r) (-B)]
  refine ⟨t, ?_, by linarith⟩
  have ht := (div_lt_iff₀ hr).mp htA
  linarith
theorem exists_mem_fiveTermParameterStrip_im_pos
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ w : ℂ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hw : w ∈ fiveTermParameterStrip γ ℓ p y τ) :
    ∃ v ∈ fiveTermParameterStrip γ ℓ p y τ,
      0 < ((ℓ : ℂ) * τ + v).im ∧
      0 < ((y + v) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have he' : 0 < ε.re := he
  have hε : ε ≠ 0 := Complex.ne_zero_of_re_pos he'
  obtain ⟨t, hA, hB⟩ := exists_fiveTerm_positive_shift ε.re
    (((ℓ : ℂ) * τ + w).im) (((y + w) / ε).im) he'
  refine ⟨w + (t : ℂ) * ε * I,
    mem_fiveTermParameterStrip_vertical_shift γ ℓ p y τ w hε hw t, ?_, ?_⟩
  · simpa only [show (ℓ : ℂ) * τ + (w + (t : ℂ) * ε * I) =
        ((ℓ : ℂ) * τ + w) + (t : ℂ) * ε * I from by abel,
      fiveTerm_vertical_im] using hA
  · change 0 < ((y + (w + (t : ℂ) * ε * I)) / ε).im
    rw [show y + (w + (t : ℂ) * ε * I) =
      (y + w) + (t : ℂ) * ε * I from by abel]
    rw [fiveTerm_vertical_im_div (y + w) ε t hε]
    exact hB
end SIC
end
end

section
open scoped BigOperators
namespace SIC.FiniteFiveTerm
theorem closedForm_algebra (P M N D U V V₀ : ℂ)
    (hfactor : P / V = 1 / V₀) :
    P * ((M / N) * (D / (V * U))) = (M / N) * (D / (V₀ * U)) := by
  calc
    _ = (M / N * (D / U)) * (P / V) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by rw [hfactor]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
theorem bracket_algebra (A B C D F U V W E : ℂ)
    (hAB : A - B ≠ 0) (hB : 1 - B ≠ 0) (hF : 1 - F ≠ 0) (hV : V ≠ 0)
    (hW : W = (1 - F) * V) (hD : D = B * C) (hE : F = A * C) :
    ((U / V * E) * (1 - B) / (A - B)) *
      (1 - ((1 - A) * (1 - D) / ((1 - B) * (1 - F)))) =
      (1 - C) * (U / W) * E := by
  subst W
  subst D
  subst F
  field_simp
  ring
theorem shift_algebra (A B D F Q U V U1 V1 U11 V11 E : ℂ)
    (hQ : Q ≠ 0) (hAB : A - B ≠ 0)
    (hB : 1 - B ≠ 0) (hF : 1 - F ≠ 0) (hV : V ≠ 0)
    (hU : U = U1 * (1 - B)) (hVeq : V = V1 * (1 - D))
    (hU11 : U11 = (1 - A) * U1) (hV11eq : V11 = (1 - F) * V1) :
    U11 / V11 * (Q * E) / (Q * (A - B)) =
      (U / V * E / (A - B)) *
        ((1 - A) * (1 - D) / ((1 - B) * (1 - F))) := by
  subst U
  subst V
  subst U11
  subst V11
  have hV1 : V1 ≠ 0 := (mul_ne_zero_iff.mp hV).1
  have hD : 1 - D ≠ 0 := (mul_ne_zero_iff.mp hV).2
  field_simp [hD]
theorem finite_telescope {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (f b g : ι → ℂ) (h : ∀ i, f i * (1 - b i) = g i) :
    (∑ i, f i) - (∑ i, f (e i) * b (e i)) = ∑ i, g i := by
  rw [Equiv.sum_comp e (fun i => f i * b i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← h i]
  ring
theorem residuePhase_algebra
    (ρ ε c d z w s₀ s₁ m k u : ℂ)
    (hε : ε ≠ 0) (hz : z / ε - z = m * ρ + k)
    (hw : w = s₁ * ρ - s₀) (hu : u = c * s₀ + (d - 1) * s₁)
    (hεeq : ε = c * ρ + d) :
    -z / ε + ((c * z + ε * m) * w) / ε + (u + 1) * (z + m * ρ) =
      (-k * s₁ - m * s₀) - k * (u + 1) := by
  have hfactor : ((c * z + ε * m) * w) / ε = (c * (z / ε) + m) * w := by
    field_simp [hε]
  have hmul : (ε - 1) * z = -ε * (m * ρ + k) := by
    calc
      (ε - 1) * z = -ε * (z / ε - z) := by field_simp [hε]; ring
      _ = _ := by rw [hz]
  have hcoeff : (c * (z + m * ρ + k) + m) * ρ + (d - 1) * (z + m * ρ) =
      -d * k := by
    linear_combination hmul - (z + m * ρ + k) * hεeq
  calc
    _ = -k + (c * (z + m * ρ + k) + m) * w + u * (z + m * ρ) := by
      rw [hfactor]
      linear_combination (c * w - 1) * hz
    _ = -k + (c * (z + m * ρ + k) + m) * (s₁ * ρ - s₀) +
          (c * s₀ + (d - 1) * s₁) * (z + m * ρ) := by rw [hw, hu]
    _ = -k + ((c * (z + m * ρ + k) + m) * ρ +
          (d - 1) * (z + m * ρ)) * s₁ + (-c * k - m) * s₀ := by ring
    _ = -k + (-d * k) * s₁ + (-c * k - m) * s₀ := by rw [hcoeff]
    _ = _ := by rw [hu]; ring
theorem unique_column_sum (G : Finset (ℤ × ℕ))
    (j k : ℤ) (hmem : (k, j.toNat) ∈ G)
    (hUnique : ∀ kj ∈ G, kj.2 = j.toNat → kj = (k, j.toNat))
    (B : ℤ × ℕ → ℂ) :
    (∑ kj ∈ G, if kj.2 = j.toNat then B kj else 0) = B (k, j.toNat) := by
  rw [Finset.sum_eq_single (k, j.toNat)
    (by
      intro kj hkj hne
      have hcol : kj.2 ≠ j.toNat := by
        intro heq
        exact hne (hUnique kj hkj heq)
      simp [hcol])
    (by intro hn; exact (hn hmem).elim)]
  simp
theorem column_sum {ι : Type*} [Fintype ι]
    (F : Finset ℤ) (G : ι → Finset (ℤ × ℕ)) (B : ι → ℤ × ℕ → ℂ)
    (hFnonneg : ∀ j ∈ F, 0 ≤ j)
    (hFpole : ∀ (m : ι) (kj : ℤ × ℕ), kj ∈ G m → (kj.2 : ℤ) ∈ F) :
    (∑ j ∈ F, ∑ m : ι, ∑ kj ∈ G m,
      if kj.2 = j.toNat then B m kj else 0) =
        ∑ m : ι, ∑ kj ∈ G m, B m kj := by
  classical
  calc
    _ = ∑ m : ι, ∑ j ∈ F, ∑ kj ∈ G m,
          if kj.2 = j.toNat then B m kj else 0 := Finset.sum_comm
    _ = ∑ m : ι, ∑ kj ∈ G m, ∑ j ∈ F,
          if kj.2 = j.toNat then B m kj else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro kj hkj
      calc
        _ = ∑ j ∈ F, if j = (kj.2 : ℤ) then B m kj else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          congr 1
          apply propext
          constructor
          · intro he
            have hj0 : 0 ≤ j := hFnonneg j hj
            omega
          · intro he
            omega
        _ = B m kj := by simp [hFpole m kj hkj]
end SIC.FiniteFiveTerm
end

section
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
abbrev FiveTermIndex (γ : SL(2, ℤ)) := Fin (γ 1 0).toNat
def fiveTermKernelUHP (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  faddeevModularUHP γ (m + 1) 0 z τ / faddeevModularUHP γ (m + p) 0 (z + y) τ *
    Complex.exp (2 * π * I *
      ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ)))
def fiveTermIntegralSumUHP (γ : SL(2, ℤ)) (ℓ p : ℤ)
    (y τ : ℂ) (x : FiveTermIndex γ → ℝ) (w : ℂ) : ℂ :=
  ∑ m : FiveTermIndex γ, I * (∫ t : ℝ,
    fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ) ((x m : ℂ) + t * I))
theorem fiveTermIntegralSumUHP_def (γ : SL(2, ℤ)) (ℓ p : ℤ)
    (y τ : ℂ) (x : FiveTermIndex γ → ℝ) (w : ℂ) :
    fiveTermIntegralSumUHP γ ℓ p y τ x w =
      ∑ m : FiveTermIndex γ, I * (∫ t : ℝ,
        fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ) ((x m : ℂ) + t * I)) :=
  rfl
theorem fiveTermKernelUHP_eq (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ) (m : ℤ) (z : ℂ) :
    fiveTermKernelUHP γ ℓ p w y τ m z =
      qPochhammer (z + ((m : ℂ) + 1) * τ) τ / qPochhammer (z + y + ((m : ℂ) + p) * τ) τ *
        Complex.exp (2 * π * I *
          ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
              fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ))) *
        (qPochhammer ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) := by
  unfold fiveTermKernelUHP faddeevModularUHP
  simp only [Int.cast_zero, zero_mul, add_zero]
  have h₁ : z + ((m + 1 : ℤ) : ℂ) * τ = z + ((m : ℂ) + 1) * τ := by push_cast; ring
  have h₂ : z + y + ((m + p : ℤ) : ℂ) * τ = z + y + ((m : ℂ) + p) * τ := by
    push_cast; ring
  rw [h₁, h₂]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring
theorem continuousAt_fiveTermPhase (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (ℓ m : ℤ)
    (w z τ : ℂ)
    (hJ : fltDenominator γ τ ≠ 0) :
    ContinuousAt (fun q : ℂ × ℂ =>
      Complex.exp (2 * Real.pi * I *
        ((((γ 1 0 : ℤ) : ℂ) * q.1 +
              fltDenominator γ q.2 * m) * w /
            fltDenominator γ q.2 +
              ℓ * (q.1 + m * q.2)))) (z, τ) := by
  unfold fltDenominator at hJ ⊢
  fun_prop
theorem differentiableAt_fiveTermKernelUHP (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (m : ℤ) (z : ℂ)
    (h₁ : qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0)
    (h₂ : qPochhammer (z + y + ((m : ℂ) + p) * τ) τ ≠ 0) :
    DifferentiableAt ℂ (fiveTermKernelUHP γ ℓ p w y τ m) z := by
  have hσ := flt_im_pos γ hτ
  change DifferentiableAt ℂ (fun z => fiveTermKernelUHP γ ℓ p w y τ m z) z
  simp_rw [fiveTermKernelUHP_eq]
  have hn : DifferentiableAt ℂ
      (fun z => qPochhammer (z + ((m : ℂ) + 1) * τ) τ) z :=
    (qPochhammer_differentiable τ hτ).differentiableAt.comp z (by fun_prop)
  have hd : DifferentiableAt ℂ
      (fun z => qPochhammer (z + y + ((m : ℂ) + p) * τ) τ) z :=
    (qPochhammer_differentiable τ hτ).differentiableAt.comp z (by fun_prop)
  have hen : DifferentiableAt ℂ
      (fun z => Complex.exp (2 * π * I *
        ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ)))) z := by fun_prop
  have hqn : DifferentiableAt ℂ
      (fun z => qPochhammer ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) z :=
    (qPochhammer_differentiable _ hσ).differentiableAt.comp z (by fun_prop)
  have hqd : DifferentiableAt ℂ
      (fun z => qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) z :=
    (qPochhammer_differentiable _ hσ).differentiableAt.comp z (by fun_prop)
  exact ((hn.div hd h₂).mul hen).mul (hqn.div hqd h₁)
theorem measurable_fiveTermKernelUHP (γ : SL(2, ℤ)) (ℓ p : ℤ)
    (w y τ : ℂ) (hτ : 0 < τ.im) (m : ℤ) :
    Measurable (fiveTermKernelUHP γ ℓ p w y τ m) := by
  unfold fiveTermKernelUHP
  exact ((measurable_faddeevModularUHP γ (m + 1) 0 τ hτ).div
    ((measurable_faddeevModularUHP γ (m + p) 0 τ hτ).comp (by fun_prop))).mul
    (by fun_prop)
end SIC
end
end

section
noncomputable section
open ModularGroup MatrixGroups Filter
open scoped MatrixGroups Topology
namespace SIC
private theorem denominator_ne_zero_of_qPochhammer_ne_zero
    (z τ : ℂ) (hτ : 0 < τ.im)
    (hz : qPochhammer (z / τ) (-1 / τ) ≠ 0) :
    barnesDoubleGammaInv (1 + τ - (z + 1)) 1 τ ≠ 0 := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hslit : τ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hτ))
  intro hzero
  have hden : barnesDoubleGammaInv (τ - z) 1 τ = 0 := by
    simpa only [show 1 + τ - (z + 1) = τ - z by ring] using hzero
  obtain ⟨a, b, hzab⟩ := (faddeevS_denominator_eq_zero_iff z τ hslit).mp hden
  apply hz
  apply (qPochhammer_eq_zero_iff (z / τ) (-1 / τ)
    (neg_one_div_im_pos τ hτ)).mpr
  refine ⟨a, (b : ℤ) + 1, ?_⟩
  rw [hzab]
  push_cast
  field_simp [hτ0]
  ring
theorem faddeevS_eq_qPochhammer_div (z τ : ℂ) (hτ : 0 < τ.im)
    (hz : qPochhammer (z / τ) (-1 / τ) ≠ 0) :
    faddeevS z τ = qPochhammer z τ / qPochhammer (z / τ) (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hf₂ : shintaniF2 (z + 1) τ ≠ 0 := by simpa [shintaniF2] using hz
  have hΓ : barnesDoubleGammaInv (1 + τ - (z + 1)) 1 τ ≠ 0 :=
    denominator_ne_zero_of_qPochhammer_ne_zero z τ hτ hz
  have hexp : sigmaSKoppExpArg (z + 1) τ = faddeevSExpArg z τ := by
    unfold sigmaSKoppExpArg
    rw [add_sub_cancel_right]
  rw [faddeevS,
    shintaniDoubleSineGamma_eq_product (z + 1) τ hτ hf₂ hΓ,
    shintaniDoubleSineProduct_eq_exp_sigmaSKoppExpArg (z + 1) τ hτ0,
    hexp, shintaniF1_add_one z τ]
  simp only [shintaniF1, shintaniF2]
  rw [show (z + 1 - 1) / τ = z / τ by ring]
  calc
    _ = (Complex.exp (faddeevSExpArg z τ) *
          Complex.exp (-faddeevSExpArg z τ)) *
          (qPochhammer z τ / qPochhammer (z / τ) (-1 / τ)) := by ring
    _ = _ := by rw [← Complex.exp_add]; simp
theorem faddeevModularUHP_mul (A B : SL(2, ℤ)) (m k n : ℤ) (z τ : ℂ)
    (hτ : 0 < τ.im)
    (hq : qPochhammer (z / fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ + k * flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    faddeevModularUHP (A * B) m n z τ =
      faddeevModularUHP A k n (z / fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * faddeevModularUHP B m k z τ := by
  have hB := fltDenominator_ne_zero_of_im_ne_zero B hτ.ne'
  have harg : z / fltDenominator ((A * B : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (z / fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
        fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, fltDenominator_mul _ _ τ hB,
      div_eq_mul_inv, mul_inv_rev]
    ring
  unfold faddeevModularUHP
  rw [harg, Matrix.SpecialLinearGroup.coe_mul, flt_mul _ _ τ hB]
  conv_rhs => rw [mul_comm]
  exact (div_mul_div_cancel₀ hq).symm
private theorem faddeevLetter_qPochhammer (b m n : ℤ) (z τ : ℂ) (hτ : τ ≠ 0) :
    qPochhammer
        (z / fltDenominator ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          n * flt ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      qPochhammer ((z + m * τ - n) / τ) (-1 / τ) := by
  rw [fltDenominator_T_zpow_mul_S, flt_T_zpow_mul_S b hτ]
  rw [show (b : ℂ) - 1 / τ = -1 / τ + b by ring]
  have harg : z / τ + (n : ℂ) * (-1 / τ + b) =
      (z + m * τ - n) / τ + ((n * b - m : ℤ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [harg, qPochhammer_tau_add_intCast _ _ b,
    qPochhammer_add_intCast]
theorem faddeevModularUHP_letter (b m n : ℤ) (z τ : ℂ) (hτ : 0 < τ.im)
    (hq : qPochhammer ((z + m * τ - n) / τ) (-1 / τ) ≠ 0) :
    faddeevModularUHP (T ^ b * S) m n z τ = faddeevS (z + m * τ - n) τ := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  rw [faddeevS_eq_qPochhammer_div _ _ hτ hq]
  unfold faddeevModularUHP
  rw [faddeevLetter_qPochhammer b m n z τ hτ0]
  have hnum : qPochhammer (z + m * τ - n) τ = qPochhammer (z + m * τ) τ := by
    calc
      _ = qPochhammer ((z + m * τ - n) + n) τ :=
        (qPochhammer_add_intCast _ _ n).symm
      _ = _ := by congr 1; ring
  rw [hnum]
def faddeevWord : List ℤ → ℤ → ℤ → ℂ → ℂ → ℂ
  | [], _, _, _, _ => 1
  | [_], m, n, z, τ => faddeevS (z + m * τ - n) τ
  | _ :: b :: bs, m, n, z, τ =>
      faddeevS (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        faddeevWord (b :: bs) m 0 z τ
@[simp]
theorem faddeevWord_singleton (b m n : ℤ) (z τ : ℂ) :
    faddeevWord [b] m n z τ = faddeevS (z + m * τ - n) τ := rfl
theorem faddeevWord_cons_cons (a b : ℤ) (bs : List ℤ) (m n : ℤ) (z τ : ℂ) :
    faddeevWord (a :: b :: bs) m n z τ =
      faddeevS (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        faddeevWord (b :: bs) m 0 z τ := rfl
theorem faddeevModularUHP_eventuallyEq_faddeevWord (bs : List ℤ) (hbs : bs ≠ [])
    (m n : ℤ) (z τ : ℂ) (hτ : 0 < τ.im) :
    (fun w => faddeevModularUHP (letterWord bs) m n w τ) =ᶠ[𝓝[≠] z]
      (fun w => faddeevWord bs m n w τ) := by
  induction bs generalizing n with
  | nil => exact (hbs rfl).elim
  | cons a bs ih =>
    cases bs with
    | nil =>
      have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
      have harg (w : ℂ) : (w + m * τ - n) / τ = w / τ + (m - n / τ) := by
        field_simp [hτ0]
        ring
      have hq := eventually_qPochhammer_div_add_ne_zero τ (m - n / τ)
        (-1 / τ) z hτ0 (neg_one_div_im_pos τ hτ)
      filter_upwards [hq] with w hw
      rw [letterWord_singleton, faddeevWord_singleton]
      exact faddeevModularUHP_letter a m n w τ hτ (harg w ▸ hw)
    | cons b bs =>
      let B : SL(2, ℤ) := letterWord (b :: bs)
      let ε : ℂ := fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ
      let σ : ℂ := flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) τ
      have hε : ε ≠ 0 := fltDenominator_ne_zero_of_im_ne_zero B hτ.ne'
      have hσ : 0 < σ.im := flt_im_pos B hτ
      have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
      have harg (w : ℂ) : (w / ε - n) / σ =
          w / (ε * σ) + (-n / σ) := by
        field_simp [hε, hσ0]
        ring
      have hmid := eventually_qPochhammer_div_add_ne_zero ε 0 σ z hε hσ
      have hletter := eventually_qPochhammer_div_add_ne_zero (ε * σ) (-n / σ)
        (-1 / σ) z (mul_ne_zero hε hσ0) (neg_one_div_im_pos σ hσ)
      have htail := ih (by simp) 0
      filter_upwards [hmid, hletter, htail] with w hw₁ hw₂ hw₃
      rw [letterWord_cons, faddeevWord_cons_cons]
      rw [faddeevModularUHP_mul (T ^ a * S) B m 0 n w τ hτ (by
        simpa only [B, ε, σ, Int.cast_zero, zero_mul, add_zero] using hw₁)]
      rw [faddeevModularUHP_letter a 0 n (w / ε) σ hσ (by
        simpa only [Int.cast_zero, zero_mul, add_zero, harg] using hw₂)]
      simpa only [B, ε, σ, Int.cast_zero, zero_mul, add_zero] using
        congrArg (fun v => faddeevS (w / ε - n) σ * v) hw₃
theorem ae_faddeevModularUHP_eq_faddeevWord (bs : List ℤ) (hbs : bs ≠ []) (m n : ℤ)
    (τ a b : ℂ) (hτ : 0 < τ.im) (ha : a ≠ 0) :
    ∀ᵐ t : ℝ, faddeevModularUHP (letterWord bs) m n (a * (t : ℂ) + b) τ =
      faddeevWord bs m n (a * (t : ℂ) + b) τ := by
  exact ae_eq_comp_affine_of_forall_eventuallyEq_nhdsNE
    (fun z => faddeevModularUHP_eventuallyEq_faddeevWord bs hbs m n z τ hτ) a b ha
end SIC
end
end

section
noncomputable section
open Complex Real Set
open scoped Topology
namespace SIC
private lemma exists_complex_period_comparison_decay_rates {τ₀ a b d : ℝ}
    (hτ₀ : 0 < τ₀) (hd : 0 < d)
    (hdτ : d < τ₀ + 1) (hda : d < 2 * a) (hdb : d < 2 * b) :
    ∃ pτ p1 pa pb : ℝ,
      0 < pτ ∧ pτ < τ₀ ∧ 0 < p1 ∧ p1 < 1 ∧ d < pτ + p1 ∧
      0 < pa ∧ pa < a ∧ d < 2 * pa ∧
      0 < pb ∧ pb < b ∧ d < 2 * pb := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  let S := τ₀ + 1
  let q := (d + S) / 2
  let pτ := q * τ₀ / S
  let p1 := q / S
  let pa := (d + 2 * a) / 4
  let pb := (d + 2 * b) / 4
  have hS : 0 < S := by dsimp [S]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hqS : q < S := by dsimp [q, S] at *; linarith
  have hdq : d < q := by dsimp [q, S] at *; linarith
  have hfrac : q / S < 1 := (div_lt_one hS).2 hqS
  have hpτlt : pτ < τ₀ := by
    calc
      pτ = (q / S) * τ₀ := by dsimp [pτ]; ring
      _ < 1 * τ₀ := mul_lt_mul_of_pos_right hfrac hτ₀
      _ = τ₀ := one_mul _
  have hsum : pτ + p1 = q := by
    dsimp [pτ, p1]
    field_simp
    ring
  refine ⟨pτ, p1, pa, pb, by positivity, hpτlt, by positivity, hfrac, ?_,
    by dsimp [pa]; linarith, by dsimp [pa]; linarith, by dsimp [pa]; linarith,
    by dsimp [pb]; linarith, by dsimp [pb]; linarith, by dsimp [pb]; linarith⟩
  rw [hsum]
  exact hdq
private lemma exists_norm_inv_sinh_real_horizontal_le {c r p : ℝ}
    (hp : 0 < p) (hpc : p < c) (hr : 0 < r)
    (hrπ : r < Real.pi / c) :
    ∃ C > 0, ∀ x : ℝ,
      ‖(Complex.sinh ((c : ℂ) * ((x : ℂ) + (r : ℂ) * I)))⁻¹‖ ≤
        C * Real.exp (-p * |x|) := by
  have hc : 0 < c := hp.trans hpc
  obtain ⟨ε, C, hε, hC, hbound⟩ :=
    exists_norm_inv_sinh_mul_horizontal_le_near_real hc hp hpc hr hrπ
  refine ⟨C, hC, fun x => hbound c ?_ x⟩
  simpa using hε.le
private lemma norm_le_real_add_of_norm_sub_le {τ : ℂ} {τ₀ ε : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ ε) : ‖τ‖ ≤ τ₀ + ε := by
  calc
    ‖τ‖ = ‖(τ - (τ₀ : ℂ)) + (τ₀ : ℂ)‖ := by ring_nf
    _ ≤ ‖τ - (τ₀ : ℂ)‖ + ‖(τ₀ : ℂ)‖ := norm_add_le _ _
    _ ≤ ε + τ₀ := by gcongr; simp [abs_of_nonneg hτ₀]
    _ = τ₀ + ε := add_comm _ _
private lemma mul_exp_decay_le (A B p q d x : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hrate : d ≤ p + q) :
    (A * Real.exp (-p * |x|)) * (B * Real.exp (-q * |x|)) ≤
      (A * B) * Real.exp (-d * |x|) := by
  calc
    _ = (A * B) * Real.exp (-(p + q) * |x|) := by
      rw [show -(p + q) * |x| = -p * |x| + -q * |x| by ring, Real.exp_add]
      ring
    _ ≤ (A * B) * Real.exp (-d * |x|) := by
      gcongr
private lemma exists_closedBall_re_ge_abs_im_le {τ₀ B : ℝ} (hB : B < τ₀) :
    ∃ ε > 0, ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → B ≤ τ.re ∧ |τ.im| ≤ 1 := by
  let ε := min ((τ₀ - B) / 2) 1
  have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hB)) (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro τ hτ
  have hεB : ε ≤ (τ₀ - B) / 2 := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  exact re_ge_and_abs_im_le_of_norm_sub_le hτ (by linarith) hε1
private lemma norm_comparison_prefactor_horizontal_le (x r : ℝ) (hr : 0 < r) :
    ‖(1 : ℂ) / (2 * ((x : ℂ) + (r : ℂ) * I))‖ ≤ 1 / (2 * r) := by
  have him : r ≤ ‖(x : ℂ) + (r : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + (r : ℂ) * I)
    simpa [abs_of_pos hr] using this
  rw [norm_div, norm_one, norm_mul]
  norm_num
  have htwo : 2 * r ≤ 2 * ‖(x : ℂ) + (r : ℂ) * I‖ := by nlinarith
  simpa [one_div] using one_div_le_one_div_of_le (mul_pos (by norm_num) hr) htwo
private lemma norm_comparison_prefactor_tail_le (x s : ℝ) (hx : 1 ≤ |x|) :
    ‖(1 : ℂ) / (2 * ((x : ℂ) + (s : ℂ) * I))‖ ≤ 1 / 2 := by
  have hre : 1 ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := by
    exact hx.trans (by simpa using Complex.abs_re_le_norm ((x : ℂ) + (s : ℂ) * I))
  rw [norm_div, norm_one, norm_mul]
  norm_num
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hre
private lemma norm_comparison_mixed_le_of_inv_bounds (τ y : ℂ) (N Uτ U1 : ℝ)
    (hτ : ‖τ‖ ≤ N) (hsτ : ‖(Complex.sinh (τ * y))⁻¹‖ ≤ Uτ)
    (hs1 : ‖(Complex.sinh y)⁻¹‖ ≤ U1) :
    ‖τ * 1 / (Complex.sinh (τ * y) * Complex.sinh y)‖ ≤ N * Uτ * U1 := by
  have hUτ : 0 ≤ Uτ := (norm_nonneg _).trans hsτ
  have hU1 : 0 ≤ U1 := (norm_nonneg _).trans hs1
  have hN : 0 ≤ N := (norm_nonneg τ).trans hτ
  calc
    _ = ‖τ‖ * ‖(Complex.sinh (τ * y))⁻¹‖ * ‖(Complex.sinh y)⁻¹‖ := by
      simp [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ N * Uτ * U1 := by gcongr
private lemma norm_comparison_equal_le_of_inv_bound (α y : ℂ) (a M U : ℝ)
    (hα : ‖α‖ ≤ M) (hs : ‖(Complex.sinh (a * y))⁻¹‖ ≤ U) :
    ‖α * (a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2‖ ≤ M * a ^ 2 * U ^ 2 := by
  have hU : 0 ≤ U := (norm_nonneg _).trans hs
  have hM : 0 ≤ M := (norm_nonneg α).trans hα
  calc
    _ = ‖α‖ * a ^ 2 * ‖(Complex.sinh (a * y))⁻¹‖ ^ 2 := by
      simp [div_eq_mul_inv, ← inv_pow, norm_pow, Complex.norm_real, sq_abs]
    _ ≤ M * a ^ 2 * U ^ 2 := by gcongr
private lemma norm_kernel_le_of_inv_bounds
    (τ α β y : ℂ) (a b L N M Uτ U1 Ua Ub : ℝ)
    (hpref : ‖(1 : ℂ) / (2 * y)‖ ≤ L) (hτ : ‖τ‖ ≤ N)
    (hα : ‖α‖ ≤ M) (hβ : ‖β‖ ≤ M)
    (hsτ : ‖(Complex.sinh (τ * y))⁻¹‖ ≤ Uτ)
    (hs1 : ‖(Complex.sinh y)⁻¹‖ ≤ U1)
    (hsa : ‖(Complex.sinh (a * y))⁻¹‖ ≤ Ua)
    (hsb : ‖(Complex.sinh (b * y))⁻¹‖ ≤ Ub) :
    ‖complexComparisonKernel τ 1 a b α β y‖ ≤
      L * (N * Uτ * U1 + M * a ^ 2 * Ua ^ 2 + M * b ^ 2 * Ub ^ 2) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hpref
  have hmix := norm_comparison_mixed_le_of_inv_bounds τ y N Uτ U1 hτ hsτ hs1
  have haeq := norm_comparison_equal_le_of_inv_bound α y a M Ua hα hsa
  have hbeq := norm_comparison_equal_le_of_inv_bound β y b M Ub hβ hsb
  rw [complexComparisonKernel, one_mul, norm_mul]
  have htri :
      ‖τ * 1 / (Complex.sinh (τ * y) * Complex.sinh y) -
          α * (a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2 -
          β * (b : ℂ) ^ 2 / Complex.sinh (b * y) ^ 2‖ ≤
        (‖τ * 1 / (Complex.sinh (τ * y) * Complex.sinh y)‖ +
          ‖α * (a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2‖) +
          ‖β * (b : ℂ) ^ 2 / Complex.sinh (b * y) ^ 2‖ := by
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  calc
    _ ≤ L * ‖τ * 1 / (Complex.sinh (τ * y) * Complex.sinh y) -
        α * (a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2 -
        β * (b : ℂ) ^ 2 / Complex.sinh (b * y) ^ 2‖ := by gcongr
    _ ≤ L * ((N * Uτ * U1 + M * a ^ 2 * Ua ^ 2) + M * b ^ 2 * Ub ^ 2) := by
      gcongr
      exact htri.trans (add_le_add (add_le_add hmix haeq) hbeq)
    _ = _ := by ring
private lemma complex_period_comparison_decay_sum_le
    (N M a b Cτ C1 Ca Cb pτ p1 pa pb d x : ℝ)
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hCτ : 0 ≤ Cτ) (hC1 : 0 ≤ C1)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hdτ : d ≤ pτ + p1) (hda : d ≤ pa + pa) (hdb : d ≤ pb + pb) :
    N * (Cτ * Real.exp (-pτ * |x|)) * (C1 * Real.exp (-p1 * |x|)) +
        M * a ^ 2 * (Ca * Real.exp (-pa * |x|)) ^ 2 +
        M * b ^ 2 * (Cb * Real.exp (-pb * |x|)) ^ 2 ≤
      (N * Cτ * C1 + M * a ^ 2 * Ca ^ 2 + M * b ^ 2 * Cb ^ 2) *
        Real.exp (-d * |x|) := by
  have hmix := mul_exp_decay_le Cτ C1 pτ p1 d x hCτ hC1 hdτ
  have hae : (Ca * Real.exp (-pa * |x|)) ^ 2 ≤
      Ca ^ 2 * Real.exp (-d * |x|) := by
    simpa [pow_two] using mul_exp_decay_le Ca Ca pa pa d x hCa hCa hda
  have hbe : (Cb * Real.exp (-pb * |x|)) ^ 2 ≤
      Cb ^ 2 * Real.exp (-d * |x|) := by
    simpa [pow_two] using mul_exp_decay_le Cb Cb pb pb d x hCb hCb hdb
  have hmix' := mul_le_mul_of_nonneg_left hmix hN
  have hae' := mul_le_mul_of_nonneg_left hae (mul_nonneg hM (sq_nonneg a))
  have hbe' := mul_le_mul_of_nonneg_left hbe (mul_nonneg hM (sq_nonneg b))
  calc
    _ ≤ N * ((Cτ * C1) * Real.exp (-d * |x|)) +
        M * a ^ 2 * (Ca ^ 2 * Real.exp (-d * |x|)) +
        M * b ^ 2 * (Cb ^ 2 * Real.exp (-d * |x|)) := by
      simpa [mul_assoc] using add_le_add (add_le_add hmix' hae') hbe'
    _ = _ := by ring
private lemma norm_kernel_le_of_exp_bounds
    (τ α β y : ℂ) (a b L N M Cτ C1 Ca Cb pτ p1 pa pb d x : ℝ)
    (hdτ : d ≤ pτ + p1) (hda : d ≤ pa + pa) (hdb : d ≤ pb + pb)
    (hpref : ‖(1 : ℂ) / (2 * y)‖ ≤ L) (hτ : ‖τ‖ ≤ N)
    (hα : ‖α‖ ≤ M) (hβ : ‖β‖ ≤ M)
    (hsτ : ‖(Complex.sinh (τ * y))⁻¹‖ ≤ Cτ * Real.exp (-pτ * |x|))
    (hs1 : ‖(Complex.sinh y)⁻¹‖ ≤ C1 * Real.exp (-p1 * |x|))
    (hsa : ‖(Complex.sinh (a * y))⁻¹‖ ≤ Ca * Real.exp (-pa * |x|))
    (hsb : ‖(Complex.sinh (b * y))⁻¹‖ ≤ Cb * Real.exp (-pb * |x|)) :
    ‖complexComparisonKernel τ 1 a b α β y‖ ≤
      L * (N * Cτ * C1 + M * a ^ 2 * Ca ^ 2 + M * b ^ 2 * Cb ^ 2) *
        Real.exp (-d * |x|) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hpref
  have hN : 0 ≤ N := (norm_nonneg τ).trans hτ
  have hM : 0 ≤ M := (norm_nonneg α).trans hα
  have hCτ : 0 ≤ Cτ := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp
    ((norm_nonneg _).trans hsτ)
  have hC1 : 0 ≤ C1 := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp
    ((norm_nonneg _).trans hs1)
  have hCa : 0 ≤ Ca := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp
    ((norm_nonneg _).trans hsa)
  have hCb : 0 ≤ Cb := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp
    ((norm_nonneg _).trans hsb)
  have hraw := norm_kernel_le_of_inv_bounds τ α β y a b L N M
    (Cτ * Real.exp (-pτ * |x|)) (C1 * Real.exp (-p1 * |x|))
    (Ca * Real.exp (-pa * |x|)) (Cb * Real.exp (-pb * |x|))
    hpref hτ hα hβ hsτ hs1 hsa hsb
  have hsum := complex_period_comparison_decay_sum_le N M a b Cτ C1 Ca Cb
    pτ p1 pa pb d x hN hM hCτ hC1 hCa hCb hdτ hda hdb
  exact hraw.trans (by
    calc
      _ ≤ L * ((N * Cτ * C1 + M * a ^ 2 * Ca ^ 2 + M * b ^ 2 * Cb ^ 2) *
          Real.exp (-d * |x|)) := mul_le_mul_of_nonneg_left hsum hL
      _ = _ := by ring)
theorem exists_norm_complexComparisonKernel_le
    {τ₀ a b M r d : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hrτ : r < Real.pi / τ₀) (hr1 : r < Real.pi)
    (hra : r < Real.pi / a) (hrb : r < Real.pi / b)
    (hd : 0 < d) (hdτ : d < τ₀ + 1) (hda : d < 2 * a) (hdb : d < 2 * b) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (τ : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε →
      ∀ (α β : ℂ), ‖α‖ ≤ M → ‖β‖ ≤ M → ∀ x : ℝ,
        ‖complexComparisonKernel τ 1 a b α β
          ((x : ℂ) + (r : ℂ) * I)‖ ≤ C * Real.exp (-d * |x|) := by
  have hτ₀ : 0 < τ₀ := (div_pos_iff_of_pos_left Real.pi_pos).mp (hr.trans hrτ)
  obtain ⟨pτ, p1, pa, pb, hpτ, hpττ, hp1, hp11, hpsum,
    hpa, hpaa, hpasum, hpb, hpbb, hpbsum⟩ :=
    exists_complex_period_comparison_decay_rates hτ₀ hd hdτ hda hdb
  obtain ⟨ε, Cτ, hε, hCτ, hτinv⟩ :=
    exists_norm_inv_sinh_mul_horizontal_le_near_real hτ₀ hpτ hpττ hr hrτ
  obtain ⟨C1, hC1, h1inv⟩ :=
    exists_norm_inv_sinh_real_horizontal_le hp1 hp11 hr (by simpa using hr1)
  obtain ⟨Ca, hCa, hainv⟩ :=
    exists_norm_inv_sinh_real_horizontal_le hpa hpaa hr hra
  obtain ⟨Cb, hCb, hbinv⟩ :=
    exists_norm_inv_sinh_real_horizontal_le hpb hpbb hr hrb
  let L := 1 / (2 * r)
  let N := τ₀ + ε
  let C := L * (N * Cτ * C1 + M * a ^ 2 * Ca ^ 2 + M * b ^ 2 * Cb ^ 2)
  have hC : 0 < C := by positivity
  refine ⟨ε, C, hε, hC, ?_⟩
  intro τ hτ α β hα hβ x
  let y : ℂ := (x : ℂ) + (r : ℂ) * I
  exact norm_kernel_le_of_exp_bounds
    τ α β y a b L N M Cτ C1 Ca Cb
    pτ p1 pa pb d x hpsum.le (by nlinarith [hpasum]) (by nlinarith [hpbsum])
    (by simpa [y, L] using norm_comparison_prefactor_horizontal_le x r hr)
    (by simpa [N] using norm_le_real_add_of_norm_sub_le hτ₀.le hτ) hα hβ
    (by simpa [y] using hτinv τ hτ x)
    (by simpa [y] using h1inv x) (by simpa [y] using hainv x) (by simpa [y] using hbinv x)
private lemma exists_intermediate_rates_with_common_gap
    {τ₀ a b pτ p1 pa pb : ℝ}
    (hpτ : pτ < τ₀) (hp1 : p1 < 1) (hpa : pa < a) (hpb : pb < b) :
    ∃ Bτ B1 Ba Bb g : ℝ, 0 < g ∧
      pτ < Bτ ∧ Bτ < τ₀ ∧ p1 < B1 ∧ B1 < 1 ∧
      pa < Ba ∧ Ba < a ∧ pb < Bb ∧ Bb < b ∧
      g ≤ Bτ - pτ ∧ g ≤ B1 - p1 ∧ g ≤ Ba - pa ∧ g ≤ Bb - pb := by
  let Bτ := (pτ + τ₀) / 2
  let B1 := (p1 + 1) / 2
  let Ba := (pa + a) / 2
  let Bb := (pb + b) / 2
  let g := min (Bτ - pτ) (min (B1 - p1) (min (Ba - pa) (Bb - pb)))
  have hpτB : pτ < Bτ := by dsimp [Bτ]; linarith
  have hBτ : Bτ < τ₀ := by dsimp [Bτ]; linarith
  have hp1B : p1 < B1 := by dsimp [B1]; linarith
  have hB1 : B1 < 1 := by dsimp [B1]; linarith
  have hpaB : pa < Ba := by dsimp [Ba]; linarith
  have hBa : Ba < a := by dsimp [Ba]; linarith
  have hpbB : pb < Bb := by dsimp [Bb]; linarith
  have hBb : Bb < b := by dsimp [Bb]; linarith
  have hg : 0 < g := lt_min (sub_pos.mpr hpτB)
    (lt_min (sub_pos.mpr hp1B) (lt_min (sub_pos.mpr hpaB) (sub_pos.mpr hpbB)))
  exact ⟨Bτ, B1, Ba, Bb, g, hg, hpτB, hBτ, hp1B, hB1, hpaB, hBa, hpbB, hBb,
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
private lemma norm_inv_sinh_tail_le_of_common_gap
    {τ : ℂ} {x s r p B g T : ℝ} (hp : 0 < p) (hpB : p < B)
    (hτre : B ≤ τ.re) (hτim : |τ.im| ≤ 1) (hg : 0 < g) (hgap : g ≤ B - p)
    (hs : s ∈ Set.Icc 0 r) (hT : (r + 1) / g ≤ T) (hx : T ≤ |x|) :
    ‖(Complex.sinh (τ * ((x : ℂ) + (s : ℂ) * I)))⁻¹‖ ≤
      (2 / (1 - Real.exp (-2))) * Real.exp (-p * |x|) := by
  have hbase : s + 1 ≤ g * |x| := by
    have := (div_le_iff₀ hg).mp (hT.trans hx)
    linarith [hs.2]
  have htail : s + 1 ≤ (B - p) * |x| :=
    hbase.trans (mul_le_mul_of_nonneg_right hgap (abs_nonneg x))
  exact norm_inv_sinh_horizontal_tail_le hp hpB hτre hτim hs.1 htail
private lemma inv_sinh_tail_constant_pos :
    0 < 2 / (1 - Real.exp (-2)) :=
  div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
private lemma norm_kernel_tail_le_of_common_gap
    {τ α β : ℂ} {x s r a b M L N d pτ p1 pa pb Bτ B1 Ba Bb g T : ℝ}
    (hpτ : 0 < pτ) (hpτB : pτ < Bτ) (hp1 : 0 < p1) (hp1B : p1 < B1)
    (hpa : 0 < pa) (hpaB : pa < Ba) (hpb : 0 < pb) (hpbB : pb < Bb)
    (hB1 : B1 ≤ 1) (hBa : Ba ≤ a) (hBb : Bb ≤ b) (hg : 0 < g)
    (hgτ : g ≤ Bτ - pτ) (hg1 : g ≤ B1 - p1) (hga : g ≤ Ba - pa) (hgb : g ≤ Bb - pb)
    (hsum : d ≤ pτ + p1) (hsuma : d ≤ pa + pa) (hsumb : d ≤ pb + pb)
    (hτbox : Bτ ≤ τ.re ∧ |τ.im| ≤ 1) (hs : s ∈ Set.Icc 0 r)
    (hT : (r + 1) / g ≤ T) (hx : T ≤ |x|)
    (hpref : ‖(1 : ℂ) / (2 * ((x : ℂ) + (s : ℂ) * I))‖ ≤ L)
    (hτnorm : ‖τ‖ ≤ N) (hα : ‖α‖ ≤ M) (hβ : ‖β‖ ≤ M) :
    ‖complexComparisonKernel τ 1 a b α β ((x : ℂ) + (s : ℂ) * I)‖ ≤
      L * (N * (2 / (1 - Real.exp (-2))) ^ 2 +
        M * a ^ 2 * (2 / (1 - Real.exp (-2))) ^ 2 +
        M * b ^ 2 * (2 / (1 - Real.exp (-2))) ^ 2) * Real.exp (-d * |x|) := by
  let y : ℂ := (x : ℂ) + (s : ℂ) * I
  let K := 2 / (1 - Real.exp (-2))
  have hsτ : ‖(Complex.sinh (τ * y))⁻¹‖ ≤ K * Real.exp (-pτ * |x|) := by
    simpa [y, K] using (norm_inv_sinh_tail_le_of_common_gap hpτ hpτB hτbox.1 hτbox.2
      hg hgτ hs hT hx)
  have hs1 : ‖(Complex.sinh y)⁻¹‖ ≤ K * Real.exp (-p1 * |x|) := by
    simpa [y, K] using (norm_inv_sinh_tail_le_of_common_gap
      (τ := (1 : ℂ)) hp1 hp1B hB1 (by simp) hg hg1 hs hT hx)
  have hsa : ‖(Complex.sinh (a * y))⁻¹‖ ≤ K * Real.exp (-pa * |x|) := by
    simpa [y, K] using (norm_inv_sinh_tail_le_of_common_gap
      (τ := (a : ℂ)) hpa hpaB hBa (by simp) hg hga hs hT hx)
  have hsb : ‖(Complex.sinh (b * y))⁻¹‖ ≤ K * Real.exp (-pb * |x|) := by
    simpa [y, K] using (norm_inv_sinh_tail_le_of_common_gap
      (τ := (b : ℂ)) hpb hpbB hBb (by simp) hg hgb hs hT hx)
  simpa [y, K, pow_two, mul_assoc] using
    norm_kernel_le_of_exp_bounds τ α β y a b L N M K K K K
      pτ p1 pa pb d x hsum hsuma hsumb (by simpa [y] using hpref)
      hτnorm hα hβ hsτ hs1 hsa hsb
private lemma exists_norm_kernel_tail_le_of_rates
    {τ₀ a b M r d pτ p1 pa pb : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hpτ : 0 < pτ) (hpττ : pτ < τ₀)
    (hp1 : 0 < p1) (hp11 : p1 < 1) (hpsum : d < pτ + p1)
    (hpa : 0 < pa) (hpaa : pa < a) (hpasum : d < 2 * pa)
    (hpb : 0 < pb) (hpbb : pb < b) (hpbsum : d < 2 * pb) :
    ∃ ε C T : ℝ, 0 < ε ∧ 0 < C ∧ 0 < T ∧
      ∀ (τ : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε →
      ∀ (α β : ℂ), ‖α‖ ≤ M → ‖β‖ ≤ M →
      ∀ (s : ℝ), s ∈ Set.Icc 0 r → ∀ x : ℝ, T ≤ |x| →
        ‖complexComparisonKernel τ 1 a b α β
          ((x : ℂ) + (s : ℂ) * I)‖ ≤ C * Real.exp (-d * |x|) := by
  have hτ₀ : 0 < τ₀ := hpτ.trans hpττ
  obtain ⟨Bτ, B1, Ba, Bb, g, hg, hpτB, hBτ, hp1B, hB1, hpaB, hBa,
    hpbB, hBb, hgτ, hg1, hga, hgb⟩ :=
    exists_intermediate_rates_with_common_gap hpττ hp11 hpaa hpbb
  obtain ⟨ε, hε, hnear⟩ := exists_closedBall_re_ge_abs_im_le hBτ
  let K := 2 / (1 - Real.exp (-2))
  have hK : 0 < K := inv_sinh_tail_constant_pos
  let L : ℝ := 1 / 2
  let N := τ₀ + ε
  let T := (r + 1) / g + 1
  let C := L * (N * K ^ 2 + M * a ^ 2 * K ^ 2 + M * b ^ 2 * K ^ 2)
  have hL : 0 < L := by dsimp [L]; norm_num
  have hN : 0 < N := by dsimp [N]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hT1 : 1 ≤ T := by
    dsimp [T]
    exact le_add_of_nonneg_left (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ε, C, T, hε, hC, hT, ?_⟩
  intro τ hτ α β hα hβ s hs x hx
  have hτnorm : ‖τ‖ ≤ N := by
    simpa [N] using norm_le_real_add_of_norm_sub_le hτ₀.le hτ
  have hpref : ‖(1 : ℂ) / (2 * ((x : ℂ) + (s : ℂ) * I))‖ ≤ L := by
    simpa [L] using norm_comparison_prefactor_tail_le x s (hT1.trans hx)
  have hTdiv : (r + 1) / g ≤ T := by dsimp [T]; linarith
  simpa [C, K] using norm_kernel_tail_le_of_common_gap
    hpτ hpτB hp1 hp1B hpa hpaB hpb hpbB hB1.le hBa.le hBb.le hg hgτ hg1 hga hgb
    hpsum.le (by nlinarith [hpasum]) (by nlinarith [hpbsum]) (hnear τ hτ) hs hTdiv hx
    hpref hτnorm hα hβ
theorem exists_norm_complexComparisonKernel_tail_le
    {τ₀ a b M r d : ℝ} (hτ₀ : 0 < τ₀) (hM : 0 ≤ M) (hr : 0 ≤ r) (hd : 0 < d)
    (hdτ : d < τ₀ + 1) (hda : d < 2 * a) (hdb : d < 2 * b) :
    ∃ ε C T : ℝ, 0 < ε ∧ 0 < C ∧ 0 < T ∧
      ∀ (τ : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε →
      ∀ (α β : ℂ), ‖α‖ ≤ M → ‖β‖ ≤ M →
      ∀ (s : ℝ), s ∈ Set.Icc 0 r → ∀ x : ℝ, T ≤ |x| →
        ‖complexComparisonKernel τ 1 a b α β
          ((x : ℂ) + (s : ℂ) * I)‖ ≤ C * Real.exp (-d * |x|) := by
  obtain ⟨pτ, p1, pa, pb, hpτ, hpττ, hp1, hp11, hpsum,
    hpa, hpaa, hpasum, hpb, hpbb, hpbsum⟩ :=
    exists_complex_period_comparison_decay_rates hτ₀ hd hdτ hda hdb
  exact exists_norm_kernel_tail_le_of_rates hM hr
    hpτ hpττ hp1 hp11 hpsum hpa hpaa hpasum hpb hpbb hpbsum
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
private noncomputable def complexComparisonAlpha (a b : ℝ) (τ : ℂ) : ℂ :=
  ((b : ℂ) ^ 2 - (τ ^ 2 + 1) / 2) / ((b : ℂ) ^ 2 - (a : ℂ) ^ 2)
private noncomputable def complexComparisonBeta (a b : ℝ) (τ : ℂ) : ℂ :=
  ((τ ^ 2 + 1) / 2 - (a : ℂ) ^ 2) / ((b : ℂ) ^ 2 - (a : ℂ) ^ 2)
private lemma complexComparisonAlpha_add_beta {a b : ℝ}
    (hab : (a : ℂ) ^ 2 ≠ (b : ℂ) ^ 2) (τ : ℂ) :
    complexComparisonAlpha a b τ + complexComparisonBeta a b τ = 1 := by
  unfold complexComparisonAlpha complexComparisonBeta
  have hden : (b : ℂ) ^ 2 - (a : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hden]
  ring
private lemma complexComparisonAlpha_mul_sq_add_beta_mul_sq {a b : ℝ}
    (hab : (a : ℂ) ^ 2 ≠ (b : ℂ) ^ 2) (τ : ℂ) :
    complexComparisonAlpha a b τ * (a : ℂ) ^ 2 +
        complexComparisonBeta a b τ * (b : ℂ) ^ 2 = (τ ^ 2 + 1) / 2 := by
  unfold complexComparisonAlpha complexComparisonBeta
  have hden : (b : ℂ) ^ 2 - (a : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hden]
  ring
private lemma exists_norm_complex_comparison_coeff_le (a b : ℝ) (τ₀ : ℂ) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ τ : ℂ, ‖τ - τ₀‖ ≤ ε →
      ‖complexComparisonAlpha a b τ‖ ≤ M ∧ ‖complexComparisonBeta a b τ‖ ≤ M := by
  let M := max ‖complexComparisonAlpha a b τ₀‖ ‖complexComparisonBeta a b τ₀‖ + 1
  have hM : 0 < M := by
    dsimp [M]
    linarith [norm_nonneg (complexComparisonAlpha a b τ₀),
      le_max_left ‖complexComparisonAlpha a b τ₀‖ ‖complexComparisonBeta a b τ₀‖]
  have hα : ContinuousAt (fun τ => ‖complexComparisonAlpha a b τ‖) τ₀ := by
    unfold complexComparisonAlpha
    fun_prop
  have hβ : ContinuousAt (fun τ => ‖complexComparisonBeta a b τ‖) τ₀ := by
    unfold complexComparisonBeta
    fun_prop
  have hnear : {τ : ℂ | ‖complexComparisonAlpha a b τ‖ < M ∧
      ‖complexComparisonBeta a b τ‖ < M} ∈ 𝓝 τ₀ := by
    apply (hα.eventually_lt continuousAt_const ?_).and
      (hβ.eventually_lt continuousAt_const ?_)
    · dsimp [M]
      linarith [le_max_left ‖complexComparisonAlpha a b τ₀‖
        ‖complexComparisonBeta a b τ₀‖]
    · dsimp [M]
      linarith [le_max_right ‖complexComparisonAlpha a b τ₀‖
        ‖complexComparisonBeta a b τ₀‖]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ / 2, M, half_pos hδ, hM, ?_⟩
  intro τ hτ
  have hbounds := hsub (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hτ.trans_lt (half_lt_self hδ))
  exact ⟨hbounds.1.le, hbounds.2.le⟩
private lemma norm_inv_le_two_div_of_norm_sub_le {τ : ℂ} {τ₀ ε : ℝ}
    (hτ₀ : 0 < τ₀) (hε : ε ≤ τ₀ / 2) (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ ε) :
    ‖τ⁻¹‖ ≤ 2 / τ₀ := by
  have htri : τ₀ ≤ ‖τ - (τ₀ : ℂ)‖ + ‖τ‖ := by
    calc
      τ₀ = ‖(τ₀ : ℂ)‖ := by simp [abs_of_pos hτ₀]
      _ = ‖τ - (τ - (τ₀ : ℂ))‖ := by ring_nf
      _ ≤ ‖τ - (τ₀ : ℂ)‖ + ‖τ‖ := by
        simpa [add_comm] using norm_sub_le τ (τ - (τ₀ : ℂ))
  have hlower : τ₀ / 2 ≤ ‖τ‖ := by linarith
  rw [norm_inv]
  calc
    ‖τ‖⁻¹ ≤ (τ₀ / 2)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (half_pos hτ₀) hlower
    _ = 2 / τ₀ := by field_simp
private lemma period_domain_and_inv_bound_of_norm_sub_le
    {τ z : ℂ} {τ₀ c ε : ℝ} (hτ₀ : 0 < τ₀) (hc : c < (τ₀ + 1) / 2)
    (hετ : ε ≤ τ₀ / 2) (hεstrip : ε ≤ (τ₀ + 1 - 2 * c) / 2)
    (hτ : ‖τ - (τ₀ : ℂ)‖ ≤ ε) (hzim : |z.im| ≤ c) :
    0 < τ.re ∧ |z.im| < (τ.re + 1) / 2 ∧ ‖τ⁻¹‖ ≤ 2 / τ₀ := by
  have hre : τ₀ - ε ≤ τ.re :=
    (re_ge_and_abs_im_le_of_norm_sub_le (b := τ₀ - ε) (M := ε) hτ (by linarith)
      le_rfl).1
  refine ⟨by linarith [hετ], by linarith [hεstrip], ?_⟩
  exact norm_inv_le_two_div_of_norm_sub_le hτ₀ hετ hτ
private lemma le_max_mul_exp_neg_of_le {x C q κ t : ℝ}
    (h : x ≤ C * Real.exp (-q * t)) (hκ : κ ≤ q) (ht : 0 ≤ t) :
    x ≤ max C 0 * Real.exp (-κ * t) := by
  calc
    x ≤ C * Real.exp (-q * t) := h
    _ ≤ max C 0 * Real.exp (-q * t) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _)
    _ ≤ max C 0 * Real.exp (-κ * t) := by
      gcongr
private lemma exists_common_complex_period_radius {εcoeff εcomparison τ₀ c : ℝ}
    (hεcoeff : 0 < εcoeff) (hεcomparison : 0 < εcomparison) (hτ₀ : 0 < τ₀)
    (hc : c < (τ₀ + 1) / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εcoeff ∧ ε ≤ εcomparison ∧ ε ≤ τ₀ / 2 ∧
      ε ≤ (τ₀ + 1 - 2 * c) / 2 := by
  let ε := min εcoeff (min εcomparison (min (τ₀ / 2) ((τ₀ + 1 - 2 * c) / 2)))
  have hgap : 0 < τ₀ + 1 - 2 * c := by linarith
  refine ⟨ε, by dsimp [ε]; positivity, min_le_left _ _, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
private lemma fixed_comparison_contour_geometry {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    let a := τ₀ + 1
    let b := τ₀ + 2
    let r := Real.pi / (4 * b)
    0 < a ∧ 0 < b ∧ (a : ℂ) ^ 2 ≠ (b : ℂ) ^ 2 ∧ 0 < r ∧
      2 * r < Real.pi / τ₀ ∧ 2 * r < Real.pi ∧
      2 * r < Real.pi / a ∧ 2 * r < Real.pi / b := by
  dsimp only
  have ha : 0 < τ₀ + 1 := by linarith
  have hb : 0 < τ₀ + 2 := by linarith
  have hab : τ₀ + 1 < τ₀ + 2 := by linarith
  have habC : ((τ₀ + 1 : ℝ) : ℂ) ^ 2 ≠ ((τ₀ + 2 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast ((sq_lt_sq₀ ha.le hb.le).2 hab).ne
  have hr : 0 < Real.pi / (4 * (τ₀ + 2)) := by positivity
  have hrb : 2 * (Real.pi / (4 * (τ₀ + 2))) < Real.pi / (τ₀ + 2) := by
    have hπb : 0 < Real.pi / (τ₀ + 2) := div_pos Real.pi_pos hb
    rw [show 2 * (Real.pi / (4 * (τ₀ + 2))) =
      (Real.pi / (τ₀ + 2)) / 2 by field_simp [hb.ne']; ring]
    linarith
  have hπbτ : Real.pi / (τ₀ + 2) < Real.pi / τ₀ :=
    div_lt_div_of_pos_left Real.pi_pos hτ₀ (by linarith)
  have hπba : Real.pi / (τ₀ + 2) < Real.pi / (τ₀ + 1) :=
    div_lt_div_of_pos_left Real.pi_pos ha hab
  have hπb1 : Real.pi / (τ₀ + 2) < Real.pi := by
    apply (div_lt_iff₀ hb).2
    nlinarith [Real.pi_pos]
  exact ⟨ha, hb, habC, hr, hrb.trans hπbτ, hrb.trans hπb1,
    hrb.trans hπba, hrb⟩
private lemma fixed_comparison_decay_geometry {τ₀ c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < (τ₀ + 1) / 2) :
    let a := τ₀ + 1
    let b := τ₀ + 2
    let d := c + (τ₀ + 1) / 2
    0 < d ∧ 2 * c < d ∧ d < τ₀ + 1 ∧ d < 2 * a ∧ d < 2 * b := by
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
private lemma norm_comparisonIntegral_le_of_bounds
    {τ z α β : ℂ} {a b r c d Cline Ctail T : ℝ}
    (hr : 0 < r) (hCline : 0 < Cline) (hcd : 2 * c < d)
    (hJ : DifferentiableOn ℂ (complexComparisonKernel τ 1 a b α β)
      {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r})
    (htail : ∀ x : ℝ, T ≤ |x| → ∀ s ∈ Icc 0 r,
      ‖complexComparisonKernel τ 1 a b α β (x + s * I)‖ ≤
        Ctail * Real.exp (-d * |x|))
    (hline : ∀ x : ℝ,
      ‖complexComparisonKernel τ 1 a b α β (x + r * I)‖ ≤
        Cline * Real.exp (-d * |x|))
    (hz : |z.im| ≤ c) :
    ‖complexComparisonIntegral τ a b α β z‖ ≤
      ((∫ x : ℝ, Cline * Real.exp (-(d - 2 * c) * |x|)) / 2) *
        Real.exp (-(2 * r) * z.re) := by
  let W : ℝ → ℝ := fun x => Cline * Real.exp (-(d - 2 * c) * |x|)
  have hWint : Integrable W := by
    apply integrable_of_continuous_norm_le_mul_exp_neg_abs
      (C := Cline) (d := d - 2 * c) (T := 0) (by fun_prop) (by linarith)
    intro x _
    simp [W, Real.norm_eq_abs, abs_of_pos hCline]
  have hcontour := integral_mul_sin_eq_exp_mul_integral_of_odd
    (r := r) (C := Ctail) (d := d) (T := T)
    (complexComparisonKernel τ 1 a b α β) hr hJ
    (complexComparisonKernel_neg τ 1 a b α β) htail
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (by norm_num)) hcd)
  have hmajor : ∀ u : ℝ,
      ‖complexComparisonKernel τ 1 a b α β (u + r * I)‖ *
          Real.exp (2 * c * |u|) ≤ W u := by
    intro u
    calc
      _ ≤ (Cline * Real.exp (-d * |u|)) * Real.exp (2 * c * |u|) :=
        mul_le_mul_of_nonneg_right (hline u) (Real.exp_nonneg _)
      _ = W u := by
        dsimp [W]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  simpa [complexComparisonIntegral, W] using
    norm_integral_mul_sin_le_of_integrable_majorant
      (complexComparisonKernel τ 1 a b α β) r c W hWint hmajor hz hcontour
private lemma differentiableOn_closed_upper_strip_of_abs_im_lt
    {J : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hJ : DifferentiableOn ℂ J {w : ℂ | |w.im| < 2 * r}) :
    DifferentiableOn ℂ J {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r} :=
  hJ.mono fun w hw => by
    change |w.im| < 2 * r
    rw [abs_lt]
    constructor <;> linarith [hw.1, hw.2]
private lemma exists_norm_comparisonIntegral_le
    {τ₀ a b r c d M : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hrτ : 2 * r < Real.pi / τ₀)
    (hr1 : 2 * r < Real.pi) (hra : 2 * r < Real.pi / a)
    (hrb : 2 * r < Real.pi / b) (hd : 0 < d) (hcd : 2 * c < d)
    (hdτ : d < τ₀ + 1) (hda : d < 2 * a) (hdb : d < 2 * b) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 ≤ A ∧ ∀ (τ α β z : ℂ),
      ‖τ - (τ₀ : ℂ)‖ ≤ ε → ‖α‖ ≤ M → ‖β‖ ≤ M → α + β = 1 →
      α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (τ ^ 2 + 1) / 2 → |z.im| ≤ c →
      ‖complexComparisonIntegral τ a b α β z‖ ≤
        A * Real.exp (-(2 * r) * z.re) := by
  have hτ₀ := (div_pos_iff_of_pos_left Real.pi_pos).mp ((mul_pos (by norm_num) hr).trans hrτ)
  have ha := (div_pos_iff_of_pos_left Real.pi_pos).mp ((mul_pos (by norm_num) hr).trans hra)
  have hb := (div_pos_iff_of_pos_left Real.pi_pos).mp ((mul_pos (by norm_num) hr).trans hrb)
  obtain ⟨εl, Cl, hεl, hCl, hl⟩ :=
    exists_norm_complexComparisonKernel_le
      hM hr (by linarith) (by linarith) (by linarith) (by linarith) hd hdτ hda hdb
  obtain ⟨εt, Ct, T, hεt, hCt, _, ht⟩ :=
    exists_norm_complexComparisonKernel_tail_le
      hτ₀ hM hr.le hd hdτ hda hdb
  obtain ⟨δ, hδ, hhol⟩ := Metric.mem_nhds_iff.mp
    (eventually_differentiableOn_complexComparisonKernel
      hτ₀ ha hb hrτ hr1 hra hrb)
  let ε := min εl (min εt (δ / 2))
  let A := (∫ x : ℝ, Cl * Real.exp (-(d - 2 * c) * |x|)) / 2
  refine ⟨ε, A, by dsimp [ε]; positivity, ?_, ?_⟩
  · exact div_nonneg (integral_nonneg fun x => mul_nonneg hCl.le (Real.exp_nonneg _)) (by norm_num)
  intro τ α β z hτ hα hβ hsum hquad hz
  have hJfull := hhol (show τ ∈ Metric.ball (τ₀ : ℂ) δ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hτ.trans_lt ((min_le_right _ _).trans (min_le_right _ _) |>.trans_lt
      (half_lt_self hδ))) α β hsum hquad
  have hJ := differentiableOn_closed_upper_strip_of_abs_im_lt hr hJfull
  simpa [A] using norm_comparisonIntegral_le_of_bounds
    hr hCl hcd hJ
      (fun x hx s hs => ht τ (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
        α β hα hβ s hs x hx)
      (hl τ (hτ.trans (min_le_left _ _)) α β hα hβ) hz
private lemma exists_norm_logRemainder_self_le_rate {a c κ : ℝ}
    (ha : 0 < a) (hc : c < a) (hκ : κ ≤ Real.pi / a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ c →
      ‖hyperbolicGammaLogRemainder a a z‖ ≤ B * Real.exp (-κ * z.re) := by
  obtain ⟨C, hC⟩ := norm_hyperbolicGammaLog_self_add_le ha
    (div_pos Real.pi_pos ha) hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z hzre hzim
  have h := hC z hzre hzim
  rw [show (Real.pi / a - 2 * Real.pi / a) * z.re =
    -(Real.pi / a) * z.re by ring] at h
  rw [hyperbolicGammaLogRemainder_self a z ha.ne']
  exact le_max_mul_exp_neg_of_le h hκ hzre
private lemma exists_norm_equal_period_remainders_le_rate
    {a b c κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hca : c < a) (hcb : c < b)
    (hκa : κ ≤ Real.pi / a) (hκb : κ ≤ Real.pi / b) :
    ∃ Ba Bb : ℝ, 0 ≤ Ba ∧ 0 ≤ Bb ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ c →
        ‖hyperbolicGammaLogRemainder a a z‖ ≤ Ba * Real.exp (-κ * z.re)) ∧
      ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ c →
        ‖hyperbolicGammaLogRemainder b b z‖ ≤ Bb * Real.exp (-κ * z.re) := by
  obtain ⟨Ba, hBa, hEa⟩ :=
    exists_norm_logRemainder_self_le_rate ha hca hκa
  obtain ⟨Bb, hBb, hEb⟩ :=
    exists_norm_logRemainder_self_le_rate hb hcb hκb
  exact ⟨Ba, Bb, hBa, hBb, hEa, hEb⟩
private lemma norm_coeff_mul_sq_mul_le {α E : ℂ} {a M B e : ℝ}
    (hα : ‖α‖ ≤ M) (hE : ‖E‖ ≤ B * e) :
    ‖α * (a : ℂ) ^ 2 * E‖ ≤ M * a ^ 2 * B * e := by
  have hM : 0 ≤ M := (norm_nonneg α).trans hα
  calc
    _ = ‖α‖ * a ^ 2 * ‖E‖ := by
      rw [norm_mul, norm_mul]
      simp [norm_pow, Complex.norm_real, sq_abs]
    _ ≤ M * a ^ 2 * ‖E‖ := by gcongr
    _ ≤ M * a ^ 2 * (B * e) := by gcongr
    _ = _ := by ring
private lemma norm_remainder_le_of_comparison_errors
    {τ α β E Ea Eb D : ℂ} {a b K M Ba Bb A e : ℝ}
    (hτ : τ ≠ 0)
    (hα : ‖α‖ ≤ M) (hβ : ‖β‖ ≤ M) (hinv : ‖τ⁻¹‖ ≤ K)
    (hEa : ‖Ea‖ ≤ Ba * e) (hEb : ‖Eb‖ ≤ Bb * e) (hD : ‖D‖ ≤ A * e)
    (hidentity : τ * E = α * (a : ℂ) ^ 2 * Ea + β * (b : ℂ) ^ 2 * Eb + D) :
    ‖E‖ ≤ K * (M * a ^ 2 * Ba + M * b ^ 2 * Bb + A) * e := by
  have hK : 0 ≤ K := (norm_nonneg τ⁻¹).trans hinv
  have hsolve : E = τ⁻¹ * (α * (a : ℂ) ^ 2 * Ea + β * (b : ℂ) ^ 2 * Eb + D) := by
    rw [← hidentity]
    field_simp
  have htermA := norm_coeff_mul_sq_mul_le (a := a) hα hEa
  have htermB := norm_coeff_mul_sq_mul_le (a := b) hβ hEb
  have hterms : ‖α * (a : ℂ) ^ 2 * Ea‖ + ‖β * (b : ℂ) ^ 2 * Eb‖ + ‖D‖ ≤
      (M * a ^ 2 * Ba + M * b ^ 2 * Bb + A) * e := by
    calc
      _ ≤ M * a ^ 2 * Ba * e + M * b ^ 2 * Bb * e + A * e := add_le_add (add_le_add htermA htermB) hD
      _ = _ := by ring
  rw [hsolve, norm_mul]
  calc
    _ ≤ K * (‖α * (a : ℂ) ^ 2 * Ea‖ + ‖β * (b : ℂ) ^ 2 * Eb‖ + ‖D‖) := by
      apply mul_le_mul hinv _ (norm_nonneg _) hK
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ K * ((M * a ^ 2 * Ba + M * b ^ 2 * Bb + A) * e) :=
      mul_le_mul_of_nonneg_left hterms hK
    _ = _ := by ring
theorem exists_norm_doubleSineComplexLogRemainder_le
    {τ₀ c : ℝ} (hτ₀ : 0 < τ₀) (hc0 : 0 ≤ c) (hc : c < (τ₀ + 1) / 2) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ (τ z : ℂ), ‖τ - (τ₀ : ℂ)‖ ≤ ε → 0 ≤ z.re → |z.im| ≤ c →
        ‖doubleSineComplexLogRemainder z τ‖ ≤
          C * Real.exp (-κ * z.re) := by
  let a := τ₀ + 1; let b := τ₀ + 2; let r := Real.pi / (4 * b); let κ := 2 * r
  obtain ⟨ha, hb, hab, hr, hrτ, hr1, hra, hrb⟩ := fixed_comparison_contour_geometry hτ₀
  obtain ⟨hd, hcd, hdτ, hda, hdb⟩ := fixed_comparison_decay_geometry hc0 hc
  obtain ⟨εcoeff, M, hεcoeff, hM, hcoeff⟩ := exists_norm_complex_comparison_coeff_le a b (τ₀ : ℂ)
  obtain ⟨εcomparison, A, hεcomparison, hA, hcomparison⟩ :=
    exists_norm_comparisonIntegral_le
      hM.le hr hrτ hr1 hra hrb hd hcd hdτ hda hdb
  obtain ⟨Ba, Bb, hBa, hBb, hEa, hEb⟩ :=
    exists_norm_equal_period_remainders_le_rate (c := c) (κ := κ)
      ha hb (by linarith) (by linarith) hra.le hrb.le
  obtain ⟨ε, hε, hεcoeff', hεcomparison', hετ, hεstrip⟩ :=
    exists_common_complex_period_radius hεcoeff hεcomparison hτ₀ hc
  let C := (2 / τ₀) * (M * a ^ 2 * Ba + M * b ^ 2 * Bb + A) + 1
  refine ⟨ε, C, κ, hε, by dsimp [C]; positivity, by dsimp [κ]; positivity, ?_⟩
  intro τ z hτ hzre hzim
  have hcoeff' := hcoeff τ (hτ.trans hεcoeff')
  have hD := hcomparison τ (complexComparisonAlpha a b τ) (complexComparisonBeta a b τ) z
    (hτ.trans hεcomparison') hcoeff'.1 hcoeff'.2 (complexComparisonAlpha_add_beta hab τ)
    (complexComparisonAlpha_mul_sq_add_beta_mul_sq hab τ) hzim
  obtain ⟨hτre, hzτ, hinv⟩ := period_domain_and_inv_bound_of_norm_sub_le
    hτ₀ hc hετ hεstrip hτ hzim
  have hid := doubleSineComplexLogRemainder_comparison hτre hzτ
    (hzim.trans_lt (by linarith)) (hzim.trans_lt (by linarith))
    (complexComparisonAlpha_add_beta hab τ) (complexComparisonAlpha_mul_sq_add_beta_mul_sq hab τ)
  exact (norm_remainder_le_of_comparison_errors (fun h => by simpa [h] using hτre.ne')
    hcoeff'.1 hcoeff'.2 hinv (hEa z hzre hzim) (hEb z hzre hzim) hD hid).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_nonneg _))
end SIC
end
end

section
noncomputable section
open Filter Topology MeasureTheory Set
namespace SIC
theorem tendstoUniformlyOn_of_continuousAt_prod
    {α β E : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace E]
    {f : α × β → E} {K : Set α} (hK : IsCompact K) (y₀ : β)
    (hf : ∀ x ∈ K, ContinuousAt f (x, y₀)) :
    TendstoUniformlyOn (fun y x => f (x, y)) (fun x => f (x, y₀)) (𝓝 y₀) K := by
  have hs : IsCompact (K ×ˢ ({y₀} : Set β)) := hK.prod isCompact_singleton
  have hc : ∀ p ∈ K ×ˢ ({y₀} : Set β), ContinuousAt f p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy' : y = y₀ := Set.mem_singleton_iff.mp hy
    subst y
    exact hf x hx
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hr : {p : E × E | dist p.1 p.2 < ε} ∈ uniformity E :=
    Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun _ _ h => h⟩
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.mem_uniformity_dist.mp (hs.uniformContinuousAt_of_continuousAt f hc hr)
  filter_upwards [Metric.ball_mem_nhds y₀ hδ] with y hy
  intro x hx
  exact hmod (by simpa [dist_prod_same_left, dist_comm] using Metric.mem_ball.mp hy)
    ⟨hx, Set.mem_singleton y₀⟩
theorem exists_eventually_norm_le_of_continuousAt_prod
    {α β E : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [NormedAddCommGroup E]
    {f : α × β → E} {K : Set α} (hK : IsCompact K) (y₀ : β)
    (hf : ∀ x ∈ K, ContinuousAt f (x, y₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 y₀, ∀ x ∈ K, ‖f (x, y)‖ ≤ C := by
  have hcont : ContinuousOn (fun x => f (x, y₀)) K := by
    intro x hx
    have hp : ContinuousAt (fun z : α => (z, y₀)) x :=
      continuousAt_id.prodMk continuousAt_const
    exact ((hf x hx).comp_of_eq hp rfl).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  have hnear := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_of_continuousAt_prod hK y₀ hf)) 1 zero_lt_one
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  filter_upwards [hnear] with y hy x hx
  calc
    ‖f (x, y)‖ ≤ ‖f (x, y₀)‖ + ‖f (x, y₀) - f (x, y)‖ :=
      norm_le_norm_add_norm_sub _ _
    _ = ‖f (x, y₀)‖ + dist (f (x, y₀)) (f (x, y)) := by rw [dist_eq_norm]
    _ ≤ max M 0 + 1 := add_le_add ((hM x hx).trans (le_max_left _ _)) (le_of_lt (hy x hx))
theorem tendsto_intervalIntegral_of_continuousAt_prod
    {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α} [l.IsCountablyGenerated]
    {f : ℝ × α → E} {y₀ : α} (hl : l ≤ 𝓝 y₀) (a b : ℝ)
    (hf : ∀ x ∈ Set.uIcc a b, ContinuousAt f (x, y₀))
    (hmeas : ∀ᶠ y in l,
      AEStronglyMeasurable (fun x : ℝ => f (x, y))
        (volume.restrict (Set.uIoc a b))) :
    Tendsto (fun y => ∫ x in a..b, f (x, y)) l
      (𝓝 (∫ x in a..b, f (x, y₀))) := by
  obtain ⟨C, _, hC⟩ :=
    exists_eventually_norm_le_of_continuousAt_prod isCompact_uIcc y₀ hf
  have hu := tendstoUniformlyOn_of_continuousAt_prod isCompact_uIcc y₀ hf
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (bound := fun _ => C)
  · exact hmeas
  · filter_upwards [hC.filter_mono hl] with y hy
    exact .of_forall fun x hx => hy x (uIoc_subset_uIcc hx)
  · exact intervalIntegrable_const
  · exact .of_forall fun x hx => (hu.tendsto_at (uIoc_subset_uIcc hx)).mono_left hl
end SIC
end
end

section
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
theorem dist_faddeevModularUHPPoles_le_of_half_height (γ : SL(2, ℤ)) (m : ℤ)
    (τ : ℂ) (hτ : 0 < τ.im) (r : ℤ) (s : ℝ)
    {u : ℂ} (hu : u ∈ faddeevModularUHPPoles γ (m + 1) τ) :
    τ.im / 2 ≤ ‖((s : ℂ) + (((r : ℝ) + 1 / 2) * τ.im) * I) - u‖ :=
  half_height_le_norm_sub_periodLatticePoint τ hτ r u
    (isPeriodLatticePoint_of_qPochhammer_div_eq_zero γ τ hτ hu.1) s
theorem exists_pos_dist_fiveTerm_right_sides (γ : SL(2, ℤ)) (m : ℤ)
    (τ : ℂ) (hτ : 0 < τ.im) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ X : ℕ → ℝ, Tendsto X atTop atTop ∧
      (∀ n, ∀ t ∈ Set.uIcc a b, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
        δ ≤ ‖((X n : ℂ) + t * I) - u‖) ∧
      (∀ n, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ X n) := by
  obtain ⟨δ, hδ, X, hX, hdist, havoid⟩ :=
    exists_periodLattice_right_sides τ hτ.ne' a b
  refine ⟨δ, hδ, X, hX, ?_, ?_⟩
  · intro n t ht u hu
    exact hdist n t ht u
      (isPeriodLatticePoint_of_qPochhammer_div_eq_zero γ τ hτ hu.1)
  · intro n u hu
    exact havoid n u
      (isPeriodLatticePoint_of_qPochhammer_div_eq_zero γ τ hτ hu.1)
theorem eventually_fiveTerm_leftBound_lt (γ : SL(2, ℤ)) (m p : ℤ) (y τ₀ : ℂ) (x : ℝ)
    (hx : (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re - 1) /
      (γ 1 0 : ℝ) - y.re < x) :
    ∀ᶠ τ : ℂ in 𝓝 τ₀, (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x := by
  have hLeft : ContinuousAt (fun τ : ℂ =>
      (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
        (γ 1 0 : ℝ) - y.re) τ₀ := by
    unfold fltDenominator
    fun_prop
  exact hLeft.tendsto.eventually_lt_const hx
private lemma norm_sub_ge_re_gap (a b : ℂ) {δ : ℝ}
    (h : δ ≤ a.re - b.re) : δ ≤ ‖a - b‖ := by
  calc
    δ ≤ a.re - b.re := h
    _ ≤ |(a - b).re| := by rw [Complex.sub_re]; exact le_abs_self _
    _ ≤ ‖a - b‖ := Complex.abs_re_le_norm _
private lemma exists_pos_dist_left_vertical
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m p : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 ≤ (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (x : ℝ)
    (hxL : (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, ∀ u ∈ faddeevModularUHPZeros γ (m + p) τ,
      L ≤ ‖((x : ℂ) + t * I) + y - u‖ := by
  let L := x + y.re -
    (-(m + p : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) / (γ 1 0 : ℝ)
  have hL : 0 < L := by dsimp [L]; push_cast at hxL ⊢; linarith
  refine ⟨L, hL, ?_⟩
  intro t u hu
  have hb := re_upperBound_of_mem_faddeevModularUHPZeros γ hc (m + p) hτ he hu
  have hle : L ≤ x + y.re - u.re := by
    dsimp [L]
    push_cast at hb
    linarith
  exact norm_sub_ge_re_gap (((x : ℂ) + t * I) + y) u (by simpa using hle)
theorem finite_fiveTermPoleIndices_lt (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m : ℤ)
    {e : ℝ} (he : 0 < e) (C : ℝ) :
    {kj : ℤ × ℕ | 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
      (faddeevModularUHPIndex γ m kj.1 kj.2 : ℝ) * e + kj.2 < C}.Finite := by
  let f : ℤ × ℕ → ℤ × ℕ := fun kj => (faddeevModularUHPIndex γ m kj.1 kj.2, kj.2)
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine ((Set.finite_Icc (0 : ℤ) ⌈C / e⌉).prod
      (Set.finite_Icc (0 : ℕ) ⌈C⌉₊)).subset ?_
    rintro _ ⟨⟨k, j⟩, ⟨hN, hsum⟩, rfl⟩
    have hN' : (0 : ℝ) ≤ faddeevModularUHPIndex γ m k j := by exact_mod_cast hN
    have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hNbound : (faddeevModularUHPIndex γ m k j : ℝ) ≤ C / e := by
      apply (le_div_iff₀ he).mpr
      nlinarith
    have hjbound : (j : ℝ) ≤ C := by
      nlinarith [mul_nonneg hN' he.le]
    exact ⟨⟨hN, by exact_mod_cast hNbound.trans (Int.le_ceil _)⟩,
      ⟨Nat.zero_le _, by exact_mod_cast hjbound.trans (Nat.le_ceil _)⟩⟩
  · rintro ⟨k, j⟩ _ ⟨k', j'⟩ _ heq
    have hj : j = j' := congrArg Prod.snd heq
    subst j'
    have hN : faddeevModularUHPIndex γ m k j =
        faddeevModularUHPIndex γ m k' j := congrArg Prod.fst heq
    have hkc : k * γ 1 0 = k' * γ 1 0 := by
      dsimp [faddeevModularUHPIndex] at hN
      omega
    exact Prod.ext (mul_right_cancel₀ hc.ne' hkc) rfl
theorem finite_fiveTermPoles_re_lt (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m : ℤ)
    (τ : ℂ) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re) (x : ℝ) :
    {kj : ℤ × ℕ | 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
      (faddeevModularUHPPole γ τ kj.1 kj.2).re < x}.Finite := by
  have hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := Complex.ne_zero_of_re_pos he
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  refine (finite_fiveTermPoleIndices_lt γ hc m he
    ((γ 1 0 : ℝ) * x + (m : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)).subset ?_
  rintro ⟨k, j⟩ ⟨hN, hreal⟩
  refine ⟨hN, ?_⟩
  rw [re_faddeevModularUHPPole γ hc τ hε m k j] at hreal
  have hbound := (div_lt_iff₀ hc').mp hreal
  push_cast at hbound ⊢
  nlinarith
theorem exists_finset_fiveTermPoles_re_lt (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m : ℤ)
    (τ : ℂ) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re) (x : ℝ) :
    ∃ F : Finset (ℤ × ℕ), ∀ kj : ℤ × ℕ, kj ∈ F ↔
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x := by
  let hfin := finite_fiveTermPoles_re_lt γ hc m τ he x
  exact ⟨hfin.toFinset, fun kj => hfin.mem_toFinset⟩
theorem exists_pos_le_abs_sub_of_finset {α : Type*} (F : Finset α) (f : α → ℝ) (x : ℝ)
    (hx : ∀ a ∈ F, f a ≠ x) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ F, δ ≤ |f a - x| := by
  classical
  by_cases hF : F = ∅
  · subst F
    exact ⟨1, by positivity, by simp⟩
  · have hF' : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
    refine ⟨F.inf' hF' (fun a => |f a - x|), ?_, ?_⟩
    · apply (Finset.lt_inf'_iff hF').2
      intro a ha
      exact abs_pos.mpr (sub_ne_zero.mpr (hx a ha))
    · intro a ha
      exact Finset.inf'_le _ ha
private lemma exists_pos_dist_right_vertical
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m : ℤ) (τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (x : ℝ) (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
      R ≤ ‖((x : ℂ) + t * I) - u‖ := by
  obtain ⟨F, hF⟩ := exists_finset_fiveTermPoles_re_lt γ hc m τ he (x + 1)
  have hregular : ∀ kj ∈ F,
      (faddeevModularUHPPole γ τ kj.1 kj.2).re ≠ x := by
    rintro ⟨k, j⟩ hkj
    apply hxP
    exact (mem_faddeevModularUHPPoles_iff γ m hτ).mpr
      ⟨k, j, rfl, ((hF (k, j)).mp hkj).1⟩
  obtain ⟨R, hR, hgap⟩ := exists_pos_le_abs_sub_of_finset F
    (fun kj => (faddeevModularUHPPole γ τ kj.1 kj.2).re) x hregular
  refine ⟨min R 1, lt_min hR zero_lt_one, ?_⟩
  intro t u hu
  by_cases hux : u.re < x + 1
  · obtain ⟨k, j, rfl, hN⟩ := (mem_faddeevModularUHPPoles_iff γ m hτ).mp hu
    have hkj : (k, j) ∈ F := (hF (k, j)).mpr ⟨hN, hux⟩
    have hnorm : |(faddeevModularUHPPole γ τ k j).re - x| ≤
        ‖((x : ℂ) + t * I) - faddeevModularUHPPole γ τ k j‖ := by
      have h := Complex.abs_re_le_norm
        (((x : ℂ) + t * I) - faddeevModularUHPPole γ τ k j)
      simpa [Complex.sub_re, abs_sub_comm] using h
    exact (min_le_left R 1).trans ((hgap (k, j) hkj).trans hnorm)
  · have hreal : 1 ≤ u.re - x := by linarith
    have hdist := norm_sub_ge_re_gap u ((x : ℂ) + t * I) (by simpa using hreal)
    have hnorm : 1 ≤ ‖((x : ℂ) + t * I) - u‖ := by
      simpa only [norm_sub_rev] using hdist
    exact (min_le_right R 1).trans hnorm
theorem exists_pos_dist_fiveTerm_of_regular
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m p : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (x : ℝ)
    (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x)
    (hxL : (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      (∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
        δ ≤ ‖((x : ℂ) + t * I) - u‖) ∧
      (∀ u ∈ faddeevModularUHPZeros γ (m + p) τ,
        δ ≤ ‖((x : ℂ) + t * I) + y - u‖) := by
  obtain ⟨R, hR, hRight⟩ :=
    exists_pos_dist_right_vertical γ hc m τ hτ he x hxP
  obtain ⟨L, hL, hLeft⟩ :=
    exists_pos_dist_left_vertical γ hc m p y τ hτ he.le x hxL
  refine ⟨min R L, lt_min hR hL, ?_⟩
  intro t
  constructor
  · intro u hu
    exact (min_le_left R L).trans (hRight t u hu)
  · intro u hu
    exact (min_le_right R L).trans (hLeft t u hu)
end SIC
end
end
