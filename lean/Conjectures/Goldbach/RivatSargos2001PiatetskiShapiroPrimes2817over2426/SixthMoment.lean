import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Difference
import Mathlib

/-! Orthogonality reduction of the quadratic-quartic sixth moment of
Robert and Sargos, for an arbitrary fixed finite summation set. -/

namespace RivatSargos2001

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem moment_phase_add (u v : ℝ) :
    typeIPhase (u+v) = typeIPhase u * typeIPhase v := by
  unfold typeIPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem moment_phase_sub (u v : ℝ) :
    typeIPhase u * conj (typeIPhase v) = typeIPhase (u-v) := by
  unfold typeIPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- The additive characters of integral frequency are orthogonal on [0,1]. -/
theorem moment_integer_orthogonality (m : ℤ) :
    (∫ x : ℝ in 0..1, typeIPhase ((m : ℝ)*x)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm,typeIPhase]
  · let v : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hv : v ≠ 0 := by
      dsimp [v]
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (x : ℝ) : typeIPhase ((m : ℝ)*x) = Complex.exp (v*(x:ℂ)) := by
      unfold typeIPhase
      dsimp [v]
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hv]
    simp [v, Complex.exp_int_mul_two_pi_mul_I,hm]

/-- Parseval with repeated integer frequencies and arbitrary complex weights.
The inner sum keeps the pairs whose frequencies agree. -/
theorem moment_resonances {ι : Type*} (T : Finset ι) (k : ι → ℤ) (z : ι → ℂ) :
    ((∫ x : ℝ in 0..1, ‖∑ i ∈ T, z i * typeIPhase ((k i : ℝ)*x)‖^2 : ℝ) : ℂ) =
      ∑ i ∈ T, ∑ j ∈ T.filter (fun j => k i = k j), z i * conj (z j) := by
  classical
  let term := fun (i j : ι) (x : ℝ) =>
    (z i * conj (z j)) * typeIPhase (((k i - k j : ℤ) : ℝ)*x)
  have hct (i j : ι) : Continuous (term i j) := by unfold term typeIPhase; fun_prop
  have hpoint (x : ℝ) : ((‖∑ i ∈ T, z i * typeIPhase ((k i : ℝ)*x)‖^2 : ℝ) : ℂ) =
      ∑ i ∈ T, ∑ j ∈ T, term i j x := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold term
    rw [map_mul]
    push_cast
    rw [sub_mul, ← moment_phase_sub]
    ring
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum T (fun j _ => hct i j)).intervalIntegrable 0 1)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hct i j).intervalIntegrable 0 1),
    Finset.sum_filter]
  refine sum_congr rfl (fun j _ => ?_)
  unfold term
  rw [intervalIntegral.integral_const_mul, moment_integer_orthogonality]
  by_cases h : k i = k j <;> simp [h, sub_eq_zero]

/-- Ordered triples encode the two cubes in the sixth power. -/
def momentTriples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ) := S ×ˢ (S ×ˢ S)

def triplePower (d : ℕ) (p : ℕ × ℕ × ℕ) : ℕ := p.1^d + p.2.1^d + p.2.2^d

def tripleWeight (a : ℕ → ℂ) (p : ℕ × ℕ × ℕ) : ℂ := a p.1 * a p.2.1 * a p.2.2

private theorem cube_triples (S : Finset ℕ) (b : ℕ → ℂ) :
    (∑ n ∈ S, b n)^3 = ∑ p ∈ momentTriples S, tripleWeight b p := by
  simp only [momentTriples, Finset.sum_product, tripleWeight, mul_assoc,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Holding the quartic frequency fixed, the quadratic integral of the sixth
power is exactly a sum over pairs of triples with equal sums of squares. -/
theorem quadratic_quartic_sixth (S : Finset ℕ) (a : ℕ → ℂ) (γ : ℝ) :
    let T := momentTriples S
    let w := fun p => tripleWeight a p * typeIPhase ((triplePower 4 p : ℝ)*γ)
    ((∫ α : ℝ in 0..1,
      ‖∑ n ∈ S, a n * typeIPhase ((n:ℝ)^2*α+(n:ℝ)^4*γ)‖^6 : ℝ) : ℂ) =
      ∑ p ∈ T, ∑ q ∈ T.filter (fun q => triplePower 2 p = triplePower 2 q),
        w p * conj (w q) := by
  classical
  dsimp only
  let T := momentTriples S
  let w := fun p => tripleWeight a p * typeIPhase ((triplePower 4 p : ℝ)*γ)
  have hc (α : ℝ) :
      (∑ n ∈ S, a n * typeIPhase ((n:ℝ)^2*α+(n:ℝ)^4*γ))^3 =
        ∑ p ∈ T, w p * typeIPhase ((triplePower 2 p : ℝ)*α) := by
    rw [cube_triples]
    apply sum_congr rfl
    intro p _
    dsimp [w,tripleWeight]
    have hphase : typeIPhase ((p.1:ℝ)^2*α+(p.1:ℝ)^4*γ) *
        typeIPhase ((p.2.1:ℝ)^2*α+(p.2.1:ℝ)^4*γ) *
        typeIPhase ((p.2.2:ℝ)^2*α+(p.2.2:ℝ)^4*γ) =
        typeIPhase ((triplePower 4 p : ℝ)*γ) * typeIPhase ((triplePower 2 p : ℝ)*α) := by
      simp only [← moment_phase_add,triplePower]
      congr 1
      push_cast
      ring
    linear_combination (norm := ring_nf) a p.1 * a p.2.1 * a p.2.2 * hphase
  have hnorm (α : ℝ) :
      ‖∑ n ∈ S, a n * typeIPhase ((n:ℝ)^2*α+(n:ℝ)^4*γ)‖^6 =
      ‖∑ p ∈ T, w p * typeIPhase ((triplePower 2 p : ℝ)*α)‖^2 := by
    rw [← hc, norm_pow]
    ring
  simp_rw [hnorm]
  simpa only [Int.cast_natCast, Int.ofNat_inj] using
    moment_resonances T (fun p => (triplePower 2 p : ℤ)) w

/-- Integrating the remaining quartic frequency over [0,L]. -/
def quarticKernel (L : ℝ) (k : ℤ) : ℂ := ∫ x : ℝ in 0..L, typeIPhase ((k:ℝ)*x)

theorem quarticKernel_eq (L : ℝ) (k : ℤ) :
    quarticKernel L k = if k = 0 then (L:ℂ) else
      (typeIPhase ((k:ℝ)*L)-1)/((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  by_cases hk : k = 0
  · simp [quarticKernel,typeIPhase,hk]
  · let v : ℂ := (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
    have hv : v ≠ 0 := mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (x : ℝ) : typeIPhase ((k:ℝ)*x) = Complex.exp (v*(x:ℂ)) := by
      unfold typeIPhase
      dsimp [v]
      congr 1
      push_cast
      ring
    simp only [quarticKernel, hk, ite_false, he]
    rw [integral_exp_mul_complex hv]
    simp [v]

/-- The complete quadratic-quartic mean has an exact formula: each pair of
quadratically resonant triples is weighted by the integral of its quartic gap. -/
theorem quadratic_quartic_mean (S : Finset ℕ) (a : ℕ → ℂ) (L : ℝ) :
    let T := momentTriples S
    ((∫ γ : ℝ in 0..L, ∫ α : ℝ in 0..1,
      ‖∑ n ∈ S, a n * typeIPhase ((n:ℝ)^2*α+(n:ℝ)^4*γ)‖^6 : ℝ) : ℂ) =
      ∑ p ∈ T, ∑ q ∈ T.filter (fun q => triplePower 2 p = triplePower 2 q),
        tripleWeight a p * conj (tripleWeight a q) *
          quarticKernel L ((triplePower 4 p : ℤ) - triplePower 4 q) := by
  classical
  dsimp only
  let T := momentTriples S
  let R := fun p => T.filter (fun q => triplePower 2 p = triplePower 2 q)
  let c := fun p q => tripleWeight a p * conj (tripleWeight a q)
  let k := fun p q => (triplePower 4 p : ℤ) - triplePower 4 q
  let term := fun p q (γ : ℝ) => c p q * typeIPhase ((k p q : ℝ)*γ)
  have hct (p q : ℕ × ℕ × ℕ) : Continuous (term p q) := by unfold term typeIPhase; fun_prop
  have hpoint (γ : ℝ) :
      ((∫ α : ℝ in 0..1, ‖∑ n ∈ S, a n * typeIPhase ((n:ℝ)^2*α+(n:ℝ)^4*γ)‖^6 : ℝ) : ℂ) =
        ∑ p ∈ T, ∑ q ∈ R p, term p q γ := by
    rw [quadratic_quartic_sixth]
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))
    dsimp only [term,c,k]
    rw [map_mul]
    push_cast
    rw [sub_mul, ← moment_phase_sub]
    ring
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun p _ =>
    (continuous_finsetSum (R p) (fun q _ => hct p q)).intervalIntegrable 0 L)]
  refine sum_congr rfl (fun p _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun q _ => (hct p q).intervalIntegrable 0 L)]
  refine sum_congr rfl (fun q _ => ?_)
  exact intervalIntegral.integral_const_mul _ _

/-- The diagonal has weight L. Away from it the kernel also decays as 1/(π|k|). -/
def quarticKernelBound (L : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then L else min L (1/(Real.pi*|(k:ℝ)|))

theorem quarticKernel_norm_le {L : ℝ} (hL : 0 ≤ L) (k : ℤ) :
    ‖quarticKernel L k‖ ≤ quarticKernelBound L k := by
  have hunit (x : ℝ) : ‖typeIPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hlen : ‖quarticKernel L k‖ ≤ L := by
    simpa [quarticKernel,abs_of_nonneg hL] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x _ => (hunit ((k:ℝ)*x)).le : ∀ x ∈ Set.uIoc 0 L, ‖typeIPhase ((k:ℝ)*x)‖ ≤ 1)
  by_cases hk : k = 0
  · simpa [quarticKernelBound,hk] using hlen
  · simp only [quarticKernelBound,hk,ite_false,le_min_iff]
    refine ⟨hlen,?_⟩
    have hnum := norm_sub_le (typeIPhase ((k:ℝ)*L)) (1:ℂ)
    rw [hunit,norm_one] at hnum
    have hkpos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    simp only [quarticKernel_eq,hk,ite_false,norm_div]
    have hden : ‖(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)‖ = |(k:ℝ)| * (2*Real.pi) := by
      simp [Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hden, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hnum (mul_nonneg Real.pi_pos.le hkpos.le)]

/-- The absolute sixth mean of any fixed truncated sum is bounded by the
quadratically resonant sextuples with inverse quartic-gap weights. -/
theorem quadratic_quartic_mean_le (S : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    let T := momentTriples S
    |∫ γ : ℝ in 0..L, ∫ α : ℝ in 0..1,
      ‖∑ n ∈ S, a n * typeIPhase ((n:ℝ)^2*α+(n:ℝ)^4*γ)‖^6| ≤
      ∑ p ∈ T, ∑ q ∈ T.filter (fun q => triplePower 2 p = triplePower 2 q),
        quarticKernelBound L ((triplePower 4 p : ℤ) - triplePower 4 q) := by
  classical
  dsimp only
  have hw (p : ℕ × ℕ × ℕ) (hp : p ∈ momentTriples S) : ‖tripleWeight a p‖ ≤ 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := (by simpa [momentTriples] using hp : p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S)
    simpa [tripleWeight,norm_mul] using
      mul_le_mul (mul_le_mul (ha _ h₁) (ha _ h₂) (norm_nonneg _) zero_le_one)
        (ha _ h₃) (norm_nonneg _) (by positivity : (0:ℝ) ≤ 1*1)
  rw [← Real.norm_eq_abs, ← Complex.norm_real,quadratic_quartic_mean]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hq
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have hprod := mul_le_mul (hw p hp) (hw q (mem_filter.mp hq).1) (norm_nonneg _) zero_le_one
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hprod))
  exact quarticKernel_norm_le hL _

end
end RivatSargos2001
