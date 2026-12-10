import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! Extension of a finite-order smooth real phase from a compact interval.
The top derivative is continued constantly across each endpoint. -/

namespace RivatSargos2001

open Set MeasureTheory
open scoped Interval

/-- Integrating the continuously extended top derivative restores all lower derivatives.
Outside the original interval this gives the endpoint Taylor polynomial. -/
theorem extend_phase_Icc (n : ℕ) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ n g ∧ EqOn g f (Icc a b) ∧
      ∀ x, iteratedDeriv n g x =
        iteratedDerivWithin n f (Icc a b) (projIcc a b hab.le x) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun x => f (projIcc a b hab.le x), contDiff_zero.mpr ?_, ?_, ?_⟩
    · exact (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn).comp continuous_projIcc
    · intro x hx
      exact congrArg f (congrArg Subtype.val (projIcc_of_mem hab.le hx))
    · simp
  | succ n ih =>
    simp only [Nat.cast_succ] at hf ⊢
    have hs := uniqueDiffOn_Icc hab
    have hfd := (contDiffOn_succ_iff_derivWithin hs).mp hf
    obtain ⟨v, hv, hvf, hvtop⟩ := ih hfd.2.2
    let G : ℝ → ℝ := fun x => f a + ∫ t in a..x, v t
    have hG (x : ℝ) : HasDerivAt G (v x) x := by
      exact (intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable a x)
        hv.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hv.continuous.continuousAt).const_add (f a)
    have hder : deriv G = v := funext (fun x => (hG x).deriv)
    refine ⟨G, contDiff_succ_iff_deriv.mpr ⟨fun x => (hG x).differentiableAt, ?_, hder ▸ hv⟩,
      ?_, ?_⟩
    · simp
    · intro x hx
      have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hf.continuousOn.mono hsub) (f' := v) (fun t ht => ?_) (hv.continuous.intervalIntegrable a x)
      · dsimp [G]
        rw [hI]
        abel
      · have ht' : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hx.2⟩
        rw [hvf (Ioo_subset_Icc_self ht')]
        exact (hfd.1 t (Ioo_subset_Icc_self ht')).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds ht'.1 ht'.2)
    · intro x
      rw [iteratedDeriv_succ', hder, iteratedDerivWithin_succ']
      exact hvtop x

/-- A phase and all its linear Fourier twists have unchanged fifth-derivative
bounds on every longer interval. The agreement on the original interval
includes both endpoints. -/
theorem extend_fifth_linear_twists {a b lo hi : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 5 f (Icc a b))
    (hbound : ∀ x ∈ Icc a b, |iteratedDerivWithin 5 f (Icc a b) x| ∈ Icc lo hi) :
    ∃ g : ℝ → ℝ, EqOn g f (Icc a b) ∧ ∀ θ : ℝ,
      ContDiff ℝ 5 (fun x => θ*x + g x) ∧
      ∀ x, |iteratedDeriv 5 (fun t => θ*t + g t) x| ∈ Icc lo hi := by
  obtain ⟨g,hg,he,htop⟩ := extend_phase_Icc 5 hab hf
  refine ⟨g,he,fun θ => ⟨(contDiff_const.mul contDiff_id).add hg,fun x => ?_⟩⟩
  have hlin : ContDiff ℝ 5 (fun t : ℝ => θ*t) := contDiff_const.mul contDiff_id
  change |iteratedDeriv 5 ((fun t : ℝ => θ*t) + g) x| ∈ Icc lo hi
  rw [iteratedDeriv_add hlin.contDiffAt hg.contDiffAt]
  have hzero : iteratedDeriv 5 (fun t : ℝ => θ*t) x = 0 := by
    rw [iteratedDeriv_const_mul_field (f := fun t : ℝ => t)]
    change θ * iteratedDeriv 5 (id : ℝ → ℝ) x = 0
    simp [iteratedDeriv_id]
  rw [hzero, zero_add, htop]
  exact hbound _ (projIcc a b hab.le x).property

end RivatSargos2001
