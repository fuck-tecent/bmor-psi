import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Count

open Finset Filter Topology MeasureTheory Real GoldbachR581
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {q N m : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
  {w : ℝ → ℝ} {H T : ℝ}

lemma Hyp.line (hr : Hyp) (hc : χ.IsPrimitive) {z : ℂ} (hz : IsZ χ z) :
    crit z.im = z := by
  apply Complex.ext
  · exact (crit_re _).trans (hr q χ z hc hz.1 hz.2.1 hz.2.2).symm
  · exact crit_im _

def atZ (χ : DirichletCharacter ℂ q) (f : ℂ → ℂ) (z : ℂ) :=
  if IsZ χ z then (analyticOrderNatAt χ.LFunction z:ℂ)*f z else 0

lemma atZ_nz {f : ℂ → ℂ} {z : ℂ} (hz : atZ χ f z ≠ 0) : IsZ χ z ∧ f z ≠ 0 := by
  rw [atZ] at hz
  split_ifs at hz with h
  · exact ⟨h,right_ne_zero_of_mul hz⟩
  · contradiction

lemma norm_atZ (f : ℂ → ℂ) {z : ℂ} (h : IsZ χ z) :
    ‖atZ χ f z‖ = (analyticOrderNatAt χ.LFunction z:ℝ)*‖f z‖ := by
  rw [atZ,ite_eq_left h,norm_mul,Complex.norm_natCast]

lemma atZ_sub (χ : DirichletCharacter ℂ q) (f g : ℂ → ℂ) (z : ℂ) :
    atZ χ (fun z => f z - g z) z = atZ χ f z - atZ χ g z := by
  simp only [atZ,mul_sub];split <;> simp

lemma atZ_order (χ : DirichletCharacter ℂ q) (f : ℂ → ℂ) (z : ℂ) :
    dirichletCriticalZeroTerm χ f z = atZ χ f z := by
  by_cases h : z.re ∈ Set.Ioo (0:ℝ) 1
  · have ha : AnalyticAt ℂ χ.LFunction z :=
      analyticAt_dirichletL_of_regular_parameter (.inl (by
        intro he;have hh := h.2;norm_num [he] at hh))
    have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
      have hm := meromorphicOrderAt_dirichletL_ne_top χ z
      rw [ha.meromorphicOrderAt_eq] at hm
      intro ht
      simp [ht] at hm
    have ho : dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z:ℤ) := by
      apply WithTop.coe_injective
      rw [dirichletOrder_spec,ha.meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt hn]
      simp
    rw [dirichletCriticalZeroTerm,ite_eq_left h,ho,Int.cast_natCast,atZ]
    by_cases hz : χ.LFunction z = 0
    · rw [ite_eq_left (show IsZ χ z from ⟨h.1,h.2,hz⟩)]
    · simp [IsZ,hz,analyticOrderNatAt,(ha.analyticOrderAt_eq_zero).mpr hz]
  · have hn : ¬IsZ χ z := fun hz => h ⟨hz.1,hz.2.1⟩
    rw [dirichletCriticalZeroTerm,ite_eq_right h,atZ,ite_eq_right hn]

lemma atZ_lap (χ : DirichletCharacter ℂ q) (m : ℕ) (w : ℝ → ℝ) (L : ℝ) :
    (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (tri m w L)) z) / (rt L:ℂ)
      = ∑' z, atZ χ (nl m w L) z := by
  rw [← tsum_div_const]
  refine tsum_congr (fun z => ?_)
  simp only [atZ_order,atZ,nl]
  split_ifs <;> simp only [zero_div,mul_div_assoc]

def short (N m : ℕ) (w : ℝ → ℝ) (T : ℝ) (χ : DirichletCharacter ℂ q) :=
  ∑' t : ℝ, let z := crit t
    if |t| ≤ T ∧ χ.LFunction z = 0 then
      (analyticOrderNatAt χ.LFunction z:ℂ)*oscill N t*mel m w t else 0

def truncZ (N m : ℕ) (w : ℝ → ℝ) (T : ℝ) (z : ℂ) := approx N m w T z.im

lemma short_eq (hr : Hyp) (hc : χ.IsPrimitive) :
    short N m w T χ = ∑' z, atZ χ (truncZ N m w T) z := by
  have hi : Function.Injective crit := by
    intro u v h
    simpa only [crit_im] using congrArg Complex.im h
  have hs : Function.support (atZ χ (truncZ N m w T)) ⊆ Set.range crit :=
    fun z hz => ⟨z.im,hr.line hc (atZ_nz hz).1⟩
  rw [← hi.tsum_eq hs,short]
  refine tsum_congr (fun t => ?_)
  simp only [truncZ,atZ,IsZ,crit_im,crit_re,approx]
  by_cases h : χ.LFunction (crit t) = 0 <;> by_cases h' : |t| ≤ T <;>
    norm_num [h,h',mul_assoc]

end SmoothCOne
