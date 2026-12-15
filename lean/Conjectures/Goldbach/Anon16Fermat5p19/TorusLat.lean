import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

namespace Fermat519.Poisson
noncomputable section
open Real Complex Filter Set MeasureTheory Topology
variable {d : Type*} [Fintype d]
def ic (n : d → ℤ) : d → ℝ := fun i => (n i : ℝ)

def intMap (d : Type*) : (d → ℤ) →+ (d → ℝ) where
  toFun := ic
  map_zero' := by ext i; simp [ic]
  map_add' a b := by ext i; simp [ic]

omit [Fintype d] in
theorem inj : Function.Injective (intMap d) := by
  intro a b h
  ext i
  exact_mod_cast (show (a i:ℝ) = (b i:ℝ) from congrFun h i)

def latEquiv (d : Type*) [Fintype d] : (d → ℤ) ≃ (intMap d).range :=
  Equiv.ofInjective (intMap d) inj

def box (d : Type*) := {x : d → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) (0+1)}

theorem box_fd : IsAddFundamentalDomain (intMap d).range (box d) volume := by
  refine IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)).nullMeasurableSet ?_
  intro y
  refine (latEquiv d).bijective.existsUnique_iff.2 ?_
  have h (i : d) : ∃! n : ℤ, ((n:ℝ) + y i) ∈ Ioc (0:ℝ) (0+1) := by
    simpa only [zsmul_one, add_comm (y i)] using
      existsUnique_add_zsmul_mem_Ioc (zero_lt_one : 0 < (1:ℝ)) (y i) 0
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec.1,
    fun n hn => funext fun i => (h i).choose_spec.2 (n i) (hn i)⟩

theorem integral_box {f : (d → ℝ) → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∑' n : d → ℤ, ∫ x in box d, f (ic n + x) := by
  let : Countable (intMap d).range := Countable.of_equiv _ (latEquiv d)
  rw [box_fd.integral_eq_tsum'' f hf]
  exact ((latEquiv d).tsum_eq
    (fun n : (intMap d).range => ∫ x in box d, f (n +ᵥ x))).symm

theorem integral_fold {f : (d → ℝ) → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ x in box d, ∑' n : d → ℤ, f (ic n + x) := by
  let : Countable (intMap d).range := Countable.of_equiv _ (latEquiv d)
  rw [integral_box hf,integral_tsum]
  · intro n
    exact (hf.1.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume (ic n)).quasiMeasurePreserving).restrict
  · have h := (box_fd (d:=d)).lintegral_eq_tsum'' (‖f ·‖ₑ)
    rw [← (latEquiv d).tsum_eq] at h
    exact h ▸ hf.2.ne

end
end Fermat519.Poisson
