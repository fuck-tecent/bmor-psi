import Conjectures.PlanarJacobian.LaurentWindowSubstitution
import Conjectures.PlanarJacobian.DegreeWindowReduction.Successor

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k]

def limit (F : L k) (d : ℤ) : Prop :=
  ∀ p ∈ F.coeff.support, -2 * p.1 + 7 * (p.2 : ℤ) ≤ d

private theorem expand_jac (F G : L k) :
    jac F G = ∑ p ∈ F.coeff.support, ∑ q ∈ G.coeff.support,
      jac (single p (F.coeff p)) (single q (G.coeff q)) := by
  simp only [jac, dx_single, dy_single, Finset.sum_sub_distrib]
  simp only [dx, dy, Finsupp.sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem forced_endpoints {F G : L k} (hp : limit F 2) (hq : limit G 3)
    (h : (jac F G).coeff (0,0) ≠ 0) :
    F.coeff (-1,0) ≠ 0 ∧ G.coeff (2,1) ≠ 0 := by
  rw [expand_jac] at h
  simp only [coeff_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨⟨i, j⟩, hi, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨u, v⟩, hu, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [jac_two_terms, coeff_single, Finsupp.single_apply] at hn
  split at hn
  · rename_i he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have hy : j+v=1 := by
      by_contra habs
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ v = 0 := by omega
      simp at hn
    obtain ⟨rfl, rfl, rfl, rfl⟩ := successor_endpoints
      (i := i) (u := u) (j := j) (v := v) (hp _ hi) (hq _ hu) (by omega) hy
    exact ⟨Finsupp.mem_support_iff.mp hi, Finsupp.mem_support_iff.mp hu⟩
  · exact (hn rfl).elim

theorem jac_shear (F G : L k) (a : k) : jac F (G + a • F) = jac F G := by
  have hx : dx (a • F) = a • dx F := by
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp [dx]
    | add U V hu hv => rw [smul_add, dx_add, dx_add, hu, hv, smul_add]
    | single p b => simp [dx_single, smul_single, mul_left_comm]
  have hy : dy (a • F) = a • dy F := by
    clear hx
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp [dy]
    | add U V hu hv => rw [smul_add, dy_add, dy_add, hu, hv, smul_add]
    | single p b => simp [dy_single, smul_single, mul_left_comm]
  simp only [jac, dx_add, dy_add, hx, hy, mul_add, mul_smul_comm]
  rw [mul_comm (dy F) (dx F)]
  abel

theorem shear_at_pole {F G : L k} (hp : limit F 2) (hq : limit G 3)
    (h : (jac F G).coeff (0,0) ≠ 0) :
    ∃ a : k, jac F (G + a • F) = jac F G ∧
      (G + a • F).coeff (2,1) ≠ 0 ∧
      ∀ e ∈ (G + a • F).coeff.support, 2 * (e.2 : ℤ) ≤ e.1 ∧
        -2 * e.1 + 7 * (e.2 : ℤ) ≤ 3 := by
  obtain ⟨hF, hG⟩ := forced_endpoints hp hq h
  let a := -G.coeff (-1,0) / F.coeff (-1,0)
  have at_pole : (G + a • F).coeff (-1,0) = 0 := by
    rw [coeff_add, Finsupp.add_apply, coeff_smul_apply, smul_eq_mul, div_mul_cancel₀ _ hF, add_neg_cancel]
  have hz : F.coeff (2,1) = 0 := by
    by_contra hne
    have := hp _ (Finsupp.mem_support_iff.mpr hne)
    norm_num at this
  refine ⟨a, jac_shear F G a, ?_, ?_⟩
  · simpa only [coeff_add, Finsupp.add_apply, coeff_smul_apply, smul_eq_mul, hz,
      mul_zero, add_zero] using hG
  · rintro ⟨i,j⟩ he
    have hg : -2*i + 7*(j:ℤ) ≤ 3 := by
      by_cases h₁ : (i,j) ∈ G.coeff.support
      · exact hq _ h₁
      have h₂ : (i,j) ∈ F.coeff.support := by
        by_contra h₂
        apply Finsupp.mem_support_iff.mp he
        simp [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]
      exact (hp _ h₂).trans (by decide)
    refine ⟨successor_second_bound hg ?_, hg⟩
    rintro rfl rfl
    exact Finsupp.mem_support_iff.mp he at_pole

end DegreeWindow
