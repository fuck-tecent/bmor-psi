import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSCost
open Finset Filter Real ChenG3SwitchedUpper ConvBV
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {x R L M K : ℕ} {η σ γ C : ℝ} {D : Finset ℕ}

def slot (x : ℕ) := (x:ℝ)/(log x)^12

def Rectangular (x R : ℕ) (η C : ℝ) := 1 ≤ R ∧ R < x ∧
  ∀ (D : Finset ℕ) (K L M : ℕ), Block x η D K L M →
    (∑ d ∈ D, ∑ q ∈ prim L M, pay x R (d*q)) ≤
      C * (∑ _d ∈ D, ((prim L M).card:ℝ)) + slot x

lemma rectangle (hη : 0 < η) (hC : 4 < C) :
    ∀ᶠ x : ℕ in atTop, ∃ R : ℕ, Rectangular x R η C := by
  obtain ⟨γ,hg,hg',hc⟩ := main_coeff hC
  obtain ⟨σ,hs,hu⟩ := exists_between (show 2*γ < 1/2 by linarith)
  obtain ⟨B,hB,hbv⟩ := rectangular_conv_bv η σ 2 1 hη hu (by norm_num)
    (by norm_num) 2 16 (by norm_num)
  filter_upwards [hc,hbv,radius_ok hg hs hu,residual_size hη hB,cheap,eventually_ge_atTop 2]
    with x hC' h hr hb hlog hx
  let R := radius γ (2*x)
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := hr
  refine ⟨R,hr₁,hr₂,?_⟩
  intro D K L M hD
  have hx' : 1 ≤ x := by omega
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ)<x)
  have hm := hD.lower.trans (Nat.cast_le.mpr hD.order)
  have hv : (x:ℝ)^(1-η) ≤ 2 * (x:ℝ)^(1-η) :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  have hvb := h L M M K (flag D) le_rfl (Or.inr hD.lower) hm (hD.top.trans hv)
    hD.large (hD.height.trans hv) hD.area (fun d _ => by simp [flag]; split <;> norm_num)
  have hsum : (∑ n ∈ Icc 1 (R^2), (n.divisors.card:ℝ)^2 * delta D K L M n) ≤
      B*x*(log x)^(-(16:ℝ)) := by
    apply le_trans _ hvb
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hr₃)
      (fun n _ _ => mul_nonneg (sq_nonneg _) (convAPError_nonneg _ _ _ _))
  have he := bill_bound x hD.prime_rows hD.rows (by positivity) (hr₃.trans hr₄) hx'
  have hm' : bill x R (prim L M ×ˢ D) ≤
      B*x*(log x)^(-(16:ℝ)) + 2*(1+log x)^9 * (4*x/(x:ℝ)^η) := by
    apply he.trans
    exact add_le_add hsum (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith only [hD.area]) (by positivity)) (by positivity))
  have hfee : price x * bill x R (prim L M ×ˢ D) ≤ slot x := by
    have hnn : 0 ≤ bill x R (prim L M ×ˢ D) := sum_nonneg (fun _ _ => by positivity)
    exact (mul_le_mul hlog hm' hnn (sq_nonneg _)).trans hb
  have hraw := square_upper hx' hr₁ hC' (prim L M ×ˢ D)
  rw [sum_product,sum_comm,card_product,Nat.cast_mul] at hraw
  rw [sum_const,nsmul_eq_mul,mul_comm (D.card:ℝ)]
  apply le_trans _ (hraw.trans (add_le_add le_rfl hfee))
  apply le_of_eq
  refine sum_congr rfl fun d _ => ?_
  exact sum_congr rfl (fun q _ => by rw [mul_comm d q])

end Upper
end PrimeSimplex
end
