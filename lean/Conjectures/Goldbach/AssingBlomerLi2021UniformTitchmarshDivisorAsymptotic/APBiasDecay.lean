import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitCentered

/-! Absolute discrepancy of a smooth sum on one residue class. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


private theorem half_sum {C R : ℝ} (hc : 0 ≤ C) (hr : 0 < R) {g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (hb : ∀ n : ℕ, (1+((n:ℝ)+1)*R)^2 * g n ≤ C) :
    (∑' n, g n) ≤ C/R := by
  let F (n : ℕ) := C/R/(1+n*R)
  refine Real.tsum_le_of_sum_range_le hg (fun n => ?_)
  calc
    _ ≤ ∑ k ∈ range n, (F k - F (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      refine le_trans (le_div_iff₀' (by positivity) |>.mpr (hb k)) ?_
      simp only [F,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith only [mul_nonneg hc (sq_nonneg R)]
    _ = F 0 - F n := sum_range_sub' F n
    _ ≤ C/R := by
      apply le_trans (sub_le_self _ (by unfold F;positivity))
      simp [F]

private theorem full_sum {C R : ℝ} (hc : 0 ≤ C) (hr : 0 < R) {g : ℤ → ℂ}
    (hg : Summable g) (hz : g 0 = 0)
    (hb : ∀ n : ℤ, (1+|(n:ℝ)| * R)^2 * ‖g n‖ ≤ C) :
    R * ‖∑' n, g n‖ ≤ 2*C := by
  have ha : Summable (fun h : ℤ => ‖g h‖) := hg.norm
  obtain ⟨hp,hm⟩ := summable_int_iff_summable_nat_and_neg.mp ha
  have hn : Summable (fun n : ℕ => ‖g (-(↑n+1))‖) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hm
  have hpos : (∑' n : ℕ, ‖g (↑(n+1:ℕ))‖) ≤ C/R := by
    refine half_sum hc hr (fun _ => norm_nonneg _) (fun n => ?_)
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one,abs_of_nonneg (by positivity :
      0 ≤ (n:ℝ)+1)] using hb (↑(n+1:ℕ))
  have hneg : (∑' n : ℕ, ‖g (-(↑n+1))‖) ≤ C/R := by
    refine half_sum hc hr (fun _ => norm_nonneg _) (fun n => ?_)
    simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)] using hb (-(↑n+1))
  have hsum := tsum_of_nat_of_neg_add_one (f:=fun h : ℤ => ‖g h‖) hp hn
  rw [hp.tsum_eq_zero_add,Nat.cast_zero,hz,norm_zero,zero_add] at hsum
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ha) hr.le).trans ?_
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left (add_le_add hpos hneg) hr.le).trans ?_
  rw [mul_add,mul_div_cancel₀ C hr.ne']
  exact le_of_eq (two_mul C).symm

private theorem hat_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, (1+|u|)^2 * ‖𝓕 (majorant : ℝ → ℂ) u‖ ≤ C := by
  have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(2,0))
    (k:=2) (n:=0) le_rfl le_rfl (𝓕 majorant)
  refine ⟨_,le_trans ?_ (hb 0),fun u => ?_⟩
  · positivity
  · simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_zero] using! hb u

theorem residue_discrepancy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M t : ℕ}, 0 < M → 0 < t → ∀ z : ℤ,
    ‖(∑ l ∈ Icc 1 ⌊4*(M:ℝ)⌋₊, big ((l:ℝ)/M) *
      (if (l:ZMod t) = z then 1 else 0)) -
      (((M:ℝ)/t:ℝ):ℂ)*majorHat 0‖ ≤ C := by
  obtain ⟨C,hc,hb⟩ := hat_bound
  refine ⟨2*C,by positivity,?_⟩
  intro M t hm ht z
  let : NeZero t := ⟨ht.ne'⟩
  have hr : 0 < (M:ℝ)/t := by positivity
  erw [poisson_one (c:=t) majorant big_support (Nat.cast_pos.mpr hm) z]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have he : ∀ s, ‖expo s‖ = 1 := BB.Second.unit_phase
  apply full_sum hc hr
  · refine Summable.of_norm_bounded
      (summable_scaled majorant (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hm)).norm ?_
    intro h
    split
    · simp
    · rw [norm_mul,he,mul_one]
  · exact ite_eq_left rfl
  · intro n
    split
    · simpa using hc
    · rw [norm_mul,he,mul_one]
      have h := hb ((n:ℝ)*M/t)
      rw [mul_div_assoc,abs_mul,abs_of_pos hr] at h
      simpa only [mul_div_assoc] using h

end Bias

end TDAP.Complete
end
