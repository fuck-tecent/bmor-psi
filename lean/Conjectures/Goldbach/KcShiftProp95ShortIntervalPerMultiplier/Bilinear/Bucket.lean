import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.WeightLift
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Interface
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical KcShiftTII KcSec10 KcShift95.Reduction
noncomputable section

lemma cover_mass (Q : Finset ℕ) (zs : Finset ℝ) (width B : ℝ) (f : ℕ → ℝ)
    (hf : ∀ q, 0 ≤ f q)
    (hB : ∀ z ∈ zs, ∑ q ∈ Q.filter (fun q : ℕ => z ≤ (q:ℝ) ∧ (q:ℝ) ≤ z+width), f q ≤ B) :
    ∑ q ∈ Q.filter (fun q : ℕ => ∃ z ∈ zs, z ≤ (q:ℝ) ∧ (q:ℝ) ≤ z+width), f q ≤ (zs.card:ℝ)*B := by
  let covered (q : ℕ) (z : ℝ) := z ≤ (q:ℝ) ∧ (q:ℝ) ≤ z+width
  let Q' := Q.filter (fun q : ℕ => ∃ z ∈ zs, covered q z)
  have hh (q : ℕ) (hq : q ∈ Q') : f q ≤ ∑ z ∈ zs, if covered q z then f q else 0 := by
    obtain ⟨_,z,hz,hc⟩ := mem_filter.mp hq
    have h := single_le_sum (f := fun zz => if covered q zz then f q else 0)
      (fun zz _ => by split_ifs <;> first | exact hf q | exact le_rfl) hz
    simpa only [if_pos hc] using h
  calc ∑ q ∈ Q', f q ≤ ∑ q ∈ Q', ∑ z ∈ zs, if covered q z then f q else 0 := sum_le_sum hh
    _ ≤ ∑ q ∈ Q, ∑ z ∈ zs, if covered q z then f q else 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ =>
        sum_nonneg fun z _ => by split_ifs <;> first | exact hf q | exact le_rfl)
    _ = ∑ z ∈ zs, ∑ q ∈ Q.filter (fun q : ℕ => covered q z), f q := by
      rw [sum_comm]
      exact sum_congr rfl (fun z _ => (sum_filter _ _).symm)
    _ ≤ ∑ _z ∈ zs, B := sum_le_sum hB
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma syc_zero_outside (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (hY : 1 ≤ Y)
    (U : Finset ℕ) (zs : Finset ℝ) (width : ℝ)
    (hcov : ∀ a ∈ U, ∃ z ∈ zs, z ≤ ((T a).1-(N:ℝ))/a ∧ ((T a).2-(N:ℝ))/a ≤ z+width)
    (q : ℕ) (hq : ∀ z ∈ zs, ¬ (z ≤ (q:ℝ) ∧ (q:ℝ) ≤ z+width)) :
    SYc x N k lam η (cellWeight (fun a => if a ∈ U then h a else 0) T) I₁ I₂ α β Y q = 0 := by
  unfold SYc
  refine sum_eq_zero fun a ha => sum_eq_zero fun m _ => sum_eq_zero fun n hn => ?_
  by_cases haU : a ∈ U
  · have haY : Y ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have ha0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hqeq : (q:ℝ) = (((m*n:ℕ):ℝ)-(N:ℝ))/(a:ℝ) := by
      rw [eq_div_iff ha0.ne']
      have heq : (((m*n:ℕ):ℝ)-(N:ℝ)) = (a:ℝ)*(q:ℝ) := by
        exact_mod_cast (mem_filter.mp hn).2
      linarith
    by_cases hT : (T a).1 ≤ ((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ) ≤ (T a).2
    · obtain ⟨z,hz,hz1,hz2⟩ := hcov a haU
      exfalso
      apply hq z hz
      rw [hqeq]
      exact ⟨hz1.trans (div_le_div_of_nonneg_right (by linarith [hT.1]) ha0.le),
        (div_le_div_of_nonneg_right (by linarith [hT.2]) ha0.le).trans hz2⟩
    · unfold cellWeight KcSec10.W.cellInd
      rw [if_neg hT]
      simp
  · simp [cellWeight,haU]

theorem bucket_cauchy (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ)
    (Y : ℕ) (hY : 1 ≤ Y) (l : ℝ) (hl : 0 < l)
    (hsqrt : Real.sqrt ((⌊5*x⌋₊ : ℕ):ℝ) ≤ 3*l/(Y:ℝ))
    (U : Finset ℕ) (zs : Finset ℝ) (r : ℝ) (hr : (zs.card:ℝ) ≤ r)
    (hcov : ∀ a ∈ U, ∃ z ∈ zs, z ≤ ((T a).1-(N:ℝ))/a ∧ ((T a).2-(N:ℝ))/a ≤ z+3*l/Y)
    (sc K : ℝ) (hc : SigmaStarBd ⌊5*x⌋₊ c sc) (hK : 0 ≤ K)
    (hSq : QYc x N k lam η (cellWeight (fun a => if a ∈ U then h a else 0) T) I₁ I₂ α β Y ≤ K*(Y:ℝ)) :
    ‖∑ q ∈ Icc 1 ⌊5*x⌋₊, c q * SYc x N k lam η
      (cellWeight (fun a => if a ∈ U then h a else 0) T) I₁ I₂ α β Y q‖ ≤ sc*Real.sqrt (3*r*l*K) := by
  let Q₀ := Icc 1 ⌊5*x⌋₊
  let w := 3*l/(Y:ℝ)
  let Q := Q₀.filter (fun q : ℕ => ∃ z ∈ zs, z ≤ (q:ℝ) ∧ (q:ℝ) ≤ z+w)
  let S := SYc x N k lam η (cellWeight (fun a => if a ∈ U then h a else 0) T) I₁ I₂ α β Y
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hrestrict : (∑ q ∈ Q₀,c q*S q) = ∑ q ∈ Q,c q*S q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hnq
    rw [show S q = 0 from syc_zero_outside x N k lam η I₁ I₂ α β h T Y hY U zs w hcov q
      (fun z hz hzq => hnq (mem_filter.mpr ⟨hq,z,hz,hzq⟩)),mul_zero]
  have hc2 : ∑ q ∈ Q, ‖c q‖^2 ≤ r*(sc^2*w) := by
    refine (cover_mass Q₀ zs w (sc^2*w) (fun q => ‖c q‖^2) (fun _ => sq_nonneg _) ?_).trans ?_
    · intro z hz
      have he : z+w-z = w := by ring
      have h := hc.2 z (z+w) (by rwa [he])
      rwa [he] at h
    · exact mul_le_mul_of_nonneg_right hr (by positivity)
  have hs2 : ∑ q ∈ Q, ‖S q‖^2 ≤ K*(Y:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hSq
  have hp : (∑ q ∈ Q, ‖c q‖*‖S q‖)^2 ≤ (sc*Real.sqrt (3*r*l*K))^2 := by
    refine (sum_mul_sq_le_sq_mul_sq Q (fun q => ‖c q‖) (fun q => ‖S q‖)).trans
      ((mul_le_mul hc2 hs2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    unfold w
    field_simp
  rw [show (∑ q ∈ Icc 1 ⌊5*x⌋₊, c q*S q) = _ from hrestrict]
  calc ‖∑ q ∈ Q,c q*S q‖ ≤ ∑ q ∈ Q, ‖c q‖*‖S q‖ := by simpa only [norm_mul] using norm_sum_le Q (fun q => c q*S q)
    _ ≤ _ := by
      have h := Real.sqrt_le_sqrt hp
      simpa only [Real.sqrt_sq (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_sq (mul_nonneg hc.1 (Real.sqrt_nonneg _))] using h
end
end KcShift95.Bilinear
