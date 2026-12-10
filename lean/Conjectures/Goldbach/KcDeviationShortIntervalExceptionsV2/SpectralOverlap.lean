import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.SpectralVolume

open Finset Real
open scoped BigOperators Pointwise ComplexConjugate
namespace ShortIntervalExceptions.Spectrum
noncomputable section

lemma char_unit (k : ℤ) (ξ : Circle₁) : ‖char k ξ‖=1 := by simp [char,fourier_apply,Circle.norm_coe]

private lemma unit_sq (z v : ℂ) (hz : ‖z‖=1) (hv : ‖v‖=1) :
    ‖z-v‖^2 = 2-2*(z*conj v).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hz,hv]
  ring

lemma phase_center (Y : Law) (hY : total Y=1) (ξ : Circle₁) :
    ∃ v : ℂ, ‖v‖=1 ∧
      ∑ x ∈ atoms Y, wt Y x*‖char x ξ-v‖^2 = 2*(1-‖tr Y ξ‖) := by
  let z := tr Y ξ
  let v := Complex.exp (z.arg*Complex.I)
  have hv : ‖v‖=1 := by simp [v]
  have hz : (z*conj v).re = ‖z‖ := by
    calc
      _ = (((‖z‖:ℂ)*v)*conj v).re := congrArg (fun w : ℂ => (w*conj v).re) (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = _ := by rw [mul_assoc,Complex.mul_conj',hv]; simp
  have hmean : ∑ x ∈ atoms Y, wt Y x*(char x ξ*conj v).re = ‖z‖ := by
    rw [← hz]
    change _ = (poly (atoms Y) (wt Y) ξ*conj v).re
    rw [poly_apply,sum_mul,Complex.re_sum]
    exact sum_congr rfl fun x _ => by rw [mul_assoc,Complex.re_ofReal_mul]
  refine ⟨v,hv,?_⟩
  simp_rw [unit_sq _ _ (char_unit _ _) hv,mul_sub]
  rw [sum_sub_distrib,← sum_mul]
  have htwo : ∑ x ∈ atoms Y, wt Y x*(2*(char x ξ*conj v).re) =
      2*‖z‖ := by rw [← hmean,mul_sum]; exact sum_congr rfl fun _ _ => by ring
  change (total Y)*2 - _ = _
  rw [htwo,hY]
  dsimp [z]; ring

def overlap (Y : Law) (d : ℤ) :=
  ∑ x ∈ atoms Y, min (wt Y x) (wt Y (x+d))

private lemma shift_bound (Y : Law) (d : ℤ) (e : ℤ → ℝ) (he : ∀ x, 0 ≤ e x) :
    ∑ x ∈ atoms Y, wt Y (x+d)*e (x+d) ≤ ∑ x ∈ atoms Y, wt Y x*e x := by
  let W := (atoms Y).image (fun x => x+d)
  have hinj : Function.Injective (fun x : ℤ => x+d) := fun _ _ h => add_right_cancel h
  calc
    _ = ∑ y ∈ W, wt Y y*e y := (sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ y ∈ W ∪ atoms Y, wt Y y*e y :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun x _ _ => mul_nonneg (by positivity) (he x))
    _ = _ := (sum_subset subset_union_right (fun x _ hx => by
      have hz := Finsupp.notMem_support_iff.mp hx
      simp [wt,hz])).symm

private lemma chord_lower (d : ℤ) (ξ : Circle₁) :
    16*|rep ξ*d-round (rep ξ*d)|^2 ≤ ‖char d ξ-1‖^2 := by
  let x := rep ξ*d
  let u := x-round x
  have hu : |u| ≤ 1/2 := abs_sub_round _
  have hp := Real.pi_pos
  have hpi : |2*π*u| ≤ π := by rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]; nlinarith [mul_le_mul_of_nonneg_left hu hp.le]
  have hc := Real.cos_le_one_sub_mul_cos_sq hpi
  have hcos : (char d ξ).re = Real.cos (2*π*u) := by
    rw [char_re,← Real.cos_sub_int_mul_two_pi _ (round x)]
    congr 1
    dsimp [u,x]; ring
  rw [unit_sq _ _ (char_unit _ _) norm_one, map_one,mul_one,hcos]
  change 16*|u|^2 ≤ _
  rw [sq_abs]
  have hid : 2/π^2*(2*π*u)^2 = 8*u^2 := by field_simp; ring
  linarith

/-- An overlap of the law with an integer translate controls every phase
in the near-unit spectrum of this very law. -/
theorem overlap_near (Y : Law) (hY : total Y=1) {ε : ℝ} (hε : 0 ≤ ε) (d : ℤ)
    (hover : 1/2 ≤ overlap Y d) : d ∈ nearSet (spectrum Y ε) ε := by
  intro ξ
  obtain ⟨v,hv,hs⟩ := phase_center Y hY ξ.val
  let E := fun x : ℤ => ‖char x ξ.val-v‖^2
  let w := fun x : ℤ => min (wt Y x) (wt Y (x+d))
  have hw x : 0 ≤ w x := le_min (by positivity) (by positivity)
  have he x : 0 ≤ E x := sq_nonneg _
  have ht x : ‖char d ξ.val-1‖^2 ≤ 2*E x+2*E (x+d) := by
    have hid : ‖char d ξ.val-1‖ = ‖char (x+d) ξ.val-char x ξ.val‖ := by
      rw [fourier_add,show char x ξ.val*char d ξ.val-char x ξ.val = char x ξ.val*(char d ξ.val-1) by ring,norm_mul,char_unit,one_mul]
    have hh := dist_triangle (char (x+d) ξ.val) v (char x ξ.val)
    simp only [dist_eq_norm] at hh
    rw [norm_sub_rev v] at hh
    rw [hid]
    dsimp only [E]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,
      sq_nonneg (‖char (x+d) ξ.val-v‖-‖char x ξ.val-v‖)]
  have h1 : ∑ x ∈ atoms Y, w x*E x ≤ ∑ x ∈ atoms Y, wt Y x*E x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (min_le_left ..) (he x)
  have h2 : ∑ x ∈ atoms Y, w x*E (x+d) ≤ ∑ x ∈ atoms Y, wt Y x*E x :=
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (min_le_right ..) (he (x+d))).trans
      (shift_bound Y d E he)
  have hg : overlap Y d * ‖char d ξ.val-1‖^2 ≤ 4*(∑ x ∈ atoms Y, wt Y x*E x) := calc
    _ = ∑ x ∈ atoms Y, w x*‖char d ξ.val-1‖^2 := by rw [overlap,sum_mul]
    _ ≤ ∑ x ∈ atoms Y, (2*(w x*E x)+2*(w x*E (x+d))) := sum_le_sum fun x _ => by
      simpa only [mul_add,mul_left_comm (w x) 2] using mul_le_mul_of_nonneg_left (ht x) (hw x)
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith
  have hξ : 1-ε^2 ≤ ‖tr Y ξ.val‖ := ξ.property
  have hb := mul_le_mul_of_nonneg_right hover (sq_nonneg ‖char d ξ.val-1‖)
  change _ ≤ 4*(∑ x ∈ atoms Y, wt Y x*‖char x ξ.val-v‖^2) at hg
  rw [hs] at hg
  refine ⟨round (rep ξ.val*d),?_⟩
  nlinarith [chord_lower d ξ.val, abs_nonneg (rep ξ.val*d-(round (rep ξ.val*d):ℤ))]

end
end ShortIntervalExceptions.Spectrum
